//! two-space copying GC (`GC`), implementing `std::alloc::Allocator`
//! (defaults to `Global` backing allocator)
//!
//! - alignment: accepts `layout.align() <= WORD_ALIGN` (all allocations are
//!   `WORD_ALIGN`-aligned) and rejects `> WORD_ALIGN`; todo: lift this restriction
//!
//! - layout: GC-traced objects must begin with `#[repr(C)]` [`NodeInfo`]
//!   (unrooted `Box`/`Vec` scratch allocations overwrite the header and must not be rooted)
//!
//! - user is expected to use methods for root tracking & collection:
//!   `add_to_roots_addr`/`add_root_ptr`
//!   `clear_roots`
//!   `recycle`
//!
//! notes/todos:
//! - currently not thread-safe
//! - needs to be further changed for low-impedance integration with the STG runtime
//!   - [TODO] change to scan over bitmap words for detecting which parts of payload are pointers
use std::alloc::{AllocError, Allocator, Global, Layout};
use std::cell::Cell;
use std::mem::{ManuallyDrop, align_of, size_of};
use std::ops::Range;
use std::ptr::{self, NonNull};

/// objects that live on the heap need to be managed by the GC
pub(crate) trait ManagedObj {
    fn new(sz_bytes: usize) -> Self;
    fn get_fwd_addr(&self) -> Option<usize>;
    fn set_forwarding_addr(&mut self, dest_addr: usize);
    fn get_num_payload(&self) -> usize;
    /// returns the total number of bytes of the object (includes the payload)
    fn get_obj_sz_bytes(&self) -> usize;
    /// returns None if it is not a pointer
    /// otherwise returns address of the `idx`-th pointer field
    ///
    /// this is intended to be used in conjunction with `get_num_payload` method
    unsafe fn get_payload_ptr_field(node: NonNull<Self>, idx: usize) -> Option<*mut *mut u8>;
}

/// header at the start of every GC-traced object
///
/// object layout: `[NodeInfo | pointer fields (num_ptrs words) | non-pointer data]`
#[repr(C)]
pub struct NodeInfo {
    // tag bit 0:
    //   set: forwarding pointer (unmask bit 0 for destination address)
    //   unset: indicating a live object
    pub obj_header: u64,

    // total object size: size_of::<NodeInfo>() + pointer fields + non-pointer data payload
    // todo: consider packing into `obj_header`
    pub sz_bytes: u64,

    // number of pointer slots immediately following `NodeInfo`
    pub num_ptrs: u64,
}

const TAG_BIT_FWD_PTR: u64 = 0b1;

const WORD_ALIGN: usize = align_of::<*const ()>();
const _: () = assert!(align_of::<NodeInfo>() == WORD_ALIGN);

impl NodeInfo {
    // starting address of non-pointer data (right after NodeInfo and all `num_ptrs` pointer fields)
    #[cfg_attr(not(test), expect(dead_code, reason = "WIP runtime payload helper"))]
    unsafe fn ptr_payload_origin(node: NonNull<Self>) -> *mut u8 {
        unsafe {
            // get start of address right after NodeInfo and cast inner type to any
            // thin (single word sized) pointer type (eg: use `*mut u8`)
            let slots: *mut *mut u8 = node.as_ptr().add(1).cast::<*mut u8>();
            // advance by `num_ptrs` pointers to get the address after all the
            // pointer fields
            let num_ptrs = node.as_ref().num_ptrs as usize;
            slots.add(num_ptrs).cast::<u8>()
        }
    }
}

impl ManagedObj for NodeInfo {
    fn new(sz_bytes: usize) -> Self {
        Self {
            obj_header: 0,
            sz_bytes: sz_bytes as u64,
            num_ptrs: 0,
        }
    }
    fn get_fwd_addr(&self) -> Option<usize> {
        if (self.obj_header & TAG_BIT_FWD_PTR) != 0 {
            // unmask tag bit
            Some((self.obj_header & !TAG_BIT_FWD_PTR) as usize)
        } else {
            None
        }
    }
    fn set_forwarding_addr(&mut self, dest_addr: usize) {
        self.obj_header = (dest_addr as u64) | TAG_BIT_FWD_PTR;
    }
    fn get_num_payload(&self) -> usize {
        self.num_ptrs as _
    }
    // address of the `index`-th pointer field
    unsafe fn get_payload_ptr_field(node: NonNull<Self>, index: usize) -> Option<*mut *mut u8> {
        unsafe {
            // start right after NodeInfo with pointee type `T = *mut u8`
            let slots: *mut *mut u8 = node.as_ptr().add(1).cast::<*mut u8>();

            // pointer arithmetic on `*mut T` (T = *mut u8, size_of::<T>() = 1 word):
            // computes `slots + index * size_of::<T>()`
            Some(slots.add(index))
        }
    }
    fn get_obj_sz_bytes(&self) -> usize {
        self.sz_bytes as usize
    }
}

/// absolute address range of the half space:
/// [addr_start, addr_end)
#[derive(Clone, Copy)]
struct HalfSpace {
    addr_start: usize,
    addr_end: usize,
}

impl HalfSpace {
    fn capacity(self) -> usize {
        self.addr_end - self.addr_start
    }
    fn contains_header(self, addr: usize, header_sz: usize) -> bool {
        addr >= self.addr_start
            && addr
                .checked_add(header_sz)
                .is_some_and(|end| end <= self.addr_end)
    }
    fn contains_allocated(self, addr: usize, used_bytes: usize) -> bool {
        addr >= self.addr_start && addr < self.addr_start + used_bytes
    }
}

struct MemRaw {
    ptr: NonNull<u8>,
    cap: usize,
}

impl MemRaw {
    pub fn addr_range(&self) -> Range<usize> {
        let start = self.ptr.as_ptr().addr();
        start..(start + self.cap)
    }
    pub fn contains(&self, addr: usize) -> bool {
        self.addr_range().contains(&addr)
    }
    /// this accepts an absolute addr that is assumed to be
    /// within range of the backing memory range
    pub fn ptr_at<T>(&self, addr: usize) -> *mut T {
        // use methods such as with_addr (absolute) /
        // byte_add (relative) / byte_offset (relative)
        // for provenance tracking
        self.ptr.as_ptr().with_addr(addr).cast::<T>()
    }
}

/// GC internal structure
pub struct GC<TyObj, A: Allocator = Global>
where
    TyObj: ManagedObj,
{
    mem_raw: MemRaw,

    backing_alloc: ManuallyDrop<A>,

    half_spaces: [HalfSpace; 2],

    // either 0 or 1 for 2 space copying GC
    current_space: usize,

    // number of currently allocated bytes in current half space
    alloc_bytes: Cell<usize>,

    // todo: pass a given reference instead of an owned container
    roots: Vec<NonNull<*mut u8>>,

    // todo: get rid of this external container
    worklist: Vec<NonNull<TyObj>>,
}

impl<TyObj: ManagedObj, A: Allocator> Drop for GC<TyObj, A> {
    fn drop(&mut self) {
        unsafe {
            // pieces the raw pointer and size info back into the original vec
            let backing_alloc = ManuallyDrop::take(&mut self.backing_alloc);
            let _ = Vec::from_raw_parts_in(
                self.mem_raw.ptr.as_ptr(),
                0,
                self.mem_raw.cap,
                backing_alloc,
            );
        }
    }
}

// helper for using global allocator via concrete inherent impl
// (eg: provide extra method(s) when concrete A=Global)
impl<TyObj: ManagedObj> GC<TyObj, Global> {
    pub fn new(num_bytes: usize) -> Self {
        Self::new_in_backing_alloc(num_bytes, Global)
    }
}

impl<TyObj: ManagedObj, A: Allocator> GC<TyObj, A> {
    /// allocate memory using the `backing_alloc`
    /// where num_bytes is approximately split into equal halves for
    /// 2-space copying
    pub fn new_in_backing_alloc(num_bytes: usize, backing_alloc: A) -> Self {
        const {
            assert!(align_of::<TyObj>() <= WORD_ALIGN);
        }
        // get memory and decompose it into raw pointer for internal use

        let buf = Vec::<u8, A>::with_capacity_in(num_bytes, backing_alloc);
        let (raw_ptr, _len, mem_cap, backing_alloc) = buf.into_raw_parts_with_allocator();
        let mem_ptr = NonNull::new(raw_ptr).expect("non-null vec backing buffer");

        let half_spaces = Self::calc_half_spaces(mem_ptr.as_ptr().addr(), mem_cap);

        Self {
            mem_raw: MemRaw {
                ptr: mem_ptr,
                cap: mem_cap,
            },
            backing_alloc: ManuallyDrop::new(backing_alloc),
            half_spaces,
            roots: Vec::new(),
            current_space: 0,
            alloc_bytes: Cell::new(0),
            worklist: Vec::new(),
        }
    }

    /// registers an external root slot storing a GC object address
    ///
    /// # safety
    /// - `pointer_field` must be non-null, outside the GC slab, and valid for reads/writes
    ///   across every `recycle()` call until `clear_roots()`
    /// - `*pointer_field` must be one of:
    ///   - `0` (null)
    ///   - an address outside of mem slab (which is left untouched / not applicable for copying)
    ///   - start address of a live `NodeInfo`-headed object allocated in this GC
    ///     with valid meta data
    #[cfg_attr(not(test), expect(dead_code, reason = "WIP GC root registration API"))]
    pub unsafe fn add_to_roots_addr(&mut self, pointer_field: *mut usize) {
        unsafe {
            self.add_root_ptr(pointer_field.cast::<*mut u8>());
        }
    }

    /// same safety requirements as [`Self::add_to_roots_addr`] for a typed pointer slot
    pub unsafe fn add_root_ptr<T>(&mut self, pointer_field: *mut *mut T) {
        let addr = pointer_field.addr();
        debug_assert!(addr != 0 && !self.mem_raw.contains(addr));

        let non_null = NonNull::new(pointer_field.cast::<*mut u8>()).expect("non-null root");
        self.roots.push(non_null);
    }

    pub fn clear_roots(&mut self) {
        self.roots.clear();
    }

    pub fn recycle(&mut self) {
        self.alloc_bytes.set(0);
        self.current_space = 1 - self.current_space;

        // process initial set of pointers
        for idx in 0..self.roots.len() {
            let slot_ptr = self.roots[idx].as_ptr();
            unsafe {
                self.process(slot_ptr);
            }
        }

        // process remaining pointers that may be added from `process`
        while let Some(node) = self.worklist.pop() {
            let num_payload = unsafe { node.as_ref().get_num_payload() };
            for i in 0..num_payload as usize {
                unsafe {
                    if let Some(ptr_field) = TyObj::get_payload_ptr_field(node, i) {
                        self.process(ptr_field);
                    }
                }
            }
        }
    }

    unsafe fn process(&mut self, addr_ptr_field: *mut *mut u8) {
        let pointed_to_address = unsafe { ptr::read_unaligned(addr_ptr_field.cast::<usize>()) };
        if pointed_to_address == 0 {
            return;
        }
        if !self.mem_raw.contains(pointed_to_address) {
            // GC traced pointer outside GC slab: don't copy it
            return;
        }
        let forwarded_ptr = unsafe { self.forward(pointed_to_address) };
        unsafe {
            ptr::write_unaligned(addr_ptr_field, forwarded_ptr.as_ptr());
        }
    }

    unsafe fn forward(&mut self, pointed_to_address: usize) -> NonNull<u8> {
        debug_assert_eq!(pointed_to_address % WORD_ALIGN, 0);
        let from_space = self.half_spaces[1 - self.current_space];
        let to_space = self.half_spaces[self.current_space];
        let used = self.alloc_bytes.get();

        if from_space.contains_header(pointed_to_address, size_of::<TyObj>()) {
            let header = unsafe { &*self.mem_raw.ptr_at::<TyObj>(pointed_to_address) };
            if let Some(dst) = header.get_fwd_addr() {
                // already forwarded
                debug_assert_eq!(dst % WORD_ALIGN, 0);
                debug_assert!(to_space.contains_allocated(dst, used));
                return NonNull::new(self.mem_raw.ptr_at::<u8>(dst))
                    .expect("non-null forwarding pointer to to-space");
            }
            // perform copying
            return unsafe { self.copy_to_current_space(pointed_to_address) };
        }

        // pointer already points to an address in to-space,
        // handling the case of duplicate root slots
        debug_assert!(to_space.contains_allocated(pointed_to_address, used));
        NonNull::new(self.mem_raw.ptr_at::<u8>(pointed_to_address))
            .expect("non-null already forwarded pointer in to-space")
    }

    // copy an object from from-space to to-space where its original starting address
    // is `src_pointed_to_address` in the from-space
    unsafe fn copy_to_current_space(&mut self, src_pointed_to_address: usize) -> NonNull<u8> {
        let from_space = self.half_spaces[1 - self.current_space];
        let node_header = self.mem_raw.ptr_at::<TyObj>(src_pointed_to_address);
        let max_avail = from_space.addr_end - src_pointed_to_address;
        let sz_bytes = unsafe { (*node_header).get_obj_sz_bytes() };
        debug_assert!(sz_bytes >= size_of::<TyObj>() && sz_bytes <= max_avail);

        let dest = self
            .alloc_raw(sz_bytes)
            .expect("copying from from-space to to-space failed to fit object");
        let dest_addr = dest.as_ptr().addr();

        unsafe {
            ptr::copy_nonoverlapping(
                self.mem_raw.ptr_at::<u8>(src_pointed_to_address),
                dest.as_ptr(),
                sz_bytes,
            );
            (*node_header).set_forwarding_addr(dest_addr);
        }
        self.worklist.push(dest.cast::<TyObj>());
        dest
    }

    // allocate from current half space with uniform WORD_ALIGN alignment
    fn alloc_raw(&self, num_bytes: usize) -> Result<NonNull<u8>, AllocError> {
        let space = self.half_spaces[self.current_space];
        let used = self.alloc_bytes.get();
        let unaligned = space.addr_start + used;
        let addr = Self::align_up(unaligned, WORD_ALIGN).ok_or(AllocError)?;
        let pad = addr - unaligned;
        let avail = space.capacity() - used;

        if pad > avail || num_bytes > avail - pad {
            return Err(AllocError);
        }

        self.alloc_bytes.set(used + pad + num_bytes);
        NonNull::new(self.mem_raw.ptr_at::<u8>(addr)).ok_or(AllocError)
    }

    fn align_up(addr: usize, align: usize) -> Option<usize> {
        let pad = (align - (addr % align)) % align;
        addr.checked_add(pad)
    }

    /// computes the absolute address ranges for each half-space
    fn calc_half_spaces(raw_start: usize, len: usize) -> [HalfSpace; 2] {
        let addr = Self::align_up(raw_start, WORD_ALIGN).expect("aligned slab start failed");
        let addr_end = raw_start + len;

        let addr_mid = Self::align_up(addr + (addr_end - addr) / 2, WORD_ALIGN)
            .expect("aligned slab midpoint failed");
        assert!(addr_mid < addr_end, "aligned mid is past end of address");

        let mut half_space_sz_bytes = (addr_mid - addr).min(addr_end - addr_mid);
        half_space_sz_bytes -= half_space_sz_bytes % WORD_ALIGN;

        [
            HalfSpace {
                addr_start: addr,
                addr_end: addr + half_space_sz_bytes,
            },
            HalfSpace {
                addr_start: addr_mid,
                addr_end: addr_mid + half_space_sz_bytes,
            },
        ]
    }
}

// implement required methods for Allocator
unsafe impl<TyObj: ManagedObj, A: Allocator> Allocator for GC<TyObj, A> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        const {
            assert!(align_of::<TyObj>() <= WORD_ALIGN);
        }
        if layout.align() > WORD_ALIGN {
            return Err(AllocError);
        }
        let num_bytes = layout.size().max(size_of::<TyObj>());
        let non_null = self.alloc_raw(num_bytes)?;
        unsafe {
            non_null.cast::<TyObj>().write(TyObj::new(num_bytes));
        }
        Ok(NonNull::slice_from_raw_parts(non_null, num_bytes))
    }

    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {
        // no-op for copying GC
    }
}

// define a trait for future specialization of different copying GCs
#[expect(dead_code, reason = "WIP GC trait used by rt_constructs::ManagedHeap")]
pub(crate) trait CopyingGarbageCollector: Allocator {
    unsafe fn add_root_ptr<T>(&mut self, pointer_field: *mut *mut T);
    fn clear_roots(&mut self);
    fn recycle(&mut self);
}

// provide blanket impl for mutable references
impl<CopyingGC> CopyingGarbageCollector for &mut CopyingGC
where
    CopyingGC: CopyingGarbageCollector + ?Sized,
{
    #[inline]
    unsafe fn add_root_ptr<T>(&mut self, pointer_field: *mut *mut T) {
        unsafe { (**self).add_root_ptr(pointer_field) }
    }
    #[inline]
    fn clear_roots(&mut self) {
        (**self).clear_roots()
    }
    #[inline]
    fn recycle(&mut self) {
        (**self).recycle()
    }
}

// concrete impl.
impl<TyObj: ManagedObj, A: Allocator> CopyingGarbageCollector for GC<TyObj, A> {
    unsafe fn add_root_ptr<T>(&mut self, pointer_field: *mut *mut T) {
        unsafe { self.add_root_ptr(pointer_field) }
    }
    fn clear_roots(&mut self) {
        self.clear_roots();
    }
    fn recycle(&mut self) {
        self.recycle();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // generic non-pointer leaf node for testing varied payload sizes
    #[repr(C)]
    struct Leaf<P> {
        header: NodeInfo,
        data: P,
    }

    // interior node with 4 pointer slots followed by non-pointer data
    #[repr(C)]
    struct Link {
        header: NodeInfo,
        next: *mut Link,
        peer: *mut Link,
        leaf: *mut Leaf<(u8, u32)>,
        big: *mut Leaf<[u64; 256]>,
        val: u64,
    }

    fn alloc_raw(gc: &GC<impl Allocator>, size: usize, align: usize) -> *mut NodeInfo {
        let layout = Layout::from_size_align(size, align).unwrap();
        let p = gc.allocate(layout).unwrap().cast::<NodeInfo>().as_ptr();
        assert_eq!(p.addr() % WORD_ALIGN, 0);
        p
    }

    fn alloc_leaf<P>(gc: &GC<impl Allocator>, tag: u64, data: P) -> *mut Leaf<P> {
        let p = alloc_raw(gc, size_of::<Leaf<P>>(), align_of::<Leaf<P>>()).cast::<Leaf<P>>();
        unsafe {
            let sz_bytes = (&*p.cast::<NodeInfo>()).sz_bytes;
            p.write(Leaf {
                header: NodeInfo {
                    obj_header: tag,
                    sz_bytes,
                    num_ptrs: 0,
                },
                data,
            });
        }
        p
    }

    fn alloc_link(gc: &GC<impl Allocator>, tag: u64) -> *mut Link {
        let p = alloc_raw(gc, size_of::<Link>(), align_of::<Link>()).cast::<Link>();
        unsafe {
            let sz_bytes = (&*p.cast::<NodeInfo>()).sz_bytes;
            p.write(Link {
                header: NodeInfo {
                    obj_header: tag,
                    sz_bytes,
                    num_ptrs: 4,
                },
                next: ptr::null_mut(),
                peer: ptr::null_mut(),
                leaf: ptr::null_mut(),
                big: ptr::null_mut(),
                val: 0,
            });
        }
        p
    }

    fn span<T>(p: *mut T) -> (usize, usize) {
        (p.addr(), p.addr() + size_of::<T>())
    }

    fn assert_disjoint<const K: usize>(mut ranges: [(usize, usize); K]) {
        ranges.sort_unstable();
        for w in ranges.windows(2) {
            assert!(w[0].1 <= w[1].0);
        }
    }

    #[test]
    fn test_gc_cycles_aliasing_and_multi_sweep() {
        let mut gc = GC::new(16384);
        // verify empty recycle is a safe no-op
        gc.recycle();

        // build initial graph: self-cycle on `shared`, mutual cycle `root <-> shared`, null fields
        let mut words: [u64; 256] = std::array::from_fn(|i| 1000 + i as u64 * 37);
        let big = alloc_leaf(&gc, 0xCC00, words);
        let mut shared = alloc_link(&gc, 0xDD00);
        let mut root = alloc_link(&gc, 0xAA00);
        let mut shared_addr = shared.addr();
        let mut null_root: usize = 0;

        unsafe {
            (&mut *shared).next = shared;
            (&mut *shared).peer = root;
            (&mut *root).next = shared;
            (&mut *root).big = big;

            // register null root, integral address alias, typed root, and duplicate root
            gc.add_to_roots_addr(&raw mut null_root);
            gc.add_to_roots_addr(&raw mut shared_addr);
            gc.add_root_ptr(&raw mut root);
            gc.add_root_ptr(&raw mut shared);
            gc.add_root_ptr(&raw mut shared);
        }

        for iter in 0..50usize {
            let expected_leaf = (0x7Fu8, 0xDEAD_0000 + iter as u32);
            words[iter] ^= 0xFF;

            // relink fresh shared leaf, mutate live data, and churn >200 KB of garbage across 50 sweeps
            let leaf = alloc_leaf(&gc, 0, expected_leaf);
            let g1 = alloc_link(&gc, 0);
            let g2 = alloc_link(&gc, 0);
            let _ = alloc_leaf(&gc, 0, [0u64; 256]);
            let _ = alloc_leaf(&gc, 0, [0u64; 256]);
            unsafe {
                let r = &mut *root;
                r.leaf = leaf;
                r.val = iter as u64;
                (&mut *shared).leaf = leaf;
                (&mut *r.big).data[iter] = words[iter];
                (&mut *g1).next = g2;
                (&mut *g2).next = g1;
            }

            // sweep and sanity-check roots, headers, pointers, payloads, and non-overlap
            let prev_root = root;
            gc.recycle();
            assert_eq!(null_root, 0);
            assert_ne!(root, prev_root);
            assert_eq!(shared_addr, shared.addr());

            unsafe {
                let (r, sh) = (&*root, &*shared);
                let (s, b) = (&*r.leaf, &*r.big);

                assert_eq!(r.header.obj_header, 0xAA00);
                assert_eq!(r.header.sz_bytes as usize, size_of::<Link>());
                assert_eq!(r.next, shared);
                assert!(r.peer.is_null());
                assert_eq!(r.val, iter as u64);

                assert_eq!(sh.header.obj_header, 0xDD00);
                assert_eq!(sh.next, shared);
                assert_eq!(sh.peer, root);
                assert_eq!(sh.leaf, r.leaf);
                assert!(sh.big.is_null());

                assert_eq!(s.header.sz_bytes as usize, size_of::<Leaf<(u8, u32)>>());
                assert_eq!(s.data, expected_leaf);

                assert_eq!(b.header.obj_header, 0xCC00);
                assert_eq!(b.header.sz_bytes as usize, size_of::<Leaf<[u64; 256]>>());
                assert_eq!(b.data, words);

                assert_eq!(
                    NodeInfo::ptr_payload_origin(NonNull::new(root.cast()).unwrap()),
                    (&raw const r.val).cast_mut().cast::<u8>()
                );
                assert_disjoint([span(root), span(shared), span(r.leaf), span(r.big)]);
            }
        }

        // clear roots and verify full half-space reclamation
        gc.clear_roots();
        gc.recycle();
        for _ in 0..3 {
            let _ = alloc_leaf(&gc, 0, [0u64; 256]);
        }
    }

    #[test]
    fn test_layout_alignment_and_odd_sizes() {
        #[repr(align(32))]
        struct Align32;

        let mut gc = GC::new(4096);

        // alignments <= WORD_ALIGN succeed and promote to WORD_ALIGN
        for align in [1, 2, 4, WORD_ALIGN] {
            let _ = alloc_raw(&gc, size_of::<NodeInfo>(), align);
        }

        // alignments > WORD_ALIGN and overflowing sizes are rejected
        for invalid in [
            Layout::from_size_align(32, WORD_ALIGN * 2).unwrap(),
            Layout::from_size_align(0, 1usize << 62).unwrap(),
            Layout::new::<Align32>(),
            Layout::from_size_align(isize::MAX as usize - (WORD_ALIGN - 1), WORD_ALIGN).unwrap(),
        ] {
            assert!(gc.allocate(invalid).is_err());
        }

        // zero-size clamps to `NodeInfo`; odd size tests non-word-multiple copy
        let expected = [0x11u8, 0x22, 0x33, 0x44, 0x55];
        let odd_size = size_of::<NodeInfo>() + expected.len();
        let mut tiny = alloc_raw(&gc, 0, 1);
        let mut odd = alloc_raw(&gc, odd_size, WORD_ALIGN);

        unsafe {
            ptr::copy_nonoverlapping(expected.as_ptr(), odd.add(1).cast::<u8>(), expected.len());
            gc.add_root_ptr(&raw mut tiny);
            gc.add_root_ptr(&raw mut odd);
        }

        // recycle twice to verify exact sizes, payload bytes, and non-overlap
        for _ in 0..2 {
            gc.recycle();
            unsafe {
                assert_eq!((&*tiny).sz_bytes as usize, size_of::<NodeInfo>());
                assert_eq!((&*odd).sz_bytes as usize, odd_size);
                let payload = NodeInfo::ptr_payload_origin(NonNull::new(odd).unwrap());
                assert_eq!(
                    std::slice::from_raw_parts(payload, expected.len()),
                    expected
                );
                assert_disjoint([span(tiny), (odd.addr(), odd.addr() + odd_size)]);
            }
        }
    }

    #[test]
    fn test_oom_and_dirty_reuse() {
        // odd slab size with one rooted live node
        let mut gc = GC::new(525);
        let mut live = alloc_leaf(&gc, 0, 0xABCDu32);
        unsafe { gc.add_root_ptr(&raw mut live) };

        // fill remaining half-space with dirtied dead blocks until OOM
        let layout = Layout::from_size_align(64, WORD_ALIGN).unwrap();
        let mut count = 0;
        while let Ok(blk) = gc.allocate(layout) {
            let p = blk.cast::<u8>().as_ptr();
            unsafe {
                ptr::write_bytes(
                    p.add(size_of::<NodeInfo>()),
                    0xFF,
                    64 - size_of::<NodeInfo>(),
                );
                (&mut *p.cast::<NodeInfo>()).num_ptrs = 5;
            }
            count += 1;
        }
        assert!(count > 0);
        assert!(gc.allocate(layout).is_err());

        // recycle twice and verify reclaimed blocks get fresh zeroed headers
        gc.recycle();
        gc.recycle();
        assert_eq!(unsafe { (&*live).data }, 0xABCD);

        for _ in 0..count {
            let hdr = alloc_raw(&gc, 64, WORD_ALIGN);
            assert_eq!(unsafe { (&*hdr).num_ptrs }, 0);
        }
    }

    #[test]
    fn test_backing_alloc_and_std_containers() {
        // tracks live backing slab allocations across GC creation and drop
        struct TrackAlloc(Cell<usize>);
        unsafe impl Allocator for &TrackAlloc {
            fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
                let block = Global.allocate(layout)?;
                self.0.set(self.0.get() + 1);
                Ok(block)
            }
            unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
                self.0.set(self.0.get() - 1);
                unsafe { Global.deallocate(ptr, layout) };
            }
        }

        let tracker = TrackAlloc(Cell::new(0));
        {
            // allocate backing slab via custom allocator and root one live object
            let mut gc = GC::new_in_backing_alloc(4096, &tracker);
            assert_eq!(tracker.0.get(), 1);

            let mut root = alloc_leaf(&gc, 0, 77u32);
            unsafe { gc.add_root_ptr(&raw mut root) };

            // unrooted std containers work as temporary scratch allocations
            {
                let boxed = Box::new_in(987654321u64, &gc);
                assert_eq!(*boxed, 987654321);
                let mut vec = Vec::new_in(&gc);
                vec.extend(0..16u32);
                assert_eq!(vec[10], 10);
            }

            // recycle preserves rooted object while keeping the single backing slab
            gc.recycle();
            assert_eq!(unsafe { (&*root).data }, 77);
            assert_eq!(tracker.0.get(), 1);
        }
        // dropping GC releases the backing slab
        assert_eq!(tracker.0.get(), 0);
    }
}
