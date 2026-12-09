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
use std::alloc::{AllocError, Allocator, Global, Layout};
use std::cell::Cell;
use std::mem::{ManuallyDrop, align_of, size_of};
use std::ptr::{self, NonNull};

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

const WORD_ALIGN: usize = align_of::<NodeInfo>();
const _: () = assert!(align_of::<NodeInfo>() == align_of::<*const ()>());

impl NodeInfo {
    fn new(sz_bytes: usize) -> Self {
        Self {
            obj_header: 0,
            sz_bytes: sz_bytes as u64,
            num_ptrs: 0,
        }
    }
    fn forwarding_addr(&self) -> Option<usize> {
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
    // address of the `index`-th pointer field
    unsafe fn ptr_field(node: NonNull<Self>, index: usize) -> *mut *mut u8 {
        unsafe {
            // start right after NodeInfo with pointee type `T = *mut u8`
            let slots: *mut *mut u8 = node.as_ptr().add(1).cast::<*mut u8>();

            // pointer arithmetic on `*mut T` (T = *mut u8, size_of::<T>() = 1 word):
            // computes `slots + index * size_of::<T>()`
            slots.add(index)
        }
    }
    // starting address of non-pointer data (right after NodeInfo and all `num_ptrs` pointer fields)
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
    fn contains_header(self, addr: usize) -> bool {
        addr >= self.addr_start && addr <= self.addr_end - size_of::<NodeInfo>()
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
    pub fn ptr_start(&self) -> *mut u8 {
        self.ptr.as_ptr()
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
pub struct GC<A: Allocator = Global> {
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
    worklist: Vec<NonNull<NodeInfo>>,
}

impl<A: Allocator> Drop for GC<A> {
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
impl GC<Global> {
    pub fn new(num_bytes: usize) -> Self {
        Self::new_in_backing_alloc(num_bytes, Global)
    }
}

impl<A: Allocator> GC<A> {
    /// allocate memory using the `backing_alloc`
    /// where num_bytes is approximately split into equal halves for
    /// 2-space copying
    pub fn new_in_backing_alloc(num_bytes: usize, backing_alloc: A) -> Self {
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
    /// - `*pointer_field` must be `0` (null) or the start address of a live `NodeInfo`-headed
    ///   object allocated in this GC (valid `sz_bytes`/`num_ptrs`, initialized pointer slots,
    ///   and bit 0 of `obj_header` unset)
    pub unsafe fn add_to_roots_addr(&mut self, pointer_field: *mut usize) {
        unsafe {
            self.add_root_ptr(pointer_field.cast::<*mut u8>());
        }
    }

    /// same safety requirements as [`Self::add_to_roots_addr`] for a typed pointer slot
    pub unsafe fn add_root_ptr<T>(&mut self, pointer_field: *mut *mut T) {
        let addr = pointer_field.addr();
        let mem_start = self.mem_raw.ptr.as_ptr().addr();
        let mem_end = mem_start + self.mem_raw.cap;
        assert!(addr != 0 && (addr < mem_start || addr >= mem_end));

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
            let num_ptrs = unsafe { node.as_ref().num_ptrs };
            for i in 0..num_ptrs as usize {
                unsafe {
                    self.process(NodeInfo::ptr_field(node, i));
                }
            }
        }
    }

    unsafe fn process(&mut self, addr_ptr_field: *mut *mut u8) {
        let pointed_to_address = unsafe { ptr::read_unaligned(addr_ptr_field.cast::<usize>()) };
        if pointed_to_address == 0 {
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

        if from_space.contains_header(pointed_to_address) {
            let header = unsafe { &*self.mem_raw.ptr_at::<NodeInfo>(pointed_to_address) };
            if let Some(dst) = header.forwarding_addr() {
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
        let node_header = self.mem_raw.ptr_at::<NodeInfo>(src_pointed_to_address);
        let max_avail = from_space.addr_end - src_pointed_to_address;
        let sz_bytes = unsafe { (*node_header).sz_bytes } as usize;

        let dest = self
            .alloc_raw(sz_bytes)
            .expect("copying from from-space to to-space failed to fit object");
        let dest_addr = dest.as_ptr().addr();

        unsafe {
            ptr::copy_nonoverlapping(
                self.mem_raw.ptr_at::<u8>(src_pointed_to_address),
                dest.as_ptr(),
                sz_bytes as usize,
            );
            (*node_header).set_forwarding_addr(dest_addr);
        }
        self.worklist.push(dest.cast::<NodeInfo>());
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
unsafe impl<A: Allocator> Allocator for GC<A> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.align() > WORD_ALIGN {
            return Err(AllocError);
        }
        let num_bytes = layout.size().max(size_of::<NodeInfo>());
        let non_null = self.alloc_raw(num_bytes)?;
        unsafe {
            non_null.cast::<NodeInfo>().write(NodeInfo::new(num_bytes));
        }
        Ok(NonNull::slice_from_raw_parts(non_null, num_bytes))
    }

    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {
        // no-op for copying GC
    }
}
