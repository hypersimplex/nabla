//! [WIP] runtime constructs
//! need to consider:
//! - stack item layout
//! - heap region
//! - closure layout
//!   - data payload
//!   - code pointer
//! - indirection closure
//! - PAP closure
//! - co-design and modify GC interface
//! - byte code design
//! - interpreter
//!
//! calling convention:
//! - desirable to have register-based calling convention, but
//!   we can start with stack based convention as MVP since
//!   register based convention needs a little bit more work
//! - we will use a convention for return where the value is
//!   returned via a dedicated register
//! - we will use apply/eval convention: call site takes care
//!   of arity checking when calling function/closure
#![expect(dead_code, reason = "WIP STG runtime constructs")]

use std::alloc::Allocator;
use std::ptr::NonNull;

use crate::runtime::gc;

/// unified stack for STG
/// for now reserve max size of stack up front
const SZ_WORDS_STACK: usize = 1usize << 23; // 64 MiB, 64-bit size word
pub(crate) struct Stack {
    mem: Box<[usize]>,
    sp: isize, // points to the top occupied word (grows downward from SZ_WORDS_STACK)
}

impl Stack {
    pub fn new() -> Self {
        Stack {
            mem: vec![0; SZ_WORDS_STACK].into_boxed_slice(),
            sp: SZ_WORDS_STACK as isize,
        }
    }
    pub fn len(&self) -> usize {
        (SZ_WORDS_STACK as isize - self.sp) as usize
    }
    pub fn push(&mut self, val: usize) {
        assert!(self.sp > 0, "stack overflow");
        self.sp -= 1;
        self.mem[self.sp as usize] = val;
    }
    pub fn pop(&mut self) -> usize {
        assert!(self.sp < SZ_WORDS_STACK as isize, "stack underflow");
        let val = self.mem[self.sp as usize];
        self.sp += 1;
        val
    }
    pub fn pop_n(&mut self, n: usize) {
        let new_sp = self.sp + (n as isize);
        assert!(new_sp <= SZ_WORDS_STACK as isize, "stack underflow");
        self.sp = new_sp;
    }
    pub fn get_offset_to_sp(&self, offset: isize) -> usize {
        let idx = self.sp + offset;
        assert!(idx >= 0 && idx < SZ_WORDS_STACK as isize);
        self.mem[idx as usize]
    }
    pub fn top_slice_mut(&mut self) -> &mut [usize] {
        &mut self.mem[self.sp as usize..]
    }
    pub unsafe fn top_frame_type(&self) -> StackFrameType {
        assert!(self.sp < SZ_WORDS_STACK as isize, "stack is empty");
        let info_ptr = NonNull::new(self.mem[self.sp as usize] as *mut usize).unwrap();
        let common_info = unsafe { CommonFrameInfo::from_raw_ptr(info_ptr) };
        common_info.frame_type()
    }
    /// user need to make sure that the operation is valid, eg: EndFrame is
    /// never popped but halt the program instead
    pub fn pop_frame(&mut self) {
        todo!();
    }
    pub fn push_frame(&mut self, n_words: usize, mut f: impl FnMut(&mut [usize])) {
        assert!(self.sp >= n_words as isize, "stack overflow");
        self.sp -= n_words as isize;
        let start = self.sp as usize;
        f(&mut self.mem[start..start + n_words]);
    }
}

/// [todo]
/// used for return convention of STG, where
/// it stores the value from the return
pub(crate) struct Registers {
    pub prim_i64: i64,
    pub prim_f64: f64,
    pub ptr: usize,
}

impl Registers {
    pub fn new() -> Self {
        Self {
            prim_i64: 0i64,
            prim_f64: 0f64,
            ptr: 0usize,
        }
    }
}

/// managed memory region
pub(crate) struct ManagedHeap<MemManager>(pub MemManager)
where
    MemManager: Allocator + gc::CopyingGarbageCollector;

/// long-lived / static memory region
pub(crate) struct MemStatic(pub Vec<u8>);

/// Meta data for each distinct closure type (including data constructor)
/// describing layout for the closure. This is meant to be kept in a static
/// lifetime memory region.
#[repr(C)]
pub(crate) struct InfoTable {
    ty: TyClosure,

    // for Con and PAP, the code does a return to the underlying continuation
    // pointer to static code region if no arguments are supplied
    //
    // for PAP, if there are additional arguments supplied, using eval/apply
    // convention the caller takes care of the arity check (done in a helper function)
    // that will call the underlying function (if exact arity), allocating a new PAP
    // (if undersaturation), or pushing a new application frame (if excess args) before
    // calling the underlying function with exact args
    entry_code: CodeRegionPtr,

    // This is applicable to Fun.
    // This is not applicable for PAP, instead PAP stores remaining arity and
    // already-applied number of args in its payload on the heap.
    arity: u64,

    // number of total words in the payload region of the closure
    num_payload_words: u64,
    //
    // ceil(`num_payload_words` / sizeof(word)) bitmap words immediately follow `num_payload_words`
    // where each bit in the bitmap indicates:
    //   0 : not a pointer
    //   1 : is a pointer
    // which is used by the garbage collector
}

impl InfoTable {
    pub fn num_bitmaps(&self) -> usize {
        (self.num_payload_words as usize).div_ceil(std::mem::size_of::<PtrBitMap>())
    }
    pub fn bitmap_idx_is_ptr(this: NonNull<InfoTable>, idx: usize) -> bool {
        let bitmap_index = idx / std::mem::size_of::<PtrBitMap>();
        let addr_self = this.addr().get();
        let addr_bitmaps_start = addr_self + std::mem::size_of::<InfoTable>();
        let ptr_bitmap_start: NonNull<PtrBitMap> = this
            .with_addr(std::num::NonZero::new(addr_bitmaps_start).unwrap())
            .cast::<PtrBitMap>();
        let ptr_target_bitmap = unsafe { ptr_bitmap_start.add(bitmap_index) };
        unsafe { ptr_target_bitmap.as_ref() }.is_ptr(idx)
    }
    /// meant to be used by the runtime GC to copy closure
    pub fn payload_sz_bytes(&self) -> usize {
        self.num_payload_words as usize * std::mem::size_of::<usize>()
    }
    /// payload count in the number of words
    pub fn payload_count(&self) -> usize {
        self.num_payload_words as _
    }
}

/// Each bit in the word encodes if its associated payload word is a pointer
/// or not. Bit value at i-th bit:
///   1: i-th payload word is a pointer
///   0: i-th payload word is not a pointer
#[repr(transparent)]
struct PtrBitMap {
    bitmap: usize,
}

impl PtrBitMap {
    pub const BITS: usize = usize::BITS as usize;

    pub fn is_ptr(&self, idx: usize) -> bool {
        debug_assert!(idx < Self::BITS);
        self.bitmap & (1usize << idx) != 0
    }
}

/// structure shared by all frame types
pub(crate) struct CommonFrameInfo<'a> {
    frame_type: &'a StackFrameType,

    // [reserved/todo] meant to contain machine instructions instead of the VM
    // doing the interpretation (which avoid a need for this)
    //
    // set this to a dummy non-null address for now
    entry_code_addr: &'a NonNull<usize>,
}

const FRAME_INFO_HEADER_WORDS: usize = 1;

impl<'a> CommonFrameInfo<'a> {
    pub fn from_mem(buf: &'a [usize]) -> Self {
        assert!(buf.len() >= 2);
        StackFrameType::try_from(&buf[0]).unwrap();
        assert_ne!(buf[1], 0);
        let frame_type = unsafe { std::mem::transmute(&buf[0]) };
        let entry_code_addr = unsafe { &*(&buf[1] as *const usize).cast::<NonNull<usize>>() };
        CommonFrameInfo {
            frame_type,
            entry_code_addr,
        }
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        let buf = unsafe { std::slice::from_raw_parts(ptr.as_ptr(), Self::size_words()) };
        Self::from_mem(buf)
    }
    pub fn size_words() -> usize {
        std::mem::size_of::<StackFrameType>() / std::mem::size_of::<usize>()
            + std::mem::size_of::<NonNull<usize>>() / std::mem::size_of::<usize>()
    }
    pub fn frame_type(&self) -> StackFrameType {
        *self.frame_type
    }
}

/// This stores layout info of live variables (used by continuation) in the
/// Continuation Frame, and the addresses to code entry points of continuations.
///
/// layout:
///   [0..2]                             : common frame info: [usize; 2]
///   [2]                                : num_local_env_vars_stack: usize
///   [3]                                : num_cont_code_addrs: usize
///   [4 .. 4 + num_bitmaps]             : PtrBitMap[num_bitmaps]
///   [4 + num_bitmaps .. total_words]   : continuation_code_addrs[num_cont_code_addrs]
///
///   where `num_bitmaps = ceil(num_local_env_vars_stack / (sizeof(PtrBitMap) * 8))`.
///
pub(crate) struct ContinuationInfo<'a> {
    common_info: CommonFrameInfo<'a>,

    // number of its local environment variables pushed onto the stack;
    num_local_env_vars_stack: &'a usize,

    // number of addresses to continuation code
    num_cont_code_addrs: &'a usize,

    // ceil(`num_local_env_vars_stack` / `PtrBitMap::BITS`) bitmaps
    ptr_bitmaps: &'a [PtrBitMap],

    // `num_cont_code_addrs` addresses to continuation code
    cont_code_addrs: &'a [usize],
}

impl<'a> ContinuationInfo<'a> {
    pub fn from_mem(buf: &'a [usize]) -> Self {
        assert!(buf.len() >= 4);
        let common_info = CommonFrameInfo::from_mem(&buf[..]);
        assert!(matches!(
            common_info.frame_type,
            StackFrameType::Continuation
        ));
        let sz_words_header = CommonFrameInfo::size_words();
        let num_local_env_vars_stack = &buf[sz_words_header];
        let num_cont_code_addrs = &buf[sz_words_header + 1];
        let num_bitmaps = num_local_env_vars_stack.div_ceil(PtrBitMap::BITS);
        let len_payload = num_bitmaps + num_cont_code_addrs;
        let total_words = sz_words_header + 2 + len_payload;
        assert!(total_words <= buf.len());

        let bitmaps_end = sz_words_header + 2 + num_bitmaps;
        let bitmaps_raw = &buf[sz_words_header + 2..bitmaps_end];
        // notes
        // - `PtrBitMap` is `#[repr(transparent)]` over `usize`, so:
        //   `&'a [usize]` has identical layout and alignment as `&'a [PtrBitMap]`
        let ptr_bitmaps = unsafe {
            std::slice::from_raw_parts(bitmaps_raw.as_ptr().cast::<PtrBitMap>(), num_bitmaps)
        };
        let cont_code_addrs = &buf[bitmaps_end..total_words];

        Self {
            common_info,
            num_local_env_vars_stack,
            num_cont_code_addrs,
            ptr_bitmaps,
            cont_code_addrs,
        }
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        let sz_common = CommonFrameInfo::size_words();
        let num_local_env_vars_stack = unsafe { &*ptr.add(sz_common).as_ptr() };
        let num_cont_code_addrs = unsafe { &*ptr.add(sz_common + 1).as_ptr() };
        let num_bitmaps = num_local_env_vars_stack.div_ceil(PtrBitMap::BITS);
        let len_payload = num_bitmaps + num_cont_code_addrs;
        let total_words = sz_common + 2 + len_payload;
        let buf = unsafe { std::slice::from_raw_parts(ptr.as_ptr(), total_words) };
        Self::from_mem(buf)
    }
    pub fn get_num_local_env_vars(&self) -> usize {
        *self.num_local_env_vars_stack
    }
    pub fn bitmap_idx_is_ptr(&self, idx: usize) -> bool {
        debug_assert!(idx < *self.num_local_env_vars_stack);
        let word_idx = idx / PtrBitMap::BITS;
        let bit_idx = idx % PtrBitMap::BITS;
        self.ptr_bitmaps[word_idx].is_ptr(bit_idx)
    }
    pub fn num_bitmaps(&self) -> usize {
        self.ptr_bitmaps.len()
    }
    pub fn get_num_cont(&self) -> usize {
        *self.num_cont_code_addrs
    }
    pub fn get_cont_at(&self, idx: usize) -> NonNull<usize> {
        debug_assert!(idx < *self.num_cont_code_addrs);
        NonNull::new(self.cont_code_addrs[idx] as *mut usize).unwrap()
    }
    pub fn size_words(&self) -> usize {
        // 2 for `num_local_env_vars_stack` and `num_cont_code_addrs` fields
        CommonFrameInfo::size_words() + 2 + self.ptr_bitmaps.len() + self.cont_code_addrs.len()
    }
    // [todo] builders
}

#[repr(u64)]
enum TyClosure {
    Fun,         // function expecting arguments
    Unevaluated, // updatable closure / thunk
    PAP,         // function that is unsaturated with arguments than it is expected (in WHNF)
    Cons,        // data constructor (in WHNF)
    Blackhole,   // indicates an updatable closure is currently being evaluated
}

/// reference to the memory region storing byte code of the closure
#[repr(C)]
pub(crate) struct CodeRegionPtr(pub NonNull<u8>);

/// todo: compress this / pack this into header of frame
#[repr(usize)]
#[derive(Copy, Clone, Eq, PartialEq)]
pub(crate) enum StackFrameType {
    Application = 0,
    Continuation,
    Update,
    End, // enqueued as the first item on the stack
}

const _: () = assert!(std::mem::size_of::<StackFrameType>() % std::mem::size_of::<usize>() == 0);

impl<'a> TryFrom<&'a usize> for StackFrameType {
    type Error = ();
    fn try_from(v: &'a usize) -> Result<Self, Self::Error> {
        const APPLICATION: usize = StackFrameType::Application as usize;
        const CONTINUATION: usize = StackFrameType::Continuation as usize;
        const UPDATE: usize = StackFrameType::Update as usize;
        const END: usize = StackFrameType::End as usize;
        match *v {
            APPLICATION => Ok(Self::Application),
            CONTINUATION => Ok(Self::Continuation),
            UPDATE => Ok(Self::Update),
            END => Ok(Self::End),
            _ => Err(()),
        }
    }
}

/// the application frame needs to keep track of excess arguments
///
/// triggered by:
/// - prior to function application, when there are excess arguments provided to the function;
///   this is done at callsite by the caller via a helper function for the arity checking
///
/// actions:
/// - push application frame containing:
///   - excess arguments
///
/// consumed by:
/// - an eventual Return where the returned objection is a function / PAP finds
///   the application frame; we then perform the usual arity checking logic
///   which can possibly recursively trigger another application frame
///
/// notes:
///   general logic of arity checking:
///   - if arity check finds exact number of arguments as what the closure expects:
///     - move arguments to be applied with function entry code, and pop the
///       the application frame off the stack
///   - if arity check finds undersaturation of arguments to the closure:
///     - create a partial application (PAP) closure on the heap;
///     - move all existing arguments of the application frame into the PAP's
///       payload area; pop the application frame off the stack; finally
///       return the PAP closure (in a designated register by return convention)
///   - if arity check finds oversaturation of arguments to the closure:
///     - adjust the application frame to encode only remaining arguments; prepare
///       the used arguments for function application depending on calling
///       convention and jump to the entry code of the function
pub(crate) struct ApplicationFrame<'stack, 'info> {
    // zero-copy view of application frame info living in `'info` memory region
    app_info: ApplicationInfo<'info>,

    // arguments
    args: &'stack mut [usize],
}

impl<'stack, 'info> ApplicationFrame<'stack, 'info> {
    pub unsafe fn from_mem(mem: &'stack mut [usize]) -> Self {
        assert!(mem.len() >= FRAME_INFO_HEADER_WORDS);
        let (header, rest) = mem.split_at_mut(FRAME_INFO_HEADER_WORDS);
        let app_info_ptr = NonNull::new(header[0] as *mut usize).unwrap();
        let app_info = unsafe { ApplicationInfo::from_raw_ptr(app_info_ptr) };
        let num_args = app_info.get_num_args();
        assert!(num_args <= rest.len());
        Self {
            app_info,
            args: &mut rest[0..num_args],
        }
    }
    pub fn app_info(&self) -> &ApplicationInfo<'info> {
        &self.app_info
    }
    pub fn args(&self) -> &[usize] {
        self.args
    }
    pub fn args_mut(&mut self) -> &mut [usize] {
        self.args
    }
    pub fn size_words(&self) -> usize {
        FRAME_INFO_HEADER_WORDS + self.args.len()
    }
}

pub(crate) struct ApplicationInfo<'info> {
    common_info: CommonFrameInfo<'info>,

    // number of its associated arguments pushed onto the stack;
    num_args: &'info usize,

    // ceil(`num_args` / `PtrBitMap::BITS`) bitmaps
    ptr_bitmaps: &'info [PtrBitMap],
}

impl<'info> ApplicationInfo<'info> {
    pub fn from_mem(buf: &'info [usize]) -> Self {
        let common_info = CommonFrameInfo::from_mem(&buf[..]);
        assert!(CommonFrameInfo::size_words() + 1 <= buf.len());
        assert!(matches!(
            common_info.frame_type,
            StackFrameType::Application
        ));
        let sz_words_header = CommonFrameInfo::size_words();
        let num_args = &buf[sz_words_header];
        let num_bitmaps = num_args.div_ceil(PtrBitMap::BITS);

        let bitmaps_end = sz_words_header + 1 + num_bitmaps;
        assert!(bitmaps_end <= buf.len());
        let bitmaps_raw = &buf[sz_words_header + 1..bitmaps_end];
        // notes
        // - `PtrBitMap` is `#[repr(transparent)]` over `usize`, so:
        //   `&'info [usize]` has identical layout and alignment as `&'info [PtrBitMap]`
        let ptr_bitmaps = unsafe {
            std::slice::from_raw_parts(bitmaps_raw.as_ptr().cast::<PtrBitMap>(), num_bitmaps)
        };

        Self {
            common_info,
            num_args,
            ptr_bitmaps,
        }
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        let sz_common = CommonFrameInfo::size_words();
        let num_args = unsafe { &*ptr.add(sz_common).as_ptr() };
        let num_bitmaps = num_args.div_ceil(PtrBitMap::BITS);
        let total_words = sz_common + 1 + num_bitmaps;
        let buf = unsafe { std::slice::from_raw_parts(ptr.as_ptr(), total_words) };
        Self::from_mem(buf)
    }
    pub fn common_info(&self) -> &CommonFrameInfo<'info> {
        &self.common_info
    }
    pub fn get_num_args(&self) -> usize {
        *self.num_args
    }
    pub fn bitmap_idx_is_ptr(&self, idx: usize) -> bool {
        debug_assert!(idx < *self.num_args);
        let word_idx = idx / PtrBitMap::BITS;
        let bit_idx = idx % PtrBitMap::BITS;
        self.ptr_bitmaps[word_idx].is_ptr(bit_idx)
    }
    pub fn num_bitmaps(&self) -> usize {
        self.ptr_bitmaps.len()
    }
    pub fn size_words(&self) -> usize {
        // 1 for `num_args` field
        CommonFrameInfo::size_words() + 1 + self.ptr_bitmaps.len()
    }
}

/// This needs to store information of addresses to continuation code
/// corresponding to alternatives of a case expression;
/// This also needs to store information of captured local variables that are
/// used by continuations (including encoding which one are pointers).
///
/// We can encode the layout information of code entry points and live variables
/// using an indirection to a continuation info table which can be
/// stored in static lifetime memory region.
///
/// Dynamic runtime values of the live variables and a pointer to the
/// continuation table info are stored in the Continuation Frame.
///
/// triggered by:
/// - start of evaluation of case expression
///
/// actions:
/// - push continuation frame containing:
///   - local env variables used by the continuation (determined at compile time)
///     added to the stack
///   - address / pointer to continuation info table
///
/// consumed by:
/// - an eventual return to the continuation when the frame is popped
///
/// layout on the stack:
///   [0] : pointer to contiguous `ContinuationInfo` layout in info memory
///   [1 .. 1 + n_vars] : captured live variables used by continuations
pub(crate) struct ContinuationFrame<'stack, 'info> {
    // zero-copy view of continuation info living in another memory region
    cont_info: ContinuationInfo<'info>,

    // variables used by continuations (stored on the stack)
    live_vars: &'stack mut [usize],
}

impl<'stack, 'info> ContinuationFrame<'stack, 'info> {
    pub unsafe fn from_mem(mem: &'stack mut [usize]) -> Self {
        assert!(mem.len() >= FRAME_INFO_HEADER_WORDS);
        let (header, rest) = mem.split_at_mut(FRAME_INFO_HEADER_WORDS);
        let cont_info_ptr = NonNull::new(header[0] as *mut usize).unwrap();
        let cont_info = unsafe { ContinuationInfo::from_raw_ptr(cont_info_ptr) };
        let num_vars = cont_info.get_num_local_env_vars();
        assert!(rest.len() >= num_vars);
        let live_vars = &mut rest[..num_vars];
        Self {
            cont_info,
            live_vars,
        }
    }
    pub fn cont_info(&self) -> &ContinuationInfo<'info> {
        &self.cont_info
    }
    pub fn live_vars(&self) -> &[usize] {
        self.live_vars
    }
    pub fn live_vars_mut(&mut self) -> &mut [usize] {
        self.live_vars
    }
    pub fn size_words(&self) -> usize {
        FRAME_INFO_HEADER_WORDS + self.live_vars.len()
    }
}

/// this needs to store the address (on the heap) of the thunk/updateable closure
///
/// triggered by:
/// - thunk / updatable closure is entered for the first time where entry code
///   of the thunk does the push of the update frame onto the stack
///
/// actions:
/// - frame containing the address of the thunk in the heap
///
/// consumed by:
/// - a return; read address of the thunk and overwrite the thunk with an
///   indirection closure (code jumps to the target closure of evaluated result)
/// layout on the stack:
///   [0] : pointer to contiguous `UpdateInfo` layout in `'info` memory region
///   [1] : address to the updatable closure (thunk) on the heap
pub(crate) struct UpdateFrame<'stack, 'info> {
    // zero-copy view of update frame info living in `'info` memory region
    update_info: UpdateInfo<'info>,

    // address to the updatable closure on the heap (stored on the stack)
    addr_updatable_closure: &'stack mut usize,
}

impl<'stack, 'info> UpdateFrame<'stack, 'info> {
    pub unsafe fn from_mem(mem: &'stack mut [usize]) -> Self {
        assert!(mem.len() >= FRAME_INFO_HEADER_WORDS + 1);
        let (header, rest) = mem.split_at_mut(FRAME_INFO_HEADER_WORDS);
        let update_info_ptr = NonNull::new(header[0] as *mut usize).unwrap();
        let update_info = unsafe { UpdateInfo::from_raw_ptr(update_info_ptr) };
        let addr_updatable_closure = &mut rest[0];
        Self {
            update_info,
            addr_updatable_closure,
        }
    }
    pub fn update_info(&self) -> &UpdateInfo<'info> {
        &self.update_info
    }
    pub fn addr_updatable_closure(&self) -> NonNull<usize> {
        NonNull::new(*self.addr_updatable_closure as *mut usize).unwrap()
    }
    pub fn addr_updatable_closure_mut(&mut self) -> &mut usize {
        self.addr_updatable_closure
    }
    pub fn size_words(&self) -> usize {
        FRAME_INFO_HEADER_WORDS + 1
    }
}

/// layout:
///   [0..2] : common frame info: [usize; 2]
///   [2]    : ptr_bitmap: PtrBitMap (1-bit field for the thunk pointer payload)
pub(crate) struct UpdateInfo<'info> {
    common_info: CommonFrameInfo<'info>,

    // single bitmap word (1 bit field for the thunk pointer payload)
    ptr_bitmap: &'info PtrBitMap,
}

impl<'info> UpdateInfo<'info> {
    pub fn from_mem(buf: &'info [usize]) -> Self {
        let sz_words_header = CommonFrameInfo::size_words();
        let total_words = sz_words_header + 1;
        assert!(total_words <= buf.len());
        let common_info = CommonFrameInfo::from_mem(&buf[..]);
        assert!(matches!(common_info.frame_type, StackFrameType::Update));

        // notes
        // - `PtrBitMap` is `#[repr(transparent)]` over `usize`, so:
        //   `&'info usize` has identical layout and alignment as `&'info PtrBitMap`
        let ptr_bitmap = unsafe { &*(&buf[sz_words_header] as *const usize).cast::<PtrBitMap>() };
        debug_assert!(ptr_bitmap.is_ptr(0));

        Self {
            common_info,
            ptr_bitmap,
        }
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        let total_words = CommonFrameInfo::size_words() + 1;
        let buf = unsafe { std::slice::from_raw_parts(ptr.as_ptr(), total_words) };
        Self::from_mem(buf)
    }
    pub fn common_info(&self) -> &CommonFrameInfo<'info> {
        &self.common_info
    }
    pub fn bitmap_idx_is_ptr(&self, idx: usize) -> bool {
        debug_assert!(idx == 0);
        self.ptr_bitmap.is_ptr(idx)
    }
    pub fn num_bitmaps(&self) -> usize {
        1
    }
    pub fn size_words(&self) -> usize {
        // 1 for `ptr_bitmap` field
        CommonFrameInfo::size_words() + 1
    }
}

/// sentinel frame pushed as the first item on the stack to mark stack termination
///
/// layout on the stack:
///   [0] : pointer to contiguous `EndInfo` layout in `'info` memory region
pub(crate) struct EndFrame<'info> {
    // zero-copy view of end frame info living in `'info` memory region
    end_info: EndInfo<'info>,
}

impl<'info> EndFrame<'info> {
    pub unsafe fn from_mem(mem: &[usize]) -> Self {
        assert!(mem.len() >= FRAME_INFO_HEADER_WORDS);
        let end_info_ptr = NonNull::new(mem[0] as *mut usize).unwrap();
        let end_info = unsafe { EndInfo::from_raw_ptr(end_info_ptr) };
        Self { end_info }
    }
    pub fn end_info(&self) -> &EndInfo<'info> {
        &self.end_info
    }
    pub fn size_words(&self) -> usize {
        FRAME_INFO_HEADER_WORDS
    }
}

/// layout:
///   [0..2] : common frame info: [usize; 2]
pub(crate) struct EndInfo<'info> {
    common_info: CommonFrameInfo<'info>,
}

impl<'info> EndInfo<'info> {
    pub fn from_mem(buf: &'info [usize]) -> Self {
        let total_words = CommonFrameInfo::size_words();
        assert!(total_words <= buf.len());
        let common_info = CommonFrameInfo::from_mem(&buf[..]);
        assert!(matches!(common_info.frame_type, StackFrameType::End));
        Self { common_info }
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        let total_words = CommonFrameInfo::size_words();
        let buf = unsafe { std::slice::from_raw_parts(ptr.as_ptr(), total_words) };
        Self::from_mem(buf)
    }
    pub fn common_info(&self) -> &CommonFrameInfo<'info> {
        &self.common_info
    }
    pub fn num_bitmaps(&self) -> usize {
        0
    }
    pub fn size_words(&self) -> usize {
        CommonFrameInfo::size_words()
    }
}

/// this is kept in the heap
#[repr(C)]
struct Closure {
    // pointer to its metadata / layout info located in a static memory region
    info: NonNull<InfoTable>,

    // used for GC
    // todo: pack this fwd pointer into header instead
    fwd_ptr: Option<usize>,

    // force alignment to word
    _align: [usize; 0],
    //
    // actual closure payload then follows
    //
    // for example, PAP:
    //   [free_variable: n_free_vars],
    //   func_closure_ptr
    //   n_args_applied
    //   n_args_remaining // arity of PAP
    //   [arg_applied: n_args_applied],
    //
    // for Fun:
    //   [free_variable: n_free_vars],
    //   [arg_applied: n_args_applied],
}

impl Closure {
    pub fn get_info_addr(&self) -> NonNull<InfoTable> {
        self.info
    }
    pub fn get_closure_header_sz_bytes(&self) -> usize {
        std::mem::size_of::<Closure>()
    }
    /// get the entire size of the current closure occupying the heap
    pub fn get_closure_sz_bytes(&self) -> usize {
        self.get_closure_header_sz_bytes() + unsafe { self.info.as_ref().payload_sz_bytes() }
    }
    pub fn get_payload_count(&self) -> usize {
        unsafe { self.info.as_ref().payload_count() }
    }
    /// user needs to make sure idx is within number of total payloads as indicated in the info table
    pub fn get_payload_field_addr(this: NonNull<Self>, idx: usize) -> *mut u8 {
        let addr_payload_start =
            this.addr().get() + unsafe { this.as_ref() }.get_closure_header_sz_bytes();

        let ptr_payload_start = this
            .with_addr(std::num::NonZero::new(addr_payload_start).unwrap())
            .cast::<usize>();

        unsafe { ptr_payload_start.add(idx).as_ptr().cast::<u8>() }
    }
}

impl gc::ManagedObj for Closure {
    fn new(_sz_bytes: usize) -> Self {
        todo!();
    }
    fn get_fwd_addr(&self) -> Option<usize> {
        self.fwd_ptr
    }
    fn set_forwarding_addr(&mut self, dest_addr: usize) {
        self.fwd_ptr.replace(dest_addr);
    }
    fn get_num_payload(&self) -> usize {
        self.get_payload_count()
    }
    /// returns the total number of bytes of the object (includes the payload)
    fn get_obj_sz_bytes(&self) -> usize {
        self.get_closure_sz_bytes()
    }
    unsafe fn get_payload_ptr_field(this: NonNull<Closure>, idx: usize) -> Option<*mut *mut u8> {
        if !InfoTable::bitmap_idx_is_ptr(unsafe { this.as_ref().info }, idx) {
            return None;
        }
        // do another cast since it's a pointer field
        let ptr_field_addr: *mut *mut u8 =
            Closure::get_payload_field_addr(this, idx).cast::<*mut u8>();
        Some(ptr_field_addr)
    }
}

/// VM opcodes
///
/// dynamic runtime values are expected to be accessed via the stack/registers
/// at runtime
///
/// using usize for simplicity
#[repr(usize)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ByteCode {
    // --
    // unboxed Int64# arithmetic
    Int64Add,
    Int64Sub,
    Int64Mul,
    Int64Div,
    Int64Neg,
    // unboxed comparisons (returns a static Bool ptr)
    Int64Eq,
    Int64Lt,
    Int64Le,
    Int64Gt,
    Int64Ge,

    // --
    // unboxed Float64# arithmetic
    Float64Add,
    Float64Sub,
    Float64Mul,
    Float64Div,
    Float64Neg,
    // unboxed comparisons (returns a static Bool ptr)
    Float64Eq,
    Float64Lt,
    Float64Le,
    Float64Gt,
    Float64Ge,

    // --
    // unboxed Bytes# comparisons (returns a static Bool ptr)
    //
    // this needs an address and length info
    BytesEq,
    BytesLt,
    BytesLe,
    BytesGt,
    BytesGe,

    // --
    // unboxed numeric conversions
    Float64FromInt64,
    Int64FromFloat64,

    // --
    // control & traps

    // compile-time immediate operand: [target_pc: usize]
    Jump,

    // compile-time immediate operands: [target_pc: usize]
    // pop static Bool ptr; jump if Bool.False
    JumpIfFalse,

    // error trap
    FailMatch,

    // --
    // STG evaluation & continuations

    // used when case expression is encountered
    //
    // compile-time immediate operands: [cont_id: usize, n_scrut: usize]
    // - cont_id: index into static ContInfo (return vector & saved alt-local layout)
    // - n_scrut: count of top stack locals preserved above the new frame for scrutinee eval
    //
    // [todo]: continuation info structure
    PushContinuation,

    // closure's code may:
    // - create UpdateFrame when a thunk is encountered
    // - returns when WHNF value is encountered such as Cons and PAP/function
    //   when there is no application frame
    EnterClosure,

    // function call / application
    //
    // using the eval / apply approach where we check at callsite the arity
    // check:
    // - exact: enter function with exact arguments (no Application Frame required)
    // - over: create a Application Frame in order to store excess arguments
    // - under: dynamically create a partial application (PAP)
    //
    // arity is queried via info table of the closure (or in the dynamic payload
    // for PAP)
    //
    // we store meta info about the excess arguments when new Application Frame
    // is required; this is used by the garbage collector for memory management
    //
    // compile-time immediate operands: [n_args: usize, ptr_bitmap: [usize; w], args: [usize; n_args]]
    //   w = ceil(n_args / usize::BITS);
    // note: bitmaps are stored in `ApplicationInfo` (referenced by `ApplicationFrame`)
    Apply,

    // return closure address
    //
    // store the address into a designated register
    ReturnAddr,

    // return unboxed primitive scalar
    //
    // store the primitive value into a designated register
    ReturnPrim,

    // --
    // heap & closures (note: PAP is created dynamically inside EnterClosure)

    // can be triggered by let expression
    //
    // compile-time immediate operands: [info_id: usize]
    // identifying the info table for the closure
    HeapAllocClosure,

    // compile-time immediate operands: [slot: usize]
    PopulateClosure,

    // push fields of top Cons onto active window of the current frame that contains locals/temporaries
    UnpackCons,

    // --
    // locals & constants

    // compile-time immediate operand: [val: i64] (inline 64-bit word in code_region)
    PushIntImm,

    // compile-time immediate operand: [val: f64] (inline 64-bit word in code_region)
    PushFloatImm,

    // compile-time immediate operands: [lit_id: usize]
    PushBytes,

    // compile-time immediate operands: [glob_id: usize]
    // eg: nullary Cons, constant applicative form
    PushGlobal,

    // compile-time immediate operands: [slot: usize]
    // copy from a relative offset to the current frame to the top of the stack
    PushLocal,

    // --
    // registers -> stack

    // push closure address from `regs.ptr` onto the stack
    PushRegPtr,

    // push unboxed Int64# from `regs.prim_i64` onto the stack
    PushRegInt,

    // push unboxed Float64# from `regs.prim_f64` onto the stack
    PushRegFloat,
}
