//! this file contains some internal constructs for the runtime
//!
//! [WIP] need to consider:
//! - stack item layout
//! - heap region
//! - closure layout
//!   - data payload
//!   - code pointer
//! - indirection closure
//! - PAP closure
//! - co-design and modify GC interface
//! - byte code design
//!
//! calling convention:
//! - registers for closure applications
//! - stack for STG frames
//! - we will use a convention for return where the value is returned via a
//!   dedicated register regs[0]; it is also the active closure on entry
//! - regs[1..] holds arguments for applications, and also holds live vars
//!   used by continuations
//! - we will use apply/eval convention: call site takes care of arity checking
//!   when calling function/closure
#![expect(dead_code, reason = "WIP STG runtime constructs")]

use std::ptr::NonNull;

use crate::runtime::gc;

pub(crate) fn aligned_ptr<T>(word: usize) -> NonNull<T> {
    NonNull::new(word as *mut T)
        .filter(|p| p.is_aligned())
        .expect("expected non-null aligned pointer")
}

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
    /// keeps the top `keep` words and drops `drop` words directly beneath (logically) them
    pub fn slide(&mut self, keep: usize, drop: usize) {
        assert!(keep + drop <= self.len(), "stack underflow");
        let start = self.sp as usize;
        // handles overlapping ranges of src and dest
        self.mem.copy_within(start..start + keep, start + drop);
        // stack grows downward, so sliding shrinks the stack upward
        self.sp += drop as isize;
    }
    /// insert words below current top keep words on the stack
    ///
    /// before:
    ///   sp -> [ top_0 .. top_{keep-1} | remaining... ]
    /// after:
    ///   sp -> [ top_0 .. top_{keep-1} | words[0..n] | remaining... ]
    ///
    /// useful for inserting frame header in front of existing arguments
    /// on top of the stack
    pub fn insert_below(&mut self, keep: usize, words: &[usize]) {
        let n = words.len();
        assert!(keep <= self.len(), "stack underflow");
        assert!(self.sp >= n as isize, "not enough space in stack");
        let old_sp = self.sp as usize;
        let new_sp = old_sp - n;
        self.mem.copy_within(old_sp..old_sp + keep, new_sp);
        self.mem[new_sp + keep..old_sp + keep].copy_from_slice(words);
        self.sp = new_sp as isize;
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
        let info_ptr = aligned_ptr(self.mem[self.sp as usize]);
        unsafe { CommonFrameInfo::frame_type_from_raw_ptr(info_ptr) }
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
    /// Walks stacked frames starting at sp (which must point to a valid stack
    /// frame at GC safepoints) and emits every live heap-pointer slot address.
    pub unsafe fn visit_frame_ptr_roots(&mut self, visit: impl FnMut(*mut usize)) {
        unsafe {
            visit_stack_slice_ptr_roots(self.top_slice_mut(), visit);
        }
    }
}

/// scan the stack to collect pointers into the heap
pub(crate) unsafe fn visit_stack_slice_ptr_roots(
    mut cursor: &mut [usize],
    mut visit: impl FnMut(*mut usize),
) {
    while !cursor.is_empty() {
        let info_ptr = aligned_ptr(cursor[0]);
        let common_info = unsafe { CommonFrameInfo::from_raw_ptr(info_ptr) };

        let frame_words = if common_info.frame_type() == StackFrameType::Application {
            let mut frame = unsafe { ApplicationFrame::from_mem(cursor) };
            let words = frame.size_words();
            frame.visit_ptr_slots(&mut visit);
            words
        } else {
            let words = FRAME_INFO_HEADER_WORDS + common_info.num_payload_words();
            unsafe {
                common_info.visit_ptr_slots(&mut cursor[FRAME_INFO_HEADER_WORDS..words], &mut visit)
            };
            words
        };

        if common_info.frame_type() == StackFrameType::End {
            break;
        }
        // advance
        cursor = &mut cursor[frame_words..];
    }
}

/// virtual registers for active block locals, arguments, and return values
/// todo: configure this size and let compiler handle spilling to a dedicated
/// frame on the stack, but we'll use a practically large enough size for MVP
pub(crate) const NUM_REGS: usize = 128;

pub(crate) struct Regs(pub [usize; NUM_REGS]);

impl Regs {
    pub fn new() -> Self {
        Self([0; NUM_REGS])
    }
}

impl std::ops::Deref for Regs {
    type Target = [usize; NUM_REGS];
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for Regs {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

/// static memory region for long lived objects
pub(crate) struct MemStatic(pub Vec<u8>);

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

    pub fn slice_from_words(words: &[usize]) -> &[Self] {
        unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<Self>(), words.len()) }
    }
    /// provide the `visit` function with all addresses of pointer slots
    /// in `slots` region based on pointer bitmaps, where the `slots` region
    /// is intended to be part of the stack frame payload region that is
    /// associated with the pointer bitmaps
    pub unsafe fn visit_ptr_slots(
        bitmaps: &[Self],
        slots: &mut [usize],
        mut visit: impl FnMut(*mut usize),
    ) {
        let num_slots = slots.len();
        let base_ptr = slots.as_mut_ptr();
        for (word_idx, bitmap) in bitmaps.iter().enumerate() {
            let mut bits = bitmap.bitmap;
            let base_slot = word_idx * Self::BITS;
            while bits != 0 {
                // get the least significant bit position that is set to 1
                let slot_idx = base_slot + bits.trailing_zeros() as usize;
                debug_assert!(slot_idx < num_slots);
                visit(unsafe { base_ptr.add(slot_idx) });
                // mask out the least significant bit that is set to 1
                bits &= bits - 1;
            }
        }
    }
    pub fn is_ptr(&self, idx: usize) -> bool {
        debug_assert!(idx < Self::BITS);
        self.bitmap & (1usize << idx) != 0
    }
    pub fn idx_is_ptr(bitmaps: &[Self], idx: usize) -> bool {
        let word_idx = idx / Self::BITS;
        let bit_idx = idx % Self::BITS;
        bitmaps[word_idx].is_ptr(bit_idx)
    }
}

/// structure shared by all frame info tables and meant to be used as a view
/// of the underlying memory
///
/// the purpose of sharing is to enable a uniform layout for runtime GC
#[repr(C)]
struct FrameInfoCommonHeader {
    frame_type: StackFrameType,
    // [reserved/todo] meant to contain machine instructions instead of the VM
    // doing the interpretation; this is a placeholder for now and will not be
    // dereferenced
    entry_code_addr: NonNull<usize>,
    // number of stack payload words immediately following the info-table pointer word
    num_payload_words: usize,
}

impl FrameInfoCommonHeader {
    const WORDS: usize = std::mem::size_of::<Self>() / std::mem::size_of::<usize>();

    unsafe fn from_raw_ptr<'a>(ptr: NonNull<usize>) -> &'a Self {
        debug_assert!(StackFrameType::try_from(unsafe { &*ptr.as_ptr() }).is_ok());
        debug_assert_ne!(unsafe { *ptr.add(1).as_ptr() }, 0);
        unsafe { &*ptr.cast::<Self>().as_ptr() }
    }
}

const _: () = assert!(
    std::mem::size_of::<FrameInfoCommonHeader>() == 3 * std::mem::size_of::<usize>()
        && std::mem::align_of::<FrameInfoCommonHeader>() == std::mem::align_of::<usize>()
);

/// view shared by all frame info tables
///   [0..3]     : FrameInfoCommonHeader { frame_type, entry_code_addr, num_payload_words }
///   [3..3 + w] : PtrBitMap[w], where w = ceil(num_payload_words / PtrBitMap::BITS)
pub(crate) struct CommonFrameInfo<'a> {
    header: &'a FrameInfoCommonHeader,
    ptr_bitmaps: &'a [PtrBitMap],
}

pub(crate) const FRAME_INFO_HEADER_WORDS: usize = 1;

impl<'a> CommonFrameInfo<'a> {
    pub fn from_mem(buf: &'a [usize]) -> Self {
        assert!(buf.len() >= FrameInfoCommonHeader::WORDS);
        debug_assert!(StackFrameType::try_from(&buf[0]).is_ok());
        let header = unsafe { &*buf.as_ptr().cast::<FrameInfoCommonHeader>() };
        let num_bitmaps = header.num_payload_words.div_ceil(PtrBitMap::BITS);
        let bitmaps_raw =
            &buf[FrameInfoCommonHeader::WORDS..FrameInfoCommonHeader::WORDS + num_bitmaps];
        let ptr_bitmaps = PtrBitMap::slice_from_words(bitmaps_raw);
        CommonFrameInfo {
            header,
            ptr_bitmaps,
        }
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        let header = unsafe { FrameInfoCommonHeader::from_raw_ptr(ptr) };
        let num_bitmaps = header.num_payload_words.div_ceil(PtrBitMap::BITS);
        let bitmaps_ptr = unsafe {
            ptr.add(FrameInfoCommonHeader::WORDS)
                .as_ptr()
                .cast::<PtrBitMap>()
        };
        let ptr_bitmaps = unsafe { std::slice::from_raw_parts(bitmaps_ptr, num_bitmaps) };
        CommonFrameInfo {
            header,
            ptr_bitmaps,
        }
    }
    pub unsafe fn frame_type_from_raw_ptr(ptr: NonNull<usize>) -> StackFrameType {
        unsafe { FrameInfoCommonHeader::from_raw_ptr(ptr).frame_type }
    }
    pub unsafe fn num_payload_words_from_raw_ptr(ptr: NonNull<usize>) -> usize {
        unsafe { FrameInfoCommonHeader::from_raw_ptr(ptr).num_payload_words }
    }
    pub fn entry_code_addr(&self) -> NonNull<usize> {
        self.header.entry_code_addr
    }
    pub fn frame_type(&self) -> StackFrameType {
        self.header.frame_type
    }
    pub fn num_payload_words(&self) -> usize {
        self.header.num_payload_words
    }
    pub fn num_bitmaps(&self) -> usize {
        self.ptr_bitmaps.len()
    }
    /// used for collecting root pointers for GC
    ///
    /// note: user is expected to provide correct payload region of the frame
    pub unsafe fn visit_ptr_slots(&self, payload: &mut [usize], visit: impl FnMut(*mut usize)) {
        debug_assert_eq!(payload.len(), self.header.num_payload_words);
        unsafe { PtrBitMap::visit_ptr_slots(self.ptr_bitmaps, payload, visit) };
    }
    pub fn bitmap_idx_is_ptr(&self, idx: usize) -> bool {
        debug_assert!(idx < self.header.num_payload_words);
        PtrBitMap::idx_is_ptr(self.ptr_bitmaps, idx)
    }
    pub fn size_words(&self) -> usize {
        FrameInfoCommonHeader::WORDS + self.ptr_bitmaps.len()
    }
}

/// This stores layout info of live variables (used by continuation) in the
/// Continuation Frame, and the addresses to code entry points of continuations.
///
/// layout:
///   [0..3 + num_bitmaps]                                       : CommonFrameInfo (where num_payload_words = num_local_env_vars_stack)
///   [3 + num_bitmaps]                                          : num_cont_code_addrs: usize
///   [4 + num_bitmaps .. 4 + num_bitmaps + num_cont_code_addrs] : cont_code_addrs[num_cont_code_addrs]
///
///   where num_bitmaps = ceil(num_local_env_vars_stack / PtrBitMap::BITS).
pub(crate) struct ContinuationInfo<'a> {
    // a view of common frame data
    common_info: CommonFrameInfo<'a>,

    // continuation code entry addresses
    cont_code_addrs: &'a [usize],
}

impl<'a> ContinuationInfo<'a> {
    pub fn from_mem(buf: &'a [usize]) -> Self {
        let common_info = CommonFrameInfo::from_mem(buf);
        debug_assert_eq!(common_info.frame_type(), StackFrameType::Continuation);
        let tail_start = common_info.size_words();
        let num_cont = buf[tail_start];
        let cont_code_addrs = &buf[tail_start + 1..tail_start + 1 + num_cont];

        Self {
            common_info,
            cont_code_addrs,
        }
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        let common_info = unsafe { CommonFrameInfo::from_raw_ptr(ptr) };
        debug_assert_eq!(common_info.frame_type(), StackFrameType::Continuation);
        let tail_ptr = unsafe { ptr.add(common_info.size_words()).as_ptr() };
        let num_cont = unsafe { *tail_ptr };
        let cont_code_addrs = unsafe { std::slice::from_raw_parts(tail_ptr.add(1), num_cont) };
        Self {
            common_info,
            cont_code_addrs,
        }
    }
    pub fn common_info(&self) -> &CommonFrameInfo<'a> {
        &self.common_info
    }
    pub fn get_num_local_env_vars(&self) -> usize {
        self.common_info.num_payload_words()
    }
    pub fn bitmap_idx_is_ptr(&self, idx: usize) -> bool {
        self.common_info.bitmap_idx_is_ptr(idx)
    }
    pub fn num_bitmaps(&self) -> usize {
        self.common_info.num_bitmaps()
    }
    pub fn get_num_cont(&self) -> usize {
        self.cont_code_addrs.len()
    }
    pub fn get_cont_at(&self, idx: usize) -> NonNull<usize> {
        NonNull::new(self.cont_code_addrs[idx] as *mut usize).unwrap()
    }
    pub fn size_words(&self) -> usize {
        self.common_info.size_words() + 1 + self.cont_code_addrs.len()
    }
}

#[repr(usize)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum TyClosure {
    Fun = 0,     // function expecting arguments
    Unevaluated, // updatable closure / thunk
    PAP,         // function that is unsaturated with arguments than it is expected (in WHNF)
    Cons,        // data constructor (in WHNF)
    Blackhole,   // indicates an updatable closure is currently being evaluated
    Indirection, // used for updating a thunk to point to the evaluated result
}

impl<'a> TryFrom<&'a usize> for TyClosure {
    type Error = ();
    fn try_from(v: &'a usize) -> Result<Self, Self::Error> {
        const FUN: usize = TyClosure::Fun as usize;
        const UNEVALUATED: usize = TyClosure::Unevaluated as usize;
        const PAP: usize = TyClosure::PAP as usize;
        const CONS: usize = TyClosure::Cons as usize;
        const BLACKHOLE: usize = TyClosure::Blackhole as usize;
        const INDIRECTION: usize = TyClosure::Indirection as usize;
        match *v {
            FUN => Ok(Self::Fun),
            UNEVALUATED => Ok(Self::Unevaluated),
            PAP => Ok(Self::PAP),
            CONS => Ok(Self::Cons),
            BLACKHOLE => Ok(Self::Blackhole),
            INDIRECTION => Ok(Self::Indirection),
            _ => Err(()),
        }
    }
}

/// todo: compress this / pack this into header of frame
#[repr(usize)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum StackFrameType {
    Application = 0,
    Continuation,
    Update,
    End, // enqueued as the first item on the stack
}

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

/// stack application frame that is designed to hold remaining / excess
/// arguments that are waiting to be applied in the future and also as storage
/// for arguments across a GC cycle
///
/// frame layout:
///   -- header --
///   sp[0]                : pointer to ApplicationInfo frame info table containing
///                          `total_args` and payload pointer bitmaps
///   sp[1]                : `rem_args` remaining unapplied args where
///                          1 <= rem_args <= total_args
///   -- variable length payload --
///   sp[2 .. 2 + rem_args]: rem_args number of remaining arguments, ordered left-to-right
///
/// rem_args determines how many leading arguments have already been consumed
/// (n_consumed = total_args - rem_args); the i-th remaining argument maps
/// directly to bitmap bit `n_consumed + i` where n_consumed accounts for the bit
/// offset in the pointer bitmap words
///
/// additional notes --->>
///
/// consumed by:
/// - an eventual Return where the returned closure is a function / PAP finds
///   the application frame; we then perform the usual arity checking logic
///   which can possibly recursively trigger another application frame
///
/// notes:
///   general logic of arity checking:
///   - if arity check finds exact number of arguments as what the closure expects:
///     - move arguments to be applied with function entry code, and pop the
///       application frame off the stack
///   - if arity check finds undersaturation of arguments to the closure:
///     - create a partial application (PAP) closure on the heap;
///     - move all existing arguments of the application frame into the PAP's
///       payload area; pop the application frame off the stack; finally
///       return the PAP closure (in a designated register by return convention)
///   - if arity check finds oversaturation of arguments to the closure:
///     - adjust the application frame to encode only remaining arguments; prepare
///       the used arguments for function application depending on calling
///       convention and jump to the entry code of the function
/// <<--- additional notes
pub(crate) struct ApplicationFrame<'stack, 'info> {
    // zero-copy view of application frame info living in 'info memory region
    app_info: ApplicationInfo<'info>,

    // remaining arguments
    args: &'stack mut [usize],
}

impl<'stack, 'info> ApplicationFrame<'stack, 'info> {
    // +1 for the rem_args slot
    pub const HEADER_WORDS: usize = FRAME_INFO_HEADER_WORDS + 1;

    pub fn push_header(stack: &mut Stack, app_info: usize, rem_args: usize) {
        stack.insert_below(0, &[app_info, rem_args]);
    }
    pub fn insert_header_below(
        stack: &mut Stack,
        keep_args: usize,
        app_info: usize,
        rem_args: usize,
    ) {
        stack.insert_below(keep_args, &[app_info, rem_args]);
    }
    pub fn pop_header(stack: &mut Stack) -> (usize, usize) {
        let app_info = stack.get_offset_to_sp(0);
        let rem_args = stack.get_offset_to_sp(1);
        stack.pop_n(Self::HEADER_WORDS);
        (app_info, rem_args)
    }

    pub unsafe fn from_mem(mem: &'stack mut [usize]) -> Self {
        assert!(mem.len() >= Self::HEADER_WORDS);
        let (header, rest) = mem.split_at_mut(Self::HEADER_WORDS);
        let app_info_ptr = aligned_ptr(header[0]);
        let app_info = unsafe { ApplicationInfo::from_raw_ptr(app_info_ptr) };
        let rem_args = header[1];
        let total_args = app_info.get_num_args();
        assert!(rem_args > 0 && rem_args <= total_args);
        assert!(rem_args <= rest.len());
        Self {
            app_info,
            args: &mut rest[0..rem_args],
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
        Self::HEADER_WORDS + self.args.len()
    }
    /// visits pointers in the payload
    pub fn visit_ptr_slots(&mut self, mut visit: impl FnMut(*mut usize)) {
        // use of `consumed` to skip over already consumed arguments since
        // this frame info table is shared/reused by all application frames
        // and the original total_args remains so we adjust this by calculating
        // the already consumed slots to the get remaining slots
        let consumed = self.app_info.get_num_args() - self.args.len();
        for (i, slot) in self.args.iter_mut().enumerate() {
            if self.app_info.bitmap_idx_is_ptr(consumed + i) {
                visit(slot as *mut usize);
            }
        }
    }
}

/// layout:
///   [0..3 + num_bitmaps] : CommonFrameInfo where semantically for Application:
///                          num_payload_words = total number of args
pub(crate) struct ApplicationInfo<'info> {
    common_info: CommonFrameInfo<'info>,
}

impl<'info> ApplicationInfo<'info> {
    pub fn from_mem(buf: &'info [usize]) -> Self {
        Self::from_common(CommonFrameInfo::from_mem(buf))
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        Self::from_common(unsafe { CommonFrameInfo::from_raw_ptr(ptr) })
    }
    pub fn common_info(&self) -> &CommonFrameInfo<'info> {
        &self.common_info
    }
    /// returns total number of arguments
    pub fn get_num_args(&self) -> usize {
        self.common_info.num_payload_words()
    }
    pub fn bitmap_idx_is_ptr(&self, idx: usize) -> bool {
        self.common_info.bitmap_idx_is_ptr(idx)
    }
    pub fn num_bitmaps(&self) -> usize {
        self.common_info.num_bitmaps()
    }
    pub fn size_words(&self) -> usize {
        self.common_info.size_words()
    }
    // non-public:
    fn from_common(common_info: CommonFrameInfo<'info>) -> Self {
        debug_assert_eq!(common_info.frame_type(), StackFrameType::Application);
        Self { common_info }
    }
}

/// This needs to store information of addresses to continuation code
/// corresponding to alternatives of a case expression.
///
/// This also needs to store information of captured local variables that are
/// used by continuations (including encoding which one are pointers).
///
/// The layout information of code entry points and live variables
/// is obtained via an indirection to a continuation info table which can be
/// stored in static lifetime memory region.
///
/// Dynamic runtime values of the live variables and a pointer to the
/// continuation table info are stored in the Continuation Frame.
///
/// triggered by:
/// - start of evaluation of case expression
///
/// actions:
/// - push a continuation frame onto the stack containing:
///   - local env variables used by the continuation (determined at compile time)
///   - address / pointer to continuation info table
///
/// consumed by:
/// - an eventual return to the continuation when the continuation frame is popped
///
/// layout on the stack:
///   [0] : pointer to contiguous ContinuationInfo layout in info memory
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
        let cont_info_ptr = aligned_ptr(header[0]);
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
///   indirection closure (entering the thunk now jumps to the entry code of
///   the target closure containing the evaluated result)
/// layout:
///   [0] : pointer to UpdateInfo frame info table in 'info memory region
///   [1] : address to the updatable closure (thunk) on the heap
pub(crate) struct UpdateFrame<'stack, 'info> {
    // zero-copy view of update frame info living in 'info memory region
    update_info: UpdateInfo<'info>,

    // address to the updatable closure on the heap (stored on the stack)
    addr_updatable_closure: &'stack mut usize,
}

impl<'stack, 'info> UpdateFrame<'stack, 'info> {
    pub const WORDS: usize = FRAME_INFO_HEADER_WORDS + 1;

    /// push a UpdateFrame onto the stack
    pub fn push(stack: &mut Stack, thunk: ClosurePtr) {
        stack.push_frame(Self::WORDS, |frame| {
            frame[0] = UpdateInfo::static_addr().as_ptr().expose_provenance();
            frame[1] = thunk.as_ptr().expose_provenance();
        });
    }
    pub unsafe fn from_mem(mem: &'stack mut [usize]) -> Self {
        assert!(mem.len() >= Self::WORDS);
        let (header, rest) = mem.split_at_mut(FRAME_INFO_HEADER_WORDS);
        let update_info_ptr = aligned_ptr(header[0]);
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
        Self::WORDS
    }
}

// shared static UpdateInfo table: 1 payload pointer to blackholed thunk
static UPDATE_INFO_TABLE: [usize; FrameInfoCommonHeader::WORDS + 1] =
    [StackFrameType::Update as usize, DUMMY_ENTRY_CODE, 1, 0b1];

/// layout:
///   [0..4] : CommonFrameInfo (where semantically num_payload_words = 1 for the thunk pointer)
pub(crate) struct UpdateInfo<'info> {
    common_info: CommonFrameInfo<'info>,
}

impl<'info> UpdateInfo<'info> {
    pub fn static_addr() -> NonNull<usize> {
        NonNull::from(&UPDATE_INFO_TABLE).cast::<usize>()
    }
    pub fn from_mem(buf: &'info [usize]) -> Self {
        Self::from_common(CommonFrameInfo::from_mem(buf))
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        Self::from_common(unsafe { CommonFrameInfo::from_raw_ptr(ptr) })
    }
    pub fn common_info(&self) -> &CommonFrameInfo<'info> {
        &self.common_info
    }
    pub fn bitmap_idx_is_ptr(&self, idx: usize) -> bool {
        self.common_info.bitmap_idx_is_ptr(idx)
    }
    pub fn num_bitmaps(&self) -> usize {
        self.common_info.num_bitmaps()
    }
    pub fn size_words(&self) -> usize {
        self.common_info.size_words()
    }
    // non-pub:
    fn from_common(common_info: CommonFrameInfo<'info>) -> Self {
        debug_assert_eq!(common_info.frame_type(), StackFrameType::Update);
        debug_assert_eq!(common_info.num_payload_words(), 1);
        debug_assert!(common_info.bitmap_idx_is_ptr(0));
        Self { common_info }
    }
}

/// sentinel frame pushed as the first item on the stack to mark stack
/// termination to ease handling of the main interpreter loop (where
/// we always expect a frame during normal operation)
///
/// layout on the stack:
///   [0] : pointer to contiguous EndInfo layout in 'info memory region
pub(crate) struct EndFrame<'info> {
    // zero-copy view of end frame info living in 'info memory region
    end_info: EndInfo<'info>,
}

impl<'info> EndFrame<'info> {
    pub fn push(stack: &mut Stack) {
        stack.push_frame(FRAME_INFO_HEADER_WORDS, |frame| {
            frame[0] = EndInfo::static_addr().as_ptr().expose_provenance();
        });
    }
    pub unsafe fn from_mem(mem: &[usize]) -> Self {
        assert!(mem.len() >= FRAME_INFO_HEADER_WORDS);
        let end_info_ptr = aligned_ptr(mem[0]);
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

// placeholder non-zero entry_code_addr for now (interpreter mode)
const DUMMY_ENTRY_CODE: usize = 1;

// sentinil frame with 0 payload words
static END_INFO_TABLE: [usize; FrameInfoCommonHeader::WORDS] =
    [StackFrameType::End as usize, DUMMY_ENTRY_CODE, 0];

/// layout:
///   [0..3] : CommonFrameInfo (where num_payload_words = 0)
pub(crate) struct EndInfo<'info> {
    common_info: CommonFrameInfo<'info>,
}

impl<'info> EndInfo<'info> {
    pub fn static_addr() -> NonNull<usize> {
        NonNull::from(&END_INFO_TABLE).cast::<usize>()
    }
    pub fn from_mem(buf: &'info [usize]) -> Self {
        Self::from_common(CommonFrameInfo::from_mem(buf))
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        Self::from_common(unsafe { CommonFrameInfo::from_raw_ptr(ptr) })
    }
    pub fn common_info(&self) -> &CommonFrameInfo<'info> {
        &self.common_info
    }
    pub fn num_bitmaps(&self) -> usize {
        self.common_info.num_bitmaps()
    }
    pub fn size_words(&self) -> usize {
        self.common_info.size_words()
    }
    // non-pub:
    fn from_common(common_info: CommonFrameInfo<'info>) -> Self {
        debug_assert_eq!(common_info.frame_type(), StackFrameType::End);
        debug_assert_eq!(common_info.num_payload_words(), 0);
        Self { common_info }
    }
}

/// shared structure by closure info tables, to enable uniform layout
/// for the runtime
///
/// this is meant to be used as a view of the underlying memory
#[repr(C)]
struct ClosureInfoCommonHeader {
    closure_type: TyClosure,

    // notes:
    // - interpreter mode:
    //   - code address for Fun saturated body / thunk body
    //   - placeholder for Cons / PAP / Blackhole / Indirection (VM does the
    //     dispatch by closure_type)
    // - native mode: need to have entry code pointers for all closure types
    entry_code_addr: NonNull<usize>,

    // number of payload words immediately following ClosureHeader
    //
    // for PAP: ignore this field; the payload length is stored in the closure
    num_payload_words: usize,
}

const _: () = assert!(
    std::mem::size_of::<ClosureInfoCommonHeader>() == 3 * std::mem::size_of::<usize>()
        && std::mem::align_of::<ClosureInfoCommonHeader>() == std::mem::align_of::<usize>()
);

impl ClosureInfoCommonHeader {
    const WORDS: usize = std::mem::size_of::<Self>() / std::mem::size_of::<usize>();

    unsafe fn from_raw_ptr<'a>(ptr: NonNull<usize>) -> &'a Self {
        debug_assert!(TyClosure::try_from(unsafe { &*ptr.as_ptr() }).is_ok());
        // sanity check on the entry code
        debug_assert_ne!(unsafe { *ptr.add(1).as_ptr() }, 0);
        unsafe { &*ptr.cast::<Self>().as_ptr() }
    }
}

/// header layout shared by different types of closure info tables
///
/// fields:
///   ClosureInfoCommonHeader
///   PtrBitMap[w], where w = ceil(num_payload_words / PtrBitMap::BITS)
pub(crate) struct CommonClosureInfo<'a> {
    header: &'a ClosureInfoCommonHeader,
    ptr_bitmaps: &'a [PtrBitMap],
}

impl<'a> CommonClosureInfo<'a> {
    pub fn from_mem(buf: &'a [usize]) -> Self {
        assert!(buf.len() >= ClosureInfoCommonHeader::WORDS);
        debug_assert!(TyClosure::try_from(&buf[0]).is_ok());
        debug_assert_ne!(buf[1], 0);
        let header = unsafe { &*buf.as_ptr().cast::<ClosureInfoCommonHeader>() };
        let num_bitmaps = header.num_payload_words.div_ceil(PtrBitMap::BITS);
        let bitmaps_raw =
            &buf[ClosureInfoCommonHeader::WORDS..ClosureInfoCommonHeader::WORDS + num_bitmaps];
        let ptr_bitmaps = PtrBitMap::slice_from_words(bitmaps_raw);
        Self {
            header,
            ptr_bitmaps,
        }
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        let header = unsafe { ClosureInfoCommonHeader::from_raw_ptr(ptr) };
        let num_bitmaps = header.num_payload_words.div_ceil(PtrBitMap::BITS);
        let bitmaps_ptr = unsafe {
            ptr.add(ClosureInfoCommonHeader::WORDS)
                .as_ptr()
                .cast::<PtrBitMap>()
        };
        let ptr_bitmaps = unsafe { std::slice::from_raw_parts(bitmaps_ptr, num_bitmaps) };
        Self {
            header,
            ptr_bitmaps,
        }
    }
    pub unsafe fn closure_type_from_raw_ptr(ptr: NonNull<usize>) -> TyClosure {
        unsafe { ClosureInfoCommonHeader::from_raw_ptr(ptr).closure_type }
    }
    pub unsafe fn num_payload_words_from_raw_ptr(ptr: NonNull<usize>) -> usize {
        unsafe { ClosureInfoCommonHeader::from_raw_ptr(ptr).num_payload_words }
    }
    pub fn closure_type(&self) -> TyClosure {
        self.header.closure_type
    }
    pub fn entry_code_addr(&self) -> NonNull<usize> {
        self.header.entry_code_addr
    }
    pub fn num_payload_words(&self) -> usize {
        self.header.num_payload_words
    }
    pub fn payload_sz_bytes(&self) -> usize {
        self.header.num_payload_words * std::mem::size_of::<usize>()
    }
    pub fn num_bitmaps(&self) -> usize {
        self.ptr_bitmaps.len()
    }
    pub fn bitmap_idx_is_ptr(&self, idx: usize) -> bool {
        debug_assert!(idx < self.header.num_payload_words);
        PtrBitMap::idx_is_ptr(self.ptr_bitmaps, idx)
    }
    /// returns number of words of the common closure header
    pub fn size_words(&self) -> usize {
        ClosureInfoCommonHeader::WORDS + self.ptr_bitmaps.len()
    }
}

/// specialization of info tables for different closure types --->>

/// layout:
///   CommonClosureInfo (contains `w_payload` bitmap words about free variables)
///   arity: usize
///   param: PtrBitMap[w_arg]
///
///   where w_payload = ceil(num_free_vars / PtrBitMap::BITS)
///         w_arg     = ceil(arity / PtrBitMap::BITS)
pub(crate) struct FunInfo<'a> {
    // contains encoding of free variables
    // and these are stored in the closure after the closure header
    common_info: CommonClosureInfo<'a>,

    // arity of the function
    arity: &'a usize,

    // encoding pointer vs. non-pointer of parameters only;
    // the actual arguments are supplied by the surround context
    // (eg: via the stack or PAP closure)
    param_bitmaps: &'a [PtrBitMap],
}

impl<'a> FunInfo<'a> {
    pub fn from_mem(buf: &'a [usize]) -> Self {
        let common_info = CommonClosureInfo::from_mem(buf);
        debug_assert_eq!(common_info.closure_type(), TyClosure::Fun);
        let tail = &buf[common_info.size_words()..];
        let arity = &tail[0];
        debug_assert!(*arity > 0);
        let num_param_bitmaps = arity.div_ceil(PtrBitMap::BITS);
        let param_bitmaps = PtrBitMap::slice_from_words(&tail[1..1 + num_param_bitmaps]);
        Self {
            common_info,
            arity,
            param_bitmaps,
        }
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        let common_info = unsafe { CommonClosureInfo::from_raw_ptr(ptr) };
        debug_assert_eq!(common_info.closure_type(), TyClosure::Fun);
        let tail_ptr = unsafe { ptr.add(common_info.size_words()) };
        let arity = unsafe { tail_ptr.as_ref() };
        debug_assert!(*arity > 0);
        let num_param_bitmaps = arity.div_ceil(PtrBitMap::BITS);
        let param_bitmaps = unsafe {
            std::slice::from_raw_parts(
                tail_ptr.add(1).as_ptr().cast::<PtrBitMap>(),
                num_param_bitmaps,
            )
        };
        Self {
            common_info,
            arity,
            param_bitmaps,
        }
    }
    pub fn common_info(&self) -> &CommonClosureInfo<'a> {
        &self.common_info
    }
    pub fn entry_code_addr(&self) -> NonNull<usize> {
        self.common_info.entry_code_addr()
    }
    pub fn arity(&self) -> usize {
        *self.arity
    }
    pub fn num_free_vars(&self) -> usize {
        self.common_info.num_payload_words()
    }
    pub fn free_var_is_ptr(&self, idx: usize) -> bool {
        self.common_info.bitmap_idx_is_ptr(idx)
    }
    pub fn param_is_ptr(&self, idx: usize) -> bool {
        debug_assert!(idx < *self.arity);
        PtrBitMap::idx_is_ptr(self.param_bitmaps, idx)
    }
    pub fn size_words(&self) -> usize {
        // 1 for arity
        self.common_info.size_words() + 1 + self.param_bitmaps.len()
    }
}

/// layout:
///   CommonClosureInfo (num_payload_words >= 1 in order to reserve
///                      room for in-place Indirection overwrite even when
///                      capturing 0 free vars)
pub(crate) struct ThunkInfo<'a> {
    common_info: CommonClosureInfo<'a>,
}

impl<'a> ThunkInfo<'a> {
    pub fn from_mem(buf: &'a [usize]) -> Self {
        Self::from_common(CommonClosureInfo::from_mem(buf))
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        Self::from_common(unsafe { CommonClosureInfo::from_raw_ptr(ptr) })
    }
    pub fn common_info(&self) -> &CommonClosureInfo<'a> {
        &self.common_info
    }
    pub fn entry_code_addr(&self) -> NonNull<usize> {
        self.common_info.entry_code_addr()
    }
    pub fn size_words(&self) -> usize {
        self.common_info.size_words()
    }
    // non-pub:
    fn from_common(common_info: CommonClosureInfo<'a>) -> Self {
        debug_assert_eq!(common_info.closure_type(), TyClosure::Unevaluated);
        // check for constraint for storing indirection
        debug_assert!(common_info.num_payload_words() >= 1);
        Self { common_info }
    }
}

/// layout:
///   CommonClosureInfo (where bitmaps are used to describe pointer vs. non-
///                      pointer of constructor fields)
///   con_tag: usize (discriminant for constructor)
pub(crate) struct ConsInfo<'a> {
    common_info: CommonClosureInfo<'a>,
    con_tag: &'a usize,
}

impl<'a> ConsInfo<'a> {
    pub fn from_mem(buf: &'a [usize]) -> Self {
        let common_info = CommonClosureInfo::from_mem(buf);
        debug_assert_eq!(common_info.closure_type(), TyClosure::Cons);
        let con_tag = &buf[common_info.size_words()];
        Self {
            common_info,
            con_tag,
        }
    }
    pub unsafe fn from_raw_ptr(ptr: NonNull<usize>) -> Self {
        let common_info = unsafe { CommonClosureInfo::from_raw_ptr(ptr) };
        debug_assert_eq!(common_info.closure_type(), TyClosure::Cons);
        let con_tag = unsafe { ptr.add(common_info.size_words()).as_ref() };
        Self {
            common_info,
            con_tag,
        }
    }
    pub fn common_info(&self) -> &CommonClosureInfo<'a> {
        &self.common_info
    }
    pub fn con_tag(&self) -> usize {
        *self.con_tag
    }
    pub fn num_constructor_fields(&self) -> usize {
        self.common_info.num_payload_words()
    }
    pub fn field_is_ptr(&self, idx: usize) -> bool {
        self.common_info.bitmap_idx_is_ptr(idx)
    }
    pub fn size_words(&self) -> usize {
        self.common_info.size_words() + 1
    }
}

// Indirection closure info table:
//   1 payload word
//   0b1 corresponding to bitmap encoding the pointer payload
// where the payload is the address of thunk's evaluated result
//
// this can be shared and thus made static lifetime
static INDIRECTION_INFO_TABLE: [usize; ClosureInfoCommonHeader::WORDS + 1] = [
    TyClosure::Indirection as usize,
    DUMMY_ENTRY_CODE,
    IndirectionClosure::PAYLOAD_WORDS,
    0b1,
];

pub(crate) struct IndirectionInfo;

impl IndirectionInfo {
    pub fn static_addr() -> NonNull<usize> {
        NonNull::from(&INDIRECTION_INFO_TABLE).cast::<usize>()
    }
}

// partial application closure info table:
// 0 placeholder payload words
// since we will place the dynamic length in the heap space
static PAP_INFO_TABLE: [usize; ClosureInfoCommonHeader::WORDS] =
    [TyClosure::PAP as usize, DUMMY_ENTRY_CODE, 0];

pub(crate) struct PAPInfo;

impl PAPInfo {
    pub fn static_addr() -> NonNull<usize> {
        NonNull::from(&PAP_INFO_TABLE).cast::<usize>()
    }
}

// blackhole info table:
//   1 non-ptr word reserved in order to atleast have enough space/size of an
//   Indirection closure; this is so that when an evaluated result is done, the
//   blackhole closure can be overwritten by an indrection closure in-place on
//   the heap
static BLACKHOLE_INFO_TABLE: [usize; ClosureInfoCommonHeader::WORDS + 1] = [
    TyClosure::Blackhole as usize,
    DUMMY_ENTRY_CODE,
    IndirectionClosure::PAYLOAD_WORDS,
    0b0,
];

pub(crate) struct BlackholeInfo;

impl BlackholeInfo {
    pub fn static_addr() -> NonNull<usize> {
        NonNull::from(&BLACKHOLE_INFO_TABLE).cast::<usize>()
    }
}

/// <<--- info tables for different closure types

/// heap/static closure header layouts --->>

/// we'll use uniform header at the start of every closure
///
/// layout by TyClosure:
///   - Fun:         [ClosureHeader | free_vars...]       (FunClosureHeader / FunClosure)
///   - Unevaluated: [ClosureHeader | free_vars...]       (ThunkClosure, >= 1 word for Indirection)
///   - Cons:        [ClosureHeader | fields...]          (ConsClosure, 0 words if nullary)
///   - Blackhole:   [ClosureHeader | reserved]           (BlackholeClosure, 1 non-ptr word)
///   - Indirection: [ClosureHeader | target ]            (IndirectionClosure)
///   - PAP:         [PAPClosureHeader | applied_args...] (PAPClosure, n_args_applied words)
/// where PAPClosureHeader is an extension of ClosureHeader
#[repr(transparent)]
#[derive(Debug)]
pub(crate) struct ClosureHeader {
    // bit tagging:
    //   bit 0 == 0: CommonClosureInfo address
    //   bit 0 == 1: forwarding address (unmask bit 0) for GC
    info_or_fwd: NonNull<usize>,
}

/// starting address of a closure, typed by ClosureHeader;
/// the closure's remaining payload layout are described by the header
pub(crate) type ClosurePtr = NonNull<ClosureHeader>;

#[repr(transparent)]
#[derive(Debug)]
pub(crate) struct FunClosureHeader(ClosureHeader);

impl FunClosureHeader {
    pub fn new(info_addr: NonNull<usize>) -> Self {
        let header = ClosureHeader::new(info_addr);
        debug_assert_eq!(header.closure_type(), TyClosure::Fun);
        Self(header)
    }
}

pub(crate) type FunClosurePtr = NonNull<FunClosureHeader>;

/// this is used to overwrite a thunk once evaluation is complete
#[repr(C)]
#[derive(Debug)]
pub(crate) struct IndirectionClosure {
    pub header: ClosureHeader,
    pub target: ClosurePtr,
}

impl IndirectionClosure {
    pub const PAYLOAD_WORDS: usize =
        std::mem::size_of::<Self>() / std::mem::size_of::<usize>() - ClosureHeader::WORDS;
}

/// PAPClosureHeader is an extension of ClosureHeader
///
/// layout:
///   0 (ClosureHeader)    : PAPInfo::static_addr()
///   1 (payload idx 0)    : arity_remaining (> 0)
///   2 (payload idx 1)    : n_args_applied  (> 0)
///   3 (payload idx 2)    : func: FunClosurePtr
///   4 .. 4+n_args_applied: applied_args[0..n_args_applied] as per FunInfo::param_bitmaps
///
/// notes:
/// - func is a FunClosure, not another PAP; when undersaturating an
///   existing PAP, copies its applied_args followed by the newly supplied
///   args into a fresh PAP with same underlying FunClosure where::
///   n_args_applied + arity_remaining == arity
///
/// - ordering of payload for GC: func needs to be evacuated to to-space before
///   remaining payload (calling of PAPClosure::gc_payload_ptr_field) since
///   acessing the pointer/non-pointer information requires accessing the
///   underlying func's closure header instead of current object's closure header
#[repr(C)]
#[derive(Debug)]
pub(crate) struct PAPClosureHeader {
    pub header: ClosureHeader,

    // remaining count of arguments still needed
    pub arity_remaining: usize,

    // count of already supplied arguments to the underlying function
    pub n_args_applied: usize,

    // note: GC updates func before reading its param bitmap and scanning
    // applied_args of PAPClosure
    pub func: FunClosurePtr,
}

impl PAPClosureHeader {
    pub const WORDS: usize = std::mem::size_of::<Self>() / std::mem::size_of::<usize>();
    const FIXED_PAYLOAD_WORDS: usize = Self::WORDS - ClosureHeader::WORDS;
    const FUNC_PAYLOAD_IDX: usize =
        std::mem::offset_of!(Self, func) / std::mem::size_of::<usize>() - ClosureHeader::WORDS;
}

const _: () = assert!(
    PAPClosureHeader::WORDS == 4
        && PAPClosureHeader::FUNC_PAYLOAD_IDX == 2
        && PAPClosureHeader::FUNC_PAYLOAD_IDX < PAPClosureHeader::FIXED_PAYLOAD_WORDS
);

/// expose common functionalities for all closures
impl ClosureHeader {
    pub const WORDS: usize = std::mem::size_of::<Self>() / std::mem::size_of::<usize>();
    const FWD_TAG_BIT: usize = 0b1;

    pub fn new(info_addr: NonNull<usize>) -> Self {
        debug_assert!(info_addr.is_aligned());
        Self {
            info_or_fwd: info_addr,
        }
    }
    /// create a heap slot with ClosureHeader::new(info_addr) and
    /// num_payload_words payload slots
    ///
    /// slot must point to at least ClosureHeader::WORDS + num_payload_words
    /// writable words
    pub unsafe fn init_zeroed(
        slot: NonNull<usize>,
        info_addr: NonNull<usize>,
        num_payload_words: usize,
    ) -> ClosurePtr {
        unsafe {
            slot.cast::<Self>().as_ptr().write(Self::new(info_addr));
            std::ptr::write_bytes(slot.add(Self::WORDS).as_ptr(), 0, num_payload_words);
        }
        slot.cast()
    }
    pub fn is_forwarded(&self) -> bool {
        (self.info_or_fwd.addr().get() & Self::FWD_TAG_BIT) != 0
    }
    // pointer to info table
    pub fn info_addr(&self) -> NonNull<usize> {
        debug_assert!(!self.is_forwarded());
        self.info_or_fwd
    }
    pub fn closure_type(&self) -> TyClosure {
        unsafe { CommonClosureInfo::closure_type_from_raw_ptr(self.info_addr()) }
    }
    pub unsafe fn payload_word_ptr(this: ClosurePtr, idx: usize) -> *mut usize {
        unsafe { this.cast::<usize>().add(Self::WORDS + idx).as_ptr() }
    }
    unsafe fn payload_slice<'a>(this: ClosurePtr, len: usize) -> &'a [usize] {
        unsafe { std::slice::from_raw_parts(Self::payload_word_ptr(this, 0), len) }
    }
    pub unsafe fn read_payload_word(this: ClosurePtr, idx: usize) -> usize {
        unsafe { *Self::payload_word_ptr(this, idx) }
    }
    pub unsafe fn write_payload_word(this: ClosurePtr, idx: usize, val: usize) {
        unsafe { *Self::payload_word_ptr(this, idx) = val }
    }
}

impl gc::ManagedObj for ClosureHeader {
    fn new(_sz_bytes: usize) -> Self {
        todo!();
    }
    fn get_fwd_addr(&self) -> Option<usize> {
        if self.is_forwarded() {
            // unmask the tagged bit
            Some(self.info_or_fwd.addr().get() & !Self::FWD_TAG_BIT)
        } else {
            None
        }
    }
    fn set_forwarding_addr(&mut self, dest_addr: usize) {
        debug_assert!(!self.is_forwarded());
        debug_assert!(dest_addr != 0 && dest_addr % std::mem::align_of::<usize>() == 0);
        let tagged = std::num::NonZero::new(dest_addr | Self::FWD_TAG_BIT).unwrap();
        self.info_or_fwd = NonNull::without_provenance(tagged);
    }
    fn get_num_payload(&self) -> usize {
        // this divergence due to PAP's dynamic payload length info not stored in CommonClosureInfo
        if self.closure_type() == TyClosure::PAP {
            unsafe { PAPClosure::gc_payload_words(self) }
        } else {
            unsafe { CommonClosureInfo::num_payload_words_from_raw_ptr(self.info_addr()) }
        }
    }
    fn get_obj_sz_bytes(&self) -> usize {
        (Self::WORDS + self.get_num_payload()) * std::mem::size_of::<usize>()
    }
    unsafe fn get_payload_ptr_field(this: ClosurePtr, idx: usize) -> Option<*mut *mut u8> {
        // divergence due to PAP's pointer info not stored in its info table but
        // in the underlying func's info table + offset indexing for the
        // already applied arguments stored in tche PAP's payload + accounting for
        // additional fixed header fields in PAP
        if unsafe { this.as_ref().closure_type() } == TyClosure::PAP {
            return unsafe { PAPClosure::gc_payload_ptr_field(this, idx) };
        }
        let info = unsafe { CommonClosureInfo::from_raw_ptr(this.as_ref().info_addr()) };
        if !info.bitmap_idx_is_ptr(idx) {
            return None;
        }
        Some(unsafe { Self::payload_word_ptr(this, idx) }.cast::<*mut u8>())
    }
}

/// <<--- heap/static closure header layouts

/// structured views over heap/static closures --->>

/// note: closures are structured to have possibly variable length payloads
/// in its suffix while the header is an indirection to info table that is
/// expected to live in a separate static lifetime region

/// corresponds to function
pub(crate) struct FunClosure<'heap, 'info> {
    // kept this for uniformity, otherwise not used after initial parse
    pub header: &'heap ClosureHeader,

    // structured and borrowed view of info table
    pub info: FunInfo<'info>,

    // captured variables
    pub free_vars: &'heap [usize],
}

impl<'heap, 'info> FunClosure<'heap, 'info> {
    pub unsafe fn from_raw_ptr(ptr: FunClosurePtr) -> Self {
        let raw = ptr.cast::<ClosureHeader>();
        let header = unsafe { raw.as_ref() };
        let info = unsafe { FunInfo::from_raw_ptr(header.info_addr()) };
        let free_vars = unsafe { ClosureHeader::payload_slice(raw, info.num_free_vars()) };
        Self {
            header,
            info,
            free_vars,
        }
    }
}

/// corresponds to updatable closure
pub(crate) struct ThunkClosure<'heap, 'info> {
    header: &'heap mut ClosureHeader,
    pub info: ThunkInfo<'info>,
    pub free_vars: &'heap [usize],
}

impl<'heap, 'info> ThunkClosure<'heap, 'info> {
    pub unsafe fn from_raw_ptr(ptr: ClosurePtr) -> Self {
        let info = unsafe { ThunkInfo::from_raw_ptr((*ptr.as_ptr()).info_addr()) };
        let free_vars =
            unsafe { ClosureHeader::payload_slice(ptr, info.common_info().num_payload_words()) };
        Self {
            header: unsafe { &mut *ptr.as_ptr() },
            info,
            free_vars,
        }
    }
    /// Overwrite this thunk's header with BlackholeInfo in place, consuming the view.
    pub fn blackhole(self) {
        *self.header = ClosureHeader::new(BlackholeInfo::static_addr());
    }
}

/// an updatable closure is converted to a blackhole closure when entered for
/// the first time and the computation is still in progress
pub(crate) struct BlackholeClosure<'heap> {
    indirection_slot: &'heap mut std::mem::MaybeUninit<IndirectionClosure>,
}

impl<'heap> BlackholeClosure<'heap> {
    pub unsafe fn from_raw_ptr(ptr: ClosurePtr) -> Self {
        debug_assert_eq!(
            unsafe { (*ptr.as_ptr()).closure_type() },
            TyClosure::Blackhole
        );
        let indirection_slot = unsafe {
            &mut *ptr
                .cast::<std::mem::MaybeUninit<IndirectionClosure>>()
                .as_ptr()
        };
        Self { indirection_slot }
    }
    /// consume self and overwrite with IndirectionClosure to evaluated result
    pub fn overwrite_with_indirection(self, target: ClosurePtr) -> &'heap mut IndirectionClosure {
        // note: MaybeUninit::write does not drop previous value
        self.indirection_slot.write(IndirectionClosure {
            header: ClosureHeader::new(IndirectionInfo::static_addr()),
            target,
        })
    }
}

/// corresponds to constructor
pub(crate) struct ConsClosure<'heap, 'info> {
    // kept this for uniformity, otherwise not used after initial parse
    pub header: &'heap ClosureHeader,

    // structured and borrowed view of info table
    pub info: ConsInfo<'info>,

    // captured variables
    pub fields: &'heap [usize],
}

impl<'heap, 'info> ConsClosure<'heap, 'info> {
    pub unsafe fn from_raw_ptr(ptr: ClosurePtr) -> Self {
        let header = unsafe { ptr.as_ref() };
        let info = unsafe { ConsInfo::from_raw_ptr(header.info_addr()) };
        let fields = unsafe { ClosureHeader::payload_slice(ptr, info.num_constructor_fields()) };
        Self {
            header,
            info,
            fields,
        }
    }
}

/// corresponds to function that is waiting for more arguments in order to
/// saturate it
pub(crate) struct PAPClosure<'heap> {
    pub header: &'heap PAPClosureHeader,

    // already supplied arguments for the function
    pub applied_args: &'heap [usize],
}

impl<'heap> PAPClosure<'heap> {
    /// utility function to compute total words including the ClosureHeader word
    /// used when initializing space in the heap for the PAPClosure
    pub fn total_words(n_args_applied: usize) -> usize {
        PAPClosureHeader::WORDS + n_args_applied
    }
    /// utility function to create a PAPClosure on the heap starting at
    /// address slot with applied_args = [old_args.., new_args..]
    ///
    /// slot must be large enough, having at least
    /// Self::total_words(old_args.len() + new_args.len()) writable words
    ///
    /// func must point to a valid FunClosure with
    /// old_args.len() + new_args.len() + arity_remaining == fun.info.arity()
    pub unsafe fn init_in_place(
        slot: NonNull<usize>,
        func: FunClosurePtr,
        arity_remaining: usize,
        old_args: &[usize],
        new_args: &[usize],
    ) -> ClosurePtr {
        debug_assert!(arity_remaining > 0);
        let n_args_applied = old_args.len() + new_args.len();
        debug_assert!(n_args_applied > 0);
        unsafe {
            slot.cast::<PAPClosureHeader>()
                .as_ptr()
                .write(PAPClosureHeader {
                    header: ClosureHeader::new(PAPInfo::static_addr()),
                    arity_remaining,
                    n_args_applied,
                    func,
                });
            let args_dst = slot.add(PAPClosureHeader::WORDS).as_ptr();
            std::ptr::copy_nonoverlapping(old_args.as_ptr(), args_dst, old_args.len());
            std::ptr::copy_nonoverlapping(
                new_args.as_ptr(),
                args_dst.add(old_args.len()),
                new_args.len(),
            );
        }
        slot.cast()
    }
    pub unsafe fn from_raw_ptr(ptr: ClosurePtr) -> Self {
        debug_assert_eq!(unsafe { (*ptr.as_ptr()).closure_type() }, TyClosure::PAP);
        let pap = ptr.cast::<PAPClosureHeader>();
        let header = unsafe { pap.as_ref() };
        let applied_args = unsafe {
            std::slice::from_raw_parts(pap.add(1).cast::<usize>().as_ptr(), header.n_args_applied)
        };
        Self {
            header,
            applied_args,
        }
    }
    /// this excludes the ClosureHeader
    unsafe fn gc_payload_words(header: &ClosureHeader) -> usize {
        let pap = unsafe { &*(header as *const ClosureHeader).cast::<PAPClosureHeader>() };
        PAPClosureHeader::FIXED_PAYLOAD_WORDS + pap.n_args_applied
    }
    unsafe fn gc_payload_ptr_field(this: ClosurePtr, idx: usize) -> Option<*mut *mut u8> {
        let is_ptr = match idx {
            i if i < PAPClosureHeader::FUNC_PAYLOAD_IDX => false, // these fields in PAPClosureHeader are not pointers
            PAPClosureHeader::FUNC_PAYLOAD_IDX => true,           // func address is a pointer
            _ => {
                // query for pointer/non-pointer of already supplied arguments
                let pap = unsafe { this.cast::<PAPClosureHeader>().as_ref() };
                let fun_hdr = unsafe { pap.func.cast::<ClosureHeader>().as_ref() };
                let fun_info = unsafe { FunInfo::from_raw_ptr(fun_hdr.info_addr()) };
                fun_info.param_is_ptr(idx - PAPClosureHeader::FIXED_PAYLOAD_WORDS)
            }
        };
        is_ptr.then(|| unsafe { ClosureHeader::payload_word_ptr(this, idx) }.cast::<*mut u8>())
    }
}

pub(crate) enum ClosureView<'heap, 'info> {
    Fun(FunClosure<'heap, 'info>),
    Thunk(ThunkClosure<'heap, 'info>),
    Cons(ConsClosure<'heap, 'info>),
    PAP(PAPClosure<'heap>),
    Blackhole(BlackholeClosure<'heap>),
    Indirection(&'heap IndirectionClosure),
}

/// utility to dispatch based on the closure's info table
/// and return typed view of the closure
impl<'heap, 'info> ClosureView<'heap, 'info> {
    pub unsafe fn from_raw_ptr(ptr: ClosurePtr) -> Self {
        match unsafe { (*ptr.as_ptr()).closure_type() } {
            TyClosure::Fun => Self::Fun(unsafe { FunClosure::from_raw_ptr(ptr.cast()) }),
            TyClosure::Unevaluated => Self::Thunk(unsafe { ThunkClosure::from_raw_ptr(ptr) }),
            TyClosure::Cons => Self::Cons(unsafe { ConsClosure::from_raw_ptr(ptr) }),
            TyClosure::PAP => Self::PAP(unsafe { PAPClosure::from_raw_ptr(ptr) }),
            TyClosure::Blackhole => Self::Blackhole(unsafe { BlackholeClosure::from_raw_ptr(ptr) }),
            TyClosure::Indirection => {
                Self::Indirection(unsafe { ptr.cast::<IndirectionClosure>().as_ref() })
            }
        }
    }
}

/// <<--- structured views over heap/static closures

/// VM opcodes
///
/// dynamic runtime values live in Regs; Stack holds only STG frames
/// - no raw register<->stack move opcodes exist: the VM owns all stack
///   transfers atomically through self-describing frames (PushContinuation,
///   Apply, ReturnAddr, ReturnPrim) so sp[0] is always a valid frame
///   header for GC
///
/// using usize for simplicity for now
/// [todo] encode op and operands together in a word to minimize amount of instruction space
#[repr(usize)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ByteCode {
    // register & closure field moves --->>

    // compile-time immediate operands: [dst_reg, val: i64] (inline 64-bit word in code_region)
    LoadIntImm = 0,

    // compile-time immediate operands: [dst_reg, val: f64] (inline 64-bit word in code_region)
    LoadFloatImm,

    // compile-time immediate operands: [dst_reg, addr: usize]
    // eg: nullary Cons, constant applicative form
    LoadGlobal,

    // operands: [dst_reg, src_reg]
    Mov,

    // operands: [dst_reg, clos_reg, field_idx]
    // read payload[field_idx] of Fun, Thunk, or Cons in regs[clos_reg]
    LoadField,

    // operands: [dst_base, src_reg]
    // unpack fields of Cons in regs[src_reg] into regs[dst_base..dst_base + n_fields]
    UnpackCons,

    // <<--- register & closure field moves

    // heap & closure allocation --->>

    // can be triggered by let expression or non-nullary constructor application
    //
    // operands: [dst_reg, info_table_ptr: usize]
    // identifying the info table for the closure
    // allocates zero-initialized closure into regs[dst_reg]
    HeapAllocClosure,

    // operands: [clos_reg, field_idx, val_reg]
    // write regs[val_reg] into payload[field_idx] of closure in regs[clos_reg]
    PopulateClosure,

    // <<--- heap & closure allocation

    // STG evaluation, application & returns --->>

    // used when case expression is encountered
    //
    // operands: [cont_info_ptr: usize, live_reg_0, ..., live_reg_{n_live - 1}]
    PushContinuation,

    // operands: [clos_reg]
    // overwrite Unevaluated thunk in regs[clos_reg] with BlackholeInfo
    // after the thunk prologue finishes reading its free_vars
    Blackhole,

    // enter closure in regs[src_reg]:
    // - follow Indirection / trap on Blackhole
    // - create UpdateFrame when a thunk is encountered
    // - dispatch ReturnClosure when WHNF value (Cons, Fun, PAP) is encountered
    //
    // operands: [src_reg]
    EnterClosure,

    // function call / application
    //
    // VM stages arg_reg_0.. into regs[1..=n_args] via a tmp buffer (so the
    // compiler need not solve parallel-move / swap cycles; capped at NUM_REGS - 1)
    // then checks arity via eval / apply:
    // - exact: enter function with exact arguments (no ApplicationFrame required)
    // - over: create an ApplicationFrame in order to store excess arguments
    // - under: dynamically create a partial application (PAP)
    //
    // arity: queried via info table of the closure (or the dynamic payload for PAP)
    //
    // we store meta info about the excess arguments when a new ApplicationFrame is required;
    // this is used by the garbage collector for memory management
    // (bitmaps are stored in ApplicationInfo, referenced by ApplicationFrame)
    // (analogous to GHC's RTS stg_ap_* stubs; future native lowering expands
    // Apply into parallel reg-to-reg moves into ABI arg regs + Sp stores + jmp)
    //
    // operands: [callee_reg, app_info_ptr: usize, arg_reg_0, ..., arg_reg_{n_args - 1}]
    Apply,

    // return WHNF closure in regs[src_reg] and dispatch on top stack frame
    // operands: [src_reg]
    ReturnAddr,

    // return unboxed 64-bit word (Int64# / Float64#) in regs[src_reg] and
    // dispatch on top stack frame
    // operands: [src_reg]
    ReturnPrim,

    // <<--- STG evaluation, application & returns

    // control flow & traps --->>

    // compile-time immediate operand: [target_pc: usize]
    Jump,

    // operands: [src_reg, imm_i64: i64, target_pc: usize]
    // jump if regs[src_reg] as i64 == imm_i64
    BranchIfEqInt,

    // operands: [src_reg, imm_f64_bits: f64, target_pc: usize]
    // jump if f64::from_bits(regs[src_reg]) == imm_f64
    BranchIfEqFloat,

    // error trap
    FailMatch,

    // <<--- control flow & traps

    // unboxed primops --->>

    // unboxed Int64# arithmetic (binary: [dst_reg, lhs_reg, rhs_reg];
    // unary Int64Neg: [dst_reg, src_reg])
    Int64Add,
    Int64Sub,
    Int64Mul,
    Int64Div,
    Int64Neg,
    // unboxed comparisons ([dst_reg, lhs_reg, rhs_reg]; writes 0 or 1 as Int64#,
    // todo: add support for Bool type
    Int64Eq,
    Int64Lt,
    Int64Le,
    Int64Gt,
    Int64Ge,

    // unboxed Float64# arithmetic (binary: [dst_reg, lhs_reg, rhs_reg];
    // unary Float64Neg: [dst_reg, src_reg])
    Float64Add,
    Float64Sub,
    Float64Mul,
    Float64Div,
    Float64Neg,
    // unboxed comparisons ([dst_reg, lhs_reg, rhs_reg]; writes 0 or 1 as Int64#)
    Float64Eq,
    Float64Lt,
    Float64Le,
    Float64Gt,
    Float64Ge,

    // unboxed numeric conversions ([dst_reg, src_reg])
    Float64FromInt64,
    Int64FromFloat64,

    // <<--- unboxed primops

    // todo/deferred (Bytes#) --->>
    // unboxed Bytes# comparisons (writes 0 or 1 as Int64#)
    // this needs an address and length info
    BytesEq,
    BytesLt,
    BytesLe,
    BytesGt,
    BytesGe,
    // <<--- todo/deferred (Bytes#)
}

impl TryFrom<usize> for ByteCode {
    type Error = ();
    fn try_from(word: usize) -> Result<Self, Self::Error> {
        if word <= Self::BytesGe as usize {
            Ok(unsafe { std::mem::transmute::<usize, Self>(word) })
        } else {
            Err(())
        }
    }
}

// notes: code region of Fun --->>
//
// on entry: regs[0] = fun closure, regs[1..=arity] = args[0..arity]
// access and setup capture free variables (from regs[0] via LoadField)
// emitted code in the body which may contain:
// - let expression
//   heap allocation & popluation of the closure payload
// - constructor application (saturated)
//   heap allocation & population in its payload
// - case expression
//   push continuation stack frames
// - primitive op application
// - alternatives
//   jumps
// do tail transfer (one of):
// - enter closure
// - return primitive (ReturnPrim)
// - return closure address
// - application with some args
//
// <<---

// notes: code region of thunk:
//
// on entry: regs[0] = thunk closure, sp[0..2] = UpdateFrame(thunk)
// same as Fun, but emits Blackhole after accessing the captured free variables
//
// for tail transfer: emit one of: Apply / EnterClosure / ReturnAddr
// depending on the expr in the body of the closure

#[cfg(test)]
#[path = "rt_constructs_tests.rs"]
mod rt_constructs_tests;
