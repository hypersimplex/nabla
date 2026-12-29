use super::*;
use crate::runtime::gc::ManagedObj;
use std::panic::{AssertUnwindSafe, catch_unwind};

const BITS: usize = PtrBitMap::BITS;
const WORD: usize = std::mem::size_of::<usize>();
const DUMMY: usize = DUMMY_ENTRY_CODE;

/// purpose: check `aligned_ptr` accepts aligned addresses and rejects null or
/// unaligned ones
///
/// exercises:
/// - `aligned_ptr` on a valid aligned address, `0`, and unaligned `0x1001`
#[test]
fn test_aligned_ptr() {
    assert_eq!(aligned_ptr::<usize>(0x1000).addr().get(), 0x1000);
    assert_panics(|| aligned_ptr::<usize>(0));
    assert_panics(|| aligned_ptr::<usize>(0x1001));
}

/// purpose: check integer-to-enum conversions for runtime tag enums
///
/// exercises:
/// - `TyClosure::try_from`, `StackFrameType::try_from`, and
///   `ByteCode::try_from` on valid and out-of-range numbers
#[test]
fn test_enum_try_from() {
    use StackFrameType::{Application, Continuation, End, Update};
    use TyClosure::{Blackhole, Cons, Fun, Indirection, PAP, Unevaluated};

    // tag enums use 0..N with no gaps (stored as raw words in tables/code)
    let closure_tys = [Fun, Unevaluated, PAP, Cons, Blackhole, Indirection];
    for (idx, &ty) in closure_tys.iter().enumerate() {
        assert_eq!(TyClosure::try_from(&idx), Ok(ty));
    }
    assert!(TyClosure::try_from(&closure_tys.len()).is_err());

    let frame_tys = [Application, Continuation, Update, End];
    for (idx, &ty) in frame_tys.iter().enumerate() {
        assert_eq!(StackFrameType::try_from(&idx), Ok(ty));
    }
    assert!(StackFrameType::try_from(&frame_tys.len()).is_err());

    let last_op = ByteCode::BytesGe as usize;
    assert_eq!(ByteCode::try_from(0), Ok(ByteCode::PushIntImm));
    assert_eq!(ByteCode::try_from(last_op), Ok(ByteCode::BytesGe));
    assert!(ByteCode::try_from(last_op + 1).is_err());
}

/// purpose: check closure info-table layouts across multi-word pointer bitmaps
///
/// exercises:
/// - stepping through back-to-back `FunInfo`, `ThunkInfo`, and `ConsInfo`
///   tables using `size_words()`
/// - matching `FunInfo::from_mem` and `FunInfo::from_raw_ptr`
#[test]
fn test_closure_info_tables() {
    // put FunInfo (>BITS free vars and params), ThunkInfo, and ConsInfo
    // back-to-back in one buffer, then step through them with size_words()
    let mut buf = fun_info_words(
        0x1008,
        (BITS + 1, &[0, BITS]),
        (BITS + 2, &[1, BITS, BITS + 1]),
    );
    buf.extend(thunk_info_words(0x2000, 1, &[0]));
    buf.extend(cons_info_words(7, 2, &[0]));

    // from_mem and from_raw_ptr (used at runtime) must agree across 2-word
    // bitmaps (ceil(n / BITS) words each)
    let fun_mem = FunInfo::from_mem(&buf);
    let fun_raw = unsafe { FunInfo::from_raw_ptr(table_ptr(&buf)) };
    let mut offset = fun_mem.size_words();
    for fun in [fun_mem, fun_raw] {
        assert_eq!(fun.size_words(), offset);
        assert_eq!(fun.entry_code_addr().addr().get(), 0x1008);
        assert_eq!((fun.num_free_vars(), fun.arity()), (BITS + 1, BITS + 2));
        assert!(fun.free_var_is_ptr(0) && !fun.free_var_is_ptr(1) && fun.free_var_is_ptr(BITS));
        assert!(!fun.param_is_ptr(0) && fun.param_is_ptr(1));
        assert!(fun.param_is_ptr(BITS) && fun.param_is_ptr(BITS + 1));
    }

    // ThunkInfo needs >= 1 payload word for in-place Indirection overwrite
    let thunk = ThunkInfo::from_mem(&buf[offset..]);
    assert_eq!(thunk.entry_code_addr().addr().get(), 0x2000);
    assert_eq!(thunk.common_info().num_payload_words(), 1);
    assert!(thunk.common_info().bitmap_idx_is_ptr(0));
    offset += thunk.size_words();

    // ConsInfo puts con_tag right after its field bitmap
    let cons = ConsInfo::from_mem(&buf[offset..]);
    assert_eq!((cons.con_tag(), cons.num_constructor_fields()), (7, 2));
    assert!(cons.field_is_ptr(0) && !cons.field_is_ptr(1));
    assert_eq!(offset + cons.size_words(), buf.len());
}

/// purpose: check frame info-table layouts across 0-word and multi-word
/// pointer bitmaps
///
/// exercises:
/// - stepping through back-to-back `ContinuationInfo` (>BITS live vars and
///   0 live vars) and `ApplicationInfo` tables using `size_words()`
#[test]
fn test_frame_info_tables() {
    // ContinuationInfo: header, ceil(n_live/BITS) bitmaps, [n_alts, alts...]
    let mut buf = cont_info_words(BITS + 2, &[1, BITS], &[0x3000, 0x3010]);
    buf.extend(cont_info_words(0, &[], &[0x3020]));
    buf.extend(app_info_words(2, &[1]));

    let cont = ContinuationInfo::from_mem(&buf);
    assert_eq!(cont.get_num_local_env_vars(), BITS + 2);
    assert_eq!((cont.num_bitmaps(), cont.get_num_cont()), (2, 2));
    assert!(!cont.bitmap_idx_is_ptr(0) && cont.bitmap_idx_is_ptr(1));
    assert!(cont.bitmap_idx_is_ptr(BITS) && !cont.bitmap_idx_is_ptr(BITS + 1));
    assert_eq!(cont.get_cont_at(0).addr().get(), 0x3000);
    assert_eq!(cont.get_cont_at(1).addr().get(), 0x3010);
    let mut offset = cont.size_words();

    // 0 live vars means 0 bitmap words (n_alts follows the 3-word header)
    let cont_empty = ContinuationInfo::from_mem(&buf[offset..]);
    assert_eq!(cont_empty.num_bitmaps(), 0);
    assert_eq!(cont_empty.get_cont_at(0).addr().get(), 0x3020);
    offset += cont_empty.size_words();

    // ApplicationInfo stores total arg count in num_payload_words
    let app = ApplicationInfo::from_mem(&buf[offset..]);
    assert_eq!(app.get_num_args(), 2);
    assert!(!app.bitmap_idx_is_ptr(0) && app.bitmap_idx_is_ptr(1));
    assert_eq!(offset + app.size_words(), buf.len());
}

/// purpose: check `Stack` word editing operations and underflow guards
///
/// exercises:
/// - `Stack::push`, `pop`, `pop_n`, `get_offset_to_sp`, overlapping `slide`,
///   and overlapping `insert_below`
/// - underflow panics on `pop`, `pop_n`, `slide`, and `insert_below`
#[test]
fn test_stack_ops_and_underflow() {
    let mut stack = Stack::new();
    assert_panics(|| stack.pop());

    // - stack grows downward, so top of stack is index 0 in top_slice_mut()
    // - overlapping slide(2, 1) (keep > drop): [50, 40, 30, 20, 10] ->
    //   [50, 40, 20, 10]
    // - overlapping insert_below(3, [99, 88]) (keep > inserted):
    //   [50, 40, 20, 99, 88, 10]
    for word in [10usize, 20, 30, 40, 50, 60] {
        stack.push(word);
    }
    assert_eq!((stack.len(), stack.pop()), (6, 60));
    stack.slide(2, 1);
    assert_eq!(stack.top_slice_mut(), &[50, 40, 20, 10]);
    stack.insert_below(3, &[99, 88]);
    assert_eq!(stack.top_slice_mut(), &[50, 40, 20, 99, 88, 10]);
    assert_eq!(stack.get_offset_to_sp(3), 99);
    stack.pop_n(5);
    assert_eq!(stack.top_slice_mut(), &[10]);

    // 1 word left: pop_n(2), slide(1, 1), and insert_below(2, ..) underflow
    assert_panics(|| stack.pop_n(2));
    assert_panics(|| stack.slide(1, 1));
    assert_panics(|| stack.insert_below(2, &[1]));
}

/// purpose: check all four stack frame layouts and GC pointer-root scanning
///
/// exercises:
/// - `EndFrame`, `UpdateFrame`, partially used `ApplicationFrame`, and large
///   `ContinuationFrame` (including raw-pointer branch lookup)
/// - `visit_frame_ptr_roots` walking frames top-to-bottom and stopping at
///   `EndFrame`
#[test]
fn test_stack_frames_and_root_scanning() {
    // put an invalid word below EndFrame so scanning past it will fail
    let mut stack = Stack::new();
    stack.push(0xDEAD);
    EndFrame::push(&mut stack);
    assert_eq!(unsafe { stack.top_frame_type() }, StackFrameType::End);
    let end_words = unsafe { EndFrame::from_mem(stack.top_slice_mut()) }.size_words();
    assert_eq!(end_words, FRAME_INFO_HEADER_WORDS);

    // UpdateFrame is 2 words [UpdateInfo, thunk_ptr] (slot 0 is ptr 0b1)
    let dummy_thunk = ClosureHeader::new(BlackholeInfo::static_addr());
    let thunk_ptr = NonNull::from(&dummy_thunk);
    UpdateFrame::push(&mut stack, thunk_ptr);
    assert_eq!(unsafe { stack.top_frame_type() }, StackFrameType::Update);
    let update_frame = unsafe { UpdateFrame::from_mem(stack.top_slice_mut()) };
    assert_eq!(update_frame.addr_updatable_closure(), thunk_ptr.cast());

    // - ApplicationFrame reuses original ApplicationInfo (slot i -> bit
    //   consumed + i); 3 of BITS+2 args remain so BITS-1 are already used
    // - bit 1 is set to check consumed args are skipped; live [100, 200, 300]
    //   use bitmap bits [BITS-1, BITS, BITS+1]
    let app_info = app_info_words(BITS + 2, &[1, BITS - 1, BITS + 1]);
    for arg in [300usize, 200, 100] {
        stack.push(arg);
    }
    ApplicationFrame::push_header(&mut stack, table_addr(&app_info), 3);
    let app_words = unsafe { ApplicationFrame::from_mem(stack.top_slice_mut()) }.size_words();
    assert_eq!(app_words, ApplicationFrame::HEADER_WORDS + 3);

    // - push ContinuationFrame with BITS+2 vars (1000..1000+BITS+2), ptrs at
    //   [0, 2, BITS+1]
    // - also check branch lookup through raw-pointer ContinuationInfo
    let cont_info = cont_info_words(BITS + 2, &[0, 2, BITS + 1], &[0x2000, 0x2010]);
    let live_vars: Vec<usize> = (1000..1000 + BITS + 2).collect();
    stack.push_frame(FRAME_INFO_HEADER_WORDS + live_vars.len(), |frame| {
        frame[0] = table_addr(&cont_info);
        frame[1..].copy_from_slice(&live_vars);
    });
    let cont_frame = unsafe { ContinuationFrame::from_mem(stack.top_slice_mut()) };
    assert_eq!(cont_frame.size_words(), 1 + BITS + 2);
    assert_eq!(cont_frame.cont_info().get_cont_at(1).addr().get(), 0x2010);

    // scan frames top-to-bottom: 3 from Cont, 2 from App, 1 from Update
    let mut roots = Vec::new();
    unsafe { stack.visit_frame_ptr_roots(|slot| roots.push(*slot)) };
    let thunk_addr = thunk_ptr.addr().get();
    assert_eq!(roots, [1000, 1002, 1000 + BITS + 1, 100, 300, thunk_addr]);
}

/// purpose: check `ClosureHeader` initialization, payload access, forwarding
/// address tagging, and `Cons` views
///
/// exercises:
/// - `ClosureHeader::init_zeroed` clearing non-zero memory and reporting size
/// - `read_payload_word`, `write_payload_word`, and `get_payload_ptr_field`
/// - `ClosureView::Cons` on 0-field and `BITS + 2` field constructors
/// - `get_fwd_addr` before and after `set_forwarding_addr` (clears tag bit)
#[test]
fn test_closure_header_and_cons_views() {
    // 0-field Cons has 0 bitmap words (non-zero con_tag follows 3-word header)
    let empty_info = cons_info_words(5, 0, &[]);
    let mut empty_cons = ClosureBuf::new(&empty_info, &[]);
    let ClosureView::Cons(empty_view) = empty_cons.view() else {
        panic!("expected 0-field Cons");
    };
    assert_eq!((empty_view.info.con_tag(), empty_view.fields.len()), (5, 0));

    // - ClosureHeader is 1 word, so total size is (1 + n_fields) * WORD
    // - prefill with 0xAA to check init_zeroed clears payload before GC scans
    let large_n = BITS + 2;
    let large_info = cons_info_words(9, large_n, &[0, BITS]);
    let mut cons = ClosureBuf::zeroed(&large_info, large_n);
    assert_eq!(cons.header().get_num_payload(), large_n);
    assert_eq!(cons.header().get_obj_sz_bytes(), (1 + large_n) * WORD);
    assert_eq!(
        (cons.read(0), cons.read(BITS), cons.read(BITS + 1)),
        (0, 0, 0)
    );

    // write pointer and non-pointer fields, including via ptr_slot directly
    cons.write(0, 11);
    cons.write(1, 22);
    cons.write(BITS + 1, 101);
    assert_eq!(cons.ptr_slot(1), None);
    unsafe { cons.ptr_slot(BITS).unwrap().write(77) };
    assert_eq!(cons.read(BITS), 77);
    let ClosureView::Cons(cons_view) = cons.view() else {
        panic!("expected Cons");
    };
    let fields = cons_view.fields;
    assert_eq!(cons_view.info.con_tag(), 9);
    assert_eq!((fields[0], fields[1]), (11, 22));
    assert_eq!((fields[BITS], fields[BITS + 1]), (77, 101));

    // bit 0 == 0 holds info ptr; bit 0 == 1 holds GC forwarding address
    let mut fwd_hdr = ClosureHeader::new(BlackholeInfo::static_addr());
    assert_eq!(fwd_hdr.get_fwd_addr(), None);
    fwd_hdr.set_forwarding_addr(0x1000);
    assert_eq!(fwd_hdr.get_fwd_addr(), Some(0x1000));
}

/// purpose: check in-place thunk updates (`Thunk -> Blackhole -> Indirection`)
///
/// exercises:
/// - `ClosureView::Thunk`, `ThunkClosure::blackhole`, `ClosureView::Blackhole`
/// - `BlackholeClosure::update_to_indirection` and `ClosureView::Indirection`
/// - shrinking traced payload while keeping original free vars and trailing
///   words intact
#[test]
fn test_thunk_blackhole_indirection_lifecycle() {
    let target_hdr = ClosureHeader::new(BlackholeInfo::static_addr());
    let target_ptr = NonNull::from(&target_hdr);

    // - start with a 3-pointer Thunk, then blackhole it in place
    // - BlackholeInfo has 1 non-ptr word (0b0) to stop GC tracing old free
    //   vars while reserving 1 word for the later Indirection overwrite
    // - original free_vars stay intact for the thunk prologue to read
    let thunk_info = thunk_info_words(0x2000, 3, &[0, 1, 2]);
    let mut thunk = ClosureBuf::new(&thunk_info, &[70, 71, 72]);
    let ClosureView::Thunk(thunk_view) = thunk.view() else {
        panic!("expected Thunk");
    };
    assert_eq!(thunk_view.free_vars, &[70, 71, 72]);
    thunk_view.blackhole();
    assert_eq!(thunk.header().get_num_payload(), 1);
    assert_eq!(thunk.ptr_slot(0), None);
    assert_eq!((thunk.read(0), thunk.read(1), thunk.read(2)), (70, 71, 72));

    // - overwrite Blackhole in place with Indirection -> target_ptr
    // - slot 0 becomes a GC pointer (0b1); trailing words [1, 2] stay intact
    let ClosureView::Blackhole(blackhole_view) = thunk.view() else {
        panic!("expected Blackhole");
    };
    let ind = blackhole_view.update_to_indirection(target_ptr);
    assert_eq!(ind.target, target_ptr);
    assert!(thunk.ptr_slot(0).is_some());
    assert_eq!((thunk.read(1), thunk.read(2)), (71, 72));
    let ClosureView::Indirection(ind_view) = thunk.view() else {
        panic!("expected Indirection");
    };
    assert_eq!(ind_view.target, target_ptr);
}

/// purpose: check `Fun` and `PAPClosure` views, argument order, and pointer
/// slots
///
/// exercises:
/// - `ClosureView::Fun` reading free vars and arity
/// - `PAPClosure::total_words`, `init_in_place` (multiple old and new args),
///   and `ClosureView::PAP`
/// - `ManagedObj` size and pointer-slot lookup across `[rem, n_args, func,
///   arg0..arg3]`
#[test]
fn test_fun_and_pap_closure_views() {
    // 6-arg Fun with pointer params at [0, 2] and free vars [333, 555]
    let fun_info = fun_info_words(0x5000, (2, &[0]), (6, &[0, 2]));
    let mut fun = ClosureBuf::new(&fun_info, &[333, 555]);
    let ClosureView::Fun(fun_view) = fun.view() else {
        panic!("expected Fun");
    };
    assert_eq!(fun_view.info.arity(), 6);
    assert_eq!(fun_view.free_vars, &[333, 555]);

    // - PAP invariant: n_args_applied (4) + arity_remaining (2) == arity (6)
    // - PAPInfo has 0 words; PAP tracks dynamic payload size (3 + 4) in header
    // - slots [rem, n_args, func, arg0..arg3] delegate arg ptr bits to fun's
    //   param bitmap ([0, 2] -> arg0, arg2); distinct args check [old.., new..]
    let fun_ptr: FunClosurePtr = fun.ptr().cast();
    let mut pap = ClosureBuf::pap(fun_ptr, 2, &[10, 20], &[30, 40]);
    let expected_words = PAPClosure::total_words(4);
    assert_eq!(pap.header().get_num_payload(), 3 + 4);
    assert_eq!(pap.header().get_obj_sz_bytes(), expected_words * WORD);
    let is_ptr: [bool; 7] = std::array::from_fn(|idx| pap.ptr_slot(idx).is_some());
    assert_eq!(is_ptr, [false, false, true, true, false, true, false]);

    let ClosureView::PAP(pap_view) = pap.view() else {
        panic!("expected PAP");
    };
    assert_eq!(pap_view.header.arity_remaining, 2);
    assert_eq!(pap_view.header.func, fun_ptr);
    assert_eq!(pap_view.applied_args, &[10, 20, 30, 40]);
}

// --- test helpers ---

// encode pointer slot indices into ceil(n_slots / BITS) bitmap words
fn bitmap_words(n_slots: usize, ptrs: &[usize]) -> Vec<usize> {
    let mut words = vec![0usize; n_slots.div_ceil(BITS)];
    for &idx in ptrs {
        assert!(idx < n_slots);
        words[idx / BITS] |= 1usize << (idx % BITS);
    }
    words
}

// build a raw info table: [tag, entry, count, bitmap..., extra...]
fn info_words(tag: usize, entry: usize, n: usize, ptrs: &[usize], tail: &[usize]) -> Vec<usize> {
    let mut words = vec![tag, entry, n];
    words.extend(bitmap_words(n, ptrs));
    words.extend_from_slice(tail);
    words
}

// build a FunInfo table with free-var and param pointer bitmaps
fn fun_info_words(entry: usize, free: (usize, &[usize]), params: (usize, &[usize])) -> Vec<usize> {
    let mut words = info_words(TyClosure::Fun as usize, entry, free.0, free.1, &[params.0]);
    words.extend(bitmap_words(params.0, params.1));
    words
}

// build a ThunkInfo table with entry address and payload bitmap
fn thunk_info_words(entry: usize, n_payload: usize, ptrs: &[usize]) -> Vec<usize> {
    info_words(TyClosure::Unevaluated as usize, entry, n_payload, ptrs, &[])
}

// build a ConsInfo table with field bitmap followed by con_tag
fn cons_info_words(con_tag: usize, n_fields: usize, ptrs: &[usize]) -> Vec<usize> {
    info_words(TyClosure::Cons as usize, DUMMY, n_fields, ptrs, &[con_tag])
}

// build a ContinuationInfo table with live-var bitmap and branch targets
fn cont_info_words(n_live: usize, ptrs: &[usize], alts: &[usize]) -> Vec<usize> {
    let tag = StackFrameType::Continuation as usize;
    let mut words = info_words(tag, DUMMY, n_live, ptrs, &[alts.len()]);
    words.extend_from_slice(alts);
    words
}

// build an ApplicationInfo table for n_args with its pointer bitmap
fn app_info_words(n_args: usize, ptrs: &[usize]) -> Vec<usize> {
    let tag = StackFrameType::Application as usize;
    info_words(tag, DUMMY, n_args, ptrs, &[])
}

// get a non-null raw pointer to the start of an info-table word buffer
fn table_ptr(table: &[usize]) -> NonNull<usize> {
    NonNull::from(table).cast::<usize>()
}

// expose the start address of an info-table buffer as a stack word
fn table_addr(table: &[usize]) -> usize {
    table.as_ptr().expose_provenance()
}

// assert that running op panics without aborting the test
fn assert_panics<T>(op: impl FnOnce() -> T) {
    assert!(catch_unwind(AssertUnwindSafe(op)).is_err());
}

// word-aligned buffer holding one closure for unit tests (no GC heap needed)
struct ClosureBuf(Vec<usize>);

impl ClosureBuf {
    // prefill with 0xAA so init_zeroed is always tested on dirty memory
    fn zeroed(info: &[usize], n_payload: usize) -> Self {
        let mut buf = Self(vec![0xAA; ClosureHeader::WORDS + n_payload]);
        let slot = buf.ptr().cast();
        unsafe { ClosureHeader::init_zeroed(slot, table_ptr(info), n_payload) };
        buf
    }

    // allocate a closure and fill its payload words from payload
    fn new(info: &[usize], payload: &[usize]) -> Self {
        let mut buf = Self::zeroed(info, payload.len());
        for (idx, &word) in payload.iter().enumerate() {
            buf.write(idx, word);
        }
        buf
    }

    // prefill with 0xAA and init_in_place a PAP holding [old.., new..]
    fn pap(func: FunClosurePtr, rem: usize, old: &[usize], new: &[usize]) -> Self {
        let mut buf = Self(vec![0xAA; PAPClosure::total_words(old.len() + new.len())]);
        let slot = buf.ptr().cast();
        let mut iter = new.iter().copied();
        let next = || iter.next().unwrap();
        unsafe { PAPClosure::init_in_place(slot, func, rem, old, new.len(), next) };
        buf
    }

    // get a mutable ClosurePtr to the start of the closure buffer
    fn ptr(&mut self) -> ClosurePtr {
        NonNull::from(self.0.as_mut_slice()).cast()
    }

    // borrow the leading ClosureHeader word
    fn header(&self) -> &ClosureHeader {
        unsafe { &*self.0.as_ptr().cast::<ClosureHeader>() }
    }

    // read payload word at idx through ClosureHeader
    fn read(&mut self, idx: usize) -> usize {
        unsafe { ClosureHeader::read_payload_word(self.ptr(), idx) }
    }

    // write payload word at idx through ClosureHeader
    fn write(&mut self, idx: usize, word: usize) {
        unsafe { ClosureHeader::write_payload_word(self.ptr(), idx, word) }
    }

    // return pointer-slot address at idx if GC treats it as a pointer
    fn ptr_slot(&mut self, idx: usize) -> Option<*mut usize> {
        unsafe { ClosureHeader::get_payload_ptr_field(self.ptr(), idx) }.map(|slot| slot.cast())
    }

    // decode the buffer into a typed ClosureView via its info table
    fn view<'a>(&'a mut self) -> ClosureView<'a, 'a> {
        unsafe { ClosureView::from_raw_ptr(self.ptr()) }
    }
}
