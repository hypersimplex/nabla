use super::*;
use ByteCode::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// purpose: verify unboxed unary and binary primop semantics and overflow/div0
/// guards directly without VM bytecode overhead
///
/// exercises:
/// - Int64Neg, Float64Neg, Float64FromInt64, Int64FromFloat64
/// - Int64Sub, Int64Div, Int64Lt, Float64Div, Float64Eq (-0.0 == 0.0)
/// - Int64Div traps on division by zero and i64::MIN / -1 overflow
#[test]
fn test_primops_unit() {
    let i64_w = |v: i64| v.cast_unsigned() as usize;
    let f64_w = |v: f64| v.to_bits() as usize;
    let to_f64 = |w: usize| f64::from_bits(w as u64);

    assert_eq!(exec_unary_primop(Int64Neg, i64_w(7)) as i64, -7);
    assert_eq!(to_f64(exec_unary_primop(Float64Neg, f64_w(2.5))), -2.5);
    assert_eq!(to_f64(exec_unary_primop(Float64FromInt64, i64_w(-3))), -3.0);
    assert_eq!(exec_unary_primop(Int64FromFloat64, f64_w(-3.9)) as i64, -3);

    assert_eq!(exec_bin_primop(Int64Sub, i64_w(5), i64_w(17)) as i64, -12);
    assert_eq!(exec_bin_primop(Int64Div, i64_w(-12), i64_w(5)) as i64, -2);
    assert_eq!(exec_bin_primop(Int64Lt, i64_w(-2), i64_w(1)), 1);
    assert_eq!(
        to_f64(exec_bin_primop(Float64Div, f64_w(6.0), f64_w(-2.0))),
        -3.0
    );
    assert_eq!(exec_bin_primop(Float64Eq, f64_w(-0.0), f64_w(0.0)), 1);

    assert!(catch_unwind(|| exec_bin_primop(Int64Div, i64_w(5), i64_w(0))).is_err());
    assert!(catch_unwind(|| exec_bin_primop(Int64Div, i64_w(i64::MIN), i64_w(-1))).is_err());
}

/// purpose: verify register loads/moves, conditional branches, Jump, and
/// primop opcode dispatch in Vm::exec
///
/// exercises:
/// - LoadIntImm, LoadFloatImm, Mov, Jump, and ReturnPrim (to EndFrame)
/// - BranchIfEqInt and BranchIfEqFloat (fall-through and taken, incl. -0.0 == 0.0)
/// - unary and binary primop opcode wiring through Vm::exec
#[test]
fn test_exec_regs_and_branches() {
    let mut prog = Prog::default();
    let [lbl_int_ok, lbl_flt_ok, lbl_fail, lbl_done] = prog.labels();

    // BranchIfEqInt: fall-through (-2 != 0), then taken (-2 == -2)
    prog.load_int(0, 5)
        .load_int(1, 7)
        .ins(Int64Sub, &[2, 0, 1])
        .branch_eq_int(2, 0, lbl_fail)
        .branch_eq_int(2, -2, lbl_int_ok)
        .ins(FailMatch, &[]);

    // BranchIfEqFloat: fall-through (-0.0 != 1.0), then taken (-0.0 == 0.0)
    prog.bind(lbl_int_ok);
    prog.load_float(3, -0.0)
        .branch_eq_float(3, 1.0, lbl_fail)
        .branch_eq_float(3, 0.0, lbl_flt_ok)
        .ins(FailMatch, &[]);

    // unary primop dispatch (Int64Neg: -(-2) = 2), Mov r2 -> r4, Jump past FailMatch
    prog.bind(lbl_flt_ok);
    prog.ins(Int64Neg, &[2, 2]).ins(Mov, &[4, 2]).jump(lbl_done);

    prog.bind(lbl_fail);
    prog.ins(FailMatch, &[]);

    prog.bind(lbl_done);
    prog.ins(ReturnPrim, &[4]);

    assert_eq!(prog.run() as i64, 2);
}

/// purpose: verify lazy heap-thunk evaluation, deferred Blackhole, and chained
/// in-place memoization via UpdateFrame
///
/// exercises:
/// - heap-allocated let-bound thunks (outer -> inner) with free vars
/// - LoadField before deferred Blackhole, HeapAllocClosure / PopulateClosure
/// - chained UpdateFrames updated in LIFO order to Indirection(Cons)
/// - EnterClosure chasing Indirection on both thunks and halting on EndFrame
#[test]
fn test_thunk_chained_update_and_indirection() {
    let mut prog = Prog::default();
    let [lbl_outer, lbl_inner, lbl_re_inner, lbl_re_outer, lbl_ok] = prog.labels();

    let cons_info = prog.cons_info(1, 2, 0);
    let inner_info = prog.thunk_info(lbl_inner, 2, 0);
    let outer_info = prog.thunk_info(lbl_outer, 1, 0b1);
    let cont_re_inner = prog.cont_info(2, 0b11, &[lbl_re_inner]);
    let cont_re_outer = prog.cont_info(1, 0b1, &[lbl_re_outer]);

    // let inner = THUNK(30, 12), outer = THUNK(inner); enter outer
    prog.load_int(1, 30)
        .load_int(2, 12)
        .ins(HeapAllocClosure, &[3, inner_info])
        .ins(PopulateClosure, &[3, 0, 1])
        .ins(PopulateClosure, &[3, 1, 2])
        .ins(HeapAllocClosure, &[4, outer_info])
        .ins(PopulateClosure, &[4, 0, 3])
        .ins(PushContinuation, &[cont_re_inner, 4, 3])
        .ins(EnterClosure, &[4]);

    // outer: read inner before deferred Blackhole, then enter inner
    prog.bind(lbl_outer);
    prog.ins(LoadField, &[1, 0, 0])
        .ins(Blackhole, &[0])
        .ins(EnterClosure, &[1]);

    // inner: read [30, 12], blackhole self, return Cons(tag=1, 30, 12)
    prog.bind(lbl_inner);
    prog.ins(LoadField, &[1, 0, 0])
        .ins(LoadField, &[2, 0, 1])
        .ins(Blackhole, &[0])
        .ins(HeapAllocClosure, &[3, cons_info])
        .ins(PopulateClosure, &[3, 0, 1])
        .ins(PopulateClosure, &[3, 1, 2])
        .ins(ReturnAddr, &[3]);

    // r1 = outer, r2 = inner: re-enter memoized inner (traps if still Blackhole)
    prog.bind(lbl_re_inner);
    prog.ins(PushContinuation, &[cont_re_outer, 1])
        .ins(EnterClosure, &[2]);

    // - r0 = Cons(30, 12), r1 = outer: verify fields via LoadField
    // - clobber r0 before re-entering outer so EndFrame must write WHNF into regs[0]
    prog.bind(lbl_re_outer);
    prog.ins(LoadField, &[2, 0, 0])
        .ins(LoadField, &[3, 0, 1])
        .ins(Int64Sub, &[2, 2, 3])
        .branch_eq_int(2, 18, lbl_ok)
        .ins(FailMatch, &[]);
    prog.bind(lbl_ok);
    prog.load_int(0, 0).ins(EnterClosure, &[1]);

    let _ = aligned_ptr::<ClosureHeader>(prog.run());
}

/// purpose: verify ContinuationFrame live-var save/restore, vectored Cons
/// dispatch (both 0-field static and multi-field heap), UnpackCons, and
/// ReturnPrim to a 1-alt continuation
///
/// exercises:
/// - PushContinuation capturing 2 live regs and restoring them into regs[1..=2]
/// - ReturnAddr vectored dispatch for both con_tag 0 (0-field static Cons) and
///   con_tag 1 (2-field heap Cons) plus UnpackCons field extraction
/// - ReturnPrim returning to a 1-alt ContinuationFrame with 1 live reg
#[test]
fn test_continuation_cons_and_prim_live_vars() {
    let mut prog = Prog::default();
    let [lbl_nil, lbl_pair, lbl_prim_cont] = prog.labels();

    // 2-ctor ADT: Nil (tag 0, 0-field static) and Pair (tag 1, 2-field heap)
    let nil_cons = prog.static_cons(0);
    let pair_info = prog.cons_info(1, 2, 0);
    let cont_adt = prog.cont_info(2, 0, &[lbl_nil, lbl_pair]);
    let cont_prim = prog.cont_info(1, 0, &[lbl_prim_cont]);

    // push ReturnPrim cont(live=[100]), then ADT cont(live=[10, 3]) and return Nil
    prog.load_int(0, 100)
        .ins(PushContinuation, &[cont_prim, 0])
        .load_int(1, 10)
        .load_int(2, 3)
        .ins(PushContinuation, &[cont_adt, 1, 2])
        .ins(LoadGlobal, &[3, nil_cons])
        .ins(ReturnAddr, &[3]);

    // tag 0 (Nil): r1 = 10, r2 = 3 -> live [10 - 3 = 7, 2], then return Pair(30, 12)
    prog.bind(lbl_nil);
    prog.ins(Int64Sub, &[1, 1, 2])
        .load_int(2, 2)
        .load_int(3, 30)
        .load_int(4, 12)
        .ins(HeapAllocClosure, &[5, pair_info])
        .ins(PopulateClosure, &[5, 0, 3])
        .ins(PopulateClosure, &[5, 1, 4])
        .ins(PushContinuation, &[cont_adt, 1, 2])
        .ins(ReturnAddr, &[5]);

    // tag 1 (Pair): r0 = Pair(30, 12), r1 = 7, r2 = 2 -> ((30 - 12) - 7) * 2 = 22
    prog.bind(lbl_pair);
    prog.ins(UnpackCons, &[3, 0])
        .ins(Int64Sub, &[0, 3, 4])
        .ins(Int64Sub, &[0, 0, 1])
        .ins(Int64Mul, &[0, 0, 2])
        .ins(ReturnPrim, &[0]);

    // r0 = 22, r1 = 100 -> 100 - 22 = 78 -> halt on EndFrame
    prog.bind(lbl_prim_cont);
    prog.ins(Int64Sub, &[0, 1, 0]).ins(ReturnPrim, &[0]);

    assert_eq!(prog.run() as i64, 78);
}

/// purpose: verify Apply on Thunk, runtime Indirection -> Fun, exact Fun,
/// and over-saturated Fun
///
/// exercises:
/// - Apply on Thunk spilling ApplicationFrame under UpdateFrame and updating
///   to Indirection(fun_wrap)
/// - second Apply on memoized thunk chasing runtime Indirection -> Fun
/// - Apply register-swap staging ([r2, r1]) and callee-reg overlap in prepare_apply
/// - over-saturated Fun pushing excess args into suffix ApplicationFrame and resuming
#[test]
fn test_apply_indirection_thunk_and_oversat_fun() {
    let mut prog = Prog::default();
    let [lbl_thunk, lbl_wrap, lbl_sub2, lbl_second] = prog.labels();

    // wrap(x) drops dummy x and returns sub2; sub2(a, b) = a - b
    let app3_info = prog.app_info(3, 0);
    let fun_sub2 = prog.static_fun(lbl_sub2, 2, 0);
    let fun_wrap = prog.static_fun(lbl_wrap, 1, 0);
    let wrap_thunk = prog.static_thunk(lbl_thunk);
    let cont_second = prog.cont_info(0, 0, &[lbl_second]);

    // - call 1: Apply [dummy=9, a=50, b=8] to wrap_thunk -> updates to Indirection(wrap)
    // - swap r1/r2 and overwrite callee reg r3 to test prepare_apply tmp buffering
    prog.ins(PushContinuation, &[cont_second])
        .load_int(1, 50)
        .load_int(2, 9)
        .ins(LoadGlobal, &[3, wrap_thunk])
        .load_int(4, 8)
        .ins(Apply, &[3, app3_info, 2, 1, 4]);

    prog.bind(lbl_thunk);
    prog.ins(Blackhole, &[0])
        .ins(LoadGlobal, &[0, fun_wrap])
        .ins(ReturnAddr, &[0]);

    // wrap(r0=fun, r1=dummy): return sub2 (suffix AppFrame delivers [a, b])
    prog.bind(lbl_wrap);
    prog.ins(LoadGlobal, &[0, fun_sub2]).ins(ReturnAddr, &[0]);

    // sub2(r0=fun, r1=a, r2=b): a - b
    prog.bind(lbl_sub2);
    prog.ins(Int64Sub, &[0, 1, 2]).ins(ReturnPrim, &[0]);

    // call 2 (r0 = 42): re-apply memoized wrap_thunk (now Indirection -> fun_wrap)
    prog.bind(lbl_second);
    prog.load_int(1, 0)
        .load_int(2, 10)
        .ins(LoadGlobal, &[3, wrap_thunk])
        .ins(Apply, &[3, app3_info, 1, 0, 2]);

    assert_eq!(prog.run() as i64, 32);
    assert_eq!(indirection_target(wrap_thunk), Some(fun_wrap));
}

/// purpose: verify PAP construction, PAP-on-PAP chaining, and over-saturated PAP
///
/// exercises:
/// - under-saturated Fun -> PAP1, under-saturated PAP1 -> PAP2 (flattened args)
/// - over-saturated PAP2 (n_args > arity_remaining) pushing suffix ApplicationFrame
///   and prepending PAP.applied_args in registers
#[test]
fn test_apply_pap_chaining_and_oversat() {
    let mut prog = Prog::default();
    let [lbl_after_pap1, lbl_after_pap2, lbl_outer, lbl_inner] = prog.labels();

    // outer(a, b, c, d, e) = (((a - b) / c) * d) - e -> inner(res); inner(x) = res - x
    let app1_info = prog.app_info(1, 0);
    let app4_info = prog.app_info(4, 0);
    let outer_fun = prog.static_fun(lbl_outer, 5, 0);
    let inner_fun_info = prog.fun_info(lbl_inner, 1, 0, 1, 0);
    let cont_pap1 = prog.cont_info(0, 0, &[lbl_after_pap1]);
    let cont_pap2 = prog.cont_info(0, 0, &[lbl_after_pap2]);

    // Fun(arity=5) + [100] -> PAP1(rem=4, old=[100])
    prog.ins(PushContinuation, &[cont_pap1])
        .load_int(1, 100)
        .ins(LoadGlobal, &[2, outer_fun])
        .ins(Apply, &[2, app1_info, 1]);

    // PAP1 + [30] -> PAP2(rem=3, old=[100, 30])
    prog.bind(lbl_after_pap1);
    prog.ins(PushContinuation, &[cont_pap2])
        .load_int(1, 30)
        .ins(Apply, &[0, app1_info, 1]);

    // - PAP2 + [5, 2, 3, 4] saturates outer (overlapping shift 1..=3 -> 3..=5)
    // - excess arg [4] spills into a suffix ApplicationFrame for inner
    prog.bind(lbl_after_pap2);
    prog.load_int(1, 5)
        .load_int(2, 2)
        .load_int(3, 3)
        .load_int(4, 4)
        .ins(Apply, &[0, app4_info, 1, 2, 3, 4]);

    // outer(100, 30, 5, 2, 3) -> (((100 - 30) / 5) * 2) - 3 = 25 -> inner(25)
    prog.bind(lbl_outer);
    prog.ins(Int64Sub, &[1, 1, 2])
        .ins(Int64Div, &[1, 1, 3])
        .ins(Int64Mul, &[1, 1, 4])
        .ins(Int64Sub, &[1, 1, 5])
        .ins(HeapAllocClosure, &[0, inner_fun_info])
        .ins(PopulateClosure, &[0, 0, 1])
        .ins(ReturnAddr, &[0]);

    // inner(r0=closure, r1=4) -> 25 - 4 = 21
    prog.bind(lbl_inner);
    prog.ins(LoadField, &[2, 0, 0])
        .ins(Int64Sub, &[0, 2, 1])
        .ins(ReturnPrim, &[0]);

    assert_eq!(prog.run() as i64, 21);
}

/// purpose: verify GC root tracing and relocation at alloc_words_at_apply_safepoint
/// with all four stack frame types and a PAP callee live simultaneously
///
/// exercises:
/// - copying GC (A -> B, 24 words/semispace) triggered inside alloc_pap (PAP1 -> PAP2)
/// - PAP1 extra_root tracing (func + applied_args relocation) and post-GC re-read
/// - UpdateFrame (heap blackhole), ApplicationFrame, mixed ptr/non-ptr
///   ContinuationFrame, EndFrame, and spilled Apply args across GC
#[test]
fn test_gc_safepoint_relocates_all_four_frames() {
    let mut prog = Prog::default();
    let [
        lbl_thunk,
        lbl_pap1,
        lbl_inner,
        lbl_after,
        lbl_done,
        lbl_fail,
    ] = prog.labels();

    // closures: Box(int) [2w], dead [5w], thunk [2w], inner(orig_arg0; a, b, c) [2w]
    let box_info = prog.cons_info(0, 1, 0);
    let dead_info = prog.cons_info(0, 4, 0);
    let thunk_info = prog.thunk_info(lbl_thunk, 0, 0);
    let inner_info = prog.fun_info(lbl_inner, 1, 0, 3, 0b111);

    let app_box = prog.app_info(1, 0b1);
    let cont_pap1 = prog.cont_info(0, 0, &[lbl_pap1]);
    // - cont_after captures [Box(1000) ptr, orig_addr non-ptr snapshot, thunk ptr]
    // - rooting thunk here forwards old thunk in semispace A so UpdateFrame must
    //   relocate to B and overwrite thunk_reloc to Indirection(PAP2)
    let cont_after = prog.cont_info(3, 0b101, &[lbl_after]);
    let cont_done = prog.cont_info(1, 0, &[lbl_done]);

    // - allocate Box(1000), thunk, and Box(200), then push Cont and Apply thunk
    // - stacks all 4 frames: Update(thunk) | App([Box(200)]) | Cont | End
    prog.load_int(0, 1000)
        .ins(HeapAllocClosure, &[1, box_info])
        .ins(PopulateClosure, &[1, 0, 0])
        .ins(HeapAllocClosure, &[0, thunk_info])
        .load_int(2, 200)
        .ins(HeapAllocClosure, &[3, box_info])
        .ins(PopulateClosure, &[3, 0, 2])
        .ins(PushContinuation, &[cont_after, 1, 1, 0])
        .ins(Apply, &[0, app_box, 3]);

    // - blackhole thunk and store orig Box(10) addr as test-only non-ptr in inner
    // - fast-path alloc PAP1 = inner([Box(10)]) (5w); Box(10) is only rooted via PAP1
    prog.bind(lbl_thunk);
    prog.ins(Blackhole, &[0])
        .load_int(1, 10)
        .ins(HeapAllocClosure, &[2, box_info])
        .ins(PopulateClosure, &[2, 0, 1])
        .ins(HeapAllocClosure, &[3, inner_info])
        .ins(PopulateClosure, &[3, 0, 2])
        .ins(PushContinuation, &[cont_pap1])
        .ins(Apply, &[3, app_box, 2]);

    // - fill semispace A (22/24w), then PAP1([Box(20)]) triggers GC (6w PAP2 > 2w free)
    // - returning PAP2 updates relocated thunk and pops App([Box(200)]) to saturate inner
    prog.bind(lbl_pap1);
    prog.ins(HeapAllocClosure, &[1, dead_info])
        .load_int(2, 20)
        .ins(HeapAllocClosure, &[3, box_info])
        .ins(PopulateClosure, &[3, 0, 2])
        .ins(Apply, &[0, app_box, 3]);

    // verify Box(10) relocated through PAP1 callee root, then (200 - 20) / 10 = 18
    prog.bind(lbl_inner);
    prog.ins(LoadField, &[4, 0, 0])
        .ins(Int64Eq, &[4, 1, 4])
        .branch_eq_int(4, 1, lbl_fail)
        .ins(UnpackCons, &[4, 1])
        .ins(UnpackCons, &[5, 2])
        .ins(UnpackCons, &[6, 3])
        .ins(Int64Sub, &[0, 6, 5])
        .ins(Int64Div, &[0, 0, 4])
        .ins(ReturnPrim, &[0]);

    // - r0 = 18, r1 = Box(1000)_reloc, r2 = orig_addr, r3 = thunk_reloc
    // - verify Box(1000) relocated and re-enter thunk_reloc (traps unless updated)
    prog.bind(lbl_after);
    prog.ins(Int64Eq, &[4, 1, 2])
        .branch_eq_int(4, 1, lbl_fail)
        .ins(UnpackCons, &[4, 1])
        .ins(Int64Add, &[0, 0, 4])
        .ins(PushContinuation, &[cont_done, 0])
        .ins(EnterClosure, &[3]);

    // r0 = PAP2 (from memoized thunk_reloc), r1 = 1018
    prog.bind(lbl_done);
    prog.ins(ReturnPrim, &[1]);

    prog.bind(lbl_fail);
    prog.ins(FailMatch, &[]);

    assert_eq!(prog.run_with_heap(48) as i64, 1018);
}

/// purpose: verify critical STG safety guards panic as expected and Vm::drop
/// always cleans up the stack on unwind
///
/// exercises:
/// - Blackhole cycle detection, unblackholed UpdateFrame guard, and Apply
///   rejecting a non-callable Cons closure
/// - ReturnPrim rejecting an unexpected UpdateFrame and code_ptr_to_pc OOB check
/// - Vm::drop sentinel/frame cleanup leaving stack.len() == 0 after every panic
#[test]
fn test_essential_traps_and_unwind() {
    let mut heap = GC::<ClosureHeader>::new(4096);
    let mut stack = Stack::new();

    let mut assert_traps = |build: fn(&mut Prog)| {
        let mut prog = Prog::default();
        // fresh regs per subcase avoid leaving dangling pointers from prior panics
        let mut regs = Regs::new();
        build(&mut prog);
        assert!(
            catch_unwind(AssertUnwindSafe(
                || prog.run_on(&mut regs, &mut stack, &mut heap)
            ))
            .is_err()
        );
        assert_eq!(stack.len(), 0);
    };

    // Blackhole cycle: thunk re-enters itself after emitting Blackhole
    assert_traps(|prog| {
        let lbl_thunk = prog.label();
        let cyclic_thunk = prog.static_thunk(lbl_thunk);
        prog.ins(LoadGlobal, &[0, cyclic_thunk])
            .ins(EnterClosure, &[0]);
        prog.bind(lbl_thunk);
        prog.ins(Blackhole, &[0]).ins(EnterClosure, &[0]);
    });

    // UpdateFrame rejecting a thunk that returned without emitting Blackhole
    assert_traps(|prog| {
        let lbl_thunk = prog.label();
        let unblackholed_thunk = prog.static_thunk(lbl_thunk);
        let cons_closure = prog.static_cons(0);
        prog.ins(LoadGlobal, &[0, unblackholed_thunk])
            .ins(EnterClosure, &[0]);
        prog.bind(lbl_thunk);
        prog.ins(LoadGlobal, &[0, cons_closure])
            .ins(ReturnAddr, &[0]);
    });

    // applying arguments to a non-callable Cons closure
    assert_traps(|prog| {
        let app1_info = prog.app_info(1, 0);
        let cons_closure = prog.static_cons(0);
        prog.load_int(0, 1)
            .ins(LoadGlobal, &[1, cons_closure])
            .ins(Apply, &[1, app1_info, 0]);
    });

    // ReturnPrim encountering an UpdateFrame instead of Continuation or EndFrame
    assert_traps(|prog| {
        let lbl_thunk = prog.label();
        let bad_prim_thunk = prog.static_thunk(lbl_thunk);
        prog.ins(LoadGlobal, &[0, bad_prim_thunk])
            .ins(EnterClosure, &[0]);
        prog.bind(lbl_thunk);
        prog.ins(Blackhole, &[0])
            .load_int(0, 1)
            .ins(ReturnPrim, &[0]);
    });

    // out-of-bounds code pointer rejected by code_ptr_to_pc
    let dummy_code = [0usize; 2];
    assert!(catch_unwind(|| code_ptr_to_pc(&dummy_code, aligned_ptr(0x1000))).is_err());
}

// --- test helpers ---

const DUMMY: usize = 1;

#[derive(Copy, Clone)]
struct Label(usize);

/// zero-macro STG test assembler with pinned tables/closures and VM runner
#[derive(Default)]
struct Prog {
    code: Vec<usize>,
    // raw heap slices avoid Box retagging and &mut invalidation of exposed ptrs
    mem: Vec<*mut [usize]>,
    labels: Vec<Option<usize>>,
    jumps: Vec<(usize, Label)>,
    mem_patches: Vec<(usize, usize, Label)>,
}

impl Drop for Prog {
    fn drop(&mut self) {
        for &ptr in &self.mem {
            unsafe { drop(Box::from_raw(ptr)) };
        }
    }
}

impl Prog {
    // allocate a fresh unbound code label
    fn label(&mut self) -> Label {
        let id = self.labels.len();
        self.labels.push(None);
        Label(id)
    }

    // allocate N fresh unbound code labels
    fn labels<const N: usize>(&mut self) -> [Label; N] {
        std::array::from_fn(|_| self.label())
    }

    // bind label to the current bytecode offset
    fn bind(&mut self, label: Label) {
        assert!(self.labels[label.0].is_none(), "label already bound");
        self.labels[label.0] = Some(self.code.len());
    }

    // emit an opcode followed by its raw operand words
    fn ins(&mut self, op: ByteCode, args: &[usize]) -> &mut Self {
        self.code.push(op as usize);
        self.code.extend_from_slice(args);
        self
    }

    // emit LoadIntImm with signed i64 bit-cast
    fn load_int(&mut self, dst: usize, val: i64) -> &mut Self {
        self.ins(LoadIntImm, &[dst, val.cast_unsigned() as usize])
    }

    // emit LoadFloatImm with f64 bit pattern
    fn load_float(&mut self, dst: usize, val: f64) -> &mut Self {
        self.ins(LoadFloatImm, &[dst, val.to_bits() as usize])
    }

    // emit a placeholder jump target word to be patched in run_on
    fn emit_target(&mut self, target: Label) -> &mut Self {
        self.jumps.push((self.code.len(), target));
        self.code.push(0);
        self
    }

    // emit unconditional Jump to target
    fn jump(&mut self, target: Label) -> &mut Self {
        self.ins(Jump, &[]).emit_target(target)
    }

    // emit BranchIfEqInt comparing regs[src] against signed val
    fn branch_eq_int(&mut self, src: usize, val: i64, target: Label) -> &mut Self {
        self.ins(BranchIfEqInt, &[src, val.cast_unsigned() as usize])
            .emit_target(target)
    }

    // emit BranchIfEqFloat comparing regs[src] against f64 val
    fn branch_eq_float(&mut self, src: usize, val: f64, target: Label) -> &mut Self {
        self.ins(BranchIfEqFloat, &[src, val.to_bits() as usize])
            .emit_target(target)
    }

    // allocate a pinned raw slice with mutable provenance for patching and CAF updates
    fn alloc_mem(&mut self, words: Vec<usize>, patches: &[(usize, Label)]) -> usize {
        let idx = self.mem.len();
        let raw = Box::into_raw(words.into_boxed_slice());
        self.mem.push(raw);
        for &(word_idx, label) in patches {
            self.mem_patches.push((idx, word_idx, label));
        }
        raw.cast::<usize>().expose_provenance()
    }

    // build common [tag, entry, n_words, optional ptr_mask] info header
    fn info_header(tag: usize, entry: usize, n_words: usize, ptr_mask: usize) -> Vec<usize> {
        // single-word bitmap helper: reject >64 slots or stray bits on empty payload
        assert!(n_words <= usize::BITS as usize);
        assert!(n_words > 0 || ptr_mask == 0);
        let mut words = vec![tag, entry, n_words];
        if n_words > 0 {
            words.push(ptr_mask);
        }
        words
    }

    // build a ConsInfo table with con_tag after the field bitmap
    fn cons_info(&mut self, con_tag: usize, n_fields: usize, ptr_mask: usize) -> usize {
        let mut words = Self::info_header(TyClosure::Cons as usize, DUMMY, n_fields, ptr_mask);
        words.push(con_tag);
        self.alloc_mem(words, &[])
    }

    // build a ThunkInfo table reserving at least 1 payload word for Indirection
    fn thunk_info(&mut self, entry: Label, n_free: usize, ptr_mask: usize) -> usize {
        let words = Self::info_header(TyClosure::Unevaluated as usize, 0, n_free.max(1), ptr_mask);
        self.alloc_mem(words, &[(1, entry)])
    }

    // build a FunInfo table with free-var and parameter bitmaps
    fn fun_info(
        &mut self,
        entry: Label,
        n_free: usize,
        free_mask: usize,
        arity: usize,
        param_mask: usize,
    ) -> usize {
        // single-word param bitmap requires 1..=64 parameters
        assert!(arity > 0 && arity <= usize::BITS as usize);
        let mut words = Self::info_header(TyClosure::Fun as usize, 0, n_free, free_mask);
        words.extend_from_slice(&[arity, param_mask]);
        self.alloc_mem(words, &[(1, entry)])
    }

    // build a ContinuationInfo table with live-var bitmap and branch targets
    fn cont_info(&mut self, n_live: usize, ptr_mask: usize, alts: &[Label]) -> usize {
        let mut words = Self::info_header(
            StackFrameType::Continuation as usize,
            DUMMY,
            n_live,
            ptr_mask,
        );
        words.push(alts.len());
        let alts_offset = words.len();
        words.resize(alts_offset + alts.len(), 0);
        let addr = self.alloc_mem(words, &[]);
        let idx = self.mem.len() - 1;
        for (i, &label) in alts.iter().enumerate() {
            self.mem_patches.push((idx, alts_offset + i, label));
        }
        addr
    }

    // build an ApplicationInfo table for n_args with its pointer bitmap
    fn app_info(&mut self, n_args: usize, ptr_mask: usize) -> usize {
        let words = Self::info_header(
            StackFrameType::Application as usize,
            DUMMY,
            n_args,
            ptr_mask,
        );
        self.alloc_mem(words, &[])
    }

    // allocate a 0-field static Cons closure
    fn static_cons(&mut self, con_tag: usize) -> usize {
        let info = self.cons_info(con_tag, 0, 0);
        self.alloc_mem(vec![info], &[])
    }

    // allocate a 0-free-var static Fun closure
    fn static_fun(&mut self, entry: Label, arity: usize, param_mask: usize) -> usize {
        let info = self.fun_info(entry, 0, 0, arity, param_mask);
        self.alloc_mem(vec![info], &[])
    }

    // allocate a 0-free-var static CAF thunk (1 padding word for Indirection)
    fn static_thunk(&mut self, entry: Label) -> usize {
        let info = self.thunk_info(entry, 0, 0);
        self.alloc_mem(vec![info, 0], &[])
    }

    // patch labels/code pointers, execute on the given VM state, and return regs[0]
    fn run_on(
        &mut self,
        regs: &mut Regs,
        stack: &mut Stack,
        heap: &mut GC<ClosureHeader>,
    ) -> usize {
        for &(patch_slot, label) in &self.jumps {
            self.code[patch_slot] = self.labels[label.0].expect("unbound jump label");
        }
        for &(mem_idx, word_idx, label) in &self.mem_patches {
            let pc = self.labels[label.0].expect("unbound info label");
            let code_addr = unsafe { self.code.as_ptr().add(pc) }.expose_provenance();
            debug_assert!(word_idx < self.mem[mem_idx].len());
            // write through raw pointer so previously exposed info pointers stay valid
            unsafe {
                self.mem[mem_idx]
                    .cast::<usize>()
                    .add(word_idx)
                    .write(code_addr)
            };
        }
        {
            let mut vm = Vm::new(&self.code, regs, stack, heap);
            vm.exec();
        }
        assert_eq!(stack.len(), 0);
        regs[0]
    }

    // execute with a fresh stack, regs, and heap sized to heap_words words
    fn run_with_heap(&mut self, heap_words: usize) -> usize {
        let mut heap = GC::<ClosureHeader>::new(heap_words * std::mem::size_of::<usize>());
        let mut stack = Stack::new();
        let mut regs = Regs::new();
        self.run_on(&mut regs, &mut stack, &mut heap)
    }

    // execute with the default 512-word test heap
    fn run(&mut self) -> usize {
        self.run_with_heap(512)
    }
}

// return Indirection target address if closure was updated in place
fn indirection_target(closure: usize) -> Option<usize> {
    match unsafe { ClosureView::from_raw_ptr(aligned_ptr(closure)) } {
        ClosureView::Indirection(ind) => Some(ind.target.addr().get()),
        _ => None,
    }
}
