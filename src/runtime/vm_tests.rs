use super::*;
use ByteCode::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// purpose: verify basic stack indexing, control-flow jumps, and primop
/// encoding
///
/// exercises:
/// - `Slide` (asymmetric `keep != drop`) and `PushLocal` non-zero stack offset
/// - `Int64Sub` / `Int64Div` and `PopRegInt` / `PushRegInt` roundtrip
/// - `BranchIfEqInt` (both fall-through and taken paths) and unconditional
///   `Jump`
/// - `Float64#` bit-casting (`Float64FromInt64`, `Float64Div`,
///   `Int64FromFloat64`) and `ReturnInt`
#[test]
fn test_stack_branches_and_primops() {
    let mut prog = Prog::default();
    let [lbl_branch_ok, lbl_fail, lbl_done] = prog.labels();

    // - stack ops (sp[0] on left): [5, 20, 100] -> Slide(1, 2) -> [5];
    //   PushLocal(1) on [17, 5] -> [5, 17, 5]
    // - primops (arg_0 at sp[0], arg_1 at sp[1]):
    //   (5 - 17) = -12, (-12 / 5) = -2 -> regs.prim_i64
    prog.push_int(100).push_int(20).push_int(5).slide(1, 2);
    prog.push_int(17).push_local(1);
    prog.ops(&[Int64Sub, Int64Div, PopRegInt]);

    // BranchIfEqInt compares regs.prim_i64 (not stack):
    // fall-through (-2 != 0), then taken (-2 == -2)
    prog.branch_eq_int(0, lbl_fail);
    prog.branch_eq_int(-2, lbl_branch_ok).op(FailMatch);

    // Int64# <-> Float64# casts and float division:
    // 6.0 / -2.0 = -3.0 -> -3, then Jump past lbl_fail
    prog.bind(lbl_branch_ok);
    prog.ops(&[PushRegInt, Float64FromInt64]);
    prog.push_float(6.0).ops(&[Float64Div, Int64FromFloat64]);
    prog.jump(lbl_done);

    // shared trap target for unexpected branches or failed Jump
    prog.bind(lbl_fail);
    prog.op(FailMatch);

    // return final unboxed Int64# result (-3)
    prog.bind(lbl_done);
    prog.op(ReturnInt);

    assert_eq!(prog.run().prim_i64, -3);
}

/// purpose: verify lazy thunk evaluation, in-place memoization, and dispatch
/// based on constructor data
///
/// exercises:
/// - stacked `UpdateFrame`s across chained thunks
///   (`outer_thunk -> inner_thunk`) updated in LIFO order
/// - multi-free-var `PushClosureField` and `HeapAllocClosure` /
///   `PopulateClosure` for `Cons`
/// - vectored `ContinuationFrame` alternative selection by `con_tag` and
///   `UnpackCons`
/// - `EnterClosure` chasing `Indirection` and halting on `EndFrame` with the
///   memoized `Cons` in `regs.ptr`
#[test]
fn test_thunk_update_indirection_and_vectored_cons() {
    let mut prog = Prog::default();
    let [lbl_outer_thunk, lbl_inner_thunk, lbl_alt_tag0, lbl_alt_tag1] = prog.labels();

    // Cons(tag = 1, 2 non-ptr fields) and chained static thunks:
    // outer_thunk -> inner_thunk(30, 12)
    let cons_info = prog.cons_info(1, 2, 0);
    let inner_thunk = prog.static_thunk(lbl_inner_thunk, &[Free::Word(30), Free::Word(12)]);
    let outer_thunk = prog.static_thunk(lbl_outer_thunk, &[Free::Ptr(inner_thunk)]);

    // cont_dispatch_info dispatches by Cons tag (0 -> tag0, 1 -> tag1)
    let cont_dispatch_info = prog.cont_info(0, 0, &[lbl_alt_tag0, lbl_alt_tag1]);

    // 1st entry: push cont_dispatch_info and enter outer_thunk (which forces
    // inner_thunk, stacking UpdateFrames for outer_thunk then inner_thunk)
    prog.push_cont(cont_dispatch_info)
        .push_global(outer_thunk)
        .op(EnterClosure);

    // outer_thunk is blackholed on entry (UpdateFrame pushed, regs.ptr =
    // blackhole), yet PushClosureField still reads its captured inner_thunk
    prog.bind(lbl_outer_thunk);
    prog.push_closure_field(0).op(EnterClosure);

    // - inner_thunk allocates Cons(tag=1, 30, 12) from its 2 free vars
    // - returning updates inner_thunk then outer_thunk to Indirections
    prog.bind(lbl_inner_thunk);
    prog.alloc_closure(cons_info);
    prog.push_closure_field(0).populate_closure(0, 0);
    prog.push_closure_field(1).populate_closure(0, 1);
    prog.op(ReturnAddr);

    // tag 0 alternative must not be chosen (Cons has tag 1)
    prog.bind(lbl_alt_tag0);
    prog.op(FailMatch);

    // - tag 1 alt: UnpackCons pushes fields right-to-left (field_0 at sp[0])
    //   -> [30, 12] -> 18 in regs.prim_i64
    // - re-enter outer_thunk (now Indirection -> Cons) with only EndFrame on
    //   stack so ReturnClosure halts with regs.ptr = memoized Cons
    prog.bind(lbl_alt_tag1);
    prog.ops(&[UnpackCons, Int64Sub, PopRegInt]);
    prog.push_global(outer_thunk).op(EnterClosure);

    // check WHNF halt: regs.ptr is the memoized Cons targeted by both thunks
    let regs = prog.run();
    assert_eq!(regs.prim_i64, 18);
    assert_eq!(indirection_target(outer_thunk), Some(regs.ptr));
    assert_eq!(indirection_target(inner_thunk), Some(regs.ptr));
}

/// purpose: verify STG Eval/Apply dispatch across indirect, unevaluated,
/// under-saturated, and over-saturated calls
///
/// exercises:
/// - `Apply` chasing `Indirection` and forcing a `Thunk` with a saved
///   `ApplicationFrame`
/// - under-saturated `Fun` application allocating a `PAP` and saturating it
///   with preserved arg order
/// - chained over-saturation (`Apply` 3 -> arity-1 `wrap` -> arity-1 `wrap` ->
///   `PAP`) inserting and consuming suffix `ApplicationFrame`s
#[test]
fn test_apply_indirection_thunk_pap_and_oversat() {
    let mut prog = Prog::default();
    let [lbl_wrap, lbl_sub3, lbl_thunk, lbl_after_pap] = prog.labels();

    // - fun_sub3(a, b, c) = (a - b) - c
    // - wrap(x) drops its dummy arg and returns captured closure field 0
    let app2_info = prog.app_info(2, 0);
    let app3_info = prog.app_info(3, 0);
    let fun_sub3 = prog.static_fun(lbl_sub3, 3, 0);
    let wrap_fun_info = prog.fun_info(lbl_wrap, 1, 0b1, 1, 0);
    let fun_thunk = prog.static_thunk(lbl_thunk, &[]);
    let ind_to_thunk = prog.static_ind(fun_thunk);
    let cont_oversat_info = prog.cont_info(0, 0, &[lbl_after_pap]);

    // - Apply chases Ind -> Thunk, stacking [UpdateFrame | AppFrame([100, 30])]
    // - args [100, 30] (pushed right-to-left) -> undersaturated PAP(fun_sub3)
    prog.push_cont(cont_oversat_info).push_int(30).push_int(100);
    prog.push_global(ind_to_thunk).apply(app2_info);

    // - fun_thunk returns fun_sub3; UpdateFrame updates fun_thunk
    // - saved AppFrame([100, 30]) then applies fun_sub3 -> PAP
    prog.bind(lbl_thunk);
    prog.push_global(fun_sub3).op(ReturnAddr);

    // saturated fun_sub3 entry stack: [100, 30, 5] -> (100 - 30) - 5 = 65
    prog.bind(lbl_sub3);
    prog.ops(&[Int64Sub, Int64Sub, ReturnInt]);

    // - build nested wrappers wrap1(wrap2(PAP)) with PAP in regs.ptr, then
    //   over-apply 3 args [1, 2, 5]
    // - wrap1 consumes 1 (suffix App[2, 5]) -> wrap2 consumes 2
    //   (suffix App[5]) -> PAP saturates with 5
    prog.bind(lbl_after_pap);
    prog.alloc_closure(wrap_fun_info)
        .op(PushRegPtr)
        .populate_closure(0, 0);
    prog.alloc_closure(wrap_fun_info)
        .push_local(1)
        .populate_closure(0, 0);
    prog.op(PopRegPtr).pop_n(1);
    prog.push_int(5).push_int(2).push_int(1);
    prog.op(PushRegPtr).apply(app3_info);

    // shared 1-arg wrapper body: drop dummy arg and return captured inner
    // closure
    prog.bind(lbl_wrap);
    prog.pop_n(1).push_closure_field(0).op(ReturnAddr);

    assert_eq!(prog.run().prim_i64, 65);
    assert_eq!(indirection_target(fun_thunk), Some(fun_sub3.0));
}

/// purpose: verify over-saturated application for `PAP`
///
/// exercises:
/// - `Apply` on a `PAP` when `n_args > arity_remaining` (`4 > 2`)
/// - inserting a suffix `ApplicationFrame` below `arity_remaining` before
///   pushing `PAP.applied_args` on top, and preserving multi-arg excess order
#[test]
fn test_oversaturated_pap_apply() {
    let mut prog = Prog::default();
    let [lbl_after_pap, lbl_outer, lbl_inner] = prog.labels();

    // - outer(a, b, c, d) computes ((a - b) / c) * d and returns inner(res)
    // - inner(x, y) computes (captured res - x) / y
    let app2_info = prog.app_info(2, 0);
    let app4_info = prog.app_info(4, 0);
    let outer_fun = prog.static_fun(lbl_outer, 4, 0);
    let inner_fun_info = prog.fun_info(lbl_inner, 1, 0, 2, 0);
    let cont_after_pap_info = prog.cont_info(0, 0, &[lbl_after_pap]);

    // under-apply 4-arg outer with [100, 30] -> PAP(rem=2, old=[100, 30])
    prog.push_cont(cont_after_pap_info)
        .push_int(30)
        .push_int(100);
    prog.push_global(outer_fun).apply(app2_info);

    // - over-apply PAP (rem=2) with 4 args [5, 2, 4, 3] (pushed right-to-left)
    // - inserts AppFrame([4, 3]) below [5, 2], then pushes [100, 30] on top
    prog.bind(lbl_after_pap);
    prog.push_int(3).push_int(4).push_int(2).push_int(5);
    prog.op(PushRegPtr).apply(app4_info);

    // outer entry stack: [100, 30, 5, 2 | AppFrame([4, 3])]
    // -> ((100 - 30) / 5) * 2 = 28, then return inner(28)
    prog.bind(lbl_outer);
    prog.ops(&[Int64Sub, Int64Div, Int64Mul, PopRegInt]);
    prog.alloc_closure(inner_fun_info)
        .op(PushRegInt)
        .populate_closure(0, 0)
        .op(ReturnAddr);

    // saved AppFrame delivers [4, 3] to inner(28): (28 - 4) / 3 = 8
    prog.bind(lbl_inner);
    prog.push_closure_field(0)
        .ops(&[Int64Sub, Int64Div, ReturnInt]);

    assert_eq!(prog.run().prim_i64, 8);
}

/// purpose: verify GC root tracing across all stack frame types, new PAP
/// construction under heap pressure
///
/// exercises:
/// - 2 copying GC cycles (`A -> B -> A`, 19 words/semispace) triggered at
///   `alloc_words_at_apply_safepoint`
/// - all 4 stack frames live simultaneously: `UpdateFrame` (heap blackhole),
///   suffix `ApplicationFrame`, mixed ptr/non-ptr `ContinuationFrame`, and
///   sentinel `EndFrame`
/// - `regs.ptr` callee reload and temporary `ApplicationFrame` arg rooting
///   across GC
/// - PAP construction (`PAP1 -> PAP2`) when there are more available arguments
///   to be applied to an existing PAP; verify traced ptr slots relocate
#[test]
fn test_gc_all_four_frames_and_pap_construction() {
    let mut prog = Prog::default();
    let [
        lbl_outer,
        lbl_thunk,
        lbl_inner,
        lbl_after_pap2,
        lbl_reloc_ok,
        lbl_final,
    ] = prog.labels();

    // closure infos: 1-field Box Cons, 7-field (8-word) dead Cons
    // (fills semispace A), outer(thunk), thunk, inner(a, b, c)
    let box_cons_info = prog.cons_info(0, 1, 0);
    let dead_cons_info = prog.cons_info(0, 7, 0);
    let outer_fun_info = prog.fun_info(lbl_outer, 1, 0b1, 1, 0);
    let thunk_info = prog.thunk_info(lbl_thunk, 0, 0);
    let inner_fun_info = prog.fun_info(lbl_inner, 0, 0, 3, 0b011);

    // frame info tables with ptr bitmasks
    // (bit i = 1 marks stack slot i as a GC root):
    // - app_outer_info:  [999 int, Box(200) ptr] -> 0b10
    // - app_pap1_info:   [Box(30) ptr] -> 0b1
    // - app_sat_info:    [5 int] -> 0b0
    // - cont_pap2_info:  [Box(1000) ptr, pre-GC Box addr non-ptr, 7 int]
    //                    -> 0b001
    // - cont_final_info: [Box(1000) ptr, 7 int] -> 0b01
    let app_outer_info = prog.app_info(2, 0b10);
    let app_pap1_info = prog.app_info(1, 0b1);
    let app_sat_info = prog.app_info(1, 0);
    let cont_pap2_info = prog.cont_info(3, 0b001, &[lbl_after_pap2]);
    let cont_final_info = prog.cont_info(2, 0b01, &[lbl_final]);

    // push Cont([Box(1000), orig_addr, 7]): duplicate Box(1000) so slot 0 is
    // traced and slot 1 stays raw
    prog.push_int(7).alloc_closure(box_cons_info);
    prog.push_int(1000).populate_closure(0, 0);
    prog.push_local(0).push_cont(cont_pap2_info);

    // allocate thunk + outer(thunk), then over-apply outer with
    // [999, Box(200)] -> suffix App([Box(200)])
    prog.alloc_closure(thunk_info).alloc_closure(outer_fun_info);
    prog.push_local(1).populate_closure(0, 0);
    prog.op(PopRegPtr).pop_n(1);
    prog.alloc_closure(box_cons_info)
        .push_int(200)
        .populate_closure(0, 0);
    prog.push_int(999).op(PushRegPtr).apply(app_outer_info);

    // - outer drops 999 and enters thunk
    // - all 4 frames are now live: Update(thunk) | App([Box(200)]) | Cont | End
    prog.bind(lbl_outer);
    prog.pop_n(1).push_closure_field(0).op(EnterClosure);

    // - fill semispace A with dead alloc + Box(30) + inner_fun so
    //   PAP1(inner, [Box(30)]) triggers GC #1 (A -> B)
    // - Apply safepoint wraps args in a temp AppFrame and roots callee in
    //   regs.ptr across GC
    // - returning PAP1 updates relocated thunk, pops suffix App([Box(200)]),
    //   and constructs PAP2 via GC #2 (B -> A)
    prog.bind(lbl_thunk);
    prog.alloc_closure(dead_cons_info).pop_n(1);
    prog.alloc_closure(box_cons_info)
        .push_int(30)
        .populate_closure(0, 0);
    prog.alloc_closure(inner_fun_info).apply(app_pap1_info);

    // - stack is [Box(1000)_reloc, orig_addr, 7] with PAP2 in regs.ptr
    // - Box(1000)_reloc != orig_addr even back in semispace A because GC #2
    //   evacuates PAP1 from regs.ptr to A+0 first (non-ptr orig_addr stays raw)
    prog.bind(lbl_after_pap2);
    prog.push_local(0).push_local(2).ops(&[Int64Eq, PopRegInt]);
    prog.branch_eq_int(0, lbl_reloc_ok).op(FailMatch);

    // drop orig_addr via Slide(1, 1) -> [Box(1000), 7], push cont_final_info,
    // and saturate PAP2 with 5
    prog.bind(lbl_reloc_ok);
    prog.slide(1, 1).push_cont(cont_final_info);
    prog.push_int(5).op(PushRegPtr).apply(app_sat_info);

    // - saturated inner(Box(30), Box(200), 5): stack is [Box(30), Box(200), 5]
    // - unpack Box(30) -> 30, unpack Box(200) -> 200;
    //   (200 - 30) = 170, slide over Box(200), + 5 = 175
    prog.bind(lbl_inner);
    prog.ops(&[PopRegPtr, UnpackCons]);
    prog.push_local(1).ops(&[PopRegPtr, UnpackCons, Int64Sub]);
    prog.slide(1, 1).ops(&[Int64Add, ReturnInt]);

    // final continuation: stack is [Box(1000), 7], regs.prim_i64 = 175
    // -> 1000 + 7 + 175 = 1182
    prog.bind(lbl_final);
    prog.ops(&[PopRegPtr, UnpackCons, Int64Add]);
    prog.ops(&[PushRegInt, Int64Add, ReturnInt]);

    let mut heap = GC::<ClosureHeader>::new(38 * std::mem::size_of::<usize>());
    let mut stack = Stack::new();
    assert_eq!(prog.run_on(&mut stack, &mut heap).prim_i64, 1182);
}

/// purpose: verify critical VM safety guards panic as expected and `Vm::drop`
/// always cleans up the stack on unwind
///
/// exercises:
/// - sentinel `EndFrame` underflow guard on `PopN` and division-by-zero guard
///   on `Int64Div`
/// - `Blackhole` cycle detection and `Apply` rejecting a non-callable `Cons`
///   closure
/// - `ReturnInt` rejecting an unexpected `UpdateFrame` and `code_ptr_to_pc`
///   out-of-bounds rejection
/// - `Vm::drop` sentinel/frame cleanup leaving `stack.len() == 0` after every
///   panic unwind
#[test]
fn test_essential_traps_and_unwind() {
    let mut heap = GC::<ClosureHeader>::new(4096);
    let mut stack = Stack::new();

    // every trap must panic and leave the stack empty via Vm::drop unwind
    // cleanup
    let mut assert_traps = |build: fn(&mut Prog)| {
        let mut prog = Prog::default();
        build(&mut prog);
        assert!(catch_unwind(AssertUnwindSafe(|| prog.run_on(&mut stack, &mut heap))).is_err());
        assert_eq!(stack.len(), 0);
    };

    // PopN underflow past sentinel EndFrame (re-pushes EndInfo so a missing
    // guard would exit cleanly)
    assert_traps(|prog| {
        prog.pop_n(1).push_end_frame_info();
        prog.push_int(0).op(ReturnInt);
    });

    // Int64Div by zero
    assert_traps(|prog| {
        prog.push_int(0).push_int(5).ops(&[Int64Div, ReturnInt]);
    });

    // Blackhole cycle: thunk re-enters itself while blackholed
    assert_traps(|prog| {
        let lbl_thunk = prog.label();
        let cyclic_thunk = prog.static_thunk(lbl_thunk, &[]);
        prog.push_global(cyclic_thunk).op(EnterClosure);
        prog.bind(lbl_thunk);
        prog.ops(&[PushRegPtr, EnterClosure]);
    });

    // applying arguments to a non-callable Cons closure
    assert_traps(|prog| {
        let app1_info = prog.app_info(1, 0);
        let cons_closure = prog.static_cons(0);
        prog.push_int(1).push_global(cons_closure).apply(app1_info);
    });

    // ReturnInt encountering an UpdateFrame instead of a Continuation or
    // EndFrame
    assert_traps(|prog| {
        let lbl_thunk = prog.label();
        let bad_prim_thunk = prog.static_thunk(lbl_thunk, &[]);
        prog.push_global(bad_prim_thunk).op(EnterClosure);
        prog.bind(lbl_thunk);
        prog.push_int(1).op(ReturnInt);
    });

    // out-of-bounds code pointer rejected by code_ptr_to_pc
    assert_traps(|prog| {
        let oob_thunk = prog.invalid_entry_thunk(0x1000);
        prog.push_global(oob_thunk).op(EnterClosure);
    });
}

// --- test helpers ---

const DUMMY: usize = 1;

#[derive(Copy, Clone)]
struct Label(usize);

#[derive(Copy, Clone)]
struct ClosureInfo(usize);

#[derive(Copy, Clone)]
struct ContInfo(usize);

#[derive(Copy, Clone)]
struct AppInfo {
    addr: usize,
    n_args: usize,
}

#[derive(Copy, Clone)]
struct Closure(usize);

#[derive(Copy, Clone)]
enum Free {
    Word(usize),
    Ptr(Closure),
}

/// zero-macro STG test assembler with strongly-typed handles, pinned info
/// tables, and VM runner
#[derive(Default)]
struct Prog {
    code: Vec<usize>,
    infos: Vec<Box<[usize]>>,
    statics: Vec<Box<[usize]>>,
    labels: Vec<Option<usize>>,
    jumps: Vec<(usize, Label)>,
    info_patches: Vec<(usize, usize, Label)>,
}

impl Prog {
    fn label(&mut self) -> Label {
        let id = self.labels.len();
        self.labels.push(None);
        Label(id)
    }

    fn labels<const N: usize>(&mut self) -> [Label; N] {
        std::array::from_fn(|_| self.label())
    }

    fn bind(&mut self, label: Label) {
        assert!(self.labels[label.0].is_none(), "label already bound");
        self.labels[label.0] = Some(self.code.len());
    }

    fn emit(&mut self, words: &[usize]) -> &mut Self {
        self.code.extend_from_slice(words);
        self
    }

    fn emit_jump(&mut self, op: ByteCode, imm: Option<usize>, target: Label) -> &mut Self {
        self.code.push(op as usize);
        if let Some(word) = imm {
            self.code.push(word);
        }
        let patch_slot = self.code.len();
        self.code.push(0);
        self.jumps.push((patch_slot, target));
        self
    }

    /// emit one or more 0-operand `ByteCode` instructions (exhaustive to catch
    /// new opcodes)
    fn ops(&mut self, ops: &[ByteCode]) -> &mut Self {
        for &op in ops {
            match op {
                UnpackCons | PushRegPtr | PushRegInt | PushRegFloat | PopRegPtr | PopRegInt
                | PopRegFloat | EnterClosure | ReturnAddr | ReturnInt | ReturnFloat | FailMatch
                | Int64Add | Int64Sub | Int64Mul | Int64Div | Int64Neg | Int64Eq | Int64Lt
                | Int64Le | Int64Gt | Int64Ge | Float64Add | Float64Sub | Float64Mul
                | Float64Div | Float64Neg | Float64Eq | Float64Lt | Float64Le | Float64Gt
                | Float64Ge | Float64FromInt64 | Int64FromFloat64 | BytesEq | BytesLt | BytesLe
                | BytesGt | BytesGe => self.code.push(op as usize),
                PushIntImm | PushFloatImm | PushGlobal | PushLocal | PushClosureField | PopN
                | Slide | HeapAllocClosure | PopulateClosure | PushContinuation | Apply | Jump
                | BranchIfEqInt | BranchIfEqFloat | PushBytes => {
                    panic!("opcode {op:?} takes operands; use its dedicated Prog method")
                }
            }
        }
        self
    }

    fn op(&mut self, op: ByteCode) -> &mut Self {
        self.ops(&[op])
    }

    fn push_int(&mut self, val: i64) -> &mut Self {
        self.emit(&[PushIntImm as usize, val.cast_unsigned() as usize])
    }

    fn push_float(&mut self, val: f64) -> &mut Self {
        self.emit(&[PushFloatImm as usize, val.to_bits() as usize])
    }

    fn push_local(&mut self, offset: usize) -> &mut Self {
        self.emit(&[PushLocal as usize, offset])
    }

    fn push_global(&mut self, closure: Closure) -> &mut Self {
        self.emit(&[PushGlobal as usize, closure.0])
    }

    fn pop_n(&mut self, count: usize) -> &mut Self {
        self.emit(&[PopN as usize, count])
    }

    fn slide(&mut self, keep: usize, drop: usize) -> &mut Self {
        self.emit(&[Slide as usize, keep, drop])
    }

    fn alloc_closure(&mut self, info: ClosureInfo) -> &mut Self {
        self.emit(&[HeapAllocClosure as usize, info.0])
    }

    fn populate_closure(&mut self, offset: usize, field_idx: usize) -> &mut Self {
        self.emit(&[PopulateClosure as usize, offset, field_idx])
    }

    fn push_closure_field(&mut self, field_idx: usize) -> &mut Self {
        self.emit(&[PushClosureField as usize, field_idx])
    }

    fn push_cont(&mut self, info: ContInfo) -> &mut Self {
        self.emit(&[PushContinuation as usize, info.0])
    }

    fn push_end_frame_info(&mut self) -> &mut Self {
        let end_info_addr = EndInfo::static_addr().as_ptr().expose_provenance();
        self.emit(&[PushGlobal as usize, end_info_addr])
    }

    fn apply(&mut self, info: AppInfo) -> &mut Self {
        self.emit(&[Apply as usize, info.n_args, info.addr])
    }

    fn jump(&mut self, target: Label) -> &mut Self {
        self.emit_jump(Jump, None, target)
    }

    fn branch_eq_int(&mut self, val: i64, target: Label) -> &mut Self {
        self.emit_jump(BranchIfEqInt, Some(val.cast_unsigned() as usize), target)
    }

    fn alloc_info(&mut self, words: Vec<usize>, patches: &[(usize, Label)]) -> usize {
        let info_idx = self.infos.len();
        let table = words.into_boxed_slice();
        let addr = table.as_ptr().expose_provenance();
        self.infos.push(table);
        for &(word_idx, label) in patches {
            self.info_patches.push((info_idx, word_idx, label));
        }
        addr
    }

    fn info_header(tag: usize, entry: usize, n_words: usize, ptr_mask: usize) -> Vec<usize> {
        let mut words = vec![tag, entry, n_words];
        if n_words > 0 {
            words.push(ptr_mask);
        }
        words
    }

    fn cons_info(&mut self, con_tag: usize, n_fields: usize, ptr_mask: usize) -> ClosureInfo {
        let mut words = Self::info_header(TyClosure::Cons as usize, DUMMY, n_fields, ptr_mask);
        words.push(con_tag);
        ClosureInfo(self.alloc_info(words, &[]))
    }

    fn thunk_info(&mut self, entry: Label, n_free: usize, ptr_mask: usize) -> ClosureInfo {
        let words = Self::info_header(TyClosure::Unevaluated as usize, 0, n_free.max(1), ptr_mask);
        ClosureInfo(self.alloc_info(words, &[(1, entry)]))
    }

    fn fun_info(
        &mut self,
        entry: Label,
        n_free: usize,
        free_mask: usize,
        arity: usize,
        param_mask: usize,
    ) -> ClosureInfo {
        let mut words = Self::info_header(TyClosure::Fun as usize, 0, n_free, free_mask);
        words.extend_from_slice(&[arity, param_mask]);
        ClosureInfo(self.alloc_info(words, &[(1, entry)]))
    }

    fn cont_info(&mut self, n_live: usize, ptr_mask: usize, alts: &[Label]) -> ContInfo {
        let mut words = Self::info_header(
            StackFrameType::Continuation as usize,
            DUMMY,
            n_live,
            ptr_mask,
        );
        words.push(alts.len());
        let alts_offset = words.len();
        words.resize(alts_offset + alts.len(), 0);
        let patches: Vec<_> = alts
            .iter()
            .enumerate()
            .map(|(alt_idx, &alt_label)| (alts_offset + alt_idx, alt_label))
            .collect();
        ContInfo(self.alloc_info(words, &patches))
    }

    fn app_info(&mut self, n_args: usize, ptr_mask: usize) -> AppInfo {
        let words = Self::info_header(
            StackFrameType::Application as usize,
            DUMMY,
            n_args,
            ptr_mask,
        );
        AppInfo {
            addr: self.alloc_info(words, &[]),
            n_args,
        }
    }

    fn alloc_static(&mut self, words: &[usize]) -> Closure {
        let closure_mem = words.to_vec().into_boxed_slice();
        let addr = closure_mem.as_ptr().expose_provenance();
        self.statics.push(closure_mem);
        Closure(addr)
    }

    fn static_cons(&mut self, con_tag: usize) -> Closure {
        let info = self.cons_info(con_tag, 0, 0);
        self.alloc_static(&[info.0])
    }

    fn static_fun(&mut self, entry: Label, arity: usize, param_mask: usize) -> Closure {
        let info = self.fun_info(entry, 0, 0, arity, param_mask);
        self.alloc_static(&[info.0])
    }

    fn static_thunk(&mut self, entry: Label, free_vars: &[Free]) -> Closure {
        let mut ptr_mask = 0usize;
        let mut words = vec![0];
        for (slot_idx, &free_var) in free_vars.iter().enumerate() {
            match free_var {
                Free::Word(word) => words.push(word),
                Free::Ptr(closure) => {
                    ptr_mask |= 1 << slot_idx;
                    words.push(closure.0);
                }
            }
        }
        if free_vars.is_empty() {
            words.push(0);
        }
        words[0] = self.thunk_info(entry, free_vars.len(), ptr_mask).0;
        self.alloc_static(&words)
    }

    fn static_ind(&mut self, target: Closure) -> Closure {
        let ind_info_addr = IndirectionInfo::static_addr().as_ptr().expose_provenance();
        self.alloc_static(&[ind_info_addr, target.0])
    }

    fn invalid_entry_thunk(&mut self, bad_entry_addr: usize) -> Closure {
        let words = Self::info_header(TyClosure::Unevaluated as usize, bad_entry_addr, 1, 0);
        let info_addr = self.alloc_info(words, &[]);
        self.alloc_static(&[info_addr, 0])
    }

    fn run_on(&mut self, stack: &mut Stack, heap: &mut GC<ClosureHeader>) -> Registers {
        for &(patch_slot, label) in &self.jumps {
            self.code[patch_slot] = self.labels[label.0].expect("unbound jump label");
        }
        for &(info_idx, word_idx, label) in &self.info_patches {
            let pc = self.labels[label.0].expect("unbound info label");
            self.infos[info_idx][word_idx] =
                unsafe { self.code.as_ptr().add(pc) }.expose_provenance();
        }
        let regs = {
            let mut vm = Vm::new(&self.code, stack, heap);
            vm.exec();
            Registers {
                prim_i64: vm.regs.prim_i64,
                prim_f64: vm.regs.prim_f64,
                ptr: vm.regs.ptr,
            }
        };
        assert_eq!(stack.len(), 0);
        regs
    }

    fn run(&mut self) -> Registers {
        let mut heap = GC::<ClosureHeader>::new(512 * std::mem::size_of::<usize>());
        let mut stack = Stack::new();
        self.run_on(&mut stack, &mut heap)
    }
}

fn indirection_target(closure: Closure) -> Option<usize> {
    match unsafe { ClosureView::from_raw_ptr(aligned_ptr(closure.0)) } {
        ClosureView::Indirection(ind) => Some(ind.target.addr().get()),
        _ => None,
    }
}
