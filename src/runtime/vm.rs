//! calling convention (using the stack for MVP):
//!
//! - Fun entry: regs.ptr = fun, sp[0..arity] = args[0..arity]
//!   (any excess args are in a separate `ApplicationFrame`)
//!
//! - Thunk entry: regs.ptr = blackholed_thunk, sp[0..2] = UpdateFrame(thunk)
//!
//! - ReturnAddr / ReturnInt / ReturnFloat: pop value from sp[0] into
//!   regs.{ptr / prim_i64 / prim_f64}, before dispatching on the top stack
//!   frame
//!
//! - Continuation entry: 1 word header popped; sp[0..n_vars] holds captured
//!   live_vars
//!
//!   Enter(closure)
//!     -> Indirection(target) => Enter(target)
//!     -> Blackhole           => error out (cycle detected)
//!     -> Thunk               => push UpdateFrame, blackhole, Jump(thunk_pc, closure)
//!     -> Cons | Fun | PAP    => ReturnClosure(closure)
//!
//!   ReturnClosure(whnf)
//!     -> UpdateFrame(thunk)  => pop frame, Blackhole -> Indirection(whnf)
//!                               -> ReturnClosure(whnf)
//!     -> ApplicationFrame    => pop its 2 word header, exposing arguments on
//!                               the stack -> Apply(whnf, rem_args, app_info)
//!     -> Continuation        => pop its 1 word header, select alt
//!                               -> Jump(alt_pc, whnf)
//!     -> EndFrame            => Halt(whnf)
//!
//!   Apply(callee, n_args, app_info)
//!     depending on type of callee object:
//!        Indirection(target) => Apply(target, n_args, app_info)
//!        Blackhole           => error out (cycle detected)
//!        Thunk               => push 2 word ApplicationFrame header, enter_thunk
//!        Cons                => unreachable
//!        Fun | PAP (fun_pc, fun, n_needed, old_args):
//!          n_args == n_needed  => push old_args (if PAP) -> Jump(fun_pc, fun)
//!          n_args >  n_needed  => insert 2 word suffix ApplicationFrame header
//!                                 below n_needed to take care of excess
//!                                 arguments, push old_args (if PAP)
//!                                 -> Jump(fun_pc, fun)
//!          n_args <  n_needed  => alloc PAP, copy old_args (if PAP) into PAP
//!                                 payload, pop n_args from stack and copy into
//!                                 PAP payload -> ReturnClosure(pap)
//!
//! todos:
//!
//! - GC safepoints (where are safe points to do heap check and perform GC)
//! - static `Bool` closures (replacing `0`/`1` in comparison primops)
//! - support for `Bytes#` related functionalities

use crate::runtime::gc::*;
use crate::runtime::rt_constructs::*;
use std::cmp::Ordering;
use std::ptr::NonNull;

// --- core types ---

struct Vm<'code, 'stack, 'heap> {
    code: &'code [usize],
    stack: &'stack mut Stack,
    heap: &'heap mut GC<ClosureHeader>,
    regs: Registers,
}

impl Drop for Vm<'_, '_, '_> {
    fn drop(&mut self) {
        self.stack.pop_n(self.stack.len());
    }
}

/// states of transition; used for intermediate dispatch trampoline
/// so that the dispatch call stack stays flat
enum Step {
    Enter(ClosurePtr),
    ReturnClosure(ClosurePtr),
    Apply(ApplyCall),
    /// go to next pc while the closure address is written to the designated register
    Jump(usize, ClosurePtr),
    /// when `EndFrame` is reached; the WHNF closure address is written to the designated register
    Halt(ClosurePtr),
}

struct ApplyCall {
    callee: ClosurePtr,
    n_args: usize,
    app_info: usize,
}

// --- entry point ---

const DEFAULT_HEAP_BYTES: usize = 1usize << 26; // 64 MiB

/// execute with the managed runtime
#[expect(dead_code, reason = "WIP")]
#[expect(unused_variables, reason = "WIP")]
pub(crate) fn run(code_region: &[usize], static_mem_region: &mut [usize]) -> () {
    // todo: handle CAFs in static_mem_region, make it compatible with GC as well
    // todo: make params adjustable
    let mut heap = GC::<ClosureHeader>::new(DEFAULT_HEAP_BYTES);
    let mut stack = Stack::new();
    Vm::new(code_region, &mut stack, &mut heap).exec()
}

impl<'code, 'stack, 'heap> Vm<'code, 'stack, 'heap> {
    fn new(
        code: &'code [usize],
        stack: &'stack mut Stack,
        heap: &'heap mut GC<ClosureHeader>,
    ) -> Self {
        EndFrame::push(stack);
        Self {
            code,
            stack,
            heap,
            regs: Registers::new(),
        }
    }

    fn exec(&mut self) -> () {
        let mut pc = 0;
        loop {
            let word = self.code[pc];
            let byte_code = ByteCode::try_from(word)
                .unwrap_or_else(|_| panic!("invalid bytecode opcode: {}", word));

            use ByteCode::*;
            match byte_code {
                // stack related manipulations --->>

                // immediate: Int64# bits, Float64# bits, or global closure address
                PushIntImm | PushFloatImm | PushGlobal => {
                    self.stack.push(self.code[pc + 1]);
                    pc += 2;
                }
                PushLocal => {
                    let offset = self.code[pc + 1];
                    assert!(offset < self.count_stack_words());
                    self.stack
                        .push(self.stack.get_offset_to_sp(offset as isize));
                    pc += 2;
                }
                PushClosureField => {
                    let field_idx = self.code[pc + 1];
                    let closure: ClosurePtr = aligned_ptr(self.regs.ptr);
                    assert_closure_field_access(closure, field_idx, true);
                    self.stack
                        .push(unsafe { ClosureHeader::read_payload_word(closure, field_idx) });
                    pc += 2;
                }
                UnpackCons => {
                    // pushes Cons closure fields onto the stack
                    let closure: ClosurePtr = aligned_ptr(self.regs.ptr);
                    let ClosureView::Cons(cons) = (unsafe { ClosureView::from_raw_ptr(closure) })
                    else {
                        panic!("UnpackCons requires Cons closure");
                    };
                    for &field in cons.fields.iter().rev() {
                        self.stack.push(field);
                    }
                    pc += 1;
                }
                PushRegPtr => {
                    self.stack.push(self.regs.ptr);
                    pc += 1;
                }
                PushRegInt => {
                    self.push_i64(self.regs.prim_i64);
                    pc += 1;
                }
                PushRegFloat => {
                    self.push_f64(self.regs.prim_f64);
                    pc += 1;
                }
                PopRegPtr => {
                    self.regs.ptr = self.pop_word();
                    pc += 1;
                }
                PopRegInt => {
                    self.regs.prim_i64 = self.pop_i64();
                    pc += 1;
                }
                PopRegFloat => {
                    self.regs.prim_f64 = self.pop_f64();
                    pc += 1;
                }
                PopN => {
                    let n = self.code[pc + 1];
                    assert!(n <= self.count_stack_words());
                    self.stack.pop_n(n);
                    pc += 2;
                }
                Slide => {
                    let keep = self.code[pc + 1];
                    let drop = self.code[pc + 2];
                    assert!(
                        keep.checked_add(drop)
                            .is_some_and(|total| total <= self.count_stack_words())
                    );
                    self.stack.slide(keep, drop);
                    pc += 3;
                }

                // <<--- stack related manipulations

                // heap & closure allocation --->>
                HeapAllocClosure => {
                    self.exec_heap_alloc_closure(self.code[pc + 1]);
                    pc += 2;
                }
                PopulateClosure => {
                    let closure_offset = self.code[pc + 1];
                    let field_idx = self.code[pc + 2];
                    let val = self.pop_word();
                    assert!(closure_offset < self.count_stack_words());
                    let closure: ClosurePtr =
                        aligned_ptr(self.stack.get_offset_to_sp(closure_offset as isize));
                    assert_closure_field_access(closure, field_idx, false);
                    unsafe { ClosureHeader::write_payload_word(closure, field_idx, val) };
                    pc += 3;
                }
                // <<--- heap & closure allocation

                // STG evaluation, application, returns --->>
                PushContinuation => {
                    self.exec_push_continuation(self.code[pc + 1]);
                    pc += 2;
                }
                EnterClosure | Apply | ReturnAddr => {
                    let step = match byte_code {
                        EnterClosure => Step::Enter(self.pop_reg_closure()),
                        Apply => {
                            Step::Apply(self.prepare_apply(self.code[pc + 1], self.code[pc + 2]))
                        }
                        ReturnAddr => {
                            let whnf = self.pop_reg_closure();
                            assert!(is_whnf(whnf));
                            Step::ReturnClosure(whnf)
                        }
                        _ => unreachable!(),
                    };
                    match self.dispatch(step) {
                        Some(next) => pc = next,
                        None => break,
                    }
                }
                ReturnInt | ReturnFloat => {
                    match byte_code {
                        ReturnInt => self.regs.prim_i64 = self.pop_i64(),
                        ReturnFloat => self.regs.prim_f64 = self.pop_f64(),
                        _ => unreachable!(),
                    }
                    match self.return_prim_frame() {
                        Some(next) => pc = next,
                        None => break,
                    }
                }
                // <<--- STG evaluation, application, returns

                // control flow, traps --->>
                Jump => {
                    pc = self.code[pc + 1];
                }
                BranchIfEqInt => {
                    pc = if self.regs.prim_i64 == self.code[pc + 1] as i64 {
                        self.code[pc + 2]
                    } else {
                        pc + 3
                    };
                }
                BranchIfEqFloat => {
                    pc = if self.regs.prim_f64 == f64::from_bits(self.code[pc + 1] as u64) {
                        self.code[pc + 2]
                    } else {
                        pc + 3
                    };
                }
                FailMatch => {
                    // todo: exception handling
                    panic!("encountered failure in match");
                }
                // <<--- control flow, traps

                // unboxed primops --->>
                Int64Add | Int64Sub | Int64Mul | Int64Div | Int64Neg | Int64Eq | Int64Lt
                | Int64Le | Int64Gt | Int64Ge | Float64Add | Float64Sub | Float64Mul
                | Float64Div | Float64Neg | Float64Eq | Float64Lt | Float64Le | Float64Gt
                | Float64Ge | Float64FromInt64 | Int64FromFloat64 => {
                    self.exec_primop(byte_code);
                    pc += 1;
                }
                // <<--- unboxed primops

                // todo/deferred (Bytes#) --->>
                PushBytes | BytesEq | BytesLt | BytesLe | BytesGt | BytesGe => {
                    todo!("implement byte array related functionalities");
                } // <<--- deferred (Bytes#)
            }
        }
        assert_eq!(self.count_stack_words(), 0);
        assert_eq!(unsafe { self.stack.top_frame_type() }, StackFrameType::End);
    }

    // --- STG Eval/Apply dispatch ---

    /// closure dispatch (Enter, ReturnClosure, Update, Apply);
    /// returns `Some(next_pc)` to continue or `None` to halt while updating `regs.ptr`
    fn dispatch(&mut self, mut step: Step) -> Option<usize> {
        let (next_pc, active_closure) = loop {
            step = match step {
                Step::Enter(closure) => self.step_enter(closure),
                Step::ReturnClosure(whnf) => self.step_return_closure(whnf),
                Step::Apply(call) => self.step_apply(call),
                Step::Jump(next_pc, active_closure) => break (Some(next_pc), active_closure),
                Step::Halt(whnf) => break (None, whnf),
            };
        };
        self.regs.ptr = active_closure.as_ptr().expose_provenance();
        next_pc
    }

    // related core transition rules for STG --->>

    fn step_enter(&mut self, closure: ClosurePtr) -> Step {
        match unsafe { ClosureView::from_raw_ptr(closure) } {
            ClosureView::Indirection(ind) => Step::Enter(ind.target),
            ClosureView::Blackhole(_) => {
                panic!("blackhole encountered: cycle detected!");
            }
            ClosureView::Thunk(thunk) => self.enter_thunk(closure, thunk),
            ClosureView::Cons(_) | ClosureView::Fun(_) | ClosureView::PAP(_) => {
                Step::ReturnClosure(closure)
            }
        }
    }

    fn step_return_closure(&mut self, whnf: ClosurePtr) -> Step {
        debug_assert!(is_whnf(whnf));
        match unsafe { self.stack.top_frame_type() } {
            StackFrameType::Update => {
                // update frame should contain a blackhole; we then change it
                // to an indirection to the evaluated result; then return that
                // evaluated result
                let thunk_ptr = unsafe { UpdateFrame::from_mem(self.active_stack_mut()) }
                    .addr_updatable_closure()
                    .cast::<ClosureHeader>();
                assert!(thunk_ptr.is_aligned());
                let ClosureView::Blackhole(bh) = (unsafe { ClosureView::from_raw_ptr(thunk_ptr) })
                else {
                    panic!("expected update target to be a blackhole");
                };
                self.stack.pop_n(UpdateFrame::WORDS);
                // in place change to an indirection closure
                bh.update_to_indirection(whnf);
                Step::ReturnClosure(whnf)
            }
            StackFrameType::Application => {
                // remove application header and use exposed arguments on the
                // stack for function call
                let _ = unsafe { ApplicationFrame::from_mem(self.active_stack_mut()) };
                let (app_info, n_args) = ApplicationFrame::pop_header(self.stack);
                Step::Apply(ApplyCall {
                    callee: whnf,
                    n_args,
                    app_info,
                })
            }
            StackFrameType::Continuation => {
                // based on the evaluated result (Cons), select a continuation to go to
                let next_pc = self.pop_continuation_frame(|info| match info.get_num_cont() {
                    0 => panic!("expect at least 1 continuation"),
                    1 => info.get_cont_at(0),
                    _ => {
                        let ClosureView::Cons(cons) = (unsafe { ClosureView::from_raw_ptr(whnf) })
                        else {
                            panic!("expected Cons during a continuation");
                        };
                        info.get_cont_at(cons.info.con_tag())
                    }
                });
                Step::Jump(next_pc, whnf)
            }
            StackFrameType::End => Step::Halt(whnf),
        }
    }

    /// stack transforms for `Apply`
    ///
    /// let:
    ///   m = call.n_args (count of newly supplied arguments to the call,
    ///       sitting on top of the stack)
    ///   old = PAP.applied_args or empty for Fun
    ///   direction of stack diagrams below: `sp[0]` is on the left
    ///   needed = fun.arity or pap.arity_remaining for PAP
    ///
    /// on entry, before step_apply:
    ///   [ new_0..new_{m-1} | rest... ]
    ///
    /// after step_apply finishes:
    ///
    /// - indirection:
    ///   [ new_0..new_{m-1} | rest... ] -> Apply(indirection_target)
    ///
    /// - thunk:
    ///   [ UpdateFrame(callee) | ApplicationFrame(app_info, m, new_0..new_{m-1}) | rest... ] -> Jump(thunk_entry)
    ///
    /// - exact saturation (m == needed):
    ///   [ old.. | new_0..new_{m-1} | rest... ] -> Jump
    ///
    /// - over saturation (m > needed):
    ///   [ old.. | new_0..new_{needed-1} | ApplicationFrame(app_info, m-needed, new_{needed}..new_{m-1}) | rest... ] -> Jump(fun_entry)
    ///
    /// - under saturation (m < needed):
    ///   pop new_0.., alloc PAP and then return closure:
    ///   [ rest... ] -> ReturnClosure(PAP(fun, needed-m, [old.., new_0..new_{m-1}]))
    fn step_apply(&mut self, mut call: ApplyCall) -> Step {
        assert!(call.n_args > 0);
        assert!(call.n_args <= self.count_stack_words());
        let (fun_ptr, entry_code, old_args, needed) = match unsafe {
            ClosureView::from_raw_ptr(call.callee)
        } {
            ClosureView::Indirection(ind) => {
                return Step::Apply(ApplyCall {
                    callee: ind.target,
                    ..call
                });
            }
            ClosureView::Blackhole(_) => {
                panic!("blackhole encountered: cycle detected!");
            }
            ClosureView::Thunk(thunk) => {
                ApplicationFrame::push_header(self.stack, call.app_info, call.n_args);
                return self.enter_thunk(call.callee, thunk);
            }
            ClosureView::Cons(_) => {
                unreachable!("unexpected application of arguments to Cons closure")
            }
            ClosureView::Fun(fun) => {
                let arity = fun.info.arity();
                assert!(arity > 0, "Fun arity must be greater than 0");
                (
                    call.callee.cast::<FunClosureHeader>(),
                    fun.info.entry_code_addr(),
                    [].as_slice(),
                    arity,
                )
            }
            ClosureView::PAP(pap) => {
                let needed = pap.header.arity_remaining;
                assert!(needed > 0);
                assert!(!pap.applied_args.is_empty());
                let fun_ptr = pap.header.func;
                let ClosureView::Fun(fun) = (unsafe { ClosureView::from_raw_ptr(fun_ptr.cast()) })
                else {
                    panic!("expect PAP's underlying `func` to be a Fun closure");
                };
                assert_eq!(
                    pap.applied_args.len().checked_add(needed),
                    Some(fun.info.arity())
                );
                (
                    fun_ptr,
                    fun.info.entry_code_addr(),
                    pap.applied_args,
                    needed,
                )
            }
        };

        match call.n_args.cmp(&needed) {
            Ordering::Equal | Ordering::Greater => {
                if call.n_args > needed {
                    // insert application frame for excess arguments
                    ApplicationFrame::insert_header_below(
                        self.stack,
                        needed,
                        call.app_info,
                        call.n_args - needed,
                    );
                }
                // prep for function call with exact saturation of arguments
                for &arg in old_args.iter().rev() {
                    self.stack.push(arg);
                }
                Step::Jump(code_ptr_to_pc(self.code, entry_code), fun_ptr.cast())
            }
            Ordering::Less => {
                // prep PAP for undersaturation
                Step::ReturnClosure(self.alloc_pap(&mut call, needed, old_args.len()))
            }
        }
    }

    /// pushes `UpdateFrame`, for now eagerly blackholes, and jumps to thunk entry
    fn enter_thunk(&mut self, closure: ClosurePtr, thunk: ThunkClosure<'_, '_>) -> Step {
        let entry_pc = code_ptr_to_pc(self.code, thunk.info.entry_code_addr());
        UpdateFrame::push(self.stack, closure);
        thunk.blackhole();
        Step::Jump(entry_pc, closure)
    }

    fn return_prim_frame(&mut self) -> Option<usize> {
        match unsafe { self.stack.top_frame_type() } {
            StackFrameType::Continuation => Some(self.pop_continuation_frame(|info| {
                assert_eq!(
                    info.get_num_cont(),
                    1,
                    "return prim expects 1 alternative in the ContinuationFrame"
                );
                info.get_cont_at(0)
            })),
            StackFrameType::End => None,
            other => unreachable!("return prim encountered unexpected frame {:?}", other),
        }
    }

    // <<--- related core transition rules for STG

    // heap allocation, PAP, GC --->>

    /// allocates a `PAPClosure`
    fn alloc_pap(&mut self, call: &mut ApplyCall, needed: usize, n_old_args: usize) -> ClosurePtr {
        let total_words = PAPClosure::total_words(n_old_args + call.n_args);
        let raw_pap = self.alloc_words_at_apply_safepoint(call, total_words);
        let (fun_ptr, old_args) = match unsafe { ClosureView::from_raw_ptr(call.callee) } {
            ClosureView::Fun(_) => (call.callee.cast::<FunClosureHeader>(), [].as_slice()),
            ClosureView::PAP(pap) => (pap.header.func, pap.applied_args),
            _ => unreachable!(),
        };
        unsafe {
            PAPClosure::init_in_place(
                raw_pap,
                fun_ptr,
                needed - call.n_args,
                old_args,
                call.n_args,
                || self.stack.pop(),
            )
        }
    }

    /// allocates `n_words` during `Apply`
    ///
    /// todo: audit safepoints for triggering GC if needed
    ///
    /// on OOM, temporarily stores `sp[0..call.n_args]` with an
    /// `ApplicationFrame` header and `call.callee` in `regs.ptr` in order to
    /// root them across GC, then do a retry after GC
    fn alloc_words_at_apply_safepoint(
        &mut self,
        call: &mut ApplyCall,
        n_words: usize,
    ) -> NonNull<usize> {
        if let Ok(ptr) = self.heap.alloc_words(n_words) {
            // fast path
            return ptr;
        }
        ApplicationFrame::push_header(self.stack, call.app_info, call.n_args);
        self.regs.ptr = call.callee.as_ptr().expose_provenance();
        self.collect_garbage();
        let _ = ApplicationFrame::pop_header(self.stack);
        call.callee = aligned_ptr(self.regs.ptr);
        self.heap
            .alloc_words(n_words)
            .expect("heap still exhausted after GC")
    }

    /// collects garbage rooted at `regs.ptr` and stacked frames
    ///
    /// requires a valid stack frame header at `sp[0]`
    fn collect_garbage(&mut self) {
        self.heap.clear_roots();
        unsafe {
            self.heap.add_to_roots_addr(&mut self.regs.ptr);
            self.stack
                .visit_frame_ptr_roots(|slot| self.heap.add_to_roots_addr(slot));
        }
        self.heap.recycle();
        self.heap.clear_roots();
    }

    /// allocates a Cons/Fun/Thunk (zero-initialized)
    ///
    /// todo: how to handle GC mid-body?
    fn exec_heap_alloc_closure(&mut self, info_word: usize) {
        let info_ptr = aligned_ptr(info_word);
        let info = unsafe { CommonClosureInfo::from_raw_ptr(info_ptr) };
        let num_payload = info.num_payload_words();
        match info.closure_type() {
            TyClosure::Cons => {}
            TyClosure::Fun => {
                assert!(unsafe { FunInfo::from_raw_ptr(info_ptr) }.arity() > 0);
            }
            TyClosure::Unevaluated => {
                assert!(num_payload >= IndirectionClosure::PAYLOAD_WORDS);
            }
            other => panic!("unexpected heap allocation for {:?} closure", other),
        }
        let slot = self
            .heap
            .alloc_words(ClosureHeader::WORDS + num_payload)
            .expect("OOM during heap_alloc_closure");
        let closure = unsafe { ClosureHeader::init_zeroed(slot, info_ptr, num_payload) };
        self.stack.push(closure.as_ptr().expose_provenance());
    }

    // <<--- heap allocation, PAP, GC

    // more helpers and primops functionalities --->>

    fn exec_push_continuation(&mut self, cont_info: usize) {
        let info_ptr = aligned_ptr(cont_info);
        assert_eq!(
            unsafe { CommonFrameInfo::frame_type_from_raw_ptr(info_ptr) },
            StackFrameType::Continuation
        );
        let cont = unsafe { ContinuationInfo::from_raw_ptr(info_ptr) };
        assert!(cont.get_num_cont() > 0);
        assert!(cont.get_num_local_env_vars() <= self.count_stack_words());
        self.stack.push(cont_info);
    }

    fn prepare_apply(&mut self, n_args: usize, app_info: usize) -> ApplyCall {
        assert!(n_args > 0);
        let info = unsafe { CommonFrameInfo::from_raw_ptr(aligned_ptr(app_info)) };
        assert_eq!(info.frame_type(), StackFrameType::Application);
        assert_eq!(info.num_payload_words(), n_args);
        let callee = self.pop_reg_closure();
        ApplyCall {
            callee,
            n_args,
            app_info,
        }
    }

    fn exec_primop(&mut self, op: ByteCode) {
        use ByteCode::*;
        // binary operands are pushed right-to-left: arg_0 at sp[0], arg_1 at sp[1]
        match op {
            Int64Add | Int64Sub | Int64Mul | Int64Div | Int64Eq | Int64Lt | Int64Le | Int64Gt
            | Int64Ge => {
                let (a, b) = (self.pop_i64(), self.pop_i64());
                let res = match op {
                    Int64Add => a.wrapping_add(b),
                    Int64Sub => a.wrapping_sub(b),
                    Int64Mul => a.wrapping_mul(b),
                    Int64Div => {
                        // todo: exception handling
                        assert!(b != 0, "division by zero in Int64Div");
                        a.checked_div(b).expect("integer overflow in Int64Div")
                    }
                    // todo: push static Bool closure ptr instead of 0/1
                    Int64Eq => i64::from(a == b),
                    Int64Lt => i64::from(a < b),
                    Int64Le => i64::from(a <= b),
                    Int64Gt => i64::from(a > b),
                    Int64Ge => i64::from(a >= b),
                    _ => unreachable!(),
                };
                self.push_i64(res);
            }
            Float64Add | Float64Sub | Float64Mul | Float64Div => {
                let (a, b) = (self.pop_f64(), self.pop_f64());
                let res = match op {
                    Float64Add => a + b,
                    Float64Sub => a - b,
                    Float64Mul => a * b,
                    Float64Div => a / b,
                    _ => unreachable!(),
                };
                self.push_f64(res);
            }
            Float64Eq | Float64Lt | Float64Le | Float64Gt | Float64Ge => {
                let (a, b) = (self.pop_f64(), self.pop_f64());
                // todo: push static Bool closure ptr instead of 0/1
                let res = match op {
                    Float64Eq => a == b,
                    Float64Lt => a < b,
                    Float64Le => a <= b,
                    Float64Gt => a > b,
                    Float64Ge => a >= b,
                    _ => unreachable!(),
                };
                self.push_i64(i64::from(res));
            }
            Int64Neg => {
                let a = self.pop_i64();
                self.push_i64(a.wrapping_neg());
            }
            Float64Neg => {
                let a = self.pop_f64();
                self.push_f64(-a);
            }
            Float64FromInt64 => {
                let a = self.pop_i64();
                self.push_f64(a as f64);
            }
            Int64FromFloat64 => {
                let a = self.pop_f64();
                self.push_i64(a as i64);
            }
            _ => unreachable!(),
        }
    }

    // <<--- more helpers and primops functionalities

    // frame, stack, register utilities --->>

    /// pops the 1-word `cont_info` header, leaving captured `live_vars` on the stack
    fn pop_continuation_frame(
        &mut self,
        select_target: impl FnOnce(&ContinuationInfo<'_>) -> NonNull<usize>,
    ) -> usize {
        let code = self.code;
        let frame = unsafe { ContinuationFrame::from_mem(self.active_stack_mut()) };
        let next_pc = code_ptr_to_pc(code, select_target(frame.cont_info()));
        self.stack.pop_n(FRAME_INFO_HEADER_WORDS);
        next_pc
    }

    /// mutable stack slice strictly above sentinel `EndFrame`
    fn active_stack_mut(&mut self) -> &mut [usize] {
        let n = self.count_stack_words();
        &mut self.stack.top_slice_mut()[..n]
    }

    fn push_i64(&mut self, val: i64) {
        self.stack.push(val.cast_unsigned() as usize);
    }

    fn pop_i64(&mut self) -> i64 {
        self.pop_word() as i64
    }

    fn push_f64(&mut self, val: f64) {
        self.stack.push(val.to_bits() as usize);
    }

    fn pop_f64(&mut self) -> f64 {
        f64::from_bits(self.pop_word() as u64)
    }

    /// pops the closure address from `sp[0]` into `regs.ptr` and returns it as
    /// `ClosurePtr`
    fn pop_reg_closure(&mut self) -> ClosurePtr {
        self.regs.ptr = self.pop_word();
        aligned_ptr(self.regs.ptr)
    }

    /// pops a word
    /// the bottom sentinel `EndFrame` should never be consumed
    fn pop_word(&mut self) -> usize {
        assert!(self.count_stack_words() > 0);
        self.stack.pop()
    }

    /// number of stack words above the bottom sentinel `EndFrame`
    fn count_stack_words(&self) -> usize {
        self.stack.len() - FRAME_INFO_HEADER_WORDS
    }

    // <<--- frame, stack, register utilities
}

// --- closure & code utilities ---

fn is_whnf(closure: ClosurePtr) -> bool {
    matches!(
        unsafe { closure.as_ref().closure_type() },
        TyClosure::Cons | TyClosure::Fun | TyClosure::PAP
    )
}

fn assert_closure_field_access(closure: ClosurePtr, field_idx: usize, allow_blackhole: bool) {
    let header = unsafe { closure.as_ref() };
    match header.closure_type() {
        TyClosure::Fun | TyClosure::Unevaluated | TyClosure::Cons => {
            let num_fields =
                unsafe { CommonClosureInfo::num_payload_words_from_raw_ptr(header.info_addr()) };
            assert!(field_idx < num_fields);
        }
        // eager blackholing replaces word 0 with BlackholeInfo (1 reserved word)
        // while the thunk prologue still reads original free_vars[0..k]
        TyClosure::Blackhole if allow_blackhole => {}
        other => panic!("invalid field access on {:?} closure", other),
    }
}

/// returns the PC index for a code pointer within `code_region`
fn code_ptr_to_pc(code_region: &[usize], ptr: NonNull<usize>) -> usize {
    let range = code_region.as_ptr_range();
    let raw = ptr.as_ptr().cast_const();
    assert!(
        range.contains(&raw) && raw.is_aligned(),
        "code pointer out of bounds or misaligned"
    );
    unsafe { raw.offset_from_unsigned(range.start) }
}

#[cfg(test)]
#[path = "vm_tests.rs"]
mod vm_tests;
