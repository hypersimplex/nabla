//! calling convention:
//!
//! - regs[0..NUM_REGS] holds active block locals, arguments, and return values
//! - stack holds STG frames (Update, Application, Continuation, End);
//!   sp[0] is always a valid frame header
//! - regs[0] holds return value / address
//!
//! - Fun entry: regs[0] = fun addr, regs[1..=arity] = args[0..arity]
//!   (excess args sit in an ApplicationFrame on the stack)
//! - Thunk entry: regs[0] = thunk addr, sp[0..2] = UpdateFrame(thunk)
//!   (thunk prologue code reads free_vars via LoadField, then emits Blackhole)
//! - Continuation entry: regs[0] = returned WHNF addr / primitive,
//!   regs[1..=n_live] = captured live_vars (header and payload of the
//!   continuation frame popped off the stack)
//! - Halt (EndFrame): final WHNF addr / primitive result in regs[0]
//!
//! ```text
//! Enter(closure)
//!   -> Indirection(target) => Enter(target)
//!   -> Blackhole           => error out (cycle detected)
//!   -> Thunk               => push UpdateFrame(closure), regs[0] = closure
//!                             -> Jump(thunk_pc)
//!   -> Cons | Fun | PAP    => ReturnClosure(closure)
//!
//! ReturnClosure(whnf)
//!   -> UpdateFrame(thunk)  => pop frame, Blackhole -> Indirection(whnf)
//!                             -> ReturnClosure(whnf)
//!   -> ApplicationFrame    => pop 2-word header and rem args into
//!                             regs[1..=rem] -> Apply(whnf, rem, app_info)
//!   -> Continuation        => pop header and n_live words into
//!                             regs[1..=n_live], regs[0] = whnf
//!                             -> Jump(alt_pc)
//!   -> EndFrame            => regs[0] = whnf -> Halt
//!
//! Apply(callee, n_args, app_info)   [incoming args in regs[1..=n_args]]
//!   -> Indirection(target) => Apply(target, n_args, app_info)
//!   -> Blackhole           => error out (cycle detected)
//!   -> Thunk               => push regs[1..=n_args] + ApplicationFrame header
//!                             -> enter_thunk
//!   -> Cons                => unreachable
//!   -> Fun | PAP (fun_pc, fun, n_needed, old_args):
//!        n_args == n_needed => prepend old_args (if PAP) into regs[1..=arity],
//!                              regs[0] = fun -> Jump(fun_pc)
//!        n_args >  n_needed => push excess regs[1+n_needed..=n_args] +
//!                              ApplicationFrame header, prepend old_args into
//!                              regs[1..=arity], regs[0] = fun -> Jump(fun_pc)
//!        n_args <  n_needed => alloc heap PAP from old_args + regs[1..=n_args]
//!                              -> ReturnClosure(pap)
//! ```
//!
//! todos:
//!
//! - GC safepoints (where are safe points to do heap check and perform GC)
//! - static Bool closures (replacing integral result 0/1 in comparison primops)
//! - support for Bytes# related functionalities

use crate::runtime::gc::*;
use crate::runtime::rt_constructs::*;
use std::cmp::Ordering;
use std::ptr::NonNull;

// internal constructs and types --->>

struct Vm<'code, 'regs, 'stack, 'heap> {
    code: &'code [usize],
    regs: &'regs mut Regs,
    stack: &'stack mut Stack,
    heap: &'heap mut GC<ClosureHeader>,
}

impl Drop for Vm<'_, '_, '_, '_> {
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
    /// go to next pc
    Jump(usize),
    /// when EndFrame is reached
    Halt(usize),
}

struct ApplyCall {
    callee: ClosurePtr,
    n_args: usize,
    app_info: usize,
}

// <<--- internal constructs and types

// entry point, top level execution logic --->>

const DEFAULT_HEAP_BYTES: usize = 1usize << 26; // 64 MiB

/// execute with the managed runtime
#[expect(dead_code, reason = "WIP")]
#[expect(unused_variables, reason = "WIP")]
pub(crate) fn run(code_region: &[usize], static_mem_region: &mut [usize]) {
    // todo: handle CAFs in static_mem_region, make it compatible with GC as well
    // todo: make params adjustable
    let mut heap = GC::<ClosureHeader>::new(DEFAULT_HEAP_BYTES);
    let mut stack = Stack::new();
    let mut regs = Regs::new();
    Vm::new(code_region, &mut regs, &mut stack, &mut heap).exec();
}

impl<'code, 'regs, 'stack, 'heap> Vm<'code, 'regs, 'stack, 'heap> {
    fn new(
        code: &'code [usize],
        regs: &'regs mut Regs,
        stack: &'stack mut Stack,
        heap: &'heap mut GC<ClosureHeader>,
    ) -> Self {
        EndFrame::push(stack);
        Self {
            code,
            regs,
            stack,
            heap,
        }
    }

    fn exec(&mut self) {
        let mut pc = 0;
        loop {
            let word = self.code[pc];
            let byte_code = ByteCode::try_from(word)
                .unwrap_or_else(|_| panic!("invalid bytecode opcode: {}", word));

            use ByteCode::*;
            match byte_code {
                // register, closure field moves --->>
                LoadIntImm | LoadFloatImm | LoadGlobal => {
                    let dst = self.code[pc + 1];
                    self.regs[dst] = self.code[pc + 2];
                    pc += 3;
                }
                Mov => {
                    let dst = self.code[pc + 1];
                    let src = self.code[pc + 2];
                    self.regs[dst] = self.regs[src];
                    pc += 3;
                }
                LoadField => {
                    let dst = self.code[pc + 1];
                    let clos_reg = self.code[pc + 2];
                    let field_idx = self.code[pc + 3];
                    let closure: ClosurePtr = aligned_ptr(self.regs[clos_reg]);
                    assert_closure_field_access(closure, field_idx);
                    self.regs[dst] =
                        unsafe { ClosureHeader::read_payload_word(closure, field_idx) };
                    pc += 4;
                }
                UnpackCons => {
                    let dst_base = self.code[pc + 1];
                    let src_reg = self.code[pc + 2];
                    let closure: ClosurePtr = aligned_ptr(self.regs[src_reg]);
                    let ClosureView::Cons(cons) = (unsafe { ClosureView::from_raw_ptr(closure) })
                    else {
                        panic!("UnpackCons requires Cons closure");
                    };
                    for (i, &field) in cons.fields.iter().enumerate() {
                        self.regs[dst_base + i] = field;
                    }
                    pc += 3;
                }
                // <<--- register, closure field moves

                // heap, closure allocation --->>
                HeapAllocClosure => {
                    // allocates space in the heap based on info table residing
                    // at info_addr in static memory region
                    let dst = self.code[pc + 1];
                    let info_addr = self.code[pc + 2];
                    self.regs[dst] = self.alloc_closure(info_addr);
                    pc += 3;
                }
                PopulateClosure => {
                    // writes a value into a field of the target closure
                    // payload on the heap
                    let clos_reg = self.code[pc + 1];
                    let field_idx = self.code[pc + 2];
                    let val_reg = self.code[pc + 3];
                    let closure: ClosurePtr = aligned_ptr(self.regs[clos_reg]);
                    assert_closure_field_access(closure, field_idx);
                    unsafe {
                        ClosureHeader::write_payload_word(closure, field_idx, self.regs[val_reg])
                    };
                    pc += 4;
                }
                // <<--- heap, closure allocation

                // STG evaluation, application, returns --->>
                PushContinuation => {
                    // create continuation frame and move live variables used
                    // by the continuation into the frame
                    let cont_info = self.code[pc + 1];
                    let n_live = self.push_continuation_frame(cont_info, pc + 2);
                    pc += 2 + n_live;
                }
                Blackhole => {
                    // blackhole the updatable closure
                    let closure: ClosurePtr = aligned_ptr(self.regs[self.code[pc + 1]]);
                    let ClosureView::Thunk(thunk) = (unsafe { ClosureView::from_raw_ptr(closure) })
                    else {
                        panic!("Blackhole requires Unevaluated thunk");
                    };
                    thunk.blackhole();
                    pc += 2;
                }
                EnterClosure => {
                    // corresponds to executing the closure's entry code
                    let closure: ClosurePtr = aligned_ptr(self.regs[self.code[pc + 1]]);
                    let Some(next) = self.dispatch(Step::Enter(closure)) else {
                        break;
                    };
                    pc = next;
                }
                Apply => {
                    let call = self.prepare_apply(pc);
                    let Some(next) = self.dispatch(Step::Apply(call)) else {
                        break;
                    };
                    pc = next;
                }
                ReturnAddr => {
                    // gets the register containing the closure address
                    let whnf: ClosurePtr = aligned_ptr(self.regs[self.code[pc + 1]]);
                    assert!(is_whnf(whnf));
                    let Some(next) = self.dispatch(Step::ReturnClosure(whnf)) else {
                        break;
                    };
                    pc = next;
                }
                ReturnPrim => {
                    // doesn't encounter update or application frame on the top
                    // of the stack and only expects a single alternative
                    // continuation
                    let prim = self.regs[self.code[pc + 1]];
                    let Some(next) = self.return_prim(prim) else {
                        break;
                    };
                    pc = next;
                }
                // <<--- STG evaluation, application, returns

                // control flow, traps --->>
                Jump => {
                    pc = self.code[pc + 1];
                }
                BranchIfEqInt => {
                    let src = self.code[pc + 1];
                    pc = if self.regs[src] as i64 == self.code[pc + 2] as i64 {
                        self.code[pc + 3]
                    } else {
                        pc + 4
                    };
                }
                BranchIfEqFloat => {
                    let src = self.code[pc + 1];
                    pc = if f64::from_bits(self.regs[src] as u64)
                        == f64::from_bits(self.code[pc + 2] as u64)
                    {
                        self.code[pc + 3]
                    } else {
                        pc + 4
                    };
                }
                FailMatch => {
                    // todo: exception handling
                    panic!("encountered failure in match");
                }
                // <<--- control flow, traps

                // unboxed primops --->>
                Int64Neg | Float64Neg | Float64FromInt64 | Int64FromFloat64 => {
                    let dst = self.code[pc + 1];
                    let src = self.code[pc + 2];
                    self.regs[dst] = exec_unary_primop(byte_code, self.regs[src]);
                    pc += 3;
                }
                Int64Add | Int64Sub | Int64Mul | Int64Div | Int64Eq | Int64Lt | Int64Le
                | Int64Gt | Int64Ge | Float64Add | Float64Sub | Float64Mul | Float64Div
                | Float64Eq | Float64Lt | Float64Le | Float64Gt | Float64Ge => {
                    let dst = self.code[pc + 1];
                    let a = self.regs[self.code[pc + 2]];
                    let b = self.regs[self.code[pc + 3]];
                    self.regs[dst] = exec_bin_primop(byte_code, a, b);
                    pc += 4;
                }
                // <<--- unboxed primops

                // todo/deferred (Bytes#) --->>
                BytesEq | BytesLt | BytesLe | BytesGt | BytesGe => {
                    todo!("implement byte array related functionalities");
                } // <<--- deferred (Bytes#)
            }
        }
        assert_eq!(self.count_stack_words(), 0);
        assert_eq!(unsafe { self.stack.top_frame_type() }, StackFrameType::End);
    }

    /// closure dispatch (Enter, ReturnClosure, Update, Apply);
    /// returns Some(next_pc) to continue or None to halt
    fn dispatch(&mut self, mut step: Step) -> Option<usize> {
        // break out when a jump is encountered and let top level loop handle next opcode
        loop {
            step = match step {
                Step::Enter(closure) => self.step_enter(closure),
                Step::ReturnClosure(whnf) => self.step_return_closure(whnf),
                Step::Apply(call) => self.step_apply(call),
                Step::Jump(next_pc) => return Some(next_pc),
                Step::Halt(val) => {
                    // just convention: return value to regs[0]
                    self.regs[0] = val;
                    return None;
                }
            };
        }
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
                // to an indirection to the evaluated result (whnf); then
                // return that evaluated result
                let thunk_ptr = unsafe { UpdateFrame::from_mem(self.active_stack_mut()) }
                    .addr_updatable_closure()
                    .cast::<ClosureHeader>();
                let ClosureView::Blackhole(bh) = (unsafe { ClosureView::from_raw_ptr(thunk_ptr) })
                else {
                    panic!("expected update target to be a blackhole");
                };
                self.stack.pop_n(UpdateFrame::WORDS);
                bh.overwrite_with_indirection(whnf);
                Step::ReturnClosure(whnf)
            }
            StackFrameType::Application => {
                // pop application header and move arguments into regs in
                // preparation of a function call
                let (app_info, n_args) = self.pop_app_frame();
                Step::Apply(ApplyCall {
                    callee: whnf,
                    n_args,
                    app_info,
                })
            }
            StackFrameType::Continuation => {
                // based on the evaluated result (Cons),
                // select a continuation to go to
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
                self.regs[0] = whnf.as_ptr().expose_provenance();
                Step::Jump(next_pc)
            }
            StackFrameType::End => Step::Halt(whnf.as_ptr().expose_provenance()),
        }
    }

    /// register and frame-stack transforms for Apply
    ///
    /// let:
    ///   m = call.n_args (count of newly supplied arguments in regs[1..=m])
    ///   old = PAP.applied_args or empty for Fun
    ///   direction of stack diagrams below: sp[0] is on the left
    ///   needed = fun.arity or pap.arity_remaining for PAP
    ///
    /// on entry, before step_apply:
    ///   regs[1..=m] = [new_0..new_{m-1}], stack = [ rest... ]
    ///
    /// after step_apply finishes:
    ///
    /// - indirection:
    ///
    ///   overview: apply to the target closure
    ///
    ///   regs[1..=m] unchanged, stack = [ rest... ] -> Apply(indirection_target)
    ///
    /// - thunk:
    ///
    ///   overview: put all arguments into a new application frame and enter the updatable closure
    ///
    ///   regs[0] = callee,
    ///   stack = [ UpdateFrame(callee) | ApplicationFrame(app_info, m, new_0..new_{m-1}) | rest... ]
    ///   -> Jump(thunk_entry)
    ///
    /// - exact saturation (m == needed):
    ///
    ///   overview: enter the closure
    ///
    ///   regs[0] = fun, regs[1..=arity] = [old.., new_0..new_{m-1}],
    ///   stack = [ rest... ] -> Jump(fun_entry)
    ///
    /// - over saturation (m > needed):
    ///
    ///   overview: put excess arguments into a new application frame before calling the function
    ///
    ///   regs[0] = fun, regs[1..=arity] = [old.., new_0..new_{needed-1}],
    ///   stack = [ ApplicationFrame(app_info, m-needed, new_{needed}..new_{m-1}) | rest... ]
    ///   -> Jump(fun_entry)
    ///
    /// - under saturation (m < needed):
    ///
    ///   overview: create a PAP closure to hold the supplied arguments
    ///
    ///   alloc PAP from [old.., new_0..new_{m-1}], stack = [ rest... ]
    ///   -> ReturnClosure(PAP(fun, needed-m, [old.., new_0..new_{m-1}]))
    fn step_apply(&mut self, mut call: ApplyCall) -> Step {
        assert!(call.n_args > 0);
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
                self.push_app_frame(call.app_info, 1, call.n_args);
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
                    // push a new application frame onto the stack for excess arguments
                    self.push_app_frame(call.app_info, 1 + needed, call.n_args - needed);
                }
                // prep for function call with exact saturation of arguments
                // by moving old and newer supplied arguments into registers
                if !old_args.is_empty() {
                    let n_old = old_args.len();
                    assert!(n_old + needed < NUM_REGS);
                    self.regs.copy_within(1..=needed, 1 + n_old);
                    self.regs[1..=n_old].copy_from_slice(old_args);
                }
                self.regs[0] = fun_ptr.as_ptr().expose_provenance();
                Step::Jump(code_ptr_to_pc(self.code, entry_code))
            }
            Ordering::Less => {
                // for undersaturation, create a new PAP closure in the heap
                // and move arguments into payload section of the closure
                Step::ReturnClosure(self.alloc_pap(&mut call, needed, old_args.len()))
            }
        }
    }

    /// pushes UpdateFrame onto the stack, sets regs[0] = closure, and jumps to thunk entry
    /// (thunk prologue emits Blackhole after reading free_vars)
    fn enter_thunk(&mut self, closure: ClosurePtr, thunk: ThunkClosure<'_, '_>) -> Step {
        let entry_pc = code_ptr_to_pc(self.code, thunk.info.entry_code_addr());
        UpdateFrame::push(self.stack, closure);
        self.regs[0] = closure.as_ptr().expose_provenance();
        Step::Jump(entry_pc)
    }

    fn return_prim(&mut self, prim: usize) -> Option<usize> {
        let next_pc = match unsafe { self.stack.top_frame_type() } {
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
        };
        self.regs[0] = prim;
        next_pc
    }

    // <<--- related core transition rules for STG

    // heap allocation, PAP, GC --->>

    /// allocates a PAPClosure and copy values from registers into the closure payload region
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
                &self.regs[1..=call.n_args],
            )
        }
    }

    /// allocates n_words during Apply
    ///
    /// todo: audit safepoints for triggering GC if needed
    ///
    /// on OOM, temporarily spills regs[1..=call.n_args] into an
    /// ApplicationFrame on the stack for rooting these across GC,
    /// then pops the frame and moves these args back into
    /// regs[1..=call.n_args] and try heap allocation again
    fn alloc_words_at_apply_safepoint(
        &mut self,
        call: &mut ApplyCall,
        n_words: usize,
    ) -> NonNull<usize> {
        if let Ok(ptr) = self.heap.alloc_words(n_words) {
            // fast path
            return ptr;
        }
        self.push_app_frame(call.app_info, 1, call.n_args);
        let mut callee_root = call.callee.as_ptr().expose_provenance();
        self.collect_garbage(&mut callee_root);
        let _ = self.pop_app_frame();
        call.callee = aligned_ptr(callee_root);
        self.heap
            .alloc_words(n_words)
            .expect("heap still exhausted after GC")
    }

    /// collects garbage rooted at extra_root and stacked frames
    ///
    /// todo: possibly instruct GC to include some pointers residing in regs
    fn collect_garbage(&mut self, extra_root: &mut usize) {
        self.heap.clear_roots();
        unsafe {
            self.heap.add_to_roots_addr(extra_root);
            self.stack
                .visit_frame_ptr_roots(|slot| self.heap.add_to_roots_addr(slot));
        }
        self.heap.recycle();
        self.heap.clear_roots();
    }

    /// allocates a Cons/Fun/Thunk (zero-initialized)
    ///
    /// todo: how to handle GC mid-body?
    fn alloc_closure(&mut self, info_addr: usize) -> usize {
        let info_ptr = aligned_ptr(info_addr);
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
        closure.as_ptr().expose_provenance()
    }

    // <<--- heap allocation, PAP, GC

    // frame & stack helpers --->>

    /// using info table of the application, gather operands from the
    /// ApplicationFrame on the stack into regs[1..=n_args] in prepation for an
    /// application; finally return info about the application
    /// (closure addr, app info addr, number of args)
    fn prepare_apply(&mut self, pc: usize) -> ApplyCall {
        let callee: ClosurePtr = aligned_ptr(self.regs[self.code[pc + 1]]);
        let app_info = self.code[pc + 2];
        let info = unsafe { CommonFrameInfo::from_raw_ptr(aligned_ptr(app_info)) };
        assert_eq!(info.frame_type(), StackFrameType::Application);
        let n_args = info.num_payload_words();
        assert!(n_args > 0 && n_args < NUM_REGS);
        // todo: make designated register for callee_reg and reduce copying
        let mut tmp = [0usize; NUM_REGS];
        for i in 0..n_args {
            tmp[i] = self.regs[self.code[pc + 3 + i]];
        }
        self.regs[1..=n_args].copy_from_slice(&tmp[..n_args]);
        ApplyCall {
            callee,
            n_args,
            app_info,
        }
    }

    /// spills regs[first_reg..first_reg + n_args] into a new ApplicationFrame
    fn push_app_frame(&mut self, app_info: usize, first_reg: usize, n_args: usize) {
        // rev since stack grows downward
        for reg in (first_reg..first_reg + n_args).rev() {
            self.stack.push(self.regs[reg]);
        }
        ApplicationFrame::push_header(self.stack, app_info, n_args);
    }

    /// pops ApplicationFrame header and move its n_args words into regs[1..=n_args]
    fn pop_app_frame(&mut self) -> (usize, usize) {
        let _ = unsafe { ApplicationFrame::from_mem(self.active_stack_mut()) };
        let (app_info, n_args) = ApplicationFrame::pop_header(self.stack);
        // regs[0] reserved for active return value/closure
        assert!(n_args < NUM_REGS);
        for i in 0..n_args {
            self.regs[1 + i] = self.stack.pop();
        }
        (app_info, n_args)
    }

    /// pushes n_live register words and a ContinuationFrame header onto the stack
    fn push_continuation_frame(&mut self, cont_info: usize, live_pc: usize) -> usize {
        let info_ptr = aligned_ptr(cont_info);
        assert_eq!(
            unsafe { CommonFrameInfo::frame_type_from_raw_ptr(info_ptr) },
            StackFrameType::Continuation
        );
        let cont = unsafe { ContinuationInfo::from_raw_ptr(info_ptr) };
        assert!(cont.get_num_cont() > 0);
        let n_live = cont.get_num_local_env_vars();
        for i in (0..n_live).rev() {
            self.stack.push(self.regs[self.code[live_pc + i]]);
        }
        self.stack.push(cont_info);
        n_live
    }

    /// pops ContinuationFrame header and restores n_live captured words into regs[1..=n_live]
    fn pop_continuation_frame(
        &mut self,
        select_target: impl FnOnce(&ContinuationInfo<'_>) -> NonNull<usize>,
    ) -> usize {
        let code = self.code;
        let frame = unsafe { ContinuationFrame::from_mem(self.active_stack_mut()) };
        let n_live = frame.cont_info().get_num_local_env_vars();
        let next_pc = code_ptr_to_pc(code, select_target(frame.cont_info()));
        self.stack.pop_n(FRAME_INFO_HEADER_WORDS);
        for i in 0..n_live {
            self.regs[1 + i] = self.stack.pop();
        }
        next_pc
    }

    /// mutable stack slice strictly above sentinel EndFrame
    fn active_stack_mut(&mut self) -> &mut [usize] {
        let n = self.count_stack_words();
        &mut self.stack.top_slice_mut()[..n]
    }

    /// number of stack words logically above the bottom sentinel EndFrame
    fn count_stack_words(&self) -> usize {
        self.stack.len() - FRAME_INFO_HEADER_WORDS
    }

    // <<--- frame & stack helpers
}

// <<--- entry point, top level execution logic

// primops --->>

const _: () = assert!(std::mem::size_of::<usize>() == 8);

fn exec_unary_primop(op: ByteCode, a: usize) -> usize {
    use ByteCode::*;
    match op {
        Int64Neg => (a as i64).wrapping_neg().cast_unsigned() as usize,
        Float64Neg => (-f64::from_bits(a as u64)).to_bits() as usize,
        Float64FromInt64 => ((a as i64) as f64).to_bits() as usize,
        Int64FromFloat64 => (f64::from_bits(a as u64) as i64).cast_unsigned() as usize,
        _ => unreachable!(),
    }
}

fn exec_bin_primop(op: ByteCode, a_w: usize, b_w: usize) -> usize {
    use ByteCode::*;
    match op {
        Int64Add | Int64Sub | Int64Mul | Int64Div | Int64Eq | Int64Lt | Int64Le | Int64Gt
        | Int64Ge => {
            let (a, b) = (a_w as i64, b_w as i64);
            let res = match op {
                Int64Add => a.wrapping_add(b),
                Int64Sub => a.wrapping_sub(b),
                Int64Mul => a.wrapping_mul(b),
                Int64Div => {
                    // todo: exception handling
                    assert!(b != 0, "division by zero in Int64Div");
                    a.checked_div(b).expect("integer overflow in Int64Div")
                }
                // writes unboxed 0/1 (Int64#)
                // todo: use a static Bool closure instead
                Int64Eq => i64::from(a == b),
                Int64Lt => i64::from(a < b),
                Int64Le => i64::from(a <= b),
                Int64Gt => i64::from(a > b),
                Int64Ge => i64::from(a >= b),
                _ => unreachable!(),
            };
            res.cast_unsigned() as usize
        }
        Float64Add | Float64Sub | Float64Mul | Float64Div => {
            let (a, b) = (f64::from_bits(a_w as u64), f64::from_bits(b_w as u64));
            let res = match op {
                Float64Add => a + b,
                Float64Sub => a - b,
                Float64Mul => a * b,
                Float64Div => a / b,
                _ => unreachable!(),
            };
            res.to_bits() as usize
        }
        Float64Eq | Float64Lt | Float64Le | Float64Gt | Float64Ge => {
            let (a, b) = (f64::from_bits(a_w as u64), f64::from_bits(b_w as u64));
            // writes unboxed 0/1 (Int64#)
            // todo: use a static Bool closure instead
            let res = match op {
                Float64Eq => a == b,
                Float64Lt => a < b,
                Float64Le => a <= b,
                Float64Gt => a > b,
                Float64Ge => a >= b,
                _ => unreachable!(),
            };
            usize::from(res)
        }
        _ => unreachable!(),
    }
}

// <<--- primops

// closure, code utilities --->>

fn is_whnf(closure: ClosurePtr) -> bool {
    matches!(
        unsafe { closure.as_ref().closure_type() },
        TyClosure::Cons | TyClosure::Fun | TyClosure::PAP
    )
}

fn assert_closure_field_access(closure: ClosurePtr, field_idx: usize) {
    let header = unsafe { closure.as_ref() };
    match header.closure_type() {
        TyClosure::Fun | TyClosure::Unevaluated | TyClosure::Cons => {
            let num_fields =
                unsafe { CommonClosureInfo::num_payload_words_from_raw_ptr(header.info_addr()) };
            assert!(field_idx < num_fields);
        }
        other => panic!("invalid field access on {:?} closure", other),
    }
}

/// returns the PC index for a code pointer within code_region
fn code_ptr_to_pc(code_region: &[usize], ptr: NonNull<usize>) -> usize {
    let range = code_region.as_ptr_range();
    let raw = ptr.as_ptr().cast_const();
    assert!(
        range.contains(&raw) && raw.is_aligned(),
        "code pointer out of bounds or misaligned"
    );
    unsafe { raw.offset_from_unsigned(range.start) }
}

// <<--- closure, code utilities

#[cfg(test)]
#[path = "vm_tests.rs"]
mod vm_tests;
