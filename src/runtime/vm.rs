use crate::runtime::gc::*;
use crate::runtime::rt_constructs::*;
use std::ptr::NonNull;

/// execute the runtime on the input parameters which are emitted by the compiler
#[expect(dead_code, reason = "WIP VM entry point not yet wired into pipeline")]
#[expect(unused_variables, unused_mut, reason = "WIP VM interpreter loop")]
pub(crate) fn run(code_region: &[usize], static_mem_region: &[usize]) -> Registers {
    // [todo] trigger GC recycle only at safe points of the program;
    // these are points where stack frames are in a consistent state for
    // scanning the roots for recycling; also return register needs to be
    // scanned for root since it can contain an address to a closure
    //
    // points for GC when one of the following is encountered:
    // - enter closure op
    // - return op
    // - application op

    let mut stack = Stack::new();

    // setup: populate the stack with a sentinel EndFrame
    stack.push_frame(FRAME_INFO_HEADER_WORDS, |frame| {
        frame[0] = EndInfo::static_addr().as_ptr().expose_provenance();
    });

    // testing with 64 MiB
    // [todo] switch to use `ClosureHeader` from rt_constructs.rs; NodeInfo is just to compile for now
    let mut heap = GC::<NodeInfo>::new(1usize << 26);

    let mut regs = Registers::new();

    let mut pc = 0;
    // interpreter loop
    loop {
        let word = code_region[pc];
        let byte_code = ByteCode::try_from(word)
            .unwrap_or_else(|_| panic!("invalid bytecode opcode: {}", word));

        use ByteCode::*;
        match byte_code {
            // stack, environment & register moves --->>
            // 1-word immediate: Int64# bits, Float64# bits, or global closure address
            PushIntImm | PushFloatImm | PushGlobal => {
                stack.push(code_region[pc + 1]);
                pc += 2;
            }
            PushLocal => {
                let offset = code_region[pc + 1];
                assert!(offset < count_stack_words(&stack));
                stack.push(stack.get_offset_to_sp(offset as isize));
                pc += 2;
            }
            PushClosureField => {
                let field_idx = code_region[pc + 1];
                let closure: ClosurePtr = aligned_ptr(regs.ptr);
                assert_closure_field_access(closure, field_idx, true);
                stack.push(unsafe { ClosureHeader::read_payload_word(closure, field_idx) });
                pc += 2;
            }
            UnpackCons => {
                let closure: ClosurePtr = aligned_ptr(regs.ptr);
                let ClosureView::Cons(cons) = (unsafe { ClosureView::from_raw_ptr(closure) })
                else {
                    panic!("UnpackCons requires Cons closure");
                };
                for &field in cons.fields.iter().rev() {
                    stack.push(field);
                }
                pc += 1;
            }
            PushRegPtr => {
                stack.push(regs.ptr);
                pc += 1;
            }
            PushRegInt => {
                push_i64(&mut stack, regs.prim_i64);
                pc += 1;
            }
            PushRegFloat => {
                push_f64(&mut stack, regs.prim_f64);
                pc += 1;
            }
            PopRegPtr => {
                regs.ptr = pop_word(&mut stack);
                pc += 1;
            }
            PopRegInt => {
                regs.prim_i64 = pop_i64(&mut stack);
                pc += 1;
            }
            PopRegFloat => {
                regs.prim_f64 = pop_f64(&mut stack);
                pc += 1;
            }
            PopN => {
                let n = code_region[pc + 1];
                assert!(n <= count_stack_words(&stack));
                stack.pop_n(n);
                pc += 2;
            }
            Slide => {
                let keep = code_region[pc + 1];
                let drop = code_region[pc + 2];
                assert!(
                    keep.checked_add(drop)
                        .is_some_and(|total| total <= count_stack_words(&stack))
                );
                stack.slide(keep, drop);
                pc += 3;
            }
            // <<--- stack, environment & register moves

            // heap & closure allocation --->>
            HeapAllocClosure => {
                // todo: allocate closure using `CommonClosureInfo` at `code_region[pc + 1]` and push addr
                todo!();
            }
            PopulateClosure => {
                let closure_offset = code_region[pc + 1];
                let field_idx = code_region[pc + 2];
                let val = pop_word(&mut stack);
                assert!(closure_offset < count_stack_words(&stack));
                let closure: ClosurePtr =
                    aligned_ptr(stack.get_offset_to_sp(closure_offset as isize));
                assert_closure_field_access(closure, field_idx, false);
                unsafe { ClosureHeader::write_payload_word(closure, field_idx, val) };
                pc += 3;
            }
            // <<--- heap & closure allocation

            // STG evaluation, application & returns --->>
            PushContinuation => {
                let cont_info = code_region[pc + 1];
                let info_ptr = aligned_ptr(cont_info);
                assert_eq!(
                    unsafe { CommonFrameInfo::frame_type_from_raw_ptr(info_ptr) },
                    StackFrameType::Continuation
                );
                let cont = unsafe { ContinuationInfo::from_raw_ptr(info_ptr) };
                assert!(cont.get_num_cont() > 0);
                assert!(cont.get_num_local_env_vars() <= count_stack_words(&stack));
                stack.push(cont_info);
                pc += 2;
            }
            EnterClosure | Apply | ReturnAddr => {
                let step = match byte_code {
                    EnterClosure => Step::Enter(pop_reg_closure(&mut stack, &mut regs)),
                    Apply => {
                        let (n_args, app_info) = (code_region[pc + 1], code_region[pc + 2]);
                        assert!(n_args > 0);
                        let info = unsafe { CommonFrameInfo::from_raw_ptr(aligned_ptr(app_info)) };
                        assert_eq!(info.frame_type(), StackFrameType::Application);
                        assert_eq!(info.num_payload_words(), n_args);
                        let callee = pop_reg_closure(&mut stack, &mut regs);
                        Step::Apply {
                            callee,
                            n_args,
                            app_info,
                        }
                    }
                    ReturnAddr => {
                        let whnf = pop_reg_closure(&mut stack, &mut regs);
                        assert!(is_whnf(whnf));
                        Step::ReturnClosure(whnf)
                    }
                    _ => unreachable!(),
                };
                match dispatch(code_region, &mut stack, &mut regs, step) {
                    Some(next) => pc = next,
                    None => break,
                }
            }
            ReturnInt | ReturnFloat => {
                match byte_code {
                    ReturnInt => regs.prim_i64 = pop_i64(&mut stack),
                    ReturnFloat => regs.prim_f64 = pop_f64(&mut stack),
                    _ => unreachable!(),
                }
                match return_prim_frame(code_region, &mut stack) {
                    Some(next) => pc = next,
                    None => break,
                }
            }
            // <<--- STG evaluation, application & returns

            // control flow & traps --->>
            Jump => {
                pc = code_region[pc + 1];
            }
            BranchIfEqInt => {
                pc = if regs.prim_i64 == code_region[pc + 1] as i64 {
                    code_region[pc + 2]
                } else {
                    pc + 3
                };
            }
            BranchIfEqFloat => {
                pc = if regs.prim_f64 == f64::from_bits(code_region[pc + 1] as u64) {
                    code_region[pc + 2]
                } else {
                    pc + 3
                };
            }
            FailMatch => {
                // todo: exception handling
                panic!("encountered failure in match");
            }
            // <<--- control flow & traps

            // unboxed primops --->>
            Int64Add | Int64Sub | Int64Mul | Int64Div | Int64Neg | Int64Eq | Int64Lt | Int64Le
            | Int64Gt | Int64Ge | Float64Add | Float64Sub | Float64Mul | Float64Div
            | Float64Neg | Float64Eq | Float64Lt | Float64Le | Float64Gt | Float64Ge
            | Float64FromInt64 | Int64FromFloat64 => {
                exec_primop(byte_code, &mut stack);
                pc += 1;
            }
            // <<--- unboxed primops

            // deferred (Bytes#) --->>
            PushBytes | BytesEq | BytesLt | BytesLe | BytesGt | BytesGe => {
                todo!("defer");
            } // <<--- deferred (Bytes#)
        }
    }
    regs
}

fn return_prim_frame(code_region: &[usize], stack: &mut Stack) -> Option<usize> {
    match unsafe { stack.top_frame_type() } {
        StackFrameType::Continuation => Some(pop_continuation_frame(code_region, stack, |info| {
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

fn pop_continuation_frame(
    code_region: &[usize],
    stack: &mut Stack,
    select_target: impl FnOnce(&ContinuationInfo<'_>) -> NonNull<usize>,
) -> usize {
    let frame = unsafe { ContinuationFrame::from_mem(stack.top_slice_mut()) };
    let frame_words = frame.size_words();
    let next_pc = code_ptr_to_pc(code_region, select_target(frame.cont_info()));
    assert!(frame_words <= count_stack_words(stack));
    stack.pop_n(FRAME_INFO_HEADER_WORDS);
    next_pc
}

fn aligned_ptr<T>(word: usize) -> NonNull<T> {
    NonNull::new(word as *mut T)
        .filter(|p| p.is_aligned())
        .expect("expected non-null aligned pointer")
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

/// pops the closure address from `sp[0]` into `regs.ptr` and returns it as `ClosurePtr`
/// [todo/note] GC safepoint on (stack, regs.ptr) here before loading `ClosurePtr`
fn pop_reg_closure(stack: &mut Stack, regs: &mut Registers) -> ClosurePtr {
    regs.ptr = pop_word(stack);
    aligned_ptr(regs.ptr)
}

fn is_whnf(closure: ClosurePtr) -> bool {
    matches!(
        unsafe { closure.as_ref().closure_type() },
        TyClosure::Cons | TyClosure::Fun | TyClosure::PAP
    )
}

/// action for dispatching
enum Step {
    Enter(ClosurePtr),
    ReturnClosure(ClosurePtr),
    Apply {
        callee: ClosurePtr,
        n_args: usize,
        app_info: usize,
    },
    /// used for continuation: go to next pc while the closure address is written to the designated register
    Jump(usize, ClosurePtr),
    /// when `EndFrame` is reached; the WHNF closure address is written to the designated register
    Halt(ClosurePtr),
}

/// STG closure dispatch (Enter, ReturnClosure, Update, Apply);
/// returns `Some(next_pc)` to continue or `None` to halt,
/// while updating `regs.ptr` for continuation
fn dispatch(
    code_region: &[usize],
    stack: &mut Stack,
    regs: &mut Registers,
    mut step: Step,
) -> Option<usize> {
    let (next_pc, active_closure) = loop {
        step = match step {
            Step::Enter(closure) => step_enter(code_region, stack, closure),
            Step::ReturnClosure(whnf) => step_return_closure(code_region, stack, whnf),
            Step::Apply {
                callee,
                n_args,
                app_info,
            } => step_apply(code_region, stack, callee, n_args, app_info),
            Step::Jump(next_pc, active_closure) => break (Some(next_pc), active_closure),
            Step::Halt(whnf) => break (None, whnf),
        };
    };
    regs.ptr = active_closure.as_ptr().expose_provenance();
    next_pc
}

fn step_enter(code_region: &[usize], stack: &mut Stack, closure: ClosurePtr) -> Step {
    match unsafe { ClosureView::from_raw_ptr(closure) } {
        ClosureView::Indirection(ind) => Step::Enter(ind.target),
        ClosureView::Blackhole(_) => {
            panic!("blackhole encountered: cycle detected!");
        }
        ClosureView::Thunk(thunk) => enter_thunk(code_region, stack, closure, thunk),
        ClosureView::Cons(_) | ClosureView::Fun(_) | ClosureView::PAP(_) => {
            Step::ReturnClosure(closure)
        }
    }
}

fn step_return_closure(code_region: &[usize], stack: &mut Stack, whnf: ClosurePtr) -> Step {
    // the returned closure may encounter one of the following stack frames
    debug_assert!(is_whnf(whnf));
    match unsafe { stack.top_frame_type() } {
        StackFrameType::Update => {
            // point indirection to the `whnf`
            let frame = unsafe { UpdateFrame::from_mem(stack.top_slice_mut()) };
            let thunk_ptr = frame.addr_updatable_closure().cast::<ClosureHeader>();
            let frame_words = frame.size_words();
            assert!(frame_words <= count_stack_words(stack));
            let ClosureView::Blackhole(bh) = (unsafe { ClosureView::from_raw_ptr(thunk_ptr) })
            else {
                panic!("update target must be a blackhole");
            };
            stack.pop_n(frame_words);
            bh.update_to_indirection(whnf);
            Step::ReturnClosure(whnf)
        }
        StackFrameType::Application => {
            // function application
            //
            // pop 1-word ApplicationInfo header, exposing args[0..n_args] at sp[0..n_args]
            let app_info = stack.pop();
            let n_args =
                unsafe { ApplicationInfo::from_raw_ptr(aligned_ptr(app_info)) }.get_num_args();
            Step::Apply {
                callee: whnf,
                n_args,
                app_info,
            }
        }
        StackFrameType::Continuation => {
            // chose an alternative dependent on `whnf`
            let next_pc =
                pop_continuation_frame(code_region, stack, |info| match info.get_num_cont() {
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

fn step_apply(
    code_region: &[usize],
    stack: &mut Stack,
    callee: ClosurePtr,
    n_args: usize,
    app_info: usize,
) -> Step {
    assert!(n_args > 0);
    assert!(n_args <= count_stack_words(stack));
    match unsafe { ClosureView::from_raw_ptr(callee) } {
        ClosureView::Indirection(ind) => Step::Apply {
            callee: ind.target,
            n_args,
            app_info,
        },
        ClosureView::Blackhole(_) => {
            panic!("blackhole encountered: cycle detected!");
        }
        ClosureView::Thunk(thunk) => {
            // args[0..n_args] are already on stack; pushing app_info forms an ApplicationFrame
            stack.push(app_info);
            enter_thunk(code_region, stack, callee, thunk)
        }
        ClosureView::Fun(fun) => {
            let arity = fun.info.arity();
            if n_args == arity {
                let next_pc = code_ptr_to_pc(code_region, fun.info.entry_code_addr());
                Step::Jump(next_pc, callee)
            } else if n_args < arity {
                todo!("undersaturated Apply: need PAP allocation on the heap");
            } else {
                todo!("oversaturated Apply: need suffix ApplicationInfo layout");
            }
        }
        ClosureView::PAP(pap) => {
            let needed = pap.header.arity_remaining;
            assert!(needed > 0);
            assert!(!pap.applied_args.is_empty());
            if n_args == needed {
                let fun_ptr = pap.header.func;
                let ClosureView::Fun(fun) = (unsafe { ClosureView::from_raw_ptr(fun_ptr.cast()) })
                else {
                    panic!("PAP target must be Fun closure");
                };
                assert_eq!(
                    pap.applied_args.len().checked_add(n_args),
                    Some(fun.info.arity())
                );
                let next_pc = code_ptr_to_pc(code_region, fun.info.entry_code_addr());
                for &arg in pap.applied_args.iter().rev() {
                    stack.push(arg);
                }
                Step::Jump(next_pc, fun_ptr.cast())
            } else if n_args < needed {
                todo!("undersaturated PAP Apply: need PAP allocation on the heap");
            } else {
                todo!("oversaturated PAP Apply: need suffix ApplicationInfo layout");
            }
        }
        ClosureView::Cons(_) => unreachable!("cannot apply arguments to Cons closure"),
    }
}

fn enter_thunk(
    code_region: &[usize],
    stack: &mut Stack,
    closure: ClosurePtr,
    thunk: ThunkClosure<'_, '_>,
) -> Step {
    let entry_pc = code_ptr_to_pc(code_region, thunk.info.entry_code_addr());
    stack.push_frame(FRAME_INFO_HEADER_WORDS + 1, |frame| {
        frame[0] = UpdateInfo::static_addr().as_ptr().expose_provenance();
        frame[1] = closure.as_ptr().expose_provenance();
    });
    // eager blackholing: overwrites word 0 only;
    // thunk prologue can push free vars onto stack to keep them rooted for GC
    thunk.blackhole();
    Step::Jump(entry_pc, closure)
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

fn exec_primop(op: ByteCode, stack: &mut Stack) {
    use ByteCode::*;
    // binary operands are pushed right-to-left: arg_0 at sp[0], arg_1 at sp[1]
    match op {
        Int64Add | Int64Sub | Int64Mul | Int64Div | Int64Eq | Int64Lt | Int64Le | Int64Gt
        | Int64Ge => {
            let (a, b) = (pop_i64(stack), pop_i64(stack));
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
            push_i64(stack, res);
        }
        Float64Add | Float64Sub | Float64Mul | Float64Div => {
            let (a, b) = (pop_f64(stack), pop_f64(stack));
            let res = match op {
                Float64Add => a + b,
                Float64Sub => a - b,
                Float64Mul => a * b,
                Float64Div => a / b,
                _ => unreachable!(),
            };
            push_f64(stack, res);
        }
        Float64Eq | Float64Lt | Float64Le | Float64Gt | Float64Ge => {
            let (a, b) = (pop_f64(stack), pop_f64(stack));
            // todo: push static Bool closure ptr instead of 0/1
            let res = match op {
                Float64Eq => a == b,
                Float64Lt => a < b,
                Float64Le => a <= b,
                Float64Gt => a > b,
                Float64Ge => a >= b,
                _ => unreachable!(),
            };
            push_i64(stack, i64::from(res));
        }
        Int64Neg => {
            let a = pop_i64(stack);
            push_i64(stack, a.wrapping_neg());
        }
        Float64Neg => {
            let a = pop_f64(stack);
            push_f64(stack, -a);
        }
        Float64FromInt64 => {
            let a = pop_i64(stack);
            push_f64(stack, a as f64);
        }
        Int64FromFloat64 => {
            let a = pop_f64(stack);
            push_i64(stack, a as i64);
        }
        _ => unreachable!(),
    }
}

/// number of stack words above the bottom sentinel `EndFrame`
fn count_stack_words(stack: &Stack) -> usize {
    stack.len() - FRAME_INFO_HEADER_WORDS
}

/// pops a value word while ensuring the bottom sentinel `EndFrame` is never consumed
fn pop_word(stack: &mut Stack) -> usize {
    assert!(count_stack_words(stack) > 0);
    stack.pop()
}

fn push_i64(stack: &mut Stack, val: i64) {
    stack.push(val.cast_unsigned() as usize);
}

fn pop_i64(stack: &mut Stack) -> i64 {
    pop_word(stack) as i64
}

fn push_f64(stack: &mut Stack, val: f64) {
    stack.push(val.to_bits() as usize);
}

fn pop_f64(stack: &mut Stack) -> f64 {
    f64::from_bits(pop_word(stack) as u64)
}
