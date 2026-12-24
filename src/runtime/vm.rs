use crate::runtime::gc::*;
use crate::runtime::rt_constructs::*;
use std::ptr::{self, NonNull};

/// execute the runtime on the input parameters which are emitted by the compiler
#[expect(dead_code, reason = "WIP VM entry point not yet wired into pipeline")]
#[expect(unused_variables, unused_mut, reason = "WIP VM interpreter loop")]
pub(crate) fn run(code_region: &Vec<usize>, static_mem_region: &Vec<usize>) {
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
        frame[0] = EndInfo::static_addr().addr().get();
    });

    // testing with 64 MiB
    // [todo] siwtch to use `Closure` from rt_constructs.rs; NodeInfo is just to compile for now
    let mut heap = GC::<NodeInfo>::new(1usize << 26);

    let mut regs = Registers::new();

    let mut pc = 0;
    // interpreter loop
    loop {
        let code = &code_region[pc];

        // [todo] add checks
        let byte_code: &ByteCode = unsafe { &*ptr::from_ref(code).cast::<ByteCode>() };

        use ByteCode::*;
        match byte_code {
            // stack, environment & register moves --->>
            PushIntImm => {
                let v = code_region[pc + 1] as i64;
                stack.push(v.cast_unsigned() as usize);
                pc += 2;
            }
            PushFloatImm => {
                let v = f64::from_bits(code_region[pc + 1] as u64);
                stack.push(v.to_bits() as usize);
                pc += 2;
            }
            PushGlobal => {
                let global_val: usize = code_region[pc + 1];
                stack.push(global_val);
                pc += 2;
            }
            PushLocal => {
                let offset = code_region[pc + 1] as isize;
                debug_assert!(offset >= 0);
                assert!((offset as usize) < stack.len());
                let val = stack.get_offset_to_sp(offset);
                stack.push(val);
                pc += 2;
            }
            PushClosureField => {
                let field_idx = code_region[pc + 1];
                let closure = NonNull::new(regs.ptr as *mut Closure).unwrap();
                stack.push(unsafe { Closure::read_payload_word(closure, field_idx) });
                pc += 2;
            }
            UnpackCons => {
                let closure = NonNull::new(regs.ptr as *mut Closure).unwrap();
                let n = unsafe { closure.as_ref().get_payload_count() };
                for idx in (0..n).rev() {
                    stack.push(unsafe { Closure::read_payload_word(closure, idx) });
                }
                pc += 1;
            }
            PushRegPtr => {
                stack.push(regs.ptr);
                pc += 1;
            }
            PushRegInt => {
                stack.push(regs.prim_i64.cast_unsigned() as usize);
                pc += 1;
            }
            PushRegFloat => {
                stack.push(regs.prim_f64.to_bits() as usize);
                pc += 1;
            }
            PopRegPtr => {
                regs.ptr = stack.pop();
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
                stack.pop_n(n);
                pc += 2;
            }
            Slide => {
                let keep = code_region[pc + 1];
                let drop = code_region[pc + 2];
                stack.slide(keep, drop);
                pc += 3;
            }
            // <<--- stack, environment & register moves

            // heap & closure allocation --->>
            HeapAllocClosure => {
                // todo: allocate Closure using InfoTable at `code_region[pc + 1]` and push addr
                todo!();
            }
            PopulateClosure => {
                let closure_offset = code_region[pc + 1] as isize;
                let field_idx = code_region[pc + 2];
                let val = stack.pop();
                let closure =
                    NonNull::new(stack.get_offset_to_sp(closure_offset) as *mut Closure).unwrap();
                unsafe { Closure::write_payload_word(closure, field_idx, val) };
                pc += 3;
            }
            // <<--- heap & closure allocation

            // STG evaluation, application & returns --->>
            PushContinuation => {
                stack.push(code_region[pc + 1]);
                pc += 2;
            }
            EnterClosure => {
                // look up code section of the closure and jump to it;
                // possibly create UpdateFrame if the closure is a thunk
                todo!();
            }
            Apply => {
                // check arity from info table of closure and determine if:
                // - ApplicationFrame needs to be created for excess arguments, or
                // - PAP needs to be created
                // and then enter the closure
                todo!();
            }
            ReturnAddr => {
                todo!();
            }
            ReturnPrim => match unsafe { stack.top_frame_type() } {
                StackFrameType::Continuation => {
                    let target = {
                        let frame = unsafe { ContinuationFrame::from_mem(stack.top_slice_mut()) };
                        frame.cont_info().get_cont_at(0)
                    };
                    stack.pop_n(FRAME_INFO_HEADER_WORDS);
                    pc = code_ptr_to_pc(code_region, target);
                }
                StackFrameType::End => break,
                other => unreachable!("ReturnPrim encountered unexpected frame {:?}", other),
            },
            // <<--- STG evaluation, application & returns

            // control flow & traps --->>
            Jump => {
                pc = code_region[pc + 1];
            }
            BranchIfEqInt => {
                let imm = code_region[pc + 1] as i64;
                if regs.prim_i64 == imm {
                    pc = code_region[pc + 2];
                } else {
                    pc += 3;
                }
            }
            BranchIfEqFloat => {
                let imm = f64::from_bits(code_region[pc + 1] as u64);
                if regs.prim_f64 == imm {
                    pc = code_region[pc + 2];
                } else {
                    pc += 3;
                }
            }
            FailMatch => {
                // todo: exception handling
                panic!("encountered failure in match");
            }
            // <<--- control flow & traps

            // unboxed primops --->>
            Int64Add => {
                let (a, b) = pop_two_i64(&mut stack);
                regs.prim_i64 = a + b;
                pc += 1;
            }
            Int64Sub => {
                let (a, b) = pop_two_i64(&mut stack);
                regs.prim_i64 = a - b;
                pc += 1;
            }
            Int64Mul => {
                let (a, b) = pop_two_i64(&mut stack);
                regs.prim_i64 = a * b;
                pc += 1;
            }
            Int64Div => {
                let (a, b) = pop_two_i64(&mut stack);
                if b == 0 {
                    // todo: exception handling
                    panic!("division by zero in Int64Div");
                }
                regs.prim_i64 = a.checked_div(b).expect("integer overflow in Int64Div");
                pc += 1;
            }
            Int64Neg => {
                let a = pop_i64(&mut stack);
                regs.prim_i64 = -a;
                pc += 1;
            }
            // todo: return static Bool closure ptr in regs.ptr instead of 0/1 in regs.prim_i64
            Int64Eq => {
                let (a, b) = pop_two_i64(&mut stack);
                regs.prim_i64 = if a == b { 1 } else { 0 };
                pc += 1;
            }
            Int64Lt => {
                let (a, b) = pop_two_i64(&mut stack);
                regs.prim_i64 = if a < b { 1 } else { 0 };
                pc += 1;
            }
            Int64Le => {
                let (a, b) = pop_two_i64(&mut stack);
                regs.prim_i64 = if a <= b { 1 } else { 0 };
                pc += 1;
            }
            Int64Gt => {
                let (a, b) = pop_two_i64(&mut stack);
                regs.prim_i64 = if a > b { 1 } else { 0 };
                pc += 1;
            }
            Int64Ge => {
                let (a, b) = pop_two_i64(&mut stack);
                regs.prim_i64 = if a >= b { 1 } else { 0 };
                pc += 1;
            }
            Float64Add => {
                let (a, b) = pop_two_f64(&mut stack);
                regs.prim_f64 = a + b;
                pc += 1;
            }
            Float64Sub => {
                let (a, b) = pop_two_f64(&mut stack);
                regs.prim_f64 = a - b;
                pc += 1;
            }
            Float64Mul => {
                let (a, b) = pop_two_f64(&mut stack);
                regs.prim_f64 = a * b;
                pc += 1;
            }
            Float64Div => {
                let (a, b) = pop_two_f64(&mut stack);
                regs.prim_f64 = a / b;
                pc += 1;
            }
            Float64Neg => {
                let a = pop_f64(&mut stack);
                regs.prim_f64 = -a;
                pc += 1;
            }
            // todo: return static Bool closure ptr in regs.ptr instead of 0/1 in regs.prim_i64
            Float64Eq => {
                let (a, b) = pop_two_f64(&mut stack);
                regs.prim_i64 = if a == b { 1 } else { 0 };
                pc += 1;
            }
            Float64Lt => {
                let (a, b) = pop_two_f64(&mut stack);
                regs.prim_i64 = if a < b { 1 } else { 0 };
                pc += 1;
            }
            Float64Le => {
                let (a, b) = pop_two_f64(&mut stack);
                regs.prim_i64 = if a <= b { 1 } else { 0 };
                pc += 1;
            }
            Float64Gt => {
                let (a, b) = pop_two_f64(&mut stack);
                regs.prim_i64 = if a > b { 1 } else { 0 };
                pc += 1;
            }
            Float64Ge => {
                let (a, b) = pop_two_f64(&mut stack);
                regs.prim_i64 = if a >= b { 1 } else { 0 };
                pc += 1;
            }
            Float64FromInt64 => {
                let a = pop_i64(&mut stack);
                regs.prim_f64 = a as f64;
                pc += 1;
            }
            Int64FromFloat64 => {
                let a = pop_f64(&mut stack);
                regs.prim_i64 = a as i64;
                pc += 1;
            }
            // <<--- unboxed primops

            // deferred (Bytes#) --->>
            PushBytes => {
                // copy from starting address for some consecutive length number of bytes
                todo!("defer");
            }
            BytesEq => {
                todo!("defer");
            }
            BytesLt => {
                todo!("defer");
            }
            BytesLe => {
                todo!("defer");
            }
            BytesGt => {
                todo!("defer");
            }
            BytesGe => {
                todo!("defer");
            } // <<--- deferred (Bytes#)
        }
    }
}

fn code_ptr_to_pc(code_region: &[usize], ptr: NonNull<usize>) -> usize {
    let base = code_region.as_ptr() as usize;
    let addr = ptr.as_ptr() as usize;
    debug_assert!(addr >= base && (addr - base) % std::mem::size_of::<usize>() == 0);
    let pc = (addr - base) / std::mem::size_of::<usize>();
    debug_assert!(pc < code_region.len());
    pc
}

fn pop_i64(stack: &mut Stack) -> i64 {
    stack.pop() as i64
}

fn pop_two_i64(stack: &mut Stack) -> (i64, i64) {
    // args pushed right-to-left: arg_0 at sp[0], arg_1 at sp[1]
    let a = stack.get_offset_to_sp(0) as i64;
    let b = stack.get_offset_to_sp(1) as i64;
    stack.pop_n(2);
    (a, b)
}

fn pop_f64(stack: &mut Stack) -> f64 {
    f64::from_bits(stack.pop() as u64)
}

fn pop_two_f64(stack: &mut Stack) -> (f64, f64) {
    // args pushed right-to-left: arg_0 at sp[0], arg_1 at sp[1]
    let a = f64::from_bits(stack.get_offset_to_sp(0) as u64);
    let b = f64::from_bits(stack.get_offset_to_sp(1) as u64);
    stack.pop_n(2);
    (a, b)
}

fn dispatch_by_frame_type(stack: &mut Stack) {
    match unsafe { stack.top_frame_type() } {
        StackFrameType::Application => {
            todo!();
        }
        StackFrameType::Continuation => {
            todo!();
        }
        StackFrameType::Update => {
            todo!();
        }
        _ => {}
    }
    todo!();
}
