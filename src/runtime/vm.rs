use crate::runtime::gc::*;
use crate::runtime::rt_constructs::*;
use std::ptr;

/// execute the runtime on the input parameters which are emitted by the compiler
#[expect(dead_code, reason = "WIP VM entry point not yet wired into pipeline")]
#[expect(unused_variables, unused_mut, reason = "WIP VM interpreter loop")]
pub(crate) fn run(code_region: &Vec<usize>, static_mem_region: &Vec<usize>) {
    let mut stack = Stack::new();

    // 64 MiB
    // [todo] siwtch to use `Closure` from rt_constructs.rs; NodeInfo is just to compile for now
    let mut heap = ManagedHeap(GC::<NodeInfo>::new(1usize << 26));

    let mut regs = Registers::new();

    let mut pc = 0;
    // interpreter loop
    loop {
        // [wip]
        let code = &code_region[pc];

        let byte_code: &ByteCode = unsafe { &*ptr::from_ref(code).cast::<ByteCode>() };

        use ByteCode::*;
        match byte_code {
            Int64Add => {
                let (a, b) = pop_two_i64(&mut stack);
                let r = a + b;
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Int64Sub => {
                let (a, b) = pop_two_i64(&mut stack);
                let r = a - b;
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Int64Mul => {
                let (a, b) = pop_two_i64(&mut stack);
                let r = a * b;
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Int64Div => {
                let (a, b) = pop_two_i64(&mut stack);
                if b == 0 {
                    // todo: exception handling
                    panic!("division by zero in Int64Div");
                }
                let r = a.checked_div(b).expect("integer overflow in Int64Div");
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Int64Neg => {
                let a = pop_i64(&mut stack);
                let r = -a;
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Int64Eq => {
                let (a, b) = pop_two_i64(&mut stack);
                let r = if a == b { 1 } else { 0 };
                // todo: determine convention of where to store/pass the result
                // todo: use a shared static lifetime Bool structure instead
                regs.prim_i64 = r;
                pc += 1;
            }
            Int64Lt => {
                let (a, b) = pop_two_i64(&mut stack);
                let r = if a < b { 1 } else { 0 };
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Int64Le => {
                let (a, b) = pop_two_i64(&mut stack);
                let r = if a <= b { 1 } else { 0 };
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Int64Gt => {
                let (a, b) = pop_two_i64(&mut stack);
                let r = if a > b { 1 } else { 0 };
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Int64Ge => {
                let (a, b) = pop_two_i64(&mut stack);
                let r = if a >= b { 1 } else { 0 };
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Float64Add => {
                let (a, b) = pop_two_f64(&mut stack);
                let r = a + b;
                // todo: determine convention of where to store/pass the result
                regs.prim_f64 = r;
                pc += 1;
            }
            Float64Sub => {
                let (a, b) = pop_two_f64(&mut stack);
                let r = a - b;
                // todo: determine convention of where to store/pass the result
                regs.prim_f64 = r;
                pc += 1;
            }
            Float64Mul => {
                let (a, b) = pop_two_f64(&mut stack);
                let r = a * b;
                // todo: determine convention of where to store/pass the result
                regs.prim_f64 = r;
                pc += 1;
            }
            Float64Div => {
                let (a, b) = pop_two_f64(&mut stack);
                let r = a / b;
                // todo: determine convention of where to store/pass the result
                regs.prim_f64 = r;
                pc += 1;
            }
            Float64Neg => {
                let a = pop_f64(&mut stack);
                let r = -a;
                // todo: determine convention of where to store/pass the result
                regs.prim_f64 = r;
                pc += 1;
            }
            Float64Eq => {
                let (a, b) = pop_two_f64(&mut stack);
                let r = if a == b { 1 } else { 0 };
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Float64Lt => {
                let (a, b) = pop_two_f64(&mut stack);
                let r = if a < b { 1 } else { 0 };
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Float64Le => {
                let (a, b) = pop_two_f64(&mut stack);
                let r = if a <= b { 1 } else { 0 };
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Float64Gt => {
                let (a, b) = pop_two_f64(&mut stack);
                let r = if a > b { 1 } else { 0 };
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
            }
            Float64Ge => {
                let (a, b) = pop_two_f64(&mut stack);
                let r = if a >= b { 1 } else { 0 };
                // todo: determine convention of where to store/pass the result
                regs.prim_i64 = r;
                pc += 1;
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
            }
            Float64FromInt64 => {
                // takes 1 runtime operand (word-size)
                let a = pop_i64(&mut stack);
                let r = a as f64;
                regs.prim_f64 = r;

                pc += 1;
            }
            Int64FromFloat64 => {
                // takes 1 runtime operand (word-size)
                let a = pop_f64(&mut stack);
                let r = a as i64;
                regs.prim_i64 = r;

                pc += 1;
            }
            Jump => {
                let target_pc = code_region[pc + 1];
                pc = target_pc;
            }
            JumpIfFalse => {
                let target_pc = code_region[pc + 1];
                // todo: determine convention of where to get the runtime/dynamic input
                let a = pop_i64(&mut stack);
                if a == 0 {
                    pc = target_pc;
                } else {
                    pc += 2;
                }
            }
            FailMatch => {
                // todo: exception handling
                panic!("encountered failure in match");
            }
            PushContinuation => {
                todo!();
                // create a Continuation Frame
            }
            EnterClosure => {
                todo!();
                // look up code section of the closure and jump to it
                //
                // possibly create Update Frame if the closure is a thunk
            }
            Apply => {
                todo!();
                // check arity from info table of closure and determine if:
                // - Application Frame needs to be created for excess arguments, or
                // - PAP needs to be created
                // and then enter the closurex
            }
            ReturnAddr => {
                todo!();
            }
            ReturnPrim => {
                todo!();
            }
            HeapAllocClosure => {
                // todo: get data from info table for the closure and allocate necessary memory on the heap
                todo!();
                let _addr_info_table = &code_region[pc + 1];
                // get amount of memory needed for the closure
            }
            PopulateClosure => {
                // todo: further populate data on the heap necessary for the closure
                todo!();
            }
            UnpackCons => {
                // todo: determine where is top Cons located at?
                todo!();
            }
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
            PushBytes => {
                // copy from starting address for some consecutive length number of bytes
                todo!();
            }
            PushGlobal => {
                let global_val: usize = code_region[pc + 1];
                stack.push(global_val);
                pc += 2;
            }
            PushLocal => {
                // todo: use a reference frame base instead
                let offset = code_region[pc + 1] as isize;
                debug_assert!(offset >= 0);
                assert!((offset as usize) < stack.len());
                let val = stack.get_offset_to_sp(offset);
                stack.push(val);
                pc += 2;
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
        }
    }
}

fn pop_i64(stack: &mut Stack) -> i64 {
    let a = stack.get_offset_to_sp(0) as i64;
    stack.pop_n(1);
    a
}

fn pop_two_i64(stack: &mut Stack) -> (i64, i64) {
    // todo: determine convention for ordering of arguments
    let a = stack.get_offset_to_sp(0) as i64;
    let b = stack.get_offset_to_sp(1) as i64;
    stack.pop_n(2);
    (a, b)
}

fn pop_f64(stack: &mut Stack) -> f64 {
    let a = f64::from_bits(stack.get_offset_to_sp(0) as u64);
    stack.pop_n(1);
    a
}

fn pop_two_f64(stack: &mut Stack) -> (f64, f64) {
    // todo: determine convention for ordering of arguments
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
