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
#![expect(dead_code, reason = "WIP STG runtime constructs")]

use std::alloc::Allocator;
use std::ptr::NonNull;

use crate::runtime::gc;

/// unified stack for STG
/// for now reserve max size of stack up front
pub(crate) struct Stack(pub Vec<StackFrame>);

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

/// [todo] meta data for each distinct closure, or distinct data constructor;
/// this describes layout for the closure
#[repr(C)]
pub(crate) struct InfoTable {
    ty: TyClosure,

    // for Con and PAP, the code does a return to the underlying continuation
    entry_code: CodeRegionPtr,

    // applicable to Fun; PAP stores remaining arity and already-applied number of args in its payload on the heap
    arity: u64,

    // tag discriminating variants of a data constructor for dispatching to an alternative
    tag_constr: u64,

    // number of total words in the payload section of the closure
    //
    // ceil(`num_payload_words` / sizeof(word)) bitmap words immediately follow
    // where each bit in the bitmap indicates:
    //   0 : not a pointer
    //   1 : is a pointer
    // which is used by the garbage collector
    num_payload_words: u64,
}

#[repr(C)]
enum TyClosure {
    Fun,         // function expecting arguments
    Unevaluated, // updatable closure / thunk
    PAP,         // function that is unsaturated with arguments than it is expected (in WHNF)
    Cons,        // data constructor (in WHNF)
    Blackhole,   // indicates an updatable closure is currently being evaluated
}

// reference to the memory region storing byte code of the closure
#[repr(C)]
pub(crate) struct CodeRegionPtr(pub NonNull<u8>);

#[repr(usize)]
pub(crate) enum StackFrame {
    ApplicationFrame,
    ContinuationFrame,
    UpdateFrame,
    EndFrame, // enqueued as the first item on the stack
}

/// triggered by:
/// - function application
///
/// actions:
/// - push application frame containing:
///   - arguments added to the stack (and/or registers)
///
/// consumed by:
/// - if arity check finds exact number of arguments as what the closure expects:
///   - move arguments to be applied with function entry code, and pop the
///     the application frame off the stack
/// - if arity check finds undersaturation of arguments to the closure:
///   - create a partial application (PAP) closure on the heap;
///   - move all existing arguments of the application frame into the PAP's
///     payload area; pop the application frame off the stack; finally
///     return the PAP closure (in a designated register by return convention)
/// - if arity check finds oversaturation of arguments to the closure:
///   - adjust the application frame to encode only remaining arguments; prepare
///     the used arguments for function application depending on calling
///     convention and jump to the entry code of the function
#[repr(C)]
pub(crate) struct ApplicationFrame {
    // number of its assoicated arguments pushed onto the stack;
    num_args_stack: u64,
    //
    // arguments follow

    // force alignment to word
    _align: [usize; 0],
}

/// triggered by:
/// - start of evaluation of case expression
///
/// actions:
/// - push continuation frame containing:
///   - local env variables used by the continuation (determined at compile time)
///     added to the stack
///   - return address / vector corresponding to alternatives
///
/// consumed by:
/// - an eventual return to the continuation when the frame is popped
#[repr(C)]
pub(crate) struct ContinuationFrame {
    // number of its local environment variables pushed onto the stack;
    num_local_env_vars_stack: u64,

    // size of the return vector;
    sz_return_vector: u64,
    //
    // [env var] + return_vector follows

    // force alignment to word
    _align: [usize; 0],
}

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
#[repr(C)]
pub(crate) struct UpdateFrame {
    // address to the updatable closure on the heap
    addr_updatable_closure: NonNull<usize>,

    // force alignment to word
    _align: [usize; 0],
}

// data on the heap associated with a closure
#[repr(C)]
struct Closure {
    // pointer to its metadata / layout info located in a static memory region
    info: NonNull<InfoTable>,
    //
    // actual closure payload follows the info table pointer
    // eg, for PAP:
    //   func_closure_ptr
    //   n_args_applied
    //   n_args_remaining
    //   args_applied[n_args_applied],

    // force alignment to word
    _align: [usize; 0],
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
    // note: bitmaps are inlined into ApplicationFrame, right before arguments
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
