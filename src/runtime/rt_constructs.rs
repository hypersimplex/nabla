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

use std::alloc::Allocator;
use std::ptr::NonNull;

use crate::runtime::gc;

/// unified stack for STG
pub(crate) struct Stack(pub Vec<StackFrame>);

/// managed memory region
pub(crate) struct Heap<MemManager>
where
    MemManager: Allocator + gc::CopyingGarbageCollector,
{
    alloc_gc: MemManager,
}

/// long-lived / static memory region
pub(crate) struct MemStatic(pub Vec<u8>);

/// [todo] meta data for each distinct closure, or distinct data constructor;
/// this describes layout for the closure
#[repr(C)]
pub(crate) struct InfoTable {
    ty: TyClosure,
    entry_code: CodeRegion, // for Con and PAP, the code does a return to the underlying continuation
    arity: u64, // applicable to Fun; PAP stores remaining arity and already-applied number of args in its payload on the heap
    // is_thunk_updatable: bool, // later optimization, default to true (overwrite thunk with an indirection closure/pointer to the evaluated result)
    tag_constr: u64, // tag discriminating variants of a data constructor for dispatching to an alternative
    num_ptrs: u64, // number of pointers contained at beginning of closure's payload that points to within the heap; not applicable to dynamic closure (eg: PAP)
    num_unboxed_prim: u64, // number of non-pointer words following the `num_ptrs` pointers in the closure's payload; not applicable to dynamic clsure (eg: PAP)
}

#[repr(C)]
enum TyClosure {
    Fun,         // function expecting arguments
    Unevaluated, // unevaluated closure / thunk
    PartialAp,   // function that is unsaturated with arguments than it is expected (in WHNF)
    Cons,        // data constructor (in WHNF)
    Blackhole,   // indicates an updatable closure is currently being evaluated
}

// [todo] reference to the memory region storing byte code of the closure
#[repr(C)]
struct CodeRegion {}

#[repr(C)]
pub(crate) enum StackFrame {
    ApplicationFrame,
    ContinuationFrame,
    UpdateFrame,
}

// [todo] describe its associated payload on the stack
#[repr(C)]
pub(crate) struct ApplicationFrame {
    // number of its assoicated arguments pushed onto the stack;
    // [todo] these need to be on the stack
    num_args_stack: u64,
}

// [todo] describe its associated payload on the stack
#[repr(C)]
pub(crate) struct ContinuationFrame {
    // number of its assoicated local environment variables pushed onto the stack;
    // [todo] these need to be on the stack
    num_local_env_vars_stack: u64,

    // size of the return vector;
    // [todo] these need to be on the stack
    sz_return_vector: u64,
}

// [todo] describe its associated payload on the stack
#[repr(C)]
pub(crate) struct UpdateFrame {
    // address to the updatable closure on the heap
    addr_updatable_closure: NonNull<usize>,
}

// data on the heap associated with a closure
#[repr(C)]
struct Closure {
    // pointer to its metadata / layout info located in a static memory region
    info: NonNull<InfoTable>,
    // actual closure payload follows the info table pointer
    // eg, for PAP:
    //   func_closure_ptr
    //   n_args_applied
    //   n_args_remaining
    //   args_applied[n_args_applied]
}
