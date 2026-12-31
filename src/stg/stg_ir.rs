//! The purpose of this representation is to map the Core IR to a form that is
//! fairly explicit about what machine operations are involved. It also has the
//! purpose of emitting (code-gen) to VM opcodes.
//!
#![expect(dead_code, reason = "WIP STG IR not yet wired into pipeline")]

use std::collections::*;
use std::sync::Arc;

/// top-level bindings
#[derive(Clone, Debug)]
pub(crate) struct StgTopLevel {
    // data type definitions
    pub ty_cons: BTreeMap<u64, Arc<StgTyCon>>,

    // top level functions
    pub bindings: Vec<StgBind>,
}

impl StgTopLevel {
    pub fn get_ty_con(&self, id_ty_con: u64) -> &StgTyCon {
        self.ty_cons.get(&id_ty_con).unwrap()
    }
}

#[derive(Clone, Debug)]
pub(crate) enum StgExpr {
    // function application or entering the closure
    AppFn(StgAppFn),

    // constructor application
    AppCon(StgAppCon),

    // primitive function/op application
    AppPrim(StgAppPrim),

    // evaluation
    Case(StgCase),

    // this loosely correspond to a heap allocation
    Let(StgLet),

    Lit(StgLit),
}

/// notes for function application
///
/// application can be one of:
///   - exact saturation
///   - under-saturation (needs to create another Partial Application closure)
///   - over-saturation (leftover arguments passed to the returned closure)
///   - 0 arguments (enter the closure); cases to consider:
///     - a thunk / updatable closure that is unevaluated (not in WHNF)
///     - constructor/primitive (already in WHNF)
///     - non-updatable closure (already in WHNF)
///     - indirection (already in WHNF)
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct StgAppFn {
    // stores name, id, and other meta info that acts like a simple variable
    pub fun: StgVar,

    // at the STG level, we flatten the arguments
    pub args: Vec<StgArg>,
}

/// constructor application
///
/// at STG level, this is fully saturating
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct StgAppCon {
    pub constructor: Arc<StgCon>,

    // flattened arguments
    pub args: Vec<StgArg>,
}

/// argument is expected to be in ANF (simplified form)
///
/// this is expected to be only used for applications
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum StgArg {
    Var(StgVar),
    Lit(StgLit),
}

/// this is like a variable, but contains more information that are helpful
/// at the STG level
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct StgVar {
    pub name: String,       // for debuggability
    pub id: u64,            // used by runtime
    pub repr_rt: StgReprRt, // used by runtime for memory layout
}

/// representation seen by the runtime
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum StgReprRt {
    Ptr, // pointer to heap allocated data
    PrimInt64,
    PrimFloat64,
    PrimBytes,
}

/// primitive literal
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum StgLit {
    Int(i64),
    Float(f64),
    Bytes(String),
}

/// at STG level, application is fully saturating
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct StgAppPrim {
    pub prim_fn: StgPrimFn,
    pub args: Vec<StgArg>,
}

/// primitive ops for unboxed types
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum StgPrimFn {
    // integral arithmetic
    AddInt,
    SubInt,
    MulInt,
    DivInt,
    NegInt,

    // integral comparisons
    EqInt,
    LtInt,
    LeInt,
    GtInt,
    GeInt,

    // float arithmetic
    AddFloat,
    SubFloat,
    MulFloat,
    DivFloat,
    NegFloat,

    // float comparisons
    EqFloat,
    LtFloat,
    LeFloat,
    GtFloat,
    GeFloat,

    // conversion
    IntFromFloat,
    FloatFromInt,
}

/// let expression, supporting mutually recursion which subsumes non-rec `let`
#[derive(Clone, Debug)]
pub(crate) struct StgLet {
    pub binds: Vec<StgBind>,
    pub body: Box<StgExpr>,
}

/// binding pair
#[derive(Clone, Debug)]
pub(crate) struct StgBind {
    pub lhs: StgVar,
    pub rhs: StgClosure,
}

/// note: runtime needs to reserve at least 2 words of payload for any closure
/// in order to support indirection closure, even if `free_vars` is empty
#[derive(Clone, Debug)]
pub(crate) struct StgClosure {
    // captured data from the environment;
    // these typically go in the heap
    pub free_vars: Vec<StgVar>,

    // whether it is a thunk / updatable closure or not
    //
    // true <=> updatable: the first time of entering the code constructs an
    //          update frame
    // false <=> non-updatable
    pub updatable: bool,

    // formal parameters
    pub params: Vec<StgVar>,

    pub body: StgExpr,
}

#[derive(Clone, Debug)]
pub(crate) struct StgCase {
    pub scrutinee: Box<StgExpr>,

    // binds to the result of the scrutinee evaluation
    pub binder_to_eval_result: StgVar,

    // note: alternatives need to be in discriminant order for offset jump
    pub alternatives: StgAlts,
}

/// an alternative branch in a case expression
#[derive(Clone, Debug)]
pub(crate) enum StgAlts {
    Adt(StgAltsAdt),
    Prim(StgAltsPrim),

    // function / partial application is a WHNF value that can return to the
    // continuation frame; no tag dispatch required
    DefaultPtrWhnf(PtrWhnf),
}

#[derive(Clone, Debug)]
pub(crate) struct StgAltsAdt {
    pub ty_con: Arc<StgTyCon>,

    pub alts: Vec<StgDataAlt>,

    pub default: Option<Box<StgExpr>>,
}

/// one alternative for ADT
#[derive(Clone, Debug)]
pub(crate) struct StgDataAlt {
    pub con: Arc<StgCon>,

    /// binders for constructor fields (guaranteed empty for Lit and Default)
    pub params: Vec<StgVar>,

    pub body: StgExpr,
}

#[derive(Clone, Debug)]
pub(crate) struct StgAltsPrim {
    pub alts: StgPrimLitAlts,

    pub default: Box<StgExpr>,
}

#[derive(Clone, Debug)]
pub(crate) enum StgPrimLitAlts {
    Int64(Vec<(i64, StgExpr)>),
    Float64(Vec<(f64, StgExpr)>),
    Bytes(Vec<(String, StgExpr)>),
}

#[derive(Clone, Debug)]
pub(crate) struct PtrWhnf(pub Box<StgExpr>);

/// data constructor
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct StgCon {
    // uniquely assigned 0-based index within its associated `StgTyCon`,
    // indexing into `constructors` of `StgTyCon`
    pub id: u64,

    // same as `id` in its associated `StgTyCon`
    pub id_ty_con: u64,

    // constructor name for debugging
    pub constructor_name: String,

    pub fields: Vec<StgReprRt>,
}

impl StgCon {
    pub fn arity(&self) -> u64 {
        self.fields.len() as u64
    }
}

/// type constructor
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct StgTyCon {
    // uniquely assigned in a program
    pub id: u64,

    // ADT name, for debugging
    pub ty_name: String,

    // variants of constructors for the current ADT
    pub constructors: Vec<Arc<StgCon>>,
}

impl StgTyCon {
    pub fn len_constructors(&self) -> u64 {
        self.constructors.len() as u64
    }
}
