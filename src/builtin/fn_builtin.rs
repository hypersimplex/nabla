use crate::parse::concrete_token::ConcreteToken;

/// surface operators (overloaded/boxed; lowered before STG codegen)
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum BuiltinOp {
    UnaryPlus,
    UnaryNegate,
    UnaryLogicalNot,
    BinaryAdd,
    BinarySub,
    BinaryMul,
    BinaryDiv,
    BinaryLess,
    BinaryLessEqual,
    BinaryGreater,
    BinaryGreaterEqual,
    BinaryEqual,
    LogicalAnd,
    LogicalOr,
}

impl BuiltinOp {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            BuiltinOp::UnaryPlus => "+",
            BuiltinOp::UnaryNegate => "-",
            BuiltinOp::UnaryLogicalNot => "!",
            BuiltinOp::BinaryAdd => "+",
            BuiltinOp::BinarySub => "-",
            BuiltinOp::BinaryMul => "*",
            BuiltinOp::BinaryDiv => "/",
            BuiltinOp::BinaryLess => "<",
            BuiltinOp::BinaryLessEqual => "<=",
            BuiltinOp::BinaryGreater => ">",
            BuiltinOp::BinaryGreaterEqual => ">=",
            BuiltinOp::BinaryEqual => "==",
            BuiltinOp::LogicalAnd => "&&",
            BuiltinOp::LogicalOr => "||",
        }
    }

    pub(crate) fn token(self) -> ConcreteToken {
        match self {
            BuiltinOp::UnaryPlus => ConcreteToken::UnaryPlus,
            BuiltinOp::UnaryNegate => ConcreteToken::UnaryMinus,
            BuiltinOp::UnaryLogicalNot => ConcreteToken::UnaryNot,
            BuiltinOp::BinaryAdd => ConcreteToken::BinaryPlus,
            BuiltinOp::BinarySub => ConcreteToken::BinaryMinus,
            BuiltinOp::BinaryMul => ConcreteToken::BinaryMul,
            BuiltinOp::BinaryDiv => ConcreteToken::BinaryDiv,
            BuiltinOp::BinaryLess => ConcreteToken::AngleL,
            BuiltinOp::BinaryLessEqual => ConcreteToken::LessEqual,
            BuiltinOp::BinaryGreater => ConcreteToken::AngleR,
            BuiltinOp::BinaryGreaterEqual => ConcreteToken::GreaterEqual,
            BuiltinOp::BinaryEqual => ConcreteToken::EqualEqual,
            BuiltinOp::LogicalAnd => ConcreteToken::BinaryAnd,
            BuiltinOp::LogicalOr => ConcreteToken::BinaryOr,
        }
    }
}

/// unboxed primitive operations (1-to-1 with STG machine primops)
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum PrimOp {
    // Int64# ops
    AddInt64,
    SubInt64,
    MulInt64,
    DivInt64,
    NegInt64,
    EqInt64,
    LtInt64,
    LteInt64,
    GtInt64,
    GteInt64,
    // Float64# ops
    AddFloat64,
    SubFloat64,
    MulFloat64,
    DivFloat64,
    NegFloat64,
    EqFloat64,
    LtFloat64,
    LteFloat64,
    GtFloat64,
    GteFloat64,
    // unboxed conversions
    Int64FromFloat64,
    Float64FromInt64,
}

impl PrimOp {
    pub(crate) const ALL: &'static [PrimOp] = &[
        PrimOp::AddInt64,
        PrimOp::SubInt64,
        PrimOp::MulInt64,
        PrimOp::DivInt64,
        PrimOp::NegInt64,
        PrimOp::EqInt64,
        PrimOp::LtInt64,
        PrimOp::LteInt64,
        PrimOp::GtInt64,
        PrimOp::GteInt64,
        PrimOp::AddFloat64,
        PrimOp::SubFloat64,
        PrimOp::MulFloat64,
        PrimOp::DivFloat64,
        PrimOp::NegFloat64,
        PrimOp::EqFloat64,
        PrimOp::LtFloat64,
        PrimOp::LteFloat64,
        PrimOp::GtFloat64,
        PrimOp::GteFloat64,
        PrimOp::Int64FromFloat64,
        PrimOp::Float64FromInt64,
    ];

    pub(crate) fn from_name(name: &str) -> Option<PrimOp> {
        for &op in PrimOp::ALL {
            if op.as_str() == name {
                return Some(op);
            }
        }
        None
    }

    pub(crate) fn as_str(self) -> &'static str {
        match self {
            PrimOp::AddInt64 => "prim_add_int64",
            PrimOp::SubInt64 => "prim_sub_int64",
            PrimOp::MulInt64 => "prim_mul_int64",
            PrimOp::DivInt64 => "prim_div_int64",
            PrimOp::NegInt64 => "prim_neg_int64",
            PrimOp::EqInt64 => "prim_eq_int64",
            PrimOp::LtInt64 => "prim_lt_int64",
            PrimOp::LteInt64 => "prim_lte_int64",
            PrimOp::GtInt64 => "prim_gt_int64",
            PrimOp::GteInt64 => "prim_gte_int64",
            PrimOp::AddFloat64 => "prim_add_float64",
            PrimOp::SubFloat64 => "prim_sub_float64",
            PrimOp::MulFloat64 => "prim_mul_float64",
            PrimOp::DivFloat64 => "prim_div_float64",
            PrimOp::NegFloat64 => "prim_neg_float64",
            PrimOp::EqFloat64 => "prim_eq_float64",
            PrimOp::LtFloat64 => "prim_lt_float64",
            PrimOp::LteFloat64 => "prim_lte_float64",
            PrimOp::GtFloat64 => "prim_gt_float64",
            PrimOp::GteFloat64 => "prim_gte_float64",
            PrimOp::Int64FromFloat64 => "prim_int64_from_float64",
            PrimOp::Float64FromInt64 => "prim_float64_from_int64",
        }
    }
}

/// builtin value-level operations across compiler stages
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum FnBuiltin {
    Op(BuiltinOp),
    Prim(PrimOp),
    ConvertInt64FromFloat64,
    ConvertFloat64FromInt64,
    MatchFail,
}

impl FnBuiltin {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            FnBuiltin::Op(op) => op.as_str(),
            FnBuiltin::Prim(prim) => prim.as_str(),
            FnBuiltin::ConvertInt64FromFloat64 => "int64_from_float64",
            FnBuiltin::ConvertFloat64FromInt64 => "float64_from_int64",
            FnBuiltin::MatchFail => "match_fail",
        }
    }

    pub(crate) fn token(self) -> ConcreteToken {
        match self {
            FnBuiltin::Op(op) => op.token(),
            other => ConcreteToken::Iden(other.as_str().to_string()),
        }
    }
}

/// resolve builtin function name to `FnBuiltin`
pub(crate) fn resolve_builtin_fn(name: &str) -> Option<FnBuiltin> {
    if let Some(prim) = PrimOp::from_name(name) {
        return Some(FnBuiltin::Prim(prim));
    }
    if name == FnBuiltin::ConvertInt64FromFloat64.as_str() {
        return Some(FnBuiltin::ConvertInt64FromFloat64);
    }
    if name == FnBuiltin::ConvertFloat64FromInt64.as_str() {
        return Some(FnBuiltin::ConvertFloat64FromInt64);
    }
    if name == FnBuiltin::MatchFail.as_str() {
        return Some(FnBuiltin::MatchFail);
    }
    None
}
