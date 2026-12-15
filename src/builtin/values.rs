use crate::builtin::fn_builtin::{BuiltinOp, ConversionOp, PrimOp, TrapOp};
use crate::parse::concrete_token::ConcreteToken;
use crate::typecheck::env_v_var_to_ty_scheme::*;
use crate::typecheck::ty_expr::*;
use crate::typecheck::ty_scheme::*;
use crate::typecheck::ty_var_name_supply::*;
use crate::typecheck::v_expr::*;
use crate::typecheck::v_expr_typed::*;
use crate::typecheck::v_var_name::*;

fn token_vvar(token: ConcreteToken) -> VVar {
    VVar::Named(VVarName { token, loc: None })
}

fn builtin_op_vvar(op: BuiltinOp) -> VVar {
    token_vvar(op.token())
}

fn ident_vvar(name: &str) -> VVar {
    token_vvar(ConcreteToken::Iden(name.to_string()))
}

pub(crate) fn trap_vvar(trap: TrapOp) -> VVar {
    ident_vvar(trap.name())
}

// initialize all builtin values across stage categories in the given environment
pub fn init_builtin_values(env: &mut EnvVVarToTyScheme, ns: &mut TyVarNameSupply) {
    init_builtin_ops(env, ns);
    init_trap_ops(env, ns);
    init_prim_ops(env);
    init_conversion_ops(env);
}

fn init_builtin_ops(env: &mut EnvVVarToTyScheme, ns: &mut TyVarNameSupply) {
    // arithmetic operators
    register_poly_unary(env, ns, BuiltinOp::UnaryPlus);
    register_poly_binary(env, ns, BuiltinOp::BinaryAdd);
    register_poly_unary(env, ns, BuiltinOp::UnaryNegate);
    register_poly_binary(env, ns, BuiltinOp::BinarySub);
    register_poly_binary(env, ns, BuiltinOp::BinaryMul);
    register_poly_binary(env, ns, BuiltinOp::BinaryDiv);

    // polymorphic comparison operators: forall a. a -> a -> Bool
    register_poly_cmp(env, ns, BuiltinOp::BinaryLess);
    register_poly_cmp(env, ns, BuiltinOp::BinaryLessEqual);
    register_poly_cmp(env, ns, BuiltinOp::BinaryGreater);
    register_poly_cmp(env, ns, BuiltinOp::BinaryGreaterEqual);
    register_poly_cmp(env, ns, BuiltinOp::BinaryEqual);

    // boolean operators
    register_mono_unary(
        env,
        builtin_op_vvar(BuiltinOp::UnaryLogicalNot),
        mk_ty_bool(),
        mk_ty_bool(),
    );
    register_mono_binary(
        env,
        builtin_op_vvar(BuiltinOp::LogicalAnd),
        mk_ty_bool(),
        mk_ty_bool(),
        mk_ty_bool(),
    );
    register_mono_binary(
        env,
        builtin_op_vvar(BuiltinOp::LogicalOr),
        mk_ty_bool(),
        mk_ty_bool(),
        mk_ty_bool(),
    );
}

fn init_trap_ops(env: &mut EnvVVarToTyScheme, ns: &mut TyVarNameSupply) {
    // match failure trap: forall a. a
    let ty_var_any = ns.generate();
    env.insert(
        trap_vvar(TrapOp::MatchFail),
        TyScheme {
            ty_vars_schematic: vec![ty_var_any.clone()],
            ty_expr: Box::new(TyExpr::TyVar(ty_var_any)),
        },
    );
}

fn init_conversion_ops(env: &mut EnvVVarToTyScheme) {
    register_mono_unary(
        env,
        ident_vvar(ConversionOp::Int64FromFloat64.name()),
        mk_ty_float64(),
        mk_ty_int64(),
    );
    register_mono_unary(
        env,
        ident_vvar(ConversionOp::Float64FromInt64.name()),
        mk_ty_int64(),
        mk_ty_float64(),
    );
}

// forall a. a -> a
fn register_poly_unary(env: &mut EnvVVarToTyScheme, ns: &mut TyVarNameSupply, op: BuiltinOp) {
    let tv = ns.generate();
    env.insert(
        builtin_op_vvar(op),
        TyScheme {
            ty_vars_schematic: vec![tv.clone()],
            ty_expr: Box::new(mk_ty_arrow(TyExpr::TyVar(tv.clone()), TyExpr::TyVar(tv))),
        },
    );
}

// forall a. a -> a -> a
fn register_poly_binary(env: &mut EnvVVarToTyScheme, ns: &mut TyVarNameSupply, op: BuiltinOp) {
    let tv = ns.generate();
    env.insert(
        builtin_op_vvar(op),
        TyScheme {
            ty_vars_schematic: vec![tv.clone()],
            ty_expr: Box::new(mk_ty_arrow_multi(
                vec![TyExpr::TyVar(tv.clone()), TyExpr::TyVar(tv.clone())],
                TyExpr::TyVar(tv),
            )),
        },
    );
}

// forall a. a -> a -> Bool
fn register_poly_cmp(env: &mut EnvVVarToTyScheme, ns: &mut TyVarNameSupply, op: BuiltinOp) {
    let tv = ns.generate();
    env.insert(
        builtin_op_vvar(op),
        TyScheme {
            ty_vars_schematic: vec![tv.clone()],
            ty_expr: Box::new(mk_ty_arrow_multi(
                vec![TyExpr::TyVar(tv.clone()), TyExpr::TyVar(tv)],
                mk_ty_bool(),
            )),
        },
    );
}

fn register_mono_unary(env: &mut EnvVVarToTyScheme, vvar: VVar, arg_ty: TyExpr, ret_ty: TyExpr) {
    env.insert(
        vvar,
        TyScheme {
            ty_vars_schematic: Vec::new(),
            ty_expr: Box::new(mk_ty_arrow(arg_ty, ret_ty)),
        },
    );
}

fn register_mono_binary(
    env: &mut EnvVVarToTyScheme,
    vvar: VVar,
    arg1_ty: TyExpr,
    arg2_ty: TyExpr,
    ret_ty: TyExpr,
) {
    env.insert(
        vvar,
        TyScheme {
            ty_vars_schematic: Vec::new(),
            ty_expr: Box::new(mk_ty_arrow_multi(vec![arg1_ty, arg2_ty], ret_ty)),
        },
    );
}

fn init_prim_ops(env: &mut EnvVVarToTyScheme) {
    let i64_ops: [(PrimOp, fn() -> TyExpr); 9] = [
        (PrimOp::AddInt64, mk_ty_unboxed_int64),
        (PrimOp::SubInt64, mk_ty_unboxed_int64),
        (PrimOp::MulInt64, mk_ty_unboxed_int64),
        (PrimOp::DivInt64, mk_ty_unboxed_int64),
        (PrimOp::EqInt64, mk_ty_bool),
        (PrimOp::LtInt64, mk_ty_bool),
        (PrimOp::LteInt64, mk_ty_bool),
        (PrimOp::GtInt64, mk_ty_bool),
        (PrimOp::GteInt64, mk_ty_bool),
    ];
    for (prim, ret_fn) in i64_ops {
        register_mono_binary(
            env,
            ident_vvar(prim.name()),
            mk_ty_unboxed_int64(),
            mk_ty_unboxed_int64(),
            ret_fn(),
        );
    }
    register_mono_unary(
        env,
        ident_vvar(PrimOp::NegInt64.name()),
        mk_ty_unboxed_int64(),
        mk_ty_unboxed_int64(),
    );

    let f64_ops: [(PrimOp, fn() -> TyExpr); 9] = [
        (PrimOp::AddFloat64, mk_ty_unboxed_float64),
        (PrimOp::SubFloat64, mk_ty_unboxed_float64),
        (PrimOp::MulFloat64, mk_ty_unboxed_float64),
        (PrimOp::DivFloat64, mk_ty_unboxed_float64),
        (PrimOp::EqFloat64, mk_ty_bool),
        (PrimOp::LtFloat64, mk_ty_bool),
        (PrimOp::LteFloat64, mk_ty_bool),
        (PrimOp::GtFloat64, mk_ty_bool),
        (PrimOp::GteFloat64, mk_ty_bool),
    ];
    for (prim, ret_fn) in f64_ops {
        register_mono_binary(
            env,
            ident_vvar(prim.name()),
            mk_ty_unboxed_float64(),
            mk_ty_unboxed_float64(),
            ret_fn(),
        );
    }
    register_mono_unary(
        env,
        ident_vvar(PrimOp::NegFloat64.name()),
        mk_ty_unboxed_float64(),
        mk_ty_unboxed_float64(),
    );

    register_mono_unary(
        env,
        ident_vvar(PrimOp::Int64FromFloat64.name()),
        mk_ty_unboxed_float64(),
        mk_ty_unboxed_int64(),
    );
    register_mono_unary(
        env,
        ident_vvar(PrimOp::Float64FromInt64.name()),
        mk_ty_unboxed_int64(),
        mk_ty_unboxed_float64(),
    );
}

fn mk_binary_op_expr(
    env: &EnvVVarToTyScheme,
    op: BuiltinOp,
    ty_args: &[TyExpr],
    expr1: &TypedVExpr,
    expr2: &TypedVExpr,
    ret_ty: TyExpr,
) -> TypedVExpr {
    let vvar = builtin_op_vvar(op);
    let ty_scheme = env.get(&vvar).unwrap();
    let callable_ty =
        mk_ty_arrow_multi(vec![expr1.ty().clone(), expr2.ty().clone()], ret_ty.clone());
    let callable = TypedVExpr::Variable(TypedVVariable {
        var: vvar,
        ty: callable_ty,
        ty_args: ty_args.to_vec(),
        ty_schematic: ty_scheme.clone(),
    });
    TypedVExpr::Application(TypedVAppExpr {
        callable: Box::new(callable),
        args: vec![expr1.clone(), expr2.clone()],
        ty: ret_ty,
    })
}

fn mk_cmp_op_expr(
    env: &EnvVVarToTyScheme,
    op: BuiltinOp,
    expr1: &TypedVExpr,
    expr2: &TypedVExpr,
) -> TypedVExpr {
    debug_assert!(matches!(
        op,
        BuiltinOp::BinaryLess
            | BuiltinOp::BinaryLessEqual
            | BuiltinOp::BinaryGreater
            | BuiltinOp::BinaryGreaterEqual
            | BuiltinOp::BinaryEqual
    ));
    mk_binary_op_expr(env, op, &[expr1.ty().clone()], expr1, expr2, mk_ty_bool())
}

pub(crate) fn mk_builtin_typed_vexpr_gt(
    env: &EnvVVarToTyScheme,
    expr1: &TypedVExpr,
    expr2: &TypedVExpr,
) -> TypedVExpr {
    mk_cmp_op_expr(env, BuiltinOp::BinaryGreater, expr1, expr2)
}

pub(crate) fn mk_builtin_typed_vexpr_ge(
    env: &EnvVVarToTyScheme,
    expr1: &TypedVExpr,
    expr2: &TypedVExpr,
) -> TypedVExpr {
    mk_cmp_op_expr(env, BuiltinOp::BinaryGreaterEqual, expr1, expr2)
}

pub(crate) fn mk_builtin_typed_vexpr_lt(
    env: &EnvVVarToTyScheme,
    expr1: &TypedVExpr,
    expr2: &TypedVExpr,
) -> TypedVExpr {
    mk_cmp_op_expr(env, BuiltinOp::BinaryLess, expr1, expr2)
}

pub(crate) fn mk_builtin_typed_vexpr_le(
    env: &EnvVVarToTyScheme,
    expr1: &TypedVExpr,
    expr2: &TypedVExpr,
) -> TypedVExpr {
    mk_cmp_op_expr(env, BuiltinOp::BinaryLessEqual, expr1, expr2)
}

pub(crate) fn mk_builtin_typed_vexpr_eq(
    env: &EnvVVarToTyScheme,
    expr1: &TypedVExpr,
    expr2: &TypedVExpr,
) -> TypedVExpr {
    mk_cmp_op_expr(env, BuiltinOp::BinaryEqual, expr1, expr2)
}

pub(crate) fn mk_builtin_typed_vexpr_logical_and(
    env: &EnvVVarToTyScheme,
    expr1: &TypedVExpr,
    expr2: &TypedVExpr,
) -> TypedVExpr {
    mk_binary_op_expr(env, BuiltinOp::LogicalAnd, &[], expr1, expr2, mk_ty_bool())
}
