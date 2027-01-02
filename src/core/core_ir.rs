//! types are made explicit in applications and lambda abstractions by making
//! them as explicit arguments and parameters (eg: System F)
//!
//! we will follow the convention of putting types in front of value-level
//! arguments / parameters
//!
//! todo: analyses / transformations that need to be implemented include:
//! - free variable analysis
//! - closure conversion rewrite
//! - high level type erasure rewrite
//! - ANF rewrite
use crate::core::core_err::*;
use crate::core::core_ty_con::*;
use crate::core::core_ty_con_env::*;
use crate::parse::concrete_token::*;
use crate::parse::loc::*;
use crate::typecheck::ty_expr::*;
use crate::typecheck::ty_scheme::*;
use crate::typecheck::ty_var_name::*;
use crate::typecheck::v_expr::*;
use crate::typecheck::v_expr_typed::*;
use crate::typecheck::v_var_name_supply::VVarNameSupply;
use crate::util::printer::*;

use std::collections::BTreeMap;

/// this represents a top level function or value binding
#[derive(Clone, Debug)]
pub(crate) struct CoreTopLevelBinding {
    pub var_binder: CoreVar,

    pub body: CoreExpr,
}

/// mutually recursive functions in a SCC is grouped together here
#[derive(Clone, Debug)]
pub(crate) struct CoreTopLevelBindingGroup(pub Vec<CoreTopLevelBinding>);

#[derive(Clone, Debug)]
pub(crate) enum CoreExpr {
    // this uniformly treats value and type level abstraction
    Abstraction(CoreAbstr),

    // this uniformly treats value and type level application
    Application(CoreApp),

    Case(CoreCase),

    Let(CoreLet),

    Literal(CoreLiteral),

    Variable(CoreVar),

    Type(CoreTy),
}

impl CoreExpr {
    pub(crate) fn ty(&self) -> CoreTy {
        use CoreExpr::*;
        match self {
            Abstraction(x) => x.ty(),
            Application(x) => x.ty(),
            Case(x) => x.ty(),
            Let(x) => x.ty(),
            Literal(x) => x.ty(),
            Variable(x) => x.ty(),
            Type(x) => x.clone(),
        }
    }
}

/// this includes type level abstraction
///
/// convention is to have all type level parameters in front before any value
/// level parameters
#[derive(Clone, Debug)]
pub(crate) struct CoreAbstr {
    // note: lambda is constrained to have only 1 parameter that is a simple
    // variable
    //
    // for a function that takes no input, use the unit type
    pub param: CoreVar,

    pub body: Box<CoreExpr>,

    pub ty: CoreTy,
}

impl CoreAbstr {
    pub fn ty(&self) -> CoreTy {
        self.ty.clone()
    }
}

/// type expression, a type-level construct that contains type info
///
/// explicit forall is introduced for a polymorphic type
#[derive(Clone, Debug)]
pub(crate) enum CoreTy {
    // a placeholder type variable introduced by an outer `ForAll` construct
    //
    // eg: a polymorphic type
    Var(TyVarName),

    // type constructor
    //
    // this also includes builtin type
    TyConstructor(CoreTyCon),

    // type application
    //
    // essentially a list like structure if there is more than one arguments
    App(CoreTyApp),

    // constructor for introducing a polymorphic placeholder
    //
    // esentially nests another inner CoreTy inside
    //
    // convention is to have all `ForAll` in the outer-most/front layer of a
    // CoreTy expression
    ForAll(CoreTyForAll),
}

impl CoreTy {
    /// wrap `self` with nested `ForAll`s for each type variable in `ty_vars`
    pub(crate) fn wrap_foralls(mut self, ty_vars: &[TyVarName]) -> Self {
        // note: process in reverse order so the leftmost type variable
        // corresponds to the outermost `ForAll`
        for ty_var in ty_vars.iter().rev() {
            self = CoreTy::ForAll(CoreTyForAll {
                ty_var: ty_var.clone(),
                ty_expr: Box::new(self),
            });
        }
        self
    }

    /// return the result type, `TyRet`, of an arrow type application
    /// `((-> TyParam) TyRet)`
    pub(crate) fn get_arrow_codomain(&self) -> &CoreTy {
        match self {
            CoreTy::App(app) => &app.ty_arg,
            _ => unreachable!("expected CoreTyApp, but got {:?}", self),
        }
    }

    /// construct an arrow function type `ty_from -> ty_to`
    pub(crate) fn mk_arrow(ty_from: CoreTy, ty_to: CoreTy) -> Self {
        CoreTy::App(CoreTyApp {
            ty_fun: Box::new(CoreTy::App(CoreTyApp {
                ty_fun: Box::new(CoreTy::TyConstructor(CoreTyCon::Builtin(
                    CoreTyConBuiltin::Arrow,
                ))),
                ty_arg: Box::new(ty_from),
            })),
            ty_arg: Box::new(ty_to),
        })
    }
}

/// substitute `ty_var` with `ty_arg` in `ty_expr`
fn core_ty_subst(ty_expr: &CoreTy, ty_var: &TyVarName, ty_arg: &CoreTy) -> CoreTy {
    use CoreTy::*;

    match ty_expr {
        Var(ty_var_name) => {
            if ty_var_name == ty_var {
                // match and replace
                ty_arg.clone()
            } else {
                ty_expr.clone()
            }
        }
        TyConstructor(_ty_con) => ty_expr.clone(),
        App(ty_app) => {
            let CoreTyApp {
                ty_fun,
                ty_arg: ty_arg_inner,
            } = ty_app;

            let ty_fun_updated = core_ty_subst(&*ty_fun, ty_var, ty_arg);
            let ty_arg_updated = core_ty_subst(&*ty_arg_inner, ty_var, ty_arg);

            App(CoreTyApp {
                ty_fun: Box::new(ty_fun_updated),
                ty_arg: Box::new(ty_arg_updated),
            })
        }
        ForAll(for_all) => {
            let CoreTyForAll {
                ty_var: ty_var_inner,
                ty_expr: ty_expr_inner,
            } = for_all;

            let ty_expr_updated = core_ty_subst(ty_expr_inner, ty_var, ty_arg);

            ForAll(CoreTyForAll {
                ty_var: ty_var_inner.clone(),
                ty_expr: Box::new(ty_expr_updated),
            })
        }
    }
}

/// substitute `ty_arg` for `a` in `ty_expr` of `(ForAll a. ty_expr)`
/// and peel the outermost `ForAll`
fn apply_ty_argument(ty: &CoreTy, ty_arg: &CoreTy) -> CoreTy {
    match ty {
        CoreTy::ForAll(for_all) => {
            let CoreTyForAll { ty_var, ty_expr } = for_all;
            core_ty_subst(ty_expr, ty_var, ty_arg)
        }
        _ => {
            panic!("expect for all when doing type application")
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CoreTyCon {
    Builtin(CoreTyConBuiltin),
    User(CoreTyConUser),
}

impl CoreTyCon {
    pub fn is_boxed(&self) -> bool {
        use CoreTyCon::*;
        match self {
            Builtin(x) => x.is_boxed(),
            User(x) => true,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CoreTyConBuiltin {
    PrimInt64,
    PrimFloat64,
    PrimBytes,
    Arrow,
}

impl CoreTyConBuiltin {
    pub fn is_boxed(&self) -> bool {
        use CoreTyConBuiltin::*;
        match self {
            Arrow => true,
            _ => false,
        }
    }
}

impl<'a> From<&'a TyConBuiltin> for CoreTyConBuiltin {
    fn from(builtin: &'a TyConBuiltin) -> Self {
        use TyConBuiltin::*;
        match builtin {
            PrimInt64 => CoreTyConBuiltin::PrimInt64,
            PrimFloat64 => CoreTyConBuiltin::PrimFloat64,
            PrimBytes => CoreTyConBuiltin::PrimBytes,
            Arrow => CoreTyConBuiltin::Arrow,
        }
    }
}

impl From<TyConBuiltin> for CoreTyConBuiltin {
    fn from(builtin: TyConBuiltin) -> Self {
        (&builtin).into()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CoreTyConUser {
    // type constructor name
    pub name: String,
}

#[derive(Clone, Debug)]
pub(crate) struct CoreTyApp {
    pub ty_fun: Box<CoreTy>,
    pub ty_arg: Box<CoreTy>,
}

/// construct that introduces a parameteric/polymorphic type
///
/// this is basically a schematic type variable (in context of SPJ's literature)
///
/// note: multiple parameteric types are represented in nested form
#[derive(Clone, Debug)]
pub(crate) struct CoreTyForAll {
    // type variable introduced for the parameteric type
    pub ty_var: TyVarName,

    // remaining type expression that may reference the introduced parameteric type
    pub ty_expr: Box<CoreTy>,
}

/// this includes type level application
///
/// convention is to have all type level arguments in front before any value
/// level arguments
#[derive(Clone, Debug)]
pub(crate) struct CoreApp {
    pub callable: Box<CoreExpr>,

    // restricted to have only 1 argument
    //
    // multiple arguments is done via currying
    pub arg: Box<CoreExpr>,

    pub ty: CoreTy,
}

impl CoreApp {
    pub fn ty(&self) -> CoreTy {
        self.ty.clone()
    }
}

/// case construct in core IR introduces explicit variable binder for the result
/// of scrutinee evaluation
#[derive(Clone, Debug)]
pub(crate) struct CoreCase {
    // note: this can be an aribrary expression in general
    pub scrutinee: Box<CoreExpr>,

    // binder to result of evaluating the scrutinee, guaranteed to be a simple
    // variable binder
    pub result: CoreVar,

    pub alts: Vec<CoreCaseAlt>,

    // type of case expression
    pub ty: CoreTy,
}

impl CoreCase {
    pub fn ty(&self) -> CoreTy {
        self.ty.clone()
    }
}

#[derive(Clone, Debug)]
pub(crate) struct CoreLet {
    pub defs: Vec<(CoreVar, CoreExpr)>,

    pub body: Box<CoreExpr>,

    pub ty: CoreTy,
}

impl CoreLet {
    pub fn ty(&self) -> CoreTy {
        self.ty.clone()
    }
}

#[derive(Clone, Debug)]
pub(crate) enum CoreLiteral {
    LitNumericIntegral(CoreLitNumericIntegral),

    LitNumericFloat(CoreLitNumericFloat),

    LitString(CoreLitString),
}

impl CoreLiteral {
    pub fn ty(&self) -> CoreTy {
        use CoreLiteral::*;
        match self {
            LitNumericIntegral(x) => x.ty(),
            LitNumericFloat(x) => x.ty(),
            LitString(x) => x.ty(),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct CoreLitNumericIntegral {
    #[expect(dead_code, reason = "source span metadata for diagnostics")]
    pub loc: Option<Location>,

    pub value: i64,
}

impl CoreLitNumericIntegral {
    fn ty(&self) -> CoreTy {
        CoreTy::TyConstructor(CoreTyCon::Builtin(CoreTyConBuiltin::PrimInt64))
    }
}

#[derive(Clone, Debug)]
pub(crate) struct CoreLitNumericFloat {
    #[expect(dead_code, reason = "source span metadata for diagnostics")]
    pub loc: Option<Location>,

    pub value: f64,
}

impl CoreLitNumericFloat {
    fn ty(&self) -> CoreTy {
        CoreTy::TyConstructor(CoreTyCon::Builtin(CoreTyConBuiltin::PrimFloat64))
    }
}

#[derive(Clone, Debug)]
pub(crate) struct CoreLitString {
    #[expect(dead_code, reason = "source span metadata for diagnostics")]
    pub loc: Option<Location>,

    pub value: String,
}

impl CoreLitString {
    fn ty(&self) -> CoreTy {
        CoreTy::TyConstructor(CoreTyCon::Builtin(CoreTyConBuiltin::PrimBytes))
    }
}

/// this is either a value-level variable or a type-level variable
#[derive(Clone, Debug)]
pub(crate) enum CoreVar {
    ValueVariable(CoreVVar),

    TypeVariable(CoreTyVar),
}

impl CoreVar {
    pub fn ty(&self) -> CoreTy {
        use CoreVar::*;
        match self {
            ValueVariable(x) => x.ty(),
            TypeVariable(x) => x.ty(),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct CoreVVar {
    pub vvar: VVar,

    pub ty: CoreTy,
}

impl CoreVVar {
    fn ty(&self) -> CoreTy {
        self.ty.clone()
    }
}

#[derive(Clone, Debug)]
pub(crate) struct CoreTyVar {
    pub ty_var: TyVarName,

    pub ty: CoreTy,
}

impl CoreTyVar {
    fn ty(&self) -> CoreTy {
        self.ty.clone()
    }
}

#[derive(Clone, Debug)]
pub(crate) struct CoreCaseAlt {
    pub pattern: CoreAltConPattern,

    // positional sensitive binders for `pattern`
    pub binders: Vec<CoreVar>,

    pub expr: CoreExpr,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CoreDataCon {
    pub ty_name: String,
    pub name: String,
}

#[derive(Clone, Debug)]
pub(crate) enum CoreAltConPattern {
    Data(CoreDataCon),
    Literal(CoreLiteral),
    // catch-all (corresponds to wildcard or variable pattern in high level IR)
    Default,
}

/// mechanical translation
pub(crate) fn core_ty_from_ty_expr(ty_expr: &TyExpr) -> CoreTy {
    match ty_expr {
        TyExpr::TyCon(ty_con) => match ty_con {
            TyCon::Builtin(builtin) => CoreTy::TyConstructor(CoreTyCon::Builtin(builtin.into())),
            TyCon::User(name) => {
                CoreTy::TyConstructor(CoreTyCon::User(CoreTyConUser { name: name.clone() }))
            }
        },
        TyExpr::TyVar(ty_var_name) => CoreTy::Var(ty_var_name.clone()),
        TyExpr::TyApp(TyApplication { ty_func, ty_arg }) => CoreTy::App(CoreTyApp {
            ty_fun: Box::new(core_ty_from_ty_expr(&ty_func)),
            ty_arg: Box::new(core_ty_from_ty_expr(&ty_arg)),
        }),
    }
}

/// note: schematic type variables are translated to `ForAll`s and these
/// schematic type variables are wrapped outside by convention
fn core_ty_from_ty_scheme(ty_scheme: &TyScheme) -> CoreTy {
    // note: right associative so process in reverse order
    core_ty_from_ty_expr(&ty_scheme.ty_expr).wrap_foralls(&ty_scheme.ty_vars_schematic)
}

/// wrap type abstractions around a core expression for schematic type variables
fn wrap_type_abstractions(mut core_expr: CoreExpr, schematic_vars: &[TyVarName]) -> CoreExpr {
    for ty_var_name in schematic_vars.iter().rev() {
        let new_ty = CoreTy::ForAll(CoreTyForAll {
            ty_var: ty_var_name.clone(),
            ty_expr: Box::new(core_expr.ty()),
        });
        let type_param = CoreVar::TypeVariable(CoreTyVar {
            ty_var: ty_var_name.clone(),
            ty: CoreTy::Var(ty_var_name.clone()),
        });
        core_expr = CoreExpr::Abstraction(CoreAbstr {
            param: type_param,
            body: Box::new(core_expr),
            ty: new_ty,
        });
    }
    core_expr
}

/// transform from high level IR to the core IR
pub(crate) fn core_typed_top_level_function_group(
    core_ty_con_env: &CoreTyConEnv,
    ns: &mut VVarNameSupply,
    group: &BTreeMap<usize, TypedTopLevelFunction>,
) -> CoreResult<CoreTopLevelBindingGroup> {
    let mut ret = Vec::new();
    for (_id, top_lvl_function) in group.iter() {
        ret.push(core_top_level_binding_from_typed_top_level_function(
            core_ty_con_env,
            ns,
            top_lvl_function,
        )?);
    }
    Ok(CoreTopLevelBindingGroup(ret))
}

/// transform from high level IR to the core IR
///
/// note: take schematic type variables in the type scheme of the binder of
/// the function and construct explicit core IR type parameters
pub(crate) fn core_top_level_binding_from_typed_top_level_function(
    core_ty_con_env: &CoreTyConEnv,
    ns: &mut VVarNameSupply,
    top_lvl_fn: &TypedTopLevelFunction,
) -> CoreResult<CoreTopLevelBinding> {
    let core_expr = core_expr_from_typed_v_expr(core_ty_con_env, ns, &top_lvl_fn.typed_expr)?;

    // introduce type parameter(s) for type abstraction
    let core_expr = wrap_type_abstractions(core_expr, &top_lvl_fn.scheme.ty_vars_schematic);

    // binder may contain schematic type variables,
    // which are translated to `ForAll`s, eg:
    //   ForAll a. ForAll b. a -> b -> i64
    // so we construct explicit type parameters for these `ForAll`s
    let top_level_fn_binder = CoreVar::ValueVariable(CoreVVar {
        vvar: top_lvl_fn.name.clone(),
        ty: core_ty_from_ty_scheme(&top_lvl_fn.scheme),
    });

    Ok(CoreTopLevelBinding {
        var_binder: top_level_fn_binder,
        body: core_expr,
    })
}

/// transform from high level IR to the core IR
pub(crate) fn core_expr_from_typed_v_expr(
    core_ty_con_env: &CoreTyConEnv,
    ns: &mut VVarNameSupply,
    expr: &TypedVExpr,
) -> CoreResult<CoreExpr> {
    use TypedVExpr::*;
    match expr {
        Abstraction(x) => core_expr_from_abstraction(core_ty_con_env, ns, x),
        Application(x) => core_expr_from_application(core_ty_con_env, ns, x),
        Case(x) => core_expr_from_case(core_ty_con_env, ns, x),
        Let(x) => core_expr_from_let(core_ty_con_env, ns, x),
        LitNumeric(x) => core_expr_from_lit_num(core_ty_con_env, x),
        LitString(x) => core_expr_from_lit_string(core_ty_con_env, x),
        Variable(x) => core_expr_from_variable(core_ty_con_env, x),
        Constructor(x) => core_expr_from_constructor(core_ty_con_env, ns, x),
    }
}

/// core lambda abstraction contains 1 parameter; original abstractions with
/// multiple parameters are converted to a nested form
pub(crate) fn core_expr_from_abstraction(
    core_ty_con_env: &CoreTyConEnv,
    ns: &mut VVarNameSupply,
    expr: &TypedVAbstrExpr,
) -> CoreResult<CoreExpr> {
    let TypedVAbstrExpr {
        params,
        body,
        ty: _,
    } = expr;

    let mut ty_abstraction = body.ty().clone();
    let mut core_expr = core_expr_from_typed_v_expr(core_ty_con_env, ns, body)?;
    // note: process in reverse order since the arrow type is right associative
    for param in params.iter().rev() {
        ty_abstraction = mk_ty_arrow(param.ty.clone(), ty_abstraction);
        core_expr = CoreExpr::Abstraction(CoreAbstr {
            param: CoreVar::ValueVariable(CoreVVar {
                vvar: param.binder.clone(),
                ty: core_ty_from_ty_expr(&param.ty),
            }),
            body: Box::new(core_expr),
            ty: core_ty_from_ty_expr(&ty_abstraction),
        });
    }
    Ok(core_expr)
}

/// perform value-level application
///
/// eg:
///
/// a -> b -> c
/// (->) a ((->) b) c)
/// (App (App (->) a) (App (App (->) b) c))
///
/// ```text
///      App
///      /  \
///   App    App
///  /  \    |  \
/// ->   a  App  c
///         / \
///        ->  b
/// ```
///
/// apply a, then the result is `b->c`
/// which corresponds to taking the right subtree of the root
fn apply_value_arguments(
    core_ty_con_env: &CoreTyConEnv,
    ns: &mut VVarNameSupply,
    mut core_expr: CoreExpr,
    args: &[TypedVExpr],
) -> CoreResult<CoreExpr> {
    for arg in args.iter() {
        // [todo]: maybe check type of argument against expected parameter type
        // of the callable
        let core_expr_arg = core_expr_from_typed_v_expr(core_ty_con_env, ns, arg)?;

        // this is the resulting type after the application
        let core_ty_result = core_expr.ty().get_arrow_codomain().clone();

        core_expr = CoreExpr::Application(CoreApp {
            callable: Box::new(core_expr),
            arg: Box::new(core_expr_arg),
            ty: core_ty_result,
        });
    }
    Ok(core_expr)
}

pub(crate) fn core_expr_from_application(
    core_ty_con_env: &CoreTyConEnv,
    ns: &mut VVarNameSupply,
    expr: &TypedVAppExpr,
) -> CoreResult<CoreExpr> {
    let core_expr = core_expr_from_typed_v_expr(core_ty_con_env, ns, &expr.callable)?;
    apply_value_arguments(core_ty_con_env, ns, core_expr, &expr.args)
}

pub(crate) fn core_expr_from_case(
    core_ty_con_env: &CoreTyConEnv,
    ns: &mut VVarNameSupply,
    expr: &TypedVCaseExpr,
) -> CoreResult<CoreExpr> {
    let core_expr_scrutinee = core_expr_from_typed_v_expr(core_ty_con_env, ns, &*expr.arg)?;

    // scrutinee can be arbitrary expression, but we introduce a simple variable
    // binder to the result of the scrutinee evaluation if necessary

    let scrutinee_var = match &core_expr_scrutinee {
        CoreExpr::Variable(v) => v.clone(),
        non_var => {
            let vvar = ns.generate();
            let ty = non_var.ty();
            CoreVar::ValueVariable(CoreVVar { vvar, ty })
        }
    };

    let alts: CoreResult<Vec<CoreCaseAlt>> = expr
        .alts
        .iter()
        .map(|alt| core_case_alt_from_typed_v_case_alt(core_ty_con_env, ns, alt))
        .collect();
    let alts = alts?;

    let core_expr = CoreCase {
        scrutinee: Box::new(core_expr_scrutinee),
        result: scrutinee_var,
        alts,
        ty: core_ty_from_ty_expr(&expr.ty),
    };
    Ok(CoreExpr::Case(core_expr))
}

/// for each let definition, take the schematic type variables in the scheme
/// of the LHS variable binder and construct explicit core IR type parameters
pub(crate) fn core_expr_from_let(
    core_ty_con_env: &CoreTyConEnv,
    ns: &mut VVarNameSupply,
    expr: &TypedVLetExpr,
) -> CoreResult<CoreExpr> {
    let defs: CoreResult<Vec<(CoreVar, CoreExpr)>> = expr
        .defs
        .iter()
        .map(|(lhs, rhs)| match lhs {
            TypedVPattern::Variable {
                binder,
                ty,
                ty_schematic,
            } => {
                // explicitly include generic/parameteric types in type expr
                let ty_expr =
                    core_ty_from_ty_expr(ty).wrap_foralls(&ty_schematic.ty_vars_schematic);

                let lhs_var = CoreVar::ValueVariable(CoreVVar {
                    vvar: binder.clone(),
                    ty: ty_expr,
                });
                let rhs_core_expr = core_expr_from_typed_v_expr(core_ty_con_env, ns, rhs)
                    .map(|expr| wrap_type_abstractions(expr, &ty_schematic.ty_vars_schematic))?;

                Ok((lhs_var, rhs_core_expr))
            }
            _ => {
                unreachable!(
                    "let bindings should be normalized to variables before Core IR conversion"
                );
            }
        })
        .collect();
    let defs = defs?;

    Ok(CoreExpr::Let(CoreLet {
        // defs: Vec<(CoreVar, CoreExpr)>,
        defs,
        body: Box::new(core_expr_from_typed_v_expr(
            core_ty_con_env,
            ns,
            &*expr.body,
        )?),
        ty: core_ty_from_ty_expr(&expr.ty),
    }))
}

pub(crate) fn core_expr_from_lit_num(
    _core_ty_con_env: &CoreTyConEnv,
    expr: &TypedVLitNumeric,
) -> CoreResult<CoreExpr> {
    match &expr.val.value {
        NumericLiteralValue::Int { .. } => Ok(CoreExpr::Literal(CoreLiteral::LitNumericIntegral(
            CoreLitNumericIntegral {
                loc: expr.val.loc.clone(),
                value: expr
                    .val
                    .value
                    .as_i64()
                    .expect("integer literal must have valid value"),
            },
        ))),
        NumericLiteralValue::Float { .. } => Ok(CoreExpr::Literal(CoreLiteral::LitNumericFloat(
            CoreLitNumericFloat {
                loc: expr.val.loc.clone(),
                value: expr
                    .val
                    .value
                    .as_f64()
                    .expect("float literal must have valid value"),
            },
        ))),
    }
}

pub(crate) fn core_expr_from_lit_string(
    _core_ty_con_env: &CoreTyConEnv,
    expr: &TypedVLitString,
) -> CoreResult<CoreExpr> {
    let value = match &expr.val.token {
        ConcreteToken::LiteralString(x) => x.clone(),
        _ => {
            unreachable!();
        }
    };
    Ok(CoreExpr::Literal(CoreLiteral::LitString(CoreLitString {
        loc: expr.val.loc.clone(),
        value,
    })))
}

/// note: a variable at a use site may have specific types applied
/// and we explicitly encode these as type arguments
fn core_expr_from_variable(
    _core_ty_con_env: &CoreTyConEnv,
    expr: &TypedVVariable,
) -> CoreResult<CoreExpr> {
    let TypedVVariable {
        var,
        ty_schematic, // original schematic type of the thing the variable is binded to
        ty_args,      // type arguments that need to be applied
        ..
    } = expr;
    let core_vvar = CoreExpr::Variable(CoreVar::ValueVariable(CoreVVar {
        vvar: var.clone(),
        ty: core_ty_from_ty_scheme(ty_schematic), // this may contain `ForAll`
    }));

    let mut core_expr = core_vvar;

    // if the variable is binded to a polymorphic type, and there are `ty_args`
    // then we perform type-level application using these `ty_args`

    // currying: accumulate updated schematic type as we apply type argument one by one
    let mut ty_schematic_substitued = ty_schematic.clone();
    assert_eq!(ty_args.len(), ty_schematic.ty_vars_schematic.len());
    for (ty_arg, ty_schematic_var) in ty_args.iter().zip(ty_schematic.ty_vars_schematic.iter()) {
        let core_ty_arg = core_ty_from_ty_expr(ty_arg);

        // do a reduction, ty_schematic[ty_arg\ty_schematic_var],
        // eg: beta reduction by type by substituting `ty_arg` for
        // `ty_schematic_var` and return the new `ty_schematic`;
        // this should have one less schematic type variable
        ty_schematic_substitued =
            apply_ty_scheme(ty_schematic_var, ty_arg, &ty_schematic_substitued);

        // result type after applying the current type argument `core_ty_arg` to
        // `core_expr`
        let core_ty = core_ty_from_ty_scheme(&ty_schematic_substitued);

        core_expr = CoreExpr::Application(CoreApp {
            callable: Box::new(core_expr),
            arg: Box::new(CoreExpr::Type(core_ty_arg)),
            ty: core_ty,
        });
    }

    Ok(core_expr)
}

/// transform constructor expression to an application of constructor function
/// with constructor arguments
///
/// note: any record constructor expression has already been desugared to a
/// positional product constructor expression in normalization pass
///
/// core ir constructor definitions only use positional arguments
fn core_expr_from_constructor(
    core_ty_con_env: &CoreTyConEnv,
    ns: &mut VVarNameSupply,
    expr: &TypedVConstructorExpr,
) -> CoreResult<CoreExpr> {
    let TypedVConstructorExpr {
        ty_name,
        constructor_name,
        args,
        ty: _,
        ty_args,
        ..
    } = expr;

    let core_adt_def = core_ty_con_env.get_adt(ty_name)?;

    if let Some(core_constructor_def) = core_adt_def
        .constructors
        .iter()
        .find(|x| x.name == *constructor_name)
    {
        let vvar_binder_to_constructor_function =
            get_vvar_for_adt_constructor_fn(core_adt_def, core_constructor_def);

        let mut core_expr = vvar_binder_to_constructor_function;

        // apply type arguments to binder from left to right
        for ty_arg in ty_args.iter() {
            let core_ty_arg = core_ty_from_ty_expr(ty_arg);

            let ty_callable = core_expr.ty();

            let ty_after_application = apply_ty_argument(&ty_callable, &core_ty_arg);

            core_expr = CoreExpr::Application(CoreApp {
                callable: Box::new(core_expr),
                arg: Box::new(CoreExpr::Type(core_ty_arg)),
                ty: ty_after_application,
            });
        }

        // apply value level arguments
        apply_value_arguments(core_ty_con_env, ns, core_expr, args)
    } else {
        return Err(CoreError::AdtError(format!(
            "constructor {} not found in ADT {}",
            constructor_name, ty_name,
        )));
    }
}

fn core_case_alt_from_typed_v_case_alt(
    core_ty_con_env: &CoreTyConEnv,
    ns: &mut VVarNameSupply,
    expr: &TypedVCaseAlt,
) -> CoreResult<CoreCaseAlt> {
    assert!(
        expr.guard.is_none(),
        "case guards should be desugared before Core IR conversion"
    );
    let body = core_expr_from_typed_v_expr(core_ty_con_env, ns, &expr.body)?;
    core_case_alt_from_pattern_and_body(core_ty_con_env, &expr.pattern, body)
}

fn core_case_alt_from_pattern_and_body(
    _core_ty_con_env: &CoreTyConEnv,
    pattern: &TypedVPattern,
    body: CoreExpr,
) -> CoreResult<CoreCaseAlt> {
    match pattern {
        TypedVPattern::Wild { .. } => Ok(CoreCaseAlt {
            pattern: CoreAltConPattern::Default,
            binders: Vec::new(),
            expr: body,
        }),
        // note: literal patterns in case expressions are desugared by
        // desugar_literal_pattern pass earlier in the pipeline, which are then
        // eliminated by `desugar_case_guard`, thus literal patterns might not
        // reach Core IR, but we handle them here to support literal pattern
        // matching in Core IR in the future if needed
        TypedVPattern::Literal { literal, .. } => {
            let core_lit = match literal {
                VPatternLiteral::Numeric(num) => match &num.value {
                    NumericLiteralValue::Int { .. } => {
                        CoreLiteral::LitNumericIntegral(CoreLitNumericIntegral {
                            loc: num.loc.clone(),
                            value: num
                                .value
                                .as_i64()
                                .expect("integer literal in pattern must have valid value"),
                        })
                    }
                    NumericLiteralValue::Float { .. } => {
                        CoreLiteral::LitNumericFloat(CoreLitNumericFloat {
                            loc: num.loc.clone(),
                            value: num
                                .value
                                .as_f64()
                                .expect("float literal in pattern must have valid value"),
                        })
                    }
                },
                VPatternLiteral::String(s) => {
                    let value = match &s.token {
                        ConcreteToken::LiteralString(x) => x.clone(),
                        _ => unreachable!(),
                    };
                    CoreLiteral::LitString(CoreLitString {
                        loc: s.loc.clone(),
                        value,
                    })
                }
            };
            Ok(CoreCaseAlt {
                pattern: CoreAltConPattern::Literal(core_lit),
                binders: Vec::new(),
                expr: body,
            })
        }
        TypedVPattern::Constructor {
            ty_name,
            constructor,
            args,
            ..
        } => {
            let binders: CoreResult<Vec<CoreVar>> = args
                .iter()
                .map(|arg_pat| match arg_pat {
                    TypedVPattern::Variable { binder, ty, .. } => {
                        Ok(CoreVar::ValueVariable(CoreVVar {
                            vvar: binder.clone(),
                            ty: core_ty_from_ty_expr(ty),
                        }))
                    }
                    _ => unreachable!(
                        "constructor arguments must be normalized to variable binders before Core IR conversion"
                    ),
                })
                .collect();
            let binders = binders?;

            Ok(CoreCaseAlt {
                pattern: CoreAltConPattern::Data(CoreDataCon {
                    ty_name: ty_name.clone(),
                    name: constructor.clone(),
                }),
                binders,
                expr: body,
            })
        }
        TypedVPattern::Variable { .. } => {
            unreachable!(
                "variable patterns in case alt should be normalized by normalize_case_default"
            );
        }
        TypedVPattern::Range { .. } => {
            unreachable!("range patterns should be desugared before Core IR conversion");
        }
        TypedVPattern::Record { .. } => {
            unreachable!("record patterns should be desugared before Core IR conversion");
        }
    }
}

// helper impl. for doc printer trait --->>

impl DocPrinter for CoreTopLevelBinding {
    fn to_doc(&self) -> Box<Doc> {
        let Self { var_binder, body } = self;

        var_binder
            .to_doc()
            .cat_space_lit("=")
            .cat_space(body.to_doc())
    }
}

impl DocPrinter for CoreExpr {
    fn to_doc(&self) -> Box<Doc> {
        use CoreExpr::*;
        match self {
            Abstraction(x) => x.to_doc(),
            Application(x) => x.to_doc(),
            Case(x) => x.to_doc(),
            Let(x) => x.to_doc(),
            Literal(x) => x.to_doc(),
            Variable(x) => x.to_doc(),
            Type(x) => x.to_doc(),
        }
    }
}

impl DocPrinter for CoreAbstr {
    fn to_doc(&self) -> Box<Doc> {
        let Self { param, body, ty: _ } = self;
        Doc::lit("\\")
            .cat_space(param.to_doc())
            .cat_space_lit("->")
            .cat_space(body.to_doc().nest(4))
    }
}

impl DocPrinter for CoreApp {
    fn to_doc(&self) -> Box<Doc> {
        let Self { callable, arg, ty } = self;

        Doc::lit("(")
            .cat(Doc::lit("("))
            .cat(callable.to_doc())
            .cat_space(arg.to_doc())
            .cat(Doc::lit(")"))
            .cat_space_lit("::")
            .cat_space(ty.to_doc())
            .cat_lit(")")
    }
}

impl DocPrinter for CoreCase {
    fn to_doc(&self) -> Box<Doc> {
        let Self {
            scrutinee,
            result,
            alts,
            ty: _,
        } = self;

        let doc = Doc::line_force()
            .cat_lit("case")
            .cat_space(scrutinee.to_doc())
            .cat_space_lit("of")
            .cat_space(result.to_doc());

        let mut doc_alts = Doc::nil();
        for alt in alts.iter() {
            doc_alts = doc_alts.cat_line_force().cat(alt.to_doc());
        }

        doc.cat(doc_alts.nest(4)).cat_line_force()
    }
}

impl DocPrinter for CoreCaseAlt {
    fn to_doc(&self) -> Box<Doc> {
        let Self {
            pattern,
            binders,
            expr,
        } = self;

        let mut doc_pat = pattern.to_doc();
        for binder in binders.iter() {
            doc_pat = doc_pat.cat_space(binder.to_doc());
        }

        doc_pat.cat_space_lit("->").cat_space(expr.to_doc().nest(4))
    }
}

impl DocPrinter for CoreDataCon {
    fn to_doc(&self) -> Box<Doc> {
        Doc::lit(&format!("{}.{}", self.ty_name, self.name))
    }
}

impl DocPrinter for CoreAltConPattern {
    fn to_doc(&self) -> Box<Doc> {
        use CoreAltConPattern::*;
        match self {
            Data(x) => x.to_doc(),
            Literal(x) => x.to_doc(),
            Default => Doc::lit("DEFAULT"),
        }
    }
}

impl DocPrinter for CoreLet {
    fn to_doc(&self) -> Box<Doc> {
        let Self { defs, body, ty: _ } = self;

        let mut doc_defs = Doc::nil();
        for (idx, (var, def)) in defs.iter().enumerate() {
            if idx != 0 {
                doc_defs = doc_defs.cat_line_force();
            }
            doc_defs = doc_defs
                .cat(var.to_doc())
                .cat_space_lit("=")
                .cat_space(def.to_doc());
        }

        let doc = Doc::lit("let")
            .cat_space(doc_defs.nest(4))
            .cat_line_force()
            .cat_lit("in")
            .cat(Doc::line_force().cat(body.to_doc()).nest(4));

        Doc::line_force().cat(doc)
    }
}

impl DocPrinter for CoreLiteral {
    fn to_doc(&self) -> Box<Doc> {
        use CoreLiteral::*;
        match self {
            LitNumericIntegral(x) => x.to_doc(),
            LitNumericFloat(x) => x.to_doc(),
            LitString(x) => x.to_doc(),
        }
    }
}

impl DocPrinter for CoreLitNumericIntegral {
    fn to_doc(&self) -> Box<Doc> {
        Doc::lit(&format!("{}", self.value))
    }
}

impl DocPrinter for CoreLitNumericFloat {
    fn to_doc(&self) -> Box<Doc> {
        Doc::lit(&format!("{}", self.value))
    }
}

impl DocPrinter for CoreLitString {
    fn to_doc(&self) -> Box<Doc> {
        Doc::lit(&format!("\"{}\"", self.value))
    }
}

impl DocPrinter for CoreVar {
    fn to_doc(&self) -> Box<Doc> {
        use CoreVar::*;
        match self {
            ValueVariable(x) => x.to_doc(),
            TypeVariable(x) => x.to_doc(),
        }
    }
}

impl DocPrinter for CoreVVar {
    fn to_doc(&self) -> Box<Doc> {
        let Self { vvar, ty } = self;

        Doc::lit("(")
            .cat(vvar.to_doc())
            .cat_space_lit("::")
            .cat_space(ty.to_doc())
            .cat_lit(")")
    }
}

impl DocPrinter for CoreTyVar {
    fn to_doc(&self) -> Box<Doc> {
        self.ty_var.to_doc()
    }
}

impl DocPrinter for CoreTy {
    fn to_doc(&self) -> Box<Doc> {
        use CoreTy::*;
        match self {
            Var(x) => x.to_doc(),
            TyConstructor(x) => x.to_doc(),
            App(x) => x.to_doc(),
            ForAll(x) => x.to_doc(),
        }
    }
}

impl DocPrinter for CoreTyCon {
    fn to_doc(&self) -> Box<Doc> {
        use CoreTyCon::*;
        match self {
            Builtin(x) => x.to_doc(),
            User(x) => x.to_doc(),
        }
    }
}

impl DocPrinter for CoreTyConBuiltin {
    fn to_doc(&self) -> Box<Doc> {
        use CoreTyConBuiltin::*;
        match self {
            PrimInt64 => Doc::lit("Int64#"),
            PrimFloat64 => Doc::lit("Float64#"),
            PrimBytes => Doc::lit("Bytes#"),
            Arrow => Doc::lit("->"),
        }
    }
}

impl DocPrinter for CoreTyConUser {
    fn to_doc(&self) -> Box<Doc> {
        Doc::lit(&format!("{}", self.name))
    }
}

impl DocPrinter for CoreTyApp {
    fn to_doc(&self) -> Box<Doc> {
        Doc::lit("(")
            .cat(self.ty_fun.to_doc())
            .cat_space(self.ty_arg.to_doc())
            .cat_lit(")")
    }
}

impl DocPrinter for CoreTyForAll {
    fn to_doc(&self) -> Box<Doc> {
        Doc::lit("(")
            .cat_lit("forall")
            .cat_space(self.ty_var.to_doc())
            .cat_lit(".")
            .cat_space(self.ty_expr.to_doc())
            .cat_lit(")")
    }
}

// <<--- helper impl. for doc printer trait
