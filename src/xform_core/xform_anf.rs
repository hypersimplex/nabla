use crate::core::core_ir::*;
use crate::typecheck::v_var_name_supply::VVarNameSupply;

/// normalize the IR such that:
/// - every application argument is simple
///   - introduce let expressions if the original IR is not already in that form
/// - and no `let` appears directly in a `let` RHS, in an application, or in a
///   `case` scrutinee
///   - float out definitions when that happens
///
/// notes:
/// - floating out of a primitive let binding out of RHS of another let should
///   not occur, but is not enforced in this rewrite (currently type checker
///   rejects unboxed let binding)
///
/// - variable binders are already uniquely named so floating out leading `let`s
///   cannot unintended capture/collision of variable
pub(crate) fn rewrite_to_anf(vv_ns: &mut VVarNameSupply, input: &CoreExpr) -> CoreExpr {
    use CoreExpr::*;
    match input {
        Abstraction(x) => Abstraction(CoreAbstr {
            param: x.param.clone(),
            body: Box::new(rewrite_to_anf(vv_ns, &x.body)),
            ty: x.ty.clone(),
        }),
        Application(x) => {
            let CoreApp { callable, arg, ty } = x;

            // ANF normalization to callable and then
            // hoist leading `let`s out of the callable
            let (mut defs, callable_inner) = split_leading_lets(rewrite_to_anf(vv_ns, callable));
            let mut app_rebuilt = CoreApp {
                callable: Box::new(callable_inner),
                arg: Box::new(rewrite_to_anf(vv_ns, arg)), // ANF normalization to arg
                ty: ty.clone(),
            };

            // hoist `let`s out of the argument if it is a chain of `let`s so
            // we get a flat `let` group
            //
            // safety: variable binders are already uniquely named so name
            //         capture/collision does not happen
            let (arg_defs, arg_inner) = split_leading_lets(*app_rebuilt.arg);
            defs.extend(arg_defs);

            app_rebuilt.arg = match is_simple(&arg_inner) {
                true => Box::new(arg_inner),
                _ => {
                    // the argument is not a simple expression, so introduce a
                    // let binding a new simple variable to the argument and use
                    // that simple variable as the argument instead
                    let simple_var_binder = CoreVar::ValueVariable(CoreVVar {
                        vvar: vv_ns.generate(),
                        ty: arg_inner.ty(),
                    });

                    defs.push((simple_var_binder.clone(), arg_inner));

                    Box::new(Variable(simple_var_binder))
                }
            };

            if defs.is_empty() {
                // no new let is required
                return Application(app_rebuilt);
            }

            // introduce a new let with the flattening definition group
            Let(CoreLet {
                defs,
                body: Box::new(Application(app_rebuilt)),
                ty: ty.clone(),
            })
        }
        Case(x) => {
            // apply ANF normalization to scrutinee and hoist leading `let`s
            // out of it
            //
            // safety: variable binders are already uniquely named so floating
            //         out past the case alternatives cannot capture variables
            let (defs, scrutinee_inner) = split_leading_lets(rewrite_to_anf(vv_ns, &x.scrutinee));
            let case_rebuilt = CoreCase {
                scrutinee: Box::new(scrutinee_inner), // new scrutinee
                result: x.result.clone(),
                alts: x
                    .alts
                    .iter()
                    .map(|alt| rewrite_to_anf_alt(vv_ns, alt))
                    .collect(),
                ty: x.ty.clone(),
            };

            if defs.is_empty() {
                // no new `let` requied
                return Case(case_rebuilt);
            }

            // introduce a new `let` to contain hoisted defs
            Let(CoreLet {
                defs,
                body: Box::new(Case(case_rebuilt)),
                ty: x.ty.clone(),
            })
        }
        Let(x) => {
            // enforce that no `let` appears on RHS of another `let`
            //
            // hoist leading `let`s out of each `let` RHS into this (recursive) group
            let mut defs = vec![];
            for (binder, rhs) in &x.defs {
                let (hoisted, inner) = split_leading_lets(rewrite_to_anf(vv_ns, rhs));
                defs.extend(hoisted);

                defs.push((binder.clone(), inner));
            }
            Let(CoreLet {
                defs,
                body: Box::new(rewrite_to_anf(vv_ns, &x.body)),
                ty: x.ty.clone(),
            })
        }
        x @ Literal(_) => x.clone(),
        x @ Variable(_) => x.clone(),
        x @ Type(_) => x.clone(),
    }
}

fn rewrite_to_anf_alt(vv_ns: &mut VVarNameSupply, input: &CoreCaseAlt) -> CoreCaseAlt {
    let CoreCaseAlt {
        pattern,
        binders,
        expr,
    } = input;
    // todo: stop cloning everything
    CoreCaseAlt {
        pattern: pattern.clone(),
        binders: binders.clone(),
        expr: rewrite_to_anf(vv_ns, expr),
    }
}

/// helper function for handling top level binding
pub(crate) fn rewrite_top_level_groups_to_anf(
    vv_ns: &mut VVarNameSupply,
    groups: &mut [CoreTopLevelBindingGroup],
) {
    // transform complex unboxed arg to lifted case expression
    for group in groups.iter_mut() {
        for binding in group.0.iter_mut() {
            binding.body = rewrite_unboxed_arg_scope(vv_ns, &binding.body);
        }
    }

    // transform to ANF
    for group in groups.iter_mut() {
        for binding in group.0.iter_mut() {
            binding.body = rewrite_to_anf(vv_ns, &binding.body);

            // sanity check
            debug_assert!(is_anf(&binding.body), "binding is not in ANF");
        }
    }
}

/// collects unboxed `case` bindings for `input` and wraps them
/// outside-in around the normalized expression (top-level, lambda bodies,
/// case alternatives, and `let` RHSs).
///
/// new case bindings are introduce here
///
/// this acts as the boundary where lifted case expressions cannot float out of
/// this scope, where the scope boundary is one of: lambda abstraction body,
/// case alternative, RHS of a `let` (let is lazy)
///
/// by the end, all collected bindings form the case expressions
///
/// this takes care of the situation where a non-simple argument is eventually
/// evaluated to a unboxed type; this should not be lifted out with `let`;
/// eg, the following is not valid since (my_f a) is an unboxed type:
///     let x ::Int64 = Int64 (my_f a) in Int64 10
///     =>
///     let b :: Int64# = my_f a
///         x :: Int64  = Int64 b
///     in Int64 10
///
///   instead, use a case expression when unboxed non-simple argument (my_f a)
///   is encountered:
///   - case is lifted out of the argument position of application (`Int64` here)
///   - lifting boundary: case should not be lifted out of its surrounding `let` RHS
///     (`x` in this situation) to ensure laziness:
///
///     let x :: Int64 =
///       case (my_f a) of b
///         _ -> Int64 b
///     in Int64 10
///
///   in the situation of an application with multiple non-simple unboxed
///   arguments, use a chain of case expressions, one for each argument, that
///   are lifted out of the application
fn rewrite_unboxed_arg_scope(vv_ns: &mut VVarNameSupply, input: &CoreExpr) -> CoreExpr {
    let mut case_bindings = vec![];
    let core = rewrite_non_simple_unboxed_arg(vv_ns, &mut case_bindings, input);

    // outside-in so leftmost argument evaluates first
    //
    // input gets tranformed to the inside while we lift out case expression(s)
    // 1 per case binding

    case_bindings
        .into_iter()
        .rev()
        .fold(core, |acc, (result_binder, scrutinee)| {
            CoreExpr::Case(CoreCase {
                scrutinee: Box::new(scrutinee),
                result: result_binder,
                // single alt
                alts: vec![CoreCaseAlt {
                    pattern: CoreAltConPattern::Default,
                    binders: vec![],
                    expr: acc.clone(),
                }],
                ty: acc.ty(),
            })
        })
}

/// take care of non-simple unboxed-typed argument by collecting info required
/// for converting to lifted case later on
fn rewrite_non_simple_unboxed_arg(
    vv_ns: &mut VVarNameSupply,

    // this is threaded while walking the IR and stores the case bindings for
    // deferred creation of a chain of case expressions
    //
    // this corresponds to strict evaluation sequence
    case_bindings: &mut Vec<(CoreVar, CoreExpr)>,

    input: &CoreExpr,
) -> CoreExpr {
    use CoreExpr::*;

    match input {
        Abstraction(x) => {
            let CoreAbstr { param, body, ty } = x;
            Abstraction(CoreAbstr {
                param: param.clone(),
                // lifted case expression cannot float past lambda abstraction body
                body: Box::new(rewrite_unboxed_arg_scope(vv_ns, &*body)),
                ty: ty.clone(),
            })
        }
        Application(_) => lift_spine(vv_ns, case_bindings, input),
        Case(x) => {
            // recursion over scrutinee and alternatives

            // we assume that unboxed `let` is not allowed (typechecked),
            // otherwise we would convert it to `case` here

            let CoreCase {
                scrutinee,
                result,
                alts,
                ty,
            } = x;
            Case(CoreCase {
                scrutinee: Box::new(rewrite_non_simple_unboxed_arg(
                    vv_ns,
                    case_bindings,
                    &*scrutinee,
                )),
                result: result.clone(),
                // lifted case expression cannot float past case alternative
                alts: alts
                    .iter()
                    .map(|x| rewrite_non_simple_unboxed_arg_alt(vv_ns, x))
                    .collect(),
                ty: ty.clone(),
            })
        }
        Let(x) => {
            // recursion over defs and body

            let CoreLet { defs, body, ty } = x;

            let new_defs = defs
                .iter()
                .map(|(def_lhs, def_rhs)| {
                    (
                        def_lhs.clone(),
                        // lifted case expression cannot float past RHS of `let`
                        rewrite_unboxed_arg_scope(vv_ns, def_rhs),
                    )
                })
                .collect();

            // restrict lifted case expression cannot float past let body
            let new_body = rewrite_unboxed_arg_scope(vv_ns, body);

            Let(CoreLet {
                defs: new_defs,
                body: Box::new(new_body),
                ty: ty.clone(),
            })
        }
        // termination cases
        orig @ Literal(_) => orig.clone(),
        orig @ Variable(_) => orig.clone(),
        orig @ Type(x) => orig.clone(),
    }
}

fn rewrite_non_simple_unboxed_arg_alt(
    vv_ns: &mut VVarNameSupply,
    input: &CoreCaseAlt,
) -> CoreCaseAlt {
    let CoreCaseAlt {
        pattern,
        binders,
        expr,
    } = input;
    CoreCaseAlt {
        pattern: pattern.clone(),
        binders: binders.clone(),
        expr: rewrite_unboxed_arg_scope(vv_ns, expr),
    }
}

/// visit nested application and collect case bindings
/// while updating the expression to newly generated variable binders
fn lift_spine(
    vv_ns: &mut VVarNameSupply,
    case_bindings: &mut Vec<(CoreVar, CoreExpr)>,
    input: &CoreExpr,
) -> CoreExpr {
    use CoreExpr::*;
    match input {
        Application(x) => {
            let CoreApp { callable, arg, ty } = x;

            // recursion; descend and collect from `callable` first before `arg`
            // so that earlier arguments' bindings get collected first

            let callable_normalized = lift_spine(vv_ns, case_bindings, &*callable);

            let arg_normalized = lift_unboxed_atom(vv_ns, case_bindings, &*arg);

            Application(CoreApp {
                callable: Box::new(callable_normalized),
                arg: Box::new(arg_normalized),
                ty: ty.clone(),
            })
        }
        // terminal case
        head => lift_unboxed_atom(vv_ns, case_bindings, head),
    }
}

fn lift_unboxed_atom(
    vv_ns: &mut VVarNameSupply,
    case_bindings: &mut Vec<(CoreVar, CoreExpr)>,
    head: &CoreExpr,
) -> CoreExpr {
    use CoreExpr::*;
    match head {
        Literal(_) | Variable(_) | Type(_) => head.clone(), // if simple/trivial then it's identity
        non_trivial => match non_trivial.ty() {
            // non-trivial, now test for result type
            CoreTy::TyConstructor(x) if !x.is_boxed() => {
                // non-simple and unboxed type
                //
                // we will rewrite this to a case expression lifted from application

                // recursion
                let case_scrutinee =
                    rewrite_non_simple_unboxed_arg(vv_ns, case_bindings, non_trivial);

                // generate a new variable binder for the result of the case evaluation
                let result_variable_binder = CoreVar::ValueVariable(CoreVVar {
                    vvar: vv_ns.generate(),
                    ty: non_trivial.ty().clone(),
                });

                // defer creating case expression, but collect info here
                case_bindings.push((result_variable_binder.clone(), case_scrutinee));

                // return result of case evaluation
                Variable(result_variable_binder)
            }
            _ => {
                // non-simple and boxed type
                //
                // continue recursion, but with new scope
                rewrite_unboxed_arg_scope(vv_ns, head)
            }
        },
    }
}

// more helper functions --->>

/// checks the ANF invariants:
/// - every application argument is simple, and
/// - no `let` appears directly in a `let` rhs, in an application, or in a
///   `case` scrutinee
fn is_anf(e: &CoreExpr) -> bool {
    match e {
        CoreExpr::Abstraction(x) => is_anf(&x.body),
        CoreExpr::Application(x) => {
            is_simple(&x.arg) && !matches!(*x.callable, CoreExpr::Let(_)) && is_anf(&x.callable)
        }
        CoreExpr::Case(x) => {
            !matches!(*x.scrutinee, CoreExpr::Let(_))
                && is_anf(&x.scrutinee)
                && x.alts.iter().all(|alt| is_anf(&alt.expr))
        }
        CoreExpr::Let(x) => {
            x.defs
                .iter()
                .all(|(_, rhs)| !matches!(rhs, CoreExpr::Let(_)) && is_anf(rhs))
                && is_anf(&x.body)
        }
        CoreExpr::Literal(_) | CoreExpr::Variable(_) | CoreExpr::Type(_) => true,
    }
}

fn is_simple(e: &CoreExpr) -> bool {
    matches!(
        e,
        CoreExpr::Literal(_) | CoreExpr::Variable(_) | CoreExpr::Type(_)
    )
}

/// peel off leading lets: `let D1 in let D2 in e` => (D1 ++ D2, e)
fn split_leading_lets(mut e: CoreExpr) -> (Vec<(CoreVar, CoreExpr)>, CoreExpr) {
    let mut defs = vec![];
    while let CoreExpr::Let(CoreLet { defs: ds, body, .. }) = e {
        defs.extend(ds);
        e = *body;
    }
    (defs, e)
}

// <<--- more helper functions

#[cfg(test)]
mod tests {
    use super::*;

    fn int_ty() -> CoreTy {
        CoreTy::TyConstructor(CoreTyCon::User(
            (CoreTyConUser {
                name: "TestType".to_string(),
            }),
        ))
    }

    fn int_ty_unboxed() -> CoreTy {
        CoreTy::TyConstructor(CoreTyCon::Builtin(CoreTyConBuiltin::PrimInt64))
    }

    fn var(ns: &mut VVarNameSupply) -> CoreVar {
        CoreVar::ValueVariable(CoreVVar {
            vvar: ns.generate(),
            ty: int_ty(),
        })
    }

    fn app(f: CoreExpr, a: CoreExpr) -> CoreExpr {
        CoreExpr::Application(CoreApp {
            callable: Box::new(f),
            arg: Box::new(a),
            ty: int_ty(),
        })
    }

    fn let_(defs: Vec<(CoreVar, CoreExpr)>, body: CoreExpr) -> CoreExpr {
        CoreExpr::Let(CoreLet {
            defs,
            body: Box::new(body),
            ty: int_ty(),
        })
    }

    fn v(x: &CoreVar) -> CoreExpr {
        CoreExpr::Variable(x.clone())
    }

    #[test]
    fn simple_arg_unchanged() {
        let mut ns = VVarNameSupply::new();
        let (f, x) = (var(&mut ns), var(&mut ns));
        let out = rewrite_to_anf(&mut ns, &app(v(&f), v(&x)));
        assert!(matches!(out, CoreExpr::Application(_)));
    }

    #[test]
    fn nested_args_produce_one_flat_group() {
        // f (g (h x))  =>  let v1 = h x; v2 = g v1 in f v2
        let mut ns = VVarNameSupply::new();
        let (f, g, h, x) = (var(&mut ns), var(&mut ns), var(&mut ns), var(&mut ns));
        let e = app(v(&f), app(v(&g), app(v(&h), v(&x))));
        let out = rewrite_to_anf(&mut ns, &e);
        let CoreExpr::Let(l) = &out else {
            panic!("expected let")
        };
        assert_eq!(l.defs.len(), 2);
        assert!(is_anf(&out));
    }

    #[test]
    fn let_ending_in_simple_needs_no_new_binder() {
        // f (let y = g x in y)  =>  let y = g x in f y
        let mut ns = VVarNameSupply::new();
        let (f, g, x, y) = (var(&mut ns), var(&mut ns), var(&mut ns), var(&mut ns));
        let arg = let_(vec![(y.clone(), app(v(&g), v(&x)))], v(&y));
        let out = rewrite_to_anf(&mut ns, &app(v(&f), arg));
        let CoreExpr::Let(l) = &out else {
            panic!("expected let")
        };
        assert_eq!(l.defs.len(), 1);
        assert!(is_anf(&out));
    }

    #[test]
    fn let_rhs_lets_are_hoisted_into_group() {
        // let x = (let y = a in b); z = c in body  =>  one group [y, x, z]
        let mut ns = VVarNameSupply::new();
        let (x, y, z, a, b) = (
            var(&mut ns),
            var(&mut ns),
            var(&mut ns),
            var(&mut ns),
            var(&mut ns),
        );
        let rhs = let_(vec![(y.clone(), v(&a))], v(&b));
        let e = let_(vec![(x.clone(), rhs), (z.clone(), v(&a))], v(&x));
        let out = rewrite_to_anf(&mut ns, &e);
        let CoreExpr::Let(l) = &out else {
            panic!("expected let")
        };
        assert_eq!(l.defs.len(), 3);
        assert!(is_anf(&out));
    }

    #[test]
    fn let_in_callable_is_hoisted() {
        // (let a = x in g a) y  =>  let a = x in (g a) y
        let mut ns = VVarNameSupply::new();
        let (g, a, x, y) = (var(&mut ns), var(&mut ns), var(&mut ns), var(&mut ns));
        let callable = let_(vec![(a.clone(), v(&x))], app(v(&g), v(&a)));
        let out = rewrite_to_anf(&mut ns, &app(callable, v(&y)));
        let CoreExpr::Let(l) = &out else {
            panic!("expected let")
        };
        assert_eq!(l.defs.len(), 1);
        assert!(is_anf(&out));
    }

    #[test]
    fn let_under_lambda_stays_under_lambda() {
        // f (\p -> g (h p))  =>  let v = \p -> (let w = h p in g w) in f v
        let mut ns = VVarNameSupply::new();
        let (f, g, h, p) = (var(&mut ns), var(&mut ns), var(&mut ns), var(&mut ns));
        let lam = CoreExpr::Abstraction(CoreAbstr {
            param: p.clone(),
            body: Box::new(app(v(&g), app(v(&h), v(&p)))),
            ty: int_ty(),
        });
        let out = rewrite_to_anf(&mut ns, &app(v(&f), lam));
        let CoreExpr::Let(l) = &out else {
            panic!("expected let")
        };
        assert_eq!(
            l.defs.len(),
            1,
            "inner let must not be hoisted past the lambda"
        );
        assert!(matches!(l.defs[0].1, CoreExpr::Abstraction(_)));
        assert!(is_anf(&out));
    }

    #[test]
    fn let_in_case_scrutinee_is_hoisted() {
        // case (f (g x)) of r { _ -> r }  =>  let v = g x in case (f v) of r { _ -> r }
        let mut ns = VVarNameSupply::new();
        let (f, g, x, r) = (var(&mut ns), var(&mut ns), var(&mut ns), var(&mut ns));
        let scrutinee = app(v(&f), app(v(&g), v(&x)));
        let e = CoreExpr::Case(CoreCase {
            scrutinee: Box::new(scrutinee),
            result: r.clone(),
            alts: vec![CoreCaseAlt {
                pattern: CoreAltConPattern::Default,
                binders: vec![],
                expr: v(&r),
            }],
            ty: int_ty(),
        });
        let out = rewrite_to_anf(&mut ns, &e);
        let CoreExpr::Let(l) = &out else {
            panic!("expected let")
        };
        assert_eq!(l.defs.len(), 1);
        assert!(matches!(*l.body, CoreExpr::Case(_)));
        assert!(is_anf(&out));
    }

    #[test]
    fn let_in_case_alt_stays_in_alt() {
        // case x of r { _ -> f (g r) }  =>  case x of r { _ -> let v = g r in f v }
        let mut ns = VVarNameSupply::new();
        let (f, g, x, r) = (var(&mut ns), var(&mut ns), var(&mut ns), var(&mut ns));
        let e = CoreExpr::Case(CoreCase {
            scrutinee: Box::new(v(&x)),
            result: r.clone(),
            alts: vec![CoreCaseAlt {
                pattern: CoreAltConPattern::Default,
                binders: vec![],
                expr: app(v(&f), app(v(&g), v(&r))),
            }],
            ty: int_ty(),
        });
        let out = rewrite_to_anf(&mut ns, &e);
        let CoreExpr::Case(c) = &out else {
            panic!("expected case without outer let")
        };
        assert!(matches!(c.alts[0].expr, CoreExpr::Let(_)));
        assert!(is_anf(&out));
    }
}
