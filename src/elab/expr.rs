//! Expressions: bidirectional checking and inference.

use super::*;
use crate::syntax::ast::{Constraint, Expr, ExprKind, Ident, Stmt};
use crate::syntax::token::Op;

/// The body of a match arm: an expression, or the rest of a block (for `let` patterns).
#[derive(Clone, Copy)]
pub enum ArmBody<'a> {
    Expr(&'a Expr),
    Rest(&'a [Stmt], &'a Expr),
}

fn mk(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

impl Elab {
    // ── entry points ────────────────────────────────────────────────────────

    pub fn check_block(&mut self, cx: &mut Cx, b: &ast::Block, expected: &Val, tail: bool) -> Tm {
        self.block_from(cx, &b.stmts, &b.result, expected, tail)
    }

    pub fn arm_body(&mut self, cx: &mut Cx, body: ArmBody, expected: &Val, tail: bool) -> Tm {
        match body {
            ArmBody::Expr(e) => self.check(cx, e, expected, tail),
            ArmBody::Rest(stmts, result) => self.block_from(cx, stmts, result, expected, tail),
        }
    }

    /// Insert implicit applications until the type is not an implicit Π.
    pub fn insert(&mut self, cx: &Cx, mut t: Tm, mut ty: Val) -> (Tm, Val) {
        // A use of a definition in compiled code: its implicit arguments
        // are checked against #614 (b) once the module's bodies are done.
        let inst = match (self.pending_inst.take(), &t) {
            (Some((d, span)), Tm::Def(d2)) if d == *d2 && self.in_spec == 0 && self.in_proof == 0 => Some((d, span)),
            _ => None,
        };
        let mut args = Vec::new();
        loop {
            match self.force(&ty) {
                Val::Pi(x, m, Icit::Impl, dom, c, _) => {
                    let mt = self.fresh_meta(cx);
                    self.name_meta(cx, &mt, &x, &dom, &t);
                    let mv = self.eval(cx, &mt);
                    // A dictionary (#615): found once its type is known.
                    let span = self.name_span;
                    let head = match t.head() {
                        Tm::Def(d) => Some(self.named_def(*d)),
                        Tm::Con(c) => Some(self.named_con(*c)),
                        _ => None,
                    };
                    self.want_marks(cx, &mv, &dom, span, head.map(|h| text!("`{}` of `{h}`", local_named(&x))));
                    let asked = self.inst_reqs.len();
                    self.note_dict(cx, &mv, &dom, span);
                    // A type's header's (#385).
                    let of_type = match t.head() {
                        Tm::TyCon(tid) => Some(*tid),
                        Tm::Con(c) => Some(self.g.cons[c.0 as usize].ty),
                        _ => None,
                    };
                    // What it is asked for (§9.8).
                    if let (true, Tm::Def(d)) = (self.inst_reqs.len() > asked, t.head()) {
                        self.inst_reqs[asked].used_by = Some(*d);
                    }
                    if let (true, Some(tid)) = (self.inst_reqs.len() > asked, of_type) {
                        if self.g.tys[tid.0 as usize].dicts > 0 {
                            self.inst_reqs[asked].of_type = Some(tid);
                            let r = self.inst_reqs[asked].clone();
                            if let Some(rs) = &mut self.type_dict_reqs {
                                rs.push(r);
                            }
                        }
                    }
                    args.push(mv.clone());
                    t = Tm::App(Rc::new(t), Rc::new(mt), Icit::Impl, m, crate::core::Pos::new(span));
                    ty = apply_closure(&self.g, &c, mv);
                }
                _ => {
                    if let Some((callee, span)) = inst {
                        let mut at = None;
                        if !args.is_empty() {
                            at = Some(self.insts.len());
                            self.insts.push(Inst { caller: self.cur_fn, callee, args, lvl: cx.lvl(), names: cx.names(), described: cx.described.to_vec(), span });
                        }
                        let used = self.note_type_args(cx, callee, &t, span);
                        self.app_use = Some((callee, span, at, used));
                    }
                    return (t, ty);
                }
            }
        }
    }

    /// `e`, an item of a tuple or a list (or an operand of `::`), checked
    /// against the type expected of it: a loss of `own` there is the
    /// whole's (`OnceLift`).
    fn check_part(&mut self, cx: &mut Cx, e: &Expr, expected: &Val) -> Tm {
        let saved = self.once_part.replace(e.span);
        let t = self.check(cx, e, expected, false);
        self.once_part = saved;
        t
    }

    pub fn check(&mut self, cx: &mut Cx, e: &Expr, expected: &Val, tail: bool) -> Tm {
        if self.wrong_class_type(e) {
            return Tm::Error;
        }
        // `f x $ y` is `f x y`, checked as the application is.
        if let ExprKind::Binary(Op::Dollar, l, r) = &e.kind {
            let app = mk(ExprKind::App(l.clone(), r.clone()), e.span);
            return self.check(cx, &app, expected, tail);
        }
        // A copied default's reference to a class's function (#338).
        if let ExprKind::Var(n) = &e.kind {
            if let Some(r) = self.default_ref(n) {
                return self.check(cx, &r, expected, tail);
            }
        }
        let covered = std::mem::take(&mut self.alias_covered);
        // A name of the signature whose type isn't written takes the types
        // it is used at, and what they ask of it, or of arithmetic on it, is
        // asked of the signature's uses (§9.3): not here. An operand is
        // asked nothing.
        let operand = std::mem::take(&mut self.operand);
        let name = if operand { None } else { self.untyped_name(cx, e) };
        let noted = name.is_some() || !operand && self.untyped_arithmetic(cx, e);
        let at = expected;
        let settled = match name {
            Some(l) => self.settle_name(cx, l, expected, e.span),
            None => (noted && self.refinement_at(cx, expected).is_some()).then(|| self.base(expected)),
        };
        let expected = settled.as_ref().unwrap_or(expected);
        // Where the body ends: an `if`, a `match` or a block ends where its
        // parts do.
        let end = tail && !matches!(e.kind, ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Block(..));
        // A value the function returns: its postconditions must hold of it (§7.1).
        let returned = end && self.tail_owes.is_some();
        // An `if`, `match` or block passes the expected type to each branch,
        // which meets any refinement in it; where refinements are not imposed
        // (an operator's operand, #554), the branches get the type without them.
        let compound = matches!(e.kind, ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Block(..));
        self.check_covered = covered;
        let t = if covered && compound {
            let bare = self.force(expected);
            self.check_inner(cx, e, &bare, tail)
        } else {
            self.check_inner(cx, e, expected, tail)
        };
        let inferred = self.last_inferred.take();
        self.last_checked = inferred.clone();
        if noted && !matches!(t, Tm::Error) && self.note_name_use(cx, &t, if name.is_some() { expected } else { at }, e.span, covered) {
            return t;
        }
        // A value checked against a refinement alias must satisfy it (#554),
        // unless the call it is passed to, or the function returning it,
        // already checks that alias, or its branches did.
        // A class's type with a base type (#360): only its own values.
        // A branch whose type is the branches' join (§7.5) is compared with
        // nothing.
        let branch = self.join_of(expected).is_some();
        if !covered && !compound && !branch && !matches!(t, Tm::Error) {
            // A returned value's postconditions have the refinement its type
            // is written with (`r~Small`), not one it computes to, a type
            // equation in scope gives it or a class's type does.
            let promised = |d: DefId| {
                let of = |p: &Pred| matches!(p.alias, Some((_, a)) if a == d);
                matches!(&self.tail_owes, Some(pt) if pt.posts.iter().any(of) || pt.invariants.iter().any(|i| i.preds.iter().any(|(p, _)| of(p))))
            };
            if returned && self.refined_alias(expected).is_some_and(|(d, _)| promised(d)) {
                self.check_based(cx, expected, inferred.as_ref(), e.span);
            } else {
                self.check_top(cx, expected, inferred.as_ref(), inferred.as_ref(), &t, e.span);
            }
        }
        if returned && !matches!(t, Tm::Error) {
            let v = self.eval(cx, &t);
            self.oblige_posts_typed(cx, v, e.span, inferred.as_ref());
        }
        t
    }

    fn check_inner(&mut self, cx: &mut Cx, e: &Expr, expected: &Val, tail: bool) -> Tm {
        let covered = std::mem::take(&mut self.check_covered);
        if matches!(&e.kind, ExprKind::Var(n) if Self::is_cursor(n)) {
            self.note_cursor(cx, Some(expected));
            return Tm::Error;
        }
        let exp = self.force(expected);
        // An instance's dictionary's field for a clause on one of its
        // class's types (#176): found as an implicit argument is.
        if matches!(&e.kind, ExprKind::Var(n) if n == super::classes::FIND_DICT || n == super::classes::FIND_TAKEN_DICT) {
            let mt = self.fresh_meta(cx);
            let mv = self.eval(cx, &mt);
            let before = self.inst_reqs.len();
            self.note_dict(cx, &mv, &exp, e.span);
            if let Some(r) = self.inst_reqs.get_mut(before) {
                r.delayed = true;
                r.taken = matches!(&e.kind, ExprKind::Var(n) if n == super::classes::FIND_TAKEN_DICT);
            }
            return mt;
        }
        // A name where a type is expected is the type, not a record's
        // constructor of the same name (`String`, #170), applied too
        // (`Box b`): no constructor builds a type. So is one where a type
        // constructor is (`Box` for `f~ghost (Type -> Type)`), and one
        // through its module's qualifier (`shapes.Point`).
        if !cx.type_pos
            && {
                let mut h = e;
                while let ExprKind::App(f, _) = &h.kind {
                    h = f;
                }
                self.type_named(h, Some(cx)).is_some()
            }
            && (matches!(exp, Val::Univ(_)) || matches!(exp, Val::Pi(..)) && crate::core::is_type_former(&quote(&self.g, cx.lvl(), &exp)))
        {
            cx.type_pos = true;
            self.check_covered = covered;
            let t = self.check_inner(cx, e, expected, tail);
            cx.type_pos = false;
            return t;
        }
        // An implicit Π expected and a non-lambda given: insert an implicit lambda.
        if let Val::Pi(x, m, Icit::Impl, a, c, _) = &exp {
            let v = Val::var(cx.lvl());
            // A type variable of the value's own: each call passes its
            // descriptor (§9.11).
            let described = crate::core::is_type_former(&quote(&self.g, cx.lvl(), a));
            cx.bind(x, (**a).clone(), *m);
            if described {
                cx.described.push(cx.lvl() - 1);
            }
            let body_ty = apply_closure(&self.g, c, v);
            self.poly_use = matches!(e.kind, ExprKind::Var(_) | ExprKind::Con(_) | ExprKind::Field(..));
            let t = self.check(cx, e, &body_ty, tail);
            self.poly_use = false;
            cx.pop();
            return Tm::Lam(x.clone(), *m, Icit::Impl, Rc::new(t));
        }
        // A tuple expected: its parts, as many as written (§9.5).
        let tuple_tys = match &e.kind {
            ExprKind::Tuple(items) => crate::core::tuple_ty_split(&self.g, &exp, items.len()),
            _ => None,
        };
        match (&e.kind, &exp) {
            // A branch whose type is inferred: its lambda's type is too,
            // below, from what it holds (§8.4).
            (ExprKind::Lambda(pats, body), Val::Pi(_, m, Icit::Expl, a, c, once)) if self.join_of(expected).is_none() => {
                let (m, a, c, once) = (*m, (**a).clone(), c.clone(), *once);
                self.lambda_against(cx, e.span, pats, ArmBody::Expr(body), (m, &a, &c, once), &exp, tail)
            }
            // `if c then a else b` is `match c` with `True -> a` and
            // `False -> b` (§9.2), its condition checked to be a `Bool`
            // first, so that an error says so.
            (ExprKind::If(c, t, f), _) => {
                let b = self.bool_ty();
                let ct = self.check(cx, c, &b, false);
                let arms = vec![
                    (pattern::bool_pattern(true, t.span), None, ArmBody::Expr(t)),
                    (pattern::bool_pattern(false, f.span), None, ArmBody::Expr(f)),
                ];
                let through = self.once_through.len();
                self.once_through.extend([(t.span, e.span), (f.span, e.span)]);
                let scrut = pattern::Scrut::If { cond: ct, span: c.span, then: t.span };
                let tm = self.elab_match(cx, scrut, arms, Some(expected), tail, e.span).0;
                self.once_through.truncate(through);
                tm
            }
            (ExprKind::Match(s, arms), _) => {
                let arms_in = arms.iter().map(|a| (a.pat.clone(), a.guard.as_ref(), ArmBody::Expr(&a.body))).collect();
                let through = self.once_through.len();
                self.once_through.extend(arms.iter().map(|a| (a.body.span, e.span)));
                let t = self.elab_match(cx, pattern::Scrut::Expr(s), arms_in, Some(expected), tail, e.span).0;
                self.once_through.truncate(through);
                t
            }
            (ExprKind::Block(b), _) => {
                let through = self.once_through.len();
                self.once_through.push((b.result.span, e.span));
                let t = self.check_block(cx, b, expected, tail);
                self.once_through.truncate(through);
                t
            }
            (ExprKind::Do(b), _) => self.check_do(cx, b, expected, e.span, tail),
            (ExprKind::Lit(ast::Lit::Int(s)), Val::TyCon(id, _))
                if Some(*id) == self.g.well_known.int =>
            {
                Tm::Lit(Lit::int(self.number(s)))
            }
            (ExprKind::Lit(ast::Lit::Int(_)), Val::TyCon(..) | Val::Pi(..)) => {
                let shown = self.show_written(cx, expected);
                self.err(
                    Diagnostic::error("E0201", text!("type mismatch: expected `{shown}`, found a number"), e.span)
                        .with_label(text!("this is a number, not a `{shown}`")),
                );
                self.help_proof(cx, e, expected, None);
                Tm::Error
            }
            // `+ - *` of a type with an instance of the operator's class (M24).
            (ExprKind::Binary(op @ (Op::Add | Op::Sub | Op::Mul), l, r), Val::TyCon(..))
                if Self::class_op(*op).is_some_and(|(c, m, _, _)| self.operator_method(cx, c, m, &exp).is_some()) =>
            {
                let lt = self.check(cx, l, expected, false);
                match self.class_operator(cx, *op, lt, expected, r, e.span) {
                    Ok((t, ty)) => {
                        self.last_inferred = Some(ty);
                        t
                    }
                    Err(_) => Tm::Error,
                }
            }
            (ExprKind::Binary(op, l, r), Val::TyCon(..))
                if matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem | Op::Concat) =>
            {
                // The result has the operands' type, so check both against it
                // (as written: a mismatch names `Small`, not `Nat`).
                let (lt, lown) = self.check_operand(cx, l, expected);
                let (rt, rown) = self.check_operand(cx, r, expected);
                self.operand_types = Some((lown.unwrap_or_else(|| expected.clone()), rown.unwrap_or_else(|| expected.clone())));
                self.finish_arith(cx, *op, lt, rt, expected.clone(), (l, r), e.span).0
            }
            // A branch of an `if` or `match` whose type is inferred, built of
            // parts: each part is a join of its own, whose earlier branches
            // gave it the earlier branches' part, so that no branch's part
            // decides a later one's (§7.5), `own` included (§8.4).
            (ExprKind::Tuple(items), _) if tuple_tys.is_some() && self.join_of(expected).is_some() => {
                let tys = tuple_tys.unwrap_or_default();
                let facts = cx.facts.len();
                let mut ts = Vec::new();
                let mut parts = Vec::new();
                for (it, ty) in items.iter().zip(tys.iter()) {
                    let (p, m) = self.join_placeholder(cx, Some(ty));
                    ts.push(self.check(cx, it, &p, false));
                    parts.push(self.joined_type(cx, facts, m, &p));
                }
                let quoted = parts.iter().map(|t| quote(&self.g, cx.lvl(), t)).collect();
                let t = crate::core::tuple_tm(&self.g, quoted, ts);
                let ty = crate::core::tuple_ty(&self.g, parts);
                self.branch_of_parts(cx, expected, t, ty, e.span)
            }
            (ExprKind::List(items), Val::TyCon(id, args)) if Some(*id) == self.g.well_known.list && self.join_of(expected).is_some() => {
                // The elements are branches of their own join, as in a list
                // whose type is inferred.
                // An empty list's elements may be of any type: it says
                // nothing of the join's, which the other values decide.
                let (ts, elem) = if items.is_empty() {
                    (Vec::new(), self.fresh_meta_val(cx))
                } else {
                    let facts = cx.facts.len();
                    let (p, m) = self.join_placeholder(cx, Some(&args[0]));
                    let ts = items.iter().map(|it| self.check(cx, it, &p, false)).collect();
                    (ts, self.joined_type(cx, facts, m, &p))
                };
                let t = self.list_tm(cx, &elem, ts);
                let ty = self.ty_val(self.g.well_known.list, vec![elem]);
                self.branch_of_parts(cx, expected, t, ty, e.span)
            }
            (ExprKind::Binary(Op::Cons, l, r), Val::TyCon(id, args)) if Some(*id) == self.g.well_known.list && self.join_of(expected).is_some() => {
                // `x :: xs` holds what `[x]` and `xs` do: their join.
                let facts = cx.facts.len();
                let (p, m) = self.join_placeholder(cx, Some(&args[0]));
                let lt = self.check(cx, l, &p, false);
                let elem = self.joined_type(cx, facts, m, &p);
                let (q, n) = self.join_placeholder(cx, Some(&exp));
                let rt = self.check(cx, r, &q, false);
                let rest = self.joined_type(cx, facts, n, &q);
                let one = self.ty_val(self.g.well_known.list, vec![elem]);
                let ty = self.join_types(cx, &one, &rest);
                let elem = match self.force(&ty) {
                    Val::TyCon(_, xs) if xs.len() == 1 => xs[0].clone(),
                    _ => args[0].clone(),
                };
                let et = quote(&self.g, cx.lvl(), &elem);
                let t = match self.g.well_known.cons {
                    Some(c) => Tm::ConApp(c, vec![et, lt, rt]),
                    None => Tm::Error,
                };
                self.branch_of_parts(cx, expected, t, ty, e.span)
            }
            (ExprKind::Binary(Op::Cons, l, r), Val::TyCon(id, args)) if Some(*id) == self.g.well_known.list => {
                // Checked, so that the element type is the expected one (#554).
                let elem = args[0].clone();
                let start = self.once_lifted.len();
                let mut ts = self.check_parts(cx, &[&**l, &**r], &[elem.clone(), exp.clone()]).into_iter();
                let (lt, rt) = (ts.next().unwrap_or(Tm::Error), ts.next().unwrap_or(Tm::Error));
                let et = quote(&self.g, cx.lvl(), &elem);
                let t = match self.g.well_known.cons {
                    Some(c) => Tm::ConApp(c, vec![et, lt, rt]),
                    None => Tm::Error,
                };
                let parts = self.once_lifted.split_off(start);
                if !parts.is_empty() {
                    let head = self.or_once_all(cx, &elem, parts.iter().filter(|p| p.span == l.span).map(|p| p.given.clone()));
                    let rest = parts.iter().filter(|p| p.span == r.span).map(|p| p.given.clone());
                    let given = self.or_once_all(cx, &Val::TyCon(*id, Rc::from(vec![head])), rest);
                    self.once_holder(cx, expected, &given, &t, e.span, tail, parts);
                }
                t
            }
            (ExprKind::List(items), Val::TyCon(id, args)) if Some(*id) == self.g.well_known.list => {
                let elem = args[0].clone();
                let start = self.once_lifted.len();
                let parts: Vec<&Expr> = items.iter().collect();
                let ts = self.check_parts(cx, &parts, &vec![elem.clone(); items.len()]);
                let t = self.list_tm(cx, &elem, ts);
                let parts = self.once_lifted.split_off(start);
                if !parts.is_empty() {
                    let given = Val::TyCon(*id, Rc::from(vec![self.or_once_all(cx, &elem, parts.iter().map(|p| p.given.clone()))]));
                    self.once_holder(cx, expected, &given, &t, e.span, tail, parts);
                }
                t
            }
            (ExprKind::Tuple(items), _) if tuple_tys.is_some() => {
                let tys = tuple_tys.unwrap_or_default();
                let start = self.once_lifted.len();
                let parts: Vec<&Expr> = items.iter().collect();
                let ts = self.check_parts(cx, &parts, &tys);
                let quoted = tys.iter().map(|t| quote(&self.g, cx.lvl(), t)).collect();
                let t = crate::core::tuple_tm(&self.g, quoted, ts);
                let parts = self.once_lifted.split_off(start);
                if !parts.is_empty() {
                    let given = crate::core::tuple_ty(
                        &self.g,
                        items.iter().zip(tys.iter()).map(|(it, ty)| self.or_once_all(cx, ty, parts.iter().filter(|p| p.span == it.span).map(|p| p.given.clone()))).collect(),
                    );
                    self.once_holder(cx, expected, &given, &t, e.span, tail, parts);
                }
                t
            }
            (ExprKind::Tuple(items), Val::Univ(_)) => {
                let parts = items.iter().map(|it| self.elab_type(cx, it)).collect();
                crate::core::tuple_ty_tm(&self.g, parts)
            }
            (ExprKind::Unit, Val::Univ(_)) => crate::core::unit_ty_tm(&self.g),
            (ExprKind::Template(..), _) => self.elab_template(cx, e, Some(expected)).0,
            _ => {
                // A dictionary (#615): its class's type constructor (M25) comes
                // from the instance's head before its functions are checked.
                let dict = {
                    let mut h = e;
                    while let ExprKind::App(f, _) = &h.kind {
                        h = f;
                    }
                    matches!(&h.kind, ExprKind::Con(n) if n.starts_with("$mk#")) && !std::ptr::eq(h, e)
                };
                // A function type whose parameter is refined in place (`(x~a ->
                // b, contains xs x)`), with the parameter's base type: the
                // value's own types (a `let`-bound lambda's parameter, a
                // partial application's) are solved to it, so the value
                // doesn't take on the precondition; the refinements are
                // compared below.
                let unrefined = match self.force(expected) {
                    Val::Pi(x, m, i, dom, c, o) if self.is_direct_alias(&dom) && self.refined_alias(&dom).is_some_and(|(d, _)| is_anon_alias(&self.g, d)) => {
                        unfold(&self.g, &dom).map(|base| Val::Pi(x, m, i, Rc::new(base), c, o))
                    }
                    _ => None,
                };
                // A call's result type is solved with the expected type
                // before its arguments are checked (`presolve_result`), unless
                // the expected type is itself still unknown.
                // Nor a branch's whose type is the branches' join (§7.5): an
                // earlier branch's type doesn't decide a later one's.
                let join = self.join_of(expected);
                if matches!(e.kind, ExprKind::App(..)) && (dict || join.is_none() && !matches!(self.force(expected), Val::Neutral(Head::Meta(_), _))) {
                    self.app_expected = Some(unrefined.clone().unwrap_or_else(|| expected.clone()));
                }
                // A branch that is a computation of a given monad: the
                // monad is solved first, what it gives is the branch's own.
                if let Some(mo) = join.and_then(|m| self.join_monads.get(&m).cloned()).filter(|_| matches!(e.kind, ExprKind::App(..))) {
                    self.app_expected = Some(self.computation_of(cx, mo));
                }
                // A lambda as a branch of an `if` or `match` whose type is
                // inferred: its type says, at each arrow, whether it holds
                // what must be used exactly once (§8.4); its parameters'
                // types are the earlier branches'. Where an error is
                // expected, they are unknown because of it, so none of
                // their uses is reported (§12).
                if matches!(e.kind, ExprKind::Lambda(..)) && (join.is_some() || matches!(exp, Val::Error)) {
                    self.lam_doms = Some(exp.clone());
                }
                self.value_expected = matches!(exp, Val::Pi(_, _, Icit::Expl, ..)).then(|| exp.clone());
                let (t, ty) = self.infer(cx, e);
                self.lam_doms = None;
                self.app_expected = None;
                self.value_expected = None;
                // A call with `own` under a type parameter the type
                // expected here decided (`lift_call`).
                let lifted = self.once_call.take().filter(|(s, ..)| *s == e.span);
                // A value whose type isn't known yet (a number literal bound
                // by `let`), where a refinement alias isn't imposed on it (an
                // operator's operand) or is checked by the call it is passed
                // to: it takes on the alias only if the numbers it stands for
                // are its values, else the alias's base (§7.1).
                if let (true, Val::Neutral(Head::Meta(m), _)) = (covered, self.force(&ty)) {
                    if self.refinement_at(cx, expected).is_some_and(|(alias, args)| !self.numbers_satisfy(m, alias, &args)) {
                        let base = self.base(expected);
                        let _ = unify(&self.g, cx.lvl(), &ty, &base);
                    }
                }
                // A branch of an `if` or `match` whose type is inferred: the
                // branches share their type without its refinements, which
                // their join decides (§7.5).
                let shared = if join.is_some() { self.join_skeleton(&ty) } else { ty.clone() };
                if let Some(u) = &unrefined {
                    let _ = unify(&self.g, cx.lvl(), u, &shared);
                }
                // An instance's function in its dictionary may take `own` a
                // function the class's takes without it (§9.8).
                let shared = match self.refined_in_dict(t.head()) {
                    true => self.own_params_as_class(cx, expected, &shared).unwrap_or(shared),
                    false => shared,
                };
                if !self.unify_at(cx, expected, &shared, e.span, "this expression") {
                    self.help_string_as_bytes(cx, e, expected, &shared);
                    self.help_proof(cx, e, expected, Some(&shared));
                    return Tm::Error;
                }
                // A function used exactly once, where one that may be called
                // any number of times is expected (§8.4).
                let (given, args) = match lifted {
                    Some((_, given, args)) => (given, Some(args)),
                    None => (ty.clone(), None),
                };
                if self.once_lost(cx.lvl(), &given, expected) && !self.join_once(cx, expected, &given) && !(tail && self.held_by_caller(cx.lvl(), &given, expected)) {
                    match &mut self.own_later {
                        // Decided once the instance is known.
                        Some((s, skipped)) if s.start <= e.span.start && e.span.end <= s.end && skipped.is_none() => *skipped = Some((expected.clone(), given.clone(), t.clone(), e.span, tail)),
                        _ => self.once_into_many(cx, expected, &given, &t, e.span, tail),
                    }
                } else if let Some(args) = args {
                    self.once_unlifted(args);
                }
                // Refinements inside the types are compared (#554).
                // An instance's function with a signature of its own, in its
                // dictionary, is checked to refine the class's by the prover
                // (#225, E0371).
                if self.refined_in_dict(t.head()) {
                    if let Some(m) = join {
                        self.joins.entry(m).or_default().push(super::join::JoinBranch { ty: ty.clone(), cx: cx.clone(), tm: t.clone(), span: e.span });
                    }
                    self.last_inferred = Some(ty);
                    return t;
                }
                // A class's function as a value: at a known instance whose
                // function has a signature of its own, it has that
                // signature (#252), compared with the type expected here.
                // Through a refinement alias, that comparison is the check
                // that it gives the alias's values.
                let ty = match self.class_use(cx, &t) {
                    Some((m, f, term, false)) => {
                        if !self.inst_reqs.is_empty() {
                            self.solve_instances(false);
                            self.retry_waiting(false);
                        }
                        match self.instance_value(cx, &term) {
                            Some((direct, dty)) => {
                                self.class_value_uses.push((m, f, e.span, true));
                                self.spec_fn_type(cx, &direct, dty)
                            }
                            None => ty,
                        }
                    }
                    _ => ty,
                };
                // A branch's type is one of those the join is of: by itself,
                // compared with nothing.
                if let Some(m) = join {
                    self.joins.entry(m).or_default().push(super::join::JoinBranch { ty: ty.clone(), cx: cx.clone(), tm: t.clone(), span: e.span });
                    self.last_inferred = Some(ty);
                    return t;
                }
                // One with a class's type at an instance not found yet waits
                // for it (`Seq.Elem` of `Seq.uncons xs`, #190).
                if let Some(g) = self.refined_mismatch(cx, expected, &ty, e.span) {
                    self.report_gained(cx, expected, &ty, &g, e.span, "this expression");
                    return Tm::Error;
                }
                self.last_inferred = Some(ty);
                t
            }
        }
    }

    pub fn infer(&mut self, cx: &mut Cx, e: &Expr) -> (Tm, Val) {
        if self.wrong_class_type(e) {
            return (Tm::Error, Val::Error);
        }
        if let ExprKind::Var(n) = &e.kind {
            if let Some(r) = self.default_ref(n) {
                return self.infer(cx, &r);
            }
        }
        // Only a name is an application's head: an expression around one
        // (`(if c then f else g) x`) uses it as a value.
        let named = matches!(e.kind, ExprKind::Var(_) | ExprKind::Con(_) | ExprKind::Field(..));
        let poly = std::mem::take(&mut self.poly_use);
        self.value_expected.take_if(|_| !named && !matches!(e.kind, ExprKind::App(..)));
        let head = std::mem::take(&mut self.in_app_head);
        self.in_app_head = head && named;
        let (t, mut ty) = self.infer_expr(cx, e);
        self.in_app_head = head;
        // Its type as computed with the values known here (§5.2): `x` of
        // type `pick b` is an `Int` in the `then` branch of `if b`.
        if let Some(k) = self.known_type(cx, &ty) {
            ty = k;
        }
        // A function's or constructor's type equations at a use of its name
        // as a value, whatever its arity (§9.3); an application's head is
        // asked them at the application, a polymorphic value at its calls.
        if named && !head && !poly {
            self.want_use_teqs(cx, &t, e.span);
        }
        // So with the conditions of a constructor's type (#136), a
        // polymorphic value's too: they are asked for any type argument.
        if named && !head {
            if let (Tm::Con(c), args) = t.spine() {
                let args: Vec<Rc<Tm>> = args.into_iter().cloned().collect();
                self.con_ty_conds(cx, *c, &args, e.span, &[]);
            }
        }
        (t, ty)
    }

    /// The type equations of the function or constructor `t` (a name, with
    /// its implicit arguments) is a use of.
    fn want_use_teqs(&mut self, cx: &Cx, t: &Tm, span: Span) {
        let (h, args) = t.spine();
        let args: Vec<Rc<Tm>> = args.into_iter().cloned().collect();
        match h {
            Tm::Def(d) => self.want_call_teqs(cx, *d, t, &args, span),
            Tm::Con(c) => self.want_con_teqs(cx, *c, &args, span),
            _ => {}
        }
    }

    fn infer_expr(&mut self, cx: &mut Cx, e: &Expr) -> (Tm, Val) {
        match &e.kind {
            ExprKind::When(w) => {
                let t = self.elab_when(cx, w);
                let unit = self.unit();
                // A body that uses a resource moves it into the behaviour:
                // the action holds it (§8.5).
                let holds = matches!(&t, Tm::PrimApp(_, xs, _) if xs.iter().any(|x| self.holds_once(cx, x, 0).is_some()));
                let io = if holds { self.g.well_known.io_once } else { self.g.well_known.io };
                (t, self.ty_val(io, vec![unit]))
            }
            ExprKind::Forall(..) => self.elab_forall(cx, e),
            ExprKind::Var(n) => {
                let (t, ty) = self.infer_var(cx, n, e.span);
                if self.in_app_head {
                    return (t, ty);
                }
                // A local defined as a class's function, used as a value
                // (#252).
                if let (Tm::Var(_), Some((m, f, _, false))) = (&t, self.class_use(cx, &t)) {
                    self.class_value_uses.push((m, f, e.span, false));
                }
                (t, ty)
            }
            ExprKind::Con(n) => match self.resolve(n, cx.type_pos) {
                Some(s) => {
                    self.index_sym(e.span, s);
                    self.named_term(cx, s, e.span)
                }
                None => {
                    self.unknown_con(n, e.span);
                    (Tm::Error, Val::Error)
                }
            },
            ExprKind::Lit(l) => self.infer_lit(cx, l, e.span),
            ExprKind::Unit => {
                if cx.type_pos {
                    (crate::core::unit_ty_tm(&self.g), Val::Univ(0))
                } else {
                    (crate::core::unit_tm(&self.g), self.unit())
                }
            }
            ExprKind::Tuple(items) => {
                let mut ts = Vec::new();
                let mut tys = Vec::new();
                for it in items {
                    let (t, ty) = self.infer(cx, it);
                    ts.push(t);
                    tys.push(ty);
                }
                if tys.iter().all(|t| matches!(self.force(t), Val::Univ(_))) {
                    (crate::core::tuple_ty_tm(&self.g, ts), Val::Univ(0))
                } else {
                    let quoted = tys.iter().map(|t| quote(&self.g, cx.lvl(), t)).collect();
                    (crate::core::tuple_tm(&self.g, quoted, ts), crate::core::tuple_ty(&self.g, tys))
                }
            }
            ExprKind::List(items) => {
                // The elements decide the element type together: each is
                // checked against an unknown of its own, and the element type
                // is their join, whatever their order.
                let elem = self.fresh_meta_val(cx);
                let joined: Vec<MetaId> = match &elem {
                    Val::Neutral(Head::Meta(m), _) => vec![*m],
                    _ => Vec::new(),
                };
                let mut ts = Vec::new();
                let mut joins = Vec::new();
                for it in items {
                    let (own, metas) = self.own_unknowns(cx, &elem, &joined);
                    let t = self.check(cx, it, &own, false);
                    joins.push(JoinArg { span: it.span, dom: elem.clone(), own, tm: t.clone(), metas });
                    ts.push(t);
                }
                self.join_args(cx, &joined, joins, &[]);
                if !self.literal_in_scope(LitKind::List, e.span) {
                    return (Tm::Error, Val::Error);
                }
                let t = self.list_tm(cx, &elem, ts);
                (t, self.ty_val(self.g.well_known.list, vec![elem]))
            }
            ExprKind::App(..) => self.elab_app(cx, e),
            ExprKind::Binary(op, l, r) => self.elab_binary(cx, *op, l, r, e.span),
            ExprKind::Refine(r) => (self.elab_refine(cx, r), Val::Univ(0)),
            // `own (a -> b)`: a function used exactly once (§8.4).
            ExprKind::Own(x) => {
                let t = self.elab_type(cx, x);
                // `own (Io a)`: an action run exactly once.
                if let Some(a) = self.action_type(cx, &t) {
                    return (a, Val::Univ(0));
                }
                match self.fn_type(cx, &t) {
                    Some(f) => (f, Val::Univ(0)),
                    None => {
                        if !matches!(t, Tm::Error) {
                            let v = self.eval(cx, &t);
                            let shown = self.show_written(cx, &v);
                            self.err(
                                Diagnostic::error("E0358", text!("`own` here makes a function used exactly once, but `{shown}` is not a function type"), e.span)
                                    .with_label(text!("`own` has no use here"))
                                    .with_help(text!("remove `own`; a parameter that may receive a resource is written `{}`", self.prelude_example("x~own a", true))),
                            );
                        }
                        (t, Val::Univ(0))
                    }
                }
            }
            ExprKind::Arrow(mark, a, b) => {
                let at = self.elab_type(cx, a);
                let av = self.eval(cx, &at);
                // A function taking a resource takes it exactly once (#533).
                let m = if self.new_type_linear(&at) { Mult::One } else { Mult::Many };
                cx.bind("_", av, m);
                let bt = self.elab_type(cx, b);
                // `+Type -> Type`: how a type constructor of this kind uses
                // its argument (§5.2).
                let arrow = match mark {
                    None => Arrow::Fn,
                    Some(_) if !matches!(bt, Tm::Error) && !self.is_kind(&self.eval(cx, &bt), cx.lvl()) => {
                        let mark = if *mark == Some(ast::Polarity::Neg) { text!("-") } else { text!("+") };
                        let at = Span { start: a.span.start.min(e.span.start), end: a.span.end };
                        self.err(
                            Diagnostic::error("E0360", text!("`{mark}` marks the argument of a kind, but this is a function type"), at)
                                .with_label(text!("its result is a value, not a type"))
                                .with_help(text!("remove the `{mark}`")),
                        );
                        Arrow::Fn
                    }
                    Some(ast::Polarity::Pos) => Arrow::Pos,
                    Some(ast::Polarity::Neg) => Arrow::Neg,
                };
                cx.pop();
                (Tm::Pi(Rc::from("_"), m, Icit::Expl, Rc::new(at), Rc::new(bt), arrow), Val::Univ(0))
            }
            ExprKind::Neg(x) => {
                let int = self.int();
                if let ExprKind::Lit(ast::Lit::Int(s)) = &x.kind {
                    let n = self.number(s);
                    return (Tm::Lit(Lit::int(-n)), int);
                }
                let (t, xty) = self.infer(cx, x);
                self.find_type_dicts(&xty);
                // `-x` on a type with an instance of `Neg` (M24).
                if let Some(m) = self.operator_method(cx, "Neg", "neg", &xty) {
                    let (f, fty) = self.sym_term(cx, Sym::Def(m), e.span);
                    self.name_span = e.span;
                    let (f, fty) = self.insert(cx, f, fty);
                    let (t, ty) = self.apply_tm(cx, f, fty, t, &xty, x.span);
                    self.implied_call(cx, &t, e.span);
                    return (t, ty);
                }
                // Its type not known yet: `neg` or the built-in negation,
                // decided once it is (§9.8).
                if self.maybe_class_type(&xty) {
                    let head = self.fresh_meta(cx);
                    let Tm::Meta(meta) = head.head() else { unreachable!() };
                    let meta = *meta;
                    self.g.op_metas.borrow_mut().insert(meta);
                    let result = self.fresh_meta_val(cx);
                    let site = OpSite { op: SiteOp::Neg, meta, head: head.clone(), cx: cx.clone(), span: e.span, result: Some(result.clone()) };
                    self.deferred.push(Deferred {
                        none_test: None,
                        givens: self.givens.clone(),
                        scope: None,
                        ty: xty,
                        kind: OpClass::Numeric,
                        span: e.span,
                        what: text!("`-`"),
                        lvl: cx.lvl(),
                        names: cx.names(),
                        owner: self.cur_fn,
                        lit: None,
                        site: Some(site),
                    });
                    return (Tm::App(Rc::new(head), Rc::new(t), Icit::Expl, Mult::Many, crate::core::Pos::new(e.span)), result);
                }
                if !self.unify_at(cx, &int, &xty, x.span, "this expression") {
                    return (Tm::Error, int);
                }
                (Tm::PrimApp(Prim::Neg, vec![t], crate::core::Pos::NONE), self.neg_type(&xty))
            }
            ExprKind::OpRef(op) => {
                let a = format!("$a{}", cx.lvl());
                let b = format!("$b{}", cx.lvl());
                let body = mk(
                    ExprKind::Binary(*op, Box::new(mk(ExprKind::Var(a.clone()), e.span)), Box::new(mk(ExprKind::Var(b.clone()), e.span))),
                    e.span,
                );
                let lam = mk(ExprKind::Lambda(vec![pvar(&a, e.span), pvar(&b, e.span)], Box::new(body)), e.span);
                self.infer(cx, &lam)
            }
            ExprKind::SectionL(op, x) => {
                let b = format!("$b{}", cx.lvl());
                let body = mk(ExprKind::Binary(*op, x.clone(), Box::new(mk(ExprKind::Var(b.clone()), e.span))), e.span);
                let lam = mk(ExprKind::Lambda(vec![pvar(&b, e.span)], Box::new(body)), e.span);
                self.infer(cx, &lam)
            }
            ExprKind::SectionR(op, x) => {
                let a = format!("$a{}", cx.lvl());
                let body = mk(ExprKind::Binary(*op, Box::new(mk(ExprKind::Var(a.clone()), e.span)), x.clone()), e.span);
                let lam = mk(ExprKind::Lambda(vec![pvar(&a, e.span)], Box::new(body)), e.span);
                self.infer(cx, &lam)
            }
            ExprKind::Field(x, name) => self.elab_field(cx, x, name, e.span),
            ExprKind::Index(a, i) => {
                // An element of an array (#624): of its element type, which
                // the prover is also given (its refinement holds of it).
                let elem = self.fresh_meta_val(cx);
                let arr = self.array_of(elem.clone());
                let nat = self.nat();
                let at = self.check(cx, a, &arr, false);
                // Indexing uses the whole array: at runtime, it may not drop
                // the other elements when they are resources (#643, E0407).
                if self.in_spec == 0 && self.in_proof == 0 && self.val_linear(&elem) {
                    self.part_reported_at(cx, &at);
                    let shown = self.show_val(cx, &elem);
                    self.err(
                        Diagnostic::error("E0407", text!("indexing would drop the array's other elements, and each is a resource (`{shown}`)"), e.span)
                            .with_label(text!("indexing uses the whole array"))
                            .with_help(text!("keep the resources in a `{}` and take it apart with `match`, using each one", self.prelude_named("List"))),
                    );
                }
                let it = self.check(cx, i, &nat, false);
                let (av, iv) = (self.eval(cx, &at), self.eval(cx, &it));
                let goal = Self::prim_val(Prim::Lt, vec![iv, Self::prim_val(Prim::Len, vec![av])]);
                let len = crate::core::std_named(&self.g, self.g.well_known.len, "len");
                let text = text!("{} < {len} {}", self.src_marked(cx, i.span, false), self.src_marked(cx, a.span, false));
                self.oblige(cx, e.span, ObKind::Index, text, goal, None);
                let et = quote(&self.g, cx.lvl(), &elem);
                (Tm::PrimApp(Prim::Index, vec![at, it, et], crate::core::Pos::new(e.span)), elem)
            }
            ExprKind::Lambda(pats, body) => {
                // Infer a lambda: parameter types are unknowns.
                let mut binders = Vec::new();
                let start = cx.lvl();
                // A parameter that is a pattern (`\(a, b) -> …`) is a
                // variable of its own, taken apart by a `match` around the
                // body, as in checking mode.
                let mut body: Expr = (**body).clone();
                let mut taken_apart = Vec::new();
                // Each parameter's type is an unknown of the lambda's
                // context, not of the parameters before it: applied to a
                // value that isn't a variable (`(\a b -> …) 1 "two"`), a
                // type depending on `a` couldn't be solved.
                let tys: Vec<Val> = pats.iter().map(|_| self.fresh_meta_val(cx)).collect();
                // The types an earlier branch gave them (`join_once`),
                // without their refinements (§7.5).
                if let Some(mut cur) = self.lam_doms.take() {
                    for (k, a) in tys.iter().enumerate() {
                        if let (Val::Error, Val::Neutral(Head::Meta(m), _)) = (&cur, a) {
                            self.g.errored.borrow_mut().insert(*m);
                            continue;
                        }
                        let Val::Pi(_, _, Icit::Expl, dom, c, _) = self.force(&cur) else { break };
                        let _ = unify(&self.g, start + k, a, &self.join_skeleton(&dom));
                        cur = apply_closure(&self.g, &c, Val::var(start + k));
                    }
                }
                for (p, a) in pats.iter().zip(tys) {
                    let name = match &p.kind {
                        ast::PatKind::Var(n) => n.clone(),
                        ast::PatKind::Wild => "_".to_string(),
                        _ => {
                            let n = format!("$arg{}", cx.lvl());
                            taken_apart.push((n.clone(), p.clone()));
                            n
                        }
                    };
                    let at = quote(&self.g, cx.lvl(), &a);
                    let l = cx.bind(&name, a, Mult::Many);
                    if name != "_" {
                        self.bound_at(cx, l, p.span);
                    }
                    binders.push((Rc::<str>::from(name.as_str()), at));
                }
                for (n, p) in taken_apart.into_iter().rev() {
                    // At the pattern's place, so a case it leaves out is
                    // reported about the pattern.
                    let span = p.span;
                    let scrut = mk(ExprKind::Var(n), p.span);
                    let arm = ast::Arm { pat: p, guard: None, body, span };
                    body = mk(ExprKind::Match(Box::new(scrut), vec![arm]), span);
                }
                // A lambda's results are not the function's.
                let saved_post = self.tail_owes.take();
                let saved_result = std::mem::replace(&mut self.fn_result, false);
                let saved_lam = self.lam_body.take();
                let (bt, bty) = self.infer(cx, &body);
                self.lam_body = saved_lam;
                let bty = crate::core::strengthen(&self.g, &bty, start, cx.lvl());
                // An action holding a resource, as the lambda's result, is
                // an action: each call holds what the lambda and its
                // arguments hold (§8.4).
                let bty = match (self.force(&bty), self.g.well_known.io) {
                    (Val::TyCon(t, xs), Some(io)) if Some(t) == self.g.well_known.io_once => Val::TyCon(io, xs),
                    _ => bty,
                };
                self.tail_owes = saved_post;
                self.fn_result = saved_result;
                let bty_t = quote(&self.g, cx.lvl(), &bty);
                cx.truncate(start);
                let mut t = bt;
                let mut ty = bty_t;
                for (k, (x, a)) in binders.into_iter().enumerate().rev() {
                    t = Tm::Lam(x.clone(), Mult::Many, Icit::Expl, Rc::new(t));
                    // A closure that holds what must be used exactly once is
                    // used exactly once itself (§8.4): its parameters before
                    // this one are outside it, but bind nothing that must be.
                    let once = self.holds_once(cx, &t, k).is_some();
                    // Its parameter's name is shown only where its result
                    // type mentions it: `own (Unit -> Unit)`.
                    let mut fv = std::collections::BTreeSet::new();
                    crate::core::free_vars(&ty, 0, &mut fv);
                    let x = if once && !fv.contains(&0) { Rc::from("_") } else { x };
                    ty = Tm::Pi(x, Mult::Many, Icit::Expl, Rc::new(a), Rc::new(ty), Arrow::of_once(once));
                }
                let tyv = self.eval(cx, &ty);
                (t, tyv)
            }
            ExprKind::Do(_) => {
                let mv = self.fresh_meta_val(cx);
                let t = self.check(cx, e, &mv, false);
                (t, mv)
            }
            ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Block(..) => {
                // The type is the join of the branches' (§7.5).
                let mv = self.fresh_meta_val(cx);
                let m = match &mv {
                    Val::Neutral(Head::Meta(m), _) => Some(*m),
                    _ => None,
                };
                if let Some(m) = m {
                    self.joins.insert(m, Vec::new());
                }
                let facts = cx.facts.len();
                let t = self.check(cx, e, &mv, false);
                match m {
                    Some(m) => (t, self.joined_type(cx, facts, m, &mv)),
                    None => (t, mv),
                }
            }
            ExprKind::Par(items) => {
                let tuple = mk(ExprKind::Tuple(items.clone()), e.span);
                let (t, ty) = self.infer(cx, &tuple);
                if let Some(ts) = crate::core::tuple_tm_split(&self.g, &t, items.len()) {
                    for (c, it) in ts.into_iter().zip(items) {
                        self.pending_par.push((cx.clone(), c.clone(), it.span));
                    }
                }
                (Tm::PrimApp(Prim::Par, vec![t], crate::core::Pos::NONE), ty)
            }
            ExprKind::Auto | ExprKind::Admit => match self.proof_goal.clone() {
                // In a proof: `auto` proves the goal from the facts in scope; `admit` assumes it (#547).
                Some((goal, text, ty)) => {
                    // The goal as written, its names as the module refers to them.
                    let text = self.mark_written_by(&self.cur, &text, false, &|w| cx.lookup(w).is_some());
                    if matches!(e.kind, ExprKind::Auto) {
                        self.oblige(cx, e.span, ObKind::Auto, text, goal, None);
                    } else {
                        self.admits.push(Admit { module: self.cur.clone(), span: e.span, what: text!("admit: {text}") });
                    }
                    (crate::core::proof_tm(&self.g), ty)
                }
                None => {
                    self.err(Diagnostic::error("E0212", text!("`auto` and `admit` are only allowed in proofs"), e.span));
                    (Tm::Error, Val::Error)
                }
            },
            ExprKind::Template(..) => self.elab_template(cx, e, None),
            ExprKind::Error => (Tm::Error, Val::Error),
        }
    }

    // ── names ───────────────────────────────────────────────────────────────

    fn infer_var(&mut self, cx: &mut Cx, n: &str, span: Span) -> (Tm, Val) {
        if Self::is_cursor(n) {
            self.note_cursor(cx, None);
            return (Tm::Error, Val::Error);
        }
        if let Some(l) = cx.lookup(n) {
            self.index_local(cx, l, span);
            let ty = cx.ty_of(l);
            if self.map_elem_sub.is_some() {
                self.map_elem_sub = None;
            }
            // A use of a parameter, for the promises its body makes (#102):
            // code in a specification or proof never runs.
            let ctx = self.use_ctx.take();
            if let (Mult::Zero, Some(f)) = (cx.locals[l].mult, self.cur_fn) {
                if !cx.type_pos && self.in_spec == 0 && self.in_proof == 0 && self.in_erased == 0 {
                    self.ghost_uses.entry((f, cx.locals[l].name.to_string())).or_default().push(span);
                }
            }
            if let (Some(k), Some(f)) = (cx.locals[l].param, self.cur_fn) {
                if self.in_spec == 0 && self.in_proof == 0 {
                    self.param_uses.entry((f, k)).or_default().push(ctx.unwrap_or_default());
                }
            }
            return (cx.var(l), ty);
        }
        // The whole of a standard library's function or proof (an axiom,
        // #552) is never elaborated (`phase_bodies`).
        if n == "__builtin" {
            self.err(Diagnostic::error("E0356", text!("`__builtin` bodies are only allowed in the standard library"), span));
            return (Tm::Error, Val::Error);
        }
        match self.resolve(n, cx.type_pos) {
            Some(s) => {
                if !Self::is_template_call(n) {
                    self.index_sym(span, s);
                }
                self.named_term(cx, s, span)
            }
            None => {
                let class_help = self.class_fn_help(n);
                if self.qualifier(n).is_some() {
                    let help = class_help.unwrap_or_else(|| text!("use one of its exports, e.g. `{}.name`", module_named(n)));
                    self.err(Diagnostic::error("E0213", text!("`{}` is a module, not a value", module_named(n)), span).with_help(help));
                } else if let Some(h) = class_help {
                    self.err(Diagnostic::error("E0204", text!("unknown name `{}`", verbatim(n)), span).with_label(text!("not found")).with_help(h));
                } else if !self.unread_name(n) {
                    // A value is wanted: a declaration of that name before
                    // a module.
                    let mut d = Diagnostic::error("E0204", text!("unknown name `{}`", verbatim(n)), span).with_label(text!("not found"));
                    if let Some(h) = self.listed_help(n) {
                        d = d.with_help(h);
                    } else if let Some(m) = self.private_in_imports(n) {
                        d = self.private_help(d, &self.cur, &m, n);
                    } else if let Some(h) = self.std_export_help(n).or_else(|| self.std_module_help(n)) {
                        d = d.with_help(h);
                    }
                    self.err(d);
                }
                (Tm::Error, Val::Error)
            }
        }
    }

    /// Record a reference to a definition, of this module or another (for
    /// termination: a total function may refer to no `partial` one, wherever
    /// it is defined; only the module's own take part in its recursion). A
    /// signature's references are checked where the function is used: a use
    /// brings in the calls its signature makes, at its arguments
    /// (`spec_calls`).
    ///
    /// Only a `partial` function's compiled code may refer to a `partial`
    /// definition (§5.3). A function body's references are calls, which
    /// termination checks (`termination_verdict`); every other reference
    /// to one, wherever it is (a signature, a type, a proof, a `have`, an
    /// erased argument, a constant's value), is E0302 here.
    fn note_reference(&mut self, d: DefId, span: Span) {
        let logic = self.in_spec > 0 || self.in_proof > 0 || self.in_erased > 0 || self.in_have > 0;
        if !logic && self.cur_fn.is_some() {
            self.note_call(d, span);
            return;
        }
        if !self.fn_meta.get(&d).is_some_and(|f| f.partial) {
            self.note_call(d, span);
            return;
        }
        let name = self.named_def(d);
        let (what, help) = if logic {
            (text!("it cannot be used in a type or proof"), text!("types and proofs may use only functions that terminate"))
        } else {
            (text!("a constant's value cannot use it"), text!("a constant's value is computed while compiling, so it may use only functions that terminate"))
        };
        self.err(Diagnostic::error("E0302", text!("`{name}` is `partial`, so {what}"), span).with_help(help));
    }

    /// A reference recorded for termination (`note_reference`).
    fn note_call(&mut self, d: DefId, span: Span) {
        let Some(caller) = self.cur_fn.or(self.cur_const) else { return };
        let (args, conds) = match self.map_elem_sub.take() {
            Some(e) => (vec![Some(e.p)], e.cond.map(|c| (0, c)).into_iter().collect()),
            None => (vec![], vec![]),
        };
        self.calls.push(CallRec { caller, callee: d, args, same: Vec::new(), span, conds, through: None, used: Vec::new(), code: true, compared: None });
    }

    /// The declaration `s`, used at `span` by a name for it, whichever that
    /// is (`f`, `m.f`, `C.f`, `Shape.Circle`): its term and type, its
    /// implicit arguments put in.
    fn named_term(&mut self, cx: &mut Cx, s: Sym, span: Span) -> (Tm, Val) {
        self.name_span = span;
        if self.class_as_value(s, cx.type_pos, span) {
            return (Tm::Error, Val::Error);
        }
        let called = Called { elem: self.map_elem_sub, ty: self.value_expected.take() };
        if let Sym::Def(d) = s {
            self.note_reference(d, span);
        }
        let (t, ty) = self.sym_term(cx, s, span);
        let (t, ty) = self.insert(cx, t, ty);
        if self.in_app_head {
            return (t, ty);
        }
        self.spec_calls(cx, &t, span, span, called);
        // As a value, a function with a specification (#579) or a
        // constructor with invariants (§7.1) is only as good as they say.
        let ty = self.refined_fn_type(cx, &t, ty);
        (t, ty)
    }

    pub fn sym_term(&mut self, _cx: &Cx, s: Sym, span: Span) -> (Tm, Val) {
        let empty = crate::core::Env::new();
        match s {
            // Its header gives a name twice, which E0350 reports.
            _ if self.takes_twice.contains(&s) => (Tm::Error, Val::Error),
            Sym::Def(d) => {
                let ty = self.g.defs[d.0 as usize].ty.clone();
                if matches!(ty, Tm::Error) && self.g.defs[d.0 as usize].body.is_none() {
                    // Only in a cycle, which E0225 reports (#557).
                    return (Tm::Error, Val::Error);
                }
                self.pending_inst = Some((d, span));
                (Tm::Def(d), eval(&self.g, &empty, &ty))
            }
            // Left unchecked by a cycle, which E0225 reports: what its
            // values hold is unknown.
            Sym::Ty(t) if self.cycle_tys.contains(&t) => (Tm::Error, Val::Error),
            Sym::Con(c) if self.cycle_tys.contains(&self.g.cons[c.0 as usize].ty) => (Tm::Error, Val::Error),
            Sym::Ty(t) => {
                // Its header's dictionaries (#385) are implicit, found where
                // it is written, each once the parameters its clause
                // mentions are given.
                let binders: Vec<_> = self.g.ty_binders(t).into_iter().map(|(n, i, ty)| (n, Mult::Many, i, ty)).collect();
                let ty = Elab::pi_of(&binders, Tm::Univ(0));
                (Tm::TyCon(t), eval(&self.g, &empty, &ty))
            }
            Sym::Con(c) => {
                let ty = self.con_type(c);
                (Tm::Con(c), eval(&self.g, &empty, &ty))
            }
            Sym::Univ => (Tm::Univ(0), Val::Univ(1)),
            Sym::Len => {
                self.err(Diagnostic::error(
                    "E0214",
                    text!("`{len}` must be applied to an argument here, e.g. `{len} x`", len = verbatim(BUILTIN_LEN)),
                    span,
                ));
                (Tm::Error, Val::Error)
            }
        }
    }

    /// Π (params, implicit, erased) (fields) → T params
    pub fn con_type(&self, c: ConId) -> Tm {
        let ci = &self.g.cons[c.0 as usize];
        let ti = &self.g.tys[ci.ty.0 as usize];
        let np = ti.params.len();
        let nf = ci.fields.len();
        let mut binders: Vec<(Name, Mult, Icit, Tm)> =
            ti.params.iter().map(|(n, t)| (n.clone(), Mult::Zero, Icit::Impl, t.clone())).collect();
        binders.extend(ci.fields.iter().map(|(n, m, i, t)| (n.clone(), *m, *i, t.clone())));
        let res = Tm::TyConApp(ci.ty, (0..np).map(|p| Tm::Var(np + nf - 1 - p)).collect());
        Elab::pi_of(&binders, res)
    }

    fn infer_lit(&mut self, cx: &mut Cx, l: &ast::Lit, span: Span) -> (Tm, Val) {
        match l {
            ast::Lit::Int(s) => {
                let n = self.number(s);
                let mv = self.fresh_meta_val(cx);
                let t = Tm::Lit(Lit::int(n));
                self.deferred.push(Deferred {
                    none_test: None,
                    givens: self.givens.clone(),
                    scope: None,
                    ty: mv.clone(),
                    kind: OpClass::Numeric,
                    span,
                    what: text!("a number literal"),
                    lvl: cx.lvl(),
                    names: cx.names(),
                    owner: self.cur_fn,
                    lit: Some((cx.clone(), t.clone())),
                    site: None,
                });
                (t, mv)
            }
            ast::Lit::Byte(b) => (Tm::Lit(Lit::Num(*b as i128)), self.lit_ty(LitKind::Byte, span)),
            ast::Lit::Char(c) => (Tm::Lit(Lit::Num(*c as i128)), self.lit_ty(LitKind::Char, span)),
            ast::Lit::Str(s) => (Tm::Lit(Lit::Str(Rc::from(s.as_str()))), self.lit_ty(LitKind::Str, span)),
            ast::Lit::Bytes(b) => (Tm::Lit(Lit::Bytes(Rc::from(b.as_slice()))), self.lit_ty(LitKind::Bytes, span)),
        }
    }

    pub fn list_tm(&mut self, cx: &Cx, elem: &Val, items: Vec<Tm>) -> Tm {
        let (Some(nil), Some(cons)) = (self.g.well_known.nil, self.g.well_known.cons) else { return Tm::Error };
        let et = quote(&self.g, cx.lvl(), elem);
        let mut t = Tm::ConApp(nil, vec![et.clone()]);
        for it in items.into_iter().rev() {
            t = Tm::ConApp(cons, vec![et.clone(), it, t]);
        }
        t
    }

    pub fn if_tm(&self, c: Tm, t: Tm, f: Tm) -> Tm {
        self.if_tm_at(c, t, f, Vec::new())
    }

    /// `if_tm`, with where its branches are (`CaseTm::arms`: `else`, then `then`).
    fn if_tm_at(&self, c: Tm, t: Tm, f: Tm, arms: Vec<Vec<crate::source::Span>>) -> Tm {
        let (Some(tc), Some(fc)) = (self.g.well_known.true_con, self.g.well_known.false_con) else { return Tm::Error };
        Tm::Case(Rc::new(c), Rc::new(CaseTm { branches: vec![(fc, 0, f), (tc, 0, t)], lits: vec![], default: None, moot: Vec::new(), arms, names: Default::default() }))
    }

    pub fn bool_lit(&self, b: bool) -> Tm {
        let c = if b { self.g.well_known.true_con } else { self.g.well_known.false_con };
        c.map(|c| Tm::ConApp(c, vec![])).unwrap_or(Tm::Error)
    }

    // ── application ─────────────────────────────────────────────────────────

    /// `C.Name t` (#133): the class's type `Name` at `t`, read from the
    /// dictionary found for `t` once `t` is known; `C.Name s h` for a class
    /// of several parameters (#145), one type for each.
    #[allow(clippy::too_many_arguments)]
    fn elab_assoc(&mut self, cx: &mut Cx, tid: TyId, acc: DefId, class: &Expr, name: &ast::Ident, args: &[&Expr], span: Span) -> (Tm, Val) {
        self.index_class_type(Some(class), tid, acc, name.span);
        self.note_reference(acc, span);
        let (mut t, mut ty) = self.sym_term(cx, Sym::Def(acc), span);
        for arg in args {
            let Val::Pi(_, m, _, dom, c, _) = self.force(&ty) else { return (Tm::Error, Val::Error) };
            let saved = cx.type_pos;
            cx.type_pos = true;
            self.in_spec += 1;
            let at = self.check(cx, arg, &dom, false);
            self.in_spec -= 1;
            cx.type_pos = saved;
            let av = self.eval(cx, &at);
            t = Tm::App(Rc::new(t), Rc::new(at), Icit::Expl, m, crate::core::Pos::new(span.to(arg.span)));
            ty = apply_closure(&self.g, &c, av);
        }
        self.name_span = span;
        let n = self.inst_reqs.len();
        let r = self.insert(cx, t, ty);
        let shown = self.g.defs[acc.0 as usize].name.to_string();
        for q in &mut self.inst_reqs[n..] {
            q.assoc = Some(shown.clone());
        }
        r
    }

    fn elab_app(&mut self, cx: &mut Cx, e: &Expr) -> (Tm, Val) {
        let want = self.app_expected.take();
        let given_to = self.value_expected.take();
        let checked = want.is_some();
        let saved_checks = std::mem::replace(&mut self.head_checks_aliases, false);
        let start = self.once_lifted.len();
        let saved_use = self.app_use.take();
        let r = self.elab_app_inner(cx, e, want, given_to);
        if let Some(head_use) = std::mem::replace(&mut self.app_use, saved_use) {
            self.explicit_type_args(cx, &r.0, head_use);
        }
        self.head_checks_aliases = saved_checks;
        let (t, ty) = self.action_holding(cx, r);
        // An argument given `own` under a type parameter of the callee
        // that the type expected of the call decided (§8.4): the call has
        // `own` there, and the loss is that type's, reported where the
        // call is checked against it.
        let lifted = self.once_lifted.split_off(start);
        if !lifted.is_empty() {
            match self.lift_call(cx, &t, &ty, &lifted).filter(|_| checked) {
                Some(given) => self.once_call = Some((e.span, given, lifted)),
                None => self.once_unlifted(lifted),
            }
        }
        (t, ty)
    }

    /// A generic function's explicit type arguments in `t`, its
    /// application (`shown (pick b) x`): added to the use of it `insert`
    /// recorded, so they need descriptors as its implicit ones do (§9.11).
    fn explicit_type_args(&mut self, cx: &Cx, t: &Tm, (callee, span, at, _): (DefId, Span, Option<usize>, Option<usize>)) {
        let (Tm::Def(d), spine) = t.spine() else { return };
        if *d != callee {
            return;
        }
        let given = self.type_former_binders(callee).into_iter().filter(|(k, _, implicit)| !implicit && *k < spine.len()).map(|(k, _, _)| k).max();
        let Some(last) = given else { return };
        let args: Vec<Val> = spine[..=last].iter().map(|a| self.eval(cx, a)).collect();
        match at {
            Some(i) => self.insts[i].args = args,
            None => self.insts.push(Inst { caller: self.cur_fn, callee, args, lvl: cx.lvl(), names: cx.names(), described: cx.described.to_vec(), span }),
        }
    }

    /// `ty`, the type of `t`, a use of class function `f` given its
    /// implicit arguments and `k` explicit ones, with its next parameter
    /// `own` where the instance at the class's types, known by now, takes
    /// it `own` (a function to call exactly once, an action to run exactly
    /// once, §9.8); `None` where nothing changes.
    fn instance_own_param(&self, cx: &Cx, f: DefId, t: &Tm, ty: &Val, k: usize) -> Option<Val> {
        let layout = self.method_layout(f)?;
        let Val::Pi(x, Mult::Many, Icit::Expl, dom, clo, o) = self.force(ty) else { return None };
        // The class's first type: a type constructor, given a variable if
        // it takes one (`Io`).
        let (_, spine) = t.spine();
        let b = layout.pos_of(0)?;
        let arg = spine.get(b)?;
        let mut v = self.eval(cx, arg);
        let mut at = cx.lvl();
        while let Val::Lam(_, _, _, c) = self.force(&v) {
            v = apply_closure(&self.g, &c, Val::var(at));
            at += 1;
        }
        let Val::TyCon(head, _) = self.force(&v) else { return None };
        let inst = self.instances.get(&(layout.class, head))?.first()?;
        let mine = *inst.members.get(&*self.g.defs[f.0 as usize].name)?;
        // The instance's `k`th explicit parameter.
        let mut ity = eval(&self.g, &crate::core::Env::new(), &self.g.defs[mine.0 as usize].ty);
        let mut lvl = 0;
        let mut n = 0;
        let (m, idom) = loop {
            let Val::Pi(_, m, i, d, c, _) = self.force(&ity) else { return None };
            if i == Icit::Expl {
                if n == k {
                    break (m, d);
                }
                n += 1;
            }
            ity = apply_closure(&self.g, &c, Val::var(lvl));
            lvl += 1;
        };
        if m != Mult::One {
            return None;
        }
        let once = match self.force(&idom) {
            Val::Pi(.., Arrow::Once) => self.fn_type(cx, &quote(&self.g, cx.lvl(), &dom))?,
            Val::TyCon(id, _) if Some(id) == self.g.well_known.io_once => self.action_type(cx, &quote(&self.g, cx.lvl(), &dom))?,
            // Any other parameter the instance takes `own`: a resource may
            // be given to it.
            _ => return Some(Val::Pi(x, Mult::One, Icit::Expl, dom, clo, o)),
        };
        Some(Val::Pi(x, Mult::One, Icit::Expl, Rc::new(self.eval(cx, &once)), clo, o))
    }

    /// `t`, a call, with its explicit argument `from_last` places before
    /// its last one passed to a parameter used once.
    fn arg_used_once(&self, t: &Tm, from_last: usize) -> Tm {
        match t {
            Tm::App(f, x, Icit::Expl, m, pos) if from_last == 0 => Tm::App(f.clone(), x.clone(), Icit::Expl, if *m == Mult::Zero { *m } else { Mult::One }, *pos),
            Tm::App(f, x, Icit::Expl, m, pos) => Tm::App(Rc::new(self.arg_used_once(f, from_last - 1)), x.clone(), Icit::Expl, *m, *pos),
            Tm::App(f, x, i, m, pos) => Tm::App(Rc::new(self.arg_used_once(f, from_last)), x.clone(), *i, *m, *pos),
            other => other.clone(),
        }
    }

    /// Whether some instance of class function `f`'s class takes its `k`th
    /// explicit parameter `own` (§9.8).
    fn some_instance_owns(&self, f: DefId, k: usize) -> bool {
        let Some(layout) = self.method_layout(f) else { return false };
        let name = &*self.g.defs[f.0 as usize].name;
        self.instances.iter().filter(|((c, _), _)| *c == layout.class).flat_map(|(_, is)| is.iter()).any(|inst| {
            let Some(mine) = inst.members.get(name) else { return false };
            let mut t = &self.g.defs[mine.0 as usize].ty;
            let mut n = 0;
            while let Tm::Pi(_, m, i, _, b, _) = t {
                if *i == Icit::Expl {
                    if n == k {
                        return *m == Mult::One;
                    }
                    n += 1;
                }
                t = b;
            }
            false
        })
    }

    /// A call giving an action, given a resource (or a function to call
    /// exactly once, itself or as an argument): the action holds it, so it
    /// is run exactly once, `own (Io a)` (§8.4). An action is a function of
    /// the world, so the call is a partial application.
    fn action_holding(&self, cx: &Cx, (t, ty): (Tm, Val)) -> (Tm, Val) {
        let Some(once) = self.g.well_known.io_once else { return (t, ty) };
        let Val::TyCon(id, args) = self.force(&ty) else { return (t, ty) };
        if Some(id) != self.g.well_known.io {
            return (t, ty);
        }
        let mut head = &t;
        let mut holds = false;
        while let Tm::App(f, a, _, m, _) = head {
            holds |= *m != Mult::Zero && self.holds_once(cx, a, 0).is_some();
            head = f;
        }
        holds |= self.holds_once(cx, head, 0).is_some();
        if holds {
            (t, Val::TyCon(once, args))
        } else {
            (t, ty)
        }
    }

    fn elab_app_inner(&mut self, cx: &mut Cx, e: &Expr, want: Option<Val>, given_to: Option<Val>) -> (Tm, Val) {
        let mut args: Vec<&Expr> = Vec::new();
        let mut head = e;
        while let ExprKind::App(f, a) = &head.kind {
            args.push(a);
            head = f;
        }
        args.reverse();

        // A class's type at a type, `Display.Options Money` (#133).
        if let ExprKind::Field(x, name) = &head.kind {
            if let Some(tid) = self.class_named(x, Some(cx)) {
                if let Some(acc) = self.assoc_defs.get(&(tid, name.name.clone())).copied() {
                    // One type for each of the class's parameters (#145).
                    let n = self.class_defs.get(&tid).map_or(1, |c| c.params.len());
                    if args.len() < n {
                        return self.assoc_without_types(tid, acc, x, name, e.span);
                    }
                    let r = self.elab_assoc(cx, tid, acc, x, name, &args[..n], head.span.to(args[n - 1].span));
                    return self.apply_rest(cx, r, &args[n..], e.span);
                }
            }
        }

        // Overloaded built-ins (#528).
        if let ExprKind::Var(n) = &head.kind {
            if cx.lookup(n).is_none() {
                if let Some(Sym::Len) = self.resolve(n, false) {
                    let (at, aty) = self.infer(cx, args[0]);
                    // Its operand's type, which says how it is computed: a
                    // string's characters, other sequences' elements.
                    let ty_tm = quote(&self.g, cx.lvl(), &aty);
                    self.deferred.push(Deferred {
                        none_test: None,
                        givens: self.givens.clone(),
                        scope: None,
                        ty: aty,
                        kind: OpClass::HasLen,
                        span: args[0].span,
                        what: text!("`{}`", verbatim(BUILTIN_LEN)),
                        lvl: cx.lvl(),
                        names: cx.names(),
                        owner: self.cur_fn,
                        lit: None,
                        site: None,
                    });
                    let r = (Tm::PrimApp(Prim::Len, vec![at, ty_tm], crate::core::Pos::NONE), self.nat());
                    return self.apply_rest(cx, r, &args[1..], e.span);
                }
            }
        }

        // A function value passed here is applied to an element of a list
        // that is part of a parameter (#102): its call is recorded with that
        // argument (`list.map (f k) xs`, the parameter after `k`).
        let elem_sub = self.map_elem_sub.take();
        let ncalls = self.calls.len();
        let saved_head = std::mem::replace(&mut self.in_app_head, true);
        // A parameter called here (#102): what its first argument is part of.
        if let ExprKind::Var(n) = &head.kind {
            if cx.lookup(n).is_some_and(|l| cx.locals[l].param.is_some()) {
                self.use_ctx = Some(args.first().and_then(|a| self.part_of(cx, a)).map(|(j, c)| vec![(j, c)]).unwrap_or_default());
            }
        }
        let meta_start = self.g.metas.borrow().len();
        let (ft, fty) = self.infer(cx, head);
        // Where an implicit argument after an explicit one (#161) is shown.
        let head_name_span = self.name_span;
        let head_use = self.app_use.and_then(|u| u.3);
        self.use_ctx = None;
        self.in_app_head = saved_head;
        self.note_tag_call(cx, head, &fty, e.span, args[0]);
        // `debug x` shows each of `x`'s fields: they are read (#126).
        if let Some(d) = self.std_def("debug") {
            if self.named(head, Some(cx), false) == Some(Sym::Def(d)) {
                if let Val::Pi(_, _, _, dom, _, _) = self.force(&fty) {
                    self.observe(args[0].span, (*dom).clone());
                }
            }
        }
        let head_call = (self.calls.len() == ncalls + 1 && self.named(head, Some(cx), cx.type_pos).is_some()).then_some(ncalls);
        if let Some(i) = head_call {
            let mut conds = Vec::new();
            let mut classified = Vec::new();
            let mut same = Vec::new();
            for (k, a) in args.iter().enumerate() {
                let part = self.part_of(cx, a);
                if let Some((_, Some(c))) = part {
                    conds.push((k, c));
                }
                classified.push(part.map(|(p, _)| p));
                same.push(self.param_itself(cx, a));
            }
            if let Some(e) = elem_sub {
                let callee = self.calls[i].callee;
                if self.fn_meta.get(&callee).is_some_and(|m| m.params.len() > args.len()) {
                    if let Some(c) = e.cond {
                        conds.push((classified.len(), c));
                    }
                    classified.push(Some(e.p));
                }
            }
            self.calls[i].args = classified;
            self.calls[i].same = same;
            self.calls[i].conds = conds;
        }
        // What the callee's signature says about its function parameters
        // (#102): refinements over later parameters, and promises to call
        // them only with elements of a list.
        // A generic function's name comes with its implicit arguments.
        let callee_spec = crate::core::head_def(&ft).and_then(|d| self.specs.get(&d));
        let callee_def = crate::core::head_def(&ft);
        let callee_con = match ft.head() {
            Tm::Con(c) => Some(*c),
            _ => None,
        };
        let late = callee_spec.map(|s| s.late.clone()).unwrap_or_default();
        let late: Vec<Late> = late.into_iter().map(|l| Late { deps: self.late_deps(&l), ..l }).collect();
        let n_implicit = callee_spec.map_or(0, |s| s.n_implicit);
        let inner = callee_spec.map(|s| s.inner.clone()).unwrap_or_default();
        self.head_checks_aliases = match &ft {
            Tm::Def(d) => self.specs.get(d).is_some_and(|s| s.preds.iter().any(|p| p.alias.is_some() && !p.is_post)),
            Tm::Con(c) => self.con_invs.contains_key(c),
            // A refinement in a type parameter's typing is a condition on
            // the type (#136), checked where the type is applied.
            Tm::TyCon(tid) => self.ty_conds.contains_key(tid),
            _ => false,
        };
        let wants_type = matches!(want.as_ref().map(|w| self.force(w)), Some(Val::Univ(_)));
        let (ft, fty) = match want {
            Some(w) => self.presolve_result(cx, ft, fty, args.len(), &w),
            None => (ft, fty),
        };
        let head_text = self.src_marked(cx, head.span, false);
        let mut ready: HashMap<usize, (Tm, Val)> = HashMap::new();
        let saved_arg_of = self.arg_of.replace(head_text);
        let (ft, fty) = self.look_ahead(cx, ft, fty, &args, head_name_span, &mut ready);
        self.arg_of = saved_arg_of;
        // `Tx a`, where `Tx` names an abstract type of another module whose
        // constructor shares its name (#637).
        if let Tm::TyCon(tid) = &ft {
            let tid = *tid;
            // Where a `Type` is expected (a type function's result), it is the type.
            if self.sealed_from(tid).is_some() && !cx.type_pos && !wants_type {
                self.err(self.sealed_error(tid, "constructors", head.span));
                for a in &args {
                    let _ = self.infer(cx, a);
                }
                return (Tm::Error, Val::Error);
            }
        }
        // Type parameters several arguments decide together.
        // Its type equations about them decide them with the arguments (§9.3).
        let teqs = self.call_teqs(cx, &ft);
        let joined = self.joined_params(cx, &fty, &args, &ready, meta_start, &teqs);
        let mut joins = Vec::new();
        let applied = (ft.spine().1.len(), fty.clone());
        let mut t = ft.clone();
        let mut ty = fty.clone();
        let head_text = self.src_marked(cx, head.span, false);
        let saved_arg_of = self.arg_of.replace(head_text);
        let head_fns = if matches!(head.kind, ExprKind::Var(_) | ExprKind::Field(..)) { Vec::new() } else { self.fns_given(cx, head, args.len()) };
        let saved_head_fns = std::mem::replace(&mut self.head_fns, head_fns);
        let mut pending_own = Vec::new();
        for (k, a) in args.iter().enumerate() {
            // Every parameter given: what the arguments decide together is
            // decided before the result is applied to more (an argument too
            // many, or one of the function it gives), which its type tells.
            if !joins.is_empty() {
                (t, ty) = self.insert(cx, t, ty);
                if !matches!(self.force(&ty), Val::Pi(_, _, Icit::Expl, ..)) {
                    self.join_args(cx, &joined, std::mem::take(&mut joins), &teqs);
                }
            }
            // A class's type at a type a later argument decides (`x~Seq.Elem
            // s` before `xs~s`): that argument is checked first, so this one
            // is checked against the type it has (§9.8).
            // Not before a lambda: its body can wait for its parameters' types.
            if !self.inst_reqs.is_empty() && !ready.contains_key(&k) && !matches!(a.kind, ExprKind::Lambda(..)) {
                (t, ty) = self.insert(cx, t, ty);
                if let Val::Pi(_, _, Icit::Expl, dom, _, _) = self.force(&ty) {
                    if self.still_waits(cx.lvl(), &dom, None) {
                        self.decide_first(cx, &ty, k, (&args, callee_def, head_name_span), &joined, &mut joins, &mut ready);
                        self.join_args(cx, &joined, std::mem::take(&mut joins), &teqs);
                        self.still_waits(cx.lvl(), &dom, None);
                    }
                }
            }
            let mut expected = None;
            let mut own_later = None;
            if let Some(l) = late.iter().find(|l| l.binder == super::expl_binder(n_implicit, &inner, k)) {
                if !ready.contains_key(&k) && l.deps.iter().all(|j| super::expl_index(n_implicit, &inner, *j).is_some_and(|j| j < args.len())) {
                    let (t1, ty1, e) = self.late_expected(cx, t, ty, k, l, &late, &args, &mut ready);
                    (t, ty, expected) = (t1, ty1, e);
                }
            }
            let elem = callee_def.and_then(|d| self.elem_sub(cx, d, k, &args));
            // A parameter passed here (#102): it is called only with parts
            // of what the callee promises its function `k` gets.
            if let (ExprKind::Var(n), Some(d)) = (&a.kind, callee_def) {
                if cx.lookup(n).is_some_and(|l| cx.locals[l].param.is_some()) {
                    let mut ctx = Vec::new();
                    for (j, aj) in args.iter().enumerate() {
                        if j == k {
                            continue;
                        }
                        if let Some(p) = self.part_or_param(cx, aj) {
                            let c = self.new_elem_cond(vec![(d, k, j)]);
                            ctx.push((p, Some(c)));
                        }
                    }
                    self.use_ctx = Some(ctx);
                }
            }
            // An argument deciding a type parameter with others: checked
            // against its own unknown for it, joined with theirs below.
            let mut join = None;
            if !joined.is_empty() && !ready.contains_key(&k) {
                (t, ty) = self.insert(cx, t, ty);
                if let Val::Pi(_, _, Icit::Expl, dom, _, _) = self.force(&ty) {
                    let dom = expected.clone().unwrap_or((*dom).clone());
                    let (own, metas) = self.own_unknowns(cx, &dom, &joined);
                    if !metas.is_empty() {
                        expected = Some(own.clone());
                        join = Some((dom, own, metas));
                    }
                }
            }
            self.name_span = head_name_span;
            let param = match callee_con {
                Some(c) => self.g.cons[c.0 as usize].fields.iter().filter(|f| f.2 == Icit::Expl).nth(k).map(|f| field_named(&f.0)),
                None => callee_def.and_then(|d| self.fn_meta.get(&d)).and_then(|m| m.params.get(k)).map(|p| local_named(&p.0)),
            };
            // A class's function at a known instance whose own signature
            // takes this argument `own` (§9.8): it is given as the
            // instance's parameter, to use exactly once.
            if let Some(d) = callee_def {
                if expected.is_none() && join.is_none() && self.some_instance_owns(d, k) {
                    (t, ty) = self.insert(cx, t, ty);
                    match self.instance_own_param(cx, d, &t, &ty, k) {
                        Some(own) => ty = own,
                        // The instance isn't known yet, and one of the
                        // class's takes this argument `own`: whether a
                        // resource may be given here is decided once the
                        // argument decides the instance (`bind act k`).
                        None if !ready.contains_key(&k) && matches!(self.force(&ty), Val::Pi(_, Mult::Many, ..)) => {
                            own_later = Some((d, t.clone(), ty.clone()));
                            self.own_later = Some((a.span, None));
                        }
                        None => {}
                    }
                }
            }
            let dest = super::ArgDest {
                span: a.span,
                callee: self.src_marked(cx, head.span, false),
                param,
                head: matches!(ft.head(), Tm::Con(_) | Tm::Def(_)).then(|| ft.head().clone()),
                k,
            };
            let saved_dest = self.arg_dest.replace(dest);
            let (t2, ty2) = self.apply_one_as(cx, t, ty, head.span, a, expected, elem, ready.remove(&k));
            // Given `own` where the instance, known now, takes it so: one
            // use. Where it doesn't, the loss is reported now.
            if let (Some((d, t0, ty0)), Some((_, skipped))) = (own_later.take(), self.own_later.take()) {
                pending_own.push((k, d, t0, ty0, skipped));
            }
            self.arg_dest = saved_dest;
            if let (Some((dom, own, metas)), Tm::App(_, at, Icit::Expl, ..)) = (join, &t2) {
                joins.push(JoinArg { span: a.span, dom, own, tm: (**at).clone(), metas });
            }
            self.use_ctx = None;
            self.map_elem_sub = None;
            t = t2;
            ty = ty2;
        }
        self.join_args(cx, &joined, joins, &teqs);
        // Given `own` where the instance, known now, takes it so: one use.
        // Where it doesn't, the loss is reported now.
        let mut t = t;
        for (k, d, t0, ty0, skipped) in pending_own {
            if self.instance_own_param(cx, d, &t0, &ty0, k).is_some() {
                t = self.arg_used_once(&t, args.len() - 1 - k);
            } else if let Some((exp, given, tm, span, tail)) = skipped {
                self.once_into_many(cx, &exp, &given, &tm, span, tail);
            }
        }
        self.arg_of = saved_arg_of;
        self.head_fns = saved_head_fns;
        self.name_span = head_name_span;
        let (t, ty) = self.insert(cx, t, ty);
        // A call at a known instance whose function has a signature of its
        // own has that function's result type (#289).
        let (ty, typed) = match self.instance_call_type(cx, &t) {
            Some(ity) => (ity, true),
            None => (ty, false),
        };
        self.spec_calls(cx, &t, e.span, head.span, Called { elem: elem_sub, ty: given_to });
        let spans: Vec<Span> = args.iter().map(|a| a.span).collect();
        self.call_obligations(cx, &t, e.span, head.span, &spans, typed);
        if let (Tm::Con(c), given) = t.spine() {
            let given: Vec<Rc<Tm>> = given.into_iter().cloned().collect();
            self.note_con_use(cx, *c, &given, &spans, e.span);
        }
        if let (Tm::Def(d), given) = t.spine() {
            let given: Vec<Rc<Tm>> = given.into_iter().cloned().collect();
            self.note_new_cown(cx, *d, &given, e.span);
            self.note_call_args(head_use, *d, &given, args.iter().map(|a| a.span).collect(), false);
        }
        // A partial application (#578).
        let ty = self.refined_fn_type(cx, &t, ty);
        let ty = self.partial_once(cx, &t, applied, ty);
        (t, ty)
    }

    /// A branch of an `if` or `match` whose type is inferred (`expected`,
    /// an unknown the branches share, #616) is `ty`, which has a function
    /// to call exactly once where an earlier branch made the type one that
    /// may be called any number of times: the branches share a type with
    /// `own` wherever either has it (§8.4).
    fn join_once(&mut self, cx: &Cx, expected: &Val, ty: &Val) -> bool {
        match expected {
            Val::Neutral(Head::Meta(m), sp) if self.join_of(expected).is_some() => {
                let joined = self.or_once(cx.lvl(), expected, ty);
                let joined = self.eval(cx, &joined);
                crate::core::resolve_meta(&self.g, cx.lvl(), *m, sp, &joined)
            }
            _ => false,
        }
    }

    /// An unknown type that values (an `if`'s or `match`'s branches) are
    /// checked against to decide it together: their join (§7.5), which
    /// `joined_type` gives once they are checked. `earlier`: what earlier
    /// values of the join gave it (a part of earlier branches' type),
    /// without its refinements, which the join decides.
    pub fn join_placeholder(&mut self, cx: &Cx, earlier: Option<&Val>) -> (Val, MetaId) {
        let mv = self.fresh_meta_val(cx);
        let Val::Neutral(Head::Meta(m), _) = &mv else { unreachable!("a fresh unknown") };
        let m = *m;
        self.joins.insert(m, Vec::new());
        if let Some(ty) = earlier {
            let _ = unify(&self.g, cx.lvl(), &mv, &self.join_skeleton(ty));
        }
        (mv, m)
    }

    /// The join of the values checked against `mv`, the unknown `m` from
    /// `join_placeholder` (`facts`: the facts in scope where it was made);
    /// `mv` itself where none gave it a type of its own (each was checked
    /// against it, as a number against `Int`).
    pub fn joined_type(&mut self, cx: &Cx, facts: usize, m: MetaId, mv: &Val) -> Val {
        let branches = self.joins.remove(&m).unwrap_or_default();
        if branches.is_empty() {
            return mv.clone();
        }
        match self.join_branches(cx, facts, &branches) {
            Some(ty) => {
                self.unknowns_take_join(cx, &branches, &ty);
                ty
            }
            None => self.first_branch_type(&branches),
        }
    }

    /// A value of a type not known yet (a literal's, deciding whether it
    /// is a number) has the join's: the join of an unknown and `t` is `t`,
    /// so the unknown is `t`'s skeleton, and what it waits on is decided.
    pub fn unknowns_take_join(&mut self, cx: &Cx, branches: &[super::join::JoinBranch], joined: &Val) {
        let skel = self.join_skeleton(joined);
        for b in branches {
            if matches!(crate::core::force_meta(&self.g, b.ty.clone()), Val::Neutral(Head::Meta(_), _)) {
                let _ = unify(&self.g, cx.lvl(), &b.ty, &skel);
            }
        }
    }

    /// A branch built of parts each joined by itself (a tuple, a list), its
    /// term `t` and type `ty`: one of the values the join `expected` is
    /// of, as a branch whose type is inferred is.
    fn branch_of_parts(&mut self, cx: &Cx, expected: &Val, t: Tm, ty: Val, span: Span) -> Tm {
        let shared = self.join_skeleton(&ty);
        if !self.unify_at(cx, expected, &shared, span, "this expression") {
            return Tm::Error;
        }
        if self.once_lost(cx.lvl(), &ty, expected) && !self.join_once(cx, expected, &ty) {
            self.once_into_many(cx, expected, &ty, &t, span, false);
        }
        if let Some(m) = self.join_of(expected) {
            self.joins.entry(m).or_default().push(super::join::JoinBranch { ty: ty.clone(), cx: cx.clone(), tm: t.clone(), span });
        }
        self.last_inferred = Some(ty);
        t
    }

    /// The type of `t`, a function applied to some of its arguments: a
    /// closure holding them. If one must be used exactly once (its type is
    /// a resource, or it is a local that must be), so must the closure
    /// (§8.4). `applied`: how many arguments the function had before this
    /// call, and its type.
    fn partial_once(&mut self, cx: &Cx, t: &Tm, applied: (usize, Val), ty: Val) -> Val {
        let Val::Pi(.., Arrow::Fn) = self.force(&ty) else { return ty };
        let (n, mut cur) = applied;
        let args = t.spine().1;
        let mut once = false;
        for a in args.iter().skip(n) {
            let Val::Pi(_, m, i, dom, c, _) = self.force(&cur) else { return ty };
            if i == Icit::Expl && m != Mult::Zero && (self.val_linear(&dom) || self.holds_once(cx, a, 0).is_some()) {
                once = true;
            }
            cur = apply_closure(&self.g, &c, self.eval(cx, a));
        }
        if !once {
            return ty;
        }
        // Its parameters' names (`n` of `close_with f n`) are the
        // function's: shown only where its result type mentions them.
        fn unnamed(t: &Tm) -> Tm {
            match t {
                Tm::Pi(x, m, i, a, b, o) => {
                    let mut fv = std::collections::BTreeSet::new();
                    crate::core::free_vars(b, 0, &mut fv);
                    let x = if fv.contains(&0) || *m != Mult::Many { x.clone() } else { Rc::from("_") };
                    Tm::Pi(x, *m, *i, a.clone(), Rc::new(unnamed(b)), *o)
                }
                other => other.clone(),
            }
        }
        let q = super::once_fn(&unnamed(&quote(&self.g, cx.lvl(), &self.force(&ty))));
        self.eval(cx, &q)
    }

    /// Check the arguments after `k`, of a call whose type is `ty` from its
    /// argument `k` on, that can tell the types argument `k`'s waits for,
    /// into `ready`: those of a known type that isn't a function's, and
    /// doesn't depend on the arguments before it. One that decides a type
    /// parameter with others (`joined`) goes into `joins`, as in its turn.
    #[allow(clippy::too_many_arguments)]
    fn decide_first(
        &mut self,
        cx: &mut Cx,
        ty: &Val,
        k: usize,
        (args, callee, name_span): (&[&Expr], Option<DefId>, Span),
        joined: &[MetaId],
        joins: &mut Vec<JoinArg>,
        ready: &mut HashMap<usize, (Tm, Val)>,
    ) {
        let l = cx.lvl();
        let mut r = ty.clone();
        for (j, a) in args.iter().enumerate().skip(k) {
            let Val::Pi(_, m, Icit::Expl, dom, c, _) = self.force(&r) else { return };
            r = apply_closure(&self.g, &c, Val::var(l + j - k));
            if j == k || ready.contains_key(&j) || matches!(a.kind, ExprKind::Lambda(..)) {
                continue;
            }
            let q = quote(&self.g, l + j - k, &dom);
            let in_place = has_pi(&q)
                || mentions_level_from(&q, l + j - k, l, 0)
                || callee.is_some_and(|d| self.some_instance_owns(d, j))
                || !self.head_checks_aliases && self.is_direct_alias(&dom)
                || self.refinement_waits(&dom, l);
            if in_place {
                continue;
            }
            let (own, metas) = self.own_unknowns(cx, &dom, joined);
            self.name_span = name_span;
            self.alias_covered = self.head_checks_aliases && self.is_direct_alias(&own);
            let erased = m == Mult::Zero;
            self.in_erased += erased as usize;
            let at = self.check(cx, a, &own, false);
            self.in_erased -= erased as usize;
            if !metas.is_empty() {
                joins.push(JoinArg { span: a.span, dom: (*dom).clone(), own, tm: at.clone(), metas });
            }
            let av = self.eval(cx, &at);
            ready.insert(j, (at, av));
        }
    }

    /// The type parameters of this call (unknowns made since `start`) that
    /// two or more of its arguments decide, or one and a type equation of
    /// the call's (`teqs`, §9.3): those whose parameters' types mention
    /// them outside a function type. One that a function type mentions is
    /// left to be decided in order, as before.
    fn joined_params(&self, cx: &Cx, ty: &Val, args: &[&Expr], ready: &HashMap<usize, (Tm, Val)>, start: usize, teqs: &[(Val, Val)]) -> Vec<MetaId> {
        let mut doms = Vec::new();
        let mut r = ty.clone();
        for k in 0..args.len() {
            let Val::Pi(_, _, Icit::Expl, dom, c, _) = self.force(&r) else { break };
            doms.push((quote(&self.g, cx.lvl() + k, &dom), !ready.contains_key(&k)));
            r = apply_closure(&self.g, &c, Val::var(cx.lvl() + k));
        }
        let mut once = Vec::new();
        for (a, b) in teqs {
            metas_in(&quote(&self.g, cx.lvl(), a), &mut once);
            metas_in(&quote(&self.g, cx.lvl(), b), &mut once);
        }
        self.shared_unknowns(&doms, start, &once)
    }

    /// The type parameters (unknowns made since `start`, still unsolved)
    /// that two or more of the values given the types `doms` decide: those
    /// they mention outside a function type, or one, for those in `once`
    /// (a type equation's, which decides them with it). A value whose flag
    /// is false is already checked, and decides nothing. One that a
    /// function type mentions is left to be decided in order, since a join
    /// could ask a function to accept more than it does.
    fn shared_unknowns(&self, doms: &[(Tm, bool)], start: usize, once: &[MetaId]) -> Vec<MetaId> {
        let mut count: Vec<(MetaId, usize)> = Vec::new();
        let mut in_fn: Vec<MetaId> = Vec::new();
        for (q, open) in doms {
            let mut ms = Vec::new();
            self.decided_by(q, &mut ms);
            ms.retain(|m| {
                m.0 as usize >= start
                    && self.g.meta(*m).is_none()
                    && self.g.meta_origins.borrow().get(m).is_some_and(|o| o.is_type && o.arity == 0)
            });
            if has_pi(q) {
                in_fn.extend(ms);
            } else if *open {
                for m in ms {
                    match count.iter_mut().find(|(x, _)| *x == m) {
                        Some((_, n)) => *n += 1,
                        None => count.push((m, 1)),
                    }
                }
            }
        }
        count.into_iter().filter(|(m, n)| (*n >= 2 || once.contains(m)) && !in_fn.contains(m)).map(|(m, _)| m).collect()
    }

    /// The unknowns a value of type `t` can decide: those `t` mentions
    /// outside a class's type, which doesn't tell which type it is of
    /// (`Seq.Elem ?s`, §9.8).
    pub(super) fn decided_by(&self, t: &Tm, out: &mut Vec<MetaId>) {
        match t {
            Tm::Meta(m) if !out.contains(m) => out.push(*m),
            _ if matches!(t.head(), Tm::Def(d) if self.g.assoc_def(*d).is_some()) => {}
            _ => {
                t.any_sub(|s, _| {
                    self.decided_by(s, out);
                    false
                });
            }
        }
    }

    /// The parts of a literal (a list's elements, a tuple's items, `x ::
    /// xs`), each checked against its type in `tys`. A type parameter still
    /// unknown that two or more of these types mention is decided by all
    /// the parts together, as their join (§7.5), not by the first: each
    /// part is checked against an unknown of its own for it, as an argument
    /// deciding a call's type parameter with others is.
    fn check_parts(&mut self, cx: &mut Cx, items: &[&Expr], tys: &[Val]) -> Vec<Tm> {
        let doms: Vec<(Tm, bool)> = tys.iter().map(|t| (quote(&self.g, cx.lvl(), t), true)).collect();
        let joined = self.shared_unknowns(&doms, 0, &[]);
        let mut ts = Vec::new();
        let mut joins = Vec::new();
        for (it, ty) in items.iter().zip(tys) {
            let (own, metas) = self.own_unknowns(cx, ty, &joined);
            let t = self.check_part(cx, it, &own);
            if !metas.is_empty() {
                joins.push(JoinArg { span: it.span, dom: ty.clone(), own, tm: t.clone(), metas });
            }
            ts.push(t);
        }
        self.join_args(cx, &joined, joins, &[]);
        ts
    }

    /// `dom` with each of the unknowns `joined` it mentions, still unsolved,
    /// replaced by a fresh one: the type a value deciding them with others
    /// is checked against, and the pairs replaced.
    pub fn own_unknowns(&mut self, cx: &Cx, dom: &Val, joined: &[MetaId]) -> (Val, Vec<(MetaId, MetaId)>) {
        let mut q = quote(&self.g, cx.lvl(), dom);
        let mut pairs = Vec::new();
        for &m in joined {
            if self.g.meta(m).is_some() || meta_app(&q, m).is_none() {
                continue;
            }
            let fresh = self.g.fresh_meta();
            let origin = self.g.meta_origins.borrow().get(&m).cloned();
            if let Some(o) = origin {
                self.g.meta_origins.borrow_mut().insert(fresh, o);
            }
            q = rename_meta(&q, m, fresh);
            pairs.push((m, fresh));
        }
        if pairs.is_empty() {
            return (dom.clone(), pairs);
        }
        (self.eval(cx, &q), pairs)
    }

    /// Decide the type parameters `joined` from the values checked against
    /// their own unknowns for them (`own_unknowns`): each is the join of
    /// what the values gave it (numbers' ranges joined, #616), so no value
    /// decides it before the others; with the call's type equations about
    /// it (`teqs`), the least type above the join at which they hold
    /// (§9.3). Each value is then checked against its parameter's type, as
    /// it would have been against it directly.
    pub fn join_args(&mut self, cx: &Cx, joined: &[MetaId], args: Vec<JoinArg>, teqs: &[(Val, Val)]) {
        if args.is_empty() {
            return;
        }
        for &m in joined {
            if self.g.meta(m).is_some() {
                continue;
            }
            let mut found: Option<Val> = None;
            let mut constants = Vec::new();
            let mut target = None;
            // A value whose type holds the parameter in an invariant
            // position (`Cell a`) decides it exactly (§7.5): no join may
            // widen it, and the other values are checked against it.
            let mut exact = false;
            for a in &args {
                let Some(&(_, own)) = a.metas.iter().find(|(x, _)| *x == m) else { continue };
                let q = quote(&self.g, cx.lvl(), &a.dom);
                let Some(app) = meta_app(&q, m) else { continue };
                let v = self.eval(cx, &rename_meta(&app, m, own));
                if target.is_none() {
                    target = Some((self.eval(cx, &app), app.clone()));
                }
                // A class's type read from a dictionary not found yet
                // (`Seq.Elem s` of a call on a literal): the dictionary the
                // types known so far choose, and the instance's type, which
                // is what the value gives the parameter (the literal's
                // elements' unknown type, joined with the others').
                self.find_type_dicts(&v);
                let v = force_meta(&self.g, v);
                let v = crate::core::class_type_at(&self.g, &v).unwrap_or(v);
                if exact {
                    continue;
                }
                if !matches!(v, Val::Neutral(Head::Meta(_), _)) && self.holds_invariantly(cx, &a.dom, m) {
                    found = Some(v);
                    constants.clear();
                    exact = true;
                    continue;
                }
                if matches!(v, Val::Neutral(Head::Meta(_), _)) {
                    // A number whose type isn't decided yet: its value's
                    // range, as for a branch (#616), once another value
                    // decides it is a number. At any depth, a number
                    // literal's (`Some 300`).
                    if let Some(n) = self.known_int(cx, &a.tm).filter(|_| matches!(q.head(), Tm::Meta(x) if *x == m)) {
                        constants.push(super::interval::Range::exact(n));
                    } else if let Some(r) = self.literal_range(&v) {
                        constants.push(r);
                    }
                    continue;
                }
                found = Some(match found {
                    None => v,
                    Some(j) => self.join_types(cx, &j, &v),
                });
            }
            if let Some(j) = &mut found {
                for r in constants {
                    let c = self.range_type(r);
                    *j = self.join_types(cx, j, &c);
                }
            }
            if let (Some((t, app)), Some(j)) = (target, found) {
                let j = if exact || teqs.is_empty() { j } else { self.decide_by_teqs(cx, m, &app, j, teqs) };
                let _ = unify(&self.g, cx.lvl(), &t, &j);
            }
        }
        for a in args {
            // What the value gave its own type, before an unknown one is
            // solved to its parameter's below.
            let before = self.peel(&a.own);
            if !self.unify_at(cx, &a.dom, &a.own, a.span, "this expression") {
                continue;
            }
            if let Some(g) = self.refined_mismatch(cx, &a.dom, &a.own, a.span) {
                self.report_gained(cx, &a.dom, &a.own, &g, a.span, "this expression");
                continue;
            }
            // A range its own is within already.
            let within = self.is_range(&a.dom)
                && match (self.type_range(&a.dom), self.type_range(&before)) {
                    (Some(j), Some(r)) => j.holds(r),
                    _ => false,
                };
            if !within {
                self.check_top(cx, &a.dom, Some(&a.own), Some(&before), &a.tm, a.span);
            }
        }
    }

    /// The conditions on a type's parameters, for its application to `env`
    /// at `span` (#136).
    pub fn oblige_ty_conds(&mut self, cx: &Cx, span: Span, tid: TyId, env: Vec<Val>) {
        let Some(conds) = self.ty_conds.get(&tid).cloned() else { return };
        let ty = self.named_ty(tid);
        let written = self.src_marked(cx, span, true);
        for p in &conds {
            let goal = self.inst_pred(p, env.clone());
            let kind = ObKind::TypeParams { ty: ty.clone(), written: written.clone() };
            self.oblige_noted(cx, span, kind, p.text.clone(), goal, super::refine::inherited(&p.text, &p.via, &self.g));
        }
    }

    /// A deferred type application's conditions (`DeferredCond`), in the
    /// signature's context `cx`, every precondition known. The application
    /// may be under binders of its own, a function type's parameters
    /// (`g~(n~Nat -> Box (n + 1))`): those are bound again after the
    /// signature's locals, with their types and the facts known of them
    /// where it was written, so its conditions are asked for every value of
    /// them (#949).
    pub fn oblige_deferred_cond(&mut self, cx: &Cx, d: DeferredCond) {
        let at = &d.cx;
        // The locals the two contexts share: the same bindings, not merely
        // locals at the same levels (a function type's parameter takes the
        // level of a later parameter of the signature).
        let base = (0..at.lvl().min(cx.lvl()))
            .take_while(|&k| Rc::ptr_eq(&at.locals[k].name, &cx.locals[k].name))
            .count();
        if base == at.lvl() {
            return self.oblige_ty_conds(cx, d.span, d.tid, d.env);
        }
        // A value over `at`'s first `n` locals, with those after `base`
        // moved to after `cx`'s.
        let l = cx.lvl();
        let moved = |g: &crate::core::Globals, n: usize, v: &Val| -> Val {
            let env: crate::core::Env = (0..n).map(|k| Val::var(if k < base { k } else { l + k - base })).collect::<Vec<_>>().into();
            eval(g, &env, &quote(g, n, v))
        };
        let moved_fact = |g: &crate::core::Globals, n: usize, v: &Val| -> Val { self.stated(|| moved(g, n, v)) };
        let mut inner = cx.clone();
        for k in base..at.lvl() {
            let ty = moved(&self.g, k, &at.locals[k].ty);
            inner.bind(&at.locals[k].name, ty, Mult::Zero);
        }
        for f in at.facts.iter() {
            if f.lvl > base {
                inner.assume(moved_fact(&self.g, at.lvl(), &f.v));
            }
        }
        let env = d.env.iter().map(|v| moved(&self.g, at.lvl(), v)).collect();
        self.oblige_ty_conds(&inner, d.span, d.tid, env);
    }

    /// The conditions on its type's parameters (#136) where constructor `c`
    /// is used, whatever its arity, as a value or partly applied too: it
    /// builds a value of the type at the parameters `args` begins with,
    /// which no one need have written (`V (neg ())`, whose `n` is the
    /// `Tag n` it is given). `spans`: its explicit arguments, one of which
    /// may be what decides the parameters a condition is about.
    ///
    /// Where the type is written too, its conditions are asked there:
    /// `drop_known_conds` leaves these out once the types are known.
    fn con_ty_conds(&mut self, cx: &Cx, c: ConId, args: &[Rc<Tm>], span: Span, spans: &[Span]) {
        let tid = self.g.cons[c.0 as usize].ty;
        let np = self.g.arity_ty(tid);
        if args.len() < np {
            return;
        }
        let conds = self.ty_conds.get(&tid).cloned().unwrap_or_default();
        // Most constructors' types ask nothing of their parameters.
        if conds.is_empty() && !self.con_finds_parts(c) {
            return;
        }
        let taken = self.taken_by_con(c, args, spans, span);
        self.params_fit(cx, &taken);
        let env: Vec<Val> = args[..np].iter().map(|a| self.eval(cx, a)).collect();
        let ty = self.named_ty(tid);
        for p in &conds {
            if let Some((k, _)) = p.alias {
                if self.nat_pred_holds(cx, p, &env[k]) {
                    continue;
                }
            }
            self.oblige_taken(cx, &taken, p, &env, ObKind::BuiltParams { ty: ty.clone() });
        }
    }

    /// The arguments of type `tid`'s application, in the order it takes
    /// them, as its header's parameters are stored: its dictionaries last.
    fn ty_args_stored(&self, tid: TyId, args: &[Rc<Tm>]) -> Vec<Rc<Tm>> {
        let order = self.g.ty_order(tid);
        let mut out: Vec<Rc<Tm>> = args.to_vec();
        for (a, k) in args.iter().zip(&order) {
            out[*k] = a.clone();
        }
        out
    }

    /// Preconditions of a call and invariants of a constructor application (§7.1).
    /// `spans`: its explicit arguments, as written.
    fn call_obligations(&mut self, cx: &Cx, t: &Tm, span: Span, head_span: Span, spans: &[Span], typed: bool) {
        let (h, args) = t.spine();
        let args: Vec<Rc<Tm>> = args.into_iter().cloned().collect();
        match h {
            Tm::Def(d) => {
                // A class's function: its dictionary may be found through a
                // refinement alias (#226).
                if self.class_methods.contains(d) {
                    self.class_calls.push(PendingPre { cx: cx.clone(), call: t.clone(), span, owner: self.cur_fn, in_spec: self.in_spec, typed: false, spans: spans.to_vec() });
                    // Which descriptors it needs, where it is compiled: its
                    // instance's function's, or its dictionary's (§9.11),
                    // once that is known.
                    if self.in_spec == 0 && self.in_proof == 0 {
                        if let Some(Tm::Meta(m)) = self.method_layout(*d).and_then(|lay| args.get(lay.dict).map(|a| a.head())) {
                            self.class_call_insts.push((*m, cx.lvl(), t.clone()));
                        }
                    }
                }
                // Only what is needed: most calls have no measure to compare
                // and no precondition, and evaluating their arguments for
                // nothing was much of the time this took.
                // Its type equations (#209), at this call's types.
                self.want_call_teqs(cx, *d, t, &args, span);
                let Some(spec) = self.specs.get(d) else { return };
                let (n, measured, pres) = (spec.n_binders, spec.measure.is_some(), spec.preds.iter().any(|p| !p.is_post));
                if args.len() >= n {
                    self.saturated_heads.insert(head_span);
                    let caller_measured = self.cur_fn.and_then(|c| self.specs.get(&c)).is_some_and(|s| s.measure.is_some());
                    if measured && caller_measured {
                        let env: Vec<Val> = args[..n].iter().map(|a| self.eval(cx, a)).collect();
                        self.measure_obligation(cx, *d, &env, span, None);
                    } else if !measured && !caller_measured {
                        self.note_rec_call(cx, *d, &args[..n], span);
                    }
                }
                if self.fn_finds_parts(*d) {
                    let taken = self.taken_by_fn(*d, n, &args, spans, span);
                    self.params_fit(cx, &taken);
                }
                if !pres {
                    return;
                }
                let spec = self.specs[d].clone();
                let name = self.named_def(*d);
                // A class's function: at a known instance whose function has
                // a signature of its own, that signature's preconditions
                // (#225), partially applied too (#252). Which instance is
                // known once the dictionaries are found, at the end of the
                // module.
                if self.class_methods.contains(d) {
                    self.pending_class_pres.push(PendingPre { cx: cx.clone(), call: t.clone(), span, owner: self.cur_fn, in_spec: self.in_spec, typed, spans: spans.to_vec() });
                    return;
                }
                if args.len() < spec.n_binders {
                    self.partial_pre_obligations(cx, h, &name, &args, span, spans);
                    return;
                }
                self.pre_obligations(cx, *d, &name, &args, t, span, spans);
            }
            Tm::TyCon(tid) => {
                // Partly applied (`Two 3` for a `Int -> Type`): its
                // conditions about the arguments given, the others in its
                // type (`refined_fn_type`).
                if args.len() < self.g.arity_ty(*tid) {
                    let name = self.named_ty(*tid);
                    self.partial_pre_obligations(cx, h, &name, &args, span, spans);
                    return;
                }
                let args = self.ty_args_stored(*tid, &args);
                // Its type equations (#209), outside a signature (which
                // asks them of its result's type only).
                if !self.sig_types {
                    if let Some(teqs) = self.ty_teqs.get(tid).cloned() {
                        let env: Vec<Val> = args.iter().map(|a| self.eval(cx, a)).collect();
                        for q in teqs {
                            self.want_type_teq(cx, *tid, &env, &q, span);
                        }
                    }
                }
                // Wherever a type is applied, its conditions on its
                // parameters must hold (#136).
                if !self.ty_conds.contains_key(tid) {
                    return;
                }
                let env: Vec<Val> = args.iter().map(|a| self.eval(cx, a)).collect();
                if let Some(d) = &mut self.ty_cond_defer {
                    d.push(DeferredCond { span, tid: *tid, env, cx: cx.clone() });
                    return;
                }
                self.oblige_ty_conds(cx, span, *tid, env);
            }
            Tm::Con(c) => {
                self.want_con_teqs(cx, *c, &args, span);
                self.con_ty_conds(cx, *c, &args, span, spans);
                let Some(invs) = self.con_invs.get(c).cloned() else { return };
                let name = self.named_con(*c);
                // Partially applied: its invariants are its preconditions
                // (§7.1), those about the other fields in its type
                // (`refined_fn_type`).
                if args.len() < self.g.arity_con(*c) {
                    self.partial_pre_obligations(cx, h, &name, &args, span, spans);
                    return;
                }
                let env: Vec<Val> = args.iter().map(|a| self.eval(cx, a)).collect();
                let taken = self.taken_by_con(*c, &args, spans, span);
                for p in &invs {
                    if let Some((k, _)) = p.alias {
                        if env.get(k).is_some_and(|a| self.nat_pred_holds(cx, p, a)) {
                            continue;
                        }
                    }
                    self.oblige_taken(cx, &taken, p, &env, ObKind::Invariant { con: name.clone() });
                }
            }
            Tm::Var(_) => {
                // A local defined as a class's function (#252): a call of
                // it is a call of the class's function; a partial one, a
                // use of it as a value.
                if let Some((m, f, call, saturated)) = self.class_use(cx, t) {
                    if saturated {
                        self.class_local_calls.push((m, PendingPre { cx: cx.clone(), call, span, owner: self.cur_fn, in_spec: self.in_spec, typed: false, spans: spans.to_vec() }));
                    } else {
                        self.class_value_uses.push((m, f, span, false));
                    }
                }
            }
            _ => {}
        }
    }

    /// The preconditions of `h`, a function or a constructor, partially
    /// applied to `args` (#578) that are about those arguments alone; the
    /// others are in its type (`refined_fn_type`).
    /// `spans`: the explicit ones, as written.
    fn partial_pre_obligations(&mut self, cx: &Cx, h: &Tm, name: &Text, args: &[Rc<Tm>], span: Span, spans: &[Span]) {
        let Some((n, preds)) = self.value_spec(h) else { return };
        let given = args.len();
        let total = n + 1;
        let written = self.src_marked(cx, span, true);
        let kind = || match h {
            Tm::Con(_) => ObKind::Invariant { con: name.clone() },
            Tm::TyCon(_) => ObKind::TypeParams { ty: name.clone(), written: written.clone() },
            _ => ObKind::Pre { callee: name.clone() },
        };
        let now = preds.iter().filter(|p| !p.is_post && !mentions_level_from(&p.tm, total, given, 0));
        let mut env: Vec<Val> = args.iter().map(|a| self.eval(cx, a)).collect();
        for k in given..total {
            env.push(Val::var(usize::MAX / 2 + k));
        }
        let taken = match h {
            Tm::Def(d) => Some(self.taken_by_fn(*d, n, args, spans, span)),
            Tm::Con(c) => Some(self.taken_by_con(*c, args, spans, span)),
            _ => None,
        };
        for p in now {
            match &taken {
                Some(taken) => self.oblige_taken(cx, taken, p, &env, kind()),
                None => {
                    let goal = self.inst_pred(p, env.clone());
                    self.oblige_noted(cx, span, kind(), p.text.clone(), goal, super::refine::inherited(&p.text, &p.via, &self.g));
                }
            }
        }
    }

    /// `t` as a class's function applied to its dictionary, an unknown
    /// (#252): itself, or a local defined as one applied to arguments.
    /// The unknown, the class's function, the application, and whether it
    /// has all the function's arguments.
    pub(super) fn class_use(&self, cx: &Cx, t: &Tm) -> Option<(MetaId, DefId, Tm, bool)> {
        let (m, term) = match t.head() {
            Tm::Def(f) => {
                let lay = self.method_layout(*f)?;
                let (_, args) = t.spine();
                let Tm::Meta(m) = args.get(lay.dict)?.head() else { return None };
                (*m, t.clone())
            }
            Tm::Var(i) => {
                let l = cx.lvl().checked_sub(i + 1)?;
                if cx.locals.get(l)?.bound {
                    return None;
                }
                let Val::Neutral(Head::Def(f), sp) = &cx.env[l] else { return None };
                let lay = self.method_layout(*f)?;
                let Some(Elim::App(Val::Neutral(Head::Meta(m), dsp), _)) = sp.get(lay.dict) else { return None };
                if !dsp.is_empty() {
                    return None;
                }
                (*m, quote(&self.g, cx.lvl(), &self.eval(cx, t)))
            }
            _ => return None,
        };
        let (Tm::Def(f), args) = term.spine() else { return None };
        if !self.class_methods.contains(f) {
            return None;
        }
        let saturated = args.len() >= self.method_layout(*f)?.arity;
        Some((m, *f, term.clone(), saturated))
    }

    /// Is `h` an instance's function with a signature of its own (#225),
    /// in its instance's dictionary?
    fn refined_in_dict(&self, h: &Tm) -> bool {
        matches!(h, Tm::Def(d) if self.refined_inst_fns.contains(d))
            && self.cur_fn.is_some_and(|f| self.g.well_known.dict_fns.contains(&f))
    }

    /// A call `t` of a class's function with all its arguments, where the
    /// dictionary is a known instance's whose function has a signature of
    /// its own (#289): that function's result type at the call's
    /// arguments, as a value of it would give (`instance_value`). `None`
    /// otherwise, where the instance isn't known yet (the class's result
    /// type then, with what the class promises checked at the call once it
    /// is: `known_result_obligations`), or where the dictionary is found
    /// through a refinement alias.
    fn instance_call_type(&mut self, cx: &Cx, t: &Tm) -> Option<Val> {
        let Tm::Def(d) = t.head() else { return None };
        if !self.class_methods.contains(d) || self.refined_inst_fns.is_empty() {
            return None;
        }
        let Some((m, _, _, true)) = self.class_use(cx, t) else { return None };
        if !self.inst_reqs.is_empty() {
            self.solve_instances(false);
            self.retry_waiting(false);
        }
        // Through a refinement alias (`Nat`'s dictionary is `Int`'s), the
        // class's result type at the alias, checked as such (#226).
        if self.alias_dicts.iter().any(|a| a.meta == Some(m)) {
            return None;
        }
        let call = crate::core::zonk_metas(&self.g, cx.lvl(), t);
        let direct = crate::native::ir::known_instance(&self.g, &call)?;
        let (Tm::Def(f), iargs) = direct.spine() else { return None };
        if !self.refined_inst_fns.contains(f) {
            return None;
        }
        let mut ty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[f.0 as usize].ty);
        for a in iargs {
            let Val::Pi(_, _, _, _, c, _) = self.force(&ty) else { return None };
            ty = apply_closure(&self.g, &c, self.eval(cx, a));
        }
        (!matches!(self.force(&ty), Val::Pi(..))).then_some(ty)
    }

    /// The functions `head`, a call's head that isn't a name, can give,
    /// each where it is named: those in its value's places (an `if`'s
    /// branches, a `match`'s arms, a lambda's body where the lambda is
    /// applied, a block's last line), each named for a function of this
    /// program or another module. `n` arguments are passed to it.
    fn fns_given(&self, cx: &Cx, head: &Expr, n: usize) -> Vec<(Span, DefId)> {
        let mut out = Vec::new();
        let mut todo = vec![head];
        // A lambda given more arguments than it takes: its body gives the
        // function applied to the rest.
        if let ExprKind::Lambda(ps, body) = &head.kind {
            if n > ps.len() {
                todo = vec![&**body];
            }
        }
        while let Some(e) = todo.pop() {
            match &e.kind {
                ExprKind::Var(_) | ExprKind::Field(..) => {
                    if let Some(super::Sym::Def(d)) = self.named(e, Some(cx), false) {
                        out.push((e.span, d));
                    }
                }
                ExprKind::If(_, t, f) => todo.extend([&**f, &**t]),
                ExprKind::Match(_, arms) => todo.extend(arms.iter().rev().map(|a| &a.body)),
                ExprKind::App(f, _) => match &f.kind {
                    ExprKind::Lambda(ps, body) if ps.len() == 1 => todo.push(body),
                    _ => {}
                },
                ExprKind::Block(b) => todo.push(&b.result),
                _ => {}
            }
        }
        out
    }

    /// A label for each function the call's head can give, saying what it
    /// requires (`head_fns`).
    fn head_fn_labels(&self) -> Vec<(Span, Text)> {
        self.head_fns
            .iter()
            .map(|(at, d)| {
                let name = self.named_def(*d);
                let pres: Vec<Text> = self
                    .specs
                    .get(d)
                    .map(|s| s.preds.iter().filter(|p| !p.is_post).map(|p| text!("`{}`", crate::elab::first_line(&p.text))).collect())
                    .unwrap_or_default();
                let text = if pres.is_empty() { text!("`{name}` requires nothing") } else { text!("`{name}` requires {}", pres.joined(", ")) };
                (*at, text)
            })
            .collect()
    }

    /// The preconditions of `d`, called with `args` (at least its binders)
    /// as `t`; `name` is the callee as shown.
    /// `spans`: its explicit arguments, as written.
    #[allow(clippy::too_many_arguments)]
    fn pre_obligations(&mut self, cx: &Cx, d: DefId, name: &Text, args: &[Rc<Tm>], t: &Tm, span: Span, spans: &[Span]) {
        let Some(spec) = self.specs.get(&d).cloned() else { return };
        let mut env: Vec<Val> = args[..spec.n_binders].iter().map(|a| self.eval(cx, a)).collect();
        env.push(self.eval(cx, t));
        let taken = self.taken_by_fn(d, spec.n_binders, args, spans, span);
        for p in spec.preds.iter().filter(|p| !p.is_post) {
            if let Some((k, _)) = p.alias {
                if env.get(k).is_some_and(|a| self.nat_pred_holds(cx, p, a)) {
                    continue;
                }
            }
            self.oblige_taken(cx, &taken, p, &env, ObKind::Pre { callee: name.clone() });
        }
    }

    /// The preconditions of calls of classes' functions, once their
    /// dictionaries are found (#225): at a known instance whose function
    /// has a signature of its own, its preconditions; otherwise the
    /// class's.
    pub(super) fn class_call_obligations(&mut self) {
        let pending = std::mem::take(&mut self.pending_class_pres);
        let saved = (self.cur_fn, self.in_spec);
        for PendingPre { cx, call, span, owner, in_spec, typed, spans } in pending {
            (self.cur_fn, self.in_spec) = (owner, in_spec);
            let call = crate::core::zonk_metas(&self.g, cx.lvl(), &call);
            let (h, args) = call.spine();
            let Tm::Def(d) = h else { continue };
            let name = self.named_def(*d);
            let args: Vec<Rc<Tm>> = args.into_iter().cloned().collect();
            if self.specs.get(d).is_some_and(|s| args.len() < s.n_binders) {
                // Partially applied (#252): the instance's preconditions
                // about the arguments given, at a known instance whose
                // function has a signature of its own.
                match self.instance_value(&cx, &call) {
                    Some((direct, _)) => {
                        let (Tm::Def(f), iargs) = direct.spine() else { continue };
                        let iargs: Vec<Rc<Tm>> = iargs.into_iter().cloned().collect();
                        self.partial_pre_obligations(&cx, &Tm::Def(*f), &name, &iargs, span, &spans);
                    }
                    None => {
                        let d = Tm::Def(*d);
                        self.partial_pre_obligations(&cx, &d, &name, &args, span, &spans);
                    }
                }
                continue;
            }
            let direct = crate::native::ir::known_instance(&self.g, &call);
            if let Some(direct) = direct {
                let (ih, iargs) = direct.spine();
                if let Tm::Def(f) = ih {
                    if self.refined_inst_fns.contains(f) && self.specs.get(f).is_some_and(|s| iargs.len() >= s.n_binders) {
                        let iargs: Vec<Rc<Tm>> = iargs.into_iter().cloned().collect();
                        self.pre_obligations(&cx, *f, &name, &iargs, &direct, span, &spans);
                        if !typed {
                            self.known_result_obligations(&cx, *d, *f, &args, &iargs, &direct, span);
                        }
                        continue;
                    }
                }
            }
            let d = *d;
            self.pre_obligations(&cx, d, &name, &args, &call, span, &spans);
        }
        (self.cur_fn, self.in_spec) = saved;
    }

    /// A call of class function `d` (its arguments `args`) at a known
    /// instance whose function `f` (its arguments `iargs`) has a signature
    /// of its own; `call` is it as a call of `f`, whose type is the
    /// instance's: the class's is what is to be shown. The call checked `f`'s preconditions, so the
    /// class's refined result type holds only where the class's
    /// preconditions do too. Elsewhere, each refinement in the class's
    /// result type that the instance's result type doesn't have must
    /// follow from what is known of the call (the instance's signature at
    /// its arguments).
    #[allow(clippy::too_many_arguments)]
    fn known_result_obligations(&mut self, cx: &Cx, d: DefId, f: DefId, args: &[Rc<Tm>], iargs: &[Rc<Tm>], call: &Tm, span: Span) {
        let Some(spec) = self.specs.get(&d).cloned() else { return };
        let pres: Vec<_> = spec.preds.iter().filter(|p| !p.is_post).cloned().collect();
        if pres.is_empty() || args.len() < spec.n_binders {
            return;
        }
        // The result's type at these arguments: the class's, the instance's.
        let at = |e: &Self, def: DefId, args: &[Rc<Tm>]| -> Option<(Val, Vec<(Name, Val)>)> {
            let mut ty = eval(&e.g, &crate::core::Env::new(), &e.g.defs[def.0 as usize].ty);
            let mut doms = Vec::new();
            for a in args {
                let Val::Pi(x, _, _, dom, c, _) = e.force(&ty) else { return None };
                doms.push((x.clone(), (*dom).clone()));
                ty = apply_closure(&e.g, &c, e.eval(cx, a));
            }
            (!matches!(e.force(&ty), Val::Pi(..))).then_some((ty, doms))
        };
        let (Some((cty, doms)), Some((ity, _))) = (at(self, d, args), at(self, f, iargs)) else { return };
        let lvl = cx.lvl();
        let env = cx.env.to_vec();
        // `None`: a refinement under a recursive type, which a call can't
        // be shown to give but where the class's preconditions hold.
        let goals = self.alias_goals_pub(&env, call, &cty, &ity);
        if goals.as_ref().is_some_and(|g| g.is_empty()) {
            return;
        }
        // Where the class's preconditions hold, the instance's signature
        // refines the class's (E0371): nothing to prove.
        let mut penv: Vec<Val> = args[..spec.n_binders].iter().map(|a| self.eval(cx, a)).collect();
        penv.push(self.eval(cx, call));
        let mut held = self.bool_lit(true);
        for p in pres.iter().rev() {
            let v = self.inst_pred(p, penv.clone());
            held = self.if_tm(quote(&self.g, lvl, &v), held, self.bool_lit(false));
        }
        // The class's preconditions at the call's arguments (`-5 > 0`).
        let names: Vec<(String, Text)> = doms
            .iter()
            .zip(&penv)
            .filter(|((x, _), _)| x.as_ref() != "_")
            .map(|((x, _), v)| {
                let shown = self.show_val(cx, v);
                (x.to_string(), if shown.contains(' ') { text!("({shown})") } else { shown })
            })
            .collect();
        let pre_texts = pres.iter().map(|p| rename_words(&p.text, &names)).collect::<Vec<_>>();
        let pre_text = pre_texts.iter().map(|p| text!("`{p}`")).collect::<Vec<_>>().joined(" and ");
        let call_text = self.src_marked(cx, span, false);
        let member = crate::core::mark(Marked::Def(d), self.g.defs[d.0 as usize].name.rsplit('.').next().unwrap_or_default());
        // The instance, as its dictionary's type shows it (`Pos Box`).
        let inst = doms.iter().find_map(|(_, t)| match self.force(t) {
            Val::TyCon(c, _) if self.class_defs.contains_key(&c) => Some(self.show_val(cx, t)),
            _ => None,
        });
        let inst = inst.unwrap_or_default();
        let Some(goals) = goals else {
            let kind = ObKind::KnownResult { call: call_text, alias: self.show_val(cx, &cty), inside: false, pres: pre_text.clone(), inst, member };
            let goal = self.eval(cx, &held);
            self.oblige(cx, span, kind, pre_texts.joined(" and "), goal, None);
            return;
        };
        for (g, text, alias, inside, path) in goals {
            let text = if inside {
                text
            } else {
                let subject = self.g.alias_subject.get(&alias).map(|s| s.to_string()).unwrap_or_default();
                rename_words(&text, &[(subject, if call_text.contains(' ') { text!("({call_text})") } else { call_text.clone() })])
            };
            let goal = self.if_tm(held.clone(), self.bool_lit(true), g);
            let goal = self.eval(cx, &goal);
            let kind = ObKind::KnownResult {
                call: call_text.clone(),
                alias: self.named_def(alias),
                inside,
                pres: pre_text.clone(),
                inst: inst.clone(),
                member: member.clone(),
            };
            let notes = super::refine::inherited(&text, &path, &self.g);
            self.oblige_noted(cx, span, kind, text, goal, notes);
        }
    }

    /// A call of `callee` from a function with a measure: the callee's measure at
    /// the arguments must be lexicographically below the caller's (§5.3).
    /// Kept only if both turn out to be in one recursive group.
    pub(super) fn measure_obligation(&mut self, cx: &Cx, callee: DefId, args: &[Val], span: Span, via: Option<Text>) {
        let Some(caller) = self.cur_fn else { return };
        let (Some(cs), Some(ks)) = (self.specs.get(&caller).cloned(), self.specs.get(&callee).cloned()) else { return };
        let (Some((mine, text, _)), Some((theirs, their_text, _))) = (cs.measure, ks.measure) else { return };
        // A size and a number can't be compared: E0304 at the group. A call
        // in a type or a specification is a call too (§5.3): the prover
        // assumes its postcondition, and the type checker may run it.
        if cs.sized.iter().zip(&ks.sized).any(|(a, b)| a != b) {
            return;
        }
        // With a `len` a size instead, still a size against a size.
        let by_size = self
            .measure_by_size(caller, &mine)
            .zip(self.measure_by_size(callee, &theirs))
            .filter(|(m, t)| m.iter().zip(&cs.sized).zip(t.iter().zip(&ks.sized)).all(|((m, a), (t, b))| (*a || self.is_size_tm(m)) == (*b || self.is_size_tm(t))));
        let here_env = (0..cs.n_binders).map(Val::var).collect::<crate::core::Env>();
        let there_env = crate::core::Env::from(args.to_vec());
        let lvl = cx.lvl();
        // The parts both have; a part only one has is above its absence.
        let both = mine.len().min(theirs.len());
        let last = if theirs.len() < mine.len() { Prim::Le } else { Prim::Lt };
        let smaller = |el: &Self, theirs: &[Tm], mine: &[Tm]| {
            let a: Vec<Tm> = theirs[..both].iter().map(|t| quote(&el.g, lvl, &eval(&el.g, &there_env, t))).collect();
            let b: Vec<Tm> = mine[..both].iter().map(|t| quote(&el.g, lvl, &eval(&el.g, &here_env, t))).collect();
            // (a1, …) < (b1, …): a1 < b1, or a1 == b1 and the rest is
            // smaller, as no parts are than any (`last`).
            let mut goal = Tm::PrimApp(last.clone(), vec![a[both - 1].clone(), b[both - 1].clone()], crate::core::Pos::NONE);
            for k in (0..both - 1).rev() {
                let lt = Tm::PrimApp(Prim::Lt, vec![a[k].clone(), b[k].clone()], crate::core::Pos::NONE);
                let eq = Tm::PrimApp(Prim::Eq, vec![a[k].clone(), b[k].clone()], crate::core::Pos::NONE);
                let rest = el.if_tm(eq, goal, el.bool_lit(false));
                goal = el.if_tm(lt, el.bool_lit(true), rest);
            }
            goal
        };
        let goal = self.eval(cx, &smaller(self, &theirs, &mine));
        let by_size = by_size.map(|(mine, theirs)| {
            let names = self.binder_names(caller);
            let shown: Vec<Text> = mine.iter().map(|t| crate::core::show_marked(&self.g, &names, t)).collect();
            let text = if shown.len() == 1 { shown[0].clone() } else { text!("({})", shown.joined(", ")) };
            Box::new((smaller(self, &theirs, &mine), text))
        });
        let func = self.named_def(caller);
        let uneven = (mine.len() != theirs.len()).then(|| Uneven { callee: self.named_def(callee), measure: their_text, parts: theirs.len(), of: mine.len() });
        // Written in the signature: its locals as the call's place names them.
        let text = self.text_marked(cx, cs.n_binders, &text, false, &[]);
        let ob = self.keep_obligation(cx, span, ObKind::Measure { func, measure: text.clone(), via, uneven }, text, goal);
        let ob = KeptOb { by_size, ..ob };
        self.measure_obs.push((caller, callee, ob));
    }

    /// `forall x y : …` (#632), allowed only in a named precondition: a Π
    /// over its variables whose body is its premises implying its conclusion.
    pub fn elab_forall(&mut self, cx: &mut Cx, e: &Expr) -> (Tm, Val) {
        let ExprKind::Forall(vs, cs) = &e.kind else { return (Tm::Error, Val::Error) };
        if self.forall_ok == 0 {
            self.err(
                Diagnostic::error("E0289", text!("`forall` can only be in a signature"), e.span)
                    .with_help(text!("it says something of every value, which no program can compute: write it as a named precondition (`{}`), in a postcondition, or in a lemma's `ensures`", self.prelude_example("name: forall …", false))),
            );
            return (Tm::Error, Val::Error);
        }
        let n0 = cx.lvl();
        let mut tys = Vec::new();
        for v in vs {
            let written = cs.iter().find_map(|c| match c {
                Constraint::Typed { name, ty, .. } if name.name == v.name => Some(ty),
                _ => None,
            });
            let saved = cx.type_pos;
            cx.type_pos = true;
            let ty = match written {
                Some(t) => self.elab_type(cx, t),
                None => self.fresh_meta(cx),
            };
            cx.type_pos = saved;
            let tv = self.eval(cx, &ty);
            let l = cx.bind(&v.name, tv, Mult::Many);
            self.bound_at(cx, l, v.span);
            tys.push((Rc::from(v.name.as_str()), ty));
        }
        let b = self.bool_ty();
        let saved_facts = cx.facts.len();
        let mut preds = Vec::new();
        for c in cs {
            match c {
                Constraint::Typed { name, .. } => {
                    if !vs.iter().any(|v| v.name == name.name) {
                        self.err(Diagnostic::error("E0355", text!("`{}` is not a variable of this `forall`", verbatim(&name.name)), name.span));
                    }
                }
                Constraint::Pred(p) | Constraint::Named(_, p) => {
                    let t = self.check(cx, p, &b, false);
                    let v = self.fact(cx, &t);
                    cx.assume(v);
                    preds.push(t);
                }
            }
        }
        cx.facts.truncate(saved_facts);
        cx.truncate(n0);
        let Some(concl) = preds.pop() else {
            self.err(
                Diagnostic::error("E0289", text!("this `forall` has no conclusion"), e.span)
                    .with_help(text!("its last clause is what holds for all of its variables, e.g. `{}`", self.prelude_example("forall x : x~a, le x x", false))),
            );
            return (Tm::Error, Val::Error);
        };
        let mut body = concl;
        for p in preds.into_iter().rev() {
            body = self.if_tm(p, body, self.bool_lit(true));
        }
        for (n, ty) in tys.into_iter().rev() {
            body = Tm::Pi(n, Mult::Many, Icit::Expl, Rc::new(ty), Rc::new(body), Arrow::Fn);
        }
        let bound = crate::core::Bound::new(&self.cur, vs.iter().map(|v| v.span.start).collect());
        (Tm::PrimApp(Prim::Forall(bound), vec![body], crate::core::Pos::NONE), b)
    }

    /// `have h a b …` for a named precondition `h` (#632), or a lemma `h`
    /// taking `lemma_args` arguments (#635): its `forall`s' variables
    /// filled in, left to right, the rest a fact. `base` is `h` with the
    /// lemma's arguments, before the values.
    #[allow(clippy::too_many_arguments)]
    fn have_hyp(&mut self, cx: &mut Cx, e: &Expr, base: Span, name: &Text, lemma_args: Option<usize>, fact: Val, args: &[&Expr]) -> Option<Tm> {
        let given = args.to_vec();
        let mut args = given.clone();
        args.reverse();
        let t = quote(&self.g, cx.lvl(), &fact);
        let mut unfilled = false;
        let r = self.fill_forall(cx, &t, &mut args, &mut unfilled);
        if !args.is_empty() {
            // The values its `forall`s took, then those too many (#978).
            let used = given.len() - args.len();
            let extra = given[used].span.to(given[given.len() - 1].span);
            let vars = super::classes::count(used, "variable");
            let msg = match lemma_args {
                Some(n) if used == 0 => {
                    text!("`{name}` takes {}, and its conclusion has no `forall` to give values to", super::classes::count(n, "argument"))
                }
                Some(n) => text!("`{name}` takes {}, and its conclusion's `forall`s have {vars}", super::classes::count(n, "argument")),
                None if used == 0 => text!("`{name}` has no `forall` to give values to"),
                None => text!("`{name}`'s `forall`s have {vars}"),
            };
            let label = if args.len() == 1 { text!("a value too many") } else { text!("{} values too many", args.len()) };
            let mut d = Diagnostic::error("E0290", msg, extra).with_label(label);
            let kept = Span { start: base.start, end: if used == 0 { base.end } else { given[used - 1].span.end } };
            let text = self.src_marked(cx, kept, false);
            if !text.contains('\n') {
                d = d.with_help(text!("remove {}: `have {text}`", if args.len() == 1 { text!("it") } else { text!("them") }));
            }
            self.err(d);
            return None;
        }
        if unfilled {
            self.err(
                Diagnostic::error("E0290", text!("`have {name}` needs a value for each variable of its `forall`s"), e.span)
                    .with_help(text!("a `forall` is used by filling in its variables: the fact is then what it says of those values")),
            );
            return None;
        }
        let v = self.fact(cx, &r);
        cx.assume_have(v);
        Some(r)
    }

    fn fill_forall(&mut self, cx: &mut Cx, t: &Tm, args: &mut Vec<&Expr>, unfilled: &mut bool) -> Tm {
        match t {
            Tm::PrimApp(Prim::Forall(_), xs, _) if xs.len() == 1 => {
                let mut v = self.eval(cx, &xs[0]);
                loop {
                    match self.force(&v) {
                        Val::Pi(_, _, _, dom, clo, _) => {
                            let Some(a) = args.pop() else {
                                *unfilled = true;
                                return t.clone();
                            };
                            let at = self.check(cx, a, &dom, false);
                            let av = self.eval(cx, &at);
                            // The body, a fact, as stated (`stated`).
                            v = self.stated(|| apply_closure(&self.g, &clo, av));
                        }
                        _ => {
                            let body = quote(&self.g, cx.lvl(), &v);
                            return self.fill_forall(cx, &body, args, unfilled);
                        }
                    }
                }
            }
            Tm::Case(s, c) if c.branches.len() == 2 && c.lits.is_empty() && c.default.is_none() => {
                let lit = |x: &Tm| match x {
                    Tm::ConApp(k, v) if v.is_empty() => Some(Some(*k) == self.g.well_known.true_con),
                    _ => None,
                };
                let (tc, fc) = (self.g.well_known.true_con, self.g.well_known.false_con);
                let br = |con: Option<ConId>| c.branches.iter().find(|(k, _, _)| Some(*k) == con).map(|b| b.2.clone());
                let (Some(tb), Some(fb)) = (br(tc), br(fc)) else { return t.clone() };
                let (s2, tb2, fb2) = match (lit(&tb), lit(&fb)) {
                    // `a and b`
                    (_, Some(false)) => (self.fill_forall(cx, s, args, unfilled), self.fill_forall(cx, &tb, args, unfilled), fb),
                    // `a implies b`
                    (_, Some(true)) => ((**s).clone(), self.fill_forall(cx, &tb, args, unfilled), fb),
                    // `a or b`
                    (Some(true), _) => (self.fill_forall(cx, s, args, unfilled), tb, self.fill_forall(cx, &fb, args, unfilled)),
                    _ => return t.clone(),
                };
                self.if_tm(s2, tb2, fb2)
            }
            _ => t.clone(),
        }
    }

    /// A lemma's conclusion `t` (its value `v`), if a `forall`, with its
    /// variables bound in `cx` and its premises assumed: what remains to
    /// prove (#635).
    pub fn intro_forall(&mut self, cx: &mut Cx, t: &Tm, v: Val) -> Val {
        let Tm::PrimApp(Prim::Forall(_), xs, _) = t else { return v };
        let [pi] = xs.as_slice() else { return v };
        let mut body = pi.clone();
        while let Tm::Pi(name, _, _, dom, b, _) = &body {
            let dv = self.eval(cx, dom);
            let l = cx.bind(name, dv, Mult::Many);
            cx.goal_vars.push(l);
            body = (**b).clone();
        }
        // `p implies q`: assume `p`, prove `q`.
        let true_con = self.g.well_known.true_con;
        loop {
            let next = match &body {
                Tm::Case(s, c) if c.branches.len() == 2 && c.lits.is_empty() && c.default.is_none() => {
                    let br = |k: Option<ConId>| c.branches.iter().find(|b| Some(b.0) == k).map(|b| b.2.clone());
                    match (br(true_con), br(self.g.well_known.false_con)) {
                        (Some(tb), Some(Tm::ConApp(k, a))) if Some(k) == true_con && a.is_empty() => {
                            let p = self.fact(cx, s);
                            cx.assume(p);
                            Some(tb)
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            match next {
                Some(b) => body = b,
                None => break,
            }
        }
        self.eval(cx, &body)
    }

    /// `have e` (#547): a lemma's conclusion, or a proven `Bool`, becomes a fact.
    pub fn have(&mut self, cx: &mut Cx, e: &Expr) -> Vec<Tm> {
        // A named precondition (#632).
        {
            let mut args = Vec::new();
            let mut h = e;
            while let ExprKind::App(f, a) = &h.kind {
                args.push(&**a);
                h = f;
            }
            args.reverse();
            if let ExprKind::Var(n) = &h.kind {
                if cx.lookup(n).is_none() {
                    if let Some((_, fact)) = self.cur_hyps.iter().find(|(x, _)| x == n).cloned() {
                        return self.have_hyp(cx, e, h.span, &local_named(n), None, fact, &args).into_iter().collect();
                    }
                }
            }
        }
        // `have l a b x y` (#635): the lemma's arguments, then values for
        // its conclusion's `forall`.
        let (inner, extra) = self.forall_lemma_args(cx, e);
        let whole = e;
        let e = inner;
        let before = self.diags.len();
        let (t, ty) = self.infer(cx, e);
        // An argument reported already (a value for a type constructor)
        // explains an argument missing after it.
        let argued = self.diags.len() > before;
        let h = t.head();
        if let Tm::Def(d) = h {
            if let Some(spec) = self.specs.get(d).cloned() {
                if let Some(ens) = &spec.ensures {
                    let args = t.spine().1;
                    if args.len() < spec.n_binders {
                        if argued {
                            return Vec::new();
                        }
                        let name = self.named_def(*d);
                        self.err(
                            Diagnostic::error("E0454", text!("`have {name}` needs all of the lemma's arguments"), e.span)
                                .with_help(text!("pass every parameter of the lemma")),
                        );
                        return Vec::new();
                    }
                    // The lemma's conclusion as it states it, at the
                    // arguments as written (`stated`).
                    let fact = self.stated(|| {
                        let mut env: Vec<Val> = args[..spec.n_binders].iter().map(|a| self.eval(cx, a)).collect();
                        for l in &spec.lets {
                            let v = eval(&self.g, &crate::core::Env::from(env.clone()), l);
                            env.push(v);
                        }
                        self.inst_pred(ens, env)
                    });
                    if !extra.is_empty() {
                        let name = self.named_def(*d);
                        let n = spec.n_binders - spec.n_implicit - spec.inner.len();
                        return self.have_hyp(cx, e, e.span, &name, Some(n), fact, &extra).into_iter().chain([t.clone()]).collect();
                    }
                    cx.assume_have(fact);
                    return vec![t];
                }
            }
        }
        // Any other proof (§7.2): what its type says it proves.
        if crate::core::is_proof_ty(&self.g, &ty) {
            let mut facts = self.proved_by(cx, &ty);
            let mut out = Vec::new();
            if !extra.is_empty() {
                let foralls = |f: &Val| has_forall(&quote(&self.g, cx.lvl(), f));
                let fact = match facts.iter().position(foralls) {
                    Some(k) => facts.remove(k),
                    None => self.eval(cx, &self.g.well_known.true_con.map_or(Tm::Error, |c| Tm::ConApp(c, Vec::new()))),
                };
                let name = self.src_marked(cx, inner.span, false);
                out.extend(self.have_hyp(cx, whole, inner.span, &name, None, fact, &extra));
            }
            for fact in facts {
                cx.assume_have(fact);
            }
            out.push(t);
            return out;
        }
        if self.gives_proof(cx, &ty) {
            if !argued {
                let name = self.src_marked(cx, e.span, false);
                self.err(
                    Diagnostic::error("E0454", text!("`have {name}` needs all of the lemma's arguments"), e.span)
                        .with_help(text!("pass every parameter of the lemma")),
                );
            }
            return Vec::new();
        }
        let b = self.bool_ty();
        if !self.unify_at(cx, &b, &ty, e.span, "`have`") {
            return Vec::new();
        }
        // Proved as computed; assumed as stated: `have walk c 10000 ==
        // 10000` is proved by computing it, and gives the prover the
        // equation, not `True`.
        let v = self.eval(cx, &t);
        let text = self.src_marked(cx, e.span, false);
        self.oblige(cx, e.span, ObKind::Have, text, v, None);
        let fact = self.fact(cx, &t);
        cx.assume_have(fact);
        vec![t]
    }

    /// `have x~T` (#660): `x`'s type is `T`. Checking `x` against `T` settles
    /// what is still unknown of its type (a literal's, before it would
    /// become a `Nat`), and a refinement `T` adds is an obligation, then
    /// facts.
    fn have_type(&mut self, cx: &mut Cx, x: &Ident, ty: &Expr) -> Vec<Tm> {
        let t = self.elab_type(cx, ty);
        let tv = self.eval(cx, &t);
        let var = Expr { kind: ExprKind::Var(x.name.clone()), span: x.span };
        let saved = self.tail_owes.take();
        let xt = self.check(cx, &var, &tv, false);
        self.tail_owes = saved;
        if matches!(xt, Tm::Error) {
            return Vec::new();
        }
        let xv = self.eval(cx, &xt);
        for (fact, _, _, _) in self.alias_facts(cx, cx.lvl(), &t, xv) {
            cx.assume(fact);
        }
        let unit = Rc::new(crate::core::unit_ty_tm(&self.g));
        vec![Tm::Let(Rc::from(x.name.as_str()), Mult::Zero, Rc::new(t), Rc::new(xt), unit)]
    }

    /// `l a b x y` for a lemma `l` of two parameters whose conclusion has a
    /// `forall`: `l a b`, and `[x, y]` (#635). Otherwise `e` and none.
    fn forall_lemma_args<'e>(&self, cx: &Cx, e: &'e Expr) -> (&'e Expr, Vec<&'e Expr>) {
        let mut spine = Vec::new();
        let mut h = e;
        while let ExprKind::App(f, a) = &h.kind {
            spine.push(h);
            let _ = a;
            h = f;
        }
        // The `n` first arguments, and the values after them: `spine` is
        // outermost first, so the last `n` applications give the arguments.
        let split = |n: usize| {
            let (after, _) = spine.split_at(spine.len() - n);
            let arg = |x: &&'e Expr| match &x.kind {
                ExprKind::App(_, a) => Some(&**a),
                _ => None,
            };
            let inner = match after.last().map(|x| &x.kind) {
                Some(ExprKind::App(f, _)) => &**f,
                _ => e,
            };
            (inner, after.iter().rev().filter_map(arg).collect::<Vec<_>>())
        };
        // A local's: a proof, or a function whose result is one (§7.2).
        if let Some(l) = Self::local_head(h).and_then(|n| cx.lookup(n)) {
            let mut ty = cx.locals[l].ty.clone();
            let mut n = 0;
            let mut k = 0;
            while let Val::Pi(_, _, icit, _, clo, _) = self.force(&ty) {
                ty = apply_closure(&self.g, &clo, Val::var(cx.lvl() + k));
                k += 1;
                n += usize::from(icit == Icit::Expl);
            }
            return if spine.len() > n && crate::core::is_proof_ty(&self.g, &ty) { split(n) } else { (e, Vec::new()) };
        }
        let Some(Sym::Def(d)) = self.named(h, Some(cx), false) else { return (e, Vec::new()) };
        let Some(spec) = self.specs.get(&d) else { return (e, Vec::new()) };
        let n = spec.n_binders - spec.n_implicit - spec.inner.len();
        if spec.ensures.is_none() || spine.len() <= n {
            return (e, Vec::new());
        }
        // Values after the lemma's arguments are its conclusion's `forall`s'
        // (#912), or values too many (E0290, #978), unless its result is a
        // function they are arguments of.
        let concludes_forall = spec.ensures.as_ref().is_some_and(|p| has_forall(&p.tm));
        if !concludes_forall {
            let mut ty = eval(&self.g, &crate::core::Env::default(), &self.g.defs[d.0 as usize].ty);
            for k in 0..spec.n_binders {
                match self.force(&ty) {
                    Val::Pi(_, _, _, _, clo, _) => ty = apply_closure(&self.g, &clo, Val::var(cx.lvl() + k)),
                    _ => return (e, Vec::new()),
                }
            }
            if matches!(self.force(&ty), Val::Pi(..)) {
                return (e, Vec::new());
            }
        }
        split(n)
    }

    fn apply_rest(&mut self, cx: &mut Cx, r: (Tm, Val), args: &[&Expr], span: Span) -> (Tm, Val) {
        let (mut t, mut ty) = r;
        for a in args {
            let (t2, ty2) = self.apply_one(cx, t, ty, span, a);
            t = t2;
            ty = ty2;
        }
        (t, ty)
    }

    /// Apply `t : ty` to one explicit argument.
    /// Unify the result type of applying `t` to `n` explicit arguments with
    /// the expected type before the arguments are checked, when it doesn't
    /// depend on them: `n :: xs` against `List Small` makes the element type
    /// `Small`, so `n` is checked against it (#554).
    fn presolve_result(&mut self, cx: &Cx, t: Tm, ty: Val, n: usize, want: &Val) -> (Tm, Val) {
        let (t, ty) = self.insert(cx, t, ty);
        let mut r = ty.clone();
        for k in 0..n {
            match self.force(&r) {
                Val::Pi(_, _, Icit::Expl, _, c, _) => r = apply_closure(&self.g, &c, Val::var(cx.lvl() + k)),
                _ => return (t, ty),
            }
        }
        if matches!(self.force(&r), Val::Pi(_, _, Icit::Impl, _, _, _)) {
            return (t, ty);
        }
        let q = quote(&self.g, cx.lvl() + n, &r);
        if !mentions_level_from(&q, cx.lvl() + n, cx.lvl(), 0) {
            // What it can tell now: the result is compared with the type
            // expected once the arguments are checked, which then waits for
            // a dictionary if it must.
            let waiting = self.g.postponed.borrow().len();
            let _ = unify(&self.g, cx.lvl(), want, &r);
            self.g.postponed.borrow_mut().truncate(waiting);
        }
        (t, ty)
    }

    /// A function argument followed by a local variable (`map (\x -> …) xs`,
    /// `map sub5 xs`): take the variable's type first, so the function is
    /// checked against the most precise type (`Small`, not `Nat`; #554, #583).
    /// Looking up a local has no effects, so nothing is elaborated twice.
    /// A later argument that is a call whose type can't be read that way
    /// (its result type mentions its arguments: `find b i`) is checked here,
    /// before the function, into `ready`, so it too is checked only once.
    fn look_ahead(
        &mut self,
        cx: &mut Cx,
        t: Tm,
        ty: Val,
        args: &[&Expr],
        head_name_span: Span,
        ready: &mut HashMap<usize, (Tm, Val)>,
    ) -> (Tm, Val) {
        let (t, ty) = self.insert(cx, t, ty);
        let mut r = ty.clone();
        let mut first_fn = None;
        for (k, a) in args.iter().enumerate() {
            let Val::Pi(_, _, Icit::Expl, dom, c, _) = self.force(&r) else { break };
            if first_fn.is_none() && (matches!(a.kind, ExprKind::Lambda(..)) || matches!(self.force(&dom), Val::Pi(..))) {
                first_fn = Some(k);
            }
            if first_fn.is_some_and(|f| k > f) {
                let q = quote(&self.g, cx.lvl() + k, &dom);
                // Only an argument whose parameter's type doesn't depend on
                // the ones before it can be checked out of order.
                if !mentions_level_from(&q, cx.lvl() + k, cx.lvl(), 0) {
                    if let Some(aty) = self.shallow_type(cx, a) {
                        let _ = unify(&self.g, cx.lvl(), &dom, &aty);
                    } else if matches!(a.kind, ExprKind::App(..)) && !matches!(self.force(&dom), Val::Pi(..)) {
                        self.alias_covered = self.head_checks_aliases && self.is_direct_alias(&dom);
                        self.name_span = head_name_span;
                        let at = self.check(cx, a, &dom, false);
                        let av = self.eval(cx, &at);
                        ready.insert(k, (at, av));
                    }
                }
            }
            r = apply_closure(&self.g, &c, Val::var(cx.lvl() + k));
        }
        (t, ty)
    }

    /// The type of `a`, if it can be read without elaborating `a`: a local,
    /// or a call of a global function whose result type doesn't depend on
    /// its arguments (`string.from_utf8 b` is an `Option String`). `look_ahead` uses
    /// it so a lambda before `a` sees `a`'s type, refinement included.
    fn shallow_type(&self, cx: &Cx, a: &Expr) -> Option<Val> {
        let mut head = a;
        let mut n = 0;
        while let ExprKind::App(f, _) = &head.kind {
            head = f;
            n += 1;
        }
        if let ExprKind::Var(x) = &head.kind {
            if let Some(l) = cx.lookup(x) {
                return (n == 0).then(|| cx.locals[l].ty.clone());
            }
        }
        let Some(Sym::Def(d)) = self.named(head, Some(cx), false) else { return None };
        let mut ty = &self.g.defs[d.0 as usize].ty;
        for _ in 0..n {
            match ty {
                Tm::Pi(_, _, Icit::Expl, _, b, _) => ty = b,
                _ => return None,
            }
        }
        let mut free = std::collections::BTreeSet::new();
        crate::core::free_vars(ty, 0, &mut free);
        if !free.is_empty() || matches!(ty, Tm::Error) {
            return None;
        }
        Some(eval(&self.g, &crate::core::Env::new(), ty))
    }

    /// An operand of an arithmetic or comparison operator: it takes the
    /// other operand's type, but not its refinement (`x < 10` with `x~Small`
    /// doesn't need `10` to be a `Small`; #554).
    /// An operand checked against `ty`, and its own type if it was
    /// inferred (an operand needn't have `ty`'s refinements, #554).
    fn check_operand(&mut self, cx: &mut Cx, e: &Expr, ty: &Val) -> (Tm, Option<Val>) {
        self.operand = true;
        self.alias_covered = true;
        self.last_checked = None;
        let t = self.check(cx, e, ty, false);
        (t, self.last_checked.take())
    }

    pub fn apply_one(&mut self, cx: &mut Cx, t: Tm, ty: Val, from: Span, a: &Expr) -> (Tm, Val) {
        self.apply_one_as(cx, t, ty, from, a, None, None, None)
    }

    /// The type a parameter whose refinements mention later parameters
    /// (#102) has at this call: the later arguments it needs are checked
    /// first, into `ready`, in order. `None` where one of their types
    /// depends on this argument; then it is checked against its type
    /// without the refinements, which asks more of it.
    #[allow(clippy::too_many_arguments)]
    fn late_expected(
        &mut self,
        cx: &mut Cx,
        t: Tm,
        ty: Val,
        k: usize,
        late: &Late,
        lates: &[Late],
        args: &[&Expr],
        ready: &mut HashMap<usize, (Tm, Val)>,
    ) -> (Tm, Val, Option<Val>) {
        let (t, ty) = self.insert(cx, t, ty);
        let Val::Pi(_, _, Icit::Expl, _, c, _) = self.force(&ty) else { return (t, ty, None) };
        let (_, spine) = t.spine();
        let mut env: Vec<Val> = spine.iter().map(|a| self.eval(cx, a)).collect();
        if env.len() != late.binder {
            return (t, ty, None);
        }
        env.push(Val::Error);
        let l = cx.lvl();
        let mut r = apply_closure(&self.g, &c, Val::var(l));
        // Levels from `l` on stand for arguments not checked here: this one,
        // and any other parameter between it and the last it needs whose own
        // refinements mention later parameters, which must be checked
        // against its refined type at its own turn, not its base type now.
        let mut unchecked = 1;
        let last = late.deps.iter().max().copied().unwrap_or(late.binder);
        for b in late.binder + 1..=last {
            let j = k + b - late.binder;
            let Val::Pi(_, _, Icit::Expl, dom, c, _) = self.force(&r) else { return (t, ty, None) };
            let Some(arg) = args.get(j) else { return (t, ty, None) };
            if !late.deps.contains(&b) && !ready.contains_key(&j) && lates.iter().any(|o| o.binder == b) {
                env.push(Val::Error);
                r = apply_closure(&self.g, &c, Val::var(l + unchecked));
                unchecked += 1;
                continue;
            }
            let av = match ready.get(&j) {
                Some((_, av)) => av.clone(),
                None => {
                    let q = quote(&self.g, l + unchecked, &dom);
                    if mentions_level_from(&q, l + unchecked, l, 0) {
                        return (t, ty, None);
                    }
                    self.alias_covered = self.head_checks_aliases && self.is_direct_alias(&dom);
                    let at = self.check(cx, arg, &dom, false);
                    let av = self.eval(cx, &at);
                    ready.insert(j, (at, av.clone()));
                    av
                }
            };
            env.push(av.clone());
            r = apply_closure(&self.g, &c, av);
        }
        env.resize(late.n, Val::Error);
        let expected = eval(&self.g, &crate::core::Env::from(env), &late.ty);
        (t, ty, Some(expected))
    }

    /// `apply_one`, checking the argument against `expected` instead of the
    /// parameter's type when given, or taking it as already checked
    /// (`ready`), and recording `elem` as the parameter a function value
    /// passed here is applied to elements of (#102).
    #[allow(clippy::too_many_arguments)]
    pub fn apply_one_as(
        &mut self,
        cx: &mut Cx,
        t: Tm,
        ty: Val,
        from: Span,
        a: &Expr,
        expected: Option<Val>,
        elem: Option<ElemSub>,
        ready: Option<(Tm, Val)>,
    ) -> (Tm, Val) {
        let (t, ty) = self.insert(cx, t, ty);
        // A class's type at a dictionary not found yet (`Seq.Elem s` of
        // `s` just inferred): whether it is a function is known once the
        // dictionary is.
        self.find_type_dicts(&ty);
        match self.force(&ty) {
            Val::Pi(_, m, Icit::Expl, dom, c, _) => {
                if let Some((at, av)) = ready {
                    return (Tm::App(Rc::new(t), Rc::new(at), Icit::Expl, m, crate::core::Pos::new(from.to(a.span))), apply_closure(&self.g, &c, av));
                }
                let dom = expected.unwrap_or((*dom).clone());
                // A refined function type's precondition (#580): required to
                // call the function.
                // A type's parameter's refinement is a condition on the type,
                // checked where it is applied to all its parameters (#136).
                let (head, prior) = t.spine();
                let ty_cond = matches!(head, Tm::TyCon(tid) if prior.len() + 1 == self.g.tys[tid.0 as usize].params.len());
                let pre = match self.refined_alias(&dom) {
                    Some((d, args)) if !ty_cond && !self.head_checks_aliases && self.is_direct_alias(&dom) && is_anon_alias(&self.g, d) => Some((d, args)),
                    _ => None,
                };
                self.alias_covered = (self.head_checks_aliases && self.is_direct_alias(&dom)) || pre.is_some();
                self.map_elem_sub = elem;
                let erased = m == Mult::Zero;
                self.in_erased += erased as usize;
                let at = self.check(cx, a, &dom, false);
                self.in_erased -= erased as usize;
                self.map_elem_sub = None;
                let av = self.eval(cx, &at);
                if let Some((d, args)) = pre {
                    let callee = self.arg_of.clone().unwrap_or_else(|| local_named("the function"));
                    // Its type equations (SPEC §9.3), at this argument.
                    self.want_alias_teqs(cx, d, &args, &av, from.to(a.span), &callee);
                    let labels = self.head_fn_labels();
                    for c in self.alias_chain(Some(cx), d, args) {
                        let notes = c.notes(&c.pred.text, &self.g);
                        let mut env = c.args;
                        env.push(av.clone());
                        let goal = self.inst_pred(&c.pred, env);
                        self.oblige_labelled(cx, a.span, ObKind::Pre { callee: callee.clone() }, c.pred.text, goal, notes, labels.clone());
                    }
                }
                (Tm::App(Rc::new(t), Rc::new(at), Icit::Expl, m, crate::core::Pos::new(from.to(a.span))), apply_closure(&self.g, &c, av))
            }
            Val::Neutral(Head::Meta(_), _) if self.default_if_numeric(&ty) => self.apply_one(cx, t, ty, from, a),
            // A number's type not known yet (a literal's `Seq.Elem s`, its
            // dictionary not found yet) is never a function: E0205, below,
            // unless it follows from a dictionary that isn't there, which
            // is reported.
            Val::Neutral(Head::Meta(m), _) if self.unknown_number(&ty) && self.follows_error(&m) => {
                let _ = self.infer(cx, a);
                (Tm::Error, Val::Error)
            }
            // Unknown because of an error already reported (§12).
            Val::Neutral(Head::Meta(m), _) if self.follows_error(&m) => {
                let _ = self.check(cx, a, &Val::Error, false);
                (Tm::Error, Val::Error)
            }
            Val::Neutral(Head::Meta(_), sp) if !self.unknown_number(&ty) => {
                // Refine `?m sp` to `(x~?d sp) -> ?c sp x`. The new metas take the
                // same spine as `?m`, so the solution stays in `?m`'s scope.
                let args: Vec<Val> = sp
                    .iter()
                    .filter_map(|e| if let Elim::App(v, _) = e { Some(v.clone()) } else { None })
                    .collect();
                let d = self.g.fresh_meta();
                let c = self.g.fresh_meta();
                let dom = Val::Neutral(
                    Head::Meta(d),
                    Rc::new(args.iter().map(|v| Elim::App(v.clone(), Icit::Expl)).collect()),
                );
                let mut cod = Tm::Meta(c);
                for v in &args {
                    let vt = quote(&self.g, cx.lvl() + 1, v);
                    cod = Tm::App(Rc::new(cod), Rc::new(vt), Icit::Expl, Mult::Many, crate::core::Pos::NONE);
                }
                cod = Tm::App(Rc::new(cod), Rc::new(Tm::Var(0)), Icit::Expl, Mult::Many, crate::core::Pos::NONE);
                let pi = Val::Pi(Rc::from("x"), Mult::Many, Icit::Expl, Rc::new(dom.clone()), Closure { env: cx.env(), body: Rc::new(cod) }, Arrow::Fn);
                self.unify_at(cx, &pi, &ty, a.span, "the function");
                self.apply_one(cx, t, pi, from, a)
            }
            Val::Error => {
                let _ = self.check(cx, a, &Val::Error, false);
                (Tm::Error, Val::Error)
            }
            _ => {
                let shown = self.show_written(cx, &ty);
                let mut d = Diagnostic::error(
                    "E0205",
                    text!("too many arguments: this has type `{shown}`, which is not a function"),
                    a.span,
                )
                .with_label(text!("extra argument"));
                // `x -1`: a `-` glued to what follows is a sign (#657).
                if let (ExprKind::Neg(n), true) = (&a.kind, self.src_text(a.span).starts_with('-')) {
                    let operand = self.src_marked(cx, n.span, false);
                    d = d.with_help(text!(
                        "`-{operand}` is a negative argument, since its `-` is glued to it; to subtract, put a space after the `-`: `- {operand}`"
                    ));
                }
                self.err(d);
                (Tm::Error, Val::Error)
            }
        }
    }

    /// `a` as a strict part of parameter `p`, if condition `c` holds:
    /// `(p, c)`.
    fn part_of(&self, cx: &Cx, a: &Expr) -> Option<(usize, Option<u32>)> {
        match &a.kind {
            ExprKind::Var(n) => cx.lookup(n).and_then(|l| cx.locals[l].sub.map(|p| (p, cx.locals[l].sub_cond))),
            _ => None,
        }
    }

    /// `a` as parameter `p` itself (#109).
    fn param_itself(&self, cx: &Cx, a: &Expr) -> Option<usize> {
        match &a.kind {
            ExprKind::Var(n) => cx.lookup(n).and_then(|l| cx.locals[l].param),
            _ => None,
        }
    }

    /// `a` as parameter `p` or (unconditionally) a strict part of it.
    fn part_or_param(&self, cx: &Cx, a: &Expr) -> Option<usize> {
        match &a.kind {
            ExprKind::Var(n) => cx.lookup(n).and_then(|l| {
                let x = &cx.locals[l];
                if x.sub_cond.is_none() { x.sub.or(x.param) } else { x.param }
            }),
            _ => None,
        }
    }

    fn new_elem_cond(&mut self, alts: Vec<ElemAlt>) -> u32 {
        self.elem_conds.push(alts);
        (self.elem_conds.len() - 1) as u32
    }

    /// Argument `k` of a call of `d`: a function value there is applied to
    /// a strict part of the caller's parameter `p`, if `d` promises it to
    /// call that function only with parts of another argument, itself the
    /// parameter `p` or a part of it (#102). The promise is in `d`'s
    /// signature, as a precondition that is a membership, or read from its
    /// body where that is visible: in this module, or exported
    /// `transparent`. Whether it holds is decided once the module's bodies
    /// are checked, as a body may come after this call.
    fn elem_sub(&mut self, cx: &Cx, d: DefId, k: usize, args: &[&Expr]) -> Option<ElemSub> {
        let mut found: Option<(usize, Vec<ElemAlt>)> = None;
        // The argument E0301's help names: a part, rather than the parameter itself.
        let mut shown = None;
        for (j, aj) in args.iter().enumerate() {
            if j == k {
                continue;
            }
            let Some(p) = self.part_or_param(cx, aj) else { continue };
            let part = self.part_of(cx, aj).is_some();
            match &mut found {
                None => found = Some((p, vec![(d, k, j)])),
                Some((q, alts)) if *q == p => alts.push((d, k, j)),
                Some(_) => continue,
            }
            if shown.is_none_or(|(_, was_part): (usize, bool)| part && !was_part) {
                shown = Some((j, part));
            }
        }
        let (p, alts) = found?;
        let j = shown.map_or(alts[0].2, |(j, _)| j);
        let arg = self.src_marked(cx, args[j].span, false);
        let cond = self.new_elem_cond(alts);
        let head = self.arg_of.clone().unwrap_or_else(|| self.named_def(d));
        self.elem_cond_at.insert(cond, (head, arg, j));
        Some(ElemSub { p, cond: Some(cond) })
    }

    /// Whether `d`'s body can be read for its promises (#102).
    pub fn body_visible(&self, d: DefId) -> bool {
        (*self.g.defs[d.0 as usize].module == *self.cur && !self.hidden_copy(d)) || self.transparent.contains(&d)
    }

    /// A default an instance takes from another module's class, not
    /// `transparent` (#338): known by its signature in its own module too.
    pub fn hidden_copy(&self, d: DefId) -> bool {
        self.copy_defs.get(&d).is_some_and(|c| c.hidden)
    }

    // ── operators ───────────────────────────────────────────────────────────

    fn elab_binary(&mut self, cx: &mut Cx, op: Op, l: &Expr, r: &Expr, span: Span) -> (Tm, Val) {
        match op {
            Op::Dollar => {
                let app = mk(ExprKind::App(Box::new(l.clone()), Box::new(r.clone())), span);
                self.infer(cx, &app)
            }
            Op::Dot => {
                let x = format!("$c{}", cx.lvl());
                let inner = mk(ExprKind::App(Box::new(r.clone()), Box::new(mk(ExprKind::Var(x.clone()), span))), span);
                let body = mk(ExprKind::App(Box::new(l.clone()), Box::new(inner)), span);
                let lam = mk(ExprKind::Lambda(vec![pvar(&x, span)], Box::new(body)), span);
                self.infer(cx, &lam)
            }
            Op::And | Op::Or | Op::Implies => {
                let b = self.bool_ty();
                let lt = self.check(cx, l, &b, false);
                // The right operand is only evaluated when the left one allows it.
                let lv = self.fact(cx, &lt);
                let saved = cx.facts.len();
                cx.assume(self.is_bool(lv, op != Op::Or));
                let rt = self.check(cx, r, &b, false);
                cx.facts.truncate(saved);
                let t = match op {
                    Op::And => self.if_tm(lt, rt, self.bool_lit(false)),
                    Op::Or => self.if_tm(lt, self.bool_lit(true), rt),
                    _ => self.if_tm(lt, rt, self.bool_lit(true)),
                };
                (t, b)
            }
            Op::Cons => {
                let (lt, lty) = self.infer(cx, l);
                let list = self.ty_val(self.g.well_known.list, vec![lty.clone()]);
                let rt = self.check(cx, r, &list, false);
                let et = quote(&self.g, cx.lvl(), &lty);
                match self.g.well_known.cons {
                    Some(c) => (Tm::ConApp(c, vec![et, lt, rt]), list),
                    None => (Tm::Error, Val::Error),
                }
            }
            Op::EqEq | Op::Ne => {
                // `==` compares at the join of its sides' types (§7.5), as
                // an `if` has its branches': neither side decides the
                // other's, so the order of the sides never matters (two
                // functions are compared on the smaller domain, §7.3).
                // A bare number literal is checked last, so `1 == "a"`
                // blames `1`, the side that doesn't fit the other's type.
                let swap = matches!(l.kind, ExprKind::Lit(ast::Lit::Int(_))) && !matches!(r.kind, ExprKind::Lit(ast::Lit::Int(_)));
                let (first, second) = if swap { (r, l) } else { (l, r) };
                let facts = cx.facts.len();
                let (p, m) = self.join_placeholder(cx, None);
                let ft = self.check(cx, first, &p, false);
                let fty = self.joins.get(&m).and_then(|bs| bs.first()).map(|b| b.ty.clone());
                // The first side's type not known yet (`Make.make 5`): the
                // join of an unknown and the other side's type is that type,
                // so the second side decides it, as an argument does.
                if let Some(fty) = fty.as_ref().filter(|t| matches!(crate::core::force_meta(&self.g, (*t).clone()), Val::Neutral(Head::Meta(_), _))) {
                    self.joins.remove(&m);
                    let shared = self.shared_operand_type(fty);
                    let st = self.check_operand(cx, second, &shared).0;
                    let (lt, rt) = if swap { (st, ft) } else { (ft, st) };
                    self.operand_types = None;
                    return self.finish_arith(cx, op, lt, rt, shared, (l, r), span);
                }
                let mark = self.mark();
                let seen = self.seen.clone();
                let mut st = self.check(cx, second, &p, false);
                // No join: the second side is reported against the first's
                // type, as it is written.
                // So are two types with no join, though each side fit the
                // placeholder (a literal and `Seq.Elem s`).
                let unfit = self.diags[mark.diags()..].iter().any(|(_, d)| d.is_error() && d.span == second.span);
                let branches = self.joins.remove(&m).unwrap_or_default();
                let joined = if unfit || branches.is_empty() { None } else { self.join_branches(cx, facts, &branches) };
                if let Some(j) = &joined {
                    self.unknowns_take_join(cx, &branches, j);
                }
                let ty = match (joined, fty) {
                    // Numbers compare by value, at their base type.
                    (Some(j), _) => self.shared_operand_type(&j),
                    (None, Some(fty)) => {
                        self.rollback(&mark);
                        self.seen = seen;
                        let shared = self.shared_operand_type(&fty);
                        st = self.check_operand(cx, second, &shared).0;
                        shared
                    }
                    (None, None) => self.shared_operand_type(&p),
                };
                let (lt, rt) = if swap { (st, ft) } else { (ft, st) };
                self.operand_types = None;
                self.finish_arith(cx, op, lt, rt, ty, (l, r), span)
            }
            _ => {
                // Take the operand type from the side that is not a bare number
                // literal, so `1 + "a"` blames `"a"`.
                // A range (#616) isn't imposed on the other operand: they
                // share its base type. Each operand's range is its own.
                let left_literal = matches!(l.kind, ExprKind::Lit(ast::Lit::Int(_)));
                // An operator on a type with an instance of its class (#615,
                // M24): `+` is `Add.add`, `<=` is `Ord.le`. Numbers keep
                // their built-in operators.
                let early = if !left_literal && Self::class_op(op).is_some() {
                    let (lt, lty) = self.infer(cx, l);
                    // `lt` comes back if there is no class function: cloning
                    // it would copy every operator chained below it.
                    let lt = match self.class_operator(cx, op, lt, &lty, r, span) {
                        Ok(r) => return r,
                        Err(lt) => lt,
                    };
                    // The left side's type isn't known yet (`zero + x`): the right's.
                    if matches!(self.force(&lty), Val::Neutral(Head::Meta(_), _)) && !matches!(r.kind, ExprKind::Lit(_)) {
                        let (rt, rty) = self.infer(cx, r);
                        if self.has_class_operator(cx, op, &rty) {
                            if let Some(res) = self.class_operator_tms(cx, op, lt.clone(), rt.clone(), &rty, span) {
                                self.unify_at(cx, &rty, &lty, l.span, "this operand");
                                return res;
                            }
                        }
                        let shared = self.shared_operand_type(&rty);
                        self.unify_at(cx, &shared, &lty, l.span, "this operand");
                        self.operand_types = Some((lty.clone(), rty.clone()));
                        return self.finish_arith(cx, op, lt, rt, shared, (l, r), span);
                    }
                    Some((lt, lty))
                } else {
                    None
                };
                let (lt, rt, lty, own) = if let Some((lt, lty)) = early {
                    let shared = self.shared_operand_type(&lty);
                    let (rt, rown) = self.check_operand(cx, r, &shared);
                    let rown = rown.unwrap_or_else(|| shared.clone());
                    (lt, rt, shared, (lty, rown))
                } else if left_literal && !matches!(r.kind, ExprKind::Lit(ast::Lit::Int(_))) {
                    let (rt, rty) = self.infer(cx, r);
                    let shared = self.shared_operand_type(&rty);
                    let (lt, lown) = self.check_operand(cx, l, &shared);
                    let lown = lown.unwrap_or_else(|| shared.clone());
                    (lt, rt, shared, (lown, rty))
                } else {
                    let (lt, lty) = self.infer(cx, l);
                    let shared = self.shared_operand_type(&lty);
                    let (rt, rown) = self.check_operand(cx, r, &shared);
                    let rown = rown.unwrap_or_else(|| shared.clone());
                    (lt, rt, shared, (lty, rown))
                };
                self.operand_types = Some(own);
                self.finish_arith(cx, op, lt, rt, lty, (l, r), span)
            }
        }
    }

    /// The class and function an operator stands for on other types than
    /// numbers (M24): whether its operands are swapped, and whether the
    /// result is negated.
    fn class_op(op: Op) -> Option<(&'static str, &'static str, bool, bool)> {
        Some(match op {
            Op::Add => ("Add", "add", false, false),
            Op::Sub => ("Sub", "sub", false, false),
            Op::Mul => ("Mul", "mul", false, false),
            Op::Le => ("Ord", "le", false, false),
            Op::Ge => ("Ord", "le", true, false),
            Op::Lt => ("Ord", "le", true, true),
            Op::Gt => ("Ord", "le", false, true),
            _ => return None,
        })
    }

    /// The operators that stand for the prelude classes' function
    /// `method` (M24), in order.
    pub fn spellings(method: &str) -> Vec<&'static str> {
        [Op::Add, Op::Sub, Op::Mul, Op::Le, Op::Lt, Op::Ge, Op::Gt]
            .into_iter()
            .filter(|op| Self::class_op(*op).is_some_and(|(_, m, _, _)| m == method))
            .map(Op::as_str)
            .collect()
    }

    /// The prelude class `class`'s function `method`, if `ty` has an
    /// instance of it (or a dictionary of it is in scope) and isn't a
    /// built-in number.
    pub(super) fn operator_method(&self, cx: &Cx, class: &str, method: &str, ty: &Val) -> Option<DefId> {
        let core = self.modules.get(super::qualify::prelude_home(class))?;
        let Some(Sym::Ty(ctid)) = core.types.get(class).copied() else { return None };
        if !self.class_defs.contains_key(&ctid) {
            return None;
        }
        let Some(Sym::Def(m)) = core.values.get(method).copied() else { return None };
        let t = self.force(ty);
        let found = match &t {
            // A number's or a size's comparisons are built in (§5.3).
            Val::TyCon(id, _) if Some(*id) == self.g.well_known.int || Some(*id) == self.g.well_known.size => false,
            Val::TyCon(id, _) => self.instances.contains_key(&(ctid, *id)),
            Val::Neutral(Head::Meta(_), _) | Val::Error => false,
            // A class's type with the clause declared on it (#176).
            Val::Neutral(_, sp)
                if matches!(sp.last(), Some(Elim::Field(c, i)) if self.class_defs.get(&self.g.cons[c.0 as usize].ty).is_some_and(|cd| cd.clauses.iter().any(|(t, k, _)| t == i && *k == ctid))) =>
            {
                true
            }
            _ => {
                // A type parameter: a dictionary in scope.
                let tq = format!("{:?}", quote(&self.g, cx.lvl(), &t));
                cx.locals.iter().any(|loc| match self.force(&loc.ty) {
                    Val::TyCon(c, a) if c == ctid => a.last().is_some_and(|x| format!("{:?}", quote(&self.g, cx.lvl(), &self.force(x))) == tq),
                    _ => false,
                })
            }
        };
        found.then_some(m)
    }

    /// `l op r` through a class's function (M24), if `l`'s type has one.
    /// `lt` back if there is none.
    fn class_operator(&mut self, cx: &mut Cx, op: Op, lt: Tm, lty: &Val, r: &Expr, span: Span) -> Result<(Tm, Val), Tm> {
        self.find_type_dicts(lty);
        if !self.has_class_operator(cx, op, lty) {
            return Err(lt);
        }
        let rt = self.check(cx, r, lty, false);
        // Checking `r` can solve `lty`.
        if !self.has_class_operator(cx, op, lty) {
            return Err(lt);
        }
        self.class_operator_tms(cx, op, lt, rt, lty, span).ok_or(Tm::Error)
    }

    /// A class's type read from a dictionary not found yet (`Seq.Elem s`
    /// of a `Seq.uncons` just called): find the dictionaries the types
    /// known so far choose, so its operators are known (#176).
    pub(super) fn find_type_dicts(&mut self, ty: &Val) {
        let on_meta = matches!(self.force(ty), Val::Neutral(Head::Meta(_), sp) if sp.iter().any(|e| matches!(e, Elim::Field(..))));
        if on_meta && !self.inst_reqs.is_empty() {
            self.solve_instances(false);
            self.retry_waiting(false);
        }
    }

    /// Whether `op` on `ty` is a class's function (M24).
    pub(super) fn has_class_operator(&mut self, cx: &Cx, op: Op, ty: &Val) -> bool {
        Self::class_op(op).is_some_and(|(class, method, _, _)| self.operator_method(cx, class, method, ty).is_some())
    }

    /// `lt op rt`, both of type `lty`, through a class's function (M24).
    pub(super) fn class_operator_tms(&mut self, cx: &mut Cx, op: Op, lt: Tm, rt: Tm, lty: &Val, span: Span) -> Option<(Tm, Val)> {
        let (class, method, swap, negate) = Self::class_op(op)?;
        let m = self.operator_method(cx, class, method, lty)?;
        let (f, fty) = self.sym_term(cx, Sym::Def(m), span);
        self.name_span = span;
        let (f, fty) = self.insert(cx, f, fty);
        let (a, b) = if swap { (rt, lt) } else { (lt, rt) };
        let (f1, ty1) = self.apply_tm(cx, f, fty, a, lty, span);
        let (t, ty) = self.apply_tm(cx, f1, ty1, b, lty, span);
        self.implied_call(cx, &t, span);
        if negate {
            let b = self.bool_ty();
            return Some((self.if_tm(t, self.bool_lit(false), self.bool_lit(true)), b));
        }
        Some((t, ty))
    }

    /// Apply `f : fty` to an elaborated argument `a : aty`.
    pub(super) fn apply_tm(&mut self, cx: &Cx, f: Tm, fty: Val, a: Tm, aty: &Val, span: Span) -> (Tm, Val) {
        match self.force(&fty) {
            Val::Pi(_, m, i, dom, c, _) => {
                self.unify_at(cx, &dom, aty, span, "this operand");
                let av = self.eval(cx, &a);
                let ty = apply_closure(&self.g, &c, av);
                (Tm::App(Rc::new(f), Rc::new(a), i, m, crate::core::Pos::new(span)), ty)
            }
            _ => (Tm::Error, Val::Error),
        }
    }

    /// For `==` or `!=` with `None` written as exactly one side (its terms
    /// `ts`, its expressions `sides`): the other side, as a diagnostic
    /// quotes it, and whether it is one term already, needing no
    /// parentheses as an argument (`Deferred::none_test`).
    fn none_test(&self, cx: &Cx, ts: (&Tm, &Tm), sides: (&Expr, &Expr)) -> Option<(Text, bool)> {
        let none = self.g.well_known.none?;
        let is_none = |t: &Tm| matches!(t.head(), Tm::Con(c) | Tm::ConApp(c, _) if *c == none);
        let other = match (is_none(ts.0), is_none(ts.1)) {
            (true, false) => sides.1,
            (false, true) => sides.0,
            _ => return None,
        };
        let text = self.src_marked(cx, other.span, false);
        let atom = matches!(
            other.kind,
            ExprKind::Var(_)
                | ExprKind::Con(_)
                | ExprKind::Lit(_)
                | ExprKind::Unit
                | ExprKind::Tuple(_)
                | ExprKind::List(_)
                | ExprKind::Field(..)
                | ExprKind::Index(..)
                | ExprKind::OpRef(_)
                | ExprKind::SectionL(..)
                | ExprKind::SectionR(..)
                | ExprKind::Template(..)
        );
        Some((text, atom))
    }

    /// Build a built-in operator application (#528) on operands of type `lty`.
    #[allow(clippy::too_many_arguments)]
    fn finish_arith(&mut self, cx: &Cx, op: Op, lt: Tm, rt: Tm, lty: Val, sides: (&Expr, &Expr), span: Span) -> (Tm, Val) {
        let operands = sides.0.span.to(sides.1.span);
        {
            {
                let (prim, class, result) = match op {
                    Op::Add => (Prim::Add, Some(OpClass::Numeric), None),
                    Op::Sub => (Prim::Sub, Some(OpClass::Numeric), None),
                    Op::Mul => (Prim::Mul, Some(OpClass::Numeric), None),
                    Op::Div => (Prim::Div, Some(OpClass::Numeric), None),
                    Op::Rem => (Prim::Rem, Some(OpClass::Numeric), None),
                    Op::Lt => (Prim::Lt, Some(OpClass::Ordered), Some(self.bool_ty())),
                    Op::Le => (Prim::Le, Some(OpClass::Ordered), Some(self.bool_ty())),
                    Op::Gt => (Prim::Gt, Some(OpClass::Ordered), Some(self.bool_ty())),
                    Op::Ge => (Prim::Ge, Some(OpClass::Ordered), Some(self.bool_ty())),
                    Op::EqEq => (Prim::Eq, None, Some(self.bool_ty())),
                    Op::Ne => (Prim::Ne, None, Some(self.bool_ty())),
                    Op::Concat => (Prim::Concat, Some(OpClass::Concat), None),
                    _ => unreachable!(),
                };
                // The operands' type not known yet, and not only a number's
                // (a literal's): a number's or a class's function, decided
                // once it is (§9.8).
                let site = (Self::class_op(op).is_some() && self.maybe_class_type(&lty)).then(|| {
                    let head = self.fresh_meta(cx);
                    let Tm::Meta(meta) = head.head() else { unreachable!() };
                    self.g.op_metas.borrow_mut().insert(*meta);
                    OpSite { op: SiteOp::Binary(op), meta: *meta, head, cx: cx.clone(), span, result: None }
                });
                if let Some(kind) = class {
                    self.deferred.push(Deferred {
                        none_test: None,
                        givens: self.givens.clone(),
                        scope: None,
                        ty: lty.clone(),
                        kind,
                        span: operands,
                        what: text!("`{op}`"),
                        lvl: cx.lvl(),
                        names: cx.names(),
                        owner: self.cur_fn,
                        lit: None,
                        site: site.clone(),
                    });
                }
                if matches!(op, Op::EqEq | Op::Ne) {
                    self.observe(operands, lty.clone());
                }
                // Compiled code never compares functions (#614).
                if matches!(op, Op::EqEq | Op::Ne) && self.in_spec == 0 && self.in_proof == 0 {
                    let none_test = self.none_test(cx, (&lt, &rt), sides);
                    self.deferred.push(Deferred {
                        none_test,
                        givens: self.givens.clone(),
                        scope: Some(cx.clone()),
                        ty: lty.clone(),
                        kind: OpClass::Comparable,
                        span: operands,
                        what: text!("`{op}`"),
                        lvl: cx.lvl(),
                        names: cx.names(),
                        owner: self.cur_fn,
                        lit: None,
                        site: None,
                    });
                }
                // Only the obligations need the operands' values: evaluating
                // the left operand walks every operator chained below it.
                match op {
                    Op::Sub => {
                        let (lv, rv) = (self.eval(cx, &lt), self.eval(cx, &rt));
                        let goal = Self::prim_val(Prim::Ge, vec![lv, rv]);
                        let text = self.src_marked(cx, span, false);
                        self.oblige(cx, span, ObKind::NatSub, text, goal, Some(lty.clone()));
                    }
                    Op::Div | Op::Rem => {
                        let rv = self.eval(cx, &rt);
                        let zero = Val::Lit(Lit::Num(0));
                        let goal = Self::prim_val(Prim::Ne, vec![rv, zero]);
                        let text = self.src_marked(cx, span, false);
                        self.oblige(cx, span, ObKind::Div, text, goal, None);
                    }
                    _ => {}
                }
                let args = if prim == Prim::Sub {
                    // The runtime and the evaluator need to know whether this is `Nat` subtraction.
                    vec![lt, rt, quote(&self.g, cx.lvl(), &lty)]
                } else if matches!(prim, Prim::Eq | Prim::Ne) && (self.in_spec > 0 || self.in_proof > 0) {
                    // The type compared at, for the prover: two functions
                    // are equal where they agree at every value of their
                    // parameter's type (§7.3), so `==` on a type holding
                    // functions depends on it. Compiled code never compares
                    // functions.
                    vec![lt, rt, quote(&self.g, cx.lvl(), &lty)]
                } else {
                    vec![lt, rt]
                };
                let result = match (result, class) {
                    (Some(r), _) => r,
                    // Arithmetic gives the operands' range, or their base
                    // number type (#616).
                    (None, Some(OpClass::Numeric)) => {
                        let (a, b) = self.operand_types.take().unwrap_or_else(|| (lty.clone(), lty.clone()));
                        let r = self.arith_result(cx, prim.clone(), &args[0], &args[1], &lty, &a, &b, span);
                        if let Some(site) = &site {
                            if let Some(ar) = self.arith_results.last_mut() {
                                ar.site = Some(site.meta);
                            }
                            if let Some(d) = self.deferred.iter_mut().rev().find(|d| d.site.as_ref().is_some_and(|s| s.meta == site.meta)) {
                                d.site.as_mut().unwrap().result = Some(r.clone());
                            }
                        }
                        r
                    }
                    (None, _) => lty,
                };
                if let Some(site) = site {
                    let mut args = args;
                    let pos = crate::core::Pos::new(span);
                    let rt = args.swap_remove(1);
                    let lt = args.swap_remove(0);
                    let f = Tm::App(Rc::new(site.head), Rc::new(lt), Icit::Expl, Mult::Many, pos);
                    return (Tm::App(Rc::new(f), Rc::new(rt), Icit::Expl, Mult::Many, pos), result);
                }
                (Tm::PrimApp(prim, args, crate::core::Pos::new(span)), result)
            }
        }
    }

    // ── fields and qualified names ──────────────────────────────────────────

    /// `C.Name` without the types it is for (E0291).
    fn assoc_without_types(&mut self, tid: TyId, acc: DefId, class: &Expr, name: &Ident, span: Span) -> (Tm, Val) {
        self.index_class_type(Some(class), tid, acc, name.span);
        // The class as written: `C`, or `m.C` through its module.
        let written = self.mark_written(&self.cur.clone(), self.src_text(class.span).trim(), true, &[]);
        let Some(cd) = self.class_defs.get(&tid) else { return (Tm::Error, Val::Error) };
        let (cn, n) = (self.named_ty(tid), field_named(&name.name));
        let l = |x: &str| crate::core::mark(crate::core::Marked::Local, x);
        let d = if cd.params.len() == 1 {
            let (t, a) = (l("t"), l("a"));
            Diagnostic::error("E0291", text!("`{written}.{n}` needs the type it is for"), span)
                .with_label(text!("each instance of `{cn}` gives its own `{n}`"))
                .with_help(text!("write `{written}.{n} {t}` for the type `{t}`, e.g. `{written}.{n} {a}` under a clause `{written} {a}`"))
        } else {
            let ps = cd.params.iter().map(|p| l(p)).collect::<Vec<_>>().joined(" ");
            Diagnostic::error("E0291", text!("`{written}.{n}` needs the {} types it is for", cd.params.len()), span)
                .with_label(text!("each instance of `{cn}` gives its own `{n}`"))
                .with_help(text!("write `{written}.{n} {ps}` under a clause `{written} {ps}`"))
        };
        self.err(d);
        (Tm::Error, Val::Error)
    }

    fn elab_field(&mut self, cx: &mut Cx, x: &Expr, name: &Ident, span: Span) -> (Tm, Val) {
        if Self::is_cursor(&name.name) {
            return self.note_member(cx, x);
        }
        // `Ord.le`: a class's function or lemma (#615); `m.Ord.le` through
        // its module's qualifier.
        if let Some(cd) = self.class_named(x, Some(cx)).and_then(|t| self.class_defs.get(&t).cloned()) {
            let tid = cd.tid;
            let member = self.class_member(&cd, &name.name);
            if let Some(acc) = self.assoc_defs.get(&(tid, name.name.clone())).copied() {
                return self.assoc_without_types(tid, acc, x, name, span);
            }
            return match member {
                Some(s) => {
                    self.index_class(x, tid);
                    self.index_sym(name.span, s);
                    self.named_term(cx, s, span)
                }
                None => {
                    let cur = self.cur.clone();
                    let names: Vec<Text> = cd
                        .members
                        .iter()
                        .map(|m| self.mark_written(&cur, &m.name().name, matches!(m, crate::syntax::ast::ClassMember::Type { .. }), &[]))
                        .collect();
                    // A member of a class a clause on its parameters names
                    // (#1272): that class's, named through it.
                    let mut todo: Vec<TyId> = cd.supers.iter().map(|(s, _, _)| *s).collect();
                    let mut seen = std::collections::HashSet::new();
                    let mut owner = None;
                    while let Some(s) = todo.pop() {
                        if !seen.insert(s) {
                            continue;
                        }
                        let Some(sd) = self.class_defs.get(&s) else { continue };
                        if sd.members.iter().any(|m| m.name().name == name.name && !matches!(m, crate::syntax::ast::ClassMember::Type { .. })) {
                            owner = Some(s);
                            break;
                        }
                        todo.extend(sd.supers.iter().map(|(s, _, _)| *s));
                    }
                    let help = match owner {
                        Some(s) => {
                            let (holder, sname) = (self.named_ty(tid), self.named_ty(s));
                            let member = self.mark_written(&cur, &name.name, false, &[]);
                            text!("`{member}` is `{sname}`'s, which `{holder}` holds: write `{sname}.{member}`")
                        }
                        None => text!("its members are `{}`", names.joined("`, `")),
                    };
                    let member = self.mark_written(&cur, &name.name, false, &[]);
                    self.err(
                        Diagnostic::error("E0206", text!("class `{}` has no function or lemma `{member}`", self.named_ty(tid)), name.span)
                            .with_help(help),
                    );
                    (Tm::Error, Val::Error)
                }
            };
        }
        // `Shape.Circle`: an enum's constructor through its type; `m.Shape.Circle`
        // through its module's qualifier (§6 rule 15).
        if name.name.starts_with(|c: char| c.is_uppercase()) {
            match self.type_named(x, Some(cx)) {
                Some(Sym::Ty(t)) => return self.constructor_of(cx, x, t, name, span),
                Some(Sym::Def(d)) if crate::core::is_type_former(&self.g.defs[d.0 as usize].ty) => {
                    self.alias_constructor(d, name);
                    return (Tm::Error, Val::Error);
                }
                _ => {}
            }
        }
        if let ExprKind::Var(q) = &x.kind {
            if cx.lookup(q).is_none() {
                if let Some(m) = self.qualifier(q) {
                    return match self.resolve_qualified(&m, &name.name, cx.type_pos) {
                        Some(s) => {
                            self.index_module(x.span, &m);
                            self.index_sym(name.span, s);
                            self.named_term(cx, s, span)
                        }
                        None => {
                            self.unknown_qualified(q, x.span, name, cx.type_pos);
                            (Tm::Error, Val::Error)
                        }
                    };
                }
                if self.resolve(q, false).is_none()
                    && (self.may_be_qualifier(&self.cur, q)
                        || self.list_qualifier_help(q, Some(&name.name)).or_else(|| self.std_module_help(q)).is_some())
                {
                    self.unknown_qualified(q, x.span, name, cx.type_pos);
                    return (Tm::Error, Val::Error);
                }
            }
        }
        // A record's field: the record isn't the head.
        let head = std::mem::take(&mut self.in_app_head);
        let (xt, xty) = self.infer(cx, x);
        self.in_app_head = head;
        // A class's type at an instance not found yet (`q"…".sql`, its
        // type `Template.Result Building`, #132): find the instances the
        // types known so far choose, and look again.
        if !matches!(self.force(&xty), Val::TyCon(..)) && !self.inst_reqs.is_empty() {
            self.solve_instances(false);
            self.retry_waiting(false);
        }
        match self.force(&xty) {
            Val::TyCon(tid, _) if self.g.tys[tid.0 as usize].is_record && self.sealed_from(tid).is_some() => {
                self.err(self.sealed_error(tid, "fields", name.span));
                (Tm::Error, Val::Error)
            }
            Val::TyCon(tid, params) if self.g.tys[tid.0 as usize].is_record => {
                let cid = self.g.tys[tid.0 as usize].ctors[0];
                let fields = self.g.cons[cid.0 as usize].fields.clone();
                let Some(idx) = fields.iter().position(|f| f.0.as_ref() == name.name) else {
                    let names: Vec<Text> =
                        fields.iter().filter(|f| f.2 == Icit::Expl).map(|f| text!("`{}`", field_named(&f.0))).collect();
                    let tname = self.named_ty(tid);
                    let mut d = Diagnostic::error("E0207", text!("record `{tname}` has no field `{}`", field_named(&name.name)), name.span);
                    if !names.is_empty() {
                        d = d.with_help(text!("its fields are {}", names.joined(", ")));
                    }
                    self.err(d);
                    return (Tm::Error, Val::Error);
                };
                self.index_global(name.span, index::Target::Field(cid, idx));
                let xv = self.eval(cx, &xt);
                // Each field's type, in the context of the parameters and the
                // fields before it.
                let mut env: Vec<Val> = params.to_vec();
                let mut ftys = Vec::new();
                for (j, f) in fields.iter().enumerate() {
                    ftys.push(eval(&self.g, &crate::core::Env::from(env.clone()), &f.3));
                    env.push(crate::core::eval(
                        &self.g,
                        &crate::core::Env::from(vec![xv.clone()]),
                        &Tm::Field(Rc::new(Tm::Var(0)), cid, j, crate::core::Pos::NONE),
                    ));
                }
                // Reading a field uses the whole record: at runtime, it may
                // not drop another field holding a resource (#643, E0406).
                if self.in_spec == 0 && self.in_proof == 0 && self.val_linear(&xty) {
                    let others: Vec<Text> = fields
                        .iter()
                        .zip(&ftys)
                        .enumerate()
                        .filter(|(j, (f, t))| *j != idx && f.1 != Mult::Zero && self.val_linear(t))
                        .map(|(_, (f, _))| text!("`{}`", field_named(&f.0)))
                        .collect();
                    if !others.is_empty() {
                        self.part_reported_at(cx, &xt);
                        let tname = self.named_ty(tid);
                        let cname = self.named_con(cid);
                        let all: Vec<Text> =
                            fields.iter().filter(|f| f.2 == Icit::Expl).map(|f| field_named(&f.0)).collect();
                        let verb = if others.len() == 1 { text!("holds") } else { text!("hold") };
                        self.err(
                            Diagnostic::error(
                                "E0406",
                                text!("reading `{}` would drop the rest of this `{tname}`, and {} {verb} a resource", field_named(&name.name), others.joined(", ")),
                                name.span,
                            )
                            .with_label(text!("reading a field uses the whole record"))
                            .with_help(text!(
                                "take it apart with `match` (`{cname} {} -> …`) and use {} too",
                                all.joined(" "),
                                others.joined(", ")
                            )),
                        );
                    }
                }
                let fty = ftys[idx].clone();
                (Tm::Field(Rc::new(xt), cid, idx, crate::core::Pos::new(span)), fty)
            }
            Val::Error => (Tm::Error, Val::Error),
            // Unknown because of an error already reported.
            Val::Neutral(Head::Meta(m), _) if self.follows_error(&m) => (Tm::Error, Val::Error),
            _ => {
                let shown = self.show_written(cx, &xty);
                let mut d = Diagnostic::error("E0207", text!("`{shown}` has no field `{}`", field_named(&name.name)), name.span)
                    .with_label(text!("this is a `{shown}`, not a record"));
                // A local variable hiding an imported module of the same name.
                if let ExprKind::Var(q) = &x.kind {
                    if let Some(m) = self.qualifier(q).filter(|_| cx.lookup(q).is_some()) {
                        d = d.with_help(text!(
                            "the variable `{}` hides the module `{}` here; give the variable another name",
                                local_named(q),
                                module_named(&m)
                        ));
                    } else if cx.lookup(q).is_none() {
                        // Or a name from a module that is only imported with
                        // a list.
                        if let Some(h) = self.list_qualifier_help(q, Some(&name.name)) {
                            d = d.with_help(h);
                        }
                    }
                }
                self.err(d);
                (Tm::Error, Val::Error)
            }
        }
    }

    /// Report `n`, a type's or constructor's name that names nothing here,
    /// unless an import with an error may have brought it.
    pub fn unknown_con(&mut self, n: &str, span: Span) {
        if self.unread_name(n) {
            return;
        }
        let mut d = Diagnostic::error("E0204", text!("unknown name `{}`", verbatim(n)), span).with_label(text!("not found"));
        if let Some(h) = self.listed_help(n) {
            d = d.with_help(h);
        } else if let Some(m) = self.private_in_imports(n) {
            d = self.private_help(d, &self.cur, &m, n);
        }
        self.err(d);
    }

    /// Report `q.name`, which names nothing: the module `q` doesn't give
    /// `name` (E0206), or `q` is no module's name here (E0204), unless its
    /// import failed, which is reported.
    pub fn unknown_qualified(&mut self, q: &str, at: Span, name: &Ident, type_pos: bool) {
        let Some(m) = self.qualifier(q) else {
            if self.may_be_qualifier(&self.cur, q) {
                self.note_error();
                return;
            }
            // A qualifier: a module of that name before a declaration.
            let mut d = Diagnostic::error("E0204", text!("unknown name `{}`", verbatim(q)), at).with_label(text!("not found"));
            if let Some(h) = self.list_qualifier_help(q, Some(&name.name)).or_else(|| self.std_module_help(q)) {
                d = d.with_help(h);
            }
            self.err(d);
            return;
        };
        let written = self.mark_written(&self.cur, &name.name, type_pos, &[]);
        let mut d = Diagnostic::error("E0206", text!("module `{}` has no export named `{written}`", module_named(&m)), name.span);
        if self.declares_privately(&m, &name.name) {
            d = self.private_help(d, &self.cur, &m, &name.name);
        } else if let Some(s) = self.resolve(&name.name, type_pos) {
            // In scope without the module's name: the prelude's, or imported.
            d = d.with_help(text!("`{}` is in scope here without a module's name", self.named_sym(s)));
        } else if let Some(h) = self.inside_help(&self.cur, &m, &name.name, Some(q)) {
            d = d.with_help(h);
        }
        self.err(d);
    }

    /// `name`, a constructor of the type `tid`, which `x` names: `x.name`,
    /// at `span` (§6 rule 15).
    fn constructor_of(&mut self, cx: &mut Cx, x: &Expr, tid: TyId, name: &Ident, span: Span) -> (Tm, Val) {
        self.index_class(x, tid);
        if self.sealed_from(tid).is_some() {
            self.err(self.sealed_error(tid, "constructors", name.span));
            return (Tm::Error, Val::Error);
        }
        if self.g.tys[tid.0 as usize].is_record {
            let mut d = Diagnostic::error("E0206", text!("`{}` is a record, which has no constructors to name through it", self.named_ty(tid)), name.span);
            if let Some(c) = self.g.tys[tid.0 as usize].ctors.first() {
                d = d.with_help(text!("a record and its constructor are one name: write `{}`", self.named_sym(Sym::Con(*c))));
            }
            self.err(d);
            return (Tm::Error, Val::Error);
        }
        let Some(c) = self.constructor(tid, &name.name) else {
            let ty = self.named_ty(tid);
            let mut d = Diagnostic::error("E0206", text!("type `{ty}` has no constructor `{}`", local_named(&name.name)), name.span);
            let its: Vec<Text> =
                self.constructors_through(tid).iter().map(|c| text!("`{}`", local_named(&self.g.cons[c.0 as usize].name))).collect();
            match its.as_slice() {
                [] => {}
                [one] => d = d.with_help(text!("its constructor is {one}")),
                _ => d = d.with_help(text!("its constructors are {}", its.joined(", "))),
            }
            self.err(d);
            return (Tm::Error, Val::Error);
        };
        self.index_sym(name.span, Sym::Con(c));
        self.named_term(cx, Sym::Con(c), span)
    }

    /// E0206: `name` through the alias `d`, which has no constructors of
    /// its own: the type it stands for does (§6 rule 15).
    fn alias_constructor(&mut self, d: DefId, name: &Ident) {
        let as_written = local_named(&name.name);
        let mut e = Diagnostic::error("E0206", text!("`{}` is an alias, which has no constructors", self.named_def(d)), name.span);
        // The type it stands for, at any arguments.
        let mut t = self.g.defs[d.0 as usize].body.clone();
        while let Some(Tm::Lam(_, _, _, b)) = t {
            t = Some((*b).clone());
        }
        if let Some(Tm::TyCon(t) | Tm::TyConApp(t, _)) = t {
            if self.constructor(t, &name.name).is_some() && self.sealed_from(t).is_none() {
                e = e.with_help(text!("`{as_written}` is a constructor of `{0}`, the type it stands for: write `{0}.{as_written}`", self.named_ty(t)));
            }
            // A record is written by its one name.
            let ti = &self.g.tys[t.0 as usize];
            if let (true, Some(c)) = (ti.is_record && self.sealed_from(t).is_none(), ti.ctors.first()) {
                e = e.with_help(text!("it stands for the record `{0}`: write `{0}`", self.named_sym(Sym::Con(*c))));
            }
        }
        self.err(e);
    }

    // ── blocks and statements ───────────────────────────────────────────────

    pub fn block_from(&mut self, cx: &mut Cx, stmts: &[Stmt], result: &Expr, expected: &Val, tail: bool) -> Tm {
        let Some((first, rest)) = stmts.split_first() else {
            return self.check(cx, result, expected, tail);
        };
        match first {
            Stmt::Let(pat, rhs) => {
                match &pat.kind {
                    ast::PatKind::Var(_) | ast::PatKind::Wild => {
                        let name = match &pat.kind {
                            ast::PatKind::Var(n) => n.clone(),
                            _ => "_".to_string(),
                        };
                        self.let_var(cx, &name, pat.span, rhs, Mult::Many, rest, result, expected, tail)
                    }
                    _ => {
                        let arms = vec![(pat.clone(), None, ArmBody::Rest(rest, result))];
                        self.elab_match(cx, pattern::Scrut::Expr(rhs), arms, Some(expected), tail, pat.span).0
                    }
                }
            }
            Stmt::GhostLet(x, rhs) => self.let_var(cx, &x.name, x.span, rhs, Mult::Zero, rest, result, expected, tail),
            Stmt::HaveType(x, ty) => {
                let saved = cx.facts.len();
                let stated = self.have_type(cx, x, ty);
                let t = self.block_from(cx, rest, result, expected, tail);
                cx.facts.truncate(saved);
                stating(stated, t)
            }
            Stmt::Have(h) => {
                let saved = cx.facts.len();
                self.in_have += 1;
                let stated = self.have(cx, h);
                self.in_have -= 1;
                let t = self.block_from(cx, rest, result, expected, tail);
                cx.facts.truncate(saved);
                stating(stated, t)
            }
            Stmt::Bind(pat, act) => self.bind_line(cx, pat, act, rest, result, expected),
            Stmt::Then(act) => {
                let wild = ast::Pattern { kind: ast::PatKind::Wild, span: act.span };
                self.bind_line(cx, &wild, act, rest, result, expected)
            }
            Stmt::Expr(e) => {
                let unit = self.unit();
                let (t, ty) = self.infer(cx, e);
                // A number is never `Unit`; don't let unification decide that it is.
                let numeric = self.default_if_numeric(&ty);
                if numeric
                    || (!crate::core::is_unit_ty(&self.g, &ty)
                        && unify(&self.g, cx.lvl(), &unit, &ty).is_err())
                {
                    let shown = self.show_written(cx, &ty);
                    // An action does nothing until it is run (§8.1).
                    let help = if self.is_action(&ty) {
                        text!("an action runs only where a `do` block joins it to the others: write `do` before this block's lines")
                    } else {
                        text!("only calls returning `{}` can stand alone; write `let _ = …` to discard a value, or make it the block's last line", self.prelude_named("Unit"))
                    };
                    self.err(Diagnostic::error("E0215", text!("this line produces {} `{shown}`, which would be thrown away", super::tyeq::article(&shown)), e.span).with_help(help));
                }
                let v = self.eval(cx, &t);
                cx.define("_", unit, v, Mult::Many);
                let body = self.block_from(cx, rest, result, expected, tail);
                cx.pop();
                Tm::Let(Rc::from("_"), Mult::Many, Rc::new(crate::core::unit_ty_tm(&self.g)), Rc::new(t), Rc::new(body))
            }

        }
    }

    /// `let name = rhs` and the rest of the block. `declared`: `Many`, or
    /// `Zero` for a type bound `ghost` (`Stmt::GhostLet`); a value whose
    /// type is a resource makes a `Many` one `own` (#533).
    #[allow(clippy::too_many_arguments)]
    fn let_var(
        &mut self,
        cx: &mut Cx,
        name: &str,
        span: Span,
        rhs: &Expr,
        declared: Mult,
        rest: &[Stmt],
        result: &Expr,
        expected: &Val,
        tail: bool,
    ) -> Tm {
        let erased = declared == Mult::Zero;
        self.in_erased += erased as usize;
        let (t, ty) = self.infer(cx, rhs);
        self.in_erased -= erased as usize;
        let ty = self.reduce_type(&ty);
        if name == "_" && self.val_linear(&ty) {
            self.report_dropped(cx, &ty, span);
        }
        let mult = self.named_mult_from(cx, name, &ty, span, declared, &t);
        let v = self.eval(cx, &t);
        let tyt = quote(&self.g, cx.lvl(), &ty);
        let l = cx.define_by(name, ty, v, mult, t.clone());
        if name != "_" {
            self.bound_at(cx, l, span);
        }
        // `let x = y` keeps y's structural information.
        if let ExprKind::Var(src) = &rhs.kind {
            let found = cx.locals.iter().take(l).rposition(|x| x.name.as_ref() == src.as_str());
            if let Some(sl) = found {
                cx.local_mut(l).sub = cx.locals[sl].sub;
                cx.local_mut(l).sub_cond = cx.locals[sl].sub_cond;
            }
        }
        let body = self.block_from(cx, rest, result, expected, tail);
        cx.pop();
        let nm = if name != "_" { self.binder_name(name, span) } else { Rc::from("_") };
        Tm::Let(nm, mult, Rc::new(tyt), Rc::new(t), Rc::new(body))
    }

    /// A lambda `\pats -> body` checked against the function type `exp`,
    /// `(x~a -> c x)` (`m`: the parameter's multiplicity; `once`: called
    /// exactly once). `body` is the lambda's, or the rest of a `do` block
    /// after a bind (one pattern).
    #[allow(clippy::too_many_arguments)]
    fn lambda_against(&mut self, cx: &mut Cx, span: Span, pats: &[ast::Pattern], body: ArmBody, pi: (Mult, &Val, &Closure, Arrow), exp: &Val, tail: bool) -> Tm {
        let (m, a, c, arrow) = pi;
        let do_line = matches!(body, ArmBody::Rest(..));
        let given = if do_line { self.do_line_given.take() } else { None };
        let calls = if do_line { self.do_line_calls.take() } else { None };
        let map_sub = self.map_elem_sub.take();
        let p = &pats[0];
        let (name, simple) = match &p.kind {
            ast::PatKind::Var(n) => (n.clone(), true),
            ast::PatKind::Wild => ("_".to_string(), true),
            _ => (format!("$arg{}", cx.lvl()), false),
        };
        let v = Val::var(cx.lvl());
        let nm = self.binder_name(&name, p.span);
        // Whether `own` here means anything is decided once the
        // parameter's type is known, by the usage check (#672 b).
        if m == Mult::One {
            self.lam_domains.insert(Rc::as_ptr(&nm) as *const u8 as usize, (a.clone(), cx.lvl()));
        }
        // A domain with an inline refinement (`(x~a, contains xs x)`,
        // `(i~Nat, i < n)`): the parameter has its base type and the
        // predicates as facts, so a type inferred from it (`map (\x
        // -> x) xs`) doesn't gain the refinement.
        let anon = match self.refined_alias(a) {
            Some((d, args)) if self.is_direct_alias(a) && is_anon_alias(&self.g, d) => {
                unfold(&self.g, a).map(|base| (base, self.alias_chain(None, d, args)))
            }
            _ => None,
        };
        let pty = anon.as_ref().map_or_else(|| a.clone(), |(base, _)| base.clone());
        // What a `do` block's line binds is a local as a `let`'s is: a
        // resource is used exactly once, and `_` can't drop one (#533).
        let m = match body {
            ArmBody::Rest(..) if name == "_" && self.val_linear(&pty) => {
                self.report_dropped(cx, &pty, p.span);
                m
            }
            ArmBody::Rest(..) if simple => self.named_mult(cx, &name, &pty, p.span, m),
            _ => m,
        };
        let outer = cx.env();
        let l = cx.bind(&name, pty, m);
        // What a `do` block's rest knows of its parameter: the conditions
        // under which `bind` calls it with that value (§9.2).
        if let Some((test, line, lty)) = calls {
            let f = self.bind_call_fact(outer, &test, line, &lty, l);
            cx.assume(f);
        }
        // Its type equations hold in the body (SPEC §9.3).
        let givens_before = match self.refined_alias(a) {
            Some((d, args)) if anon.is_some() => {
                let eqs = self.alias_givens(d, &args, &Val::var(l));
                self.assume_teqs_in(cx, eqs)
            }
            _ => self.givens.len(),
        };
        if let Some((_, preds)) = anon {
            for c in preds {
                let mut env = c.args;
                env.push(Val::var(l));
                let f = self.fact_pred(&c.pred, env);
                cx.assume(f);
            }
        }
        cx.local_mut(l).sub = map_sub.map(|e| e.p);
        cx.local_mut(l).sub_cond = map_sub.and_then(|e| e.cond);
        // The cowns a call's action makes are new (§8.5): the rest of the
        // block is built before the action runs, so every cown in scope
        // existed before.
        if let Some(given) = given {
            let ty = cx.locals[l].ty.clone();
            self.assume_new_cowns(cx, &Val::var(l), &ty, &given, l);
        }
        if simple && name != "_" {
            self.bound_at(cx, l, p.span);
        }
        let body_ty = apply_closure(&self.g, c, v);
        let more = match body {
            ArmBody::Expr(b) if pats.len() > 1 => Some(mk(ExprKind::Lambda(pats[1..].to_vec(), Box::new(b.clone())), span)),
            _ => None,
        };
        let rest = match (&more, body) {
            (Some(l), _) => ArmBody::Expr(l),
            (None, b) => b,
        };
        // A lambda's results are not the function's.
        let saved_post = self.tail_owes.take();
        let saved_result = std::mem::replace(&mut self.fn_result, false);
        // A loss of `own` in its result is the lambda's (`OnceLift`); a `do`
        // block's line's rest of the block has no result of its own.
        let saved_lam = std::mem::replace(&mut self.lam_body, (!do_line).then_some(span));
        let start = self.once_lifted.len();
        let t = if simple {
            self.arm_body(cx, rest, &body_ty, true)
        } else {
            let scrut = mk(ExprKind::Var(name.clone()), p.span);
            let arm = vec![(p.clone(), None, rest)];
            self.elab_match(cx, pattern::Scrut::Expr(&scrut), arm, Some(&body_ty), true, p.span).0
        };
        self.lam_body = saved_lam;
        // Its result's type with `own` wherever a result has it, in the
        // lambda's scope: a type mentioning what the body binds stays
        // where it was found.
        let (results, inner): (Vec<_>, Vec<_>) = self.once_lifted.split_off(start).into_iter().partition(|r| {
            let mut fv = std::collections::BTreeSet::new();
            crate::core::free_vars(&quote(&self.g, r.cx.lvl(), &r.given), 0, &mut fv);
            fv.iter().all(|i| r.cx.lvl() - 1 - i < cx.lvl())
        });
        self.once_unlifted(inner);
        let result = (!results.is_empty()).then(|| {
            let r = self.or_once_all(cx, &body_ty, results.iter().map(|r| r.given.clone()));
            (quote(&self.g, cx.lvl(), &r), results)
        });
        self.tail_owes = saved_post;
        self.fn_result = saved_result;
        self.givens.truncate(givens_before);
        cx.pop();
        let lam = Tm::Lam(nm, m, Icit::Expl, Rc::new(t));
        // A closure that holds what must be used exactly once, where
        // a function that may be called any number of times is
        // expected (§8.4).
        if !arrow.once() && do_line {
            if let Some(x) = self.holds_once(cx, &lam, 0) {
                // A resource live across a `do` block's line, at a monad
                // whose `bind` may run the rest of the block any number of
                // times, or not at all (§8.4).
                let rty = apply_closure(&self.g, c, Val::Error);
                let monad = match self.split_monadic(cx, &rty, span) {
                    Some((mo, _)) => self.show_monad(cx, &mo),
                    None => self.show_written(cx, &rty),
                };
                self.err(
                    Diagnostic::error("E0401", text!("`{x}` is held across this line, but the `do` block's monad, `{monad}`, may not run the rest of the block exactly once"), span)
                        .with_label(text!("`{x}` is used after this line"))
                        .with_help(text!("a resource may be held across a line only where the monad's `bind` takes its continuation `own`, as `{}`'s does; use `{x}` before this line, or after the block", self.std_named("std.io", "Io"))),
                );
                // Reported here, not again by the usage check.
                if let Some(f) = self.cur_fn {
                    for l in self.held_once(cx, &lam, 0) {
                        self.part_reported.insert((f, cx.locals[l].name.to_string()));
                    }
                }
                return lam;
            }
        }
        // What it holds, and its result: the lambda's type has `own` where
        // either needs it.
        let holds = !arrow.once() && self.holds_once(cx, &lam, 0).is_some();
        match (quote(&self.g, cx.lvl(), exp), result) {
            (Tm::Pi(x, m, i, a, b, o), result) if holds || result.is_some() => {
                let (b, results) = match result {
                    Some((r, results)) => (Rc::new(r), results),
                    None => (b, Vec::new()),
                };
                let given = self.eval(cx, &Tm::Pi(x, m, i, a, b, o.or_once(Arrow::of_once(holds))));
                if results.is_empty() {
                    self.once_into_many(cx, exp, &given, &lam, span, tail);
                } else {
                    self.once_holder(cx, exp, &given, &lam, span, tail, results);
                }
            }
            (_, Some((_, results))) => self.once_unlifted(results),
            _ => {}
        }
        lam
    }

    /// `std.monad`'s `bind`, which a `do` block's lines are joined with
    /// (#1008).
    fn monad_bind(&self) -> Option<DefId> {
        match self.modules.get("std.monad")?.values.get("bind") {
            Some(Sym::Def(d)) => Some(*d),
            _ => None,
        }
    }

    /// `ty` as a computation `m a` of some monad `m`: `m` and `a`, unknowns
    /// solved by unification, if it is one.
    pub(super) fn split_monadic(&mut self, cx: &Cx, ty: &Val, span: Span) -> Option<(Val, Val)> {
        let mt = self.fresh_meta(cx);
        let at = self.fresh_meta(cx);
        let ma = Tm::App(Rc::new(mt.clone()), Rc::new(at.clone()), Icit::Expl, Mult::Many, crate::core::Pos::new(span));
        let mav = self.eval(cx, &ma);
        unify(&self.g, cx.lvl(), &mav, ty).ok()?;
        Some((self.eval(cx, &mt), self.eval(cx, &at)))
    }

    /// `do` and its block (#1008), of the type `expected`: a computation
    /// `m a` of some monad `m`, its lines joined with `bind`.
    fn check_do(&mut self, cx: &mut Cx, b: &ast::Block, expected: &Val, span: Span, tail: bool) -> Tm {
        let kw = Span { start: span.start, end: span.start + 2 };
        let monad = match self.split_monadic(cx, expected, kw) {
            Some((m, _)) => Some(m),
            None => {
                if !matches!(self.force(expected), Val::Error) {
                    let shown = self.show_written(cx, expected);
                    self.err(
                        Diagnostic::error("E0235", text!("a `do` block is a computation of a monad, but {} `{shown}` is expected here", super::tyeq::article(&shown)), kw)
                            .with_label(text!("expected `{shown}`"))
                            .with_help(text!(
                                "a `do` block's value is a computation such as an `{}` or a `{}`; for a plain value, write its lines without `do`",
                                self.prelude_example("Option a", true),
                                self.prelude_example("Result e a", true)
                            )),
                    );
                }
                None
            }
        };
        let saved = std::mem::replace(&mut self.do_monad, monad);
        let last = self.do_last.replace(b.result.span);
        let t = self.block_from(cx, &b.stmts, &b.result, expected, tail);
        self.do_monad = saved;
        self.do_last = last;
        t
    }

    /// A `do` block's line `pat <- act` (or a bare `act`, `pat` a `_`) and
    /// the rest of the block: `bind act (\pat -> rest)`, the block of type
    /// `expected` (#1008).
    #[allow(clippy::too_many_arguments)]
    fn bind_line(&mut self, cx: &mut Cx, pat: &ast::Pattern, act: &Expr, rest: &[Stmt], result: &Expr, expected: &Val) -> Tm {
        let Some(bind) = self.monad_bind() else {
            self.err(Diagnostic::error("E0235", text!("a `do` block needs the standard library's `Monad`, which isn't loaded"), act.span));
            return Tm::Error;
        };
        let (f, fty) = self.sym_term(cx, Sym::Def(bind), act.span);
        self.name_span = act.span;
        let (f, fty) = self.insert(cx, f, fty);
        let bind_use = self.app_use.and_then(|u| u.3);
        // The block is `bind`'s result, `m b`: that decides `m` first, so a
        // line of another monad is told apart from it. `bind`'s type
        // doesn't depend on its arguments.
        let Val::Pi(_, _, _, _, c1, _) = self.force(&fty) else { return Tm::Error };
        let Val::Pi(_, _, _, _, kc, _) = self.force(&apply_closure(&self.g, &c1, Val::Error)) else { return Tm::Error };
        let rty = apply_closure(&self.g, &kc, Val::Error);
        // Not a monad's computation: reported once, for the block (E0235).
        let _ = unify(&self.g, cx.lvl(), expected, &rty);
        // A `match`, `if` or block as a line: checked against a computation
        // of the block's monad, where it is known, so that its branches
        // need not decide it each by itself.
        let block = self.do_monad.clone().filter(|m| !matches!(self.force(m), Val::Neutral(Head::Meta(_), _)));
        let (at, aty) = match block {
            Some(mo) if matches!(act.kind, ExprKind::Match(..) | ExprKind::If(..) | ExprKind::Block(..)) => {
                // What it gives is its branches' join (§7.5): no branch
                // decides it before the others.
                let ty = self.computation_of(cx, mo.clone());
                let facts = cx.facts.len();
                let (p, m) = self.join_placeholder(cx, Some(&ty));
                self.join_monads.insert(m, mo);
                let t = self.check(cx, act, &p, false);
                self.join_monads.remove(&m);
                (t, self.joined_type(cx, facts, m, &p))
            }
            _ => self.infer(cx, act),
        };
        // At an instance whose `bind` takes the line `own` (an action that
        // holds a resource, §8.4), and its continuation, so that what the
        // block holds may be live across the line.
        let mut fty = fty;
        if let Val::Pi(_, _, _, dom, ..) = self.force(&fty) {
            let _ = unify(&self.g, cx.lvl(), &dom, &aty);
        }
        if let Some(own) = self.instance_own_param(cx, bind, &f, &fty, 0) {
            fty = own;
        }
        let bind_f = f.clone();
        let (f1, ty1) = if self.line_fits(cx, act, &aty) { self.apply_tm(cx, f, fty, at.clone(), &aty, act.span) } else { (Tm::Error, Val::Error) };
        let ty1 = self.instance_own_param(cx, bind, &f1, &ty1, 1).unwrap_or(ty1);
        let kmult = match self.force(&ty1) {
            Val::Pi(_, km, ..) => km,
            _ => Mult::Many,
        };
        let Val::Pi(_, m, Icit::Expl, a, c, once) = (match self.force(&ty1) {
            Val::Pi(_, _, _, kdom, _, _) => self.force(&kdom),
            _ => Val::Error,
        }) else {
            // The rest is still checked, what the line binds unknown.
            let mut names = Vec::new();
            super::classes::pat_binds(pat, &mut names);
            for n in &names {
                cx.bind(n, Val::Error, Mult::Many);
            }
            let _ = self.block_from(cx, rest, result, expected, false);
            for _ in &names {
                cx.pop();
            }
            return Tm::Error;
        };
        let kexp = Val::Pi(Rc::from("_"), m, Icit::Expl, a.clone(), c.clone(), once);
        // What the line's action gives: new cowns, where it is a call of a
        // named function (§8.5).
        self.do_line_given = if self.is_action(&aty) { self.action_given(cx, &at) } else { None };
        // What the rest of the block knows: where `bind` calls it (§9.2),
        // at the instance the block's monad picks.
        self.solve_instances(false);
        self.do_line_calls = self.bind_calls(cx, &bind_f).map(|c| (c, self.eval(cx, &at), aty.clone()));
        let k = self.lambda_against(cx, pat.span, std::slice::from_ref(pat), ArmBody::Rest(rest, result), (m, &a, &c, once), &kexp, false);
        let t = Tm::App(Rc::new(f1), Rc::new(k), Icit::Expl, kmult, crate::core::Pos::new(act.span));
        let given: Vec<Rc<Tm>> = t.spine().1.into_iter().cloned().collect();
        self.note_call_args(bind_use, bind, &given, vec![act.span, act.span], true);
        self.implied_call(cx, &t, act.span);
        t
    }

    /// When a `do` block's line's `bind` (`f`, given its arguments up to
    /// the line) calls the rest of the block, where the prover sees its
    /// body (§9.2): that body at the line and the rest, two variables after
    /// `cx`'s, with each call of the rest made `x == a` for the value `a` it
    /// is given, `x` in the rest's variable, and every other result
    /// `False`. `None` where the body isn't visible, or uses the rest
    /// another way (passes it on, as `List`'s does, or calls it under a
    /// lambda): the rest knows nothing more there.
    fn bind_calls(&self, cx: &Cx, f: &Tm) -> Option<Tm> {
        let g = &self.g;
        let l = cx.lvl();
        let v = crate::core::app(g, crate::core::app(g, self.eval(cx, f), Val::var(l), Icit::Expl), Val::var(l + 1), Icit::Expl);
        let (d, v) = self.unfold_member(v)?;
        let info = &g.defs[d.0 as usize];
        if info.opaque || !self.body_visible(d) {
            return None;
        }
        let body = crate::core::without_delta(g, || quote(g, l + 2, &v));
        self.rest_calls(&body, 0)
    }

    /// `v`, a call of a definition, as its body: through a class's function
    /// and an instance's dictionary to the instance's function, whose body
    /// it is then, with nothing else unfolded. The function whose body it
    /// is, and the body at the call's arguments.
    /// `t`, a class's function applied to a known instance's dictionary
    /// (`contains xs x` on a list), as that instance's own function applied
    /// (`Seq (List a)`'s `contains`, its default's copy), under `lvl`
    /// binders. `None` for anything else.
    pub(crate) fn member_at_instance(&self, lvl: usize, t: &Tm) -> Option<Tm> {
        let g = &self.g;
        let Tm::Def(d) = t.head() else { return None };
        if !self.class_methods.contains(d) {
            return None;
        }
        let mut v = crate::core::eval(g, &g.id_env(lvl), t);
        loop {
            let Val::Neutral(Head::Def(d), _) = &v else { return None };
            if !(self.class_methods.contains(d) || self.dict_defs.contains(d)) {
                return Some(quote(g, lvl, &v));
            }
            v = crate::core::unfold_head(g, &v)?;
        }
    }

    pub(crate) fn unfold_member(&self, v: Val) -> Option<(DefId, Val)> {
        let g = &self.g;
        let mut v = crate::core::force_meta(g, v);
        loop {
            let Val::Neutral(Head::Def(d), _) = &v else { return None };
            let d = *d;
            let u = crate::core::unfold_head(g, &v)?;
            if !(self.class_methods.contains(&d) || self.dict_defs.contains(&d)) {
                return Some((d, u));
            }
            v = u;
        }
    }

    /// `bind_calls` of `t`, under `d` binders inside the body: the rest of
    /// the block is the variable `d`.
    fn rest_calls(&self, t: &Tm, d: usize) -> Option<Tm> {
        let uses = |x: &Tm| {
            let mut fv = std::collections::BTreeSet::new();
            crate::core::free_vars(x, 0, &mut fv);
            fv.contains(&d)
        };
        match t {
            Tm::Case(s, ct) => {
                if uses(s) {
                    return None;
                }
                let mut branches = Vec::new();
                for (c, n, b) in &ct.branches {
                    branches.push((*c, *n, self.rest_calls(b, d + n)?));
                }
                let mut lits = Vec::new();
                for (lit, b) in &ct.lits {
                    lits.push((lit.clone(), self.rest_calls(b, d)?));
                }
                let default = match &ct.default {
                    Some(b) => Some(self.rest_calls(b, d)?),
                    None => None,
                };
                Some(Tm::Case(s.clone(), Rc::new(CaseTm { branches, lits, default, moot: Vec::new(), arms: Vec::new(), names: ct.names.clone() })))
            }
            Tm::Let(x, m, ty, v, b) => {
                if uses(ty) || uses(v) {
                    return None;
                }
                Some(Tm::Let(x.clone(), *m, ty.clone(), v.clone(), Rc::new(self.rest_calls(b, d + 1)?)))
            }
            _ => {
                let (h, args) = t.spine();
                if matches!(h, Tm::Var(i) if *i == d) {
                    let a = args.first()?;
                    if args.iter().any(|a| uses(a)) {
                        return None;
                    }
                    return Some(Tm::PrimApp(Prim::Eq, vec![Tm::Var(d), (***a).clone()], crate::core::Pos::NONE));
                }
                if uses(t) { None } else { Some(self.bool_lit(false)) }
            }
        }
    }

    /// The fact a `do` block's rest has of its parameter (level `x`):
    /// `test` (`bind_calls`) at the line's computation `line` of type
    /// `lty`, over `outer`, the locals before the parameter. Where `bind`
    /// calls the rest only in one arm of a `match` on the line, with the
    /// one field of its constructor, that arm's equation (`mx == Ok x`), as
    /// a `match` arm has it; else the test (`True` where it holds).
    fn bind_call_fact(&self, outer: crate::core::Env, test: &Tm, line: Val, lty: &Val, x: usize) -> Val {
        if let Tm::Case(s, ct) = test {
            let falsy = |b: &Tm| matches!(b, Tm::ConApp(c, v) if Some(*c) == self.g.well_known.false_con && v.is_empty());
            let live: Vec<&(ConId, usize, Tm)> = ct.branches.iter().filter(|b| !falsy(&b.2)).collect();
            let only = ct.lits.iter().all(|b| falsy(&b.1)) && ct.default.as_ref().is_none_or(falsy);
            if let ([(c, 1, Tm::PrimApp(Prim::Eq, xs, _))], true, Tm::Var(1)) = (&live[..], only, &**s) {
                if matches!(&xs[..], [Tm::Var(1), Tm::Var(0)]) {
                    if let Val::TyCon(id, params) = self.force(lty) {
                        if id == self.g.cons[c.0 as usize].ty && params.len() == self.g.arity_ty(id) {
                            let all: Rc<[Val]> = params.iter().cloned().chain([Val::var(x)]).collect();
                            return Self::prim_val(Prim::Eq, vec![line, Val::Con(*c, all)]);
                        }
                    }
                }
            }
        }
        let mut env = outer;
        env.push(line);
        env.push(Val::var(x));
        Self::prim_val(Prim::Eq, vec![eval(&self.g, &env, test), self.bool_val(true)])
    }

    /// A computation of the monad `mo` as a `do` block's line, giving a
    /// type not known yet. `Io`'s `bind` takes its line `own`: it may hold
    /// a resource (§8.4).
    fn computation_of(&mut self, cx: &Cx, mo: Val) -> Val {
        let a = self.fresh_meta_val(cx);
        let ty = crate::core::app(&self.g, mo, a, Icit::Expl);
        match self.force(&ty) {
            Val::TyCon(t, xs) if Some(t) == self.g.well_known.io && self.g.well_known.io_once.is_some() => Val::TyCon(self.g.well_known.io_once.unwrap(), xs),
            ty => ty,
        }
    }

    /// Whether a `do` block's line of type `aty` may be a computation of
    /// the block's monad; E0235 if it is plainly not one: of another monad,
    /// or no computation. Anything else is for unification to report.
    fn line_fits(&mut self, cx: &mut Cx, act: &Expr, aty: &Val) -> bool {
        match self.force(aty) {
            Val::Error => return false,
            // Unification decides it.
            Val::Neutral(Head::Meta(_), _) => return true,
            _ => {}
        }
        let shown = self.show_written(cx, aty);
        let block = self.do_monad.clone().filter(|m| !matches!(self.force(m), Val::Neutral(Head::Meta(_), _)));
        let d = match (self.split_monadic(cx, aty, act.span), block) {
            (Some((line, _)), Some(block)) => {
                if unify(&self.g, cx.lvl(), &block, &line).is_ok() {
                    return true;
                }
                self.monads_differ(cx, &line, &block, &shown, act.span)
            }
            (Some(_), None) => return true,
            (None, block) => {
                let of = block.map(|b| text!(" of `{}`", self.show_monad(cx, &b))).unwrap_or_default();
                let an = super::tyeq::article(&shown);
                Diagnostic::error("E0235", text!("this line is {an} `{shown}`, not a computation{of}"), act.span)
                    .with_label(text!("this is {an} `{shown}`"))
                    .with_help(text!("a `do` block's lines are computations; bind a plain value with `{}`", self.prelude_example("let x = …", false)))
            }
        };
        self.err(d);
        false
    }

    /// E0235: a line of the monad `line` in a `do` block of the monad
    /// `block`.
    pub(super) fn monads_differ(&mut self, cx: &Cx, line: &Val, block: &Val, shown: &Text, span: Span) -> Diagnostic {
        let convert = self.converters(cx, line, block);
        let (line, block) = (self.show_monad(cx, line), self.show_monad(cx, block));
        let d = Diagnostic::error("E0235", text!("this line is a computation of `{line}`, but the `do` block's monad is `{block}`"), span)
            .with_label(text!("this is {} `{shown}`", super::tyeq::article(shown)));
        if convert.is_empty() {
            return d;
        }
        let fs: Vec<Text> = convert.iter().map(|f| text!("`{f}`")).collect();
        d.with_help(text!("{} makes a computation of `{line}` one of `{block}`: write `{} (…)`", fs.joined(" or "), convert[0]))
    }

    /// The functions that convert a computation of the monad `line` to one
    /// of the monad `block` (`io.lift`, `io.from`), as this module refers
    /// to them: those that the module declaring `block`'s type exports, or
    /// else `line`'s, of one explicit parameter, `L … a -> B … a` for every
    /// `a`. In the order of their names.
    fn converters(&self, cx: &Cx, line: &Val, block: &Val) -> Vec<Text> {
        let io = |id: TyId| if Some(id) == self.g.well_known.io_once { self.g.well_known.io.unwrap_or(id) } else { id };
        let head = |m: &Val| match self.force(&crate::core::app(&self.g, m.clone(), Val::var(cx.lvl()), Icit::Expl)) {
            Val::TyCon(id, _) => Some(io(id)),
            _ => None,
        };
        let (Some(l), Some(b)) = (head(line), head(block)) else { return Vec::new() };
        if l == b {
            return Vec::new();
        }
        let homes = [self.g.tys[b.0 as usize].module.to_string(), self.g.tys[l.0 as usize].module.to_string()];
        for home in homes {
            let Some(mi) = self.modules.get(&home) else { continue };
            let mut names: Vec<&String> = mi.values.keys().filter(|n| home == self.cur || self.sees(&self.cur, &home, n, false)).collect();
            names.sort();
            let found: Vec<Text> = names
                .into_iter()
                .filter_map(|n| match mi.values.get(n) {
                    Some(Sym::Def(d)) if self.converts(cx, *d, l, b) => Some(self.named_def(*d)),
                    _ => None,
                })
                .collect();
            if !found.is_empty() {
                return found;
            }
        }
        Vec::new()
    }

    /// Whether `d`'s type is `L … a -> B … a`, for every `a`: one explicit
    /// parameter, a computation of the type constructor `l`, and a result
    /// of `b` giving the same `a`.
    fn converts(&self, cx: &Cx, d: DefId, l: TyId, b: TyId) -> bool {
        let io = |id: TyId| if Some(id) == self.g.well_known.io_once { self.g.well_known.io.unwrap_or(id) } else { id };
        let mut lvl = cx.lvl();
        let mut ty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty);
        let (dom, res) = loop {
            match self.force(&ty) {
                Val::Pi(_, _, Icit::Impl, _, c, _) => {
                    ty = apply_closure(&self.g, &c, Val::var(lvl));
                    lvl += 1;
                }
                Val::Pi(_, _, Icit::Expl, dom, c, _) => break (self.force(&dom), self.force(&apply_closure(&self.g, &c, Val::var(lvl)))),
                _ => return false,
            }
        };
        let last = |v: &Val, want: TyId| match v {
            Val::TyCon(id, args) if io(*id) == want => match args.last().map(|a| self.force(a)) {
                Some(Val::Neutral(Head::Var(x), sp)) if sp.is_empty() => Some(x),
                _ => None,
            },
            _ => None,
        };
        matches!((last(&dom, l), last(&res, b)), (Some(x), Some(y)) if x == y)
    }

    /// A monad, a type constructor of one parameter, as written: `Result
    /// String`, not `\x -> Result String x`.
    fn show_monad(&mut self, cx: &Cx, m: &Val) -> Text {
        let v = Val::var(cx.lvl());
        if let Val::TyCon(id, args) = self.force(&crate::core::app(&self.g, m.clone(), v.clone(), Icit::Expl)) {
            let is_v = |x: &Val| matches!(x, Val::Neutral(Head::Var(l), sp) if *l == cx.lvl() && sp.is_empty());
            if let Some((last, init)) = args.split_last() {
                let mentions = |x: &Val| {
                    let mut fv = std::collections::BTreeSet::new();
                    crate::core::free_vars(&quote(&self.g, cx.lvl() + 1, x), 0, &mut fv);
                    fv.contains(&0)
                };
                if is_v(&self.force(last)) && !init.iter().any(mentions) {
                    return self.show_val(cx, &Val::TyCon(id, init.to_vec().into()));
                }
            }
        }
        self.show_val(cx, m)
    }


    // ── concurrency forms (§8.5–8.6) ────────────────────────────────────────

    fn check_sched(&mut self, cx: &mut Cx, s: &Ident) -> Tm {
        let sched = self.ty_val(self.g.well_known.sched, vec![]);
        let e = mk(ExprKind::Var(s.name.clone()), s.span);
        self.check(cx, &e, &sched, false)
    }

    fn elab_when(&mut self, cx: &mut Cx, w: &ast::When) -> Tm {
        let saved = self.tail_owes.take();
        let saved_result = std::mem::replace(&mut self.fn_result, false);
        let saved_lam = self.lam_body.take();
        let t = self.elab_when_inner(cx, w);
        self.lam_body = saved_lam;
        self.tail_owes = saved;
        self.fn_result = saved_result;
        t
    }

    fn elab_when_inner(&mut self, cx: &mut Cx, w: &ast::When) -> Tm {
        let st = self.check_sched(cx, &w.sched);
        let mut cowns = Vec::new();
        let mut tys = Vec::new();
        for (_, c) in &w.binds {
            let inner = self.fresh_meta_val(cx);
            let cown = self.ty_val(self.g.well_known.cown, vec![inner.clone()]);
            cowns.push(self.check(cx, c, &cown, false));
            tys.push(inner);
        }
        self.oblige_distinct_cowns(cx, w, &cowns, &tys);
        for ((_, c), ty) in w.binds.iter().zip(&tys) {
            self.note_cown(cx, quote(&self.g, cx.lvl(), ty), None, false, c.span);
        }
        let start = cx.lvl();
        // The contents' refinements (a cown invariant, §8.5): facts on entry;
        // the body is an action giving contents of the cowns' types, so
        // what it hands back meets them.
        for ((n, _), ty) in w.binds.iter().zip(&tys) {
            let l = cx.bind(&n.name, ty.clone(), Mult::Many);
            self.bound_at(cx, l, n.span);
            if let Some(inv) = self.cown_inv(cx, ty, None) {
                for (p, args) in &inv.preds {
                    let mut env = args.clone();
                    env.push(Val::var(l));
                    let f = self.fact_pred(p, env);
                    cx.assume(f);
                }
            }
        }
        // The body's type is in the outer context; shift by evaluating in the extended one.
        let contents = crate::core::tuple_ty(&self.g, tys.clone());
        let expected = self.ty_val(self.g.well_known.io, vec![contents]);
        let body = self.check_block(cx, &w.body, &expected, true);
        self.tail_owes = None;
        cx.truncate(start);
        let mut lam = body;
        for (n, _) in w.binds.iter().rev() {
            lam = Tm::Lam(Rc::from(n.name.as_str()), Mult::Many, Icit::Expl, Rc::new(lam));
        }
        // The cowns, a tuple of them for more than one.
        let cown_tys = tys.iter().map(|t| Tm::TyConApp(self.g.well_known.cown.expect("Cown"), vec![quote(&self.g, start, t)])).collect();
        let cowns = crate::core::tuple_tm(&self.g, cown_tys, cowns);
        Tm::PrimApp(Prim::When, vec![st, cowns, lam], crate::core::Pos::NONE)
    }
}

fn pvar(n: &str, span: Span) -> ast::Pattern {
    ast::Pattern { kind: ast::PatKind::Var(n.to_string()), span }
}

/// Does `t`, a term over `total` binders (de Bruijn indices), mention a
/// binder at level `from` or later? `depth` counts binders inside `t`.
fn mentions_level_from(t: &Tm, total: usize, from: usize, depth: usize) -> bool {
    match t {
        Tm::Var(i) => *i >= depth && total + depth - 1 - i >= from,
        _ => t.any_sub(|x, n| mentions_level_from(x, total, from, depth + n)),
    }
}

/// The first `forall` in `e` that isn't positive (under `and`, `or`, after
/// `implies`, or in another `forall`'s conclusion), if any (#632).
pub fn negative_forall(e: &Expr, positive: bool) -> Option<Span> {
    match &e.kind {
        ExprKind::Forall(_, cs) => {
            if !positive {
                return Some(e.span);
            }
            cs.iter().find_map(|c| match c {
                Constraint::Pred(p) | Constraint::Named(_, p) => negative_forall(p, true),
                Constraint::Typed { ty, .. } => negative_forall(ty, false),
            })
        }
        ExprKind::Binary(Op::And | Op::Or, a, b) => negative_forall(a, positive).or_else(|| negative_forall(b, positive)),
        ExprKind::Binary(Op::Implies, a, b) => negative_forall(a, false).or_else(|| negative_forall(b, positive)),
        ExprKind::Var(_) | ExprKind::Con(_) | ExprKind::Lit(_) | ExprKind::Unit => None,
        _ => any_forall(e),
    }
}

/// The first `forall` in `e`.
pub fn any_forall(e: &Expr) -> Option<Span> {
    let mut found = None;
    fn go(e: &Expr, found: &mut Option<Span>) {
        if found.is_some() {
            return;
        }
        match &e.kind {
            ExprKind::Forall(..) => *found = Some(e.span),
            ExprKind::Tuple(xs) | ExprKind::List(xs) | ExprKind::Par(xs) => xs.iter().for_each(|x| go(x, found)),
            ExprKind::App(a, b) | ExprKind::Binary(_, a, b) | ExprKind::Arrow(_, a, b) | ExprKind::Index(a, b) => {
                go(a, found);
                go(b, found);
            }
            ExprKind::Neg(a) | ExprKind::Own(a) | ExprKind::Field(a, _) | ExprKind::Lambda(_, a) => go(a, found),
            ExprKind::If(a, b, c) => {
                go(a, found);
                go(b, found);
                go(c, found);
            }
            ExprKind::Match(s, arms) => {
                go(s, found);
                arms.iter().for_each(|a| go(&a.body, found));
            }
            ExprKind::Template(t, ps) => {
                go(t, found);
                ps.iter().flat_map(|p| p.exprs()).for_each(|x| go(x, found));
            }
            _ => {}
        }
    }
    go(e, &mut found);
    found
}

/// A value deciding a type parameter together with others (`join_args`):
/// its parameter's type `dom`, the type `own` it was checked against, with
/// its own unknowns for the parameters (`metas`: parameter, own), and the
/// value.
pub struct JoinArg {
    pub span: Span,
    pub dom: Val,
    pub own: Val,
    pub tm: Tm,
    pub metas: Vec<(MetaId, MetaId)>,
}

/// The unknowns `t` mentions.
fn metas_in(t: &Tm, out: &mut Vec<MetaId>) {
    if let Tm::Meta(m) = t {
        if !out.contains(m) {
            out.push(*m);
        }
    }
    t.any_sub(|s, _| {
        metas_in(s, out);
        false
    });
}

/// Does `t` mention a function type?
fn has_pi(t: &Tm) -> bool {
    matches!(t, Tm::Pi(..)) || t.any_sub(|s, _| has_pi(s))
}

/// The first application of the unknown `m` in `t`, with its arguments.
fn meta_app(t: &Tm, m: MetaId) -> Option<Tm> {
    if matches!(t.head(), Tm::Meta(x) if *x == m) {
        return Some(t.clone());
    }
    let mut found = None;
    t.any_sub(|s, _| {
        found = meta_app(s, m);
        found.is_some()
    });
    found
}

/// `t` with the unknown `from` replaced by `to`.
fn rename_meta(t: &Tm, from: MetaId, to: MetaId) -> Tm {
    match t {
        Tm::Meta(x) if *x == from => Tm::Meta(to),
        _ => t.map_sub(|s, _| rename_meta(s, from, to)),
    }
}

impl Elab {
    /// Whether `ty` is a function's whose result is a proof (§7.2), as a
    /// lemma without all its arguments is.
    fn gives_proof(&self, cx: &Cx, ty: &Val) -> bool {
        let mut ty = self.force(ty);
        let mut k = 0;
        while let Val::Pi(_, _, _, _, clo, _) = &ty {
            ty = self.force(&apply_closure(&self.g, clo, Val::var(cx.lvl() + k)));
            k += 1;
        }
        k > 0 && crate::core::is_proof_ty(&self.g, &ty)
    }

    /// The name at the head of an application, if it is one.
    fn local_head(h: &Expr) -> Option<&str> {
        match &h.kind {
            ExprKind::Var(n) => Some(n),
            _ => None,
        }
    }

    /// A value where a proof is wanted (E0201, §7.2): the `help:` says how
    /// to end the proof. `actual`: its type, `None` for a number's.
    fn help_proof(&mut self, cx: &Cx, e: &Expr, expected: &Val, actual: Option<&Val>) {
        if self.proof_goal.is_none() || !crate::core::is_proof_ty(&self.g, expected) {
            return;
        }
        let help = if actual.is_some_and(|a| self.is_ty(a, self.g.well_known.bool_ty)) {
            let written = self.src_marked(cx, e.span, false);
            if written.contains('\n') {
                text!("to prove it, and then the goal from it, write `have` before it")
            } else {
                text!("to prove it, and then the goal from it, write `have {written}`")
            }
        } else if !matches!(e.kind, ExprKind::Lambda(..)) && actual.is_some_and(|a| self.gives_proof(cx, a)) {
            text!("a lemma is a proof once it has all its arguments")
        } else {
            text!("end the proof with `auto`, which proves the goal from the facts in scope")
        };
        let cur = self.cur.clone();
        if let Some((_, d)) = self.diags.iter_mut().rev().find(|(m, d)| *m == cur && d.code == "E0201" && d.span == e.span) {
            d.help.get_or_insert(help);
        }
    }

    /// A `String` where `Bytes` is wanted (E0201): the `help:` says how to
    /// get its bytes, a literal written as bytes (`b"…"`), any other
    /// string by `string.bytes`.
    fn help_string_as_bytes(&mut self, cx: &Cx, e: &Expr, expected: &Val, actual: &Val) {
        let Val::TyCon(s, _) = self.force(actual) else { return };
        if Some(s) != self.g.well_known.string || !self.same_type_forced(&self.bytes(), expected) {
            return;
        }
        let help = match &e.kind {
            ExprKind::Lit(ast::Lit::Str(_)) => text!("write it as bytes: `b{}`", self.src_marked(cx, e.span, false)),
            _ => {
                let text = self.src_marked(cx, e.span, false);
                let arg = if text.contains(' ') && !(text.starts_with('(') && text.ends_with(')')) { text!("({text})") } else { text };
                let quals = self.modules.get(&*self.cur).map(|m| m.qualifiers.clone()).unwrap_or_default();
                let q = quals.iter().filter(|(_, to)| to.as_str() == "std.string").map(|(q, _)| q).min_by_key(|q| (q.len(), (*q).clone()));
                match q {
                    Some(q) => text!("`{}.bytes {arg}` gives its bytes", module_named(q)),
                    None => text!("`string.bytes {arg}` gives its bytes, with `import std.string`"),
                }
            }
        };
        let cur = self.cur.clone();
        if let Some((_, d)) = self.diags.iter_mut().rev().find(|(m, d)| *m == cur && d.code == "E0201" && d.span == e.span) {
            if d.help.is_none() {
                d.help = Some(help);
            }
        }
    }
}

/// `t`, after `have`s that state `stated` (`Prim::Have`).
fn stating(stated: Vec<Tm>, t: Tm) -> Tm {
    stated.into_iter().rev().fold(t, |t, s| Tm::PrimApp(Prim::Have, vec![s, t], crate::core::Pos::NONE))
}

/// A `forall` anywhere in a conclusion (#912): `fill_forall` finds those in
/// its positive places.
fn has_forall(t: &Tm) -> bool {
    matches!(t, Tm::PrimApp(Prim::Forall(_), _, _)) || t.any_sub(|x, _| has_forall(x))
}
