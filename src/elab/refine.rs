//! Refinements inside types (#554, #576, #575, #580, #579, #578, #583, §7.1, §7.5).
//!
//! A refinement alias (`type Small = n~Nat, n < 10`) is the same type as its
//! base for unification, so on its own `List Nat` would pass for
//! `List Small`. An inline refinement (`(n~Nat, n < 10)`) and a refined
//! function type (`(x~Int -> y~Int, x >= 5, y >= 0)`) are anonymous aliases
//! (`elab_refine`). The rules that keep them meaningful:
//!
//! - A value checked against a refinement alias gets the alias's predicates
//!   as obligations (`refined_obligation`), unless the call or constructor
//!   it is an argument of already checks them (a parameter or field whose
//!   declared type is the alias).
//! - After unification, the expected and found types are compared by
//!   variance (`refined_mismatch`): the one's refinement must imply the
//!   other's, an obligation for any value (#575, #579), so one may be
//!   forgotten (`List Small` as `List Nat`), and gained only where every
//!   value of the type has it.
//! - A function with a specification, used as a value or partially applied,
//!   gets a refined function type (`refined_fn_type`, #579, #578).

use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Variance {
    Co,
    Contra,
    Inv,
}

impl Variance {
    pub fn then(self, inner: Variance) -> Variance {
        match (self, inner) {
            (Variance::Inv, _) | (_, Variance::Inv) => Variance::Inv,
            (Variance::Co, v) => v,
            (Variance::Contra, Variance::Co) => Variance::Contra,
            (Variance::Contra, Variance::Contra) => Variance::Co,
        }
    }
}

/// Where a refinement would be gained: the alias expected, the type found
/// in its place, and whether the position is invariant (a cown's contents).
pub struct Gained {
    pub expected: Val,
    pub found: Val,
    pub variance: Variance,
    /// The context `expected` and `found` live in: inside a function
    /// type's result, its parameter is bound (`sr~Option s, shorter sr ys`
    /// mentions `ys`), so they are shown there, not at the comparison's.
    pub cx: Cx,
}

/// Where a comparison of refinements was asked for, for its obligations.
pub struct Walk {
    span: Span,
    value: Text,
    callee: Option<Text>,
    /// What its obligations are for, if not a weakened refinement.
    kind: Option<ObKind>,
    /// The whole expected type, for a weakened refinement's help.
    expected: Option<Val>,
    /// How many obligations there were before it.
    from: usize,
}

/// A pair of types `gain` compares, and where: the variance and what made
/// it so, whether in a function's result, and whether at the top.
struct Pair {
    exp: Val,
    found: Val,
    pol: Variance,
    via: Via,
    in_result: bool,
    top: bool,
    /// Of a type constructor's argument, its parameter's kind (or type).
    kind: Option<Val>,
}

/// A refinement whose type wasn't known where a value was checked against
/// it (`Elab::refinement_waits`), compared once it is.
#[derive(Clone)]
pub struct LateRefinement {
    pub cx: Cx,
    pub expected: Val,
    pub found: Option<Val>,
    pub span: Span,
    pub check: LateCheck,
    pub arg_of: Option<Text>,
    pub givens: Vec<super::tyeq::Given>,
    pub owner: Option<DefId>,
}

#[derive(Clone)]
pub enum LateCheck {
    /// What the type asks of its values at its top (`Elab::check_top`).
    Top { own: Option<Val>, tm: Tm },
    /// The refinements inside it (`Elab::refined_mismatch`).
    Parts,
    /// A value found for a parameter, against the parameter's type
    /// (`Elab::check_inferred`).
    Inferred { v: Val, asked: Box<super::inferred::Asked> },
}

/// `gain`'s work, done last pushed first: a pair to compare, or a function's
/// parameter to bind for its result and to unbind after.
enum Step {
    Compare(Box<Pair>),
    Bind(String, Val),
    Pop,
}

#[derive(Clone)]
pub enum Via {
    Nothing,
    Fn,
    /// A type constructor's parameter: the type, the parameter's index.
    Ty(TyId, usize),
    /// An argument of a type whose variance nothing declares (`m` in
    /// `m Int`): its head, unapplied.
    Applied(Val),
}

impl Elab {
    /// `v` as a refinement alias applied to its arguments (metas solved,
    /// nothing unfolded).
    pub fn refined_alias(&self, v: &Val) -> Option<(DefId, Vec<Val>)> {
        match force_meta(&self.g, v.clone()) {
            Val::Neutral(Head::Def(d), sp) if self.alias_preds.contains_key(&d) => {
                let mut args = Vec::new();
                for e in sp.iter() {
                    match e {
                        Elim::App(a, _) => args.push(a.clone()),
                        _ => return None,
                    }
                }
                Some((d, args))
            }
            _ => None,
        }
    }

    /// The refinement a value checked against type `v` at `cx` must satisfy:
    /// `v`'s own, or that of the type it computes to, a class's type at a
    /// known instance (`Seq.Elem (List Small)`), one a function gives
    /// (`pick False`, or `pick b` where `b` is known), an alias of either.
    pub fn refinement_at(&self, cx: &Cx, v: &Val) -> Option<(DefId, Vec<Val>)> {
        self.refined_alias(&self.computed_at(cx, v))
    }

    /// `v` itself if it is a refinement alias, else what it computes to at
    /// `cx`: the refinement alias it is, if it is one (`refinement_at`).
    pub(super) fn computed_at(&self, cx: &Cx, v: &Val) -> Val {
        match self.refined_alias(v) {
            Some(_) => v.clone(),
            None => {
                let p = self.peel(v);
                // A type constructor's, a function's or a type parameter:
                // computed already.
                let done = match &p {
                    Val::TyCon(..) | Val::Pi(..) => true,
                    Val::Neutral(Head::Var(_), sp) => sp.is_empty(),
                    _ => self.refined_alias(&p).is_some(),
                };
                if done {
                    return p;
                }
                self.known_type(cx, v).map_or(p, |k| self.peel(&k))
            }
        }
    }

    /// Does `v` hold, at any depth a refinement is compared at, a type read
    /// from something not known yet: a class's type at a dictionary not
    /// found (`Seq.Elem ?s`) or not elaborated, or a type a function gives
    /// for an unknown (`pick ?b`)? Which refinement is there is then not
    /// known either, so it can't be compared yet.
    pub fn refinement_waits(&self, v: &Val, lvl: usize) -> bool {
        let mut work = vec![(v.clone(), lvl)];
        while let Some((v, lvl)) = work.pop() {
            let p = self.peel(&v);
            if self.dict_unsettled(&p) {
                return true;
            }
            match self.base(&p) {
                Val::Neutral(Head::Meta(_), sp) if sp.iter().any(|e| matches!(e, Elim::Field(..) | Elim::Case(..))) => return true,
                Val::TyCon(_, args) => work.extend(args.iter().map(|a| (a.clone(), lvl))),
                Val::Pi(_, _, _, a, c, _) => {
                    work.push((apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1));
                    work.push(((*a).clone(), lvl));
                }
                Val::Lam(_, _, _, c) => work.push((apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1)),
                b => {
                    if let Some((_, args)) = self.applied_args(&b) {
                        work.extend(args.into_iter().map(|a| (a, lvl)));
                    }
                }
            }
        }
        false
    }

    /// `refinement_waits` for either of two types compared, after finding
    /// the dictionaries the types known so far choose.
    pub(super) fn still_waits(&mut self, lvl: usize, a: &Val, b: Option<&Val>) -> bool {
        let waits = |e: &Self| e.refinement_waits(a, lvl) || b.is_some_and(|b| e.refinement_waits(b, lvl));
        if !waits(self) {
            return false;
        }
        if !self.inst_reqs.is_empty() {
            self.solve_instances(false);
            self.retry_waiting(false);
        }
        waits(self)
    }

    /// `tm`, of type `found` if that was inferred, checked against
    /// `expected` at `span`: what `expected` asks of its values at its top,
    /// a class's type with a base type (#360) or a refinement (#554), which
    /// a value whose own type has it (`own`) satisfies already. Its parts
    /// are `refined_mismatch`'s. A type not known yet is asked once it is.
    pub fn check_top(&mut self, cx: &Cx, expected: &Val, found: Option<&Val>, own: Option<&Val>, tm: &Tm, span: Span) {
        // At its top only: what is inside it is `refined_mismatch`'s.
        if self.waits_at_top(expected) && self.still_waits(cx.lvl(), expected, None) && self.waits_at_top(expected) {
            let check = LateCheck::Top { own: own.cloned(), tm: tm.clone() };
            self.check_late(cx, expected, found, span, check);
            return;
        }
        self.check_based(cx, expected, found, span);
        if matches!(force(&self.g, expected.clone()), Val::Pi(..)) {
            let v = self.eval(cx, tm);
            self.want_marks(cx, &v, expected, span, None);
        }
        if let Some((d, args)) = self.refinement_at(cx, expected) {
            let already = own.is_some_and(|ty| self.gives_refinement(cx, ty, expected));
            if !already && crate::core::is_proof_ty(&self.g, expected) {
                self.proof_passes(cx, own, d, args, span);
            } else if !already {
                let v = self.eval(cx, tm);
                self.refined_obligation(cx, d, args, v, span);
            }
        }
    }

    /// Is `v` itself, not a part of it, a type not known yet
    /// (`refinement_waits`)?
    pub(super) fn waits_at_top(&self, v: &Val) -> bool {
        let p = self.peel(v);
        self.dict_unsettled(&p) || matches!(self.base(&p), Val::Neutral(Head::Meta(_), sp) if sp.iter().any(|e| matches!(e, Elim::Field(..) | Elim::Case(..))))
    }

    /// Is the refinement type `ty` is at `cx` the one `expected` is?
    pub fn gives_refinement(&self, cx: &Cx, ty: &Val, expected: &Val) -> bool {
        self.same_refinement(cx.lvl(), &self.computed_at(cx, ty), &self.computed_at(cx, expected))
    }

    pub(super) fn check_late(&mut self, cx: &Cx, expected: &Val, found: Option<&Val>, span: Span, check: LateCheck) {
        self.late_refinements.push(LateRefinement {
            cx: cx.clone(),
            expected: expected.clone(),
            found: found.cloned(),
            span,
            check,
            arg_of: self.arg_of.clone(),
            givens: self.givens.clone(),
            owner: self.cur_fn,
        });
    }

    /// The refinements that waited for a type (`refinement_waits`), those
    /// whose types are known now: compared as they would have been where
    /// they are.
    pub fn retry_refinements(&mut self) {
        for r in std::mem::take(&mut self.late_refinements) {
            let l = r.cx.lvl();
            let givens = std::mem::replace(&mut self.givens, r.givens.clone());
            let waits = match &r.check {
                LateCheck::Top { .. } => self.waits_at_top(&r.expected),
                LateCheck::Inferred { v, .. } => has_meta(&crate::core::zonk_metas(&self.g, l, &quote(&self.g, l, v))),
                LateCheck::Parts => [Some(&r.expected), r.found.as_ref()].into_iter().flatten().any(|t| self.refinement_waits(t, l)),
            };
            if waits {
                self.givens = givens;
                self.late_refinements.push(r);
                continue;
            }
            let owner = std::mem::replace(&mut self.cur_fn, r.owner);
            let arg_of = std::mem::replace(&mut self.arg_of, r.arg_of.clone());
            // Two types that turned out to differ: E0201, reported where
            // the comparison waited (`retry_waiting`).
            let fits = r.found.as_ref().is_none_or(|f| self.unifies(&r.cx, &r.expected, f));
            if fits {
                match &r.check {
                    LateCheck::Top { own, tm } => self.check_top(&r.cx, &r.expected, r.found.as_ref(), own.as_ref(), tm, r.span),
                    LateCheck::Inferred { v, asked } => {
                        let has = r.found.clone().unwrap_or(Val::Error);
                        self.check_inferred(&r.cx, v, &has, &r.expected, asked);
                    }
                    LateCheck::Parts => {
                        let found = r.found.clone().unwrap_or(Val::Error);
                        if let Some(g) = self.refined_mismatch(&r.cx, &r.expected, &found, r.span) {
                            self.report_gained(&r.cx, &r.expected, &found, &g, r.span, "this expression");
                        }
                    }
                }
            }
            self.arg_of = arg_of;
            self.cur_fn = owner;
            self.givens = givens;
        }
    }

    /// Whether `a` and `b` are one type, their refinements aside, with the
    /// type equations and the values known at `cx`.
    fn unifies(&self, cx: &Cx, a: &Val, b: &Val) -> bool {
        let l = cx.lvl();
        let same = |a: &Val, b: &Val| unify(&self.g, l, a, b).is_ok();
        let known = |v: &Val| self.known_type(cx, v).unwrap_or_else(|| v.clone());
        same(a, b) || !self.givens.is_empty() && same(&self.rep_deep(l, a), &self.rep_deep(l, b)) || !cx.known_as.is_empty() && same(&known(a), &known(b))
    }

    /// `v` as a type applied to arguments at a head that isn't a known
    /// type: a type constructor parameter (`m` in `m Int`, §9.8), one a
    /// record holds (`b.f` in `b.f Int`), one an `if` or a `match` gives,
    /// an unsolved meta, or a definition that isn't unfolded. The head
    /// (without the arguments) and the arguments, whose variance is what
    /// the head's kind says (`head_variances`, §7.5); `None` for anything
    /// else, a refinement alias included.
    pub fn applied_args(&self, v: &Val) -> Option<(Val, Vec<Val>)> {
        let Val::Neutral(h, sp) = v else { return None };
        let n = sp.iter().rposition(|e| !matches!(e, Elim::App(..))).map_or(0, |k| k + 1);
        if n == sp.len() || matches!(h, Head::Def(d) if self.alias_preds.contains_key(d)) {
            return None;
        }
        let args = sp[n..].iter().filter_map(|e| if let Elim::App(a, _) = e { Some(a.clone()) } else { None }).collect();
        Some((Val::Neutral(h.clone(), Rc::new(sp[..n].to_vec())), args))
    }

    /// `x` and `y`, one of them a type constructor written as a function
    /// (as one partly applied is: `Pair Int`), each applied to `any`, a
    /// type that may be any: what holds a type constructor's values holds
    /// it applied to some type, so two compare as they do there (§7.5).
    pub fn applied_to_any(&self, x: &Val, y: &Val, any: Val) -> Option<(Val, Val)> {
        let ((Val::Lam(_, _, i, _), _) | (_, Val::Lam(_, _, i, _))) = (x, y) else { return None };
        let of = |c: &Val| crate::core::app(&self.g, c.clone(), any.clone(), *i);
        Some((of(x), of(y)))
    }

    /// `e` and `f` as one head (`applied_args`) applied to as many
    /// arguments: the head and the arguments' pairs.
    pub fn applied_pairs(&self, e: &Val, f: &Val) -> Option<(Val, Vec<(Val, Val)>)> {
        let ((h1, a1), (h2, a2)) = (self.applied_args(e)?, self.applied_args(f)?);
        // A level above every local's: the heads are compared, not shown.
        let read = |h: &Val| quote(&self.g, usize::MAX / 2, h);
        let same = self.same_type(&h1, &h2) || crate::core::tm_eq(&read(&h1), &read(&h2));
        (same && a1.len() == a2.len()).then(|| (h1, a1.into_iter().zip(a2).collect()))
    }

    /// Is `v` a class's type with a base type at a dictionary that is a
    /// variable (`Encoding.Unit s` in generic code, #360)? A subtype of its
    /// base whose values no other type's are known to be.
    pub fn based_class_type(&self, v: &Val) -> bool {
        crate::core::class_type_base(&self.g, v).is_some()
    }

    /// A value of type `found` (unknown: `None`) checked against `expected`
    /// at its top: if that is a class's type with a base type (#360), the
    /// value must already be of it (E0201), as no other type's values are
    /// known to be its values.
    pub fn check_based(&mut self, cx: &Cx, expected: &Val, found: Option<&Val>, span: Span) {
        let Some(base) = crate::core::class_type_base(&self.g, expected) else { return };
        if found.is_some_and(|f| self.same_based(expected, f) || self.class_type_pending(f)) {
            return;
        }
        let e = self.show_written(cx, expected);
        let b = self.show_val(cx, &base);
        let f = found.map(|f| self.show_written(cx, f)).unwrap_or_else(|| b.clone());
        self.err(
            Diagnostic::error("E0201", text!("type mismatch: expected `{e}`, found `{f}`"), span)
                .with_label(text!("this has type `{f}`"))
                .with_note(text!("`{e}` is a type of its own: its values are `{b}`s, but `{f}`s aren't known to be its values"))
                .with_help(text!("use a value of `{e}`, such as one the class's functions give")),
        );
    }

    /// Is `a` the refinement `b` is: the same refinement alias at the same
    /// arguments? Its predicates are then the same, with the arguments put
    /// in; at others they are not (`Above 0` is not `Above 10`).
    pub fn same_refinement(&self, lvl: usize, a: &Val, b: &Val) -> bool {
        match (self.refined_alias(a), self.refined_alias(b)) {
            (Some((d1, a1)), Some((d2, a2))) => d1 == d2 && a1.len() == a2.len() && a1.iter().zip(&a2).all(|(x, y)| unify(&self.g, lvl, x, y).is_ok()),
            _ => false,
        }
    }

    /// Is `v` a class's type at a dictionary not found yet? Compared with
    /// others once it is (`retry_waiting`).
    pub fn class_type_pending(&self, v: &Val) -> bool {
        let v = self.force(v);
        matches!(v, Val::Neutral(Head::Meta(_), _)) && self.g.reads_type_field(&v)
    }

    /// The same class's type with a base type (#360), at the same dictionary.
    pub fn same_based(&self, a: &Val, b: &Val) -> bool {
        (self.based_class_type(a) || self.based_class_type(b)) && self.same_type(&self.force(a), &self.force(b))
    }

    /// What a value of refinement alias `alias` applied to `args` satisfies
    /// (§7.1): its predicates and those of the type it refines, transitively
    /// (`U8`'s are `Nat`'s `n >= 0` and its own `n < 256`), the base's first,
    /// as later ones may rely on them. A base that is one of the alias's
    /// arguments (`a` of `(x~a, contains xs x)`) is followed too, at the
    /// argument given. The aliases are shown with their arguments where
    /// `cx` is given, by name alone otherwise.
    pub fn alias_chain(&self, cx: Option<&Cx>, alias: DefId, args: Vec<Val>) -> Vec<ChainPred> {
        let mut links = Vec::new();
        let sp = args.iter().map(|a| Elim::App(a.clone(), Icit::Expl)).collect();
        let mut v = Val::Neutral(Head::Def(alias), Rc::new(sp));
        // An alias's cycles are errors (#557), so the chain ends; the bound
        // only guards against one already reported.
        for _ in 0..64 {
            if let Some(link) = self.refined_alias(&v) {
                links.push(link);
            }
            match unfold(&self.g, &v) {
                Some(u) => v = force_meta(&self.g, u),
                None => break,
            }
        }
        let shown: Vec<Text> = links.iter().map(|(d, args)| self.show_link(cx, *d, args)).collect();
        let mut out = Vec::new();
        for (k, (d, args)) in links.into_iter().enumerate().rev() {
            let names: Rc<[Text]> = shown[..=k].iter().rev().cloned().collect();
            for p in self.alias_preds.get(&d).into_iter().flatten() {
                let path = Chain { names: names.clone(), at: Some((d, p.span)) };
                out.push(ChainPred { alias: d, pred: p.clone(), args: args.clone(), path });
            }
        }
        out
    }

    /// A refinement alias applied to arguments, as written (`Bounded 0 10`,
    /// `(x~Nat, contains xs x)`).
    fn show_link(&self, cx: Option<&Cx>, d: DefId, args: &[Val]) -> Text {
        // An anonymous alias is shown by its text, the type as written.
        let anon = is_anon_alias(&self.g, d);
        let Some(cx) = cx.filter(|_| !args.is_empty()) else { return if anon { self.anon_text(d) } else { self.named_def(d) } };
        if anon {
            return self.show_anon(cx, d, args);
        }
        std::iter::once(self.named_def(d)).chain(args.iter().map(|a| self.shown_operand(cx, a))).collect::<Vec<_>>().joined(" ")
    }

    /// Is `v` a refinement alias written directly (not reached through a meta)?
    pub fn is_direct_alias(&self, v: &Val) -> bool {
        matches!(v, Val::Neutral(Head::Def(d), _) if self.alias_preds.contains_key(d))
    }

    /// Does `v` mention a refinement alias anywhere a value could be checked
    /// against it? Every part is looked at, however deep: a worklist, not
    /// recursion.
    pub fn has_refined(&self, cx: &Cx, v: &Val) -> bool {
        let mut work = vec![(v.clone(), cx.lvl())];
        while let Some((v, lvl)) = work.pop() {
            if self.refined_alias(&v).is_some() {
                return true;
            }
            match self.peel(&v) {
                Val::TyCon(_, args) => work.extend(args.iter().rev().map(|a| (a.clone(), lvl))),
                Val::Pi(_, _, _, a, c, _) => {
                    work.push((apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1));
                    work.push(((*a).clone(), lvl));
                }
                Val::Lam(_, _, _, c) => work.push((apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1)),
                p => {
                    if let Some((_, args)) = self.applied_args(&p) {
                        work.extend(args.into_iter().rev().map(|a| (a, lvl)));
                    }
                }
            }
        }
        false
    }

    /// Solve metas and unfold plain (unrefined) aliases, keeping refinement
    /// aliases. However many aliases there are: one can't recurse (a cycle
    /// is an error) and a function unfolds only while fuel lasts, so this
    /// ends, and stopping sooner would lose a refinement behind them. A type
    /// equal to another by the equations in scope (§9.3) is seen as its
    /// representative, whose refinement its values have.
    pub(super) fn peel(&self, v: &Val) -> Val {
        self.peel_by(v, true)
    }

    /// `peel`, without the type equations in scope.
    pub(super) fn peel_aliases(&self, v: &Val) -> Val {
        self.peel_by(v, false)
    }

    fn peel_by(&self, v: &Val, givens: bool) -> Val {
        let mut v = force_meta(&self.g, v.clone());
        // Steps of its own, as reading a class's type takes: which
        // refinement a type has never depends on how much of the
        // declaration's fuel was spent before it.
        let saved = self.g.fuel.replace(crate::core::DEFAULT_FUEL);
        while self.refined_alias(&v).is_none() {
            if let Some(r) = givens.then(|| self.rep_of(&v)).flatten() {
                v = force_meta(&self.g, r);
                continue;
            }
            if self.based_class_type(&v) {
                break;
            }
            match unfold(&self.g, &v) {
                Some(u) => v = force_meta(&self.g, u),
                None => break,
            }
        }
        self.g.fuel.set(saved);
        v
    }

    /// A refinement alias's base, with all aliases unfolded at the head.
    pub(super) fn base(&self, v: &Val) -> Val {
        self.force(v)
    }

    /// The variance of each parameter of a type constructor: from its
    /// marks for an abstract type (#511), otherwise covariant where the
    /// parameter is strictly positive, contravariant where it occurs only
    /// negatively, and invariant elsewhere.
    /// A parameter a constructor's type equation mentions is invariant
    /// whatever its polarity (SPEC §7.5): the value fixes it, as `t == Nat`
    /// builds only an `F Nat`.
    pub fn variance(&self, t: TyId) -> Vec<Variance> {
        // An action that holds a resource (`own (Io a)`) is an `Io a` in
        // every other way.
        let t = match self.g.well_known.io {
            Some(io) if self.g.same_action(t, io) => io,
            _ => t,
        };
        let ti = &self.g.tys[t.0 as usize];
        (0..ti.params.len())
            .map(|j| {
                // A dictionary about it is its instance's: what that gives
                // may be anything of it.
                if ti.fixed.get(j).copied().unwrap_or(false) || self.reads_dict_about(t, j) {
                    Variance::Inv
                } else if ti.positive.get(j).copied().unwrap_or(false) {
                    Variance::Co
                } else if ti.negative.get(j).copied().unwrap_or(false) {
                    Variance::Contra
                } else {
                    Variance::Inv
                }
            })
            .collect()
    }

    /// Does `ty` mention the unknown `m` in an invariant position: as an
    /// argument of a type constructor whose parameter there is invariant,
    /// at any depth (`List (Cell a)` holds `a` invariantly where `Cell`'s
    /// parameter is), or both co- and contravariantly?
    pub fn holds_invariantly(&self, cx: &Cx, ty: &Val, m: MetaId) -> bool {
        let mut seen = (false, false);
        let mut work = vec![(ty.clone(), Variance::Co)];
        while let Some((v, pol)) = work.pop() {
            match self.base(&force_meta(&self.g, v)) {
                Val::Neutral(Head::Meta(x), _) if x == m => match pol {
                    Variance::Inv => return true,
                    Variance::Co => seen.0 = true,
                    Variance::Contra => seen.1 = true,
                },
                Val::TyCon(t, args) => {
                    let vs = self.variance(t);
                    for (k, a) in args.iter().enumerate() {
                        work.push((a.clone(), pol.then(vs.get(k).copied().unwrap_or(Variance::Inv))));
                    }
                }
                // One applied to a type that may be any (§7.5).
                Val::Lam(_, _, _, c) => work.push((apply_closure(&self.g, &c, Val::var(cx.lvl())), pol)),
                v => {
                    if let Some((head, args)) = self.applied_args(&v) {
                        let vs = self.head_variances(cx, &head, args.len());
                        work.extend(args.into_iter().zip(vs).map(|(a, v)| (a, pol.then(v))));
                    }
                }
            }
        }
        seen.0 && seen.1
    }

    /// Compare an expected and a found type that unify (#554, #575, #579).
    /// Where both have a refinement in the same place, the found one must
    /// imply the expected one (flipped in a contravariant place): an
    /// obligation for any value, whether or not the one that must imply
    /// has one: `List Int` is a `List (n~Int, n >= 0 or n < 0)`. The first
    /// place that would have to be a class's type of its own is returned
    /// (E0262). Types with one whose class's instance isn't known yet are
    /// compared once it is (`check_late`).
    pub fn refined_mismatch(&mut self, cx: &Cx, expected: &Val, found: &Val, span: Span) -> Option<Gained> {
        // The same type on both sides gains nothing; most types have no
        // refinement inside them. Either way: nothing to walk, and no need
        // to copy the context (most of the time this took).
        if self.same_type(expected, found) {
            return None;
        }
        if self.still_waits(cx.lvl(), expected, Some(found)) {
            self.check_late(cx, expected, Some(found), span, LateCheck::Parts);
            return None;
        }
        // As computed with the values known here (§5.2), as they were found
        // to be one type.
        let (e, f) = (self.known_type(cx, expected), self.known_type(cx, found));
        let (expected, found) = (e.as_ref().unwrap_or(expected), f.as_ref().unwrap_or(found));
        if !self.refined_inside(expected, cx.lvl()) && !self.refined_inside(found, cx.lvl()) {
            return None;
        }
        let mut cx2 = cx.clone();
        let text = self.src_marked(cx, span, false);
        let value = match text.strip_prefix('(').and_then(|t| t.strip_suffix(')')) {
            Some(inner) if !inner.contains(['(', ')']) => text.part(1..text.len() - 1),
            _ => text,
        };
        let w = Walk { span, value, callee: self.arg_of.clone(), kind: None, expected: Some(expected.clone()), from: self.obligations.len() };
        self.gain(&mut cx2, expected, found, true, &w)
    }

    /// Whether every `found` is an `expected`, two types that unify, as
    /// `refined_mismatch` compares them: true with an obligation of `kind`
    /// at `span` for each refinement to imply, false where one would be
    /// gained.
    pub fn refined_implies(&mut self, cx: &Cx, expected: &Val, found: &Val, span: Span, kind: ObKind) -> bool {
        if self.same_type(expected, found) {
            return true;
        }
        if unify(&self.g, cx.lvl(), expected, found).is_err() {
            return false;
        }
        let mut cx2 = cx.clone();
        let w = Walk { span, value: Text::new(), callee: None, kind: Some(kind), expected: None, from: self.obligations.len() };
        // Not as the top: a refinement at the top is compared too.
        self.gain(&mut cx2, expected, found, false, &w).is_none()
    }

    /// Whether `a` and `b`, two types that unify, are one type (SPEC §9.3):
    /// true with an obligation of `kind` at `span` for each refinement of
    /// either to imply the other's (no refinement: that every value of the
    /// type under it satisfies the other's), as in an invariant position;
    /// false where one is a class's type of its own.
    pub fn refined_both_ways(&mut self, cx: &Cx, a: &Val, b: &Val, span: Span, kind: ObKind) -> bool {
        let mut cx2 = cx.clone();
        let w = Walk { span, value: Text::new(), callee: None, kind: Some(kind), expected: None, from: self.obligations.len() };
        self.gain_from(&mut cx2, a, b, Variance::Inv, false, &w).is_none()
    }

    /// Whether every `found` is an `expected` below their tops (a
    /// refinement at the top is the caller's to compare), as
    /// `refined_implies` compares them: obligations of `kind` at `span`
    /// for each refinement to imply, and the place where one would be
    /// gained, if any.
    pub fn refined_implies_inside(&mut self, cx: &Cx, expected: &Val, found: &Val, span: Span, kind: ObKind) -> Option<Gained> {
        if self.same_type(expected, found) || (!self.refined_inside(expected, cx.lvl()) && !self.refined_inside(found, cx.lvl())) {
            return None;
        }
        let mut cx2 = cx.clone();
        let w = Walk { span, value: Text::new(), callee: None, kind: Some(kind), expected: None, from: self.obligations.len() };
        self.gain(&mut cx2, expected, found, true, &w)
    }

    /// The same type, structurally (without unfolding): false if unsure.
    pub(super) fn same_type(&self, a: &Val, b: &Val) -> bool {
        if matches!(a, Val::Neutral(Head::Meta(_), _)) || matches!(b, Val::Neutral(Head::Meta(_), _)) {
            let (a, b) = (force_meta(&self.g, a.clone()), force_meta(&self.g, b.clone()));
            if matches!(a, Val::Neutral(Head::Meta(_), _)) || matches!(b, Val::Neutral(Head::Meta(_), _)) {
                // An unknown is the same as itself with the same spine: a
                // class's type at a dictionary not found yet (`Seq.Elem s`).
                return match (&a, &b) {
                    (Val::Neutral(h1 @ Head::Meta(_), s1), Val::Neutral(h2 @ Head::Meta(_), s2)) => self.same_neutral(h1, s1, h2, s2),
                    _ => false,
                };
            }
            return self.same_type(&a, &b);
        }
        match (a, b) {
            (Val::TyCon(t1, x1), Val::TyCon(t2, x2)) => t1 == t2 && x1.len() == x2.len() && x1.iter().zip(x2.iter()).all(|(x, y)| self.same_type(x, y)),
            (Val::Univ(u1), Val::Univ(u2)) => u1 == u2,
            // A value a type is given (`Vec 3 a`), or what makes a clause's
            // dictionary (`d.$super#0 ()`).
            (Val::Con(c1, x1), Val::Con(c2, x2)) => c1 == c2 && x1.len() == x2.len() && x1.iter().zip(x2.iter()).all(|(x, y)| self.same_type(x, y)),
            (Val::Lit(l1), Val::Lit(l2)) => l1 == l2,
            (Val::Neutral(h1, s1), Val::Neutral(h2, s2)) => self.same_neutral(h1, s1, h2, s2),
            _ => false,
        }
    }

    /// The same head with the same spine, structurally.
    fn same_neutral(&self, h1: &Head, s1: &[Elim], h2: &Head, s2: &[Elim]) -> bool {
        let heads = match (h1, h2) {
            (Head::Var(x), Head::Var(y)) => x == y,
            (Head::Meta(x), Head::Meta(y)) => x == y,
            (Head::Def(x), Head::Def(y)) => x == y,
            _ => false,
        };
        heads
            && s1.len() == s2.len()
            && s1.iter().zip(s2.iter()).all(|(e1, e2)| match (e1, e2) {
                (Elim::App(x, i), Elim::App(y, j)) => i == j && self.same_type(x, y),
                (Elim::Field(c, i), Elim::Field(d, j)) => c == d && i == j,
                _ => false,
            })
    }

    /// Whether `gain` could find something in `v`: a refinement alias
    /// below the top, as `gain` walks it, however deep.
    pub(super) fn refined_inside(&self, v: &Val, lvl: usize) -> bool {
        let mut work = vec![(v.clone(), lvl, true)];
        while let Some((v, lvl, top)) = work.pop() {
            let p = self.peel(&v);
            if !top && (self.refined_alias(&p).is_some() || self.based_class_type(&p)) {
                return true;
            }
            match self.base(&p) {
                Val::TyCon(_, args) => work.extend(args.iter().rev().map(|a| (a.clone(), lvl, false))),
                Val::Pi(_, _, _, a, c, _) => {
                    work.push((apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1, false));
                    work.push(((*a).clone(), lvl, false));
                }
                Val::Lam(_, _, _, c) => work.push((apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1, false)),
                b => {
                    if let Some((_, args)) = self.applied_args(&b) {
                        work.extend(args.into_iter().rev().map(|a| (a, lvl, false)));
                    }
                }
            }
        }
        false
    }

    /// The first place, left to right, where `found` would gain a
    /// refinement `exp` has, with an obligation for each refinement it must
    /// imply on the way (`weaken_obligation`). With `top`, a refinement of
    /// the whole types is the caller's to compare; without, it is compared
    /// too.
    /// Every part is compared, however deep: an explicit stack, not
    /// recursion, so no depth is ever skipped.
    fn gain(&mut self, cx: &mut Cx, exp: &Val, found: &Val, top: bool, w: &Walk) -> Option<Gained> {
        self.gain_from(cx, exp, found, Variance::Co, top, w)
    }

    /// `gain`, the whole types in a place of variance `pol`.
    fn gain_from(&mut self, cx: &mut Cx, exp: &Val, found: &Val, pol: Variance, top: bool, w: &Walk) -> Option<Gained> {
        let first = Pair { exp: exp.clone(), found: found.clone(), pol, via: Via::Nothing, in_result: false, top, kind: None };
        let mut work = vec![Step::Compare(Box::new(first))];
        while let Some(step) = work.pop() {
            match step {
                Step::Compare(p) => {
                    if let Some(g) = self.gain_at(cx, *p, w, &mut work) {
                        return Some(g);
                    }
                }
                Step::Bind(name, dom) => {
                    cx.bind(&name, dom, Mult::Zero);
                }
                Step::Pop => cx.pop(),
            }
        }
        None
    }

    /// One pair of `gain`'s walk: what it gains here, or its parts pushed
    /// on `work`, last first, to compare next.
    fn gain_at(&mut self, cx: &mut Cx, p: Pair, w: &Walk, work: &mut Vec<Step>) -> Option<Gained> {
        let Pair { exp, found, pol, via, in_result, top, kind } = p;
        let (exp, found) = (&exp, &found);
        // One type by the equations in scope (§9.3), whatever each says.
        if self.equal_here(exp, found) {
            return None;
        }
        let (e, f) = (self.peel(exp), self.peel(found));
        // A class's type with a base type (#360): no other type's values are
        // known to be its values, so it is never gained, not even from a
        // refinement (the instance may give a narrower one).
        if !top && !self.same_based(&e, &f) {
            let pairs: Vec<(&Val, &Val)> = match pol {
                Variance::Co => vec![(&f, &e)],
                Variance::Contra => vec![(&e, &f)],
                Variance::Inv => vec![(&f, &e), (&e, &f)],
            };
            if pairs.iter().any(|(sub, sup)| self.based_class_type(sup) && !self.class_type_pending(sub)) {
                let f = if self.g.reads_type_field(&f) { found.clone() } else { f.clone() };
                let e = if self.g.reads_type_field(&e) { exp.clone() } else { e.clone() };
                return Some(Gained { expected: e, found: f, variance: pol, cx: cx.clone() });
            }
        }
        if !top && (self.refined_alias(&e).is_some() || self.refined_alias(&f).is_some()) && !self.same_refinement(cx.lvl(), &e, &f) {
            let role = if pol == Variance::Contra && matches!(via, Via::Fn) {
                WeakenRole::Param
            } else if pol == Variance::Contra {
                WeakenRole::Taken
            } else if in_result {
                WeakenRole::Result
            } else {
                WeakenRole::Element
            };
            // In an invariant place the two must match: each is compared
            // with the other, and a failure says so, for either of them.
            let exact = match (pol, role, &w.kind, &w.expected) {
                (Variance::Inv, WeakenRole::Element, None, Some(whole)) => {
                    let (found, expected) = (self.show_refined(cx, &f), self.show_refined(cx, &e));
                    let (note, help) = self.exact_reason(cx, &via, &found, &expected, &self.show_val(cx, whole));
                    Some(Box::new(Exact { found, expected, note, help }))
                }
                _ => None,
            };
            // (sub, sup): every `sub` must be a `sup`.
            let pairs: Vec<(&Val, &Val)> = match pol {
                Variance::Co => vec![(&f, &e)],
                Variance::Contra => vec![(&e, &f)],
                Variance::Inv => vec![(&f, &e), (&e, &f)],
            };
            for (sub, sup) in pairs {
                if self.refined_alias(sup).is_none() {
                    continue;
                }
                self.weaken_obligation(cx, sub, sup, role, w, exact.clone());
            }
        }
        let (e, f) = (self.base(&e), self.base(&f));
        let pair = |exp: &Val, found: &Val, pol, via, in_result| Step::Compare(Box::new(Pair { exp: exp.clone(), found: found.clone(), pol, via, in_result, top: false, kind: None }));
        let arg = |exp: &Val, found: &Val, pol, via, in_result, kind| Step::Compare(Box::new(Pair { exp: exp.clone(), found: found.clone(), pol, via, in_result, top: false, kind }));
        match (&e, &f) {
            (Val::TyCon(t1, a1), Val::TyCon(t2, a2)) if t1 == t2 && a1.len() == a2.len() => {
                let vs = self.variance(*t1);
                for (k, (x, y)) in a1.iter().zip(a2.iter()).enumerate().rev() {
                    let v = vs.get(k).copied().unwrap_or(Variance::Inv);
                    let via = if v == Variance::Co { via.clone() } else { Via::Ty(*t1, k) };
                    let env = a1[..k].iter().cloned().collect::<crate::core::Env>();
                    let kind = eval(&self.g, &env, &self.g.tys[t1.0 as usize].params[k].1);
                    work.push(arg(x, y, pol.then(v), via, in_result, Some(kind)));
                }
            }
            (Val::Pi(x1, _, _, a1, c1, _), Val::Pi(x2, _, _, a2, c2, _)) => {
                // The result is compared for arguments the caller may pass:
                // those of the side that must be implied (#579).
                let (x, other, dom) = match pol {
                    Variance::Contra => (x2, x1, a2),
                    _ => (x1, x2, a1),
                };
                // An unnamed parameter (`Nat -> Nat`) takes the other side's
                // name, which its predicates use (`x <= n`); never a default
                // that another of its names may already have.
                let name = [x.as_ref(), other.as_ref()].into_iter().find(|n| *n != "_").map(str::to_string).unwrap_or_else(|| {
                    let taken = cx.names();
                    (0..).map(|k| if k == 0 { "x".to_string() } else { format!("x{k}") }).find(|n| !taken.iter().any(|t| t.as_ref() == n)).unwrap()
                });
                // The parameters first, then the result with the parameter
                // bound: everything pushed after the parameters' pairs is
                // popped (bound and unbound) once they are done, so the
                // context is then as it is now.
                let l = cx.lvl();
                let (b1, b2) = (apply_closure(&self.g, c1, Val::var(l)), apply_closure(&self.g, c2, Val::var(l)));
                work.push(Step::Pop);
                work.push(pair(&b1, &b2, pol, via.clone(), true));
                work.push(Step::Bind(name, (**dom).clone()));
                work.push(pair(a1, a2, pol.then(Variance::Contra), Via::Fn, false));
            }
            // Two type constructors (`applied_to_any`).
            (Val::Lam(x, ..), _) | (_, Val::Lam(x, ..)) if kind.as_ref().is_some_and(|k| self.is_kind(k, cx.lvl())) => {
                let Some(Val::Pi(_, _, _, dom, cod, _)) = kind.map(|k| force(&self.g, k)) else { return None };
                let any = Val::var(cx.lvl());
                let (b1, b2) = self.applied_to_any(&e, &f, any.clone())?;
                work.push(Step::Pop);
                work.push(arg(&b1, &b2, pol, via, in_result, Some(apply_closure(&self.g, &cod, any.clone()))));
                work.push(Step::Bind(x.to_string(), (*dom).clone()));
            }
            _ => {
                if let Some((head, args)) = self.applied_pairs(&e, &f) {
                    let vs = self.head_variances(cx, &head, args.len());
                    let kinds = self.arg_kinds(cx, &head, args.iter().map(|(x, _)| x));
                    for (((x, y), v), kind) in args.iter().zip(vs).zip(kinds).rev() {
                        let via = if v == Variance::Co { via.clone() } else { Via::Applied(head.clone()) };
                        work.push(arg(x, y, pol.then(v), via, in_result, kind));
                    }
                }
            }
        }
        None
    }

    /// A type as shown in a message: an inline refinement with its
    /// arguments put in (`(x~Nat, contains xs x)` for `(x~a, contains xs
    /// x)` at `a` = `Nat`), any other type as it is.
    fn show_refined(&self, cx: &Cx, v: &Val) -> Text {
        match self.refined_alias(v) {
            Some((d, args)) if is_anon_alias(&self.g, d) && !args.is_empty() => {
                self.show_anon(cx, d, &args)
            }
            _ => self.show_val(cx, v),
        }
    }

    /// An inline refinement's alias `d` at arguments `args`, as written,
    /// with its parameters shown as the arguments: what it binds is named
    /// apart from the locals of `cx`, as the term printer names a binder.
    fn show_anon(&self, cx: &Cx, d: DefId, args: &[Val]) -> Text {
        let avoid: Vec<&str> = cx.locals.iter().map(|l| &*l.name).collect();
        crate::core::rename_words_avoiding(&self.anon_text(d), &self.alias_param_names(cx, d, args), &avoid)
    }

    /// For any value of `sub`, the predicates of `sup` (#575, #579).
    fn weaken_obligation(&mut self, cx: &mut Cx, sub: &Val, sup: &Val, role: WeakenRole, w: &Walk, exact: Option<Box<Exact>>) {
        let Some((alias, args)) = self.refined_alias(sup) else { return };
        let name = self.g.alias_subject.get(&alias).cloned().unwrap_or_else(|| Rc::from("x"));
        let (sub_s, sup_s) = (self.show_refined(cx, sub), self.show_refined(cx, sup));
        let l = cx.lvl();
        cx.bind(&name, sub.clone(), Mult::Zero);
        for c in self.alias_chain(Some(cx), alias, args.clone()) {
            let text = rename_words(&c.pred.text, &self.alias_names(cx, c.alias, &c.args, &local_named(&name)));
            let notes = c.notes(&text, &self.g);
            let mut env = c.args;
            env.push(Val::var(l));
            let goal = self.inst_pred(&c.pred, env);
            let kind = match &w.kind {
                Some(ObKind::TypeEq { why, .. }) => ObKind::TypeEq { why: why.clone(), sub: sub_s.clone(), sup: sup_s.clone() },
                Some(kind) => kind.clone(),
                None => ObKind::Weaken { role, value: w.value.clone(), sub: sub_s.clone(), sup: sup_s.clone(), callee: w.callee.clone(), exact: exact.clone() },
            };
            // A part checked as one (`AtAlias`) is told by its type.
            let mut notes = notes;
            let text = if matches!(kind, ObKind::AtAlias { whole: Some(_), .. }) {
                notes.notes.insert(0, text!("it needs `{}`", crate::elab::first_line(&text)));
                Text::new()
            } else {
                text
            };
            // Once, for a type with several such values (`(Int, Int)`).
            let n = self.obligations.len();
            self.oblige_noted(cx, w.span, kind, text, goal, notes);
            if self.obligations.len() > n {
                let o = self.obligations.pop().unwrap();
                if !self.asked_since(w.from, &o) {
                    self.obligations.push(o);
                }
            }
        }
        // Its type equations, from those of `sub` (SPEC §9.3): wanted as a
        // call's are.
        if self.alias_teqs.contains_key(&alias) {
            let assumed = match self.refined_alias(sub) {
                Some((d, a)) => self.alias_givens(d, &a, &Val::var(l)),
                None => Vec::new(),
            };
            let shown: Vec<Text> = assumed.iter().map(|q| q.2.clone()).collect();
            let facts_before = cx.facts.len();
            let before = self.assume_teqs_in(cx, assumed);
            let value = if w.value.is_empty() { text!("this function") } else { text!("`{}`", w.value) };
            let taken_by = w.callee.clone();
            let mark = self.wanted.len();
            self.want_alias_teqs(cx, alias, &args, &Val::var(l), w.span, &Text::new());
            let texts: Vec<Text> = self.alias_teqs[&alias].iter().map(|q| q.shown.clone()).collect();
            for (q, text) in self.wanted[mark..].iter_mut().zip(texts) {
                q.text = text;
                q.kind = super::tyeq::WantedKind::Passed { value: value.clone(), taken_by: taken_by.clone(), param: local_named(&name), assumed: shown.clone() };
            }
            self.givens.truncate(before);
            cx.facts.truncate(facts_before);
        }
        cx.pop();
    }

    /// A proof of type `own`, at `span`, checked against `Proof Q` (`alias`
    /// applied to `args`): what it proves must imply `Q`, with the facts in
    /// scope. What a proof proves is in its type alone, so nothing of the
    /// term says it.
    fn proof_passes(&mut self, cx: &Cx, own: Option<&Val>, alias: DefId, args: Vec<Val>, span: Span) {
        let mut cx = cx.clone();
        for fact in own.map(|ty| self.proved_by(&cx, ty)).unwrap_or_default() {
            cx.assume_have(fact);
        }
        let proves = own.map(|ty| self.show_val(&cx, ty)).unwrap_or_default();
        let proof = self.src_marked(&cx, span, false);
        for c in self.alias_chain(Some(&cx), alias, args) {
            let text = rename_words(&c.pred.text, &self.alias_param_names(&cx, c.alias, &c.args));
            let mut env = c.args;
            env.push(crate::core::eval(&self.g, &crate::core::Env::new(), &crate::core::proof_tm(&self.g)));
            let goal = self.inst_pred(&c.pred, env);
            self.oblige(&cx, span, ObKind::Proves { proof: proof.clone(), proves: proves.clone() }, text, goal, None);
        }
    }

    /// The obligations for a value `v` checked against refinement alias
    /// `alias` applied to `args` (#554).
    pub fn refined_obligation(&mut self, cx: &Cx, alias: DefId, args: Vec<Val>, v: Val, span: Span) {
        let name = self.named_def(alias);
        let value = self.src_marked(cx, span, false);
        let shown = if value.contains(' ') { text!("({value})") } else { value.clone() };
        for c in self.alias_chain(Some(cx), alias, args) {
            if Some(c.alias) == self.g.well_known.nat && self.nat_by_closure(cx, &v) {
                continue; // #609 (c)
            }
            // The predicates in this use's names: `p <= 100`, not `n <= 100`.
            let text = rename_words(&c.pred.text, &self.alias_names(cx, c.alias, &c.args, &shown));
            let notes = c.notes(&text, &self.g);
            let mut env = c.args;
            env.push(v.clone());
            let goal = self.inst_pred(&c.pred, env);
            self.oblige_noted(cx, span, ObKind::Refined { alias: name.clone(), value: value.clone() }, text, goal, notes);
        }
    }

    /// E0262: a value inside a type would have to be one of a class's type
    /// of its own (#360).
    pub fn report_gained(&mut self, cx: &Cx, expected: &Val, found: &Val, g: &Gained, span: Span, what: &'static str) {
        let what = wording(what);
        let (e, f) = (self.show_val(cx, expected), self.show_val(cx, found));
        let (mut sub, mut sup) = (&g.found, &g.expected);
        // In an invariant position either may be the class's.
        if g.variance == Variance::Contra || crate::core::class_type_base(&self.g, sup).is_none() {
            (sub, sup) = (sup, sub);
        }
        let mut d = Diagnostic::error("E0262", text!("type mismatch: expected `{e}`, found `{f}`"), span).with_label(text!("{what} has type `{f}`"));
        if let Some(base) = crate::core::class_type_base(&self.g, sup) {
            let (sub, sup, base) = (self.show_val(&g.cx, sub), self.show_val(&g.cx, sup), self.show_val(&g.cx, &base));
            d = d
                .with_note(text!("`{sup}` is a type of its own: its values are `{base}`s, but `{sub}`s aren't known to be its values"))
                .with_help(text!("give the value the type `{e}` where it is built, from values of `{sup}`"));
        }
        self.err(d);
    }

    /// Why the found type `gf` and the expected `ge` must match exactly, at
    /// a place `via` made invariant, and the help to give, if any: `e` is
    /// the whole expected type.
    fn exact_reason(&self, cx: &Cx, via: &Via, gf: &Text, ge: &Text, e: &Text) -> (Text, Option<Text>) {
        let ty = |t: TyId| self.named_ty(t);
        if let Via::Applied(h) = via {
            let kind = self.holding_kind(cx, h);
            let h = self.show_val(cx, h);
            let mark = kind.map_or(Text::new(), |k| text!(", or say by its kind that `{h}` only holds values of its argument: `{k}`"));
            return (
                text!("nothing says how `{h}` uses its argument, so `{gf}` and `{ge}` must match exactly"),
                Some(text!("give the value the type `{e}` where it is built{mark}")),
            );
        }
        let &Via::Ty(t, k) = via else {
            return (
                text!("`{gf}` and `{ge}` must match exactly here: the type is used both as input and as output"),
                Some(text!("give the value the type `{e}` where it is built")),
            );
        };
        if Some(t) == self.g.well_known.cown {
            return (
                text!("a cown's contents type must match exactly: `{gf}` and `{ge}` differ, and a behaviour on either side could write a value the other doesn't allow"),
                Some(text!("create the cown with the type `{e}`")),
            );
        }
        // A type equation mentions the parameter: the type's own, or a
        // constructor's, which the value fixes.
        if let Some((c, q)) = self.param_equation(t, k) {
            let note = match c {
                Some(c) => text!("constructor `{}` of `{}` fixes its parameter with `{}`, so `{gf}` and `{ge}` must match exactly", self.named_con(c), ty(t), q.text),
                None => text!("`{}` needs `{}`, so `{gf}` and `{ge}` must match exactly", ty(t), q.text),
            };
            return (note, None);
        }
        if let Some(why) = self.g.tys[t.0 as usize].fixed.get(k).copied().unwrap_or(false).then(|| self.fixed_by(t, k)).flatten() {
            return (text!("{why}, so `{gf}` and `{ge}` must match exactly"), None);
        }
        if self.g.tys[t.0 as usize].is_abstract {
            let help = self.can_change(&self.g.tys[t.0 as usize].module).then(|| text!("if `{}` only holds values of its parameter, its module can mark it `+`", ty(t)));
            return (text!("`{}`'s parameter has no polarity mark, so `{gf}` and `{ge}` must match exactly", ty(t)), help);
        }
        (
            text!("`{gf}` and `{ge}` must match exactly here: the type is used both as input and as output"),
            Some(text!("give the value the type `{e}` where it is built")),
        )
    }

    /// An inline refinement `(n~Int, n >= 5)` or a refined function type
    /// `(x~A -> y~B, preds)` (#576): anonymous aliases, applied to the locals
    /// they mention.
    pub fn elab_refine(&mut self, cx: &mut Cx, r: &ast::RefineTy) -> Tm {
        let name = |i: &Option<ast::Ident>| i.as_ref().map_or("_".to_string(), |i| i.name.clone());
        let a = self.elab_type(cx, &r.dom);
        let a_text = self.text_kept_as(cx, &self.src_text(r.dom.span), true);
        let av = self.eval(cx, &a);
        let x = name(&r.param);
        // A class function's own type variable (M25): an implicit, erased
        // parameter; or its own class clause, an implicit dictionary.
        if let (Some(p), Some((None, b_expr))) = (&r.param, &r.arrow) {
            if p.name.starts_with('\'') {
                let clause = self.class_clause(&r.dom).is_some();
                let m = if clause { Mult::Many } else { Mult::Zero };
                let a = self.bind_own_var(cx, &p.name, a, av, m, clause);
                let b = self.elab_type(cx, b_expr);
                let a = a.unwrap_or_else(|| self.local_kind(cx, cx.lvl() - 1));
                cx.pop();
                return Tm::Pi(Rc::from(&p.name[1..]), m, Icit::Impl, Rc::new(a), Rc::new(b), Arrow::Fn);
            }
        }
        let Some((res, b_expr)) = &r.arrow else {
            cx.bind(&x, av, Mult::Zero);
            // Each predicate may rely on those before it (§7.1).
            let facts_before = cx.facts.len();
            let mut preds: Vec<Pred> = Vec::new();
            for e in &r.preds {
                let p = self.elab_pred(cx, e, false);
                let v = self.fact(cx, &p.tm);
                cx.assume(v);
                preds.push(p);
            }
            cx.facts.truncate(facts_before);
            cx.pop();
            return self.anon_alias(cx, &x, &a_text, a, preds);
        };
        let (a, av) = if r.own {
            let a = self.own_type(cx, a, r.dom.span);
            let av = self.eval(cx, &a);
            (a, av)
        } else {
            (a, av)
        };
        let m = if r.own || self.new_type_linear(&a) { Mult::One } else { Mult::Many };
        cx.bind(&x, av, Mult::Zero);
        // The types written in the result: their conditions are asked with
        // this function type's preconditions known (below).
        let outer = self.ty_cond_defer.replace(Vec::new());
        let b = self.elab_type(cx, b_expr);
        let written = std::mem::replace(&mut self.ty_cond_defer, outer).unwrap_or_default();
        let b_text = self.text_kept_as(cx, &self.src_text(b_expr.span), true);
        let bv = self.eval(cx, &b);
        let y = name(res);
        cx.bind(&y, bv, Mult::Zero);
        // An implicit argument in a predicate (`nonempty i` with `nonempty :
        // xs~List a`) is an unknown applied to every local in scope, the
        // result too. Its solution (`Int`) is substituted before asking which
        // locals a predicate mentions; one left open (`nonempty []`) can't
        // depend on the result: nothing about the result determined it.
        let mut preds: Vec<Pred> = Vec::new();
        // A type equation (SPEC §9.3): about the parameter, never the
        // result; the type checker's, never the prover's.
        let mut teqs: Vec<super::tyeq::AliasTeq> = Vec::new();
        // Each predicate may rely on those before it (§7.1).
        let facts_before = cx.facts.len();
        for e in &r.preds {
            if let Some((a, b)) = self.teq_sides_at(cx, e) {
                if res.as_ref().is_some_and(|y| super::decls::mentions(e, &y.name)) {
                    self.teq_promised(e, "a type equation can only be assumed, not promised");
                    continue;
                }
                if let Some((lt, rt)) = self.elab_teq(cx, e, a, b) {
                    let z = |t: &Tm| rename_free(&crate::core::zonk_metas(&self.g, cx.lvl(), t), 0, &|i| i - 1);
                    let text = self.text_kept_as(cx, &self.src_text(e.span), true);
                    // The locals it names, the parameter's included: over
                    // the same locals as its sides.
                    let n = cx.lvl() - 1;
                    let params = (0..n)
                        .filter(|k| crate::core::mentions_name(&text, &cx.locals[*k].name))
                        .map(|k| (cx.locals[k].name.to_string(), Tm::Var(n - 1 - k)))
                        .collect();
                    teqs.push(super::tyeq::AliasTeq { lhs: z(&lt), rhs: z(&rt), shown: text.clone(), text, ty: None, params });
                }
                continue;
            }
            let p = self.elab_pred(cx, e, false);
            crate::core::forget_var(&self.g, cx.lvl(), &p.tm, cx.lvl() - 1);
            let tm = crate::core::zonk_metas(&self.g, cx.lvl(), &p.tm);
            let v = self.fact(cx, &tm);
            cx.assume(v);
            preds.push(Pred { tm, ..p });
        }
        cx.facts.truncate(facts_before);
        cx.pop();
        // A predicate that mentions the result is a postcondition (#576).
        let (posts, pres): (Vec<Pred>, Vec<Pred>) = preds.into_iter().partition(|p| {
            let mut fv = std::collections::BTreeSet::new();
            free_vars(&p.tm, 0, &mut fv);
            res.is_some() && fv.contains(&0)
        });
        let cod = self.anon_alias(cx, &y, &b_text, b, posts);
        cx.pop();
        // The rest are over the parameter alone.
        let pres: Vec<Pred> = pres
            .into_iter()
            .map(|p| Pred { tm: rename_free(&p.tm, 0, &|i| i - 1), ..p })
            .collect();
        // The parameter's preconditions hold where its result's types are
        // written: there, or in the signature they are written in.
        for mut d in written {
            let at = d.cx.env.prefix(cx.lvl() + 1);
            for p in &pres {
                let v = self.stated(|| eval(&self.g, &at, &p.tm));
                d.cx.assume(v);
            }
            match &mut self.ty_cond_defer {
                Some(defer) => defer.push(d),
                None => self.oblige_ty_conds(&d.cx, d.span, d.tid, d.env),
            }
        }
        let dom = self.anon_alias_eq(cx, &x, &a_text, a, pres, teqs);
        Tm::Pi(Rc::from(x.as_str()), m, Icit::Expl, Rc::new(dom), Rc::new(cod), Arrow::Fn)
    }

    /// `Proof stated` (§7.2), `stated` a proposition over the locals of
    /// `cx`, written `text` at `span`: what a proof is, refined by what it
    /// proves, so every rule for refinements is a rule for it.
    pub(super) fn proof_type(&mut self, cx: &Cx, stated: Tm, text: Text, span: Span) -> Tm {
        let tm = rename_free(&stated, 0, &|i| i + 1);
        let base = crate::core::proof_ty_tm(&self.g);
        self.anon_alias(cx, "$proof", &Text::new(), base, vec![Pred { tm, text, span, is_post: false, alias: None, via: Default::default() }])
    }

    /// What a proof of type `ty` proves, as facts at `cx`.
    pub(super) fn proved_by(&self, cx: &Cx, ty: &Val) -> Vec<Val> {
        let Some((d, args)) = self.refinement_at(cx, ty) else { return Vec::new() };
        self.alias_chain(None, d, args)
            .into_iter()
            .map(|c| {
                let mut env = c.args;
                env.push(crate::core::eval(&self.g, &crate::core::Env::new(), &crate::core::proof_tm(&self.g)));
                self.fact_pred(&c.pred, env)
            })
            .collect()
    }

    /// The alias `subject~base, preds` (preds over the locals of `cx` and the
    /// subject), as a definition over just the locals it mentions, applied to
    /// them. No predicates: the base itself.
    /// An anonymous refinement alias's text, as a diagnostic shows it
    /// (`Globals::alias_text`).
    pub fn anon_text(&self, d: DefId) -> Text {
        self.g.alias_text.get(&d).cloned().unwrap_or_else(|| self.named_def(d))
    }

    pub(super) fn anon_alias(&mut self, cx: &Cx, subject: &str, base_text: &Text, base: Tm, preds: Vec<Pred>) -> Tm {
        self.anon_alias_eq(cx, subject, base_text, base, preds, Vec::new())
    }

    /// `anon_alias`, with type equations `teqs` too (a function type's
    /// parameter's, SPEC §9.3), over the same locals.
    pub(super) fn anon_alias_eq(&mut self, cx: &Cx, subject: &str, base_text: &Text, base: Tm, preds: Vec<Pred>, teqs: Vec<super::tyeq::AliasTeq>) -> Tm {
        if preds.is_empty() && teqs.is_empty() {
            return base;
        }
        let l = cx.lvl();
        let mut fv = std::collections::BTreeSet::new();
        free_vars(&base, 0, &mut fv);
        for p in &preds {
            free_vars(&p.tm, 1, &mut fv);
        }
        for q in &teqs {
            for t in std::iter::once(&q.lhs).chain([&q.rhs]).chain(q.params.iter().map(|p| &p.1)) {
                free_vars(t, 1, &mut fv);
            }
        }
        // Captured levels, outermost first.
        let mut levels: Vec<usize> = fv.iter().filter(|i| **i < l).map(|i| l - 1 - i).collect();
        levels.sort_unstable();
        let k = levels.len();
        let pos = |i: usize| -> usize {
            let lv = l - 1 - i;
            let p = levels.iter().position(|x| *x == lv).expect("a captured local");
            k - 1 - p
        };
        // Named by its text; shown by it with its names marked.
        let marked = match (&base, self.g.well_known.proof) {
            // A proof's type, by what it proves.
            (Tm::TyConApp(t, _) | Tm::TyCon(t), Some(proof)) if *t == proof => {
                let proved = match preds.as_slice() {
                    [p] => p.text.clone(),
                    ps => ps.iter().map(|p| text!("({})", p.text)).collect::<Vec<_>>().joined(" and "),
                };
                let name = self.named_ty(proof);
                if proved.contains(' ') { text!("{name} ({proved})") } else { text!("{name} {proved}") }
            }
            _ => text!(
                "({}~{base_text}, {})",
                crate::core::mark(crate::core::Marked::Local, subject),
                preds.iter().map(|p| p.text.clone()).chain(teqs.iter().map(|q| q.shown.clone())).collect::<Vec<_>>().joined(", ")
            ),
        };
        let did = self.new_def(&marked.plain());
        self.g.alias_text.insert(did, marked);
        let mut body = rename_free(&base, 0, &pos);
        let mut ty = Tm::Univ(0);
        for lv in levels.iter().rev() {
            let n = cx.locals[*lv].name.clone();
            body = Tm::Lam(n.clone(), Mult::Zero, Icit::Expl, Rc::new(body));
            ty = Tm::Pi(n, Mult::Zero, Icit::Expl, Rc::new(Tm::Univ(0)), Rc::new(ty), Arrow::Fn);
        }
        let info = &mut self.g.defs[did.0 as usize];
        info.body = Some(body);
        info.ty = ty;
        info.free = true;
        let preds = preds.into_iter().map(|p| Pred { tm: rename_free(&p.tm, 1, &pos), ..p }).collect();
        self.alias_preds.insert(did, preds);
        if !teqs.is_empty() {
            let r = |t: &Tm| rename_free(t, 1, &pos);
            let teqs = teqs.into_iter().map(|q| super::tyeq::AliasTeq { lhs: r(&q.lhs), rhs: r(&q.rhs), params: q.params.iter().map(|(n, t)| (n.clone(), r(t))).collect(), ..q }).collect();
            self.alias_teqs.insert(did, teqs);
        }
        self.g.alias_subject.insert(did, Rc::from(subject));
        let mut t = Tm::Def(did);
        for lv in &levels {
            t = Tm::App(Rc::new(t), Rc::new(Tm::Var(l - 1 - lv)), Icit::Expl, Mult::Zero, crate::core::Pos::NONE);
        }
        t
    }

    /// The later binders a parameter's refined type (#102) needs the
    /// arguments of. Its refinements were elaborated before the class
    /// dictionaries they use were found, as unknowns over every local, so
    /// their aliases capture every parameter: once those are solved, only
    /// the parameters the aliases' predicates still mention count.
    pub fn late_deps(&self, late: &Late) -> Vec<usize> {
        let ty = crate::core::zonk_metas(&self.g, late.n, &late.ty);
        let mut free = std::collections::BTreeSet::new();
        self.used_free(&ty, 0, &mut free, 0);
        free.iter().filter(|i| **i < late.n).map(|i| late.n - 1 - i).filter(|j| *j > late.binder).collect()
    }

    /// `free_vars`, except that an argument of an inline refinement's alias
    /// counts only where the alias uses it.
    fn used_free(&self, t: &Tm, depth: usize, out: &mut std::collections::BTreeSet<usize>, nest: usize) {
        if let (Tm::Def(d), args) = t.spine() {
            if nest < 16 && !args.is_empty() && is_anon_alias(&self.g, *d) {
                let uses = self.alias_uses(*d, args.len(), nest + 1);
                for (a, used) in args.iter().zip(uses) {
                    if used {
                        self.used_free(a, depth, out, nest);
                    }
                }
                return;
            }
        }
        match t {
            Tm::Var(i) if *i >= depth => {
                out.insert(i - depth);
            }
            _ => t.each_sub(|x, n| self.used_free(x, depth + n, out, nest)),
        }
    }

    /// Which of its `k` captured locals an inline refinement's alias uses:
    /// in its base or, with what has been solved put in, its predicates.
    fn alias_uses(&self, d: DefId, k: usize, nest: usize) -> Vec<bool> {
        let mut free = std::collections::BTreeSet::new();
        match &self.g.defs[d.0 as usize].body {
            Some(body) => {
                let mut b = body;
                for _ in 0..k {
                    match b {
                        Tm::Lam(_, _, _, x) => b = x,
                        _ => return vec![true; k],
                    }
                }
                self.used_free(b, 0, &mut free, nest);
            }
            None => return vec![true; k],
        }
        for p in self.alias_preds.get(&d).into_iter().flatten() {
            let tm = crate::core::zonk_metas(&self.g, k + 1, &p.tm);
            self.used_free(&tm, 1, &mut free, nest);
        }
        (0..k).map(|p| free.contains(&(k - 1 - p))).collect()
    }

    /// The type of `t`, a function with a specification applied to fewer
    /// arguments than it has binders (none, for a bare name), as a refined
    /// function type (#579, #578): each remaining parameter carries the
    /// preconditions whose last binder it is, the result the
    /// postconditions, with the given arguments put in. Preconditions about
    /// given arguments alone are checked at the call (`call_obligations`).
    /// A constructor's invariants are its preconditions (§7.1).
    pub fn refined_fn_type(&mut self, cx: &Cx, t: &Tm, ty: Val) -> Val {
        let d = match t.head() {
            Tm::Def(d) => d,
            Tm::Con(_) | Tm::TyCon(_) => return self.spec_fn_type(cx, t, ty),
            _ => return ty,
        };
        // A class's function at a known instance: the instance's function,
        // with its signature (#252).
        if self.class_methods.contains(d) {
            if !self.inst_reqs.is_empty() && self.class_use(cx, t).is_some_and(|u| !u.3) {
                self.solve_instances(false);
                self.retry_waiting(false);
            }
            if let Some((direct, dty)) = self.instance_value(cx, t) {
                return self.spec_fn_type(cx, &direct, dty);
            }
        }
        // An instance's function is used only in its dictionary, and called
        // only through the class's function, whose preconditions are its own
        // (#615): its field's type needs none of them.
        if self.inst_fns.contains(d) {
            return ty;
        }
        self.spec_fn_type(cx, t, ty)
    }

    /// A class's function applied to its dictionary and to fewer
    /// arguments than it takes, where the dictionary is a known
    /// instance's whose function has a signature of its own (#252): that
    /// function applied to the dictionary's arguments and the given ones,
    /// as a direct call of it would be (`known_instance`), and its type
    /// there. `None` when `t` isn't such a value.
    pub(super) fn instance_value(&self, cx: &Cx, t: &Tm) -> Option<(Tm, Val)> {
        let t = crate::core::zonk_metas(&self.g, cx.lvl(), t);
        let (h, args) = t.spine();
        let Tm::Def(f) = h else { return None };
        // The class's binders: `\ … {d} x y -> d.f x y`.
        let mut ty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[f.0 as usize].ty);
        let mut binders = Vec::new();
        let mut body = self.g.defs[f.0 as usize].body.as_ref()?;
        while let Tm::Lam(_, _, _, b) = body {
            let Val::Pi(_, m, i, _, c, _) = self.force(&ty) else { return None };
            binders.push((i, m));
            ty = apply_closure(&self.g, &c, Val::var(usize::MAX / 4 + binders.len()));
            body = b;
        }
        let given = args.len();
        if given >= binders.len() {
            return None;
        }
        // Called with a fresh local for each binder not given.
        let rest = binders.len() - given;
        let mut call = crate::core::rename_free(&t, 0, &|i| i + rest);
        for (j, (i, m)) in binders[given..].iter().enumerate() {
            call = Tm::App(Rc::new(call), Rc::new(Tm::Var(rest - 1 - j)), *i, *m, crate::core::Pos::NONE);
        }
        let direct = crate::native::ir::known_instance(&self.g, &call)?;
        let mut spine = Vec::new();
        let mut h = &direct;
        while let Tm::App(g, a, i, m, at) = h {
            spine.push((a.clone(), *i, *m, *at));
            h = g;
        }
        spine.reverse();
        let Tm::Def(g) = h else { return None };
        if !self.refined_inst_fns.contains(g) {
            return None;
        }
        // Those locals are its last arguments, in order; the others don't
        // mention them.
        let k = spine.len().checked_sub(rest)?;
        if (0..rest).any(|j| !matches!(*spine[k + j].0, Tm::Var(v) if v == rest - 1 - j)) {
            return None;
        }
        let mut out = Tm::Def(*g);
        let mut gty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[g.0 as usize].ty);
        for (a, i, m, at) in &spine[..k] {
            let mut fv = std::collections::BTreeSet::new();
            free_vars(a, 0, &mut fv);
            if fv.first().is_some_and(|v| *v < rest) {
                return None;
            }
            let a = crate::core::rename_free(a, 0, &|v| v - rest);
            let Val::Pi(_, _, _, _, c, _) = self.force(&gty) else { return None };
            gty = apply_closure(&self.g, &c, self.eval(cx, &a));
            out = Tm::App(Rc::new(out), Rc::new(a), *i, *m, *at);
        }
        Some((out, gty))
    }

    /// What applying a function value with head `h` owes and gives: the
    /// number of binders, and predicates over them and the result. A named
    /// function's specification, or a constructor's invariants, which are
    /// its preconditions (§7.1), or a type's conditions on its parameters,
    /// a type constructor's.
    pub(super) fn value_spec(&self, h: &Tm) -> Option<(usize, Vec<Pred>)> {
        match h {
            Tm::Def(d) => self.specs.get(d).map(|s| (s.n_binders, s.preds.clone())),
            Tm::Con(c) => {
                let Some(invs) = self.con_invs.get(c) else {
                    return self.con_teqs.contains_key(c).then(|| (self.g.arity_con(*c), Vec::new()));
                };
                // Over the constructor's arguments; no result binder.
                let preds = invs.iter().map(|p| Pred { tm: crate::core::rename_free(&p.tm, 0, &|i| i + 1), ..p.clone() }).collect();
                Some((self.g.arity_con(*c), preds))
            }
            // A type's conditions on its parameters (#136), over its
            // arguments in the order it takes them.
            Tm::TyCon(t) => {
                let conds = self.ty_conds.get(t)?;
                let order = self.g.ty_order(*t);
                let n = order.len();
                let mut pos = vec![0; n];
                for (j, k) in order.iter().enumerate() {
                    pos[*k] = j;
                }
                let preds = conds
                    .iter()
                    .map(|p| Pred { tm: crate::core::rename_free(&p.tm, 0, &|i| n - pos[n - 1 - i]), alias: p.alias.map(|(k, d)| (pos[k], d)), ..p.clone() })
                    .collect();
                Some((n, preds))
            }
            _ => None,
        }
    }

    /// Does the function or constructor `h` have type equations?
    fn has_teqs(&self, h: &Tm) -> bool {
        match h {
            Tm::Def(d) => self.specs.get(d).is_some_and(|s| !s.teqs.is_empty() || !s.ty_teqs.is_empty()),
            Tm::Con(c) => self.con_teqs.contains_key(c),
            _ => false,
        }
    }

    /// `refined_fn_type` for `t`, whose head is a function with a
    /// specification or a constructor with invariants.
    pub(super) fn spec_fn_type(&mut self, cx: &Cx, t: &Tm, ty: Val) -> Val {
        let (h, args) = t.spine_cloned();
        let Some((n, preds)) = self.value_spec(h) else { return ty };
        let given = args.len();
        // A predicate of a binder's refinement alias (`x~Nat`) is carried by
        // the alias in the binder's type already.
        let spec_preds: Vec<Pred> = preds.into_iter().filter(|p| p.alias.is_none()).collect();
        if given >= n || (spec_preds.is_empty() && !self.has_teqs(h)) {
            return ty;
        }
        // The last binder a predicate mentions (`n` for the result).
        let last = |p: &Pred| {
            let mut fv = std::collections::BTreeSet::new();
            free_vars(&p.tm, 0, &mut fv);
            fv.iter().map(|i| n - i).max()
        };
        let mut cx2 = cx.clone();
        let mut env: Vec<Val> = args.iter().map(|a| self.eval(cx, a)).collect();
        let mut cur = ty;
        // (name, mult, icit, domain) of each remaining binder, over `cx2`.
        let mut binders: Vec<(Name, Mult, Icit, Tm, Arrow)> = Vec::new();
        for k in given..n {
            let Val::Pi(x, m, i, dom, c, o) = self.force(&cur) else { return cur };
            let l = cx2.lvl();
            let dom_tm = quote(&self.g, l, &dom);
            let mut preds = Vec::new();
            for p in spec_preds.iter().filter(|p| !p.is_post && last(p) == Some(k)) {
                let mut e = env.clone();
                e.push(Val::var(l));
                while e.len() <= n {
                    e.push(Val::Error);
                }
                preds.push(self.subst_pred(p, e, l + 1, &cx2, &x));
            }
            // The type equations about it (SPEC §9.3): wanted at each call.
            let teqs = self.carried_teqs(h, &env, k, &cx2, &x);
            let text = self.show_val(&cx2, &dom);
            let alias = self.anon_alias_eq(&cx2, &x, &text, dom_tm, preds, teqs);
            binders.push((x.clone(), m, i, alias, o));
            cx2.bind(&x, (*dom).clone(), Mult::Zero);
            env.push(Val::var(l));
            cur = apply_closure(&self.g, &c, Val::var(l));
        }
        let l = cx2.lvl();
        let cod = quote(&self.g, l, &cur);
        let d = match h {
            Tm::Def(d) => Some(d),
            _ => None,
        };
        let res: Name = Rc::from(d.and_then(|d| self.fn_meta.get(d)).and_then(|m| m.result.clone()).unwrap_or_else(|| "result".to_string()).as_str());
        let mut posts = Vec::new();
        // A function's value doesn't promise its `forall`s (#1107).
        for p in spec_preds.iter().filter(|p| p.is_post && last(p) == Some(n) && Self::forall_free(&p.tm)) {
            let mut e = env.clone();
            e.push(Val::var(l));
            posts.push(self.subst_pred(p, e, l + 1, &cx2, &res));
        }
        let text = self.show_val(&cx2, &cur);
        let mut out = self.anon_alias(&cx2, &res, &text, cod, posts);
        for (x, m, i, dom, o) in binders.into_iter().rev() {
            out = Tm::Pi(x, m, i, Rc::new(dom), Rc::new(out), o);
        }
        self.eval(cx, &out)
    }

    /// A predicate with its binders replaced by `env`, as a term over `l`
    /// locals (`cx2` and the subject `x`), shown with the arguments put in.
    fn subst_pred(&self, p: &Pred, env: Vec<Val>, l: usize, cx2: &Cx, x: &Name) -> Pred {
        let v = self.inst_pred(p, env);
        let tm = quote(&self.g, l, &v);
        let shown = crate::core::show_marked(&self.g, &Under(cx2, std::slice::from_ref(x)), &tm);
        let len = |t: &str| crate::core::plain(t).len();
        let text = if len(&shown) <= 2 * len(&p.text) + 8 { shown } else { p.text.clone() };
        Pred { tm, text, ..p.clone() }
    }
}

/// One predicate of a refinement alias's chain (`alias_chain`).
pub struct ChainPred {
    /// The alias it is written in, and that alias's arguments: it is a term
    /// over them and the value.
    pub alias: DefId,
    pub pred: Pred,
    pub args: Vec<Val>,
    pub path: Chain,
}

/// The aliases from the one a predicate is written in to the one asked
/// about, as shown (`Small`, `Mid`): more than one if it is inherited. And
/// where it is written: that alias, and the predicate's place in its module.
#[derive(Clone, Default)]
pub struct Chain {
    pub names: Rc<[Text]>,
    pub at: Option<(DefId, Span)>,
}

impl ChainPred {
    /// Where the predicate, shown as `text`, comes from, if inherited.
    pub fn notes(&self, text: &Text, g: &Globals) -> Inherited {
        inherited(text, &self.path, g)
    }
}

/// Where an inherited predicate comes from: a label where it is written,
/// "`r < 10` comes from `Small`, which `Mid` refines", then a note for
/// each further alias.
#[derive(Clone, Default)]
pub struct Inherited {
    pub notes: Vec<Text>,
    /// The module, place and text.
    pub label: Option<(String, Span, Text)>,
}

pub fn inherited(text: &Text, path: &Chain, g: &Globals) -> Inherited {
    let Some((first, rest)) = path.names.split_first() else { return Inherited::default() };
    let Some(next) = rest.first() else { return Inherited::default() };
    let text = crate::elab::first_line(text);
    let said = text!("`{text}` comes from `{first}`, which `{next}` refines");
    let mut out = Inherited::default();
    match path.at {
        Some((d, span)) if span != Span::default() => out.label = Some((g.defs[d.0 as usize].module.to_string(), span, said)),
        _ => out.notes.push(said),
    }
    out.notes.extend(rest.windows(2).map(|w| text!("`{}` refines `{}`", w[1], w[0])));
    out
}
