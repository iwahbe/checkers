//! The join of types (§7.5): the least type holding each of several values,
//! at any depth. An `if` or `match` whose type is inferred has its
//! branches' join; a type parameter that several values decide is theirs.
//!
//! - Numbers join by the hull of their ranges (#616), keeping any other
//!   refinement as the disjunction of the values' predicates.
//! - A refinement joins by the disjunction of the predicates, each under
//!   its branch's path condition (where it is about values in scope at the
//!   join); a type without one in a place, and without a condition, leaves
//!   none there.
//! - A type constructor's arguments join where it is covariant in them,
//!   meet where it is contravariant, and must be the same where it is
//!   invariant (no join otherwise).
//! - A function type: a function that may be any of them. Its parameter
//!   meets: each one's preconditions, under that branch's path condition
//!   where it is about values in scope at the join, otherwise as they
//!   are; its result joins: the disjunction of the postconditions, each
//!   under its branch's condition.

use super::interval::Range;
use super::refine::Variance;
use super::*;

/// A branch of an `if` or `match` whose type is inferred: its type, the
/// context it was checked in (its path condition among the facts), its
/// term and where it is.
pub struct JoinBranch {
    pub ty: Val,
    pub cx: Cx,
    pub tm: Tm,
    pub span: Span,
}

/// One value's type in a join, and the facts (with their text) that hold
/// where that value is the join's: its branch's path condition.
struct Side {
    ty: Val,
    guard: Vec<(Val, String)>,
}

/// A predicate of one side about the join's subject.
struct Layer {
    val: Val,
    text: String,
    /// It says only that the subject is in a constant range (#616).
    range: bool,
}

impl Elab {
    /// The type of an `if` or `match` whose type is inferred: the join of
    /// its branches' types (§7.5). `cx` is the context at the `if`, and
    /// the facts after its first `facts` the branches' path conditions.
    /// `None` where there is none: a branch's type mentions a local of its
    /// own, or differs where only the same type will do.
    pub fn join_branches(&mut self, cx: &Cx, facts: usize, branches: &[JoinBranch]) -> Option<Val> {
        let lvl = cx.lvl();
        let mut sides = Vec::new();
        for b in branches {
            if !self.val_in_scope(&b.ty, b.cx.lvl(), lvl) {
                return None;
            }
            // One branch is taken whenever the value is: no condition to say.
            let guard = if branches.len() > 1 { self.path_condition(cx, &b.cx, facts) } else { Vec::new() };
            sides.push(Side { ty: b.ty.clone(), guard });
        }
        let mut cx = cx.clone();
        self.join_at(&mut cx, &sides, Variance::Co, None)
    }

    /// Where branches have no join: the first's type, each other branch
    /// checked against it as against an expected type.
    pub fn first_branch_type(&mut self, branches: &[JoinBranch]) -> Val {
        let ty = branches[0].ty.clone();
        for b in &branches[1..] {
            if let Some(g) = self.refined_mismatch(&b.cx, &ty, &b.ty, b.span) {
                self.report_gained(&b.cx, &ty, &b.ty, &g, b.span, "this expression");
            } else if let Some((d, args)) = self.refined_alias(&ty) {
                if !self.same_refinement(b.cx.lvl(), &b.ty, &ty) {
                    let v = self.eval(&b.cx, &b.tm);
                    self.refined_obligation(&b.cx, d, args, v, b.span);
                }
            }
        }
        ty
    }

    /// The type of values that are each an `a` or a `b`, for a type
    /// parameter several values decide together (§7.5): their join, or,
    /// where there is none, `a`: the value of type `b` is then reported
    /// where it is checked against it.
    pub fn join_types(&mut self, cx: &Cx, a: &Val, b: &Val) -> Val {
        let sides = [Side { ty: a.clone(), guard: Vec::new() }, Side { ty: b.clone(), guard: Vec::new() }];
        let mut cx = cx.clone();
        self.join_at(&mut cx, &sides, Variance::Co, None).unwrap_or_else(|| a.clone())
    }

    /// A branch's type as its join's: the type without the refinements at
    /// its top (a number's base, `Nat` or `Int`), nor in the arguments of
    /// a type constructor that is covariant in them, nor in a tuple's items,
    /// and with a fresh unknown for a number literal's (`Some 300`). What a
    /// later branch's inference may use of an earlier one's type: never its
    /// refinements, nor its literals' ranges, which the join decides.
    pub fn join_skeleton(&self, ty: &Val) -> Val {
        self.skeleton_parts(ty).unwrap_or_else(|| self.join_skeleton_top(ty))
    }

    fn join_skeleton_top(&self, ty: &Val) -> Val {
        if self.type_range(ty).is_some() {
            return self.arith_base(ty);
        }
        let mut v = self.peel(ty);
        while self.refined_alias(&v).is_some() {
            match crate::core::unfold(&self.g, &v) {
                Some(u) => v = self.peel(&u),
                None => break,
            }
        }
        v
    }

    /// `join_skeleton` of `ty` where it differs from its top's: `None`
    /// where nothing below the top changes.
    fn skeleton_parts(&self, ty: &Val) -> Option<Val> {
        let top = self.join_skeleton_top(ty);
        match self.force(&top) {
            Val::Neutral(Head::Meta(_), sp) if self.literal_range(&top).is_some() => Some(Val::Neutral(Head::Meta(self.g.fresh_meta()), sp)),
            Val::TyCon(t, args) => {
                let vs = self.variance(t);
                let parts: Vec<Option<Val>> = args.iter().enumerate().map(|(k, a)| (vs.get(k) == Some(&Variance::Co)).then(|| self.skeleton_parts(a).or_else(|| self.changed_top(a))).flatten()).collect();
                parts.iter().any(Option::is_some).then(|| Val::TyCon(t, args.iter().zip(parts).map(|(a, p)| p.unwrap_or_else(|| a.clone())).collect()))
            }
            Val::TupleTy(xs) => {
                let parts: Vec<Option<Val>> = xs.iter().map(|a| self.skeleton_parts(a).or_else(|| self.changed_top(a))).collect();
                parts.iter().any(Option::is_some).then(|| Val::TupleTy(xs.iter().zip(parts).map(|(a, p)| p.unwrap_or_else(|| a.clone())).collect()))
            }
            _ => None,
        }
    }

    /// `ty` without the refinements at its top, where it has any.
    fn changed_top(&self, ty: &Val) -> Option<Val> {
        (self.type_range(ty).is_some() || self.refined_alias(&self.peel(ty)).is_some()).then(|| self.join_skeleton_top(ty))
    }

    /// `ty`, an unknown type that only number literals have (`300` in
    /// `Some 300`, checked against a type parameter): the range of their
    /// values. `None` for any other type.
    pub fn literal_range(&self, ty: &Val) -> Option<Range> {
        let Val::Neutral(Head::Meta(m), _) = self.force(ty) else { return None };
        let mut range: Option<Range> = None;
        for d in &self.deferred {
            if !matches!(self.force(&d.ty), Val::Neutral(Head::Meta(m2), _) if m2 == m) {
                continue;
            }
            let Some((_, Tm::Lit(Lit::Num(n)))) = &d.lit else { return None };
            let r = Range::exact(*n);
            range = Some(range.map_or(r, |a| a.hull(r)));
        }
        range
    }

    /// Does `v`, over `at` locals, mention only the first `outer`?
    fn val_in_scope(&self, v: &Val, at: usize, outer: usize) -> bool {
        let t = quote(&self.g, at, v);
        let mut fv = std::collections::BTreeSet::new();
        crate::core::free_vars(&t, 0, &mut fv);
        fv.iter().all(|i| at - 1 - i < outer)
    }

    /// The facts of branch context `bcx` after the first `facts` that
    /// mention only locals of `cx`: as much of its path condition as can be
    /// said outside the branch, with their text. A `match` arm's equation
    /// binds its pattern's names, so it is left out.
    fn path_condition(&self, cx: &Cx, bcx: &Cx, facts: usize) -> Vec<(Val, String)> {
        let mut out = Vec::new();
        for (_, f) in bcx.facts.iter().skip(facts) {
            let f = if self.val_in_scope(f, bcx.lvl(), cx.lvl()) {
                f.clone()
            } else {
                // A `match` arm's equation (`o == Some x`) binds the
                // pattern's names: outside the arm, which constructor it is.
                match self.con_test(bcx, f, cx) {
                    Some(t) => t,
                    None => continue,
                }
            };
            let f = &f;
            let text = shown_fact(self.show_val(cx, f));
            // A fact about a name the program never wrote, or `True`, which
            // says nothing.
            if text.contains('$') || crate::core::plain(&text) == "True" {
                continue;
            }
            out.push((f.clone(), text));
        }
        out
    }

    /// For a fact `v == C …` of branch context `bcx` whose `v` is in `cx`:
    /// that `v` is a `C`, a `match` on it, over `cx`.
    fn con_test(&self, bcx: &Cx, f: &Val, cx: &Cx) -> Option<Val> {
        let Val::Neutral(Head::Prim(Prim::Eq, args), sp) = f else { return None };
        let (Some(v), Some(Val::Con(c, all)), true) = (args.first(), args.get(1), sp.is_empty()) else { return None };
        if !self.val_in_scope(v, bcx.lvl(), cx.lvl()) {
            return None;
        }
        let n = self.g.cons[c.0 as usize].fields.len();
        // Where every other constructor has no fields, as `v != None` says.
        let params: Vec<Val> = all[..all.len().saturating_sub(n)].to_vec();
        let others: Vec<ConId> = self.g.tys[self.g.cons[c.0 as usize].ty.0 as usize].ctors.iter().copied().filter(|o| o != c).collect();
        if others.iter().all(|o| self.g.cons[o.0 as usize].fields.is_empty()) && params.iter().all(|p| self.val_in_scope(p, bcx.lvl(), cx.lvl())) {
            let tests = others.into_iter().map(|o| Self::prim_val(Prim::Ne, vec![v.clone(), Val::Con(o, params.clone().into())]));
            // A type of one constructor: nothing to test.
            return tests.reduce(|a, b| {
                let (a, b) = (quote(&self.g, cx.lvl(), &a), quote(&self.g, cx.lvl(), &b));
                self.eval(cx, &self.if_tm(a, b, self.bool_lit(false)))
            });
        }
        // A test the prover reads, never run: its arms use no variable, and
        // no variable's type is refined in them, so none is freed there.
        let case =
            CaseTm { branches: vec![(*c, n, self.bool_lit(true))], lits: Vec::new(), default: Some(self.bool_lit(false)), moot: Vec::new() };
        let test = Tm::Case(Rc::new(quote(&self.g, cx.lvl(), v)), Rc::new(case));
        Some(Self::prim_val(Prim::Eq, vec![self.eval(cx, &test), self.bool_val(true)]))
    }

    /// The join (`Co`) or meet (`Contra`) of `sides`' types, which unify, in
    /// context `cx`; for `Inv`, their type if they are the same. `subject`:
    /// the name a refinement made here gives its value.
    fn join_at(&mut self, cx: &mut Cx, sides: &[Side], pol: Variance, subject: Option<&str>) -> Option<Val> {
        // An unknown type (unified with the others) and an error say nothing.
        let mut known: Vec<&Side> = sides.iter().filter(|s| !matches!(self.peel(&s.ty), Val::Neutral(Head::Meta(_), _) | Val::Error)).collect();
        // A number literal whose type nothing else gives, joined with
        // numbers, is its own range (§7.5), at any depth (`Some 300`).
        let literals: Vec<Side> = match pol == Variance::Co && !known.is_empty() && known.iter().all(|s| self.type_range(&s.ty).is_some()) {
            true => {
                let found: Vec<(Range, &Side)> = sides.iter().filter_map(|s| Some((self.literal_range(&s.ty)?, s))).collect();
                found.into_iter().map(|(r, s)| Side { ty: self.range_type(r), guard: s.guard.clone() }).collect()
            }
            false => Vec::new(),
        };
        known.extend(literals.iter());
        let Some(first) = known.first() else { return sides.first().map(|s| s.ty.clone()) };
        let p0 = self.peel(&first.ty);
        if known.iter().all(|s| self.same_type(&p0, &self.peel(&s.ty))) {
            // Equal but for `own` on a function type: one that may hold a
            // function to call exactly once holds one (§8.4).
            let own = known.iter().find(|s| self.val_linear(&self.peel(&s.ty)));
            return Some(own.unwrap_or(first).ty.clone());
        }
        if pol == Variance::Inv {
            // The same type but for aliases without refinements.
            return known.iter().all(|s| !self.has_refined(cx, &s.ty)).then(|| first.ty.clone());
        }
        let name = subject.map(str::to_string).or_else(|| known.iter().find_map(|s| self.refined_alias(&s.ty).and_then(|(d, _)| self.alias_subject.get(&d).map(|n| n.to_string())))).unwrap_or_else(|| "x".to_string());
        let l = cx.lvl();
        let subj = Val::var(l);
        let mut layers = Vec::new();
        let mut skels = Vec::new();
        for s in &known {
            let (ls, sk) = self.layers(cx, &s.ty, &subj, &name, pol)?;
            layers.push(ls);
            skels.push(sk);
        }
        let guarded = pol == Variance::Contra && known.iter().any(|s| !s.guard.is_empty());
        // Numbers (#616): the hull of their ranges, or with no conditions to
        // keep, a parameter's meet of them.
        let ranges: Option<Vec<Range>> = known.iter().map(|s| self.type_range(&s.ty)).collect();
        if let Some(rs) = ranges.filter(|_| !guarded) {
            let r = match pol {
                Variance::Co => rs.iter().skip(1).fold(rs[0], |a, b| a.hull(*b)),
                _ => rs.iter().skip(1).fold(rs[0], |a, b| a.meet(*b)),
            };
            let base = self.range_type(r);
            let mut others: Vec<Vec<Layer>> = layers.into_iter().map(|ls| ls.into_iter().filter(|x| !x.range).collect()).collect();
            // Where the hull holds more than the ranges do (`n <= 9` and
            // `n >= 21`), each value's range is part of what it says.
            if pol == Variance::Co && (!contiguous(&rs) || known.iter().any(|s| !s.guard.is_empty())) {
                let nat = crate::core::is_nat(&self.g, &base);
                for (ls, r) in others.iter_mut().zip(&rs) {
                    let env = crate::core::Env::from(vec![subj.clone()]);
                    let bounds = super::interval::range_preds(*r, nat).into_iter().map(|(t, text)| Layer { val: eval(&self.g, &env, &t), text: rename_words(&text, &[("n".to_string(), name.clone())]), range: true });
                    ls.splice(0..0, bounds);
                }
            }
            let preds = self.top_preds(cx, &known, others, pol);
            if preds.is_empty() {
                return Some(base);
            }
            // One refinement of `Nat` or `Int`: the range's bounds, then the rest.
            let nat = crate::core::is_nat(&self.g, &base);
            let mut all: Vec<(Tm, String)> = super::interval::range_preds(r, nat).into_iter().map(|(t, text)| (t, rename_words(&text, &[("n".to_string(), name.clone())]))).collect();
            all.extend(preds);
            let base = if nat { self.nat() } else { self.int() };
            return Some(self.alias_over(cx, &name, &base, all));
        }
        let skel = self.join_skeletons(cx, &known, &skels, pol, &name)?;
        let preds = self.top_preds(cx, &known, layers, pol);
        Some(self.alias_over(cx, &name, &skel, preds))
    }

    /// The predicates at a join's top, as terms over `cx` and the subject:
    /// the disjunction of the sides' (`Co`; none if a side has none), or
    /// each side's, under its condition (`Contra`).
    fn top_preds(&self, cx: &Cx, sides: &[&Side], layers: Vec<Vec<Layer>>, pol: Variance) -> Vec<(Tm, String)> {
        let l = cx.lvl() + 1;
        let tm = |v: &Val| quote(&self.g, l, v);
        let mut out: Vec<(Tm, String)> = Vec::new();
        // What every side says holds whichever branch is taken: as it is, once.
        let common: Vec<String> = layers[0].iter().map(|x| x.text.clone()).filter(|t| layers.iter().all(|ls| ls.iter().any(|x| x.text == *t))).collect();
        for x in layers[0].iter().filter(|x| common.contains(&x.text)) {
            if !out.iter().any(|(_, o)| *o == x.text) {
                out.push((tm(&x.val), x.text.clone()));
            }
        }
        let layers: Vec<Vec<Layer>> = layers.into_iter().map(|ls| ls.into_iter().filter(|x| !common.contains(&x.text)).collect()).collect();
        // Nothing else to say: the conditions alone cover every branch.
        if layers.iter().all(|ls| ls.is_empty()) {
            return out;
        }
        match pol {
            Variance::Co => {
                // Each side: its condition, then its predicates. One with
                // neither may be any value: nothing to say.
                let parts: Vec<Vec<(Tm, String)>> = sides
                    .iter()
                    .zip(&layers)
                    .map(|(s, ls)| s.guard.iter().map(|(g, t)| (tm(g), t.clone())).chain(ls.iter().map(|x| (tm(&x.val), x.text.clone()))).collect())
                    .collect();
                if parts.iter().any(|p| p.is_empty()) {
                    return out;
                }
                let mut texts: Vec<String> = Vec::new();
                let mut disj: Option<Tm> = None;
                for p in parts {
                    let text = p.iter().map(|(_, t)| operand(t, &[" or ", " implies "])).collect::<Vec<_>>().join(" and ");
                    if texts.contains(&text) {
                        continue;
                    }
                    texts.push(text);
                    let conj = p.into_iter().map(|(t, _)| t).reduce(|a, b| self.if_tm(a, b, self.bool_lit(false))).expect("a predicate");
                    disj = Some(match disj {
                        None => conj,
                        Some(d) => self.if_tm(d, self.bool_lit(true), conj),
                    });
                }
                out.push((disj.expect("a side"), texts.join(" or ")));
            }
            _ => {
                for (s, ls) in sides.iter().zip(&layers) {
                    let cond = s.guard.iter().map(|(g, _)| tm(g)).reduce(|a, b| self.if_tm(a, b, self.bool_lit(false)));
                    let cond_text = s.guard.iter().map(|(_, t)| operand(t, &[" or ", " implies "])).collect::<Vec<_>>().join(" and ");
                    for x in ls {
                        let (t, text) = match &cond {
                            Some(c) => (self.if_tm(c.clone(), tm(&x.val), self.bool_lit(true)), format!("{} implies {}", operand(&cond_text, &[" implies "]), x.text)),
                            None => (tm(&x.val), x.text.clone()),
                        };
                        if !out.iter().any(|(_, o)| *o == text) {
                            out.push((t, text));
                        }
                    }
                }
            }
        }
        out
    }

    /// `skel` refined by `preds` (terms over `cx` and the subject), an
    /// anonymous alias; `skel` itself if there are none.
    fn alias_over(&mut self, cx: &Cx, subject: &str, skel: &Val, preds: Vec<(Tm, String)>) -> Val {
        if preds.is_empty() {
            return skel.clone();
        }
        let base = quote(&self.g, cx.lvl(), skel);
        let base_text = crate::core::plain(&self.show_val(cx, skel));
        let preds = preds.into_iter().map(|(tm, text)| Pred { tm, text, span: Span::default(), is_post: false, alias: None, via: Default::default() }).collect();
        let t = self.anon_alias(cx, subject, &base_text, base, preds);
        self.eval(cx, &t)
    }

    /// The predicates `ty`'s refinements say of `subject` (named `name` in
    /// their text), through every alias, and the type under them. `None`
    /// for a class's type with a base type (#360) in a meet: its values are
    /// its own, so a parameter of it accepts no others.
    fn layers(&self, cx: &Cx, ty: &Val, subject: &Val, name: &str, pol: Variance) -> Option<(Vec<Layer>, Val)> {
        let mut out = Vec::new();
        let mut v = force_meta(&self.g, ty.clone());
        // However many aliases: unfolding them ends (see `peel`).
        loop {
            if let Some((d, args)) = self.refined_alias(&v) {
                let mut names = self.alias_param_names(cx, d, &args);
                if let Some(x) = self.alias_subject.get(&d) {
                    names.push((x.to_string(), name.to_string()));
                }
                let plain = args.is_empty();
                for p in self.alias_preds.get(&d).cloned().unwrap_or_default() {
                    let mut env = args.clone();
                    env.push(subject.clone());
                    let range = plain && super::interval::subject_range(&p.tm, 0, &|t| self.constant(t)) != Range::ANY;
                    out.push(Layer { val: self.inst_pred(&p, env), text: rename_words(&p.text, &names), range });
                }
            } else if let Some(base) = crate::core::class_type_base(&self.g, &v) {
                if pol != Variance::Co {
                    return None;
                }
                v = force_meta(&self.g, base);
                continue;
            }
            match crate::core::unfold(&self.g, &v) {
                Some(u) => v = force_meta(&self.g, u),
                None => return Some((out, v)),
            }
        }
    }

    /// The join (or meet) of types under their refinements: part by part,
    /// each by its variance; the type itself where they have no parts and
    /// are the same. `name`: the join's subject, which names a function
    /// type's parameter if it has none.
    fn join_skeletons(&mut self, cx: &mut Cx, sides: &[&Side], skels: &[Val], pol: Variance, name: &str) -> Option<Val> {
        let with = |k: usize, ty: &Val| Side { ty: ty.clone(), guard: sides[k].guard.clone() };
        let forced: Vec<Val> = skels.iter().map(|s| self.force(s)).collect();
        match &forced[0] {
            Val::TyCon(t, args) if forced.iter().all(|f| matches!(f, Val::TyCon(u, a) if (u == t || self.g.same_action(*u, *t)) && a.len() == args.len())) => {
                // An action and one that holds a resource (`own (Io a)`):
                // one that may hold one holds one (§8.4).
                let t = match forced.iter().find(|f| matches!(f, Val::TyCon(u, _) if Some(*u) == self.g.well_known.io_once)) {
                    Some(Val::TyCon(u, _)) => u,
                    _ => t,
                };
                let vs = self.variance(*t);
                let mut out = Vec::new();
                for k in 0..args.len() {
                    let parts: Vec<Side> = forced.iter().enumerate().map(|(j, f)| match f {
                        Val::TyCon(_, a) => with(j, &a[k]),
                        _ => unreachable!(),
                    }).collect();
                    out.push(self.join_at(cx, &parts, pol.then(vs.get(k).copied().unwrap_or(Variance::Inv)), None)?);
                }
                Some(Val::TyCon(*t, out.into()))
            }
            Val::TupleTy(xs) if forced.iter().all(|f| matches!(f, Val::TupleTy(ys) if ys.len() == xs.len())) => {
                let mut out = Vec::new();
                for k in 0..xs.len() {
                    let parts: Vec<Side> = forced.iter().enumerate().map(|(j, f)| match f {
                        Val::TupleTy(ys) => with(j, &ys[k]),
                        _ => unreachable!(),
                    }).collect();
                    out.push(self.join_at(cx, &parts, pol, None)?);
                }
                Some(Val::TupleTy(out.into()))
            }
            Val::Pi(_, m, i, ..) if forced.iter().all(|f| matches!(f, Val::Pi(_, n, j, ..) if n == m && j == i)) => {
                let (m, i) = (*m, *i);
                let x = forced.iter().find_map(|f| match f {
                    Val::Pi(x, ..) if x.as_ref() != "_" => Some(x.to_string()),
                    _ => None,
                });
                let x = x.unwrap_or_else(|| name.to_string());
                let doms: Vec<Side> = forced.iter().enumerate().map(|(j, f)| match f {
                    Val::Pi(_, _, _, a, ..) => with(j, a),
                    _ => unreachable!(),
                }).collect();
                let dom = self.join_at(cx, &doms, pol.then(Variance::Contra), Some(&x))?;
                let l = cx.lvl();
                let cods: Vec<Side> = forced.iter().enumerate().map(|(j, f)| match f {
                    Val::Pi(_, _, _, _, c, _) => with(j, &apply_closure(&self.g, c, Val::var(l))),
                    _ => unreachable!(),
                }).collect();
                cx.bind(&x, dom.clone(), Mult::Zero);
                let cod = self.join_at(cx, &cods, pol, None);
                cx.pop();
                let once = forced.iter().any(|f| matches!(f, Val::Pi(.., true)));
                let cod = quote(&self.g, l + 1, &cod?);
                // Named only where its result mentions it, as written types are.
                let mut fv = std::collections::BTreeSet::new();
                crate::core::free_vars(&cod, 0, &mut fv);
                let x = if fv.contains(&0) { x } else { "_".to_string() };
                let pi = Tm::Pi(Rc::from(x.as_str()), m, i, Rc::new(quote(&self.g, l, &dom)), Rc::new(cod), once);
                Some(self.eval(cx, &pi))
            }
            f0 if forced.iter().all(|f| self.applied_pairs(f0, f).is_some()) => {
                // A head of unknown variance (`m` in `m Int`): each argument
                // invariant (§7.5), the same in every branch.
                let (head, args) = self.applied_args(f0)?;
                let mut out = Vec::new();
                for k in 0..args.len() {
                    let parts: Vec<Side> = forced.iter().enumerate().map(|(j, f)| with(j, &self.applied_args(f).expect("checked above").1[k])).collect();
                    out.push(self.join_at(cx, &parts, Variance::Inv, None)?);
                }
                let (Val::Neutral(h, _), Val::Neutral(_, sp)) = (head, f0) else { unreachable!() };
                let sp = sp.iter().zip(out).map(|(e, a)| match e {
                    Elim::App(_, i) => Elim::App(a, *i),
                    _ => unreachable!(),
                });
                Some(Val::Neutral(h, Rc::new(sp.collect())))
            }
            f0 => {
                // No parts: the same type, but for aliases without refinements.
                let same = forced.iter().all(|f| self.same_type(f0, f)) || forced.iter().all(|f| unify(&self.g, cx.lvl(), f0, f).is_ok() && !self.has_refined(cx, f));
                same.then(|| skels[0].clone())
            }
        }
    }
}

/// Is the union of `rs` one range, so that their hull holds no other number?
fn contiguous(rs: &[Range]) -> bool {
    let mut rs = rs.to_vec();
    rs.sort_by_key(|r| r.lo.unwrap_or(i128::MIN));
    let mut hi = rs[0].hi;
    for r in &rs[1..] {
        match (hi, r.lo) {
            (None, _) => return true,
            (Some(h), Some(l)) if l > h.saturating_add(1) => return false,
            _ => hi = r.hi.and_then(|x| hi.map(|h| h.max(x))),
        }
    }
    true
}

/// `text` as an operand where one of `ops` would take it apart:
/// parenthesized if it has one.
fn operand(text: &str, ops: &[&str]) -> String {
    if ops.iter().any(|o| text.contains(o)) && !(text.starts_with('(') && text.ends_with(')')) {
        format!("({text})")
    } else {
        text.to_string()
    }
}

/// A fact as Checkers source: `c` for `c == True`, `not (c)` for `c ==
/// False` (the marks aside), as the facts in scope are shown.
pub fn shown_fact(s: String) -> String {
    let plain = crate::core::plain(&s);
    let lhs = s.rfind(" == ").map(|i| &s[..i]);
    match (plain.ends_with(" == True").then_some(lhs).flatten(), plain.ends_with(" == False").then_some(lhs).flatten()) {
        (Some(t), _) => t.to_string(),
        (_, Some(f)) if f.starts_with('(') => format!("not {f}"),
        (_, Some(f)) => format!("not ({f})"),
        _ => s,
    }
}
