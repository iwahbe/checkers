//! Type equations (#209, SPEC §9.3): `A == B` between two types.
//!
//! - **Wanted.** At each call or construction, a callee's equations at the
//!   use's types (`Wanted`), solved by unification once the types are
//!   known (`solve_wanted`); E0294 if one fails. Two types are equal when
//!   they have one shape and, at each place, their refinements imply each
//!   other: an obligation each way, as in an invariant position
//!   (`Elab::refined_equal`).
//! - **Given.** In a body or a `match` arm, its equations hold (`givens`).
//!   Equal types form classes, each with a representative: a type with no
//!   stuck part (a type parameter, a class's type at a dictionary in scope)
//!   if there is one. Types are compared modulo them (`unify_at`), seen
//!   through them (`force`), and handed to the prover written with them
//!   (`obligation`), so the prover never sees an equation, only what it
//!   says of values: where two types of one class have different
//!   refinements, that they hold of the same values (`teq_facts`). An arm
//!   whose equations contradict that can't occur by the prover's word;
//!   types of different shapes differ by themselves (`contradiction`).

use super::*;
use crate::syntax::ast::{Constraint, Expr, ExprKind};
use crate::syntax::token::Op;
use super::refine::Variance;

/// An equation as written in a signature or a constructor: its sides over
/// the binders then the result (a constructor's: its type's parameters,
/// then its fields).
#[derive(Clone, Debug)]
pub struct TyEq {
    pub lhs: Tm,
    pub rhs: Tm,
    pub text: Text,
    pub span: Span,
}

/// A type equation between a class's types (§9.8): the type it is
/// declared on, and each side's start, a class's type (its name and its
/// field of the dictionary), with the side as written where it goes on
/// through clauses (`Seq.Elem Piece`).
#[derive(Clone, Debug)]
pub struct ClassTeq {
    pub on: String,
    pub sides: [(String, usize, Option<String>); 2],
}

/// An equation of type `tid`'s header, where a signature's parameter's
/// type has the type: its arguments over the signature's binders and
/// result.
#[derive(Clone, Debug)]
pub struct TypeTeq {
    pub tid: TyId,
    pub args: Vec<Tm>,
    pub q: TyEq,
}

/// A type equation a function type's parameter carries (SPEC §9.3): its
/// sides over the alias's parameters then its binder, as a refinement
/// alias's predicates are.
#[derive(Clone, Debug)]
pub struct AliasTeq {
    pub lhs: Tm,
    pub rhs: Tm,
    pub text: Text,
    /// The type whose header's equation it is (`Same`), if not the
    /// function's own.
    pub ty: Option<Text>,
    /// The parameters its text names, each over the same binders.
    pub params: Vec<(String, Tm)>,
    /// As the function type shows it: the arguments given put in.
    pub shown: Text,
}

/// An equation a use must meet, once its types are known.
pub struct Wanted {
    pub lvl: usize,
    pub names: Names,
    pub lhs: Val,
    pub rhs: Val,
    pub span: Span,
    pub text: Text,
    pub kind: WantedKind,
    pub owner: Option<DefId>,
    /// The equations that hold where the use is.
    pub givens: Vec<Given>,
    /// Where the use is: what is known there, for the obligations that the
    /// two sides' refinements imply each other, and whether it is in a
    /// specification.
    pub cx: Cx,
    pub in_spec: bool,
}

pub enum WantedKind {
    /// `callee`'s equation; the parameters it names, at this call.
    Call { callee: Text, params: Vec<(String, Val)> },
    /// An instance's dictionary (`inst`, as its header names it), whose
    /// class's types (each named, at this instance) don't meet the class's
    /// equation; a side through clauses, as written, with its type here.
    Instance { inst: Text, types: Vec<(String, Val)>, through: Vec<(Text, Val)>, label: Text },
    /// Constructor `con` of type `tid`, at the type's arguments `args`; the
    /// parameter the equation fixes, if one side is one; the function it is
    /// an argument of, if any.
    Build { con: Text, tid: TyId, args: Vec<Val>, fixes: Option<(usize, bool)>, taken_by: Option<Text> },
    /// A function `value` (as quoted, or "this function") whose type's parameter `param` carries the
    /// equation, passed where a function is expected that may be called
    /// with any `param` (of which `assumed` hold), by `taken_by` if it is
    /// an argument.
    Passed { value: Text, taken_by: Option<Text>, param: Text, assumed: Vec<Text> },
}

/// An equation that holds in the scope being checked.
#[derive(Clone)]
pub struct Given {
    pub a: Val,
    pub b: Val,
    pub text: Text,
    /// An equation between dictionaries the type equations make
    /// (`clause_dict_teqs`): `a` the instance's, `b` a clause's read. Not
    /// a type's: the prover sees `a` wherever `b` is written.
    pub dict: bool,
}

/// What a class of equal types says of values: the refinements of two of its
/// types, of one shape, hold of the same values.
pub struct TeqFact {
    pub fact: Tm,
    /// The equations that put the two types in the class.
    pub texts: (Text, Text),
}

/// The classes of equal types the givens make: each class's members, its
/// representative's index, and the equation that put each member there.
struct Classes {
    members: Vec<Vec<(Val, Text)>>,
    rep: Vec<usize>,
}

impl Elab {
    /// The sides of `e` if it is a type equation (§9.3): `A == B` where a
    /// side is a type (or a type constructor), by what it is in `cx`, not
    /// by how it is written: `p == (1, 2)` compares values. Each side is
    /// inferred as a trial, so nothing it reports stays.
    pub fn teq_sides_at<'a>(&mut self, cx: &Cx, e: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
        let ExprKind::Binary(Op::EqEq, a, b) = &e.kind else { return None };
        let is_type = |s: &mut Self, x: &Expr| {
            s.trial(|s| {
                let (_, ty) = s.infer(&mut cx.clone(), x);
                let ty = s.force(&ty);
                is_type_former(&quote(&s.g, cx.lvl(), &ty))
            })
        };
        (is_type(self, a) || is_type(self, b)).then_some((&**a, &**b))
    }

    /// Before a signature's names are bound (to find the names a type
    /// equation binds, and those it fixes), `e`'s sides if it may be a type
    /// equation: a side that is a type by how it is written (a type's name,
    /// a class's type `C.Name`, a name the constraints `cs` give the type
    /// `Type` or another kind, a function type, a tuple of types). `teq_sides_at` decides.
    pub fn teq_sides<'a>(&self, cs: &[Constraint], e: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
        let ExprKind::Binary(Op::EqEq, a, b) = &e.kind else { return None };
        (self.type_like(cs, a) || self.type_like(cs, b)).then_some((&**a, &**b))
    }

    fn type_like(&self, cs: &[Constraint], e: &Expr) -> bool {
        let mut h = e;
        while let ExprKind::App(f, _) = &h.kind {
            h = f;
        }
        match &h.kind {
            // `C.Name`: a class's type.
            ExprKind::Field(q, name) if self.class_named(q, None).is_some_and(|t| self.class_defs[&t].types().contains(&name.name)) => true,
            ExprKind::Con(_) | ExprKind::Field(..) => match self.named(h, None, false) {
                Some(Sym::Ty(_)) => true,
                Some(Sym::Def(d)) => is_type_former(&self.g.defs[d.0 as usize].ty),
                _ => false,
            },
            ExprKind::Var(n) => cs.iter().any(|c| match c {
                Constraint::Typed { name, ty, .. } => name.name == *n && super::decls::is_kind(ty),
                _ => false,
            }),
            ExprKind::Arrow(..) => true,
            ExprKind::Tuple(xs) => !xs.is_empty() && xs.iter().all(|x| self.type_like(cs, x)),
            _ => false,
        }
    }

    /// Elaborate a type equation's sides in `cx`, as types, or as type
    /// constructors of one kind (`f == Option`): `None` (with E0295) if one
    /// side is a type parameter the other contains.
    pub fn elab_teq(&mut self, cx: &mut Cx, e: &Expr, a: &Expr, b: &Expr) -> Option<(Tm, Tm)> {
        let (l, lk) = self.elab_type_former(cx, a, true);
        let (r, rk) = self.elab_type_former(cx, b, true);
        if !matches!(lk, Val::Error) && !matches!(rk, Val::Error) {
            self.unify_at(cx, &lk, &rk, b.span, "this");
        }
        let (lv, rv) = (self.eval(cx, &l), self.eval(cx, &r));
        for (x, y, xs) in [(&lv, &rv, a), (&rv, &lv, b)] {
            if let Val::Neutral(Head::Var(v), sp) = force_meta(&self.g, x.clone()) {
                let inside = crate::core::zonk_metas(&self.g, cx.lvl(), &quote(&self.g, cx.lvl(), y));
                if sp.is_empty() && !matches!(force_meta(&self.g, y.clone()), Val::Neutral(Head::Var(w), _) if w == v) && mentions_level(&inside, cx.lvl(), v) {
                    let text = self.src_marked(cx, e.span, true);
                    let name = self.src_marked(cx, xs.span, true);
                    self.err(
                        Diagnostic::error("E0295", text!("`{text}` can't hold: `{name}` would contain itself"), e.span)
                            .with_label(text!("no type is equal to a type it is part of")),
                    );
                    return None;
                }
            }
        }
        Some((l, r))
    }

    /// E0296: a type equation where it can only be promised.
    pub fn teq_promised(&mut self, e: &Expr, what: &'static str) {
        let d = Diagnostic::error("E0296", wording(what), e.span);
        let d = if what.contains("assumed") { d.with_help(text!("state it as a constraint on a parameter")) } else { d };
        self.err(d);
    }

    // ── given ───────────────────────────────────────────────────────────

    /// Are `a` and `b` one type by how each is built, refinements included:
    /// the same constructors, the same aliases at the same arguments? False
    /// if unsure: two refinements that imply each other are written
    /// differently, and are the prover's to compare. No unknown is solved
    /// and no equation in scope is used.
    fn identical(&self, a: &Val, b: &Val) -> bool {
        // Every part, however deep: a worklist. A function type's result
        // is compared under its binder, at a level no local reaches.
        let mut work = vec![(usize::MAX / 2, a.clone(), b.clone())];
        while let Some((lvl, a, b)) = work.pop() {
            if self.same_type(&a, &b) {
                continue;
            }
            let (a, b) = (self.peel_aliases(&a), self.peel_aliases(&b));
            match (self.refined_alias(&a), self.refined_alias(&b)) {
                (Some((d1, x1)), Some((d2, x2))) if d1 == d2 && x1.len() == x2.len() => {
                    work.extend(x1.into_iter().zip(x2).map(|(x, y)| (lvl, x, y)));
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            match (force(&self.g, a), force(&self.g, b)) {
                (Val::TyCon(t1, x1), Val::TyCon(t2, x2)) if t1 == t2 && x1.len() == x2.len() => {
                    work.extend(x1.iter().zip(x2.iter()).map(|(x, y)| (lvl, x.clone(), y.clone())));
                }
                (Val::Con(c1, x1), Val::Con(c2, x2)) if c1 == c2 && x1.len() == x2.len() => {
                    work.extend(x1.iter().zip(x2.iter()).map(|(x, y)| (lvl, x.clone(), y.clone())));
                }
                (Val::Pi(_, m1, i1, a1, c1, o1), Val::Pi(_, m2, i2, a2, c2, o2)) if m1 == m2 && i1 == i2 && o1 == o2 => {
                    work.push((lvl + 1, apply_closure(&self.g, &c1, Val::var(lvl)), apply_closure(&self.g, &c2, Val::var(lvl))));
                    work.push((lvl, (*a1).clone(), (*a2).clone()));
                }
                (Val::Lit(l1), Val::Lit(l2)) if l1 == l2 => {}
                (x @ Val::Lam(..), y @ Val::Lam(..)) => work.extend(self.applied_to_any(&x, &y, Val::var(lvl)).map(|(x, y)| (lvl + 1, x, y))),
                (x, y) => match self.applied_pairs(&x, &y) {
                    Some((_, args)) => work.extend(args.into_iter().map(|(x, y)| (lvl, x, y))),
                    None if self.same_type(&x, &y) => {}
                    None => return false,
                },
            }
        }
        true
    }

    /// Are `a` and `b` one shape: the same type once every refinement in
    /// them is dropped? False if unsure (a part that isn't known is one
    /// shape with itself alone). No equation in scope is used.
    fn one_shape(&self, a: &Val, b: &Val) -> bool {
        let seen = |v: &Val| self.peel_aliases(v);
        let mut work = vec![(usize::MAX / 2, a.clone(), b.clone())];
        while let Some((lvl, a, b)) = work.pop() {
            let (a, b) = (self.unrefined_by(seen(&a), &seen), self.unrefined_by(seen(&b), &seen));
            if self.same_type(&a, &b) {
                continue;
            }
            match (force(&self.g, a), force(&self.g, b)) {
                (Val::TyCon(t1, x1), Val::TyCon(t2, x2)) if t1 == t2 && x1.len() == x2.len() => {
                    work.extend(x1.iter().zip(x2.iter()).map(|(x, y)| (lvl, x.clone(), y.clone())));
                }
                (Val::Pi(_, _, _, a1, c1, _), Val::Pi(_, _, _, a2, c2, _)) => {
                    work.push((lvl + 1, apply_closure(&self.g, &c1, Val::var(lvl)), apply_closure(&self.g, &c2, Val::var(lvl))));
                    work.push((lvl, (*a1).clone(), (*a2).clone()));
                }
                (x @ Val::Lam(..), y @ Val::Lam(..)) => work.extend(self.applied_to_any(&x, &y, Val::var(lvl)).map(|(x, y)| (lvl + 1, x, y))),
                (x, y) => match self.applied_pairs(&x, &y) {
                    Some((_, args)) => work.extend(args.into_iter().map(|(x, y)| (lvl, x, y))),
                    None if self.identical(&x, &y) => {}
                    None => return false,
                },
            }
        }
        true
    }

    /// `identical`, but for refinements at their tops.
    fn same_plain(&self, a: &Val, b: &Val) -> bool {
        self.same_type(&force(&self.g, a.clone()), &force(&self.g, b.clone()))
    }

    /// Does `v` have no stuck part: no type parameter, no class's type at a
    /// dictionary in scope, nothing unknown, no call that doesn't unfold (a
    /// sealed or `partial` definition's)?
    fn ground(&self, v: &Val) -> bool {
        let t = quote(&self.g, 1 << 20, v);
        if crate::core::max_var(&t).is_some() || has_meta(&t) {
            return false;
        }
        // Every part, however deep, as far as it unfolds: a worklist. A
        // function type's result under its binder, a local that is no stuck
        // part (the binder's own).
        let mut work = vec![(1usize << 20, v.clone())];
        while let Some((lvl, v)) = work.pop() {
            match force(&self.g, v) {
                Val::Neutral(Head::Var(_), sp) if sp.is_empty() => {}
                Val::Neutral(..) => return false,
                Val::TyCon(_, xs) | Val::Con(_, xs) => {
                    work.extend(xs.iter().map(|x| (lvl, x.clone())));
                }
                Val::Pi(_, _, _, a, c, _) => {
                    work.push((lvl + 1, apply_closure(&self.g, &c, Val::var(lvl))));
                    work.push((lvl, (*a).clone()));
                }
                _ => {}
            }
        }
        true
    }

    /// How many locals `v` is over: one more than the last it mentions.
    pub(super) fn locals_end(&self, v: &Val) -> usize {
        // Quoted at one level deeper than any here, as in `rep_tm`.
        let at = 1 << 20;
        let mut used = Vec::new();
        super::free_levels_pub(&quote(&self.g, at, v), at, 0, &mut used);
        used.iter().max().map_or(0, |l| l + 1)
    }

    /// The classes the equations `givens` make.
    fn eq_classes(&self, givens: &[Given]) -> Classes {
        let mut members: Vec<Vec<(Val, Text)>> = Vec::new();
        let find = |members: &Vec<Vec<(Val, Text)>>, v: &Val| members.iter().position(|c| c.iter().any(|(m, _)| self.identical(m, v)));
        for g in givens.iter().filter(|g| !g.dict) {
            let (ia, ib) = (find(&members, &g.a), find(&members, &g.b));
            match (ia, ib) {
                (Some(i), Some(j)) if i != j => {
                    let (lo, hi) = (i.min(j), i.max(j));
                    let moved = members.remove(hi);
                    members[lo].extend(moved);
                }
                (Some(_), Some(_)) => {}
                (Some(i), None) => members[i].push((g.b.clone(), g.text.clone())),
                (None, Some(j)) => members[j].push((g.a.clone(), g.text.clone())),
                (None, None) => members.push(vec![(g.a.clone(), g.text.clone()), (g.b.clone(), g.text.clone())]),
            }
        }
        // Without one, the member over the fewest locals (the first written
        // of those): every local it mentions is bound before any other
        // member's last, so it is in scope wherever a member is (a local's
        // type is over the locals before it).
        let rep = members
            .iter()
            .map(|c| c.iter().position(|(m, _)| self.ground(m)).unwrap_or_else(|| (0..c.len()).min_by_key(|&k| self.locals_end(&c[k].0)).unwrap_or(0)))
            .collect();
        Classes { members, rep }
    }

    /// The representative of `v`'s class, if `v` is a member that isn't it.
    pub fn rep_of(&self, v: &Val) -> Option<Val> {
        self.rep_of_in(&self.givens, v)
    }

    /// `rep_of`, with the equations `givens` in scope.
    fn rep_of_in(&self, givens: &[Given], v: &Val) -> Option<Val> {
        if givens.is_empty() {
            return None;
        }
        let cs = self.eq_classes(givens);
        for (c, &r) in cs.members.iter().zip(&cs.rep) {
            let rep = &c[r].0;
            if c.iter().enumerate().any(|(k, (m, _))| k != r && self.identical(m, v)) && !self.identical(rep, v) {
                // A type of the representative's shape stays itself: its own
                // refinement would be lost, and `teq_facts` say that the
                // two are one type.
                if self.one_shape(rep, v) {
                    return None;
                }
                return Some(rep.clone());
            }
        }
        None
    }

    /// Each type in the equations in scope that has a representative, and it.
    pub fn rep_pairs(&self) -> Vec<(Val, Val)> {
        self.rep_pairs_in(&self.givens)
    }

    /// `rep_pairs`, with the equations `givens` in scope.
    pub fn rep_pairs_in(&self, givens: &[Given]) -> Vec<(Val, Val)> {
        if givens.is_empty() {
            return Vec::new();
        }
        let cs = self.eq_classes(givens);
        let mut out = Vec::new();
        for (c, &r) in cs.members.iter().zip(&cs.rep) {
            for (k, (m, _)) in c.iter().enumerate() {
                if k != r && !self.one_shape(&c[r].0, m) {
                    out.push((m.clone(), c[r].0.clone()));
                }
            }
        }
        out
    }

    /// The same type, after unfolding at their heads (no unknown solved).
    pub fn same_type_forced(&self, a: &Val, b: &Val) -> bool {
        self.same_plain(a, b)
    }

    /// Two equations in scope that can't both hold: their texts.
    pub fn contradiction(&self) -> Option<(Text, Text)> {
        let cs = self.eq_classes(&self.givens);
        for c in &cs.members {
            for (k, (x, tx)) in c.iter().enumerate() {
                for (y, ty) in &c[k + 1..] {
                    if self.apart_by(x, y, &|v| self.peel(v)) {
                        let (a, b) = if tx == ty { (tx.clone(), tx.clone()) } else { (tx.clone(), ty.clone()) };
                        return Some((a, b));
                    }
                }
            }
        }
        None
    }

    /// Are `a` and `b` known to differ by their shapes, whatever their
    /// unknown parts are? Only where both have a known form there and the
    /// forms differ: two type constructors, a tuple of another length, a
    /// function type and a type constructor, two literals, two constructors.
    /// A refinement is no part of the shape: `Nat` and `Int` may be equal as
    /// far as their shapes go, and whether their refinements are is the
    /// prover's to say (`teq_facts`). A part with no known form (a type
    /// parameter, an unknown, a sealed or `partial` definition's call, a
    /// class's type at a dictionary) may be anything, so it differs from
    /// nothing. Not equal (`exact`) is weaker: a sealed call isn't known
    /// equal to `Int`, nor known to differ.
    pub fn apart(&self, a: &Val, b: &Val) -> bool {
        self.apart_by(a, b, &|v| self.peel_aliases(v))
    }

    /// `apart`, each part seen as `seen` gives it, but the whole types as
    /// they are: an equation's side would be seen as the other.
    fn apart_by(&self, a: &Val, b: &Val, seen: &dyn Fn(&Val) -> Val) -> bool {
        // Every part, however deep: a worklist. A function type's result is
        // compared under its binder at a level no local reaches: a local is
        // never apart from anything, so the level can't make two apart.
        let fresh = usize::MAX / 2;
        let mut work = vec![(fresh, a.clone(), b.clone())];
        let mut top = true;
        while let Some((lvl, a, b)) = work.pop() {
            let at = |v: &Val| if top { self.peel_aliases(v) } else { seen(v) };
            let (pa, pb) = (self.unrefined_by(at(&a), seen), self.unrefined_by(at(&b), seen));
            top = false;
            if self.based_class_type(&pa) || self.based_class_type(&pb) {
                continue;
            }
            match (force(&self.g, pa), force(&self.g, pb)) {
                (Val::TyCon(t1, x1), Val::TyCon(t2, x2)) => {
                    if t1 != t2 || x1.len() != x2.len() {
                        return true;
                    }
                    work.extend(x1.iter().zip(x2.iter()).map(|(x, y)| (lvl, x.clone(), y.clone())));
                }
                (Val::Pi(_, _, _, a1, c1, _), Val::Pi(_, _, _, a2, c2, _)) => {
                    work.push((lvl + 1, apply_closure(&self.g, &c1, Val::var(lvl)), apply_closure(&self.g, &c2, Val::var(lvl))));
                    work.push((lvl, (*a1).clone(), (*a2).clone()));
                }
                (Val::Con(c1, x1), Val::Con(c2, x2)) => {
                    if c1 != c2 || x1.len() != x2.len() {
                        return true;
                    }
                    work.extend(x1.iter().zip(x2.iter()).map(|(x, y)| (lvl, x.clone(), y.clone())));
                }
                (Val::Lit(l1), Val::Lit(l2)) => {
                    if l1 != l2 {
                        return true;
                    }
                }
                (Val::Univ(u1), Val::Univ(u2)) => {
                    if u1 != u2 {
                        return true;
                    }
                }
                (x, y) => {
                    // Two types of different known forms.
                    if self.type_form(&x).zip(self.type_form(&y)).is_some_and(|(f, g)| f != g) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// `v`, already seen, without the refinements at its top: what each
    /// refines, seen as `seen` gives it.
    fn unrefined_by(&self, mut v: Val, seen: &dyn Fn(&Val) -> Val) -> Val {
        while self.refined_alias(&v).is_some() {
            match unfold(&self.g, &v) {
                Some(u) => v = seen(&u),
                None => break,
            }
        }
        v
    }

    /// What the equations in scope say of values (SPEC §9.3): equal types
    /// have, at each place, refinements that hold of the same values, so
    /// where two types of a class have different ones, `forall x, p x == q
    /// x`. A fact for each such place, over `lvl` locals.
    pub fn teq_facts(&self, lvl: usize) -> Vec<TeqFact> {
        if self.givens.is_empty() {
            return Vec::new();
        }
        let mut out: Vec<TeqFact> = Vec::new();
        for c in &self.eq_classes(&self.givens).members {
            for (k, (x, tx)) in c.iter().enumerate() {
                for (y, ty) in &c[k + 1..] {
                    let mut facts = Vec::new();
                    self.same_values(lvl, x, y, &mut facts);
                    for fact in facts {
                        if !out.iter().any(|f| crate::core::tm_eq(&f.fact, &fact)) {
                            out.push(TeqFact { fact, texts: (tx.clone(), ty.clone()) });
                        }
                    }
                }
            }
        }
        out
    }

    /// Each place where `a` and `b`, over `lvl` locals, have different
    /// refinements, as the fact that they hold of the same values
    /// (`Prim::SameValues`). Only where the shapes are known to be one: a
    /// type parameter, or a type constructor parameter's argument (`f` may
    /// ignore it), says nothing.
    fn same_values(&self, lvl: usize, a: &Val, b: &Val, out: &mut Vec<Tm>) {
        type Binders = Vec<(crate::core::Name, Tm)>;
        let mut work: Vec<(Binders, Val, Val)> = vec![(Vec::new(), a.clone(), b.clone())];
        let mut top = true;
        while let Some((binders, a, b)) = work.pop() {
            let l = lvl + binders.len();
            // The whole types as they are: seen by the equations, each is
            // the other.
            let seen = |v: &Val| self.peel(v);
            let (pa, pb) = if top { (self.peel_aliases(&a), self.peel_aliases(&b)) } else { (seen(&a), seen(&b)) };
            top = false;
            if self.identical(&pa, &pb) {
                continue;
            }
            let (ba, bb) = (self.unrefined_by(pa.clone(), &seen), self.unrefined_by(pb.clone(), &seen));
            let (fa, fb) = (force(&self.g, ba.clone()), force(&self.g, bb.clone()));
            let one_shape = match (&fa, &fb) {
                (Val::TyCon(t1, x1), Val::TyCon(t2, x2)) => t1 == t2 && x1.len() == x2.len(),
                (Val::Pi(..), Val::Pi(..)) => true,
                _ => self.identical(&ba, &bb),
            };
            if !one_shape {
                continue;
            }
            if let (Some((x, p)), Some((_, q))) = (self.holds_of(l, &pa, &pb), self.holds_of(l, &pb, &pa)) {
                let says = match (p, q) {
                    (Some(p), Some(q)) => Some(Tm::PrimApp(Prim::Eq, vec![p, q], crate::core::Pos::NONE)),
                    (p, q) => p.or(q),
                };
                if let Some(says) = says {
                    let over = |body: Tm, (x, dom): (crate::core::Name, Tm)| Tm::Pi(x, Mult::Many, Icit::Expl, Rc::new(dom), Rc::new(body), Arrow::Fn);
                    let all = std::iter::once((x, quote(&self.g, l, &ba))).chain(binders.iter().rev().cloned()).fold(says, over);
                    out.push(Tm::PrimApp(Prim::SameValues, vec![all], crate::core::Pos::NONE));
                }
            }
            match (fa, fb) {
                (Val::TyCon(_, x1), Val::TyCon(_, x2)) => {
                    work.extend(x1.iter().zip(x2.iter()).rev().map(|(x, y)| (binders.clone(), x.clone(), y.clone())));
                }
                (Val::Pi(x, _, _, a1, c1, _), Val::Pi(_, _, _, a2, c2, _)) => {
                    let mut under = binders.clone();
                    under.push((x, quote(&self.g, l, &a1)));
                    work.push((under, apply_closure(&self.g, &c1, Val::var(l)), apply_closure(&self.g, &c2, Val::var(l))));
                    work.push((binders, (*a1).clone(), (*a2).clone()));
                }
                _ => {}
            }
        }
    }

    /// What a value of `v`, already seen, satisfies by the refinements at its top, as a
    /// term over `l` locals and the value (none: `None`), and the value's
    /// name, which is `other`'s where `v` gives none. `None` where that isn't
    /// all they ask: a function type's parameter's type equations.
    fn holds_of(&self, l: usize, v: &Val, other: &Val) -> Option<(crate::core::Name, Option<Tm>)> {
        let mut link = v.clone();
        let mut chain = Vec::new();
        let subject = |v: &Val| self.refined_alias(v).and_then(|(d, _)| self.g.alias_subject.get(&d).cloned());
        let name = subject(&link).or_else(|| subject(other)).unwrap_or_else(|| Rc::from("x"));
        // `alias_chain` follows an alias's own definition; a base that is a
        // type equal to another here is seen as it.
        while let Some((d, args)) = self.refined_alias(&link) {
            if self.alias_teqs.contains_key(&d) {
                return None;
            }
            chain.push((d, args));
            match unfold(&self.g, &link) {
                Some(u) => link = self.peel(&u),
                None => break,
            }
        }
        let mut says: Option<Tm> = None;
        // The base's first, as later ones may rely on them: `p and q`, `q`
        // only where `p` holds.
        for (d, args) in &chain {
            for p in self.alias_preds.get(d).into_iter().flatten().rev() {
                let mut env = args.clone();
                env.push(Val::var(l));
                let p = quote(&self.g, l + 1, &self.fact_pred(p, env));
                says = Some(match says {
                    Some(rest) => self.if_tm(p, rest, self.bool_lit(false)),
                    None => p,
                });
            }
        }
        Some((name, says))
    }

    /// The form of a type whose head is known: 0 a type constructor's, 1 a
    /// tuple's, 2 a function type's, 3 a universe.
    fn type_form(&self, v: &Val) -> Option<u8> {
        match v {
            Val::TyCon(..) => Some(0),
            Val::Pi(..) => Some(2),
            Val::Univ(_) => Some(3),
            _ => None,
        }
    }

    /// Do the equations in scope say that `a` and `b` are one type?
    pub fn equal_here(&self, a: &Val, b: &Val) -> bool {
        !self.givens.is_empty()
            && self.eq_classes(&self.givens).members.iter().any(|c| {
                let has = |v: &Val| c.iter().any(|(m, _)| self.identical(m, v));
                has(a) && has(b)
            })
    }

    /// `v`, over `lvl` locals, with each type in it that has a
    /// representative written as it.
    pub fn rep_deep(&self, lvl: usize, v: &Val) -> Val {
        self.rep_deep_in(&self.givens, lvl, v)
    }

    /// `rep_deep`, with the equations `givens` in scope.
    pub fn rep_deep_in(&self, givens: &[Given], lvl: usize, v: &Val) -> Val {
        self.rep_deep_in_as(givens, lvl, v, false)
    }

    /// `rep_deep_in`; of a fact (`fact`), as stated (`Elab::stated`).
    pub fn rep_deep_in_as(&self, givens: &[Given], lvl: usize, v: &Val, fact: bool) -> Val {
        if givens.is_empty() {
            return v.clone();
        }
        let t = quote(&self.g, lvl, v);
        let t = self.rep_tm(givens, lvl, &t);
        let env = (0..lvl).map(Val::var).collect::<crate::core::Env>();
        if fact {
            self.stated(|| eval(&self.g, &env, &t))
        } else {
            eval(&self.g, &env, &t)
        }
    }

    fn rep_tm(&self, givens: &[Given], lvl: usize, t: &Tm) -> Tm {
        if !matches!(t, Tm::Lit(_) | Tm::Univ(_) | Tm::Error) {
            let env = (0..lvl).map(Val::var).collect::<crate::core::Env>();
            let v = eval(&self.g, &env, t);
            if let Some(r) = self.rep_of_in(givens, &v) {
                return quote(&self.g, lvl, &r);
            }
            // A clause's dictionary read where the instance is known: the
            // same when written the same, as a dictionary in scope is
            // matched (`find_dict_in`).
            if matches!(v, Val::Neutral(..)) && givens.iter().any(|g| g.dict) {
                // Compared at one level deeper than any here, so that each
                // is written over the same variables.
                let at = 1 << 20;
                let shown = format!("{:?}", quote(&self.g, at, &v));
                // Only an instance in scope here: the read is the same
                // dictionary, and a local's type is over the locals before
                // it.
                if let Some(g) = givens.iter().find(|g| g.dict && format!("{:?}", quote(&self.g, at, &g.b)) == shown && self.locals_end(&g.a) <= lvl) {
                    return quote(&self.g, lvl, &g.a);
                }
            }
        }
        t.map_sub(|x, k| self.rep_tm(givens, lvl + k, x))
    }

    /// Assume equations `eqs` (each the two sides and its text) for the
    /// scope; how many givens there were, to restore.
    pub fn assume_teqs(&mut self, eqs: Vec<(Val, Val, Text)>) -> usize {
        let n = self.givens.len();
        for (a, b, text) in eqs {
            self.givens.push(Given { a, b, text, dict: false });
        }
        n
    }

    /// `assume_teqs`, with what they say of values (`teq_facts`) a fact in
    /// `cx`, but for what the equations in scope already say.
    pub fn assume_teqs_in(&mut self, cx: &mut Cx, eqs: Vec<(Val, Val, Text)>) -> usize {
        if eqs.is_empty() {
            return self.givens.len();
        }
        let before = self.teq_facts(cx.lvl());
        let n = self.assume_teqs(eqs);
        for f in self.teq_facts(cx.lvl()) {
            if !before.iter().any(|b| crate::core::tm_eq(&b.fact, &f.fact)) {
                let v = self.fact(cx, &f.fact);
                cx.assume(v);
            }
        }
        n
    }

    /// Assume equations between dictionaries (`Given::dict`), each the
    /// instance's, a clause's read and its text.
    pub fn assume_dict_teqs(&mut self, eqs: Vec<(Val, Val, Text)>) {
        for (a, b, text) in eqs {
            self.givens.push(Given { a, b, text, dict: true });
        }
    }

    // ── wanted ──────────────────────────────────────────────────────────

    /// Equal by how they are written, refinements included: two types that
    /// unify, compared without unfolding a refinement alias. For deciding a
    /// type parameter, which goes by aliases (SPEC §9.3); whether an
    /// equation holds is `refined_equal`.
    pub fn exact(&self, lvl: usize, a: &Val, b: &Val) -> bool {
        if unify(&self.g, lvl, a, b).is_err() {
            return false;
        }
        // Every part, however deep: a worklist.
        let mut work = vec![(lvl, a.clone(), b.clone())];
        while let Some((lvl, a, b)) = work.pop() {
            let (pa, pb) = (self.peel(&a), self.peel(&b));
            match (self.refined_alias(&pa), self.refined_alias(&pb)) {
                (Some((d1, x1)), Some((d2, x2))) => {
                    if d1 != d2 || x1.len() != x2.len() {
                        return false;
                    }
                    work.extend(x1.iter().zip(&x2).map(|(x, y)| (lvl, x.clone(), y.clone())));
                    continue;
                }
                (Some(_), None) | (None, Some(_)) => return false,
                _ => {}
            }
            match (force(&self.g, pa), force(&self.g, pb)) {
                (Val::TyCon(t1, x1), Val::TyCon(t2, x2)) => {
                    if t1 != t2 {
                        return false;
                    }
                    work.extend(x1.iter().zip(x2.iter()).map(|(x, y)| (lvl, x.clone(), y.clone())));
                }
                (Val::Pi(_, _, _, a1, c1, _), Val::Pi(_, _, _, a2, c2, _)) => {
                    work.push((lvl + 1, apply_closure(&self.g, &c1, Val::var(lvl)), apply_closure(&self.g, &c2, Val::var(lvl))));
                    work.push((lvl, (*a1).clone(), (*a2).clone()));
                }
                (x, y) => {
                    work.extend(self.applied_to_any(&x, &y, Val::var(lvl)).map(|(x, y)| (lvl + 1, x, y)));
                    if let Some((_, args)) = self.applied_pairs(&x, &y) {
                        work.extend(args.into_iter().map(|(x, y)| (lvl, x, y)));
                    }
                }
            }
        }
        true
    }

    /// The equations of `d` (a function) or `c` (a constructor) at a use,
    /// whatever its arity, as a value or partly applied too: wanted, solved
    /// once the use's types are known. Those about arguments not given yet
    /// are wanted where they are given.
    pub fn want_call_teqs(&mut self, cx: &Cx, d: DefId, call: &Tm, args: &[Rc<Tm>], span: Span) {
        let Some(spec) = self.specs.get(&d) else { return };
        if spec.teqs.is_empty() && spec.ty_teqs.is_empty() {
            return;
        }
        let n = spec.n_binders;
        let given = args.len().min(n);
        let ty_teqs: Vec<TypeTeq> = spec.ty_teqs.iter().filter(|t| !t.args.iter().any(|a| mentions_from(a, n + 1, given))).cloned().collect();
        let names = spec.binder_names.clone();
        let teqs: Vec<TyEq> = spec.teqs.iter().filter(|q| !about_missing(q, &names[given.min(names.len())..])).cloned().collect();
        let mut env: Vec<Val> = args[..given].iter().map(|a| self.eval(cx, a)).collect();
        env.extend((given..n).map(missing));
        env.push(self.eval(cx, call)); // the result slot; equations don't mention it
        // Its parameters' types' equations, as if it had written them: an
        // argument needn't hold a value of the type (`[]`, `None`).
        for t in ty_teqs {
            let at: Vec<Val> = t.args.iter().map(|a| self.inst_tm(a, &env)).collect();
            self.want_type_teq(cx, t.tid, &at, &t.q, span);
        }
        let callee = self.named_def(d);
        for q in teqs {
            let params = names
                .iter()
                .enumerate()
                .filter(|(_, n)| crate::core::mentions_name(&q.text, n))
                .map(|(k, n)| (n.to_string(), env[k].clone()))
                .collect();
            let (lhs, rhs) = (self.inst_tm(&q.lhs, &env), self.inst_tm(&q.rhs, &env));
            self.wanted.push(Wanted {
                lvl: cx.lvl(),
                names: cx.names(),
                cx: cx.clone(),
                in_spec: self.in_spec > 0,
                lhs,
                rhs,
                span,
                text: q.text.clone(),
                kind: WantedKind::Call { callee: callee.clone(), params },
                owner: self.cur_fn,
                givens: self.givens.clone(),
            });
        }
    }

    /// The equations of the function `ft` uses (its name, with the implicit
    /// arguments the call gives it) that mention only those: each side at
    /// this call, over its unknowns. A type parameter they are about is
    /// decided with the arguments (`decide_by_teqs`, SPEC §9.3).
    pub fn call_teqs(&self, cx: &Cx, ft: &Tm) -> Vec<(Val, Val)> {
        let (h, args) = ft.spine();
        let Tm::Def(d) = h else { return Vec::new() };
        let Some(spec) = self.specs.get(d) else { return Vec::new() };
        if spec.teqs.is_empty() {
            return Vec::new();
        }
        let n = spec.n_binders;
        let given = args.len().min(n);
        let names = &spec.binder_names;
        let teqs: Vec<&TyEq> = spec.teqs.iter().filter(|q| !about_missing(q, &names[given.min(names.len())..])).collect();
        let mut env: Vec<Val> = args[..given].iter().map(|a| self.eval(cx, a)).collect();
        env.extend((given..=n).map(missing));
        teqs.into_iter().map(|q| (self.inst_tm(&q.lhs, &env), self.inst_tm(&q.rhs, &env))).collect()
    }

    /// The type a call's type parameter `m` (`app`: the unknown as the
    /// call's types have it) is decided as, which its arguments give as
    /// `j`, with the call's equations `teqs` (SPEC §9.3): the least type
    /// above `j` at which those about `m` hold. That is `j` where they hold
    /// of it, or where they need more than refinements of it changed (E0294
    /// reports them there); else `j` with the types they decide in place of
    /// its refinements, at its top and where a type constructor is
    /// covariant (a `List String` for a `List Name`, under `Seq.Elem t ==
    /// String`). The equations are tried on copies of `m` and of the
    /// dictionaries they read, so nothing is decided but the type returned.
    pub fn decide_by_teqs(&mut self, cx: &Cx, m: MetaId, app: &Tm, j: Val, teqs: &[(Val, Val)]) -> Val {
        let lvl = cx.lvl();
        let mine: Vec<(Tm, Tm)> = teqs
            .iter()
            .map(|(a, b)| (quote(&self.g, lvl, a), quote(&self.g, lvl, b)))
            .filter(|(a, b)| mentions_meta(a, m) || mentions_meta(b, m))
            .collect();
        if mine.is_empty() {
            return j;
        }
        let Some((s, base)) = self.widenable(cx, &j) else { return j };
        let mark = self.mark();
        // Of a sequence not decided yet, as a `List`: its elements' type is
        // the same (§9.8).
        let at = match (crate::core::undecided(&self.g, &self.force(&s)), self.g.well_known.list) {
            (Some((_, elem)), Some(list)) => self.ty_val(Some(list), vec![elem]),
            _ => s.clone(),
        };
        let r = self.teqs_at(cx, m, app, &at, &mine);
        self.rollback(&mark);
        self.ctx_missing = None;
        self.eq_missing = None;
        if !r || unify(&self.g, lvl, &s, &j).is_err() || self.exact(lvl, &s, &base) || !self.above(cx, &s, &j) {
            return j;
        }
        s
    }

    /// Do the equations `eqs` about `m` hold, by unification, with `m`
    /// (applied as `app`) as `s`? Tried on copies of `m` and of the
    /// dictionaries the equations read, found for `s`.
    fn teqs_at(&mut self, cx: &Cx, m: MetaId, app: &Tm, s: &Val, eqs: &[(Tm, Tm)]) -> bool {
        let lvl = cx.lvl();
        let m2 = self.g.fresh_meta();
        let at = self.eval(cx, &rename_metas(app, &[(m, m2)]));
        if unify(&self.g, lvl, &at, s).is_err() {
            return false;
        }
        let mut renames = vec![(m, m2)];
        for (a, b) in eqs {
            let mut ms = HashSet::new();
            crate::core::metas_in(a, &mut ms);
            crate::core::metas_in(b, &mut ms);
            let mut ms: Vec<MetaId> = ms.into_iter().filter(|d| self.g.meta(*d).is_none()).collect();
            ms.sort_by_key(|d| d.0);
            for d in ms {
                if renames.iter().any(|(x, _)| *x == d) {
                    continue;
                }
                let req = self.inst_reqs.iter().find(|r| matches!(force_meta(&self.g, r.meta.clone()), Val::Neutral(Head::Meta(x), _) if x == d)).cloned();
                let Some(r) = req else { continue };
                let tys: Vec<Val> = r
                    .tys
                    .iter()
                    .map(|t| eval(&self.g, &self.g.id_env(r.lvl), &rename_metas(&quote(&self.g, r.lvl, t), &renames)))
                    .collect();
                let Ok(dict) = self.find_dict(&r, r.class, &tys, &mut Vec::new()) else { return false };
                let d2 = self.g.fresh_meta();
                let at = eval(&self.g, &self.g.id_env(r.lvl), &rename_metas(&quote(&self.g, r.lvl, &r.meta), &[(d, d2)]));
                if unify(&self.g, r.lvl, &at, &eval(&self.g, &self.g.id_env(r.lvl), &dict)).is_err() {
                    return false;
                }
                renames.push((d, d2));
            }
        }
        let env = (0..lvl).map(Val::var).collect::<crate::core::Env>();
        for (a, b) in eqs {
            let (a, b) = (rename_metas(a, &renames), rename_metas(b, &renames));
            let (l, r) = (eval(&self.g, &env, &self.reduce_assoc(lvl, &a)), eval(&self.g, &env, &self.reduce_assoc(lvl, &b)));
            if self.class_type_pending(&l) || self.class_type_pending(&r) || unify(&self.g, lvl, &l, &r).is_err() {
                return false;
            }
        }
        true
    }

    /// `ty` with what a type equation may decide in place of its
    /// refinements made unknown: the refinements at its top dropped, and
    /// each argument where a type constructor is covariant, and each
    /// tuple's item, a fresh unknown. With it, `ty` without the refinements
    /// at its top. `None` where there is nothing to replace.
    fn widenable(&mut self, cx: &Cx, ty: &Val) -> Option<(Val, Val)> {
        let mut base = self.peel(ty);
        let mut stripped = false;
        while self.refined_alias(&base).is_some() {
            match crate::core::unfold(&self.g, &base) {
                Some(u) => {
                    base = self.peel(&u);
                    stripped = true;
                }
                None => break,
            }
        }
        let open = match self.force(&base) {
            Val::TyCon(t, args) => {
                let vs = self.variance(t);
                let mut any = false;
                let args: Vec<Val> = args
                    .iter()
                    .enumerate()
                    .map(|(k, a)| {
                        if vs.get(k) == Some(&Variance::Co) {
                            any = true;
                            self.fresh_meta_val(cx)
                        } else {
                            a.clone()
                        }
                    })
                    .collect();
                any.then(|| Val::TyCon(t, args.into()))
            }
            v => self.applied_args(&v).and_then(|(head, args)| {
                let vs = self.head_variances(cx, &head, args.len());
                if !vs.contains(&Variance::Co) {
                    return None;
                }
                let (Val::Neutral(h, prefix), Val::Neutral(_, sp)) = (head, &v) else { return None };
                let n = prefix.len();
                let sp = sp.iter().enumerate().map(|(k, e)| match e {
                    Elim::App(_, i) if k >= n && vs[k - n] == Variance::Co => Elim::App(self.fresh_meta_val(cx), *i),
                    e => e.clone(),
                });
                Some(Val::Neutral(h, Rc::new(sp.collect())))
            }),
        };
        match open {
            Some(v) => Some((v, base)),
            None if stripped => Some((base.clone(), base)),
            None => None,
        }
    }

    /// Is `sup` above `sub`: the same type, or `sub` with refinements
    /// dropped where `sup` has a type that `sub`'s refines (through its
    /// aliases: `Name`, `String`), at its top and where a type constructor
    /// is covariant, at any depth?
    fn above(&self, cx: &Cx, sup: &Val, sub: &Val) -> bool {
        let lvl = cx.lvl();
        if self.exact(lvl, sup, sub) {
            return true;
        }
        // Part by part only where neither has a refinement at its top.
        let plain = self.refined_alias(&self.peel(sup)).is_none();
        // `sub` through its aliases, each a refinement of the next.
        let mut v = self.peel(sub);
        loop {
            match (self.force(sup), self.force(&v)) {
                (Val::TyCon(t1, x1), Val::TyCon(t2, x2)) if plain && t1 == t2 && x1.len() == x2.len() && self.refined_alias(&v).is_none() => {
                    let vs = self.variance(t1);
                    return x1.iter().zip(x2.iter()).enumerate().all(|(k, (a, b))| match vs.get(k) {
                        Some(Variance::Co) => self.above(cx, a, b),
                        _ => self.exact(lvl, a, b),
                    });
                }
                (x, y) if plain && self.refined_alias(&v).is_none() => {
                    if let Some((head, args)) = self.applied_pairs(&x, &y) {
                        let vs = self.head_variances(cx, &head, args.len());
                        return args.iter().zip(vs).all(|((a, b), v)| match v {
                            Variance::Co => self.above(cx, a, b),
                            _ => self.exact(lvl, a, b),
                        });
                    }
                }
                _ => {}
            }
            if self.exact(lvl, sup, &v) {
                return true;
            }
            if self.refined_alias(&v).is_none() {
                return false;
            }
            match crate::core::unfold(&self.g, &v) {
                Some(u) => v = self.peel(&u),
                None => return false,
            }
        }
    }

    /// The equations alias `alias` at `args` carries (a function type's
    /// parameter's), for a value `v` checked against it at `span`: wanted,
    /// as a call of `callee` asks its own.
    pub fn want_alias_teqs(&mut self, cx: &Cx, alias: DefId, args: &[Val], v: &Val, span: Span, callee: &Text) {
        let Some(qs) = self.alias_teqs.get(&alias).cloned() else { return };
        let mut env = args.to_vec();
        env.push(v.clone());
        for q in qs {
            let params = q.params.iter().map(|(n, t)| (n.clone(), self.inst_tm(t, &env))).collect();
            let (lhs, rhs) = (self.inst_tm(&q.lhs, &env), self.inst_tm(&q.rhs, &env));
            self.wanted.push(Wanted {
                lvl: cx.lvl(),
                names: cx.names(),
                cx: cx.clone(),
                in_spec: self.in_spec > 0,
                lhs,
                rhs,
                span,
                text: q.text.clone(),
                kind: WantedKind::Call { callee: q.ty.clone().unwrap_or_else(|| callee.clone()), params },
                owner: self.cur_fn,
                givens: self.givens.clone(),
            });
        }
    }

    /// The equations alias `alias` at `args` carries, of a value `v`: what
    /// holds of it (a lambda's parameter's, in its body).
    pub fn alias_givens(&self, alias: DefId, args: &[Val], v: &Val) -> Vec<(Val, Val, Text)> {
        let mut env = args.to_vec();
        env.push(v.clone());
        self.alias_teqs.get(&alias).into_iter().flatten().map(|q| (self.inst_tm(&q.lhs, &env), self.inst_tm(&q.rhs, &env), q.text.clone())).collect()
    }

    /// A function or constructor `h` used as a value, given its first
    /// `given` arguments `env` (each a value over `l` locals, the rest
    /// unknown): the equations about binder `k`, the last binder they name,
    /// as its function type's parameter carries them, over the `l` locals
    /// and the parameter (`Val::var(l)`), shown in `cx` with it named `x`.
    pub fn carried_teqs(&self, h: &Tm, env: &[Val], k: usize, cx: &Cx, x: &Name) -> Vec<AliasTeq> {
        let l = cx.lvl();
        let (names, teqs, ty_teqs, slots): (Vec<Name>, Vec<TyEq>, Vec<TypeTeq>, usize) = match h {
            Tm::Def(d) => match self.specs.get(d) {
                Some(s) => (s.binder_names.clone(), s.teqs.clone(), s.ty_teqs.clone(), s.n_binders + 1),
                None => return Vec::new(),
            },
            Tm::Con(c) => {
                let ci = &self.g.cons[c.0 as usize];
                let names = self.g.tys[ci.ty.0 as usize].params.iter().map(|p| p.0.clone()).chain(ci.fields.iter().map(|f| f.0.clone())).collect();
                (names, self.con_teqs.get(c).cloned().unwrap_or_default(), Vec::new(), self.g.arity_con(*c))
            }
            _ => return Vec::new(),
        };
        if teqs.is_empty() && ty_teqs.is_empty() {
            return Vec::new();
        }
        let named = |text: &Text, n: &Name| crate::core::mentions_name(text, n);
        let last_named = |text: &Text| names.iter().rposition(|n| named(text, n));
        let mut e = env.to_vec();
        e.push(Val::var(l));
        while e.len() < slots {
            e.push(Val::Error);
        }
        let ns = [x.clone()];
        let shown = |t: &Tm| crate::core::show_marked(&self.g, &Under(cx, &ns), t);
        let mut out = Vec::new();
        for q in teqs.iter().filter(|q| last_named(&q.text) == Some(k)) {
            let (lhs, rhs) = (quote(&self.g, l + 1, &self.inst_tm(&q.lhs, &e)), quote(&self.g, l + 1, &self.inst_tm(&q.rhs, &e)));
            let params = names.iter().enumerate().filter(|(_, n)| named(&q.text, n)).map(|(j, n)| (n.to_string(), quote(&self.g, l + 1, &e[j]))).collect();
            let shown = text!("{} == {}", shown(&lhs), shown(&rhs));
            out.push(AliasTeq { lhs, rhs, text: q.text.clone(), ty: None, params, shown });
        }
        // Its parameters' types' equations (`ps~List (Same t Int)`), at the
        // binders their arguments mention: the last one's.
        for t in &ty_teqs {
            let mut free = std::collections::BTreeSet::new();
            for a in &t.args {
                crate::core::free_vars(a, 0, &mut free);
            }
            let last = free.iter().filter(|i| **i < slots && **i > 0).map(|i| slots - 1 - i).max();
            if last != Some(k) {
                continue;
            }
            let args: Vec<Val> = t.args.iter().map(|a| self.inst_tm(a, &e)).collect();
            let at = |side: &Tm| quote(&self.g, l + 1, &self.inst_tm(side, &args));
            let (lhs, rhs) = (at(&t.q.lhs), at(&t.q.rhs));
            let ti = &self.g.tys[t.tid.0 as usize];
            let params = ti.params.iter().zip(&args).filter(|((n, _), _)| named(&t.q.text, n)).map(|((n, _), a)| (n.to_string(), quote(&self.g, l + 1, a))).collect();
            let shown = text!("{} == {}", shown(&lhs), shown(&rhs));
            out.push(AliasTeq { lhs, rhs, text: t.q.text.clone(), ty: Some(self.named_ty(t.tid)), params, shown });
        }
        out
    }

    pub fn want_con_teqs(&mut self, cx: &Cx, c: ConId, args: &[Rc<Tm>], span: Span) {
        let tid = self.g.cons[c.0 as usize].ty;
        if !self.con_teqs.contains_key(&c) && !self.ty_teqs.contains_key(&tid) {
            return;
        }
        let np = self.g.tys[tid.0 as usize].params.len();
        let arity = self.g.arity_con(c);
        // Its type's parameters are given first, with its name.
        if args.len() < np {
            return;
        }
        let given = args.len().min(arity);
        let fields = &self.g.cons[c.0 as usize].fields;
        let later: Vec<Name> = fields[given - np..].iter().map(|f| f.0.clone()).collect();
        let teqs: Vec<TyEq> = self.con_teqs.get(&c).into_iter().flatten().filter(|q| !about_missing(q, &later)).cloned().collect();
        let mut env: Vec<Val> = args[..given].iter().map(|a| self.eval(cx, a)).collect();
        env.extend((given..arity).map(missing));
        // A class's dictionary, built by an instance: its types must meet
        // the class's equations, reported where the instance gives them.
        if let Some(infos) = self.class_teqs.get(&c).cloned() {
            let owner = self.cur_fn;
            let dname = owner.map(|d| self.g.defs[d.0 as usize].name.to_string()).unwrap_or_default();
            let (_, spans) = self.inst_type_spans.get(&dname).cloned().unwrap_or((span, Vec::new()));
            // Or the check of a class's default for one of its types.
            let default = owner.and_then(|d| self.type_default(d, false)).map(|(_, name)| name.to_string());
            let inst = match &default {
                Some(_) => self.show_val(cx, &Val::TyCon(tid, env[..np].to_vec().into())),
                None => owner.map(|d| self.named_def(d)).unwrap_or_default(),
            };
            let teqs = self.con_teqs.get(&c).cloned().unwrap_or_default();
            let home = self.g.tys[tid.0 as usize].module.clone();
            for (q, info) in teqs.iter().zip(&infos) {
                let (lhs, rhs) = (self.inst_tm(&q.lhs, &env), self.inst_tm(&q.rhs, &env));
                let mut types = Vec::new();
                let mut through = Vec::new();
                for ((name, field, written), side) in info.sides.iter().zip([&lhs, &rhs]) {
                    if !types.iter().any(|(n, _): &(String, Val)| n == name) {
                        types.push((name.clone(), env[np + field].clone()));
                    }
                    if let Some(w) = written {
                        let params: Vec<&str> = info.sides.iter().map(|s| s.0.as_str()).collect();
                        through.push((self.mark_written(&home, w, true, &params), side.clone()));
                    }
                }
                let on = field_named(&info.on);
                let refill = self.refills.get(&format!("{dname}.{}#{}", info.on, super::classes::equation_part(q.span))).copied();
                let (at, label) = match spans.iter().find(|(n, _)| *n == info.on) {
                    Some((_, s)) => (*s, text!("`{on}` is given here")),
                    None if default.as_ref() == Some(&info.on) => (span, text!("the default of `{on}`")),
                    // A default taken, with a type the instance gives.
                    None => match refill {
                        Some(at) => (at, Text::new()),
                        // The class's to meet: a default the instance takes,
                        // or a type an instance gives.
                        None => continue,
                    },
                };
                self.wanted.push(Wanted {
                    lvl: cx.lvl(),
                    names: cx.names(),
                    cx: cx.clone(),
                    in_spec: self.in_spec > 0,
                    lhs,
                    rhs,
                    span: at,
                    text: q.text.clone(),
                    kind: WantedKind::Instance { inst: inst.clone(), types, through, label },
                    owner,
                    givens: self.givens.clone(),
                });
            }
            return;
        }
        let con = self.named_con(c);
        let taken_by = self.arg_of.clone();
        // The type's own equations on its parameters, at the value built.
        for q in self.ty_teqs.get(&tid).cloned().unwrap_or_default() {
            self.want_type_teq(cx, tid, &env[..np], &q, span);
        }
        for q in teqs {
            let param = |t: &Tm| match t {
                Tm::Var(i) if *i >= env.len() - np => Some(env.len() - 1 - i),
                _ => None,
            };
            let fixes = param(&q.lhs).map(|k| (k, true)).or(param(&q.rhs).map(|k| (k, false)));
            let (lhs, rhs) = (self.inst_tm(&q.lhs, &env), self.inst_tm(&q.rhs, &env));
            self.wanted.push(Wanted {
                lvl: cx.lvl(),
                names: cx.names(),
                cx: cx.clone(),
                in_spec: self.in_spec > 0,
                lhs,
                rhs,
                span,
                text: q.text.clone(),
                kind: WantedKind::Build { con: con.clone(), tid, args: env[..np].to_vec(), fixes, taken_by: taken_by.clone() },
                owner: self.cur_fn,
                givens: self.givens.clone(),
            });
        }
    }

    /// The type constructor `c` builds where its equations `teqs`, at its
    /// type's parameters and fields `all`, fix a parameter.
    pub fn built_type(&self, cx: &Cx, c: ConId, teqs: &[TyEq], all: &[Val]) -> Text {
        let tid = self.g.cons[c.0 as usize].ty;
        let np = self.g.tys[tid.0 as usize].params.len();
        let mut args: Vec<Val> = all[..np].to_vec();
        for q in teqs {
            for (side, other) in [(&q.lhs, &q.rhs), (&q.rhs, &q.lhs)] {
                if let Tm::Var(i) = side {
                    if *i >= all.len() - np {
                        args[all.len() - 1 - i] = self.inst_tm(other, all);
                    }
                }
            }
        }
        self.show_val(cx, &Val::TyCon(tid, args.into()))
    }

    /// The equation `l == r` of type `tid`'s header (as written, `text`),
    /// at a place it is written with arguments: wanted.
    pub fn want_type_teq(&mut self, cx: &Cx, tid: TyId, args: &[Val], q: &TyEq, span: Span) {
        let ty = self.named_ty(tid);
        let env = crate::core::Env::from(args.to_vec());
        let (lhs, rhs) = (eval(&self.g, &env, &q.lhs), eval(&self.g, &env, &q.rhs));
        // The type's parameters the equation names, at this use.
        let params = self.g.tys[tid.0 as usize]
            .params
            .iter()
            .zip(args)
            .filter(|((n, _), _)| crate::core::mentions_name(&q.text, n))
            .map(|((n, _), a)| (n.to_string(), a.clone()))
            .collect();
        self.wanted.push(Wanted {
            lvl: cx.lvl(),
            names: cx.names(),
            cx: cx.clone(),
            in_spec: self.in_spec > 0,
            lhs,
            rhs,
            span,
            text: q.text.clone(),
            kind: WantedKind::Call { callee: ty, params },
            owner: self.cur_fn,
            givens: self.givens.clone(),
        });
    }

    /// The equations of the types applied in `v` (over `lvl` locals), at
    /// any depth outside a binder: each at its arguments, with its text and
    /// its type.
    pub fn ty_teqs_in(&self, lvl: usize, v: &Val) -> Vec<(TyId, Vec<Val>, TyEq)> {
        let mut out = Vec::new();
        if self.ty_teqs.is_empty() {
            return out;
        }
        let t = crate::core::zonk_metas(&self.g, lvl, &quote(&self.g, lvl, v));
        self.ty_teqs_tm(lvl, &t, &mut out);
        out
    }

    fn ty_teqs_tm(&self, lvl: usize, t: &Tm, out: &mut Vec<(TyId, Vec<Val>, TyEq)>) {
        let env = (0..lvl).map(Val::var).collect::<crate::core::Env>();
        let (head, args): (Option<TyId>, Vec<Tm>) = match t {
            Tm::TyConApp(tid, xs) => (Some(*tid), xs.clone()),
            _ => match t.spine() {
                (Tm::TyCon(tid), xs) => (Some(*tid), xs.into_iter().map(|x| (**x).clone()).collect()),
                _ => (None, Vec::new()),
            },
        };
        if let (Some(tid), Some(teqs)) = (head, head.and_then(|h| self.ty_teqs.get(&h))) {
            if args.len() >= self.g.tys[tid.0 as usize].params.len() {
                let avals: Vec<Val> = args.iter().map(|a| eval(&self.g, &env, a)).collect();
                for q in teqs {
                    out.push((tid, avals.clone(), q.clone()));
                }
            }
        }
        // Outside binders only: the arguments' types.
        if !matches!(t, Tm::Pi(..) | Tm::Lam(..)) {
            t.any_sub(|x, k| {
                if k == 0 {
                    self.ty_teqs_tm(lvl, x, out);
                }
                false
            });
        }
    }

    pub(super) fn inst_tm(&self, t: &Tm, env: &[Val]) -> Val {
        eval(&self.g, &crate::core::Env::from(env.to_vec()), t)
    }

    /// Solve the wanted equations whose types are known; at the `last`
    /// try, report those that fail (E0294). One whose types never become
    /// known is dropped: its unknown is reported (E0285).
    pub fn solve_wanted(&mut self, last: bool) {
        let ws = std::mem::take(&mut self.wanted);
        let saved = std::mem::take(&mut self.givens);
        let mut failed: Vec<(Diagnostic, Option<DefId>)> = Vec::new();
        for w in ws {
            self.givens = w.givens.clone();
            // A class's type at a dictionary not found yet: once it is.
            // Or at an instance's dictionary not defined yet: its own, where
            // a clause on its class's type is the instance itself.
            if self.class_type_pending(&w.lhs) || self.class_type_pending(&w.rhs) || self.dict_unsettled(&w.lhs) || self.dict_unsettled(&w.rhs) {
                if !last {
                    self.wanted.push(w);
                }
                continue;
            }
            // A class's type at a known instance, as the instance gives it.
            let env = (0..w.lvl).map(Val::var).collect::<crate::core::Env>();
            let (mut l, mut rr) = (
                eval(&self.g, &env, &self.reduce_assoc(w.lvl, &quote(&self.g, w.lvl, &w.lhs))),
                eval(&self.g, &env, &self.reduce_assoc(w.lvl, &quote(&self.g, w.lvl, &w.rhs))),
            );
            let mut r = unify(&self.g, w.lvl, &l, &rr);
            // Modulo the equations where the use is.
            if !self.givens.is_empty() && (r.is_err() || !self.exact(w.lvl, &w.lhs, &w.rhs)) {
                let (a, b) = (self.rep_deep(w.lvl, &w.lhs), self.rep_deep(w.lvl, &w.rhs));
                r = unify(&self.g, w.lvl, &a, &b);
                (l, rr) = (a, b);
            }
            let waiting = {
                let mut p = self.g.postponed.borrow_mut();
                let again = !p.is_empty();
                p.clear();
                again
            };
            if waiting {
                if !last {
                    self.wanted.push(w);
                }
                continue;
            }
            if r.is_ok() && self.refined_equal(&w, &l, &rr) {
                continue;
            }
            if r.is_err() && !last && self.has_unknown(w.lvl, &w.lhs, &w.rhs) {
                self.wanted.push(w);
                continue;
            }
            failed.push((self.wanted_error(&w), w.owner));
        }
        self.givens = saved;
        // One unmet equation, one error: where a use inside another asks the
        // same (`Refl` in `coerce Refl s`), at the innermost.
        let inside = |a: &Diagnostic, b: &Diagnostic| a.span.start >= b.span.start && a.span.end <= b.span.end;
        for (k, (d, owner)) in failed.iter().enumerate() {
            let repeated = failed.iter().enumerate().any(|(j, (e, _))| {
                j != k && e.message == d.message && inside(e, d) && (e.span != d.span || j < k)
            });
            if !repeated {
                let saved = std::mem::replace(&mut self.cur_fn, *owner);
                self.err(d.clone());
                self.cur_fn = saved;
            }
        }
    }

    /// Whether the sides of the wanted equation `w`, `l` and `r` here, two
    /// types that unify, are one type refinements included (SPEC §9.3): at
    /// each place their refinements imply each other, an obligation each
    /// way, as in an invariant position. False where one is a class's type
    /// of its own (§9.8): no other type is known to be it.
    fn refined_equal(&mut self, w: &Wanted, l: &Val, r: &Val) -> bool {
        if self.identical(l, r) {
            return true;
        }
        let why = self.wanted_error(w).message;
        let saved = (std::mem::replace(&mut self.cur_fn, w.owner), std::mem::replace(&mut self.in_spec, w.in_spec as usize));
        let equal = self.refined_equal_at(&w.cx, l, r, w.span, why);
        (self.cur_fn, self.in_spec) = saved;
        equal
    }

    fn refined_equal_at(&mut self, cx: &Cx, l: &Val, r: &Val, span: Span, why: Text) -> bool {
        let marks = (self.obligations.len(), self.wanted.len());
        let equal = self.refined_both_ways(cx, l, r, span, ObKind::TypeEq { why, sub: Text::new(), sup: Text::new() });
        if !equal {
            self.obligations.truncate(marks.0);
            self.wanted.truncate(marks.1);
        }
        equal
    }

    /// `refined_equal` of `l` and `r`, where the equations `givens` hold.
    pub fn equal_given(&mut self, cx: &Cx, givens: &[Given], l: &Val, r: &Val, span: Span, why: Text) -> bool {
        if self.identical(l, r) {
            return true;
        }
        let mut cx = cx.clone();
        let saved = std::mem::take(&mut self.givens);
        for g in givens {
            self.assume_teqs_in(&mut cx, vec![(g.a.clone(), g.b.clone(), g.text.clone())]);
        }
        let equal = self.refined_equal_at(&cx, l, r, span, why);
        self.givens = saved;
        equal
    }

    /// A class's type read from an instance's dictionary whose definition
    /// isn't elaborated yet.
    pub(super) fn dict_unsettled(&self, v: &Val) -> bool {
        let v = self.force(v);
        let Val::Neutral(Head::Def(d), _) = &v else { return false };
        self.dict_defs.contains(d) && self.g.defs[d.0 as usize].body.is_none() && self.g.reads_type_field(&v)
    }

    fn has_unknown(&self, lvl: usize, a: &Val, b: &Val) -> bool {
        [a, b].iter().any(|v| has_meta(&crate::core::zonk_metas(&self.g, lvl, &quote(&self.g, lvl, &force(&self.g, (*v).clone())))))
    }

    /// A class's type `v` as the instance it is read at gives it, or as
    /// written where that isn't known.
    fn given_type(&self, v: &Val) -> Val {
        crate::core::class_type_at(&self.g, v).unwrap_or_else(|| {
            let known = self.force(v);
            if self.g.reads_type_field(&known) { v.clone() } else { known }
        })
    }

    fn show_at(&self, w: &Wanted, v: &Val) -> Text {
        let t = crate::core::zonk_metas(&self.g, w.lvl, &quote(&self.g, w.lvl, v));
        crate::core::show_marked(&self.g, &w.names.scope(), &t)
    }

    /// The error for wanted equation `w` that doesn't hold (E0294).
    fn wanted_error(&mut self, w: &Wanted) -> Diagnostic {
        let saved = self.cur_fn;
        self.cur_fn = w.owner;
        let d = match &w.kind {
            WantedKind::Call { callee, params } => {
                let mut parts = Vec::new();
                for (n, v) in params {
                    let mut part = text!("`{}` is `{}`", local_named(n), self.show_at(w, v));
                    // A class's type at it, as the use computes it.
                    for side in [&w.lhs, &w.rhs] {
                        if let Some(name) = self.class_type_name(side) {
                            let at = crate::core::class_type_at(&self.g, side).unwrap_or_else(|| side.clone());
                            part += text!(", whose `{name}` is `{}`", self.show_at(w, &at));
                        }
                    }
                    parts.push(part);
                }
                let here = if parts.is_empty() {
                    text!("`{}` and `{}` differ", self.show_at(w, &w.lhs), self.show_at(w, &w.rhs))
                } else {
                    parts.joined(" and ")
                };
                Diagnostic::error("E0294", text!("`{callee}` needs `{}`, but here {here}", w.text), w.span)
            }
            WantedKind::Instance { inst, types, through, label } => {
                let mut parts: Vec<Text> = Vec::new();
                // `C.Item` of `C.Item Part`.
                let class_type = |written: &Text, n: &str| {
                    let head = written.strip_suffix(&*text!(" {}", local_named(n)))?;
                    (!head.contains(' ')).then(|| written.part(..head.len()))
                };
                // The types reached, as the instances found since give them.
                let through: Vec<(&Text, Val)> = through.iter().map(|(written, at)| (written, self.given_type(at))).collect();
                let through = &through;
                for (n, v) in types {
                    let mut part = text!("`{}` is `{}`", local_named(n), self.show_at(w, v));
                    for (written, at) in through {
                        // `C.Item Part`: its type here, after `Part`'s.
                        if let Some(r) = class_type(written, n) {
                            part += text!(", whose `{r}` is `{}`", self.show_at(w, at));
                        }
                    }
                    parts.push(part);
                }
                for (written, at) in through {
                    if !types.iter().any(|(n, _)| class_type(written, n).is_some()) {
                        parts.push(text!("`{written}` is `{}`", self.show_at(w, at)));
                    }
                }
                let d = Diagnostic::error("E0294", text!("`{inst}` needs `{}`, but here {}", w.text, parts.joined(" and ")), w.span)
                    .with_label(label.clone());
                match w.owner.and_then(|o| self.type_default(o, false)) {
                    Some(_) => d.with_help(text!("a default is for every type the class allows: give the type in each instance")),
                    None => d,
                }
            }
            WantedKind::Passed { value, taken_by, param, assumed } => {
                let caller = match taken_by {
                    Some(f) => text!("`{f}` may call it"),
                    None => text!("it may be called"),
                };
                let such = if assumed.is_empty() {
                    Text::new()
                } else {
                    text!(" such that {}", assumed.iter().map(|a| text!("`{a}`")).collect::<Vec<_>>().joined(" and "))
                };
                Diagnostic::error("E0294", text!("{value} needs `{}`, but {caller} with any `{param}`{such}", w.text), w.span)
            }
            WantedKind::Build { con, tid, args, fixes, taken_by } => {
                let expected = self.show_at(w, &Val::TyCon(*tid, args.clone().into()));
                let mut built = args.clone();
                if let Some((k, lhs_is_param)) = fixes {
                    built[*k] = if *lhs_is_param { w.rhs.clone() } else { w.lhs.clone() };
                }
                let built = self.show_at(w, &Val::TyCon(*tid, built.into()));
                let wants = match taken_by {
                    Some(f) => text!("`{f}` takes {} `{expected}`", article(&expected)),
                    None => text!("{} `{expected}` is expected here", article(&expected)),
                };
                Diagnostic::error("E0294", text!("`{con}` builds {} `{built}`, but {wants}", article(&built)), w.span)
            }
        };
        self.cur_fn = saved;
        d
    }

    /// `C.Name` if `v` is a class's type `C.Name t`, as written.
    fn class_type_name(&self, v: &Val) -> Option<Text> {
        match force_meta(&self.g, v.clone()) {
            Val::Neutral(Head::Def(d), sp) if self.g.assoc_def(d).is_some_and(|(_, _, n)| sp.len() == n + 1) => Some(self.named_def(d)),
            _ => None,
        }
    }
}

pub use crate::core::article;

/// W022's message for a body whose equations `a` and `b` can't both hold.
pub fn never_runs(a: &Text, b: &Text) -> Text {
    if a == b {
        text!("this body never runs: `{a}` can't hold")
    } else {
        text!("this body never runs: `{a}` and `{b}` contradict each other")
    }
}

/// Does `t`, over `lvl` locals, mention local `level`?
/// An unknown's arguments (the locals it may depend on) don't count.
fn mentions_level(t: &Tm, lvl: usize, level: usize) -> bool {
    let mut found = false;
    fn go(t: &Tm, depth: usize, target: usize, found: &mut bool) {
        if let Tm::Var(i) = t {
            if *i >= depth && *i - depth == target {
                *found = true;
            }
        }
        if matches!(t.head(), Tm::Meta(_)) {
            return;
        }
        t.any_sub(|x, k| {
            go(x, depth + k, target, found);
            false
        });
    }
    go(t, 0, lvl - 1 - level, &mut found);
    found
}

/// Does `t` mention an unknown?
fn has_meta(t: &Tm) -> bool {
    matches!(t, Tm::Meta(_)) || t.any_sub(|x, _| has_meta(x))
}

/// Does equation `q` name one of the binders `later` (arguments a partial
/// application doesn't give)? By name, as its message shows them: its terms
/// may apply a dictionary to every binder, those it doesn't depend on too.
fn about_missing(q: &TyEq, later: &[Name]) -> bool {
    later.iter().any(|n| crate::core::mentions_name(&q.text, n))
}

/// Does `t` mention the unknown `m`?
fn mentions_meta(t: &Tm, m: MetaId) -> bool {
    let mut ms = HashSet::new();
    crate::core::metas_in(t, &mut ms);
    ms.contains(&m)
}

/// `t` with each unknown renamed as `pairs` say.
fn rename_metas(t: &Tm, pairs: &[(MetaId, MetaId)]) -> Tm {
    match t {
        Tm::Meta(x) => Tm::Meta(pairs.iter().find(|(a, _)| a == x).map_or(*x, |(_, b)| *b)),
        _ => t.map_sub(|s, _| rename_metas(s, pairs)),
    }
}

/// A stand-in for an argument not given: no wanted equation mentions it.
fn missing(k: usize) -> Val {
    Val::var(usize::MAX / 2 + k)
}

/// Does `t`, over `total` binders, mention one from `given` on?
fn mentions_from(t: &Tm, total: usize, given: usize) -> bool {
    let mut free = std::collections::BTreeSet::new();
    crate::core::free_vars(t, 0, &mut free);
    free.iter().any(|i| *i < total && total - 1 - i >= given)
}
