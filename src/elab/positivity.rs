//! Strict positivity (SPEC §5.2): how each type holds its parameters, and
//! that no type is to the left of an `->` in its own constructors, nor in
//! those of the types declared with it that hold it.
//!
//! A field's type is checked as a `match` arm sees it, where the arm may
//! learn more of a type than its name says: a type equation makes `t` the
//! type `Bad`, so `f~(t -> Int)` holds `Bad`. What can be learned comes from
//! every value the arm has, not only from the constructor's own equations:
//! a field `rep~Rep t` whose constructor has the equation, or one held any
//! number of types deep. So the check doesn't look for equations: it works
//! out, for each constructor, which of its types a `match` may say anything
//! of (`Learned`), as a fixpoint over what each field's type can tell:
//!
//! - **links** (`TyInfo::links`): a value of a type says that two of its
//!   parameters have to do with each other (`Refl : a == b`), so what is
//!   known of one argument is learned of the other;
//! - **told** (`Told`): a value of a type declared with the ones being
//!   checked says that a parameter holds one of them (`Fun : t == (Dyn ->
//!   Int)`).
//!
//! A type parameter or a field that is a type is then taken to be what was
//! learned of it wherever it occurs. What is learned of anything else (a
//! type read from a value, `s.t`; one a function gives; a function type's
//! own parameter) can't be followed to its uses, so it is refused.

use super::*;
use super::decls::{occurs_var, Sel};
use super::dict_tys::{DictVars, Uses, UsesOf};
use crate::syntax::ast::{Constraint, DeclKind, Expr, ExprKind};
use std::collections::{BTreeMap, BTreeSet};

/// How a type holds what is looked for (`Look`): not at all, only where it
/// is strictly positive, or in any way.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
enum Holds {
    #[default]
    No,
    Positively,
    Anyhow,
}

/// What is looked for in a type: the types `tys`, and each variable as what
/// was learned of it. `told`: what a value of each type tells of its
/// arguments, as to `tys`.
struct Look<'a> {
    el: &'a Elab,
    tys: &'a BTreeSet<TyId>,
    told: &'a Told,
    /// By level, of the constructor's variables (its type's parameters, then
    /// its fields).
    vars: Vec<Holds>,
}

/// For each type, how each of its parameters may hold the types looked for,
/// by the word of one of its values.
type Told = HashMap<TyId, Vec<Holds>>;

/// Something in a constructor that can say what a type is.
struct Clue {
    says: Says,
    /// Under how many binders of its own its terms are.
    under: usize,
    /// The field it is in, or one of the constructor's or its type's own
    /// equations.
    at: ClueAt,
}

/// A type in a clue: as it is, which is what the clue says something of, and
/// with its marks opened (`Elab::open_marks`), which is how it holds others.
struct Named {
    ty: Tm,
    held: Tm,
}

enum Says {
    /// Two types are equal.
    Equal(Box<[Named; 2]>),
    /// A value of a type at these arguments.
    Type(TyId, Vec<Named>),
    /// A value of the type a stuck call of a function gives.
    Call(DefId, Vec<Named>),
    /// A value of a type that may say anything of these.
    Anything(Vec<Tm>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ClueAt {
    Field(usize),
    Own(Span),
}

/// A constructor as its `match` arms see it: its fields' types, each over
/// the type's parameters and all the fields, definitions unfolded, and what
/// can say what a type is.
pub(super) struct Arm {
    n_params: usize,
    /// The variables all of it is over: the type's parameters, then the
    /// fields.
    n_vars: usize,
    fields: Vec<Tm>,
    clues: Vec<Clue>,
}

/// What an arm learns: of each variable, from each clue (`by`), and the
/// first clue that says something of a type that can't be followed.
#[derive(Clone)]
struct Learned {
    vars: Vec<Holds>,
    by: Vec<Vec<Holds>>,
    lost: Option<usize>,
}

/// A constructor that fails strict positivity in `me`: constructor `con`
/// (by position) of `ty`.
struct Failure {
    ty: TyId,
    con: usize,
    me: TyId,
    what: Fails,
    /// Whether it is an error of its own.
    shown: bool,
}

#[derive(Clone, Copy)]
enum Fails {
    /// A field; if not as it is written, the variable (by level) that makes
    /// it fail and the clue that says what it may be.
    Field(usize, Option<(usize, usize)>),
    /// A clue that says something of a type that can't be followed.
    Lost(usize),
}

/// How a constructor holds a parameter of its type: each field, what its
/// values say of the other parameters given what it is, and `Anyhow` if they
/// say something of a type that can't be followed.
struct ParamUses {
    fields: Vec<Holds>,
    params: Vec<Holds>,
    lost: Holds,
}

impl<'a> Look<'a> {
    /// The types `tys` alone, nothing learned of any variable.
    fn of(el: &'a Elab, tys: &'a BTreeSet<TyId>, told: &'a Told) -> Self {
        Look { el, tys, told, vars: Vec::new() }
    }

    /// How `t`, under `under` binders inside the constructor, holds what is
    /// looked for. `value`: only where a value of `t` holds a value of it,
    /// so a parameter a type keeps no values of doesn't count (`rep~Rep t`
    /// holds no `t`; what it says of `t` is a clue).
    fn holds(&self, t: &Tm, under: usize, value: bool) -> Holds {
        let anyhow = |x: &Tm| if self.mentions(x, under) { Holds::Anyhow } else { Holds::No };
        // What takes a type takes no value of a type that it holds none of.
        let taken = |x: &Tm| if value { self.taken(x, under) } else { anyhow(x) };
        if let Some((id, args)) = type_at(t) {
            return self.holds_at(id, &args, under, value);
        }
        match t {
            Tm::Var(_) => self.var(t, under),
            Tm::Pi(_, _, _, a, b, _) => taken(a).max(self.holds(b, under + 1, value)),
            Tm::App(..) => {
                let (h, args) = t.spine();
                match h {
                    // A function giving a type, left stuck, holds each
                    // argument where its parameter puts it.
                    Tm::Def(d) => {
                        let (positive, _, _) = self.el.def_polarity(*d);
                        let arg = |(k, a): (usize, &Rc<Tm>)| if positive.get(k) == Some(&true) { self.holds(a, under, false) } else { anyhow(a) };
                        args.into_iter().enumerate().map(arg).max().unwrap_or_default().max(self.stuck(*d))
                    }
                    // A type constructor parameter applied (M25) promises
                    // nothing about its argument.
                    _ => args.into_iter().map(|a| anyhow(a)).max().unwrap_or_default().max(self.holds(h, under, false)),
                }
            }
            Tm::Def(d) => self.stuck(*d),
            // A type computed by a `match` or an `if` may be any of its arms.
            Tm::Case(s, c) => case_arms(c).map(|(n, b)| self.holds(b, under + n, value)).max().unwrap_or_default().max(anyhow(s)),
            // What holds a type constructor's values only holds it applied.
            // It may learn from them, at any type.
            Tm::Lam(_, _, _, b) if !self.tells(b) => self.holds(b, under + 1, false),
            // Any other form promises nothing about what it holds.
            _ => anyhow(t),
        }
    }

    fn holds_at(&self, id: TyId, args: &[Tm], under: usize, value: bool) -> Holds {
        let uses = self.el.uses(id);
        let mut out = if self.tys.contains(&id) { Holds::Positively } else { Holds::No };
        // A type constructor given as an argument: what takes it may hold
        // values of it at any type, and learn from them.
        if args.len() < self.el.dict_arity(id) {
            let tells = self.told.get(&id).is_some_and(|q| q.iter().any(|h| *h > Holds::No));
            if tells || !uses.links.is_empty() && args.iter().any(|a| self.mentions(a, under)) {
                return Holds::Anyhow;
            }
        }
        for (k, a) in args.iter().enumerate() {
            let is = |of: &[bool]| of.get(k) == Some(&true);
            // One an instance gives may be in its own argument, where that
            // argument's polarity puts it: nothing but this check reads it.
            out = out.max(if self.tys.contains(&id) && self.el.dict_ty(id).is_none() && occurs_ty(a, id) {
                Holds::Anyhow
            } else if value && is(uses.phantom) {
                Look::of(self.el, self.tys, self.told).holds(a, under, value)
            } else if is(uses.positive) {
                self.holds(a, under, value && !is(uses.fixed))
            } else if value && !is(uses.fixed) {
                self.taken(a, under)
            } else if self.mentions(a, under) {
                Holds::Anyhow
            } else {
                Holds::No
            });
        }
        out
    }

    /// Can a value of a type in `t` say anything of the types it is at?
    fn tells(&self, t: &Tm) -> bool {
        let here = match type_at(t) {
            Some((id, _)) => !self.el.uses(id).links.is_empty() || self.told.get(&id).is_some_and(|q| q.iter().any(|h| *h > Holds::No)),
            None => matches!(t.spine().0, Tm::Def(d) if self.el.def_polarity(*d).2.contains(&true)),
        };
        here || t.any_sub(|x, _| self.tells(x))
    }

    /// How what a call of `d` gives, left stuck, holds the types looked for
    /// by what `d` says itself: a type may be in what its function gives
    /// where an instance gives the call (`type C = steps 3`). Nothing says
    /// where the call puts them, nor what values of the types it reaches
    /// tell.
    fn stuck(&self, d: DefId) -> Holds {
        let tells = |t: &TyId| self.told.get(t).is_some_and(|q| q.iter().any(|h| *h > Holds::No));
        let reached = || self.el.tys_reached(d).iter().any(|t| self.tys.contains(t) || tells(t));
        if self.el.may_give_type(d) && reached() { Holds::Anyhow } else { Holds::No }
    }

    /// How a function that takes a `t`, or a type that does, holds what is
    /// looked for: not at all if a `t` holds no value of it.
    fn taken(&self, t: &Tm, under: usize) -> Holds {
        if self.holds(t, under, true) > Holds::No { Holds::Anyhow } else { Holds::No }
    }

    fn var(&self, t: &Tm, under: usize) -> Holds {
        let Tm::Var(i) = t else { return Holds::No };
        i.checked_sub(under).and_then(|i| self.vars.len().checked_sub(1 + i)).map_or(Holds::No, |l| self.vars[l])
    }

    /// Does `t` hold what is looked for anywhere?
    fn mentions(&self, t: &Tm, under: usize) -> bool {
        match t {
            Tm::Var(_) => self.var(t, under) > Holds::No,
            Tm::TyCon(x) | Tm::TyConApp(x, _) if self.tys.contains(x) => true,
            Tm::Def(d) => self.stuck(*d) > Holds::No,
            _ => t.any_sub(|x, n| self.mentions(x, under + n)),
        }
    }
}

impl Arm {
    /// Nothing known of any of its variables.
    fn nothing(&self) -> Vec<Holds> {
        vec![Holds::No; self.n_vars]
    }

    /// What this arm learns of its variables, as to what is looked for:
    /// `tys`, and the variables as `start` has them. The least fixpoint of
    /// what each clue says given what the others say: what one says isn't
    /// learned again from itself (`t == Expr a` with `t` an `Expr` says
    /// nothing of `a`).
    fn learn(&self, el: &Elab, tys: &BTreeSet<TyId>, told: &Told, start: Vec<Holds>) -> Learned {
        let n = start.len();
        let mut by = vec![vec![Holds::No; n]; self.clues.len()];
        let mut lost = None;
        let all = |by: &[Vec<Holds>], but: Option<usize>| -> Vec<Holds> {
            (0..n).map(|v| by.iter().enumerate().filter(|(c, _)| Some(*c) != but).map(|(_, x)| x[v]).fold(start[v], Holds::max)).collect()
        };
        let mut vars = start.clone();
        let mut changed = !self.clues.is_empty();
        while changed {
            changed = false;
            for (c, clue) in self.clues.iter().enumerate() {
                let known = if by[c].iter().any(|h| *h > Holds::No) { all(&by, Some(c)) } else { vars.clone() };
                let look = Look { el, tys, told, vars: known };
                let mut says = by[c].clone();
                let mut followed = !matches!(&clue.says, Says::Anything(args) if args.iter().any(|a| look.mentions(a, clue.under)));
                for (t, h) in clue.about(&look) {
                    followed &= teach(&t, h, clue.under, &mut says);
                }
                if !followed && lost.is_none() {
                    lost = Some(c);
                }
                if says != by[c] {
                    by[c] = says;
                    vars = all(&by, None);
                    changed = true;
                }
            }
        }
        Learned { vars, by, lost }
    }
}

impl Named {
    /// `ty`, until its marks are opened.
    fn new(ty: Tm) -> Self {
        Named { held: ty.clone(), ty }
    }
}

impl Clue {
    /// The types it is made of, which marks are opened in.
    fn named(&mut self) -> Vec<&mut Named> {
        match &mut self.says {
            Says::Equal(sides) => sides.iter_mut().collect(),
            Says::Type(_, args) | Says::Call(_, args) => args.iter_mut().collect(),
            Says::Anything(_) => Vec::new(),
        }
    }

    /// What it says of its types, given what `look` knows: each with how it
    /// may hold what is looked for.
    fn about(&self, look: &Look) -> Vec<(Tm, Holds)> {
        let u = self.under;
        let mut out = Vec::new();
        let mut say = |t: &Named, h: Holds| {
            if h > Holds::No {
                out.push((t.ty.clone(), h));
            }
        };
        match &self.says {
            Says::Equal(sides) => {
                let [a, b] = &**sides;
                say(a, look.holds(&b.held, u, false));
                say(b, look.holds(&a.held, u, false));
            }
            Says::Type(id, args) => {
                let held: Vec<Holds> = args.iter().map(|a| look.holds(&a.held, u, false)).collect();
                let told = look.told.get(id);
                for (q, a) in args.iter().enumerate() {
                    let linked = look.el.uses(*id).links.iter().filter(|l| l.1 == q);
                    let from = linked.map(|(p, _, moved)| through(held.get(*p).copied().unwrap_or_default(), *moved));
                    say(a, from.fold(told.and_then(|t| t.get(q)).copied().unwrap_or_default(), Holds::max));
                }
            }
            Says::Anything(_) => {}
            // Which of a function's parameters its values relate isn't worked
            // out: any two that a value fixes may be.
            Says::Call(d, args) => {
                let fixed = look.el.def_polarity(*d).2;
                let is = |k: usize| fixed.get(k) == Some(&true);
                let named = look.el.def_reaches_ty(*d, look.tys);
                for (q, a) in args.iter().enumerate().filter(|(q, _)| is(*q)) {
                    if named || args.iter().enumerate().any(|(p, x)| p != q && is(p) && look.mentions(&x.ty, u)) {
                        say(a, Holds::Anyhow);
                    }
                }
            }
        }
        out
    }
}

/// What a link says of the parameter it leads to: `moved` where the link
/// puts what the other parameter holds somewhere it isn't strictly
/// positive (`t == (a -> Int)`, from `a` to `t`).
fn through(h: Holds, moved: bool) -> Holds {
    if moved && h > Holds::No { Holds::Anyhow } else { h }
}

/// `t` is a type that may hold what is looked for as `h`: so may each
/// variable it is made of, since types are equal only if their parts are.
/// `false` if part of it is a type that can't be followed: anything but the
/// constructor's own variables.
fn teach(t: &Tm, h: Holds, under: usize, vars: &mut [Holds]) -> bool {
    if let Some((_, args)) = type_at(t) {
        // Every one of them, whatever the others are.
        let mut all = true;
        for a in &args {
            all &= teach(a, h, under, vars);
        }
        return all;
    }
    match t {
        Tm::Var(i) if *i >= under => {
            let l = vars.len() - 1 - (i - under);
            vars[l] = vars[l].max(h);
            true
        }
        Tm::Pi(_, _, _, a, b, _) => {
            let a = teach(a, h, under, vars);
            teach(b, h, under + 1, vars) && a
        }
        Tm::Univ(_) | Tm::Lit(_) | Tm::Known(_) | Tm::PrimApp(..) | Tm::Error => true,
        _ => false,
    }
}

/// A type constructor at its arguments: those it holds, then those applied
/// to it.
pub(super) fn type_at(t: &Tm) -> Option<(TyId, Vec<Tm>)> {
    let (h, applied) = t.spine_cloned();
    let (id, held): (TyId, &[Tm]) = match h {
        Tm::TyCon(id) => (*id, &[]),
        Tm::TyConApp(id, xs) => (*id, xs),
        _ => return None,
    };
    Some((id, held.iter().cloned().chain(applied).collect()))
}

/// The type that `t` gives a type constructor made of `me` to: `Some` in
/// `Some (\t -> Expr t)`.
fn constructor_holder(t: &Tm, me: TyId) -> Option<TyId> {
    if let Some((id, args)) = type_at(t) {
        if args.iter().any(|a| matches!(a, Tm::Lam(..)) && occurs_ty(a, me)) {
            return Some(id);
        }
    }
    let mut found = None;
    t.any_sub(|x, _| {
        found = constructor_holder(x, me);
        found.is_some()
    });
    found
}

/// The type constructor that `t` gives `me` to.
fn holder_of(t: &Tm, me: TyId) -> Option<TyId> {
    let is_me = |a: &Tm| matches!(a, Tm::TyCon(x) | Tm::TyConApp(x, _) if *x == me);
    let mut found = type_at(t).filter(|(_, args)| args.iter().any(is_me)).map(|(id, _)| id);
    if found.is_none() {
        t.any_sub(|x, _| {
            found = holder_of(x, me);
            found.is_some()
        });
    }
    found
}

/// Each part of `t`, with the binders it is under in it: an application's
/// arguments, and its head's parts, but not the head at fewer arguments.
fn parts(t: &Tm, mut f: impl FnMut(&Tm, usize)) {
    let (h, args) = t.spine();
    if !matches!(h, Tm::App(..)) {
        h.each_sub(&mut f);
    }
    args.into_iter().for_each(|a| f(a, 0));
}

/// The equations `a == b`, both under `under` binders, holds between parts
/// of its sides: a type's arguments, a tuple's parts, a function's parameter
/// and result. A type constructor is injective, so `List t == List Bad` says
/// `t == Bad`.
fn split_teq(a: &Tm, b: &Tm, under: usize, out: &mut Vec<(Tm, Tm, usize)>) {
    if let (Some((x, xs)), Some((y, ys))) = (type_at(a), type_at(b)) {
        if x == y && xs.len() == ys.len() {
            xs.iter().zip(&ys).for_each(|(p, q)| split_teq(p, q, under, out));
            return;
        }
    }
    match (a, b) {
        (Tm::Pi(_, _, _, a1, b1, _), Tm::Pi(_, _, _, a2, b2, _)) => {
            split_teq(a1, a2, under, out);
            split_teq(b1, b2, under + 1, out);
        }
        _ => out.push((a.clone(), b.clone(), under)),
    }
}

/// A type at its arguments, each reduced to whether it has a value (#666).
type TypeInstance = (TyId, Vec<bool>);

impl Elab {
    pub(super) fn phase_positivity(&mut self, m: &ast::Module, ids: &[Option<Sym>]) {
        let mut tys: Vec<TyId> = ids.iter().flatten().filter_map(|s| if let Sym::Ty(t) = s { Some(*t) } else { None }).collect();
        // Each dictionary has its body, so the types instances give are known.
        let is_inst = |k: &usize| matches!(self.decl_origin.get(*k), Some(super::classes::Origin::InstDict(_)));
        let insts: Vec<DefId> = (0..ids.len()).filter(is_inst).filter_map(|k| if let Some(Sym::Def(d)) = ids[k] { Some(d) } else { None }).collect();
        tys.extend(self.add_dict_tys(&insts));
        self.polarity_fixpoint(&tys);
        self.check_polarity_marks(m, ids);
        let arms = self.module_arms(&tys);
        let groups = self.type_groups(&tys, &arms);
        let rejected = self.check_strict_positivity(m, ids, &arms, &groups);
        self.check_recursive_types_have_values(m, ids, &rejected, &groups);
    }

    /// E0367 (#666). A type already rejected by E0354 gets no second error.
    fn check_recursive_types_have_values(&mut self, m: &ast::Module, ids: &[Option<Sym>], rejected: &BTreeSet<TyId>, groups: &TypeGroups) {
        for (k, (d, id)) in m.decls.iter().zip(ids).enumerate() {
            let Some(Sym::Ty(tid)) = id else { continue };
            // A class's dictionary is built only by its instances, never by
            // recursion: one holding its own (a clause of the class on one
            // of its types) is made when asked for.
            if matches!(self.decl_origin.get(k), Some(super::classes::Origin::ClassRecord)) {
                continue;
            }
            if rejected.contains(tid) || self.has_values(*tid) || !groups.recursive.iter().any(|g| g.contains(tid)) {
                continue;
            }
            let name = self.named_ty(*tid);
            let ti = &self.g.tys[tid.0 as usize];
            let help = if ti.is_record {
                text!("hold the recursive field in a type that can be empty, such as `{} {name}` or `{} {name}`", self.prelude_named("Option"), self.prelude_named("List"))
            } else {
                text!("add a constructor that needs no value of `{name}`, such as one with no fields")
            };
            self.err(
                Diagnostic::error("E0367", text!("`{name}` has no values: building one always needs a value of `{name}` first"), d.span)
                    .with_label(text!("no constructor can build the first value"))
                    .with_help(help),
            );
        }
    }

    /// Does `tid` have a value when each of its parameters has one? This is
    /// the least fixed point of `instance_has_values`: each pass may use what
    /// earlier passes found, and a pass that finds nothing new ends the search.
    fn has_values(&self, tid: TyId) -> bool {
        let root = (tid, vec![true; self.g.arity_ty(tid)]);
        let mut known = BTreeSet::new();
        loop {
            let before = known.len();
            let found = self.instance_has_values(&root, &mut known, &mut BTreeSet::new());
            if found || known.len() == before {
                return found;
            }
        }
    }

    /// One pass over a type at its arguments, each argument reduced to whether
    /// it has a value. That keeps the instances finite under polymorphic
    /// recursion (`Nested (a, a)` inside `Nested a`).
    fn instance_has_values(&self, inst: &TypeInstance, known: &mut BTreeSet<TypeInstance>, seen: &mut BTreeSet<TypeInstance>) -> bool {
        let ti = &self.g.tys[inst.0 .0 as usize];
        if ti.ctors.is_empty() {
            return ti.is_abstract;
        }
        if known.contains(inst) {
            return true;
        }
        if !seen.insert(inst.clone()) {
            return false;
        }
        let found = ti.ctors.iter().any(|c| {
            let mut env = inst.1.clone();
            self.g.cons[c.0 as usize].fields.iter().all(|(_, _, _, t)| {
                let ok = self.type_has_values(t, &env, known, seen);
                env.push(true);
                ok
            })
        });
        if found {
            known.insert(inst.clone());
        }
        found
    }

    /// `env` says, for each variable in scope, whether it has a value. A form
    /// that isn't a known type former counts as having one (#666 c).
    fn type_has_values(&self, t: &Tm, env: &[bool], known: &mut BTreeSet<TypeInstance>, seen: &mut BTreeSet<TypeInstance>) -> bool {
        match t.spine().0 {
            Tm::Var(i) if matches!(t, Tm::Var(_)) => env.len().checked_sub(1 + i).and_then(|l| env.get(l)).copied().unwrap_or(true),
            Tm::Pi(_, _, _, a, b, _) => {
                let mut inner = env.to_vec();
                inner.push(true);
                self.is_empty_enum(a) || self.type_has_values(b, &inner, known, seen)
            }
            h @ (Tm::TyCon(id) | Tm::TyConApp(id, _)) => {
                let held = if let Tm::TyConApp(_, args) = h { args.as_slice() } else { &[] };
                let applied = t.spine().1;
                let mut args: Vec<bool> = held.iter().chain(applied.iter().map(|a| a.as_ref())).map(|a| self.type_has_values(a, env, known, seen)).collect();
                args.resize(self.g.arity_ty(*id), true);
                self.instance_has_values(&(*id, args), known, seen)
            }
            _ => true,
        }
    }

    fn is_empty_enum(&self, t: &Tm) -> bool {
        matches!(t.spine().0, Tm::TyCon(id) | Tm::TyConApp(id, _) if {
            let ti = &self.g.tys[id.0 as usize];
            ti.ctors.is_empty() && !ti.is_abstract
        })
    }

    /// #511: marks only on abstract types, each one true of the constructors;
    /// importers then see only the marks.
    fn check_polarity_marks(&mut self, m: &ast::Module, ids: &[Option<Sym>]) {
        for (d, id) in m.decls.iter().zip(ids) {
            let Some(Sym::Ty(tid)) = id else { continue };
            let params = match &d.kind {
                DeclKind::Enum { params, .. } | DeclKind::Record { params, .. } => params,
                _ => continue,
            };
            let ti = &self.g.tys[tid.0 as usize];
            let (name, abstract_, has_ctors) = (self.named_ty(*tid), ti.is_abstract, !ti.ctors.is_empty());
            if !abstract_ {
                for p in params {
                    if let Some(pol) = p.polarity {
                        let mark = if pol == ast::Polarity::Pos { text!("+") } else { text!("-") };
                        self.err(
                            Diagnostic::error("E0360", text!("`{mark}{}` marks the polarity of a parameter, but only abstract types are marked", local_named(&p.name.name)), p.name.span)
                                .with_label(text!("not an abstract type"))
                                .with_help(text!("remove the `{mark}`: the polarity of `{name}`'s parameters is worked out from its constructors")),
                        );
                    }
                }
                continue;
            }
            if has_ctors {
                // The fields are over the parameters, then the dictionaries of
                // the header's class clauses (#385), then the fields.
                for (j, p) in params.iter().enumerate() {
                    let Some(pol) = p.polarity else { continue };
                    if let Some((c, q)) = self.param_equation(*tid, j) {
                        let mark = if pol == ast::Polarity::Pos { text!("+") } else { text!("-") };
                        let x = local_named(&p.name.name);
                        let (msg, note) = match c {
                            Some(c) => (
                                text!("`{name}` marks `{mark}{x}`, but constructor `{}` fixes `{x}` with `{}`", self.named_con(c), q.text),
                                text!("a value of `{name}` says which type `{x}` is, so it must match exactly"),
                            ),
                            None => (
                                text!("`{name}` marks `{mark}{x}`, but its equation `{}` mentions `{x}`", q.text),
                                text!("`{}` holds only of equal types, so `{x}` must match exactly", q.text),
                            ),
                        };
                        self.err(
                            Diagnostic::error("E0359", msg, p.name.span)
                                .with_label(text!("declared `{mark}` here"))
                                .with_note(note)
                                .with_help(text!("remove the mark")),
                        );
                        continue;
                    }
                    // Which types a class gives depends on it.
                    if self.reads_dict_about(*tid, j) {
                        let mark = if pol == ast::Polarity::Pos { text!("+") } else { text!("-") };
                        let x = local_named(&p.name.name);
                        self.err(
                            Diagnostic::error("E0359", text!("`{name}` marks `{mark}{x}`, but holds a type that a class gives for `{x}`"), p.name.span)
                                .with_label(text!("declared `{mark}` here"))
                                .with_note(text!("an instance may give any type, so `{x}` must match exactly"))
                                .with_help(text!("remove the mark")),
                        );
                        continue;
                    }
                    let ctors = self.g.tys[tid.0 as usize].ctors.clone();
                    'ctors: for c in ctors {
                        let names: Vec<Name> = self.g.cons[c.0 as usize].fields.iter().map(|f| f.0.clone()).collect();
                        let arm = self.arm(c);
                        let ParamUses { fields: uses, lost, .. } = self.param_uses(&arm, j);
                        if lost > Holds::No {
                            let mark = if pol == ast::Polarity::Pos { text!("+") } else { text!("-") };
                            let x = local_named(&p.name.name);
                            self.err(
                                Diagnostic::error("E0359", text!("`{name}` marks `{mark}{x}`, but an equation in constructor `{}` relates `{x}` to a type that isn't a parameter or a field", self.named_con(c)), p.name.span)
                                    .with_label(text!("declared `{mark}` here"))
                                    .with_note(text!("nothing says where that type's values are used, so `{x}` must match exactly"))
                                    .with_help(text!("remove the mark")),
                            );
                            break 'ctors;
                        }
                        for ((fname, t), used) in names.iter().zip(&arm.fields).zip(uses) {
                            let idx = arm.n_vars - 1 - j;
                            let ok = match pol {
                                ast::Polarity::Pos => used <= Holds::Positively,
                                ast::Polarity::Neg => self.var_negative(t, idx, true),
                            };
                            if ok && self.var_fixed(t, idx) {
                                let mark = if pol == ast::Polarity::Pos { text!("+") } else { text!("-") };
                                let x = local_named(&p.name.name);
                                let why = self.fixed_by(*tid, j).unwrap_or_default();
                                self.err(
                                    Diagnostic::error("E0359", text!("`{name}` marks `{mark}{x}`, but a value of field `{}` says which type `{x}` is", field_named(fname)), p.name.span)
                                        .with_label(text!("declared `{mark}` here"))
                                        .with_note(text!("{why}, so `{x}` must match exactly"))
                                        .with_help(text!("remove the mark")),
                                );
                                break 'ctors;
                            }
                            if !ok {
                                let (mark, wrong) = if pol == ast::Polarity::Pos { (text!("+"), text!("to the left of an `->`")) } else { (text!("-"), text!("in a positive position")) };
                                self.err(
                                    Diagnostic::error("E0359", text!("`{name}` marks `{mark}{}`, but field `{fname}` has `{}` {wrong}", local_named(&p.name.name), local_named(&p.name.name), fname = field_named(fname)), p.name.span)
                                        .with_label(text!("declared `{mark}` here"))
                                        .with_help(text!("importers rely on the mark: change the field, or remove the mark")),
                                );
                                break 'ctors;
                            }
                        }
                    }
                }
            }
            // Importers, and the rest of this module, see only the marks.
            let ti = &mut self.g.tys[tid.0 as usize];
            ti.positive = params.iter().map(|p| p.polarity == Some(ast::Polarity::Pos)).collect();
            ti.negative = params.iter().map(|p| p.polarity == Some(ast::Polarity::Neg)).collect();
            ti.phantom = vec![false; params.len()];
        }
    }

    /// The polarity of the parameters of a group of types declared
    /// together, as soon as their constructors are: the bodies checked
    /// before `phase_positivity` compare refinements inside them by it, so
    /// `Pair Nat (j~Nat, i < j)` is a `Pair Nat (j~Nat, i <= j)` as `(Nat,
    /// (j~Nat, i < j))` is a `(Nat, (j~Nat, i <= j))` (#554). An abstract
    /// type's marks are what the rest of the module sees.
    pub(super) fn group_polarity(&mut self, sel: &Sel) {
        let tys: Vec<TyId> = sel
            .iter()
            .filter_map(|(_, s)| if let Some(Sym::Ty(t)) = s { Some(*t) } else { None })
            .filter(|t| !self.g.tys[t.0 as usize].is_abstract)
            .collect();
        self.polarity_fixpoint(&tys);
    }

    /// How each type holds its parameters (used for nested occurrences, e.g.
    /// `List Json` inside `Json`), and what its values say of them (`links`):
    /// start with the least and compute a fixpoint.
    fn polarity_fixpoint(&mut self, tys: &[TyId]) {
        let mut arms = Vec::new();
        for t in tys {
            let np = self.dict_arity(*t);
            let mut uses = Uses { positive: vec![true; np], phantom: vec![true; np], links: Vec::new(), fixed: vec![false; np] };
            if self.dict_ty(*t).is_none() {
                // Abstract or built in: its declared polarity.
                if self.g.tys[t.0 as usize].ctors.is_empty() {
                    continue;
                }
                (0..self.g.arity_ty(*t)).for_each(|p| uses.fixed[p] = self.param_equation(*t, p).is_some());
            }
            self.set_uses(*t, uses);
            arms.push((*t, self.type_arms(*t)));
        }
        let mut changed = true;
        while changed {
            changed = false;
            for (t, arms) in &arms {
                let now = self.polarity(*t, arms);
                let was = self.uses(*t);
                if (was.positive, was.phantom, was.links, was.fixed) != (&now.positive, &now.phantom, &now.links, &now.fixed) {
                    self.set_uses(*t, now);
                    changed = true;
                }
            }
        }
        // Which parameters are only negative depends on which are strictly
        // positive, not the other way round.
        for (t, _) in &arms {
            *self.negative_mut(*t) = vec![true; self.dict_arity(*t)];
        }
        let mut changed = true;
        while changed {
            changed = false;
            for (t, arms) in &arms {
                let only = |p: usize| arms.iter().all(|arm| arm.fields.iter().all(|f| self.var_negative(f, arm.n_vars - 1 - p, true)));
                let now: Vec<bool> = (0..self.dict_arity(*t)).map(only).collect();
                let was = self.negative_mut(*t);
                if *was != now {
                    *was = now;
                    changed = true;
                }
            }
        }
    }

    fn set_uses(&mut self, id: TyId, uses: Uses) {
        if self.dict_ty(id).is_some() {
            return self.set_dict_uses(id, uses);
        }
        let ti = &mut self.g.tys[id.0 as usize];
        (ti.positive, ti.phantom, ti.links, ti.fixed) = (uses.positive, uses.phantom, uses.links, uses.fixed);
    }

    /// `TyInfo`'s `positive`, `phantom`, `links` and `fixed` for `tid`, with
    /// constructors `arms`, given those of the types they hold.
    fn polarity(&self, tid: TyId, arms: &[Arm]) -> Uses {
        let np = self.dict_arity(tid);
        let (mut positive, mut phantom, mut fixed) = (vec![true; np], vec![true; np], self.uses(tid).fixed.to_vec());
        let mut links: BTreeMap<(usize, usize), bool> = BTreeMap::new();
        for arm in arms {
            for p in 0..np {
                let used = self.param_uses(arm, p);
                let held = used.fields.into_iter().max().unwrap_or_default().max(used.lost);
                positive[p] &= held <= Holds::Positively;
                phantom[p] &= held == Holds::No;
                for (q, h) in used.params.into_iter().enumerate().filter(|(q, h)| *q != p && *h > Holds::No) {
                    *links.entry((p, q)).or_default() |= h == Holds::Anyhow;
                }
                let idx = arm.n_vars - 1 - p;
                fixed[p] |= arm.fields.iter().any(|t| self.var_fixed(t, idx));
            }
        }
        // Several values say more together: `a == b` by one constructor and
        // `b == c` by another say `a == c`.
        let mut changed = true;
        while changed {
            changed = false;
            let known: Vec<_> = links.iter().map(|(k, m)| (*k, *m)).collect();
            for ((p, q), m) in &known {
                for ((_, r), n) in known.iter().filter(|((from, r), _)| from == q && r != p) {
                    let old = links.get(&(*p, *r)).copied();
                    let new = old.unwrap_or(false) || *m || *n;
                    if old != Some(new) {
                        links.insert((*p, *r), new);
                        changed = true;
                    }
                }
            }
        }
        Uses { positive, phantom, links: links.into_iter().map(|((p, q), m)| (p, q, m)).collect(), fixed }
    }

    /// How `arm` holds parameter `p` of its type, whatever type that is.
    fn param_uses(&self, arm: &Arm, p: usize) -> ParamUses {
        let (tys, told) = (BTreeSet::new(), Told::new());
        let mut start = arm.nothing();
        start[p] = Holds::Positively;
        let learned = arm.learn(self, &tys, &told, start);
        let lost = if learned.lost.is_some() { Holds::Anyhow } else { Holds::No };
        let look = Look { el: self, tys: &tys, told: &told, vars: learned.vars };
        let fields = arm.fields.iter().map(|t| look.holds(t, 0, true)).collect();
        let mut params = look.vars;
        params.truncate(arm.n_params);
        ParamUses { fields, params, lost }
    }

    /// A type equation of `tid` that mentions parameter `p`: one of its
    /// header's (with `None`), else the first of a constructor's. Such a
    /// parameter is invariant (SPEC §7.5): equal types have the same values
    /// at every place (§9.3), and a constructor's equation fixes the
    /// parameter for its values.
    pub fn param_equation(&self, tid: TyId, p: usize) -> Option<(Option<ConId>, super::tyeq::TyEq)> {
        if self.dict_ty(tid).is_some() {
            return None;
        }
        let np = self.g.arity_ty(tid);
        let mentions = |q: &super::tyeq::TyEq, idx: usize| occurs_var(&q.lhs, idx) || occurs_var(&q.rhs, idx);
        // The header's are over the parameters.
        if let Some(q) = self.ty_teqs.get(&tid).and_then(|qs| qs.iter().find(|q| mentions(q, np - 1 - p))) {
            return Some((None, q.clone()));
        }
        self.g.tys[tid.0 as usize].ctors.iter().find_map(|c| {
            let teqs = self.con_teqs.get(c)?;
            // Over the type's parameters, then the constructor's fields.
            let idx = np + self.g.cons[c.0 as usize].fields.len() - 1 - p;
            teqs.iter().find(|q| mentions(q, idx)).map(|q| (Some(*c), q.clone()))
        })
    }

    /// Why parameter `p` of `tid` is fixed (`TyInfo::fixed`), as a clause
    /// that ends a sentence about it: the equation that mentions it, of the
    /// type or of one a field holds it in.
    pub fn fixed_by(&self, tid: TyId, p: usize) -> Option<Text> {
        let mut seen = vec![(tid, p)];
        let mut at = (tid, p);
        // The fields that hold it on the way to the equation.
        let mut held = Vec::new();
        loop {
            let (t, p) = at;
            if let Some((c, q)) = self.param_equation(t, p) {
                let by = match c {
                    Some(c) => text!("constructor `{}` of `{}` fixes its parameter with `{}`", self.named_con(c), self.named_ty(t), q.text),
                    None => text!("`{}` needs `{}`", self.named_ty(t), q.text),
                };
                held.push(by);
                return Some(held.joined(", and "));
            }
            let (arm, field, next) = self.type_arms(t).iter().enumerate().find_map(|(k, arm)| {
                arm.fields.iter().enumerate().find_map(|(i, ft)| Some((k, i, self.fixing(ft, arm.n_vars - 1 - p, &seen)?)))
            })?;
            let (of, to) = (self.named_held(t), self.named_held(next.0));
            let within = if self.dict_ty(t).is_some() {
                text!("`{of}`")
            } else {
                let c = self.g.tys[t.0 as usize].ctors[arm];
                text!("field `{}` of `{of}`", field_named(&self.g.cons[c.0 as usize].fields[field].0))
            };
            held.push(text!("{within} holds it in {} `{to}`", super::tyeq::article(&to)));
            seen.push(next);
            at = next;
        }
    }

    /// The type, and its fixed parameter, that `t` holds variable `idx` in
    /// (`var_fixed`), other than those `seen`.
    fn fixing(&self, t: &Tm, idx: usize, seen: &[(TyId, usize)]) -> Option<(TyId, usize)> {
        if let Tm::TyConApp(t2, args) = t {
            let fixed = self.uses(*t2).fixed;
            let here = args.iter().enumerate().find(|(k, a)| fixed.get(*k).copied().unwrap_or(false) && occurs_var(a, idx) && !seen.contains(&(*t2, *k)));
            if let Some((k, _)) = here {
                return Some((*t2, k));
            }
        }
        let mut found = None;
        t.any_sub(|x, k| {
            found = self.fixing(x, idx + k, seen);
            found.is_some()
        });
        found
    }

    /// Constructor `c` as its `match` arms see it (SPEC §5.2).
    pub(super) fn arm(&self, c: ConId) -> Arm {
        let ci = &self.g.cons[c.0 as usize];
        let n = ci.fields.len();
        let np = self.g.arity_ty(ci.ty);
        let vars = self.dict_vars(self.g.tys[ci.ty.0 as usize].params.iter().map(|p| &p.1), n);
        let depth = np + n;
        let mut clues = Vec::new();
        let mut fields = Vec::new();
        for (i, f) in ci.fields.iter().enumerate() {
            let t = crate::core::rename_free(&f.3, 0, &|j| j + (n - i));
            self.alias_clues(&t, 0, &vars, ClueAt::Field(i), &mut Vec::new(), &mut clues);
            let t = vars.canon(self, &self.unfold_types(&t, depth, &mut Vec::new()), 0);
            self.clues(&t, 0, ClueAt::Field(i), &mut clues);
            fields.push(t);
        }
        // The header's equations are over the parameters.
        // An equation may hold a dictionary found after it was read.
        let solved = |t: &Tm, over: usize| crate::core::zonk_metas(&self.g, over, t);
        let up = |t: &Tm| crate::core::rename_free(&solved(t, np), 0, &|j| j + n);
        let header = self.ty_teqs.get(&ci.ty).into_iter().flatten().map(|q| (up(&q.lhs), up(&q.rhs), q.span));
        let own = self.con_teqs.get(&c).into_iter().flatten().map(|q| (solved(&q.lhs, depth), solved(&q.rhs, depth), q.span));
        for (l, r, span) in header.chain(own) {
            let at = ClueAt::Own(span);
            for t in [&l, &r] {
                self.alias_clues(t, 0, &vars, at, &mut Vec::new(), &mut clues);
            }
            self.equal_clues(&l, &r, 0, &vars, at, &mut clues);
        }
        let tys = vars.tys(self, self.g.tys[ci.ty.0 as usize].params.iter().map(|p| &p.1), ci.fields.iter().map(|f| &f.3));
        self.marked_arm(Arm { n_params: vars.arity(), n_vars: vars.arity() + n, fields, clues }, tys)
    }

    /// `arm`, with what the marks of kinds say of its type constructors
    /// (`open_marks`). `tys`: its variables' types.
    fn marked_arm(&self, mut arm: Arm, mut tys: Vec<Val>) -> Arm {
        for t in &mut arm.fields {
            *t = self.open_marks(t, &mut tys);
        }
        for clue in &mut arm.clues {
            // Nothing is known of what a clue's own binders are.
            tys.resize(arm.n_vars + clue.under, Val::Error);
            for t in clue.named() {
                t.held = self.open_marks(&t.ty, &mut tys);
            }
            tys.truncate(arm.n_vars);
        }
        arm
    }

    /// `t`, a type over variables of types `tys`, as an arm of its own: how
    /// it holds each is `param_uses`.
    pub(super) fn arm_of(&self, t: &Tm, tys: &[Val]) -> Arm {
        let n = tys.len();
        let mut clues = Vec::new();
        let vars = self.written_vars(n);
        self.alias_clues(t, 0, &vars, ClueAt::Field(0), &mut Vec::new(), &mut clues);
        let t = vars.canon(self, &self.unfold_types(t, n, &mut Vec::new()), 0);
        self.clues(&t, 0, ClueAt::Field(0), &mut clues);
        self.marked_arm(Arm { n_params: n, n_vars: n, fields: vec![t], clues }, tys.to_vec())
    }

    /// Does field `field` of `arm` hold its variable `v` (by level) other
    /// than `mark` says? With `whole`, or does the arm say something of `v`
    /// that can't be followed?
    pub(super) fn arm_breaks(&self, arm: &Arm, field: usize, v: usize, mark: Arrow, whole: bool) -> bool {
        let (t, idx) = (&arm.fields[field], arm.n_vars - 1 - v);
        let used = self.param_uses(arm, v);
        let keeps = match mark {
            Arrow::Neg => self.var_negative(t, idx, true),
            _ => used.fields[field] <= Holds::Positively,
        };
        !keeps || whole && used.lost > Holds::No || self.var_fixed(t, idx)
    }

    /// Does `t`, its marks opened, hold variable `idx` only strictly
    /// positively?
    pub(super) fn var_positive(&self, t: &Tm, idx: usize) -> bool {
        let (tys, told) = (BTreeSet::new(), Told::new());
        let mut vars = vec![Holds::No; idx + 1];
        vars[0] = Holds::Positively;
        Look { el: self, tys: &tys, told: &told, vars }.holds(t, 0, true) <= Holds::Positively
    }

    /// The constructors of `t`; a type an instance gives has one, with that
    /// type as its field.
    fn type_arms(&self, t: TyId) -> Vec<Arm> {
        if self.dict_ty(t).is_none() {
            return self.g.tys[t.0 as usize].ctors.iter().map(|c| self.arm(*c)).collect();
        }
        let Some((vars, fields)) = self.dict_ty_fields(t) else { return Vec::new() };
        let mut clues = Vec::new();
        fields.iter().for_each(|f| self.clues(f, 0, ClueAt::Field(0), &mut clues));
        let tys = vars.tys(self, self.dict_ty_params(t), std::iter::empty());
        vec![self.marked_arm(Arm { n_params: vars.arity(), n_vars: vars.arity(), fields, clues }, tys)]
    }

    /// The equation `l == r`, under `under` binders inside a declaration with
    /// variables `vars`, and what a value of either side can say.
    fn equal_clues(&self, l: &Tm, r: &Tm, under: usize, vars: &DictVars, at: ClueAt, out: &mut Vec<Clue>) {
        // Read from an instance, a class's type is the type it gives, whose
        // parts are equal to the other's.
        let depth = under + vars.written();
        let side = |t: &Tm| vars.canon(self, &self.unfold_types(&self.given_types(t, depth), depth, &mut Vec::new()), under);
        let (l, r) = (side(l), side(r));
        for t in [&l, &r] {
            self.clues(t, under, at, out);
        }
        let mut eqs = Vec::new();
        split_teq(&l, &r, under, &mut eqs);
        out.extend(eqs.into_iter().map(|(a, b, under)| Clue { says: Says::Equal(Box::new([Named::new(a), Named::new(b)])), under, at }));
    }

    /// What values of the types in `t`, under `under` binders, can say:
    /// `rep~Rep t`, and `reps~(Unit -> List (Rep t))`.
    fn clues(&self, t: &Tm, under: usize, at: ClueAt, out: &mut Vec<Clue>) {
        if let Some((id, args)) = type_at(t) {
            // Of a type of another module only its links count: it can't
            // name a type of this one.
            let own = self.dict_ty(id).map_or_else(|| *self.g.tys[id.0 as usize].module == *self.cur, |t| t.module == self.cur);
            if !args.is_empty() && (own || !self.uses(id).links.is_empty()) {
                out.push(Clue { says: Says::Type(id, args.into_iter().map(Named::new).collect()), under, at });
            }
        } else if let (Tm::Def(d), args) = t.spine_cloned() {
            if self.is_type_fn(*d) {
                out.push(Clue { says: Says::Call(*d, args.into_iter().map(Named::new).collect()), under, at });
            }
        }
        parts(t, |x, n| self.clues(x, under + n, at, out));
    }

    /// The type equations of the function types in `t`, under `under` of
    /// a declaration's variables, as written: `f~(u~Type -> u -> Int, u == Bad)`.
    /// They are kept with the alias that stands for the parameter's type
    /// (`alias_teqs`), which `unfold_types` unfolds. `open`: as there.
    fn alias_clues(&self, t: &Tm, under: usize, vars: &DictVars, at: ClueAt, open: &mut Vec<DefId>, out: &mut Vec<Clue>) {
        if self.alias_teqs.is_empty() {
            return;
        }
        let depth = under + vars.written();
        if let (Tm::Def(d), args) = t.spine() {
            let env = self.g.id_env(depth);
            let vals: Vec<Val> = args.iter().map(|a| eval(&self.g, &env, a)).collect();
            for q in self.alias_teqs.get(d).into_iter().flatten() {
                let mut env = vals.clone();
                env.push(Val::var(depth));
                let side = |t: &Tm| quote(&self.g, depth + 1, &eval(&self.g, &crate::core::Env::from(env.clone()), &crate::core::zonk_metas(&self.g, env.len(), t)));
                self.equal_clues(&side(&q.lhs), &side(&q.rhs), under + 1, vars, at, out);
            }
            if self.is_type_fn(*d) {
                if open.contains(d) {
                    // Its own call's equations at other arguments.
                    if self.def_reaches_alias_teqs(*d) {
                        let args = args.iter().map(|a| vars.canon(self, a, under)).collect();
                        out.push(Clue { says: Says::Anything(args), under, at });
                    }
                } else if let Some(body) = &self.g.defs[d.0 as usize].body {
                    let v = args.iter().zip(vals).fold(eval(&self.g, &crate::core::Env::new(), body), |f, (_, a)| crate::core::elim(&self.g, f, crate::core::Elim::App(a, Icit::Expl)));
                    open.push(*d);
                    self.alias_clues(&quote(&self.g, depth, &v), under, vars, at, open, out);
                    open.pop();
                }
            }
        }
        parts(t, |x, n| self.alias_clues(x, under + n, vars, at, open, out));
    }

    /// Is `d` a definition giving a type that is known: not a class's type,
    /// nor one with no body?
    fn is_type_fn(&self, d: DefId) -> bool {
        let info = &self.g.defs[d.0 as usize];
        info.body.is_some() && crate::core::is_type_former(&info.ty) && self.g.assoc_def(d).is_none()
    }

    /// Does `d`'s body mention one of `tys`, through the definitions it
    /// mentions?
    fn def_reaches_ty(&self, d: DefId, tys: &BTreeSet<TyId>) -> bool {
        self.tys_reached(d).iter().any(|t| tys.contains(t))
    }

    /// The types that `d`'s body mentions, through the definitions it
    /// mentions, those that instances give among them.
    fn tys_reached(&self, d: DefId) -> Vec<TyId> {
        let mut named = Vec::new();
        for e in self.defs_reached(d) {
            self.g.defs[e.0 as usize].body.iter().for_each(|b| tys_in(b, &mut named));
            named.extend(self.dict_tys_of(e));
        }
        named
    }

    /// Can what `d` gives be a type, or hold one: `mk` with `record Any`
    /// holding a `t~Type`, not a function giving a number?
    fn may_give_type(&self, d: DefId) -> bool {
        let mut result = &self.g.defs[d.0 as usize].ty;
        while let Tm::Pi(_, _, _, _, b, _) = result {
            result = b;
        }
        self.may_hold_type(result, true, &mut BTreeSet::new(), &mut BTreeSet::new())
    }

    /// Can a value of type `t` be a type, or hold one? `vars`: one whose type
    /// is a variable can. Not in a declaration, whose parameters are what
    /// it is given, looked at where it is.
    fn may_hold_type(&self, t: &Tm, vars: bool, tys: &mut BTreeSet<TyId>, defs: &mut BTreeSet<DefId>) -> bool {
        let here = match t {
            Tm::Univ(_) => true,
            Tm::Var(_) => vars,
            Tm::TyCon(x) | Tm::TyConApp(x, _) => tys.insert(*x) && {
                let ctors = &self.g.tys[x.0 as usize].ctors;
                ctors.iter().any(|c| self.g.cons[c.0 as usize].fields.iter().any(|f| self.may_hold_type(&f.3, false, tys, defs)))
            },
            Tm::Def(d) => defs.insert(*d) && self.g.defs[d.0 as usize].body.as_ref().is_some_and(|b| self.may_hold_type(b, false, tys, defs)),
            _ => false,
        };
        here || t.any_sub(|x, _| self.may_hold_type(x, vars, tys, defs))
    }

    /// The types `t` mentions, and those the calls left stuck in it reach
    /// (`Look::stuck`).
    fn tys_named(&self, t: &Tm, out: &mut Vec<TyId>) {
        tys_in(t, out);
        let mut defs = Vec::new();
        crate::core::defs_in(t, &mut defs);
        defs.into_iter().filter(|d| self.may_give_type(*d)).for_each(|d| out.extend(self.tys_reached(d)));
    }

    fn def_reaches_alias_teqs(&self, d: DefId) -> bool {
        self.defs_reached(d).iter().any(|e| self.alias_teqs.contains_key(e))
    }

    /// `d` and the definitions its body reaches.
    fn defs_reached(&self, d: DefId) -> BTreeSet<DefId> {
        let mut seen = BTreeSet::from([d]);
        let mut stack = vec![d];
        while let Some(x) = stack.pop() {
            let mut out = Vec::new();
            if let Some(b) = &self.g.defs[x.0 as usize].body {
                crate::core::defs_in(b, &mut out);
            }
            stack.extend(out.into_iter().filter(|y| seen.insert(*y)));
        }
        seen
    }

    /// `t`, over `depth` variables, with each definition in it that gives
    /// a type unfolded, wherever it is: an alias stands for its definition
    /// (SPEC §5.2), so `f~Takes` with `type Takes = f~(Bad -> Nat)` holds
    /// `Bad` to the left of an `->`. A definition that gives something else
    /// (a function a refinement calls) is left as it is. `open` holds the
    /// definitions being unfolded that can reach themselves: a recursive
    /// type function stuck on a variable is left as it is inside its own
    /// unfolding, so the unfolding ends; the checks take its arguments
    /// where its parameters put them (`def_polarity`).
    pub(super) fn unfold_types(&self, t: &Tm, depth: usize, open: &mut Vec<DefId>) -> Tm {
        if let Some(d) = crate::core::head_def(t) {
            let info = &self.g.defs[d.0 as usize];
            // A class's type is what an instance gives, not known while the
            // type is checked (SPEC §9.8): it is left as it is.
            if !open.contains(&d) && info.body.is_some() && crate::core::is_type_former(&info.ty) && self.g.assoc_def(d).is_none() {
                let v = force(&self.g, eval(&self.g, &self.g.id_env(depth), t));
                if !matches!(&v, Val::Neutral(Head::Def(e), _) if *e == d) {
                    let u = quote(&self.g, depth, &v);
                    let recursive = self.reaches_itself(d);
                    if recursive {
                        open.push(d);
                    }
                    let r = self.unfold_types(&u, depth, open);
                    if recursive {
                        open.pop();
                    }
                    return r;
                }
            }
        }
        t.map_sub(|x, k| self.unfold_types(x, depth + k, open))
    }

    /// The polarity of the parameters of `d`, a definition a type holds
    /// as a call left stuck by `unfold_types`: for each parameter, whether
    /// it is strictly positive, whether it occurs only negatively, and
    /// whether it is fixed (`var_fixed`), in what `d` gives (SPEC §5.2).
    /// Worked out as a type's parameters are,
    /// a fixpoint starting from both, over `d` and the recursive functions
    /// giving types that its body reaches, each call to one of them taken
    /// at the polarity found so far. Anything else promises nothing: a
    /// definition with no body, one giving no type, a class's type.
    pub(crate) fn def_polarity(&self, d: DefId) -> ParamPolarity {
        if let Some(p) = self.def_polarity.borrow().get(&d) {
            return p.clone();
        }
        let arity = |e: DefId| {
            let mut n = 0;
            let mut t = &self.g.defs[e.0 as usize].ty;
            while let Tm::Pi(_, _, _, _, b, _) = t {
                n += 1;
                t = b;
            }
            n
        };
        let open = |e: DefId| {
            let info = &self.g.defs[e.0 as usize];
            info.body.is_some() && crate::core::is_type_former(&info.ty) && self.g.assoc_def(e).is_none() && self.reaches_itself(e)
        };
        if !open(d) {
            let n = arity(d);
            return (vec![false; n], vec![false; n], vec![false; n]);
        }
        // `d` and the recursive functions giving types that it reaches
        // through functions giving types: only those are unfolded, so only
        // calls of those are left stuck.
        let mut group = vec![d];
        let mut seen = BTreeSet::from([d]);
        let mut k = 0;
        while k < group.len() {
            let mut out = Vec::new();
            if let Some(b) = &self.g.defs[group[k].0 as usize].body {
                crate::core::defs_in(b, &mut out);
            }
            for e in out {
                let info = &self.g.defs[e.0 as usize];
                if seen.insert(e) && info.body.is_some() && crate::core::is_type_former(&info.ty) {
                    group.push(e);
                }
            }
            k += 1;
        }
        group.retain(|e| *e == d || open(*e));
        // Each one's body, as `unfold_types` gives a call of it on its
        // parameters.
        let bodies: Vec<Arm> = group
            .iter()
            .map(|e| {
                let n = arity(*e);
                let mut t = Tm::Def(*e);
                let mut ty = &self.g.defs[e.0 as usize].ty;
                let mut k = 0;
                while let Tm::Pi(_, m, i, _, b, _) = ty {
                    t = Tm::App(Rc::new(t), Rc::new(Tm::Var(n - 1 - k)), *i, *m, crate::core::Pos::NONE);
                    ty = b;
                    k += 1;
                }
                let mut tys = Vec::new();
                let mut kind = eval(&self.g, &crate::core::Env::new(), &self.g.defs[e.0 as usize].ty);
                while let Val::Pi(_, _, _, a, c, _) = force(&self.g, kind) {
                    kind = apply_closure(&self.g, &c, Val::var(tys.len()));
                    tys.push((*a).clone());
                }
                tys.truncate(n);
                self.arm_of(&t, &tys)
            })
            .collect();
        for (b, e) in bodies.iter().zip(&group) {
            self.def_polarity.borrow_mut().insert(*e, (vec![true; b.n_params], vec![true; b.n_params], vec![false; b.n_params]));
        }
        let mut changed = true;
        while changed {
            changed = false;
            for (b, e) in bodies.iter().zip(&group) {
                let (n, body) = (b.n_params, &b.fields[0]);
                let positive = |p: usize| {
                    let used = self.param_uses(b, p);
                    used.lost.max(used.fields[0]) <= Holds::Positively
                };
                let pos: Vec<bool> = (0..n).map(positive).collect();
                let neg: Vec<bool> = (0..n).map(|p| self.var_negative(body, n - 1 - p, true)).collect();
                let fixed: Vec<bool> = (0..n).map(|p| self.var_fixed(body, n - 1 - p)).collect();
                let now = (pos, neg, fixed);
                if self.def_polarity.borrow().get(e) != Some(&now) {
                    changed = true;
                    self.def_polarity.borrow_mut().insert(*e, now);
                }
            }
        }
        self.def_polarity.borrow()[&d].clone()
    }

    /// The arguments of a call `t` with definition `d` at its head, each
    /// with whether `d` holds it strictly positively and whether only
    /// negatively (`def_polarity`).
    fn def_args<'t>(&self, d: DefId, t: &'t Tm) -> Vec<(&'t Tm, bool, bool)> {
        let (pos, neg, _) = self.def_polarity(d);
        let (_, args) = t.spine();
        args.into_iter()
            .enumerate()
            .map(|(k, a)| (&**a, pos.get(k).copied().unwrap_or(false), neg.get(k).copied().unwrap_or(false)))
            .collect()
    }

    /// The function giving a type, left stuck by `unfold_types`, whose
    /// argument holding `me` is why `t` fails `ty_positive`, if that
    /// (rather than an `->` or a type constructor) is the first reason.
    fn def_holder(&self, t: &Tm, me: TyId) -> Option<DefId> {
        // `Some(None)`: `t` fails for another reason first.
        fn go(el: &Elab, t: &Tm, me: TyId) -> Option<Option<DefId>> {
            if el.ty_positive(t, me) {
                return None;
            }
            match t {
                Tm::Pi(_, _, _, a, b, _) if !occurs_ty(a, me) => go(el, b, me),
                Tm::TyConApp(t2, args) if *t2 != me => {
                    let positive = el.uses(*t2).positive;
                    args.iter().enumerate().find_map(|(k, a)| if positive.get(k).copied().unwrap_or(false) { go(el, a, me) } else { occurs_ty(a, me).then_some(None) })
                }
                Tm::Case(s, c) if !occurs_ty(s, me) => case_arms(c).find_map(|(_, b)| go(el, b, me)),
                Tm::App(..) => match t.spine().0 {
                    Tm::Def(d) => el.def_args(*d, t).into_iter().find_map(|(a, p, _)| if p { go(el, a, me) } else { occurs_ty(a, me).then_some(Some(*d)) }),
                    _ => Some(None),
                },
                _ => Some(None),
            }
        }
        go(self, t, me).flatten()
    }

    /// The function whose call, left stuck in `t`, is alone why `me` may not
    /// be strictly positive in it (`Look::stuck`).
    fn stuck_holder(&self, t: &Tm, me: TyId) -> Option<DefId> {
        fn without(el: &Elab, t: &Tm) -> Tm {
            match t {
                Tm::Def(d) if el.may_give_type(*d) => Tm::Error,
                _ => t.map_sub(|x, _| without(el, x)),
            }
        }
        let mut defs = Vec::new();
        crate::core::defs_in(t, &mut defs);
        defs.retain(|d| self.may_give_type(*d));
        // Where only a call's argument is why, the argument is to blame.
        if defs.is_empty() || self.def_holder(t, me).is_some() || !self.ty_positive(&without(self, t), me) {
            return None;
        }
        // One that gives `me` itself before one that says something of it.
        let one = BTreeSet::from([me]);
        defs.iter().find(|d| self.def_reaches_ty(**d, &one)).or(defs.first()).copied()
    }

    /// The first definition in `t`, over `depth` variables, that gives a
    /// type in which `me` isn't strictly positive once unfolded.
    fn hiding_def(&self, t: &Tm, depth: usize, me: TyId) -> Option<DefId> {
        // An inline refinement has no name to give.
        if let Some(d) = crate::core::head_def(t).filter(|d| !crate::core::is_anon_alias(&self.g, *d)) {
            let u = self.unfold_types(t, depth, &mut Vec::new());
            if crate::core::head_def(&u) != Some(d) && !self.ty_positive(&u, me) {
                return Some(d);
            }
        }
        let mut found = None;
        t.any_sub(|x, k| {
            found = self.hiding_def(x, depth + k, me);
            found.is_some()
        });
        found
    }

    /// Does definition `d`'s body reach `d` through the definitions it
    /// mentions?
    fn reaches_itself(&self, d: DefId) -> bool {
        let mut seen = BTreeSet::new();
        let mut stack = vec![d];
        while let Some(x) = stack.pop() {
            let mut out = Vec::new();
            if let Some(b) = &self.g.defs[x.0 as usize].body {
                crate::core::defs_in(b, &mut out);
            }
            for y in out {
                if y == d {
                    return true;
                }
                if seen.insert(y) {
                    stack.push(y);
                }
            }
        }
        false
    }

    /// The module's types that have to do with each other, each group a
    /// strongly connected component of "has a constructor that mentions", in
    /// a field or an equation. The edges are found from the types each
    /// mentions, so the time is the constructors' size, not that times the
    /// module's types (#926).
    fn type_groups(&self, tys: &[TyId], arms: &HashMap<TyId, Vec<Arm>>) -> TypeGroups {
        let at: HashMap<TyId, usize> = tys.iter().enumerate().map(|(k, t)| (*t, k)).collect();
        let edges = |clues: bool| -> Vec<Vec<usize>> {
            let to = |from: &TyId| {
                let mut named = Vec::new();
                for arm in &arms[from] {
                    arm.fields.iter().for_each(|t| self.tys_named(t, &mut named));
                    for c in arm.clues.iter().filter(|_| clues) {
                        // What the others name is part of a field or an equation.
                        if let Says::Equal(sides) = &c.says {
                            sides.iter().for_each(|t| self.tys_named(&t.ty, &mut named));
                        }
                    }
                }
                let mut to: Vec<usize> = named.iter().filter_map(|t| at.get(t).copied()).collect();
                to.sort_unstable();
                to.dedup();
                to
            };
            tys.iter().map(to).collect()
        };
        let components = |edges: &[Vec<usize>]| {
            cycles(edges).into_iter().map(|g| g.into_iter().map(|k| tys[k]).collect::<BTreeSet<TyId>>()).collect::<Vec<_>>()
        };
        TypeGroups { related: components(&edges(true)), recursive: components(&edges(false)) }
    }

    fn module_arms(&self, tys: &[TyId]) -> HashMap<TyId, Vec<Arm>> {
        tys.iter().map(|t| (*t, self.type_arms(*t))).collect()
    }

    /// What a value of each type of `group` tells of its arguments, as to
    /// `tys`, some of the group: the least fixpoint over their constructors.
    fn told(&self, group: &BTreeSet<TyId>, tys: &BTreeSet<TyId>, arms: &HashMap<TyId, Vec<Arm>>) -> Told {
        let mut told: Told = group.iter().map(|t| (*t, vec![Holds::No; self.dict_arity(*t)])).collect();
        let mut changed = true;
        while changed {
            changed = false;
            for t in group {
                let mut now = told[t].clone();
                for arm in &arms[t] {
                    let learned = arm.learn(self, tys, &told, arm.nothing());
                    now.iter_mut().zip(&learned.vars).for_each(|(n, h)| *n = (*n).max(*h));
                }
                // Several values say more together (`polarity`).
                let direct = now.clone();
                for (p, q, moved) in self.uses(*t).links {
                    now[*q] = now[*q].max(through(direct[*p], *moved));
                }
                if now != told[t] {
                    told.insert(*t, now);
                    changed = true;
                }
            }
        }
        told
    }

    /// How constructor `arm` fails strict positivity in `tys`, if it does:
    /// what it learns, its fields that fail, and whether each does so as it
    /// is written, whatever is learned.
    fn failing(&self, arm: &Arm, tys: &BTreeSet<TyId>, told: &Told) -> (Learned, Vec<(usize, bool)>) {
        let learned = arm.learn(self, tys, told, arm.nothing());
        let plain = Look::of(self, tys, told);
        let look = Look { el: self, tys, told, vars: learned.vars.clone() };
        let fails = |(k, t): (usize, &Tm)| (look.holds(t, 0, true) == Holds::Anyhow).then(|| (k, plain.holds(t, 0, true) == Holds::Anyhow));
        let fields = arm.fields.iter().enumerate().filter_map(fails).collect();
        (learned, fields)
    }

    /// Strict positivity of each type in the constructors of the types
    /// declared with it that have to do with it (SPEC §5.2), its own
    /// included, as their `match` arms see them. Gives the types that fail
    /// it.
    fn check_strict_positivity(
        &mut self,
        m: &ast::Module,
        ids: &[Option<Sym>],
        arms: &HashMap<TyId, Vec<Arm>>,
        groups: &TypeGroups,
    ) -> BTreeSet<TyId> {
        let mut failures: Vec<Failure> = Vec::new();
        for group in &groups.related {
            for tys in self.holding(group, arms, &groups.recursive) {
                failures.extend(self.group_failures(group, &tys, arms));
            }
        }
        let mut rejected = BTreeSet::new();
        for f in &failures {
            rejected.extend([f.ty, f.me]);
        }
        for (d, id) in m.decls.iter().zip(ids) {
            let Some(Sym::Ty(tid)) = id else { continue };
            for f in failures.iter().filter(|f| f.ty == *tid && f.shown) {
                let diag = self.positivity_error(d, f, arms, groups);
                self.err(diag);
            }
        }
        for (d, id) in m.decls.iter().zip(ids) {
            let Some(Sym::Def(inst)) = id else { continue };
            for f in failures.iter().filter(|f| f.shown) {
                if self.dict_ty(f.ty).is_none_or(|t| t.inst != *inst) {
                    continue;
                }
                let diag = self.dict_ty_error(d, f, arms);
                self.err(diag);
            }
        }
        rejected
    }

    /// The types of `group` that hold values of each other, as strongly
    /// connected components: a type that only says something of another in an
    /// equation holds no values of it (`Fun : t == (Dyn -> Int)`).
    fn holding(&self, group: &BTreeSet<TyId>, arms: &HashMap<TyId, Vec<Arm>>, recursive: &[BTreeSet<TyId>]) -> Vec<BTreeSet<TyId>> {
        // No equation relates them: what their fields mention.
        if recursive.contains(group) {
            return vec![group.clone()];
        }
        let tys: Vec<TyId> = group.iter().copied().collect();
        let mut edges = vec![Vec::new(); tys.len()];
        for (to, ty) in tys.iter().enumerate() {
            let one = BTreeSet::from([*ty]);
            let told = self.told(group, &one, arms);
            for (from, x) in tys.iter().enumerate() {
                let holds = |arm: &Arm| {
                    let Learned { vars, lost, .. } = arm.learn(self, &one, &told, arm.nothing());
                    let look = Look { el: self, tys: &one, told: &told, vars };
                    lost.is_some() || arm.fields.iter().any(|t| look.holds(t, 0, true) > Holds::No)
                };
                if arms[x].iter().any(holds) {
                    edges[from].push(to);
                }
            }
        }
        cycles(&edges).into_iter().map(|g| g.into_iter().map(|k| tys[k]).collect()).collect()
    }

    /// The constructors of the types `tys` that fail strict positivity in
    /// one of them, given what the types of `group` tell, in the order of the
    /// fields. One that fails only by what another failure's field or type
    /// says isn't shown: that one's error is.
    fn group_failures(&self, group: &BTreeSet<TyId>, tys: &BTreeSet<TyId>, arms: &HashMap<TyId, Vec<Arm>>) -> Vec<Failure> {
        let told = self.told(group, tys, arms);
        let mut out = Vec::new();
        // As to one type alone, to say which one is to blame.
        let mut alone: HashMap<TyId, Told> = HashMap::new();
        for ty in tys {
            // The type itself first, then the others in order.
            let mut mes: Vec<TyId> = tys.iter().copied().collect();
            // An instance's types all together only if none alone says it.
            let all = |x: &TyId| self.dict_ty(*x).is_some_and(|t| t.read.is_none());
            mes.sort_by_key(|x| (x != ty, all(x), *x));
            for (con, arm) in arms[ty].iter().enumerate() {
                let (learned, fields) = self.failing(arm, tys, &told);
                if fields.is_empty() && learned.lost.is_none() {
                    continue;
                }
                let by_one: Vec<_> = mes
                    .iter()
                    .map(|me| {
                        let tys = BTreeSet::from([*me]);
                        let told = alone.entry(*me).or_insert_with(|| self.told(group, &tys, arms));
                        (*me, self.failing(arm, &tys, told))
                    })
                    .collect();
                for (field, plain) in &fields {
                    let fails = |f: &(Learned, Vec<(usize, bool)>), plain: bool| f.1.iter().any(|(k, p)| k == field && (*p || !plain));
                    let (me, learned) = by_one.iter().find(|(_, f)| fails(f, *plain)).map_or((mes[0], &learned), |(me, f)| (*me, &f.0));
                    let why = if *plain { None } else { self.learned_from(arm, *field, learned) };
                    out.push(Failure { ty: *ty, con, me, what: Fails::Field(*field, why), shown: true });
                }
                if let Some(clue) = learned.lost {
                    let me = by_one.iter().find(|(_, (l, _))| l.lost == Some(clue)).map_or(mes[0], |(me, _)| *me);
                    out.push(Failure { ty: *ty, con, me, what: Fails::Lost(clue), shown: true });
                }
            }
        }
        let failing: BTreeSet<TyId> = out.iter().map(|f| f.ty).collect();
        let plain: BTreeSet<(TyId, usize, usize)> = out.iter().filter_map(|f| if let Fails::Field(k, None) = f.what { Some((f.ty, f.con, k)) } else { None }).collect();
        // By what a field that fails itself says, or a value of another type
        // that does.
        let follows = |f: &Failure| {
            let clue = match f.what {
                Fails::Field(_, Some((_, clue))) | Fails::Lost(clue) => &arms[&f.ty][f.con].clues[clue],
                Fails::Field(_, None) => return (false, false),
            };
            let field = matches!(clue.at, ClueAt::Field(k) if plain.contains(&(f.ty, f.con, k)));
            (field, matches!(&clue.says, Says::Type(id, _) if *id != f.ty && failing.contains(id)))
        };
        let why: Vec<(bool, bool)> = out.iter().map(follows).collect();
        // Never all of them.
        let some = why.iter().any(|(field, ty)| !field && !ty);
        out.iter_mut().zip(why).for_each(|(f, (field, ty))| f.shown = !field && !(ty && some));
        out
    }

    /// The variable in field `field` of `arm` that makes it fail by what is
    /// learned of it, and the clue that says it.
    fn learned_from(&self, arm: &Arm, field: usize, learned: &Learned) -> Option<(usize, usize)> {
        let depth = learned.vars.len();
        let known = |v: &usize| learned.vars[*v] > Holds::No && occurs_var(&arm.fields[field], depth - 1 - v);
        let v = (0..depth).filter(known).max_by_key(|v| (learned.vars[*v], std::cmp::Reverse(*v)))?;
        let clue = learned.by.iter().position(|c| c[v] == learned.vars[v])?;
        Some((v, clue))
    }

    /// Why a value of type `id` says that its argument `q` may hold `me`, as
    /// a clause that ends a sentence: the equation of the constructor that
    /// says the most of it, else of any that relates it to another.
    fn told_by(&self, id: TyId, q: usize, me: TyId, arms: &HashMap<TyId, Vec<Arm>>, groups: &TypeGroups) -> Option<Text> {
        if self.dict_ty(id).is_some() {
            return Some(text!("the types that `instance {}` gives say so", self.named_inst(id)));
        }
        let direct = groups.related.iter().find(|g| g.contains(&id)).and_then(|group| {
            let tys = BTreeSet::from([me]);
            let told = self.told(group, &tys, arms);
            let says = |arm: &Arm| arm.learn(self, &tys, &told, arm.nothing()).vars[q];
            let ctors = &self.g.tys[id.0 as usize].ctors;
            // The first of those that say the most.
            let (c, arm, _) = ctors.iter().zip(&arms[&id]).map(|(c, a)| (c, a, says(a))).filter(|x| x.2 > Holds::No).rev().max_by_key(|x| x.2)?;
            let idx = arm.n_vars - 1 - q;
            let eq = self.con_teqs.get(c)?.iter().find(|e| occurs_var(&e.lhs, idx) || occurs_var(&e.rhs, idx))?;
            Some(text!("constructor `{}` of `{}` fixes its parameter with `{}`", self.named_con(*c), self.named_ty(id), eq.text))
        });
        direct.or_else(|| self.fixed_by(id, q))
    }

    /// The error for `f`, of a constructor of the type `d` declares.
    fn positivity_error(&self, d: &ast::Decl, f: &Failure, arms: &HashMap<TyId, Vec<Arm>>, groups: &TypeGroups) -> Diagnostic {
        let (tid, me) = (f.ty, f.me);
        let arm = &arms[&tid][f.con];
        let (name, holder) = (self.named_held(me), self.named_ty(tid));
        let c = self.g.tys[tid.0 as usize].ctors[f.con];
        let con = self.named_con(c);
        let fields = &self.g.cons[c.0 as usize].fields;
        let n = fields.len();
        let teqs: Vec<&super::tyeq::TyEq> = self.ty_teqs.get(&tid).into_iter().flatten().chain(self.con_teqs.get(&c).into_iter().flatten()).collect();
        let written = |k: usize| field_ty_ast(d, f.con, &fields[k].0);
        let help = if me == tid {
            text!("a type may not appear to the left of `->` in its own constructors; this would make the logic inconsistent")
        } else {
            text!("`{name}` holds `{holder}`, so it may not appear to the left of `->` in `{holder}`'s constructors, as in its own; this would make the logic inconsistent")
        };
        let (fi, why) = match f.what {
            Fails::Field(fi, why) => (fi, why),
            Fails::Lost(clue) => {
                let (at, says) = match arm.clues[clue].at {
                    ClueAt::Field(k) => (written(k).map_or(d.span, |e| e.span), text!("field `{}`", field_named(&fields[k].0))),
                    ClueAt::Own(span) => (span, teqs.iter().find(|q| q.span == span).map_or(text!("an equation"), |q| text!("`{}`", q.text))),
                };
                return Diagnostic::error("E0354", text!("`{name}` may occur in a negative position in constructor `{con}`: {says} can say that a type is one that holds `{name}`"), at)
                    .with_note(text!("that type isn't a parameter or a field, so nothing says where its values are used"))
                    .with_help(text!("say it of a type that is a parameter of `{holder}` or a field of `{con}`"));
            }
        };
        let (fname, _, _, ty) = &fields[fi];
        // Where the field's type is written, and in it what puts `me` where
        // it isn't strictly positive.
        let at = written(fi).map_or(d.span, |e| self.positivity_blame(e, me, &decl_locals(d)));
        let fname = field_named(fname);
        let field = if me == tid { text!("field `{fname}`") } else { text!("field `{fname}` of `{holder}`") };
        if let Some((v, clue)) = why {
            let diag = Diagnostic::error("E0354", text!("`{name}` occurs in a negative position in {field}"), at).with_help(help);
            let np = arm.n_params;
            let var = if v < np { self.named_param(tid, v) } else { local_named(&fields[v - np].0) };
            return match &arm.clues[clue] {
                Clue { at: ClueAt::Field(k), says, .. } => {
                    let by = field_named(&fields[*k].0);
                    let note = text!("in a `match` arm for `{con}`, field `{by}` can say that `{var}` is a type that holds `{name}`, so `{name}` can be in field `{fname}`'s type");
                    // The equation it comes from.
                    let idx = np + n - 1 - v;
                    let from = match says {
                        Says::Type(id, args) => args.iter().enumerate().filter(|(_, a)| occurs_var(&a.ty, idx)).find_map(|(q, _)| self.told_by(*id, q, me, arms, groups)),
                        _ => None,
                    };
                    match from {
                        Some(from) => diag.with_note(text!("{note}: {from}")),
                        None => diag.with_note(note),
                    }
                }
                Clue { at: ClueAt::Own(_), .. } => {
                    let texts: Vec<Text> = teqs.iter().map(|q| text!("`{}`", q.text)).collect();
                    let s = if texts.len() == 1 { text!("s") } else { text!("") };
                    diag.with_note(text!("in a `match` arm for `{con}`, {} hold{s}, so `{name}` is in field `{fname}`'s type", texts.joined(", ")))
                }
            };
        }
        // As written, but for the definitions: its marks aren't opened.
        let np = self.g.arity_ty(tid);
        let mut before = self.con_tys(c);
        before.truncate(np + fi);
        let whole = self.unfold_types(ty, np + fi, &mut Vec::new());
        let taker = self.marked_taker(&whole, &mut before, me, &self.g.tys[tid.0 as usize].params);
        let diag = self.negative_place(arm, fi, me, tid, &field, at, taker, help);
        // A definition in the field's type gives a type that fails.
        match self.hiding_def(ty, np + fi, me) {
            Some(h) => diag.with_note(text!("field `{fname}`'s type is checked with `{}` unfolded to its definition", self.named_def(h))),
            None => diag,
        }
    }

    /// The error for `me` not being strictly positive in field `fi` of `arm`,
    /// a constructor of `of`, as written: what puts it where it isn't. `place`
    /// names the field, `at` is where it is written; `taker` is the parameter
    /// whose kind says that it takes `me`, if one does.
    #[allow(clippy::too_many_arguments)]
    fn negative_place(&self, arm: &Arm, fi: usize, me: TyId, of: TyId, place: &Text, at: Span, taker: Option<Text>, help: Text) -> Diagnostic {
        let name = self.named_held(me);
        let t = &arm.fields[fi];
        let params = self.dict_ty(of).is_none().then(|| &self.g.tys[of.0 as usize].params);
        let occurs = |by: Text| Diagnostic::error("E0354", text!("`{name}` occurs in {place} as {by}, which may use it in a negative position"), at);
        if let Some(f) = self.stuck_holder(t, me) {
            let f = self.named_def(f);
            Diagnostic::error("E0354", text!("`{name}` may occur in a negative position in {place}, in what `{f}` gives"), at)
                .with_note(text!("`{f}` isn't unfolded to its end, so nothing says where in what it gives a type is"))
                .with_help(text!("give a type without `{f}`, or make the type a parameter of `{f}`, which may be where it is strictly positive"))
        } else if let Some(f) = params.and_then(|params| self.param_holder(t, me, params, arm.n_vars - params.len())) {
            occurs(text!("an argument of `{f}`, a parameter"))
                .with_help(text!("a recursive type may appear only directly or as an argument of a type that holds only values of it, like `{}`; `{f}` could be any type constructor, unless its kind says that it only holds values of its argument: `{}`", self.prelude_named("List"), self.prelude_example(&text!("{f}~(+Type -> Type)"), true)))
        } else if let Some(f) = self.def_holder(t, me) {
            let f = self.named_def(f);
            occurs(text!("an argument of `{f}`"))
                .with_help(text!("a recursive type may appear only where it is strictly positive; `{f}` uses that parameter to the left of an `->`"))
        } else {
            match self.unmarked_holder(t, me) {
                // As a type constructor, `\t -> Rep t`.
                None if constructor_holder(t, me).is_some() => {
                    let hname = self.named_held(constructor_holder(t, me).unwrap());
                    Diagnostic::error("E0354", text!("`{name}` occurs in {place} as a type constructor given to `{hname}`, which may use it at any type"), at)
                        .with_help(text!("nothing says which types `{hname}` uses `{name}` at, nor where; write in {place} what `{hname}` holds, with `{name}` in it"))
                }
                // Inside a type constructor that doesn't promise positivity.
                Some(h) => {
                    let hname = self.named_held(h);
                    let diag = occurs(text!("an argument of `{hname}`"));
                    if self.dict_ty(h).is_some() || !self.g.tys[h.0 as usize].is_abstract {
                        diag.with_help(text!("a recursive type may appear only where it is strictly positive; `{hname}` uses that parameter to the left of an `->`"))
                    } else if self.dict_ty(me).is_some() {
                        diag.with_note(text!("`{hname}` is abstract, so nothing says where it uses its class's type"))
                    } else {
                        let diag = diag.with_note(text!("a recursive type may appear only directly or in a parameter marked `+`, and `{hname}`'s parameter has no mark"));
                        if self.can_change(&self.g.tys[h.0 as usize].module) {
                            diag.with_help(text!("`{hname}`'s module can mark it `+` if `{hname}` only holds values of it"))
                        } else {
                            diag
                        }
                    }
                }
                None => match taker {
                    Some(f) => Diagnostic::error("E0354", text!("`{name}` occurs in {place} as an argument of `{f}`, whose kind says `-`: it takes values of it"), at)
                        .with_help(text!("a recursive type may be an argument only of a type constructor that holds values of it: `{}`", self.prelude_example(&text!("{f}~(+Type -> Type)"), true))),
                    None => Diagnostic::error("E0354", text!("`{name}` occurs in a negative position in {place}"), at).with_help(help),
                },
            }
        }
    }

    /// The error for `f`, of a type that the instance `d` declares gives.
    fn dict_ty_error(&self, d: &ast::Decl, f: &Failure, arms: &HashMap<TyId, Vec<Arm>>) -> Diagnostic {
        let me = f.me;
        let (name, this) = (self.named_held(me), self.named_held(f.ty));
        let arm = &arms[&f.ty][f.con];
        let read = self.dict_ty(f.ty).and_then(|t| t.read).unwrap_or(0);
        let default = self.default_given(f.ty);
        // What holds it, where the instance's type names that: a type at its
        // instance's dictionary.
        let holder = arm.fields.iter().find_map(|t| holder_of(t, me)).filter(|h| self.dict_ty(*h).is_none());
        let shown = if self.dict_ty(me).is_some() { holder.unwrap_or(me) } else { me };
        let given = super::order::types_given(d).into_iter().nth(read).filter(|_| default.is_none());
        let at = given.map_or(d.span, |e| self.positivity_blame(e, shown, &[]));
        let help = if me == f.ty {
            text!("a type may not hold itself to the left of an `->`; this would make the logic inconsistent")
        } else {
            text!("`{name}` holds `{this}`, so it may not appear to the left of `->` in it; this would make the logic inconsistent")
        };
        let place = if me == f.ty { text!("itself") } else { text!("`{this}`") };
        let diag = match f.what {
            Fails::Field(fi, None) => self.negative_place(arm, fi, me, f.ty, &place, at, None, help),
            Fails::Field(_, Some(_)) => Diagnostic::error("E0354", text!("`{name}` occurs in a negative position in {place}"), at)
                .with_note(text!("`{this}` can say that a type in it is one that holds `{name}`"))
                .with_help(help),
            Fails::Lost(_) => Diagnostic::error("E0354", text!("`{name}` may occur in a negative position in {place}, which can say that a type is one that holds `{name}`"), at)
                .with_note(text!("that type isn't a parameter or a field, so nothing says where its values are used"))
                .with_help(help),
        };
        let diag = match default {
            Some(own) => diag.with_label(text!("the class's default for `{own}` gives it")),
            None => diag,
        };
        match holder.filter(|_| shown != me) {
            Some(h) => diag.with_note(text!("a `{}` may hold a `{name}`", self.named_ty(h))),
            None => diag,
        }
    }

    /// Does `t` hold variable `idx` in a parameter that a value fixes
    /// (`TyInfo::fixed`), at any depth? A position neither strictly
    /// positive nor negative is invariant already.
    pub(super) fn var_fixed(&self, t: &Tm, idx: usize) -> bool {
        let held = |a: &Tm, fixed: bool| if fixed { occurs_var(a, idx) } else { self.var_fixed(a, idx) };
        match t {
            Tm::Pi(_, _, _, a, b, _) => self.var_fixed(a, idx) || self.var_fixed(b, idx + 1),
            Tm::TyConApp(t2, args) => {
                let fixed = self.uses(*t2).fixed;
                args.iter().enumerate().any(|(k, a)| held(a, fixed.get(k).copied().unwrap_or(false)))
            }
            Tm::App(..) => {
                let (h, args) = t.spine();
                let fixed = match h {
                    Tm::Def(d) => self.def_polarity(*d).2,
                    _ => Vec::new(),
                };
                args.iter().enumerate().any(|(k, a)| held(a, fixed.get(k).copied().unwrap_or(false)))
            }
            Tm::Case(_, c) => case_arms(c).any(|(n, b)| self.var_fixed(b, idx + n)),
            Tm::Lam(_, _, _, b) => self.var_fixed(b, idx + 1),
            _ => false,
        }
    }

    /// Does variable `idx` occur in `t` only negatively (#511 `-`)? `pos` is
    /// the polarity of the current position.
    pub(super) fn var_negative(&self, t: &Tm, idx: usize, pos: bool) -> bool {
        match t {
            Tm::Var(i) => !pos || *i != idx,
            Tm::Pi(_, _, _, a, b, _) => self.var_negative(a, idx, !pos) && self.var_negative(b, idx + 1, pos),
            Tm::TyConApp(t2, args) => {
                let UsesOf { positive, negative, .. } = self.uses(*t2);
                args.iter().enumerate().all(|(k, a)| {
                    let is = |of: &[bool]| of.get(k) == Some(&true);
                    // Both: no value holds it at all.
                    is(positive) && (is(negative) || self.var_negative(a, idx, pos)) || is(negative) && self.var_negative(a, idx, !pos) || !occurs_var(a, idx)
                })
            }
            Tm::App(..) if matches!(t.spine().0, Tm::Def(_)) => {
                let Tm::Def(d) = t.spine().0 else { unreachable!() };
                self.def_args(*d, t).into_iter().all(|(a, p, n)| p && (n || self.var_negative(a, idx, pos)) || n && self.var_negative(a, idx, !pos) || !occurs_var(a, idx))
            }
            Tm::App(..) => {
                let (h, args) = t.spine();
                self.var_negative(h, idx, pos) && args.iter().all(|a| !occurs_var(a, idx))
            }
            Tm::Case(s, c) => !occurs_var(s, idx) && case_arms(c).all(|(n, b)| self.var_negative(b, idx + n, pos)),
            Tm::Lam(_, _, _, b) => self.var_negative(b, idx + 1, pos),
            other => !occurs_var(other, idx),
        }
    }

    /// The type constructor parameter (M25) applied to an argument holding
    /// `me`, by name: `f` in `kids~f (Rose f a)`. `t` is a field type under
    /// the type's parameters and the constructor's earlier fields.
    fn param_holder(&self, t: &Tm, me: TyId, params: &[(Name, Tm)], field: usize) -> Option<Text> {
        fn go(t: &Tm, me: TyId, depth: usize, params: &[(Name, Tm)], extra: usize) -> Option<Text> {
            match t {
                Tm::App(..) => {
                    let (h, args) = t.spine();
                    if let Tm::Var(i) = h {
                        if args.iter().any(|a| occurs_ty(a, me)) {
                            // Its level among the type's parameters, if it is one.
                            let lvl = (depth + extra).checked_sub(1 + i)?;
                            return params.get(lvl).map(|p| local_named(&p.0));
                        }
                    }
                    args.iter().find_map(|a| go(a, me, depth, params, extra))
                }
                Tm::Pi(_, _, _, a, b, _) => go(a, me, depth, params, extra).or_else(|| go(b, me, depth + 1, params, extra)),
                Tm::TyConApp(_, args) => args.iter().find_map(|a| go(a, me, depth, params, extra)),
                Tm::Case(_, c) => case_arms(c).find_map(|(n, b)| go(b, me, depth + n, params, extra)),
                _ => None,
            }
        }
        go(t, me, 0, params, params.len() + field)
    }

    /// The type constructor that holds `me` in a parameter not known to be
    /// strictly positive, if that (rather than an `->`) is why `t` fails.
    fn unmarked_holder(&self, t: &Tm, me: TyId) -> Option<TyId> {
        match t {
            Tm::TyConApp(t2, args) if *t2 != me => {
                let positive = self.uses(*t2).positive;
                // One of a dictionary's types before all of them.
                let all = |a: &Tm| type_at(a).and_then(|(x, _)| self.dict_ty(x)).is_some_and(|t| t.read.is_none());
                let (last, first): (Vec<_>, Vec<_>) = args.iter().enumerate().partition(|(_, a)| all(a));
                first.into_iter().chain(last).find_map(|(k, a)| {
                    if positive.get(k).copied().unwrap_or(false) {
                        self.unmarked_holder(a, me)
                    } else if occurs_ty(a, me) {
                        Some(*t2)
                    } else {
                        None
                    }
                })
            }
            Tm::Pi(_, _, _, a, b, _) if !occurs_ty(a, me) => self.unmarked_holder(b, me),
            Tm::Case(_, c) => case_arms(c).find_map(|(_, b)| self.unmarked_holder(b, me)),
            _ => None,
        }
    }

    /// The span to blame in `e`, a field's type as written, for `me` not
    /// being strictly positive in it (E0354): the occurrence of `me` to the
    /// left of an `->`, or in the argument of a type or function that may
    /// use it negatively, following the rules of `ty_positive`. `locals`
    /// are the declaration's parameters and fields, which may stand for
    /// any type. Where the text doesn't show it (an alias unfolded, an
    /// equation), the whole type.
    fn positivity_blame(&self, e: &Expr, me: TyId, locals: &[&str]) -> Span {
        let blamed = self.positivity_culprit(e, me, locals).unwrap_or(e);
        self.first_mention(blamed, me).map_or(blamed.span, |x| x.span)
    }

    /// Does `e`, a type as written, name the type constructor `me`?
    fn names_ty(&self, e: &Expr, me: TyId) -> bool {
        self.type_named(e, None) == Some(Sym::Ty(me))
    }

    /// The first place `e` names `me`, in the order of the text.
    pub(super) fn first_mention<'e>(&self, e: &'e Expr, me: TyId) -> Option<&'e Expr> {
        if self.names_ty(e, me) {
            return Some(e);
        }
        // The parts that are types: not an `if`'s condition, a `match`'s
        // scrutinee or a refinement's predicates.
        let parts: Vec<&Expr> = match &e.kind {
            ExprKind::Arrow(_, a, b) | ExprKind::App(a, b) => vec![a, b],
            ExprKind::Refine(r) => r.types(),
            ExprKind::Own(x) => vec![x],
            ExprKind::Tuple(ts) | ExprKind::List(ts) => ts.iter().collect(),
            ExprKind::If(_, a, b) => vec![a, b],
            ExprKind::Match(_, arms) => arms.iter().map(|arm| &arm.body).collect(),
            _ => Vec::new(),
        };
        parts.into_iter().find_map(|x| self.first_mention(x, me))
    }

    /// The part of `e` that puts `me` where it isn't strictly positive, if
    /// the text shows one.
    fn positivity_culprit<'e>(&self, e: &'e Expr, me: TyId, locals: &[&str]) -> Option<&'e Expr> {
        self.first_mention(e, me)?;
        match &e.kind {
            ExprKind::Arrow(_, a, b) => if self.first_mention(a, me).is_some() { Some(a) } else { self.positivity_culprit(b, me, locals) },
            ExprKind::Refine(r) => match &r.arrow {
                Some((_, b)) if self.first_mention(&r.dom, me).is_none() => self.positivity_culprit(b, me, locals),
                Some(_) => Some(&r.dom),
                None => self.positivity_culprit(&r.dom, me, locals),
            },
            ExprKind::Own(x) => self.positivity_culprit(x, me, locals),
            ExprKind::Tuple(ts) => ts.iter().find_map(|t| self.positivity_culprit(t, me, locals)),
            ExprKind::If(_, a, b) => self.positivity_culprit(a, me, locals).or_else(|| self.positivity_culprit(b, me, locals)),
            ExprKind::Match(_, arms) => arms.iter().find_map(|arm| self.positivity_culprit(&arm.body, me, locals)),
            ExprKind::App(..) => {
                let mut args = Vec::new();
                let mut h = e;
                while let ExprKind::App(f, a) = &h.kind {
                    args.push(&**a);
                    h = f;
                }
                args.reverse();
                // Whether the head holds each argument strictly positively.
                let positive: Vec<bool> = match &h.kind {
                    _ if self.names_ty(h, me) => Vec::new(),
                    ExprKind::Var(n) if locals.contains(&n.as_str()) => Vec::new(),
                    _ => match self.named(h, None, true) {
                        Some(Sym::Ty(t)) => self.g.tys[t.0 as usize].positive.clone(),
                        Some(Sym::Def(d)) => {
                            // The explicit parameters', as the text gives them.
                            let (pos, _, _) = self.def_polarity(d);
                            let mut ty = &self.g.defs[d.0 as usize].ty;
                            let mut out = Vec::new();
                            let mut k = 0;
                            while let Tm::Pi(_, _, i, _, b, _) = ty {
                                if *i == Icit::Expl {
                                    out.push(pos.get(k).copied().unwrap_or(false));
                                }
                                ty = b;
                                k += 1;
                            }
                            out
                        }
                        _ => Vec::new(),
                    },
                };
                args.into_iter().enumerate().find_map(|(k, a)| {
                    if positive.get(k).copied().unwrap_or(false) {
                        self.positivity_culprit(a, me, locals)
                    } else {
                        self.first_mention(a, me).map(|_| a)
                    }
                })
            }
            _ => None,
        }
    }

    /// Does the type `me` occur in `t`, a field of one of its constructors,
    /// only strictly positively, as written (`Look::holds`)?
    fn ty_positive(&self, t: &Tm, me: TyId) -> bool {
        Look::of(self, &BTreeSet::from([me]), &Told::new()).holds(t, 0, true) <= Holds::Positively
    }
}

/// The strongly connected components of `edges` that have a cycle.
fn cycles(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    super::order::sccs(edges).into_iter().filter(|g| g.len() > 1 || edges[g[0]].contains(&g[0])).collect()
}

/// The types of a module that have to do with each other
/// (`Elab::type_groups`).
struct TypeGroups {
    /// The strongly connected components of "has a constructor that
    /// mentions", in a field or an equation, without the types alone in one
    /// that don't mention themselves.
    related: Vec<BTreeSet<TyId>>,
    /// Those of "has a field that mentions": the types that reach themselves
    /// through their fields. A cycle can't leave the module that declares it.
    recursive: Vec<BTreeSet<TyId>>,
}

/// The type written for field `fname` of constructor `ci` of the type
/// `d` declares.
pub(super) fn field_ty_ast<'d>(d: &'d ast::Decl, ci: usize, fname: &str) -> Option<&'d Expr> {
    match &d.kind {
        DeclKind::Enum { ctors, .. } => ctors.get(ci)?.constraints.iter().find_map(|c| match c {
            Constraint::Typed { name, ty, .. } if name.name == fname => Some(ty),
            _ => None,
        }),
        DeclKind::Record { fields, .. } => fields.iter().find(|f| f.name.name == fname).map(|f| &f.ty),
        _ => None,
    }
}

/// The names a type declaration binds: its parameters, its constructors'
/// parameters and its fields.
fn decl_locals(d: &ast::Decl) -> Vec<&str> {
    match &d.kind {
        DeclKind::Enum { params, ctors, .. } => params.iter().map(|p| p.name.name.as_str()).chain(ctors.iter().flat_map(|c| c.params.iter().map(|p| p.name.as_str()))).collect(),
        DeclKind::Record { params, fields, .. } => params.iter().map(|p| p.name.name.as_str()).chain(fields.iter().map(|f| f.name.name.as_str())).collect(),
        _ => Vec::new(),
    }
}

/// The type constructors `t` mentions (each where `occurs_ty` finds it),
/// added to `out`.
fn tys_in(t: &Tm, out: &mut Vec<TyId>) {
    if let Tm::TyCon(x) | Tm::TyConApp(x, _) = t {
        out.push(*x);
    }
    t.each_sub(|x, _| tys_in(x, out));
}

pub fn occurs_ty(t: &Tm, me: TyId) -> bool {
    matches!(t, Tm::TyCon(x) | Tm::TyConApp(x, _) if *x == me) || t.any_sub(|x, _| occurs_ty(x, me))
}

/// A `match`'s arms, each with the number of binders it is under.
pub(super) fn case_arms(c: &CaseTm) -> impl Iterator<Item = (usize, &Tm)> {
    let branches = c.branches.iter().map(|(_, n, b)| (*n, b));
    branches.chain(c.lits.iter().map(|(_, b)| (0, b))).chain(c.default.iter().map(|b| (0, b)))
}
