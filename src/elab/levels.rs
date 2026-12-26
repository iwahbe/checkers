//! Universe levels (SPEC §4): each `Type` a declaration writes, and each use
//! it makes of a declaration that holds one, has a level, inferred here and
//! never written or shown.
//!
//! A pass over a module's elaborated declarations, a group of those that
//! depend on each other at a time, in dependency order. A group is checked
//! at levels of its own, unknowns between which its typing rules give
//! constraints `a + m <= b + n`; the least levels that meet them are the
//! declarations'. A use of a declaration checked before is at those levels,
//! all raised by one unknown: a declaration is generic in its level. Where no
//! levels meet the constraints, some of them make a type smaller than
//! itself: E0236.
//!
//! Levels have no meaning when code runs, and neither elaboration nor the
//! prover reads them: their terms are the declarations' with every level
//! left out (`Univ(0)`), and what this pass needs of them is put in as it
//! goes (`Kernel::annot`), in copies of the declarations that it drops after.
//!
//! What it keeps of a declaration (`Solved`) is its levels in the order
//! `annot` meets them, only for one that holds a type or has a level that
//! isn't the lowest.

use super::{Elab, Sym};
use crate::core::text::Text;
use crate::core::*;
use crate::diag::Diagnostic;
use crate::known::FxMap;
use crate::source::Span;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::Hasher;
use std::rc::Rc;

/// What is known of the levels of the declarations checked: one in none of
/// the tables has only the lowest, and holds no type.
#[derive(Default)]
pub struct Levels {
    pub solved: HashMap<Sym, Solved>,
    /// Those with errors, and those that mention one.
    pub failed: HashSet<Sym>,
    /// Of the functions that call themselves at higher levels than their own
    /// (SPEC §4), those whose results' types have variables: no level sees
    /// their bodies, as what one returns could hold a type at a level of its
    /// body. The others' values hold none, whatever level they are made at.
    pub climbing: HashSet<DefId>,
    /// How many groups are numbered.
    pub groups: u32,
    /// The bodies of the module being elaborated with the statements of
    /// their `have`s (`Prim::Have`), those that have any.
    pub bodies: HashMap<DefId, Tm>,
    /// Its lemmas' proofs, each with the context it ends in: the lemma's
    /// binders, its `let`s, and the variables of the `forall` it concludes.
    pub proofs: HashMap<DefId, (super::Cx, Tm)>,
    /// The types of its lemmas' `let`s, each over the binders and the `let`s
    /// before it.
    pub lets: HashMap<DefId, Vec<Tm>>,
    /// Where its constructors' fields' types are written, and in each the
    /// first place that names each type declared with its own.
    pub fields: HashMap<(ConId, usize), FieldAt>,
    pub so_far: SoFar,
}

/// Where a field's type is written (`Levels::fields`).
type FieldAt = (Span, Vec<(TyId, Span)>);

/// What is known of the levels of the module being elaborated before its
/// end (`Elab::levels_so_far`): nothing computes with a declaration found to
/// have none, as that may never end.
#[derive(Default)]
pub struct SoFar {
    /// A module is being elaborated: its end isn't reached.
    pub elaborating: bool,
    /// Its declarations elaborated, each with those of the module it refers
    /// to.
    pub elaborated: HashMap<Sym, Vec<Sym>>,
    /// Those that wait for one to be elaborated.
    pub waiting: HashMap<Sym, Vec<Sym>>,
    /// Those checked: whether they have levels; `None` if that isn't known
    /// before the module's end.
    pub checked: HashMap<Sym, Option<bool>>,
    /// Of those with levels, what they were checked as (`Elab::level_mark`):
    /// if they are the same at the module's end, so are their levels.
    pub marks: HashMap<Sym, u128>,
}

#[derive(Default)]
pub struct Solved {
    /// The group it was checked in, whose declarations refer to each other
    /// at one level.
    pub group: u32,
    /// Whether what it stands for mentions levels: a type's fields, a
    /// definition's body.
    pub holds: bool,
    /// A type's own level.
    pub sort: u32,
    /// Its levels, in `annot`'s order; empty if all are the lowest.
    pub places: Rc<[u32]>,
    /// The levels it mentions, through what it refers to too.
    pub content: BTreeSet<u32>,
    /// Whether raising its levels makes the type larger, or smaller.
    pub co: bool,
    pub contra: bool,
}

/// A level: an unknown and what is added to it. Unknown 0 is the number 0.
type Level = (u32, u32);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rel {
    Le,
    Ge,
    Eq,
}

impl Rel {
    fn flip(self) -> Rel {
        match self {
            Rel::Le => Rel::Ge,
            Rel::Ge => Rel::Le,
            Rel::Eq => Rel::Eq,
        }
    }
}

/// `a <= b`, and the argument it comes from (`Kernel::whys`).
struct Constraint {
    a: Level,
    b: Level,
    why: usize,
    /// Not needed where it can't be met (`Kernel::wish`).
    wished: bool,
}

/// An argument given: what an error says of a constraint.
#[derive(Clone)]
struct Why {
    /// What it is given to.
    head: Tm,
    /// The argument, if it is a type.
    arg: Option<Tm>,
    /// Where the call is written, and which of its explicit arguments it is.
    at: Option<Span>,
    explicit: Option<usize>,
    /// The field it is in the type of.
    field: Option<(ConId, usize)>,
}

/// The variables in scope: their types and values, what a `match` says of
/// its value in this arm, and the type equations that hold.
#[derive(Clone, Default)]
struct Ctx {
    tys: Vec<Val>,
    env: Env,
    known: Vec<(Val, Val)>,
    givens: Vec<(Val, Val)>,
}

impl Ctx {
    fn l(&self) -> usize {
        self.tys.len()
    }
    fn bind(&mut self, ty: Val) -> Val {
        let v = Val::var(self.l());
        self.tys.push(ty);
        self.env.push(v.clone());
        v
    }
    fn define(&mut self, ty: Val, v: Val) {
        self.tys.push(ty);
        self.env.push(v);
    }
}

type Pairs = Vec<(Tm, Tm)>;

/// A type's terms, at the levels of one use (or the group's own).
#[derive(Default)]
struct TyTerms {
    params: Vec<Tm>,
    fields: Vec<Vec<Tm>>,
    /// Its constructors' type equations, and its own.
    con_teqs: Vec<Pairs>,
    teqs: Pairs,
    /// A class's: the base types of its types that have one, by their field
    /// of the dictionary, over its parameters and a dictionary.
    bases: Vec<(usize, Tm)>,
    sort: u32,
}

/// What a call must meet beside its parameters' types.
#[derive(Default)]
struct Wants {
    /// Type equations: a function's over its binders and its result, a
    /// constructor's over its type's parameters and its fields.
    teqs: Pairs,
    /// A dictionary's: `TyTerms::bases`, which its types are refinements of.
    bases: Vec<(usize, Tm)>,
}

/// Where `annot` takes levels from.
enum Source {
    /// New unknowns, recorded.
    Own(Vec<u32>),
    /// A solved declaration's, raised by a level: those not taken yet.
    Of { group: u32, places: Rc<[u32]>, next: usize, by: u32 },
}

struct Kernel<'a> {
    e: &'a mut Elab,
    /// Terms refer to a level by its place here (`Tm::Univ`).
    levels: Vec<Level>,
    ids: FxMap<Level, u32>,
    unknowns: u32,
    constraints: Vec<Constraint>,
    /// The constraints added are only wished for.
    wishing: bool,
    whys: Vec<Why>,
    why: usize,
    /// The field whose type is being checked: its terms don't say where
    /// they are written.
    field: Option<(ConId, usize)>,
    from: Source,
    /// Copies of declarations at a level, and what each is a copy of.
    copies: FxMap<(Sym, u32), Sym>,
    copy_of: FxMap<Sym, (Sym, u32)>,
    /// Copies of definitions whose bodies nothing has computed with yet: what
    /// each copies, its level, and which of the levels its body takes first.
    waiting: FxMap<DefId, (DefId, u32, usize)>,
    types: FxMap<TyId, Rc<TyTerms>>,
    /// The definitions' type equations: over their binders and result.
    teqs: FxMap<DefId, Rc<Wants>>,
    /// The group's.
    group: HashSet<Sym>,
    /// Whether the group holds types, and the level that stands for all it
    /// mentions (`mentioned`).
    holds: bool,
    own: u32,
    /// Copies of inline refinements, one for each use, with their
    /// predicates and type equations.
    anon: FxMap<DefId, (Rc<Vec<Tm>>, Rc<Pairs>)>,
    /// What this pass couldn't work out: a checkers bug.
    lost: Option<&'static str>,
}

impl Kernel<'_> {
    fn new(e: &mut Elab, group: HashSet<Sym>, holds: bool) -> Kernel<'_> {
        let mut k = Kernel {
            e,
            levels: vec![(0, 0)],
            ids: FxMap::from_iter([((0, 0), 0)]),
            unknowns: 0,
            constraints: Vec::new(),
            wishing: false,
            field: None,
            whys: Vec::new(),
            why: usize::MAX,
            from: Source::Own(Vec::new()),
            copies: FxMap::default(),
            copy_of: FxMap::default(),
            waiting: FxMap::default(),
            types: FxMap::default(),
            teqs: FxMap::default(),
            group,
            holds,
            own: 0,
            anon: FxMap::default(),
            lost: None,
        };
        k.own = k.fresh();
        k
    }

    // ── levels ──────────────────────────────────────────────────────────────

    fn level(&mut self, l: Level) -> u32 {
        let next = self.levels.len() as u32;
        let levels = &mut self.levels;
        *self.ids.entry(l).or_insert_with(|| {
            levels.push(l);
            next
        })
    }

    fn fresh(&mut self) -> u32 {
        self.unknowns += 1;
        self.level((self.unknowns, 0))
    }

    fn plus(&mut self, l: u32, n: u32) -> u32 {
        let (x, m) = self.levels[l as usize];
        self.level((x, m + n))
    }

    fn at_most(&mut self, a: u32, b: u32) {
        if a != b {
            let (a, b) = (self.levels[a as usize], self.levels[b as usize]);
            self.constraints.push(Constraint { a, b, why: self.why, wished: self.wishing });
        }
    }

    fn relate(&mut self, a: u32, b: u32, r: Rel) {
        if r != Rel::Ge {
            self.at_most(a, b);
        }
        if r != Rel::Le {
            self.at_most(b, a);
        }
    }

    fn lose(&mut self, what: &'static str) {
        self.lost.get_or_insert(what);
    }

    // ── terms at their levels ───────────────────────────────────────────────

    fn holds(&self, s: Sym) -> bool {
        self.e.levels.solved.get(&s).is_some_and(|x| x.holds)
    }

    fn origin(&self, s: Sym) -> Sym {
        self.copy_of.get(&s).map_or(s, |x| x.0)
    }

    fn origin_ty(&self, t: TyId) -> TyId {
        match self.origin(Sym::Ty(t)) {
            Sym::Ty(t) => t,
            _ => unreachable!("a type's copy is a type"),
        }
    }

    /// The level the next `Type` or use takes.
    fn next_level(&mut self) -> u32 {
        if let Source::Own(_) = self.from {
            let l = self.fresh();
            if let Source::Own(v) = &mut self.from {
                v.push(l);
            }
            return l;
        }
        let Source::Of { places, next, by, .. } = &mut self.from else { unreachable!() };
        let (n, by) = (places.get(*next).copied().unwrap_or(0), *by);
        *next += 1;
        self.plus(by, n)
    }

    /// The level of a use of `s`, or none if it has none of its own.
    fn use_level(&mut self, s: Sym) -> Option<u32> {
        if self.group.contains(&s) || !self.holds(s) {
            return None;
        }
        if let Source::Of { group, by, .. } = &self.from {
            if self.e.levels.solved[&s].group == *group {
                return Some(*by);
            }
        }
        Some(self.next_level())
    }

    /// `t`, an elaborated term, each `Type` and each use at its level.
    fn annot(&mut self, t: &Tm) -> Tm {
        // A type nothing fixes, in what a `have` or a postcondition says: the
        // same said of any.
        if matches!(t.head(), Tm::Meta(_)) {
            return unit_ty_tm(&self.e.g);
        }
        match t {
            Tm::Univ(_) => Tm::Univ(self.next_level()),
            Tm::TyCon(c) => Tm::TyCon(self.annot_ty(*c)),
            Tm::TyConApp(c, xs) => {
                let c = self.annot_ty(*c);
                Tm::TyConApp(c, xs.iter().map(|x| self.annot(x)).collect())
            }
            Tm::Def(d) if is_anon_alias(&self.e.g, *d) => Tm::Def(self.copy_anon(*d)),
            Tm::Def(d) => match self.use_level(Sym::Def(*d)) {
                Some(l) => Tm::Def(self.copy_def(*d, l)),
                None => t.clone(),
            },
            _ => t.map_sub(|x, _| self.annot(x)),
        }
    }

    fn annot_ty(&mut self, c: TyId) -> TyId {
        match self.use_level(Sym::Ty(c)) {
            Some(l) => self.copy_ty(c, l),
            None => c,
        }
    }

    /// `f`'s terms are `s`'s, at the levels it was solved with, raised by `by`.
    fn at<T>(&mut self, s: Sym, by: u32, f: impl FnOnce(&mut Self) -> T) -> T {
        let (group, places) = self.e.levels.solved.get(&s).map_or((u32::MAX, Rc::from([])), |x| (x.group, x.places.clone()));
        let was = std::mem::replace(&mut self.from, Source::Of { group, places, next: 0, by });
        let r = f(self);
        self.from = was;
        r
    }

    /// Whether `s` raised by `by` is `s` as elaborated: every level 0.
    fn lowest(&self, s: Sym, by: u32) -> bool {
        by == 0 && self.e.levels.solved.get(&s).is_none_or(|x| x.places.is_empty())
    }

    fn copy_ty(&mut self, t: TyId, by: u32) -> TyId {
        if self.lowest(Sym::Ty(t), by) {
            return t;
        }
        if let Some(Sym::Ty(c)) = self.copies.get(&(Sym::Ty(t), by)) {
            return *c;
        }
        let i = &self.e.g.tys[t.0 as usize];
        let copy = TyInfo {
            name: i.name.clone(),
            module: i.module.clone(),
            params: i.params.clone(),
            ctors: i.ctors.clone(),
            is_record: i.is_record,
            is_abstract: i.is_abstract,
            positive: i.positive.clone(),
            negative: i.negative.clone(),
            fixed: i.fixed.clone(),
            dicts: i.dicts,
            order: i.order.clone(),
            plain: i.plain,
        };
        let c = TyId(self.e.g.tys.len() as u32);
        self.e.g.tys.push(copy);
        self.copied(Sym::Ty(t), by, Sym::Ty(c));
        c
    }

    fn copied(&mut self, s: Sym, by: u32, copy: Sym) {
        self.copies.insert((s, by), copy);
        self.copy_of.insert(copy, (s, by));
    }

    fn copy_def(&mut self, d: DefId, by: u32) -> DefId {
        if self.lowest(Sym::Def(d), by) {
            return d;
        }
        if let Some(Sym::Def(c)) = self.copies.get(&(Sym::Def(d), by)) {
            return *c;
        }
        let i = &self.e.g.defs[d.0 as usize];
        // Another module's sealed function is only its signature here.
        let seen = i.body.is_some() && !i.opaque && !(i.sealed && self.e.g.open_module.borrow().as_deref() != Some(&*i.module));
        let copy = DefInfo {
            name: i.name.clone(),
            module: i.module.clone(),
            ty: Tm::Error,
            body: None,
            opaque: i.opaque,
            sealed: i.sealed,
            free: i.free,
            measure: None,
        };
        let c = DefId(self.e.g.defs.len() as u32);
        self.e.g.defs.push(copy);
        self.copied(Sym::Def(d), by, Sym::Def(c));
        let ((ty, teqs), next) = self.at(Sym::Def(d), by, |k| (k.signature(d), k.taken()));
        self.teqs.insert(c, teqs);
        self.e.g.defs[c.0 as usize].ty = ty;
        if seen {
            self.waiting.insert(c, (d, by, next));
        }
        c
    }

    /// How many of a solved declaration's levels `annot` has taken.
    fn taken(&self) -> usize {
        if let Source::Of { next, .. } = self.from { next } else { 0 }
    }

    /// The copy whose body has to be known to compute `v` further.
    fn waited_for(&self, v: &Val) -> Option<DefId> {
        match v {
            _ if self.waiting.is_empty() => None,
            Val::Neutral(Head::Def(d), _) => self.waiting.contains_key(d).then_some(*d),
            Val::Neutral(Head::Prim(_, xs), _) => xs.iter().find_map(|x| self.waited_for(&force(&self.e.g, x.clone()))),
            _ => None,
        }
    }

    /// `v` computed until its form shows.
    fn force(&mut self, v: Val) -> Val {
        let mut v = force(&self.e.g, v);
        while let Some(c) = self.waited_for(&v) {
            let (d, by, next) = self.waiting.remove(&c).expect("one that waits");
            let body = self.e.g.defs[d.0 as usize].body.as_ref().map(|b| zonk_metas(&self.e.g, 0, b));
            let body = self.at(Sym::Def(d), by, |k| {
                if let Source::Of { next: n, .. } = &mut k.from {
                    *n = next;
                }
                body.map(|b| k.annot(&b))
            });
            self.e.g.defs[c.0 as usize].body = body;
            v = force(&self.e.g, v);
        }
        v
    }

    /// `d`'s type and type equations, at the levels `annot` gives.
    fn signature(&mut self, d: DefId) -> (Tm, Rc<Wants>) {
        let ty = {
            let ty = self.e.def_ty(d);
            self.annot(&ty)
        };
        let teqs = self.e.specs.get(&d).map_or_else(Pairs::new, |s| pairs(&self.e.g, s.n_binders + 1, Some(&s.teqs)));
        (ty, Rc::new(Wants { teqs: self.annot_pairs(&teqs), bases: Vec::new() }))
    }

    fn annot_pairs(&mut self, teqs: &Pairs) -> Pairs {
        teqs.iter().map(|(a, b)| (self.annot(a), self.annot(b))).collect()
    }

    /// An inline refinement, with levels of its own at each use.
    fn copy_anon(&mut self, d: DefId) -> DefId {
        let i = &self.e.g.defs[d.0 as usize];
        let body = i.body.as_ref().map_or(Tm::Error, |b| zonk_metas(&self.e.g, 0, b));
        let copy = DefInfo { name: i.name.clone(), module: i.module.clone(), ty: Tm::Error, body: None, opaque: false, sealed: false, free: true, measure: None };
        let c = DefId(self.e.g.defs.len() as u32);
        self.e.g.defs.push(copy);
        self.copy_of.insert(Sym::Def(c), (Sym::Def(d), 0));
        let under = lambdas(&body) + 1;
        let preds = self.preds(self.e.alias_preds.get(&d), under);
        let teqs: Pairs = self.e.alias_teqs.get(&d).into_iter().flatten().map(|q| (zonk_metas(&self.e.g, under, &q.lhs), zonk_metas(&self.e.g, under, &q.rhs))).collect();
        let body = self.annot(&body);
        let preds = preds.iter().map(|p| self.annot(p)).collect();
        let teqs = self.annot_pairs(&teqs);
        self.e.g.defs[c.0 as usize].body = Some(body);
        self.anon.insert(c, (Rc::new(preds), Rc::new(teqs)));
        c
    }

    /// Predicates' terms, over `n` binders.
    fn preds(&self, ps: Option<&Vec<super::Pred>>, n: usize) -> Vec<Tm> {
        ps.into_iter().flatten().map(|p| zonk_metas(&self.e.g, n, &p.tm)).collect()
    }

    /// A type's parameters, fields and equations, at the levels of `t`.
    fn ty_terms(&mut self, t: TyId) -> Rc<TyTerms> {
        if let Some(x) = self.types.get(&t) {
            return x.clone();
        }
        let (own, by) = match self.copy_of.get(&Sym::Ty(t)) {
            Some((Sym::Ty(o), by)) => (*o, *by),
            _ => (t, 0),
        };
        let s = Sym::Ty(own);
        let mut terms = self.at(s, by, |k| k.annot_type(own));
        let sort = self.e.levels.solved.get(&s).map_or(0, |x| x.sort);
        terms.sort = self.plus(by, sort);
        let terms = Rc::new(terms);
        self.types.insert(t, terms.clone());
        terms
    }

    /// The terms of a use of `t`, one that holds no type at a level of its
    /// own: a `List` of a larger type is larger.
    fn ty_use(&mut self, t: TyId) -> Rc<TyTerms> {
        let s = Sym::Ty(t);
        if self.group.contains(&s) || self.copy_of.contains_key(&s) || self.holds(s) {
            return self.ty_terms(t);
        }
        let by = self.fresh();
        let sort = self.e.levels.solved.get(&s).map_or(0, |x| x.sort);
        let mut terms = self.at(s, by, |k| k.annot_type(t));
        terms.sort = self.plus(by, sort);
        Rc::new(terms)
    }

    fn annot_type(&mut self, t: TyId) -> TyTerms {
        let g = &self.e.g;
        let i = &g.tys[t.0 as usize];
        let (params, ctors): (Vec<Tm>, Vec<ConId>) = (i.params.iter().map(|p| p.1.clone()).collect(), i.ctors.clone());
        let fields: Vec<Vec<Tm>> = ctors.iter().map(|c| g.cons[c.0 as usize].fields.iter().map(|f| f.3.clone()).collect()).collect();
        let con_teqs: Vec<Pairs> = ctors.iter().zip(&fields).map(|(c, fs)| pairs(&self.e.g, params.len() + fs.len(), self.e.con_teqs.get(c))).collect();
        let teqs = pairs(&self.e.g, params.len(), self.e.ty_teqs.get(&t));
        let bases = self.e.level_bases(t);
        TyTerms {
            params: params.iter().map(|p| self.annot(p)).collect(),
            fields: fields.iter().map(|fs| fs.iter().map(|f| self.annot(f)).collect()).collect(),
            con_teqs: con_teqs.iter().map(|q| self.annot_pairs(q)).collect(),
            teqs: self.annot_pairs(&teqs),
            bases: bases.iter().map(|(i, b)| (*i, self.annot(b))).collect(),
            sort: 0,
        }
    }

    /// The levels `t` mentions, through what it refers to too.
    fn mentioned(&mut self, t: &Tm, out: &mut BTreeSet<u32>) {
        let mut named = BTreeSet::new();
        self.names(t, out, &mut named);
        for s in named {
            if self.group.contains(&s) {
                if self.holds {
                    out.insert(self.own);
                }
            } else {
                let (s, by) = self.copy_of.get(&s).copied().unwrap_or((s, 0));
                let content: Vec<u32> = self.e.levels.solved.get(&s).filter(|x| x.holds).into_iter().flat_map(|x| x.content.iter().copied()).collect();
                for n in content {
                    let l = self.plus(by, n);
                    out.insert(l);
                }
            }
        }
    }

    /// The levels `t` writes, and the declarations it names, through inline
    /// refinements.
    fn names(&self, t: &Tm, out: &mut BTreeSet<u32>, named: &mut BTreeSet<Sym>) {
        match t {
            Tm::Univ(l) => {
                out.insert(*l);
            }
            Tm::TyCon(c) | Tm::TyConApp(c, _) => {
                named.insert(Sym::Ty(*c));
            }
            Tm::Def(d) if named.insert(Sym::Def(*d)) => {
                if let Some(a) = self.anon.get(d) {
                    let body = self.e.g.defs[d.0 as usize].body.as_ref().expect("an inline refinement's base");
                    self.names(body, out, named);
                    a.0.iter().for_each(|p| self.names(p, out, named));
                }
            }
            _ => {}
        }
        t.each_sub(|x, _| self.names(x, out, named));
    }

    fn mentioned_by(&mut self, cx: &Ctx, v: &Val) -> BTreeSet<u32> {
        let t = quote(&self.e.g, cx.l(), v);
        let mut out = BTreeSet::new();
        self.mentioned(&t, &mut out);
        out
    }

    fn no_levels(&mut self, cx: &Ctx, v: &Val) -> bool {
        self.mentioned_by(cx, v).is_empty()
    }
}

fn as_def(s: Sym) -> DefId {
    match s {
        Sym::Def(d) => d,
        _ => DefId(u32::MAX),
    }
}

/// Type equations over `n` variables, unknowns put in.
fn pairs(g: &Globals, n: usize, qs: Option<&Vec<super::tyeq::TyEq>>) -> Pairs {
    qs.into_iter().flatten().map(|q| (zonk_metas(g, n, &q.lhs), zonk_metas(g, n, &q.rhs))).collect()
}

fn lambdas(t: &Tm) -> usize {
    let (mut n, mut t) = (0, t);
    while let Tm::Lam(_, _, _, b) = t {
        n += 1;
        t = b;
    }
    n
}

/// Comparing types that elaboration found equal, or one a subtype of the
/// other: what is left to ask is their levels.
impl Kernel<'_> {
    fn eval(&self, cx: &Ctx, t: &Tm) -> Val {
        eval(&self.e.g, &cx.env, t)
    }

    /// `v` computed as far as it shows its form, with what the `match`es
    /// around say of the values it is stuck on.
    fn whnf(&mut self, cx: &Ctx, v: &Val) -> Val {
        let mut v = self.force(v.clone());
        while let Some(r) = self.known_here(cx, &v) {
            v = self.force(r);
        }
        v
    }

    /// `v` with what a `match` around says of a value it is stuck on.
    fn known_here(&self, cx: &Ctx, v: &Val) -> Option<Val> {
        let g = &self.e.g;
        let Val::Neutral(h, sp) = v else { return None };
        if cx.known.is_empty() {
            return None;
        }
        (0..=sp.len()).rev().filter(|n| *n == sp.len() || matches!(sp[*n], Elim::Case(..) | Elim::Field(..))).find_map(|n| {
            let mut alike = cx.known.iter().rev().filter(|(t, _)| matches!(t, Val::Neutral(k, sq) if sq.len() == n && one_head(h, k))).peekable();
            alike.peek()?;
            let start = quote(g, cx.l(), &Val::Neutral(h.clone(), Rc::new(sp[..n].to_vec())));
            let (_, k) = alike.find(|(t, _)| tm_eq(&quote(g, cx.l(), t), &start))?;
            Some(sp[n..].iter().fold(k.clone(), |r, e| elim(g, r, e.clone())))
        })
    }

    /// Two types that are equal by more than their form (a type equation, a
    /// value no level sees): every level either mentions, and those of the
    /// equations that hold here, is one.
    fn all_one(&mut self, cx: &Ctx, a: &Val, b: &Val) {
        let mut all = self.mentioned_by(cx, a);
        all.extend(self.mentioned_by(cx, b));
        if all.is_empty() {
            return;
        }
        for (x, y) in &cx.givens {
            all.extend(self.mentioned_by(cx, x));
            all.extend(self.mentioned_by(cx, y));
        }
        // The equations of the types the variables have, at any depth.
        for ty in &cx.tys {
            let t = quote(&self.e.g, cx.l(), ty);
            self.header_levels(&t, &mut all);
        }
        if all.remove(&self.own) {
            if let Source::Own(v) = &self.from {
                all.extend(v.iter().copied());
            }
        }
        let all: Vec<u32> = all.into_iter().collect();
        for w in all.windows(2) {
            self.relate(w[0], w[1], Rel::Eq);
        }
    }

    fn header_levels(&mut self, t: &Tm, out: &mut BTreeSet<u32>) {
        if let Tm::TyConApp(c, _) = t {
            if self.e.ty_teqs.contains_key(&self.origin_ty(*c)) {
                self.mentioned(t, out);
            }
        }
        t.each_sub(|x, _| self.header_levels(x, out));
    }

    fn rel(&mut self, cx: &Ctx, a: &Val, b: &Val, r: Rel) {
        if self.no_levels(cx, a) && self.no_levels(cx, b) {
            return;
        }
        let (a, b) = (self.whnf(cx, a), self.whnf(cx, b));
        match (&a, &b) {
            (Val::Univ(x), Val::Univ(y)) => self.relate(*x, *y, r),
            (Val::Pi(_, _, _, a1, c1, _), Val::Pi(_, _, _, a2, c2, _)) => {
                self.rel(cx, a1, a2, r.flip());
                let mut cx = cx.clone();
                let x = cx.bind((**a1).clone());
                let (p, q) = (apply_closure(&self.e.g, c1, x.clone()), apply_closure(&self.e.g, c2, x));
                self.rel(&cx, &p, &q, r);
            }
            (Val::TyCon(t1, xs), Val::TyCon(t2, ys)) if self.origin_ty(*t1) == self.origin_ty(*t2) || self.e.g.same_action(*t1, *t2) => {
                let own = self.origin_ty(*t1);
                let by = |t: &TyId| self.copy_of.get(&Sym::Ty(*t)).map_or(0, |x| x.1);
                let (k1, k2) = (by(t1), by(t2));
                if k1 != k2 {
                    let (co, contra) = self.e.levels.solved.get(&Sym::Ty(own)).map_or((false, false), |x| (x.co, x.contra));
                    match (co, contra) {
                        (true, false) => self.relate(k1, k2, r),
                        (false, true) => self.relate(k1, k2, r.flip()),
                        _ => self.relate(k1, k2, Rel::Eq),
                    }
                }
                for ((x, y), v) in xs.iter().zip(ys.iter()).zip(arg_variance(&self.e.g.tys[own.0 as usize])) {
                    let r = match v {
                        Some(true) => r,
                        Some(false) => r.flip(),
                        None => Rel::Eq,
                    };
                    self.rel(cx, x, y, r);
                }
            }
            (Val::Lam(_, _, i, c), f) => {
                let mut cx = cx.clone();
                let x = cx.bind(Val::Error);
                let (p, q) = (apply_closure(&self.e.g, c, x.clone()), app(&self.e.g, f.clone(), x, *i));
                self.rel(&cx, &p, &q, r);
            }
            (f, Val::Lam(_, _, i, c)) => {
                let mut cx = cx.clone();
                let x = cx.bind(Val::Error);
                let (p, q) = (app(&self.e.g, f.clone(), x.clone(), *i), apply_closure(&self.e.g, c, x));
                self.rel(&cx, &p, &q, r);
            }
            (Val::Con(c1, xs), Val::Con(c2, ys)) if c1 == c2 && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.rel(cx, x, y, Rel::Eq);
                }
            }
            (Val::Neutral(h1, s1), Val::Neutral(h2, s2)) if s1.len() == s2.len() && self.same_head(h1, h2) => {
                let shapes = s1.iter().zip(s2.iter()).all(|x| match x {
                    (Elim::App(..), Elim::App(..)) | (Elim::Field(..), Elim::Field(..)) => true,
                    (Elim::Case(c, _), Elim::Case(d, _)) => c.branches.len() == d.branches.len() && c.lits.len() == d.lits.len() && c.default.is_some() == d.default.is_some(),
                    _ => false,
                });
                if !shapes {
                    return self.rel_base(cx, &a, &b, r);
                }
                match (h1, h2) {
                    (Head::Def(x), Head::Def(y)) => {
                        let by = |d: &DefId| self.copy_of.get(&Sym::Def(*d)).map_or(0, |x| x.1);
                        let (k1, k2) = (by(x), by(y));
                        self.relate(k1, k2, Rel::Eq);
                    }
                    (Head::Prim(_, xs), Head::Prim(_, ys)) => {
                        for (x, y) in xs.iter().zip(ys.iter()) {
                            self.rel(cx, x, y, Rel::Eq);
                        }
                    }
                    _ => {}
                }
                for x in s1.iter().zip(s2.iter()) {
                    match x {
                        (Elim::App(x, _), Elim::App(y, _)) => self.rel(cx, x, y, Rel::Eq),
                        (Elim::Case(c, e1), Elim::Case(d, e2)) => self.rel_cases(cx, (c, e1), (d, e2), r),
                        _ => {}
                    }
                }
            }
            _ => self.rel_base(cx, &a, &b, r),
        }
    }

    /// The base type of `v`, a class's type read from a dictionary in scope
    /// (`Encoding.Unit s` in generic code), if it has one.
    fn base_of(&mut self, cx: &Ctx, v: &Val) -> Option<Val> {
        if self.e.g.type_bases.is_empty() {
            return None;
        }
        let Val::Neutral(h, sp) = v else { return None };
        let Some(Elim::Field(c, i)) = sp.last() else { return None };
        if !self.e.g.type_bases.contains_key(&(*c, *i)) {
            return None;
        }
        let dict = Val::Neutral(h.clone(), Rc::new(sp[..sp.len() - 1].to_vec()));
        let t = quote(&self.e.g, cx.l(), &dict);
        let ty = self.infer(&mut cx.clone(), &t);
        let Val::TyCon(t, xs) = self.whnf(cx, &ty) else { return None };
        let terms = self.ty_use(t);
        let b = terms.bases.iter().find(|b| b.0 == *i)?.1.clone();
        let mut env = xs.to_vec();
        env.push(dict);
        Some(eval(&self.e.g, &Env::from(env), &b))
    }

    /// `v`, or, where its form isn't known, what a class's type `v` is a
    /// refinement of, or what the type equations that hold here say it is.
    fn based(&mut self, cx: &Ctx, mut v: Val) -> Val {
        while let Some(b) = self.base_of(cx, &v) {
            v = self.whnf(cx, &b);
        }
        if !matches!(v, Val::Neutral(..)) {
            return v;
        }
        let equal = self.equations(cx);
        let mut same = vec![v.clone()];
        let mut k = 0;
        while k < same.len() {
            let x = quote(&self.e.g, cx.l(), &same[k]);
            for (a, b) in &equal {
                for (a, b) in [(a, b), (b, a)] {
                    if alike(&self.e.g, cx.l(), a, &same[k], &x) {
                        if !matches!(b, Val::Neutral(..)) {
                            return b.clone();
                        }
                        let y = quote(&self.e.g, cx.l(), b);
                        if !same.iter().any(|z| alike(&self.e.g, cx.l(), z, b, &y)) {
                            same.push(b.clone());
                        }
                    }
                }
            }
            k += 1;
        }
        v
    }

    /// The type equations that hold here, those of the variables' types'
    /// headers too, each taken apart where both sides have one form.
    fn equations(&mut self, cx: &Ctx) -> Vec<(Val, Val)> {
        let mut todo = cx.givens.clone();
        let mut tys = cx.tys.clone();
        while let Some(ty) = tys.pop() {
            let Val::TyCon(t, xs) = self.whnf(cx, &ty) else { continue };
            if self.e.ty_teqs.contains_key(&self.origin_ty(t)) {
                let env = Env::from(xs.to_vec());
                for (a, b) in &self.ty_use(t).teqs {
                    todo.push((eval(&self.e.g, &env, a), eval(&self.e.g, &env, b)));
                }
            }
            tys.extend(xs.iter().cloned());
        }
        let mut out = Vec::new();
        while let Some((a, b)) = todo.pop() {
            let (a, b) = (self.whnf(cx, &a), self.whnf(cx, &b));
            match (&a, &b) {
                (Val::TyCon(t, xs), Val::TyCon(u, ys)) if self.origin_ty(*t) == self.origin_ty(*u) => todo.extend(xs.iter().cloned().zip(ys.iter().cloned())),
                (Val::Pi(_, _, _, x, c, _), Val::Pi(_, _, _, y, d, _)) if !names_last(c) && !names_last(d) => {
                    todo.push(((**x).clone(), (**y).clone()));
                    todo.push((apply_closure(&self.e.g, c, Val::Error), apply_closure(&self.e.g, d, Val::Error)));
                }
                _ => out.push((a, b)),
            }
        }
        out
    }

    /// Two types of different forms: by the base of the smaller one, a
    /// class's type, or by more than their form.
    fn rel_base(&mut self, cx: &Ctx, a: &Val, b: &Val, r: Rel) {
        let small = match r {
            Rel::Le => self.base_of(cx, a),
            Rel::Ge => self.base_of(cx, b),
            Rel::Eq => None,
        };
        match (small, r) {
            (Some(base), Rel::Le) => self.rel(cx, &base, b, r),
            (Some(base), _) => self.rel(cx, a, &base, r),
            _ => self.all_one(cx, a, b),
        }
    }

    fn rel_cases(&mut self, cx: &Ctx, (c, e1): (&CaseTm, &Env), (d, e2): (&CaseTm, &Env), r: Rel) {
        let mut arms: Vec<(usize, &Tm, &Tm)> = c.branches.iter().zip(&d.branches).map(|(x, y)| (x.1, &x.2, &y.2)).collect();
        arms.extend(c.lits.iter().zip(&d.lits).map(|(x, y)| (0, &x.1, &y.1)));
        arms.extend(c.default.iter().zip(&d.default).map(|(x, y)| (0, x, y)));
        for (n, x, y) in arms {
            let mut cx = cx.clone();
            let (mut e1, mut e2) = (e1.clone(), e2.clone());
            for _ in 0..n {
                let v = cx.bind(Val::Error);
                e1.push(v.clone());
                e2.push(v);
            }
            let (x, y) = (eval(&self.e.g, &e1, x), eval(&self.e.g, &e2, y));
            self.rel(&cx, &x, &y, r);
        }
    }

    fn same_head(&self, a: &Head, b: &Head) -> bool {
        match (a, b) {
            (Head::Var(x), Head::Var(y)) => x == y,
            (Head::Def(x), Head::Def(y)) => self.origin(Sym::Def(*x)) == self.origin(Sym::Def(*y)),
            (Head::Prim(p, x), Head::Prim(q, y)) => p == q && x.len() == y.len(),
            _ => false,
        }
    }
}

/// Of each parameter a type is compared by, whether a larger argument makes
/// the type larger (`Some(true)`) or smaller; neither where it must be equal
/// (§7.5). Its header's dictionaries follow from the others.
fn arg_variance(i: &TyInfo) -> Vec<Option<bool>> {
    let has = |v: &[bool], k: usize| v.get(k).copied().unwrap_or(false);
    (0..i.params.len() - i.dicts)
        .map(|k| match () {
            _ if !is_type_former(&i.params[k].1) || has(&i.fixed, k) => None,
            _ if has(&i.positive, k) => Some(true),
            _ if has(&i.negative, k) => Some(false),
            _ => None,
        })
        .collect()
}

/// Whether two values stuck on `a` and `b` may be the same.
fn one_head(a: &Head, b: &Head) -> bool {
    match (a, b) {
        (Head::Var(x), Head::Var(y)) => x == y,
        (Head::Def(x), Head::Def(y)) => x == y,
        (Head::Meta(x), Head::Meta(y)) => x == y,
        (Head::Prim(p, xs), Head::Prim(q, ys)) => p == q && xs.len() == ys.len(),
        _ => false,
    }
}

/// Whether two values are written alike, `y` being `x` quoted.
fn alike(g: &Globals, l: usize, v: &Val, x: &Val, y: &Tm) -> bool {
    let may = match (v, x) {
        (Val::Neutral(h, a), Val::Neutral(k, b)) => a.len() == b.len() && one_head(h, k),
        (Val::Neutral(..), _) | (_, Val::Neutral(..)) => false,
        _ => true,
    };
    may && tm_eq(&quote(g, l, v), y)
}

/// The typing rules (§4), asked again of a term elaboration found typed.
impl Kernel<'_> {
    /// A type without levels: which one doesn't matter.
    fn plain(&self) -> Val {
        unit_ty(&self.e.g)
    }

    /// `t` of types without levels.
    fn plain_of(&self, t: TyId) -> Val {
        Val::TyCon(t, vec![self.plain(); self.e.g.tys[t.0 as usize].params.len()].into())
    }

    /// The level of `t`, a type.
    fn sort_of(&mut self, cx: &mut Ctx, t: &Tm) -> u32 {
        let ty = self.infer(cx, t);
        match self.whnf(cx, &ty) {
            Val::Univ(l) => l,
            _ => {
                self.lose("a type's own type");
                0
            }
        }
    }

    fn check(&mut self, cx: &mut Ctx, t: &Tm, ty: &Val) {
        match t {
            Tm::Lam(_, _, _, b) => match self.whnf(cx, ty) {
                Val::Pi(_, _, _, a, c, _) => {
                    let mut cx = cx.clone();
                    let x = cx.bind((*a).clone());
                    let known = self.alias_equations(&a, &x);
                    cx.givens.extend(known);
                    let r = apply_closure(&self.e.g, &c, x);
                    self.check(&mut cx, b, &r);
                }
                _ => self.lose("a function's type"),
            },
            Tm::Let(_, _, a, v, b) => {
                let mut cx = self.let_in(cx, a, v);
                self.check(&mut cx, b, ty);
            }
            Tm::Case(s, c) => {
                let st = self.infer(cx, s);
                self.arms(cx, s, &st, c, |k, cx, b| k.check(cx, b, ty));
            }
            Tm::PrimApp(Prim::Have, xs, _) => {
                self.infer(cx, &xs[0]);
                self.check(cx, &xs[1], ty);
            }
            Tm::Lit(_) => {}
            _ => {
                let it = self.infer(cx, t);
                self.rel(cx, &it, ty, Rel::Le);
            }
        }
    }

    fn let_in(&mut self, cx: &mut Ctx, a: &Tm, v: &Tm) -> Ctx {
        self.sort_of(cx, a);
        let at = self.eval(cx, a);
        self.check(cx, v, &at);
        let v = self.eval(cx, v);
        let mut cx = cx.clone();
        cx.define(at, v);
        cx
    }

    /// Each arm of a `match` on `s`, of type `st`, with its fields and what
    /// is known there.
    fn arms(&mut self, cx: &Ctx, s: &Tm, st: &Val, c: &CaseTm, mut f: impl FnMut(&mut Self, &mut Ctx, &Tm)) {
        let st = self.whnf(cx, st);
        let st = self.based(cx, st);
        let sv = self.eval(cx, s);
        let stuck = Some(self.whnf(cx, &sv)).filter(|v| matches!(v, Val::Neutral(..)));
        for (con, n, b) in c.branches.iter().filter(|b| !matches!(b.2, Tm::Error)) {
            let mut cx = cx.clone();
            let own = self.e.g.cons[con.0 as usize].ty;
            // One without levels (`plain`), whichever it is.
            let st = if is_unit_ty(&self.e.g, &st) { self.plain_of(own) } else { st.clone() };
            let (t, mut env) = match &st {
                Val::TyCon(t, xs) if self.origin_ty(*t) == own => (*t, xs.to_vec()),
                _ => {
                    self.lose("a matched value's type");
                    return;
                }
            };
            let terms = self.ty_use(t);
            let tag = self.e.g.cons[con.0 as usize].tag;
            let fields = &terms.fields[tag];
            let skipped = fields.len().saturating_sub(*n);
            for (k, ft) in fields.iter().enumerate() {
                let v = if k < skipped {
                    Val::Error
                } else {
                    let ft = eval(&self.e.g, &Env::from(env.clone()), ft);
                    cx.bind(ft)
                };
                env.push(v);
            }
            let en = Env::from(env.clone());
            for (l, r) in terms.con_teqs[tag].iter().chain(&terms.teqs) {
                cx.givens.push((eval(&self.e.g, &en, l), eval(&self.e.g, &en, r)));
            }
            if let Some(v) = &stuck {
                cx.known.push((v.clone(), Val::Con(*con, env.into())));
            }
            f(self, &mut cx, b);
        }
        for (l, b) in c.lits.iter().filter(|b| !matches!(b.1, Tm::Error)) {
            let mut cx = cx.clone();
            if let Some(v) = &stuck {
                cx.known.push((v.clone(), Val::Lit(l.clone())));
            }
            f(self, &mut cx, b);
        }
        if let Some(b) = c.default.as_ref().filter(|b| !matches!(b, Tm::Error)) {
            f(self, &mut cx.clone(), b);
        }
    }

    fn infer(&mut self, cx: &mut Ctx, t: &Tm) -> Val {
        match t {
            Tm::Var(i) => cx.tys[cx.l() - 1 - i].clone(),
            Tm::Def(d) if self.anon.contains_key(d) => self.infer_anon(cx, *d, &[]),
            Tm::Def(d) => self.def_type(*d).0,
            Tm::Univ(l) => Val::Univ(self.plus(*l, 1)),
            Tm::Pi(_, _, _, a, b, _) => {
                let i = self.sort_of(cx, a);
                let av = self.eval(cx, a);
                let mut cx = cx.clone();
                cx.bind(av);
                let j = self.sort_of(&mut cx, b);
                let r = self.fresh();
                self.at_most(i, r);
                self.at_most(j, r);
                Val::Univ(r)
            }
            Tm::TyConApp(c, xs) => {
                let terms = self.ty_use(*c);
                let mut env = Env::new();
                let mut explicit = 0;
                for (k, (x, p)) in xs.iter().zip(&terms.params).enumerate() {
                    let pt = eval(&self.e.g, &env, p);
                    let dict = self.e.g.is_ty_dict(*c, k);
                    self.arg(cx, Tm::TyCon(*c), x, &pt, None, (!dict).then_some(explicit));
                    explicit += !dict as usize;
                    let v = self.eval(cx, x);
                    self.said_by_equation(cx, *c, k, x, &v, &pt);
                    env.push(v);
                }
                Val::Univ(terms.sort)
            }
            Tm::TyCon(c) => {
                let terms = self.ty_use(*c);
                if terms.params.is_empty() {
                    return Val::Univ(terms.sort);
                }
                let order = self.e.g.ty_order(*c);
                let mut at = vec![0; order.len()];
                for (j, k) in order.iter().enumerate() {
                    at[*k] = j;
                }
                let mut ty = Tm::Univ(terms.sort);
                for (j, &k) in order.iter().enumerate().rev() {
                    let p = rename_free(&terms.params[k], 0, &|i| j - 1 - at[k - 1 - i]);
                    let icit = if self.e.g.is_ty_dict(*c, k) { Icit::Impl } else { Icit::Expl };
                    ty = Tm::Pi(Rc::from("a"), Mult::Zero, icit, Rc::new(p), Rc::new(ty), false);
                }
                eval(&self.e.g, &Env::new(), &ty)
            }
            Tm::Con(c) => self.con_type(*c).0,
            Tm::ConApp(c, xs) => {
                let xs: Vec<Arg> = xs.iter().map(|x| Arg { tm: x, icit: None, at: Pos::NONE }).collect();
                self.apply(cx, &Tm::Con(*c), &xs)
            }
            Tm::App(..) => {
                let mut xs = Vec::new();
                let mut h = t;
                while let Tm::App(f, x, i, _, at) = h {
                    xs.push(Arg { tm: x, icit: Some(*i), at: *at });
                    h = f;
                }
                xs.reverse();
                match h {
                    Tm::Def(d) if self.anon.contains_key(d) => {
                        let xs: Vec<Tm> = xs.iter().map(|x| x.tm.clone()).collect();
                        self.infer_anon(cx, *d, &xs)
                    }
                    _ => self.apply(cx, h, &xs),
                }
            }
            Tm::Let(_, _, a, v, b) => {
                let mut c2 = self.let_in(cx, a, v);
                let r = self.infer(&mut c2, b);
                self.leaving(&c2, &r)
            }
            Tm::Field(x, c, i, _) => {
                let xt = self.infer(cx, x);
                let own = self.e.g.cons[c.0 as usize].ty;
                let xt = self.whnf(cx, &xt);
                let xt = self.based(cx, xt);
                // One without levels (`plain`), whichever it is.
                let xt = if is_unit_ty(&self.e.g, &xt) { self.plain_of(own) } else { xt };
                match xt {
                    Val::TyCon(t, xs) if self.origin_ty(t) == own => {
                        let terms = self.ty_use(t);
                        let tag = self.e.g.cons[c.0 as usize].tag;
                        let xv = self.eval(cx, x);
                        let mut env = xs.to_vec();
                        env.extend((0..*i).map(|j| field(&self.e.g, xv.clone(), *c, j)));
                        eval(&self.e.g, &Env::from(env), &terms.fields[tag][*i])
                    }
                    _ => self.unknown("the type of a value whose field is read"),
                }
            }
            Tm::PrimApp(p, xs, _) => self.infer_prim(cx, p, xs),
            Tm::Case(s, c) => {
                let st = self.infer(cx, s);
                let mut found: Vec<(Ctx, Val)> = Vec::new();
                self.arms(cx, s, &st, c, |k, cx, b| {
                    let t = k.infer(cx, b);
                    let t = k.whnf(cx, &t);
                    found.push((cx.clone(), t));
                });
                // One that names no field of its arm's.
                let l = cx.l();
                let one = found.iter().find(|(c2, t)| {
                    let mut free = BTreeSet::new();
                    free_vars(&quote(&self.e.g, c2.l(), t), 0, &mut free);
                    free.iter().all(|i| c2.l() - 1 - i < l)
                });
                let Some(one) = one.map(|x| x.1.clone()) else { return self.unknown("a `match`'s type") };
                let one = if let Val::Univ(_) = one { Val::Univ(self.fresh()) } else { one };
                for (c2, t) in found {
                    self.rel(&c2, &t, &one, Rel::Le);
                }
                one
            }
            Tm::Known(k) => {
                let g = &self.e.g;
                let levels = &self.e.levels.solved;
                let group = (self.holds).then_some(&self.group);
                if k.any_con(|c| {
                    let t = Sym::Ty(g.cons[c.0 as usize].ty);
                    levels.get(&t).is_some_and(|x| x.holds) || group.is_some_and(|x| x.contains(&t))
                }) {
                    return self.unknown("a value computed when compiling");
                }
                self.plain()
            }
            Tm::Lit(_) => self.plain(),
            Tm::Lam(..) => self.infer_con(cx, t),
            Tm::Meta(_) | Tm::Error | Tm::Shown(_) => self.unknown("an unknown"),
        }
    }

    /// Where a type equation says which type parameter `k` of `t` is, it is
    /// one as large as the parameter's type `pt`: an argument `x`, a
    /// variable, had better be able to be it.
    fn said_by_equation(&mut self, cx: &mut Ctx, t: TyId, k: usize, x: &Tm, v: &Val, pt: &Val) {
        if self.e.g.tys[t.0 as usize].fixed.get(k).copied().unwrap_or(false) && matches!(self.whnf(cx, v), Val::Neutral(..)) {
            let xt = self.infer(cx, x);
            self.wish(cx, pt, &xt);
        }
    }

    /// `a` at most `b`, where that can be: not a rule, but what a declaration
    /// is of more use with.
    fn wish(&mut self, cx: &mut Ctx, a: &Val, b: &Val) {
        let was = std::mem::replace(&mut self.wishing, true);
        self.rel(cx, a, b, Rel::Le);
        self.wishing = was;
    }

    /// A type equation, as a declaration states it. A variable can only be
    /// a type its own type holds, so the other side had better be one:
    /// `a == Any` is of an `a~Type` larger than `Any`. Where it can't be, the
    /// equation is never true, and nothing gives a proof of it.
    fn equated(&mut self, cx: &mut Ctx, a: &Tm, b: &Tm) {
        let (ta, tb) = (self.infer(cx, a), self.infer(cx, b));
        let (va, vb) = (self.eval(cx, a), self.eval(cx, b));
        let stuck = |k: &mut Self, v: &Val| matches!(k.whnf(cx, v), Val::Neutral(..));
        match (stuck(self, &va), stuck(self, &vb)) {
            (true, false) => self.wish(cx, &tb, &ta),
            (false, true) => self.wish(cx, &ta, &tb),
            _ => {}
        }
    }

    /// A type constructor given some of its arguments, as a function of the
    /// others (`\x -> Pair a x`): the one function whose parameters' types
    /// no function type around it says.
    fn infer_con(&mut self, cx: &mut Ctx, t: &Tm) -> Val {
        let n = lambdas(t);
        let body = (0..n).fold(t, |t, _| if let Tm::Lam(_, _, _, b) = t { b } else { t });
        let Tm::TyConApp(c, xs) = body else { return self.unknown("a function's type") };
        let terms = self.ty_use(*c);
        let mut inner = cx.clone();
        let l = cx.l();
        for _ in 0..n {
            inner.bind(Val::Error);
        }
        let mut env = Env::new();
        let mut found = 0;
        for (x, p) in xs.iter().zip(&terms.params) {
            let pt = eval(&self.e.g, &env, p);
            match x {
                Tm::Var(i) if *i < n && matches!(inner.tys[l + n - 1 - i], Val::Error) => {
                    inner.tys[l + n - 1 - i] = pt;
                    found += 1;
                }
                _ => self.arg(&mut inner, Tm::TyCon(*c), x, &pt, None, None),
            }
            env.push(self.eval(&inner, x));
        }
        if found < n {
            return self.unknown("a function's type");
        }
        let ty = (0..n).rev().fold(Tm::Univ(terms.sort), |b, i| {
            let a = quote(&self.e.g, l + i, &inner.tys[l + i]);
            Tm::Pi(Rc::from("a"), Mult::Zero, Icit::Expl, Rc::new(a), Rc::new(b), false)
        });
        self.eval(cx, &ty)
    }

    fn unknown(&mut self, what: &'static str) -> Val {
        self.lose(what);
        Val::Error
    }

    /// `v`, a type under `cx`'s last variable, one defined: out of its scope.
    fn leaving(&self, cx: &Ctx, v: &Val) -> Val {
        eval(&self.e.g, &cx.env, &quote(&self.e.g, cx.l(), v))
    }

    fn infer_prim(&mut self, cx: &mut Ctx, p: &Prim, xs: &[Tm]) -> Val {
        match p {
            Prim::Forall(_) | Prim::SameValues => {
                for x in xs {
                    self.forall(cx, x);
                }
                self.plain()
            }
            Prim::Have => {
                self.infer(cx, &xs[0]);
                self.infer(cx, &xs[1])
            }
            Prim::When => {
                self.infer(cx, &xs[0]);
                // Its body takes the cowns' contents.
                let ct = self.infer(cx, &xs[1]);
                let ct = self.whnf(cx, &ct);
                let (mut cowns, mut rest) = (Vec::new(), ct);
                while let Val::TyCon(t, parts) = &rest {
                    if Some(*t) != self.e.g.well_known.pair {
                        break;
                    }
                    cowns.push(parts[0].clone());
                    let next = parts[1].clone();
                    rest = self.whnf(cx, &next);
                }
                cowns.push(rest);
                let mut c2 = cx.clone();
                let mut b = &xs[2];
                for c in cowns {
                    let (Val::TyCon(_, held), Tm::Lam(_, _, _, x)) = (self.whnf(cx, &c), b) else { return self.unknown("a `when`'s cowns") };
                    c2.bind(held[0].clone());
                    b = x;
                }
                self.infer(&mut c2, b);
                self.plain()
            }
            Prim::Index => {
                self.infer(cx, &xs[0]);
                self.infer(cx, &xs[1]);
                self.sort_of(cx, &xs[2]);
                self.eval(cx, &xs[2])
            }
            _ => {
                let tys: Vec<Val> = xs.iter().map(|x| self.infer(cx, x)).collect();
                match p {
                    Prim::Eq | Prim::Ne => {
                        self.rel(cx, &tys[0], &tys[1], Rel::Eq);
                        self.plain()
                    }
                    Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge | Prim::Len => self.plain(),
                    Prim::Par | Prim::Concat | Prim::Add | Prim::Sub | Prim::Mul | Prim::Div | Prim::Rem | Prim::Neg => tys[0].clone(),
                    _ => {
                        if tys.iter().any(|t| !self.no_levels(cx, t)) {
                            return self.unknown("a builtin's type");
                        }
                        self.plain()
                    }
                }
            }
        }
    }

    /// A `Bool` that says something of every value of a type is a `Bool`
    /// still: truth has no level.
    fn forall(&mut self, cx: &mut Ctx, t: &Tm) {
        if let Tm::Pi(_, _, _, a, b, _) = t {
            self.sort_of(cx, a);
            let av = self.eval(cx, a);
            let mut cx = cx.clone();
            cx.bind(av);
            self.forall(&mut cx, b);
        } else {
            self.infer(cx, t);
        }
    }

    /// An inline refinement of `xs`, the variables it mentions: its base's
    /// level, and its conditions typed.
    fn infer_anon(&mut self, cx: &mut Ctx, d: DefId, xs: &[Tm]) -> Val {
        let mut base = self.e.g.defs[d.0 as usize].body.clone().expect("an inline refinement's base");
        let mut inner = Ctx { givens: cx.givens.clone(), ..Ctx::default() };
        // Over its parameters alone, under the variables here: a variable
        // is its level, so theirs come after.
        let l = cx.l();
        for i in 0..l {
            inner.define(cx.tys[i].clone(), cx.env[i].clone());
        }
        for x in xs {
            let Tm::Lam(_, _, _, b) = &base else { return self.unknown("an inline refinement's variables") };
            base = (**b).clone();
            let t = self.infer(cx, x);
            let v = self.eval(cx, x);
            inner.define(t, v);
        }
        inner.known = cx.known.clone();
        let s = self.sort_of(&mut inner, &base);
        let v = self.eval(&inner, &base);
        inner.bind(v);
        let (preds, teqs) = self.anon[&d].clone();
        for p in preds.iter() {
            self.infer(&mut inner, p);
        }
        for (a, b) in teqs.iter() {
            self.equated(&mut inner, a, b);
        }
        Val::Univ(s)
    }

    /// The type equations a function type's parameter carries (§9.3), of
    /// type `a`, given `x`.
    fn alias_equations(&self, a: &Val, x: &Val) -> Vec<(Val, Val)> {
        let Val::Neutral(Head::Def(d), sp) = a else { return Vec::new() };
        let Some((_, teqs)) = self.anon.get(d).filter(|x| !x.1.is_empty()) else { return Vec::new() };
        let mut env: Vec<Val> = sp.iter().filter_map(|e| if let Elim::App(v, _) = e { Some(v.clone()) } else { None }).collect();
        env.push(x.clone());
        let env = Env::from(env);
        teqs.iter().map(|(a, b)| (eval(&self.e.g, &env, a), eval(&self.e.g, &env, b))).collect()
    }

    /// A definition's type and equations where it is used.
    fn def_type(&mut self, d: DefId) -> (Val, Rc<Wants>) {
        let s = Sym::Def(d);
        let (ty, teqs) = if self.group.contains(&s) || self.copy_of.contains_key(&s) {
            (self.e.g.defs[d.0 as usize].ty.clone(), self.teqs.get(&d).cloned().unwrap_or_default())
        } else {
            let by = if self.holds(s) { 0 } else { self.fresh() };
            self.at(s, by, |k| k.signature(d))
        };
        (eval(&self.e.g, &Env::new(), &ty), teqs)
    }

    /// A constructor's type where it is used, and the equations it must
    /// meet, over its type's parameters and its fields.
    fn con_type(&mut self, c: ConId) -> (Val, Rc<Wants>) {
        let ci = &self.e.g.cons[c.0 as usize];
        let (own, tag) = (ci.ty, ci.tag);
        let t = if self.holds(Sym::Ty(own)) && !self.group.contains(&Sym::Ty(own)) {
            let l = self.fresh();
            self.copy_ty(own, l)
        } else {
            own
        };
        let terms = self.ty_use(t);
        let (np, nf) = (terms.params.len(), terms.fields[tag].len());
        let mut ty = Tm::TyConApp(t, (0..np).map(|i| Tm::Var(np + nf - 1 - i)).collect());
        for (f, i) in terms.fields[tag].iter().zip(&self.e.g.cons[c.0 as usize].fields).rev() {
            ty = Tm::Pi(i.0.clone(), i.1, i.2, Rc::new(f.clone()), Rc::new(ty), false);
        }
        for p in terms.params.iter().rev() {
            ty = Tm::Pi(Rc::from("p"), Mult::Zero, Icit::Impl, Rc::new(p.clone()), Rc::new(ty), false);
        }
        // The type's own are over its parameters alone.
        let under = |t: &Tm| rename_free(t, 0, &|i| i + nf);
        let teqs = terms.con_teqs[tag].iter().cloned().chain(terms.teqs.iter().map(|(a, b)| (under(a), under(b)))).collect();
        (eval(&self.e.g, &Env::new(), &ty), Rc::new(Wants { teqs, bases: terms.bases.clone() }))
    }

    fn arg(&mut self, cx: &mut Ctx, head: Tm, x: &Tm, ty: &Val, at: Option<Span>, explicit: Option<usize>) {
        let was = self.why;
        let is_type = matches!(self.whnf(cx, ty), Val::Univ(_));
        self.whys.push(Why { head, arg: is_type.then(|| x.clone()), at, explicit, field: self.field });
        self.why = self.whys.len() - 1;
        self.check(cx, x, ty);
        self.why = was;
    }

    fn apply(&mut self, cx: &mut Ctx, h: &Tm, xs: &[Arg]) -> Val {
        let (mut ty, wants) = match h {
            Tm::Def(d) => self.def_type(*d),
            Tm::Con(c) => self.con_type(*c),
            // Code that applies a function as written: its parameter is
            // what it is given.
            Tm::Lam(_, _, _, b) => {
                let t = self.infer(cx, xs[0].tm);
                let v = self.eval(cx, xs[0].tm);
                let mut c2 = cx.clone();
                c2.define(t, v);
                let xs: Vec<Tm> = xs[1..].iter().map(|x| rename_free(x.tm, 0, &|i| i + 1)).collect();
                let call = xs.into_iter().fold((**b).clone(), |f, x| Tm::App(Rc::new(f), Rc::new(x), Icit::Expl, Mult::Many, Pos::NONE));
                let r = self.infer(&mut c2, &call);
                return self.leaving(&c2, &r);
            }
            _ => (self.infer(cx, h), Rc::default()),
        };
        // Where the call is written: its last argument's.
        let at = xs.iter().rev().find_map(|x| x.at.span());
        let mut explicit = 0;
        let mut vals = Vec::new();
        for x in xs {
            let f = self.whnf(cx, &ty);
            let Val::Pi(_, _, icit, dom, clo, _) = self.based(cx, f) else { return self.unknown("a called function's type") };
            let shown = x.icit.unwrap_or(icit) == Icit::Expl;
            self.arg(cx, h.clone(), x.tm, &dom, at, shown.then_some(explicit));
            explicit += shown as usize;
            // Only what a later type names is computed: a list's elements
            // each hold the rest of it.
            let equations = !wants.teqs.is_empty() || !wants.bases.is_empty() || matches!(&*dom, Val::Neutral(Head::Def(d), _) if self.anon.get(d).is_some_and(|a| !a.1.is_empty()));
            let fixed = if let Tm::TyCon(c) = h { self.e.g.ty_order(*c).get(vals.len()).map(|k| (*c, *k)) } else { None };
            let v = if equations || fixed.is_some() || names_last(&clo) { self.eval(cx, x.tm) } else { Val::Error };
            if let Some((c, k)) = fixed {
                self.said_by_equation(cx, c, k, x.tm, &v, &dom);
            }
            for (a, b) in self.alias_equations(&dom, &v) {
                self.rel(cx, &a, &b, Rel::Eq);
            }
            ty = apply_closure(&self.e.g, &clo, v.clone());
            vals.push(v);
        }
        self.wanted(cx, h, &wants, vals, ty.clone());
        ty
    }

    fn wanted(&mut self, cx: &Ctx, h: &Tm, wants: &Wants, mut vals: Vec<Val>, rest: Val) {
        if wants.teqs.is_empty() && wants.bases.is_empty() {
            return;
        }
        let (n, result) = match h {
            Tm::Def(d) => (as_origin(self.origin(Sym::Def(*d))).and_then(|d| self.e.specs.get(&d)).map_or(0, |s| s.n_binders), true),
            Tm::Con(c) => (self.e.g.arity_con(*c), false),
            _ => (0, false),
        };
        // One given only some: whatever the others are.
        let (mut cx, mut rest) = (cx.clone(), rest);
        while vals.len() < n {
            let Val::Pi(_, _, _, a, c, _) = self.whnf(&cx, &rest) else { return self.lose("the arguments a call's type equations are over") };
            let x = cx.bind((*a).clone());
            rest = apply_closure(&self.e.g, &c, x.clone());
            vals.push(x);
        }
        vals.truncate(n);
        if result {
            vals.push(Val::Error);
        }
        if let Tm::Con(c) = h {
            let np = n - self.e.g.cons[c.0 as usize].fields.len();
            let mut env: Vec<Val> = vals[..np].to_vec();
            env.push(Val::Con(*c, vals.clone().into()));
            let env = Env::from(env);
            for (i, b) in &wants.bases {
                let b = eval(&self.e.g, &env, b);
                self.rel(&cx, &vals[np + i], &b, Rel::Le);
            }
        }
        let env = Env::from(vals);
        for (a, b) in &wants.teqs {
            let (a, b) = (eval(&self.e.g, &env, a), eval(&self.e.g, &env, b));
            self.rel(&cx, &a, &b, Rel::Eq);
        }
    }
}

fn as_origin(s: Sym) -> Option<DefId> {
    if let Sym::Def(d) = s { Some(d) } else { None }
}

struct Arg<'a> {
    tm: &'a Tm,
    icit: Option<Icit>,
    at: Pos,
}

/// Whether the type `clo` gives names the value it is given.
fn names_last(clo: &Closure) -> bool {
    fn names(t: &Tm, i: usize) -> bool {
        matches!(t, Tm::Var(j) if *j == i) || t.any_sub(|x, under| names(x, i + under))
    }
    names(&clo.body, 0)
}

/// The constraints: the least levels that meet them, or a cycle that says a
/// level is less than itself.
impl Kernel<'_> {
    /// The least levels that meet the constraints, with those only wished
    /// for as far as they can be met.
    fn solve(&self) -> Result<Vec<u32>, Vec<usize>> {
        let mut without = HashSet::new();
        loop {
            match self.least(&without) {
                Err(c) if c.iter().any(|i| self.constraints[*i].wished) => without.extend(c.into_iter().filter(|i| self.constraints[*i].wished)),
                found => return found,
            }
        }
    }

    fn least(&self, without: &HashSet<usize>) -> Result<Vec<u32>, Vec<usize>> {
        let n = self.unknowns as usize + 1;
        let mut out: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (i, c) in self.constraints.iter().enumerate().filter(|(i, _)| !without.contains(i)) {
            out[c.a.0 as usize].push(i);
        }
        let mut value = vec![0u32; n];
        // The constraint that last raised each unknown, and how long the
        // chain of those that raised it is: longer than there are unknowns,
        // it goes round.
        let mut by = vec![usize::MAX; n];
        let mut chain = vec![0usize; n];
        let mut queue: VecDeque<usize> = (0..n).collect();
        let mut queued = vec![true; n];
        while let Some(x) = queue.pop_front() {
            queued[x] = false;
            for &i in &out[x] {
                let c = &self.constraints[i];
                let y = c.b.0 as usize;
                let need = (value[x] + c.a.1).saturating_sub(c.b.1);
                if need <= value[y] {
                    continue;
                }
                by[y] = i;
                chain[y] = chain[x] + 1;
                // The number 0 can't be raised.
                if y == 0 || chain[y] > n {
                    return Err(self.cycle(&by, y));
                }
                value[y] = need;
                if !std::mem::replace(&mut queued[y], true) {
                    queue.push_back(y);
                }
            }
        }
        Ok(value)
    }

    /// The constraints that raised `x`, back to where they repeat, or to one
    /// nothing raised.
    fn cycle(&self, by: &[usize], x: usize) -> Vec<usize> {
        let mut seen: HashMap<usize, usize> = HashMap::new();
        let (mut path, mut x) = (Vec::new(), x);
        while by[x] != usize::MAX && !seen.contains_key(&x) {
            seen.insert(x, path.len());
            path.push(by[x]);
            x = self.constraints[by[x]].a.0 as usize;
        }
        path.split_off(seen.get(&x).copied().unwrap_or(0))
    }

    fn number(&self, l: u32, values: &[u32]) -> u32 {
        let (x, n) = self.levels[l as usize];
        values[x as usize] + n
    }

    /// Whether raising the levels in `t` makes it larger, or smaller.
    fn variance(&mut self, t: &Tm, up: bool, out: &mut (bool, bool)) {
        let hit = |up: bool, out: &mut (bool, bool)| if up { out.0 = true } else { out.1 = true };
        match t {
            Tm::Univ(_) => hit(up, out),
            Tm::Pi(_, _, _, a, b, _) => {
                self.variance(a, !up, out);
                self.variance(b, up, out);
            }
            Tm::TyCon(c) | Tm::TyConApp(c, _) => {
                let own = self.origin_ty(*c);
                if let Some(x) = self.e.levels.solved.get(&Sym::Ty(own)).filter(|x| x.holds) {
                    if x.co {
                        hit(up, out);
                    }
                    if x.contra {
                        hit(!up, out);
                    }
                }
                if let Tm::TyConApp(_, xs) = t {
                    for (x, v) in xs.iter().zip(arg_variance(&self.e.g.tys[own.0 as usize])) {
                        match v {
                            Some(v) => self.variance(x, up == v, out),
                            None => self.both(x, out),
                        }
                    }
                }
            }
            _ => self.both(t, out),
        }
    }

    fn both(&mut self, t: &Tm, out: &mut (bool, bool)) {
        let mut ls = BTreeSet::new();
        self.mentioned(t, &mut ls);
        if !ls.is_empty() {
            *out = (true, true);
        }
    }
}

/// The locals in scope somewhere: each one's type, and its value if it has
/// one.
type Scope = Vec<(Tm, Option<Tm>)>;

/// What a group's declarations are checked with, as elaborated, unknowns
/// put in.
struct Decl {
    sym: Sym,
    body: Option<Tm>,
    proof: Option<(Scope, Tm)>,
}

/// Whether `t` has an unknown left, or an error.
fn unknown(t: &Tm) -> bool {
    matches!(t, Tm::Meta(_) | Tm::Error | Tm::Shown(_)) || any_code(t, &mut unknown)
}

/// `Tm::any_sub`, without the cases a `match` leaves out: a branch that is
/// only `Error` (`Globals::mentions`).
fn any_code(t: &Tm, f: &mut dyn FnMut(&Tm) -> bool) -> bool {
    match t {
        Tm::Case(s, c) => {
            let arms = c.branches.iter().map(|b| &b.2).chain(c.lits.iter().map(|b| &b.1)).chain(c.default.as_ref());
            f(s) || arms.filter(|b| !matches!(b, Tm::Error)).any(f)
        }
        _ => t.any_sub(|x, _| f(x)),
    }
}

/// Why a group has no levels.
enum Refused {
    Cycle(Box<Refusal>),
    Lost(&'static str),
}

/// What an error says: the type that would hold itself, whether it is a
/// declared one, and where.
struct Refusal {
    ty: Text,
    declared: bool,
    at: Option<Span>,
    /// The argument itself, where the source shows it.
    exact: bool,
    /// The group's function whose own call makes it, where, and whether its
    /// result has the type too.
    call: Option<(Text, Span, bool)>,
}

impl Kernel<'_> {
    /// `s`'s terms put in at the group's own levels, and those levels.
    fn enter(&mut self, d: &Decl) -> (Vec<u32>, Option<Tm>) {
        self.from = Source::Own(Vec::new());
        let body = match d.sym {
            Sym::Ty(t) => {
                let mut terms = self.annot_type(t);
                terms.sort = self.fresh();
                self.types.insert(t, Rc::new(terms));
                None
            }
            Sym::Def(f) => {
                let (ty, teqs) = self.signature(f);
                self.teqs.insert(f, teqs);
                let body = d.body.as_ref().map(|b| self.annot(b));
                let plain = body.clone().map(without_haves);
                let i = &mut self.e.g.defs[f.0 as usize];
                i.ty = ty;
                i.body = plain;
                body
            }
            _ => unreachable!("a type or a definition"),
        };
        let Source::Own(v) = &self.from else { unreachable!() };
        (v.clone(), body)
    }

    fn check_type(&mut self, t: TyId) {
        let terms = self.types[&t].clone();
        let mut cx = Ctx::default();
        for p in &terms.params {
            self.sort_of(&mut cx, p);
            let v = self.eval(&cx, p);
            cx.bind(v);
        }
        let conds = self.preds(self.e.ty_conds.get(&t), terms.params.len());
        self.say(&mut cx, conds);
        for (a, b) in &terms.teqs {
            self.equated(&mut cx, a, b);
        }
        let mut over = cx.clone();
        over.bind(Val::TyCon(t, cx.env.iter().cloned().collect()));
        for (_, b) in &terms.bases {
            self.sort_of(&mut over, b);
        }
        let ctors = self.e.g.tys[t.0 as usize].ctors.clone();
        for ((c, fields), teqs) in ctors.iter().zip(&terms.fields).zip(&terms.con_teqs) {
            let mut cx = cx.clone();
            for (k, f) in fields.iter().enumerate() {
                self.field = Some((*c, k));
                let l = self.sort_of(&mut cx, f);
                self.field = None;
                self.at_most(l, terms.sort);
                let v = self.eval(&cx, f);
                cx.bind(v);
            }
            for (a, b) in teqs {
                self.equated(&mut cx, a, b);
            }
            let invs = self.preds(self.e.con_invs.get(c), cx.l());
            self.say(&mut cx, invs);
        }
    }

    /// Terms that say something of the variables in scope.
    fn say(&mut self, cx: &mut Ctx, ts: Vec<Tm>) {
        for t in ts {
            let t = self.annot(&t);
            self.infer(cx, &t);
        }
    }

    /// The binders of `d` in scope, its equations with them, and its
    /// result's type.
    fn binders(&mut self, d: DefId, ty: &Tm, n: usize) -> (Ctx, Val) {
        let mut cx = Ctx::default();
        let mut t = self.eval(&cx, ty);
        for _ in 0..n {
            let Val::Pi(_, _, _, a, c, _) = self.whnf(&cx, &t) else {
                self.lose("a definition's binders");
                break;
            };
            let x = cx.bind((*a).clone());
            let known = self.alias_equations(&a, &x);
            cx.givens.extend(known);
            t = apply_closure(&self.e.g, &c, x);
        }
        let mut env = cx.env.clone();
        env.push(Val::Error);
        for (a, b) in &self.teqs.get(&d).cloned().unwrap_or_default().teqs {
            cx.givens.push((eval(&self.e.g, &env, a), eval(&self.e.g, &env, b)));
        }
        (cx, t)
    }

    /// What `d`'s signature says: its type, and its conditions, over its
    /// binders and result.
    fn check_signature(&mut self, d: DefId) {
        let ty = self.e.g.defs[d.0 as usize].ty.clone();
        self.sort_of(&mut Ctx::default(), &ty);
        let Some(s) = self.e.specs.get(&d).cloned() else { return };
        let n = s.n_binders;
        let (cx, result) = self.binders(d, &ty, n);
        let mut over = cx.clone();
        over.bind(result);
        for (a, b) in &self.teqs.get(&d).cloned().unwrap_or_default().teqs {
            self.equated(&mut over, a, b);
        }
        let preds = self.preds(Some(&s.preds), n + 1);
        self.say(&mut over, preds);
        let mut over = cx.clone();
        for l in &s.late {
            let t = zonk_metas(&self.e.g, n, &l.ty);
            let t = self.annot(&t);
            self.sort_of(&mut over, &t);
        }
        let measure: Vec<Tm> = s.measure.iter().flat_map(|m| &m.0).map(|t| zonk_metas(&self.e.g, n, t)).collect();
        self.say(&mut over, measure);
    }

    fn check_body(&mut self, d: &Decl, f: DefId, ty: &Tm, body: Option<&Tm>) {
        if let Some(b) = body {
            // Under its binders, where its equations hold.
            let n = self.e.specs.get(&f).map_or(0, |s| s.n_binders);
            let mut inner = b;
            let mut under = 0;
            while let (Tm::Lam(_, _, _, x), true) = (inner, under < n) {
                inner = x;
                under += 1;
            }
            let (mut cx, result) = self.binders(f, ty, under);
            self.check(&mut cx, inner, &result);
            // An alias's predicates, over its parameters and the value.
            if self.e.alias_preds.contains_key(&f) {
                let k = lambdas(b);
                let (mut cx, _) = self.binders(f, ty, k);
                let base = (0..k).fold(b, |t, _| if let Tm::Lam(_, _, _, x) = t { x } else { t }).clone();
                let v = self.eval(&cx, &base);
                cx.bind(v);
                let preds = self.preds(self.e.alias_preds.get(&f), k + 1);
                self.say(&mut cx, preds);
            }
        }
        self.check_lemma(d, f, ty);
    }

    /// A lemma's `let`s and conclusion, over its binders, and its proof,
    /// over those and the variables of the `forall`s it concludes.
    fn check_lemma(&mut self, d: &Decl, f: DefId, ty: &Tm) {
        let Some(s) = self.e.specs.get(&f).cloned() else { return };
        let Some(ens) = &s.ensures else { return };
        let (mut cx, _) = self.binders(f, ty, s.n_binders);
        let types = self.e.levels.lets.get(&f).cloned().unwrap_or_default();
        for (t, l) in types.iter().zip(&s.lets) {
            let [t, l] = [t, l].map(|t| zonk_metas(&self.e.g, cx.l(), t));
            let (t, l) = (self.annot(&t), self.annot(&l));
            cx = self.let_in(&mut cx, &t, &l);
        }
        let ens = zonk_metas(&self.e.g, cx.l(), &ens.tm);
        let ens = self.annot(&ens);
        self.infer(&mut cx, &ens);
        let Some((tele, proof)) = &d.proof else { return };
        let mut rest = self.eval(&cx, &ens);
        for (ty, v) in &tele[cx.l().min(tele.len())..] {
            if let Some(v) = v {
                let (ty, v) = (self.annot(ty), self.annot(v));
                cx = self.let_in(&mut cx, &ty, &v);
                continue;
            }
            let Some((dom, r)) = self.concluded(&cx, &rest) else {
                self.lose("the variables a lemma concludes");
                return;
            };
            cx.bind(dom);
            rest = r;
        }
        let proof = self.annot(proof);
        self.infer(&mut cx, &proof);
    }

    /// The first variable of a `forall` that `v` is, or concludes where its
    /// premises hold, and what it says of it: the next variable in scope.
    fn concluded(&mut self, cx: &Ctx, v: &Val) -> Option<(Val, Val)> {
        let v = self.force(v.clone());
        match &v {
            Val::Neutral(Head::Prim(Prim::Forall(_), xs), sp) if sp.is_empty() => self.concluded(cx, &xs[0]),
            Val::Pi(_, _, _, a, c, _) => Some(((**a).clone(), apply_closure(&self.e.g, c, Val::var(cx.l())))),
            // Premises: `if p then q else True`.
            Val::Neutral(_, sp) => match sp.last() {
                Some(Elim::Case(c, env)) => c.branches.iter().map(|b| &b.2).chain(&c.default).find_map(|b| self.concluded(cx, &eval(&self.e.g, env, b))),
                _ => None,
            },
            _ => None,
        }
    }

    /// What the constraints that go round say.
    fn refusal(&mut self, cycle: &[usize]) -> Refusal {
        let whys: Vec<(bool, Why)> = cycle
            .iter()
            .map(|i| &self.constraints[*i])
            .filter(|c| c.why != usize::MAX)
            .map(|c| (c.a.1 > c.b.1, self.whys[c.why].clone()))
            .collect();
        let module = self.e.cur.clone();
        // The type given where a smaller one is taken: one declared here, if
        // one is.
        let own = |w: &Why| matches!(w.arg.as_ref().map(Tm::head), Some(Tm::TyCon(c) | Tm::TyConApp(c, _)) if self.group.contains(&Sym::Ty(*c)));
        let inner = whys
            .iter()
            .filter(|(_, w)| w.arg.is_some())
            .max_by_key(|(up, w)| (own(w), *up && w.explicit.is_some(), *up, w.at.is_some()))
            .map(|x| x.1.clone());
        let named = |k: &Kernel, t: &Tm| match t.head() {
            Tm::TyCon(c) | Tm::TyConApp(c, _) => (text!("`{}`", k.e.named_ty(k.origin_ty(*c))), true),
            Tm::Def(d) if !k.anon.contains_key(d) => (text!("`{}`", k.e.named_def(as_def(k.origin(Sym::Def(*d))))), false),
            _ => (text!("this function type"), false),
        };
        let given = inner.as_ref().and_then(|w| w.arg.as_ref());
        let (ty, declared) = given.map_or_else(|| (text!("this type"), false), |a| named(self, a));
        let field = inner.as_ref().and_then(|w| self.e.levels.fields.get(&w.field?));
        let mention = || {
            let (Tm::TyCon(c) | Tm::TyConApp(c, _)) = given?.head() else { return None };
            field?.1.iter().find(|x| x.0 == self.origin_ty(*c)).map(|x| x.1)
        };
        // An alias, or a call the compiler wrote, isn't written as the type.
        let written = |s: &str| match given.map(Tm::head) {
            Some(Tm::TyCon(c) | Tm::TyConApp(c, _)) => {
                let first = s.trim_start_matches('(').split(|c: char| c.is_whitespace() || matches!(c, '(' | ')')).next().unwrap_or_default();
                first.rsplit('.').next() == Some(&*self.e.g.tys[c.0 as usize].name)
            }
            Some(Tm::Pi(..)) => s.contains("->"),
            _ => true,
        };
        let exact = inner.as_ref().and_then(|w| Some((w.at?, w.explicit?))).and_then(|(at, k)| argument_at(self.e, &module, at, k, written)).or_else(mention);
        let at = exact.or_else(|| inner.as_ref().and_then(|w| w.at)).or_else(|| Some(field?.0)).or_else(|| whys.iter().find_map(|x| x.1.at));
        let call = whys.iter().find_map(|(_, w)| match w.head {
            Tm::Def(d) if self.group.contains(&Sym::Def(d)) => {
                let span = w.at?;
                let mut result = &self.e.g.defs[d.0 as usize].ty;
                while let Tm::Pi(_, _, _, _, b, _) = result {
                    result = b;
                }
                let gives = given.is_some_and(|a| match (a.head(), result.head()) {
                    (Tm::TyCon(a) | Tm::TyConApp(a, _), Tm::TyCon(b) | Tm::TyConApp(b, _)) => self.origin_ty(*a) == self.origin_ty(*b),
                    _ => false,
                });
                Some((self.e.named_def(d), span, gives))
            }
            _ => None,
        });
        Refusal { ty, declared, at, exact: exact.is_some(), call }
    }
}

/// Why a type can't hold itself.
fn held(r: &Refusal) -> Text {
    let ty = &r.ty;
    if r.declared { text!("{ty} holds a type, and a type that holds types can't hold itself") } else { text!("a type whose values hold, take or give types can't be one of those types") }
}

/// Where the `k`th argument of the call written at `at` is, if the call is
/// written as a function and its arguments, and that one as `named` says.
fn argument_at(e: &Elab, module: &str, at: Span, k: usize, named: impl Fn(&str) -> bool) -> Option<Span> {
    let at = e.real_span(module, at);
    let text = &e.sources.get(module)?.text;
    let text = text.get(at.start as usize..at.end as usize)?;
    let mut parts: Vec<(usize, usize)> = Vec::new();
    let (mut depth, mut start) = (0i32, None);
    for (i, c) in text.char_indices() {
        match c {
            // What a string or a comment holds is no argument's end.
            '"' | '#' | '\'' => return None,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
        if c.is_whitespace() && depth == 0 {
            if let Some(s) = start.take() {
                parts.push((s, i));
            }
        } else {
            start.get_or_insert(i);
        }
    }
    parts.extend(start.map(|s| (s, text.len())));
    let plain = parts.iter().all(|(s, _)| text[*s..].starts_with(|c: char| c.is_alphanumeric() || matches!(c, '(' | '[' | '_')));
    let (s, e) = *parts.get(k + 1).filter(|(s, e)| plain && named(&text[*s..*e]))?;
    Some(Span { start: at.start + s as u32, end: at.start + e as u32 })
}

/// `t` without the statements of its `have`s (`Prim::Have`), which only this
/// pass reads.
pub(super) fn without_haves(t: Tm) -> Tm {
    fn without(t: &Tm) -> Tm {
        match t {
            Tm::PrimApp(Prim::Have, xs, _) => without(&xs[1]),
            _ => t.map_sub(|x, _| without(x)),
        }
    }
    if has_haves(&t) { without(&t) } else { t }
}

fn has_haves(t: &Tm) -> bool {
    matches!(t, Tm::PrimApp(Prim::Have, ..)) || t.any_sub(|x, _| has_haves(x))
}

/// A module's declarations: which refer to which, and which hold types.
struct Module<'a> {
    e: &'a Elab,
    /// Inline refinements found to hold a type, or not.
    anon: HashMap<DefId, bool>,
}

impl Module<'_> {
    /// Whether `t` writes `Type`, or refers to a declaration whose levels
    /// aren't all the lowest and known.
    fn large(&mut self, t: &Tm) -> bool {
        let known = |s: Sym| self.e.levels.solved.contains_key(&s);
        let here = match t {
            Tm::Univ(_) => true,
            Tm::TyCon(c) | Tm::TyConApp(c, _) => known(Sym::Ty(*c)),
            Tm::Con(c) | Tm::ConApp(c, _) | Tm::Field(_, c, _, _) => known(Sym::Ty(self.e.g.cons[c.0 as usize].ty)),
            Tm::Def(d) if is_anon_alias(&self.e.g, *d) => self.anon_large(*d),
            Tm::Def(d) => known(Sym::Def(*d)),
            _ => false,
        };
        here || t.any_sub(|x, _| self.large(x))
    }

    fn anon_large(&mut self, d: DefId) -> bool {
        if let Some(x) = self.anon.get(&d) {
            return *x;
        }
        let mut large = false;
        self.e.inline_terms(d, &mut |t| large = large || self.large(t));
        self.anon.insert(d, large);
        large
    }

    /// Whether type `t`'s values hold types with levels, or say something of
    /// one, by a type equation or a class's type's base.
    fn type_holds(&mut self, t: TyId) -> bool {
        let e = self.e;
        let i = &e.g.tys[t.0 as usize];
        let np = i.params.len();
        let said = |n: usize, qs| pairs(&e.g, n, qs).into_iter().flat_map(|(a, b)| [a, b]);
        let mut says: Vec<Tm> = said(np, e.ty_teqs.get(&t)).chain(e.level_bases(t).into_iter().map(|b| b.1)).collect();
        for c in &i.ctors {
            let fields = &e.g.cons[c.0 as usize].fields;
            if fields.iter().any(|f| self.large(&f.3)) {
                return true;
            }
            says.extend(said(np + fields.len(), e.con_teqs.get(c)));
        }
        says.iter().any(|x| self.large(x))
    }

    /// Whether signature `t` gives something such a type: a `Type` it takes
    /// or returns is at its lowest level already.
    fn gives_large(&mut self, t: &Tm) -> bool {
        match t {
            Tm::Univ(_) => false,
            Tm::Pi(_, _, _, a, b, _) => self.gives_large(a) || self.gives_large(b),
            _ => self.large(t),
        }
    }
}

crate::persist_struct!(Levels { solved, failed, climbing, groups, bodies, proofs, lets, fields, so_far });
crate::persist_struct!(SoFar { elaborating, elaborated, waiting, checked, marks });
crate::persist_struct!(Solved { group, holds, sort, places, content, co, contra });

impl Elab {
    /// `body` as `d`'s is kept: the statements of its `have`s only until its
    /// module's levels are checked.
    pub(super) fn kept_body(&mut self, d: DefId, body: Tm) -> Tm {
        if has_haves(&body) {
            self.levels.bodies.insert(d, body.clone());
        }
        without_haves(body)
    }

    /// The base types of class `t`'s types: each with its field of the
    /// dictionary, over the class's parameters and the dictionary.
    fn level_bases(&self, t: TyId) -> Vec<(usize, Tm)> {
        let i = &self.g.tys[t.0 as usize];
        let [c] = i.ctors[..] else { return Vec::new() };
        if self.g.type_bases.is_empty() {
            return Vec::new();
        }
        let fields = 0..self.g.cons[c.0 as usize].fields.len();
        fields.flat_map(|k| self.g.type_bases.get(&(c, k)).into_iter().flatten().map(move |b| (k, b))).map(|(k, b)| (k, zonk_metas(&self.g, i.params.len() + 1, b))).collect()
    }

    /// The terms of inline refinement `d`, unknowns put in.
    fn inline_terms(&self, d: DefId, f: &mut dyn FnMut(&Tm)) {
        let Some(b) = &self.g.defs[d.0 as usize].body else { return };
        let b = zonk_metas(&self.g, 0, b);
        let n = lambdas(&b) + 1;
        f(&b);
        self.alias_preds.get(&d).into_iter().flatten().for_each(|p| f(&zonk_metas(&self.g, n, &p.tm)));
        for q in self.alias_teqs.get(&d).into_iter().flatten() {
            f(&zonk_metas(&self.g, n, &q.lhs));
            f(&zonk_metas(&self.g, n, &q.rhs));
        }
    }

    /// Every term declaration `d` is made of, unknowns put in. `sig`: of its
    /// type or parameters.
    fn level_terms(&self, d: &Decl, f: &mut dyn FnMut(&Tm, bool)) {
        let g = &self.g;
        let zonk = |n: usize, t: &Tm| zonk_metas(g, n, t);
        let teqs = |n: usize, qs: Option<&Vec<super::tyeq::TyEq>>, f: &mut dyn FnMut(&Tm, bool)| {
            for (a, b) in pairs(g, n, qs) {
                f(&a, false);
                f(&b, false);
            }
        };
        match d.sym {
            Sym::Ty(t) => {
                let i = &g.tys[t.0 as usize];
                i.params.iter().for_each(|p| f(&p.1, true));
                let np = i.params.len();
                self.ty_conds.get(&t).into_iter().flatten().for_each(|p| f(&zonk(np, &p.tm), false));
                teqs(np, self.ty_teqs.get(&t), f);
                self.level_bases(t).iter().for_each(|b| f(&b.1, false));
                for c in &i.ctors {
                    let fields = &g.cons[c.0 as usize].fields;
                    fields.iter().for_each(|x| f(&x.3, false));
                    self.con_invs.get(c).into_iter().flatten().for_each(|p| f(&zonk(np + fields.len(), &p.tm), false));
                    teqs(np + fields.len(), self.con_teqs.get(c), f);
                }
            }
            Sym::Def(t) => {
                f(&self.def_ty(t), true);
                if let Some(b) = &d.body {
                    f(b, false);
                    self.alias_preds.get(&t).into_iter().flatten().for_each(|p| f(&zonk(lambdas(b) + 1, &p.tm), false));
                }
                if let Some(s) = self.specs.get(&t) {
                    let n = s.n_binders;
                    s.preds.iter().for_each(|p| f(&zonk(n + 1, &p.tm), false));
                    s.late.iter().for_each(|l| f(&zonk(n, &l.ty), true));
                    s.measure.iter().flat_map(|m| &m.0).for_each(|t| f(&zonk(n, t), false));
                    s.lets.iter().enumerate().for_each(|(k, t)| f(&zonk(n + k, t), false));
                    self.levels.lets.get(&t).into_iter().flatten().enumerate().for_each(|(k, t)| f(&zonk(n + k, t), true));
                    s.ensures.iter().for_each(|p| f(&zonk(n + s.lets.len(), &p.tm), false));
                    teqs(n + 1, Some(&s.teqs), f);
                }
                if let Some((tele, t)) = &d.proof {
                    for (a, v) in tele {
                        f(a, true);
                        v.iter().for_each(|v| f(v, false));
                    }
                    f(t, false);
                }
            }
            _ => {}
        }
    }

    /// The declarations `t` refers to, through inline refinements too.
    fn level_refs(&self, t: &Tm, seen: &mut HashSet<DefId>, out: &mut Vec<Sym>) {
        let con = |c: &ConId| Sym::Ty(self.g.cons[c.0 as usize].ty);
        match t {
            Tm::TyCon(c) | Tm::TyConApp(c, _) => out.push(Sym::Ty(*c)),
            Tm::Con(c) | Tm::ConApp(c, _) | Tm::Field(_, c, _, _) => out.push(con(c)),
            Tm::Def(d) if is_anon_alias(&self.g, *d) => {
                if seen.insert(*d) {
                    self.inline_terms(*d, &mut |t| self.level_refs(t, seen, out));
                }
            }
            Tm::Def(d) => out.push(Sym::Def(*d)),
            Tm::Case(_, c) => out.extend(c.branches.iter().map(|b| con(&b.0))),
            _ => {}
        }
        t.each_sub(|x, _| self.level_refs(x, seen, out));
    }

    /// The levels of `module`'s declarations, once all are elaborated, and
    /// an error for each group that has none.
    pub(super) fn module_levels(&mut self, module: &str) {
        let found = std::mem::take(&mut self.levels.so_far).marks;
        let syms = self.level_syms(module);
        self.levels_of(module, &syms, Some(&found));
        self.levels.bodies.clear();
        self.levels.proofs.clear();
        self.levels.lets.clear();
        self.levels.fields.clear();
    }

    /// `new` are elaborated: the levels of each declaration all of whose
    /// parts now are, before anything computes with it. The module's end
    /// asks again (`module_levels`).
    pub(super) fn levels_so_far(&mut self, new: impl Iterator<Item = Sym>) {
        let module = self.cur.clone();
        let mut todo = Vec::new();
        // A class's types are read from its dictionary: elaborated with it.
        let mut new: Vec<Sym> = new.collect();
        let types = |s: &Sym| self.assoc_defs.iter().filter(|((t, _), _)| Sym::Ty(*t) == *s).map(|x| Sym::Def(*x.1)).collect::<Vec<_>>();
        let types: Vec<Sym> = new.iter().flat_map(types).collect();
        new.extend(types);
        for s in new {
            let (mut out, mut seen) = (Vec::new(), HashSet::new());
            let d = self.level_decl(s);
            self.level_terms(&d, &mut |t, _| self.level_refs(t, &mut seen, &mut out));
            out.retain(|x| match x {
                Sym::Ty(t) => *self.g.tys[t.0 as usize].module == *module,
                Sym::Def(d) => *self.g.defs[d.0 as usize].module == *module,
                _ => false,
            });
            let mut once = HashSet::new();
            out.retain(|x| once.insert(*x));
            self.levels.so_far.elaborated.insert(s, out);
            todo.push(s);
        }
        while let Some(s) = todo.pop() {
            let known = &mut self.levels.so_far;
            if known.checked.contains_key(&s) {
                continue;
            }
            // What it refers to that isn't checked.
            let (mut syms, mut seen) = (vec![s], HashSet::from([s]));
            let mut k = 0;
            let missing = loop {
                let Some(x) = syms.get(k) else { break None };
                let Some(refs) = known.elaborated.get(x) else { break Some(*x) };
                syms.extend(refs.iter().filter(|r| !known.checked.contains_key(r) && seen.insert(**r)).copied());
                k += 1;
            };
            if let Some(x) = missing {
                known.waiting.entry(x).or_default().push(s);
                continue;
            }
            self.levels_of(&module, &syms, None);
            let waiting = &mut self.levels.so_far.waiting;
            todo.extend(syms.iter().filter_map(|x| waiting.remove(x)).flatten());
        }
    }

    /// The module's declarations are all elaborated, and the instances they
    /// use found: the levels of those not known before.
    pub(super) fn levels_after_bodies(&mut self) {
        let known = &mut self.levels.so_far;
        known.checked.retain(|_, c| c.is_some());
        known.waiting.clear();
        let left: Vec<Sym> = self.level_syms(&self.cur).into_iter().filter(|s| !self.levels.so_far.checked.contains_key(s)).collect();
        self.levels_so_far(left.into_iter());
    }

    /// `module`'s declarations.
    fn level_syms(&self, module: &str) -> Vec<Sym> {
        let here = |m: &Name| **m == *module;
        let tys = (0..self.g.tys.len()).filter(|k| here(&self.g.tys[*k].module)).map(|k| Sym::Ty(TyId(k as u32)));
        let defs = (0..self.g.defs.len()).filter(|k| here(&self.g.defs[*k].module)).map(|k| DefId(k as u32));
        tys.chain(defs.filter(|d| !is_anon_alias(&self.g, *d)).map(Sym::Def)).collect()
    }

    /// Whether `d`, of the module being checked, is known to have levels, or
    /// that module's end is reached, whose errors say which have none.
    pub(super) fn has_levels(&self, d: DefId) -> bool {
        !self.levels.so_far.elaborating || self.levels.so_far.checked.get(&Sym::Def(d)) == Some(&Some(true))
    }

    /// The type of `d`, unknowns put in. What is kept of `d` stays as it is.
    fn def_ty(&self, d: DefId) -> Tm {
        zonk_metas(&self.g, 0, &self.g.defs[d.0 as usize].ty)
    }

    /// Declaration `s` as elaborated, unknowns put in.
    fn level_decl(&self, s: Sym) -> Decl {
        let mut d = Decl { sym: s, body: None, proof: None };
        if let Sym::Def(f) = s {
            let body = self.levels.bodies.get(&f).or(self.g.defs[f.0 as usize].body.as_ref());
            d.body = body.map(|b| zonk_metas(&self.g, 0, b));
            d.proof = self.levels.proofs.get(&f).map(|(cx, t)| self.proof_terms(cx, t));
        }
        d
    }

    /// The levels of `syms`, declarations of `module`, a group that refer to
    /// each other at a time. `found`: at the module's end, what was found
    /// before (`SoFar::marks`); a group is checked again if it, or one it
    /// refers to, has changed.
    fn levels_of(&mut self, module: &str, syms: &[Sym], found: Option<&HashMap<Sym, u128>>) {
        let early = found.is_none();
        let keeping = self.g.keeping.replace(false);
        let open = self.g.open_module.replace(Some(module.into()));
        let was = std::mem::replace(&mut self.cur, module.to_string());
        let fuel = self.g.fuel.get();
        let mut decls: Vec<Option<Decl>> = syms.iter().map(|s| Some(self.level_decl(*s))).collect();
        let at: HashMap<Sym, usize> = syms.iter().enumerate().map(|(i, s)| (*s, i)).collect();
        let edges: Vec<Vec<usize>> = decls
            .iter()
            .map(|d| {
                let (mut out, mut seen) = (Vec::new(), HashSet::new());
                self.level_terms(d.as_ref().expect("each once"), &mut |t, _| self.level_refs(t, &mut seen, &mut out));
                let out: BTreeSet<usize> = out.iter().filter_map(|s| at.get(s).copied()).collect();
                out.into_iter().collect()
            })
            .collect();
        // No level sees the bodies of functions that call themselves at
        // higher ones.
        let mut climbing: Vec<(DefId, bool)> = self.levels.climbing.iter().map(|d| (*d, self.g.defs[d.0 as usize].opaque)).collect();
        for (d, _) in &climbing {
            self.g.defs[d.0 as usize].opaque = true;
        }
        if !early {
            self.levels.failed.extend(self.with_errors.iter().copied());
        }
        let mut anon = HashMap::new();
        let nothing = HashMap::new();
        let known = found.unwrap_or(&nothing);
        let mut again = HashSet::new();
        for group in super::order::sccs(&edges) {
            let recursive = group.len() > 1 || edges[group[0]].contains(&group[0]);
            let refs: HashSet<Sym> = group.iter().flat_map(|k| &edges[*k]).map(|k| syms[*k]).collect();
            let group: Vec<Decl> = group.iter().map(|k| decls[*k].take().expect("each in one group")).collect();
            if early {
                let found = self.early_levels(module, &group, recursive, &mut anon, &mut climbing);
                self.levels.so_far.checked.extend(group.iter().map(|d| (d.sym, found)));
                if found == Some(true) {
                    let marks: Vec<(Sym, u128)> = group.iter().map(|d| (d.sym, self.level_mark(d))).collect();
                    self.levels.so_far.marks.extend(marks);
                }
            } else if !refs.is_disjoint(&again) || group.iter().any(|d| self.levels.failed.contains(&d.sym) || known.get(&d.sym) != Some(&self.level_mark(d))) {
                for d in &group {
                    again.insert(d.sym);
                    self.levels.solved.remove(&d.sym);
                    let climbs = |f: &DefId| Sym::Def(*f) == d.sym;
                    self.levels.climbing.retain(|f| !climbs(f));
                    if let Some(k) = climbing.iter().position(|x| climbs(&x.0)) {
                        let (f, opaque) = climbing.swap_remove(k);
                        self.g.defs[f.0 as usize].opaque = opaque;
                    }
                }
                self.group_levels(module, &group, recursive, &mut anon, &mut climbing);
            }
        }
        for (d, opaque) in climbing {
            self.g.defs[d.0 as usize].opaque = opaque;
        }
        // Nothing computes with what has none, nor reports what comes of it.
        if early {
            for s in syms {
                if let (Sym::Def(d), Some(Some(false))) = (s, self.levels.so_far.checked.get(s)) {
                    let body = &mut self.g.defs[d.0 as usize].body;
                    *body = body.is_some().then_some(Tm::Error);
                }
            }
        }
        self.cur = was;
        self.g.fuel.set(fuel);
        self.g.open_module.replace(open);
        self.g.keeping.set(keeping);
    }

    /// Whether a group has levels, as far as is known before the module's
    /// end: an error if it has none.
    fn early_levels(&mut self, module: &str, group: &[Decl], recursive: bool, anon: &mut HashMap<DefId, bool>, climbing: &mut Vec<(DefId, bool)>) -> Option<bool> {
        let mut found = Some(true);
        let mut worse = |x: Option<bool>| found = if found == Some(false) || x == Some(false) { Some(false) } else { found.and(x) };
        let checked = &self.levels.so_far.checked;
        for d in group {
            if self.with_errors.contains(&d.sym) {
                worse(None);
            }
            self.level_terms(d, &mut |t, _| {
                if unknown(t) {
                    worse(None);
                }
                let mut refs = Vec::new();
                self.level_refs(t, &mut HashSet::new(), &mut refs);
                refs.iter().filter_map(|r| checked.get(r)).for_each(|c| worse(*c));
            });
        }
        if found == Some(true) {
            let was = self.levels.failed.len();
            self.group_levels(module, group, recursive, anon, climbing);
            if self.levels.failed.len() > was {
                return Some(false);
            }
        }
        found
    }

    /// What `d`'s levels follow from, beside the levels of those it refers
    /// to: its terms, and what comparing types reads of it.
    fn level_mark(&self, d: &Decl) -> u128 {
        crate::known::hash128(|h| {
            match d.sym {
                Sym::Ty(t) => {
                    let i = &self.g.tys[t.0 as usize];
                    for v in [&i.positive, &i.negative, &i.fixed] {
                        v.iter().for_each(|x| h.write_u8(*x as u8));
                        h.write_u8(2);
                    }
                }
                Sym::Def(f) => h.write_u8(self.g.defs[f.0 as usize].opaque as u8),
                _ => {}
            }
            let mut seen = HashSet::new();
            self.level_terms(d, &mut |t, _| self.mark_term(t, &mut seen, h));
        })
    }

    /// `t` and the inline refinements it names, written to `h`.
    fn mark_term(&self, t: &Tm, seen: &mut HashSet<DefId>, h: &mut dyn Hasher) {
        let mut write = |tag: u8, xs: &[usize]| {
            h.write_u8(tag);
            xs.iter().for_each(|x| h.write_usize(*x));
        };
        match t {
            Tm::Var(i) => write(0, &[*i]),
            Tm::Def(d) => {
                write(1, &[d.0 as usize]);
                if is_anon_alias(&self.g, *d) && seen.insert(*d) {
                    self.inline_terms(*d, &mut |t| self.mark_term(t, seen, h));
                }
            }
            Tm::TyCon(c) => write(2, &[c.0 as usize]),
            Tm::Con(c) => write(3, &[c.0 as usize]),
            Tm::Meta(m) => write(4, &[m.0 as usize]),
            Tm::Univ(l) => write(5, &[*l as usize]),
            Tm::Pi(_, _, i, ..) => write(6, &[*i as usize]),
            Tm::Lam(_, _, i, _) => write(7, &[*i as usize]),
            Tm::App(_, _, i, ..) => write(8, &[*i as usize]),
            Tm::Let(..) => write(9, &[]),
            Tm::Field(_, c, i, _) => write(10, &[c.0 as usize, *i]),
            Tm::TyConApp(c, xs) => write(11, &[c.0 as usize, xs.len()]),
            Tm::ConApp(c, xs) => write(12, &[c.0 as usize, xs.len()]),
            Tm::Case(_, c) => {
                write(13, &[c.branches.len(), c.lits.len(), c.default.is_some() as usize]);
                c.branches.iter().for_each(|b| write(14, &[b.0.0 as usize, b.1]));
                c.lits.iter().for_each(|l| h.write(format!("{:?}", l.0).as_bytes()));
            }
            Tm::PrimApp(p, xs, _) => {
                write(15, &[xs.len()]);
                h.write(format!("{p:?}").as_bytes());
            }
            Tm::Lit(_) | Tm::Known(_) | Tm::Error | Tm::Shown(_) => {
                write(16, &[]);
                h.write(format!("{t:?}").as_bytes());
            }
        }
        t.each_sub(|x, _| self.mark_term(x, seen, h));
    }

    /// A proof and what is in scope where it is, as terms.
    fn proof_terms(&self, cx: &super::Cx, t: &Tm) -> (Scope, Tm) {
        let g = &self.g;
        let tele = (0..cx.lvl())
            .map(|l| {
                let x = &cx.locals[l];
                let ty = zonk_metas(g, l, &quote(g, l, &x.ty));
                let v = (!x.bound).then(|| zonk_metas(g, l, &x.def.as_deref().cloned().unwrap_or_else(|| quote(g, l, &cx.env[l]))));
                (ty, v)
            })
            .collect();
        (tele, zonk_metas(g, cx.lvl(), t))
    }

    fn group_levels(&mut self, module: &str, group: &[Decl], recursive: bool, anon: &mut HashMap<DefId, bool>, climbing: &mut Vec<(DefId, bool)>) {
        let (mut large, mut wrong) = (false, false);
        let mut m = Module { e: self, anon: std::mem::take(anon) };
        for d in group {
            m.e.level_terms(d, &mut |t, sig| {
                large = large || if sig { m.gives_large(t) } else { m.large(t) };
                wrong = wrong || m.e.in_error(t);
            });
            wrong = wrong || m.e.levels.failed.contains(&d.sym);
        }
        // What it stands for.
        let holds = large
            && group.iter().any(|d| match d.sym {
                Sym::Ty(t) => m.type_holds(t),
                _ => d.body.as_ref().is_some_and(|b| m.large(b)),
            });
        *anon = m.anon;
        if wrong {
            self.levels.failed.extend(group.iter().map(|d| d.sym));
            return;
        }
        if !large {
            return;
        }
        self.g.fuel.set(DEFAULT_FUEL);
        let refused = match self.solve_group(group, holds, true) {
            Ok(()) => return,
            Err(r) => r,
        };
        if recursive && matches!(refused, Refused::Cycle(_)) && self.climb(group, climbing) {
            return;
        }
        let first = group[0].sym;
        let at = |s: Sym| self.decl_spans.get(module).and_then(|v| v.iter().find(|(_, x)| *x == Some(s))).map(|x| x.0);
        let place = group.iter().find_map(|d| at(d.sym)).unwrap_or_default();
        let declaring = self.declaring.replace(first);
        match refused {
            Refused::Cycle(r) => {
                let copy = group.iter().filter_map(|d| if let Sym::Def(f) = d.sym { self.copy_defs.get(&f).map(|c| (c.header, self.default_named(f, c).name)) } else { None }).next();
                self.refuse(*r, place, copy);
            }
            Refused::Lost(what) => {
                let name = self.named_sym(first);
                self.err(
                    Diagnostic::error("internal", text!("`{name}`'s types could not be checked for one that holds itself"), place)
                        .with_note(text!("this is a bug in checkers: {} isn't known", crate::core::wording(what))),
                );
            }
        }
        self.declaring = declaring;
        self.levels.failed.extend(group.iter().map(|d| d.sym));
        self.with_errors.extend(group.iter().map(|d| d.sym));
    }

    /// Whether `t` has an error, or an unknown one left, or mentions a
    /// declaration that does.
    fn in_error(&self, t: &Tm) -> bool {
        let failed = |s: Sym| !self.levels.failed.is_empty() && self.levels.failed.contains(&s);
        let here = match t {
            Tm::Error | Tm::Shown(_) => true,
            Tm::Meta(_) => self.reported_error(),
            Tm::TyCon(c) | Tm::TyConApp(c, _) => failed(Sym::Ty(*c)),
            Tm::Con(c) | Tm::ConApp(c, _) => failed(Sym::Ty(self.g.cons[c.0 as usize].ty)),
            Tm::Def(d) => failed(Sym::Def(*d)),
            _ => false,
        };
        here || any_code(t, &mut |x| self.in_error(x))
    }

    /// `copy`: a class's default the group has a copy of, and the header of
    /// the instance that takes it.
    fn refuse(&mut self, r: Refusal, place: Span, copy: Option<(Span, Text)>) {
        let (ty, held) = (&r.ty, held(&r));
        // Nothing the instance writes is wrong but that it takes the default.
        if let Some((header, name)) = copy.filter(|_| !r.exact) {
            let d = Diagnostic::error("E0236", text!("{ty} would have to hold itself"), header)
                .with_label(text!("takes the default `{name}`, where {ty} must be smaller than itself"))
                .with_note(held)
                .with_help(text!("give `{name}` in the instance"));
            return self.err(d);
        }
        let mut d = Diagnostic::error("E0236", text!("{ty} would have to hold itself"), r.at.unwrap_or(place))
            .with_label(if r.exact { text!("this {ty} must be smaller than the one it is put in") } else { text!("here {ty} must be smaller than itself") });
        if let Some((f, span, gives)) = r.call.filter(|c| Some(c.1) != r.at) {
            d = d.with_secondary(span, if gives { text!("but `{f}` takes and returns the same {ty}") } else { text!("but `{f}` takes the same {ty} here as where it is called") });
        }
        self.err(d.with_note(held));
    }

    /// Give `group` its least levels, if it has any. `bodies`: with those
    /// its functions' bodies and proofs need, not only its signatures.
    fn solve_group(&mut self, group: &[Decl], holds: bool, bodies: bool) -> Result<(), Refused> {
        let (ntys, ndefs) = (self.g.tys.len(), self.g.defs.len());
        let kept: Vec<(DefId, Tm, Option<Tm>)> = group
            .iter()
            .filter_map(|d| if let Sym::Def(f) = d.sym { Some(f) } else { None })
            .map(|f| (f, self.g.defs[f.0 as usize].ty.clone(), self.g.defs[f.0 as usize].body.clone()))
            .collect();
        let number = self.levels.groups;
        let mut k = Kernel::new(self, group.iter().map(|d| d.sym).collect(), holds);
        let without: Vec<Decl>;
        let group = if bodies {
            group
        } else {
            without = group.iter().map(|d| Decl { sym: d.sym, body: None, proof: None }).collect();
            &without
        };
        let entered: Vec<(Vec<u32>, Option<Tm>)> = group.iter().map(|d| k.enter(d)).collect();
        // What the group's `all_one` takes for all its levels.
        k.from = Source::Own(entered.iter().flat_map(|x| x.0.iter().copied()).collect());
        for (d, (_, body)) in group.iter().zip(&entered) {
            match d.sym {
                Sym::Ty(t) => k.check_type(t),
                Sym::Def(f) => {
                    k.check_signature(f);
                    if bodies {
                        let ty = k.e.g.defs[f.0 as usize].ty.clone();
                        k.check_body(d, f, &ty, body.as_ref());
                    }
                }
                _ => {}
            }
        }
        let result = match k.solve() {
            Err(c) => Err(Refused::Cycle(Box::new(k.refusal(&c)))),
            Ok(_) if k.lost.is_some() => Err(Refused::Lost(k.lost.expect("just asked"))),
            Ok(values) => {
                let mut content = BTreeSet::new();
                let mut vary = (false, false);
                if holds {
                    let mut levels = BTreeSet::new();
                    for (d, (_, body)) in group.iter().zip(&entered) {
                        if let Sym::Ty(t) = d.sym {
                            let terms = k.types[&t].clone();
                            for f in terms.fields.iter().flatten().chain(terms.bases.iter().map(|b| &b.1)) {
                                k.mentioned(f, &mut levels);
                                k.variance(f, true, &mut vary);
                            }
                            for (a, b) in terms.con_teqs.iter().flatten().chain(&terms.teqs) {
                                for x in [a, b] {
                                    k.mentioned(x, &mut levels);
                                    k.both(x, &mut vary);
                                }
                            }
                        }
                        body.iter().for_each(|b| k.mentioned(b, &mut levels));
                    }
                    levels.remove(&k.own);
                    content.extend(levels.into_iter().map(|l| k.number(l, &values)));
                }
                let found: Vec<(Sym, Solved)> = group
                    .iter()
                    .zip(&entered)
                    .map(|(d, (places, _))| {
                        let places: Vec<u32> = places.iter().map(|l| k.number(*l, &values)).collect();
                        let sort = if let Sym::Ty(t) = d.sym { k.number(k.types[&t].sort, &values) } else { 0 };
                        let places = if places.iter().all(|l| *l == 0) { Rc::from([]) } else { places.into() };
                        (d.sym, Solved { group: number, holds, sort, places, content: content.clone(), co: vary.0, contra: vary.1 })
                    })
                    .collect();
                Ok(found)
            }
        };
        self.drop_copies(ntys, ndefs);
        for (f, ty, body) in kept {
            let i = &mut self.g.defs[f.0 as usize];
            i.ty = ty;
            i.body = body;
        }
        let found = result?;
        self.levels.groups += 1;
        self.levels.solved.extend(found.into_iter().filter(|(_, x)| x.holds || x.sort > 0 || !x.places.is_empty()));
        Ok(())
    }

    /// Drop the copies a group's check made, those after `ntys` types and
    /// `ndefs` definitions, and what is remembered of them: the next
    /// declared take their numbers.
    fn drop_copies(&mut self, ntys: usize, ndefs: usize) {
        self.g.tys.truncate(ntys);
        self.g.defs.truncate(ndefs);
        self.g.value_params.borrow_mut().retain(|t, _| (t.0 as usize) < ntys);
    }

    /// Functions may call themselves at higher levels than their own (SPEC
    /// §4): their signatures' levels are fixed first, the least their types
    /// allow, and their bodies are checked with each call of one of them a
    /// use like any other. Only functions whose results have no levels, so
    /// that what one returns is the same whatever level it is called at.
    fn climb(&mut self, group: &[Decl], climbing: &mut Vec<(DefId, bool)>) -> bool {
        let own: HashSet<Sym> = group.iter().map(|d| d.sym).collect();
        let mut m = Module { e: self, anon: HashMap::new() };
        let mut hidden = Vec::new();
        for d in group {
            let Sym::Def(f) = d.sym else { return false };
            let ty = m.e.def_ty(f);
            let mut ty = &ty;
            let mut named = Vec::new();
            m.e.level_refs(ty, &mut HashSet::new(), &mut named);
            while let Tm::Pi(_, _, _, _, b, _) = ty {
                ty = b;
            }
            hidden.push(max_var(ty).is_some());
            if m.large(ty) || named.iter().any(|s| own.contains(s)) {
                return false;
            }
        }
        if self.solve_group(group, false, false).is_err() {
            return false;
        }
        let fns: Vec<DefId> = group.iter().map(|d| as_def(d.sym)).collect();
        let opaque: Vec<bool> = fns.iter().zip(&hidden).map(|(f, h)| {
            let i = &mut self.g.defs[f.0 as usize];
            let sealed = i.opaque || *h;
            std::mem::replace(&mut i.opaque, sealed)
        }).collect();
        let fits = group.iter().all(|d| {
            let f = as_def(d.sym);
            let (ntys, ndefs) = (self.g.tys.len(), self.g.defs.len());
            let ty = self.g.defs[f.0 as usize].ty.clone();
            let mut k = Kernel::new(self, HashSet::new(), false);
            let (own_ty, teqs) = k.at(d.sym, 0, |k| k.signature(f));
            k.teqs.insert(f, teqs);
            let body = d.body.as_ref().map(|b| k.annot(b));
            k.check_body(d, f, &own_ty, body.as_ref());
            let fits = k.lost.is_none() && k.solve().is_ok();
            self.drop_copies(ntys, ndefs);
            self.g.defs[f.0 as usize].ty = ty;
            fits
        });
        if fits {
            self.levels.climbing.extend(fns.iter().zip(&hidden).filter(|x| *x.1).map(|x| x.0));
            climbing.extend(fns.into_iter().zip(opaque));
        } else {
            for (f, opaque) in fns.iter().zip(opaque) {
                self.g.defs[f.0 as usize].opaque = opaque;
                self.levels.solved.remove(&Sym::Def(*f));
            }
        }
        fits
    }
}

