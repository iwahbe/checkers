//! PROTOTYPE (#1617): levels inferred over elaborated core. Every declaration
//! is checked once, at the lowest levels that do; a use of it is shifted as
//! a whole (one unknown per use), so declarations are generic in their level.
use super::Elab;
use crate::core::*;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// A level: variable `0` is the number 0.
type Lvl = (u32, u32);

#[derive(Default, Clone)]
pub struct Tables {
    pub tys: HashMap<TyId, TyLv>,
    pub defs: HashMap<DefId, DefLv>,
}
#[derive(Clone, Default)]
pub struct TyLv {
    sort: u32,
    pub vars: f64,
    relevant: bool,
    content: BTreeSet<u32>,
    /// Solved parameters' and fields' types, where not all lowest.
    solved: Option<(Vec<Tm>, Vec<Vec<Tm>>)>,
    co: bool,
    contra: bool,
}
#[derive(Clone, Default)]
pub struct DefLv {
    pub vars: f64,
    relevant: bool,
    content: BTreeSet<u32>,
    solved: Option<(Tm, Option<Tm>)>,
    teqs: Option<Vec<(Tm, Tm)>>,
}

const MARK: &str = "@level";
const MARK_HEAD: &str = "@head";
fn at_level(t: Tm, n: u32) -> Tm {
    if n == 0 { t } else { Tm::Let(Rc::from(MARK), Mult::Zero, Rc::new(Tm::Univ(n)), Rc::new(t), Rc::new(Tm::Var(0))) }
}
fn marked(t: &Tm) -> Option<(u32, &Tm)> {
    match t {
        Tm::Let(n, _, k, x, _) if &**n == MARK => match &**k { Tm::Univ(k) => Some((*k, x)), _ => None },
        _ => None,
    }
}

fn marked_head(t: &Tm) -> Option<(u32, TyId, &Vec<Tm>)> {
    match t {
        Tm::Let(n, _, k, x, _) if &**n == MARK_HEAD => match (&**k, &**x) { (Tm::Univ(k), Tm::TyConApp(c, v)) => Some((*k, *c, v)), _ => None },
        _ => None,
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rel { Le, Ge, Eq }
impl Rel {
    fn flip(self) -> Rel { match self { Rel::Le => Rel::Ge, Rel::Ge => Rel::Le, Rel::Eq => Rel::Eq } }
}

struct C { a: Lvl, b: Lvl, why: usize }

#[derive(Clone, Default)]
struct Ctx { tys: Vec<Val>, env: Env, known: Vec<(Val, Val)>, givens: Vec<(Val, Val)> }
impl Ctx {
    fn l(&self) -> usize { self.tys.len() }
    fn bind(&mut self, ty: Val) -> Val { let v = Val::var(self.l()); self.tys.push(ty); self.env.push(v.clone()); v }
    fn define(&mut self, ty: Val, v: Val) { self.tys.push(ty); self.env.push(v); }
}

/// Context entries of a proof: name, type, value if defined.
pub type Tele = Vec<(Name, Tm, Option<Tm>)>;
thread_local! { pub static PROOFS: std::cell::RefCell<Vec<(DefId, Tele, Tm)>> = const { std::cell::RefCell::new(Vec::new()) }; }

struct K<'a> {
    e: &'a mut Elab,
    lv: Vec<Lvl>,
    ids: HashMap<Lvl, u32>,
    nvars: u32,
    cons: Vec<C>,
    whys: Vec<String>,
    why: usize,
    ty_copy: HashMap<(TyId, u32), TyId>,
    ty_of: HashMap<TyId, (TyId, u32)>,
    def_copy: HashMap<(DefId, u32), DefId>,
    def_of: HashMap<DefId, (DefId, u32)>,
    /// The group being checked: types' parameters, fields and sort.
    group_tys: HashMap<TyId, (Vec<Tm>, Vec<Vec<Tm>>, u32)>,
    group_defs: HashSet<DefId>,
    group_relevant: bool,
    /// Copies of inline refinements, one per use, and their conditions.
    anon: HashMap<DefId, Vec<Tm>>,
    log: Vec<String>,
}

fn has_error(t: &Tm) -> bool { matches!(t, Tm::Error | Tm::Shown(_)) || t.any_sub(|x, _| has_error(x)) }

impl K<'_> {
    fn id(&mut self, l: Lvl) -> u32 {
        let next = self.lv.len() as u32;
        let lv = &mut self.lv;
        *self.ids.entry(l).or_insert_with(|| { lv.push(l); next })
    }
    fn fresh(&mut self) -> u32 { self.nvars += 1; let v = self.nvars; self.id((v, 0)) }
    fn plus(&mut self, id: u32, n: u32) -> u32 { let (v, c) = self.lv[id as usize]; self.id((v, c + n)) }
    fn le(&mut self, a: u32, b: u32) {
        if a == b { return }
        let (a, b) = (self.lv[a as usize], self.lv[b as usize]);
        self.cons.push(C { a, b, why: self.why });
    }
    fn rel_lv(&mut self, a: u32, b: u32, r: Rel) {
        if r != Rel::Ge { self.le(a, b) }
        if r != Rel::Le { self.le(b, a) }
    }
    fn t(&self) -> &Tables { &self.e.levels }
    fn ty_relevant(&self, t: TyId) -> bool { self.t().tys.get(&t).is_some_and(|x| x.relevant) }
    fn def_relevant(&self, t: DefId) -> bool { self.t().defs.get(&t).is_some_and(|x| x.relevant) }
    fn origin_ty(&self, t: TyId) -> TyId { self.ty_of.get(&t).map_or(t, |x| x.0) }

    fn copy_ty(&mut self, t: TyId, k: u32) -> TyId {
        if !self.ty_relevant(t) || self.lv[k as usize] == (0, 0) { return t }
        if let Some(c) = self.ty_copy.get(&(t, k)) { return *c }
        let g = &mut self.e.g;
        let i = &g.tys[t.0 as usize];
        let n = TyInfo { name: format!("{}@{:?}", i.name, self.lv[k as usize]).into(), module: i.module.clone(), params: i.params.clone(), ctors: i.ctors.clone(), is_record: i.is_record, is_abstract: i.is_abstract, positive: i.positive.clone(), negative: i.negative.clone(), fixed: i.fixed.clone(), dicts: i.dicts, order: i.order.clone(), plain: i.plain };
        let c = TyId(g.tys.len() as u32);
        g.tys.push(n);
        self.ty_copy.insert((t, k), c);
        self.ty_of.insert(c, (t, k));
        c
    }
    fn copy_def(&mut self, d: DefId, k: u32) -> DefId {
        if !self.def_relevant(d) || self.lv[k as usize] == (0, 0) { return d }
        if let Some(c) = self.def_copy.get(&(d, k)) { return *c }
        let (ty, body) = self.stored_def(d);
        let i = &self.e.g.defs[d.0 as usize];
        let n = DefInfo { name: format!("{}@{:?}", i.name, self.lv[k as usize]).into(), module: i.module.clone(), ty: Tm::Error, body: None, opaque: i.opaque, sealed: i.sealed, free: i.free, measure: None };
        let c = DefId(self.e.g.defs.len() as u32);
        self.e.g.defs.push(n);
        self.def_copy.insert((d, k), c);
        self.def_of.insert(c, (d, k));
        let ty = self.shift(&ty, k);
        let body = body.map(|b| self.shift(&b, k));
        let i = &mut self.e.g.defs[c.0 as usize];
        i.ty = ty;
        i.body = body;
        c
    }
    fn stored_def(&self, d: DefId) -> (Tm, Option<Tm>) {
        if let Some(DefLv { solved: Some(s), .. }) = self.t().defs.get(&d) { return s.clone() }
        let i = &self.e.g.defs[d.0 as usize];
        (i.ty.clone(), i.body.clone())
    }
    /// A solved term with its levels raised by `k`.
    fn shift(&mut self, t: &Tm, k: u32) -> Tm {
        if let Some((n, x)) = marked(t) { let k = self.plus(k, n); return self.shift(x, k) }
        if let Some((n, c, v)) = marked_head(t) { let i = self.plus(k, n); let c = self.copy_ty(c, i); return Tm::TyConApp(c, v.iter().map(|x| self.shift(x, k)).collect()) }
        match t {
            Tm::Univ(n) if *n == OPEN_TYPE => t.clone(),
            Tm::Univ(n) => Tm::Univ(self.plus(k, *n)),
            Tm::TyCon(c) => Tm::TyCon(self.copy_ty(*c, k)),
            Tm::TyConApp(c, v) => { let c = self.copy_ty(*c, k); Tm::TyConApp(c, v.iter().map(|x| self.shift(x, k)).collect()) }
            Tm::Def(d) => Tm::Def(self.copy_def(*d, k)),
            _ => t.map_sub(|x, _| self.shift(x, k)),
        }
    }
    /// One of the group's terms, each `Type` and each use at a level of its own.
    fn annot(&mut self, t: &Tm) -> Tm {
        match t {
            Tm::Univ(n) if *n == OPEN_TYPE => t.clone(),
            Tm::Univ(_) => Tm::Univ(self.fresh()),
            Tm::TyCon(c) => Tm::TyCon(self.annot_ty(*c)),
            Tm::TyConApp(c, v) => { let c = self.annot_ty(*c); Tm::TyConApp(c, v.iter().map(|x| self.annot(x)).collect()) }
            Tm::Def(d) if is_anon_alias(&self.e.g, *d) => Tm::Def(self.copy_anon(*d)),
            Tm::Def(d) if !self.group_defs.contains(d) && self.def_relevant(*d) => { let k = self.fresh(); Tm::Def(self.copy_def(*d, k)) }
            _ => t.map_sub(|x, _| self.annot(x)),
        }
    }
    /// An inline refinement, at levels of its own at each use.
    fn copy_anon(&mut self, d: DefId) -> DefId {
        let i = &self.e.g.defs[d.0 as usize];
        let n = DefInfo { name: i.name.clone(), module: i.module.clone(), ty: Tm::Error, body: None, opaque: false, sealed: false, free: true, measure: None };
        let body = i.body.clone().map(|b| zonk_metas(&self.e.g, 0, &b)).unwrap_or(Tm::Error);
        let c = DefId(self.e.g.defs.len() as u32);
        self.e.g.defs.push(n);
        let mut np = 0;
        let mut b = &body;
        while let (Tm::Lam(_, _, _, x), true) = (b, true) { np += 1; b = x; }
        let preds: Vec<Tm> = self.e.alias_preds.get(&d).into_iter().flatten().map(|p| zonk_metas(&self.e.g, np + 1, &p.tm)).collect();
        let body = self.annot(&body);
        let preds = preds.iter().map(|p| self.annot(p)).collect();
        self.e.g.defs[c.0 as usize].body = Some(body);
        self.anon.insert(c, preds);
        c
    }
    fn annot_ty(&mut self, c: TyId) -> TyId {
        if self.group_tys.contains_key(&c) || !self.ty_relevant(c) { return c }
        let k = self.fresh();
        self.copy_ty(c, k)
    }

    // values
    fn eval(&self, cx: &Ctx, t: &Tm) -> Val { eval(&self.e.g, &cx.env, t) }
    fn whnf(&self, cx: &Ctx, v: &Val) -> Val {
        let g = &self.e.g;
        let mut v = force(g, v.clone());
        'again: loop {
            if cx.known.is_empty() { return v }
            let Val::Neutral(h, sp) = &v else { return v };
            for n in (0..=sp.len()).rev() {
                if n < sp.len() && !matches!(sp[n], Elim::Case(..) | Elim::Field(..)) { continue }
                let pre = quote(g, cx.l(), &Val::Neutral(h.clone(), Rc::new(sp[..n].to_vec())));
                if let Some((_, k)) = cx.known.iter().rev().find(|(t, _)| tm_eq(&quote(g, cx.l(), t), &pre)) {
                    let mut r = k.clone();
                    for e in &sp[n..] { r = elim(g, r, e.clone()); }
                    v = force(g, r);
                    continue 'again;
                }
            }
            return v;
        }
    }
    fn content_of_ty(&self, c: TyId) -> (BTreeSet<u32>, u32) {
        let (o, k) = self.ty_of.get(&c).copied().unwrap_or((c, 0));
        (self.t().tys.get(&o).map(|x| x.content.clone()).unwrap_or_default(), k)
    }
    /// The levels a term mentions, what it refers to included.
    fn levels(&mut self, t: &Tm, out: &mut BTreeSet<u32>) {
        let (cs, k) = match t {
            Tm::Univ(n) if *n != OPEN_TYPE => { out.insert(*n); return }
            Tm::TyCon(c) | Tm::TyConApp(c, _) if self.group_tys.contains_key(c) => {
                if self.group_relevant { let s = self.group_tys[c].2; out.insert(s); }
                (BTreeSet::new(), 0)
            }
            Tm::TyCon(c) | Tm::TyConApp(c, _) => self.content_of_ty(*c),
            Tm::Def(d) => {
                let (o, k) = self.def_of.get(d).copied().unwrap_or((*d, 0));
                (self.t().defs.get(&o).filter(|x| x.relevant).map(|x| x.content.clone()).unwrap_or_default(), k)
            }
            _ => (BTreeSet::new(), 0),
        };
        for c in cs { let i = self.plus(k, c); out.insert(i); }
        let mut subs = Vec::new();
        t.each_sub(|x, _| subs.push(x.clone()));
        for s in subs { self.levels(&s, out); }
    }
    fn levels_of(&mut self, cx: &Ctx, v: &Val) -> BTreeSet<u32> {
        let t = quote(&self.e.g, cx.l(), v);
        let mut s = BTreeSet::new();
        self.levels(&t, &mut s);
        s
    }
    fn all_equal(&mut self, s: BTreeSet<u32>) {
        let v: Vec<u32> = s.into_iter().collect();
        for w in v.windows(2) { self.rel_lv(w[0], w[1], Rel::Eq); }
    }
    fn show(&self, cx: &Ctx, v: &Val) -> String {
        let mut c = super::Cx::default();
        for i in 0..cx.l() { c.bind(&format!("v{i}"), Val::Error, Mult::Many); }
        self.e.show_val(&c, v).plain()
    }
    /// Types equal by other means (a type equation, a base type): every
    /// level either mentions is one.
    fn loose(&mut self, cx: &Ctx, a: &Val, b: &Val, what: &str) {
        let (la, lb) = (self.levels_of(cx, a), self.levels_of(cx, b));
        if la.is_empty() && lb.is_empty() { return }
        let mut s: BTreeSet<u32> = la.union(&lb).copied().collect();
        for (x, y) in cx.givens.clone() { s.extend(self.levels_of(cx, &x)); s.extend(self.levels_of(cx, &y)); }
        let line = format!("{what}: `{}` and `{}` where {}", self.show(cx, a), self.show(cx, b), self.whys[self.why]);
        self.log.push(line);
        self.all_equal(s);
    }
    fn rel(&mut self, cx: &Ctx, a: &Val, b: &Val, r: Rel) {
        if self.levels_of(cx, a).is_empty() && self.levels_of(cx, b).is_empty() { return }
        // One declaration's result at one shift, with one spine: nothing to ask.
        let (a, b) = (self.whnf(cx, a), self.whnf(cx, b));
        match (&a, &b) {
            (Val::Univ(x), Val::Univ(y)) => self.rel_lv(*x, *y, r),
            (Val::Pi(_, _, _, a1, c1, _), Val::Pi(_, _, _, a2, c2, _)) => {
                self.rel(cx, a1, a2, r.flip());
                let mut cx = cx.clone();
                let x = cx.bind((**a1).clone());
                let (p, q) = (apply_closure(&self.e.g, c1, x.clone()), apply_closure(&self.e.g, c2, x));
                self.rel(&cx, &p, &q, r);
            }
            (Val::TyCon(t1, a1), Val::TyCon(t2, a2)) if self.origin_ty(*t1) == self.origin_ty(*t2) || self.e.g.same_action(*t1, *t2) => {
                let o = self.origin_ty(*t1);
                let (k1, k2) = (self.ty_of.get(t1).map_or(0, |x| x.1), self.ty_of.get(t2).map_or(0, |x| x.1));
                if k1 != k2 {
                    let i = self.t().tys.get(&o).cloned().unwrap_or_default();
                    match (i.co, i.contra) {
                        (true, false) => self.rel_lv(k1, k2, r),
                        (false, true) => self.rel_lv(k1, k2, r.flip()),
                        _ => self.rel_lv(k1, k2, Rel::Eq),
                    }
                }
                let ti = &self.e.g.tys[o.0 as usize];
                let n = ti.params.len() - ti.dicts;
                let vs: Vec<Rel> = (0..n).map(|i| {
                    let get = |v: &Vec<bool>| v.get(i).copied().unwrap_or(false);
                    if !is_type_former(&ti.params[i].1) || get(&ti.fixed) { Rel::Eq } else if get(&ti.positive) { r } else if get(&ti.negative) { r.flip() } else { Rel::Eq }
                }).collect();
                for ((x, y), v) in a1.iter().zip(a2.iter()).zip(vs) { self.rel(cx, x, y, v); }
            }
            (Val::Lam(_, _, i, c), o) => { let i = *i; let mut cx = cx.clone(); let x = cx.bind(Val::Error); let p = apply_closure(&self.e.g, c, x.clone()); let q = app(&self.e.g, o.clone(), x, i); self.rel(&cx, &p, &q, r) }
            (o, Val::Lam(_, _, i, c)) => { let i = *i; let mut cx = cx.clone(); let x = cx.bind(Val::Error); let q = apply_closure(&self.e.g, c, x.clone()); let p = app(&self.e.g, o.clone(), x, i); self.rel(&cx, &p, &q, r) }
            (Val::Con(c1, a1), Val::Con(c2, a2)) if c1 == c2 && a1.len() == a2.len() => { for (x, y) in a1.iter().zip(a2.iter()) { self.rel(cx, x, y, Rel::Eq); } }
            (Val::Neutral(h1, s1), Val::Neutral(h2, s2)) if s1.len() == s2.len() && self.same_head(h1, h2) => {
                if let (Head::Def(x), Head::Def(y)) = (h1, h2) {
                    let (k1, k2) = (self.def_of.get(x).map_or(0, |x| x.1), self.def_of.get(y).map_or(0, |x| x.1));
                    self.rel_lv(k1, k2, Rel::Eq);
                }
                if let (Head::Prim(_, x), Head::Prim(_, y)) = (h1, h2) { for (x, y) in x.iter().zip(y.iter()) { self.rel(cx, x, y, Rel::Eq); } }
                for (x, y) in s1.iter().zip(s2.iter()) {
                    match (x, y) {
                        (Elim::App(x, _), Elim::App(y, _)) => self.rel(cx, x, y, Rel::Eq),
                        (Elim::Field(..), Elim::Field(..)) => {}
                        (Elim::Case(c1, e1), Elim::Case(c2, e2)) if c1.branches.len() == c2.branches.len() && c1.lits.len() == c2.lits.len() => {
                            let mut arms: Vec<(usize, Tm, Tm)> = c1.branches.iter().zip(&c2.branches).map(|(x, y)| (x.1, x.2.clone(), y.2.clone())).collect();
                            arms.extend(c1.lits.iter().zip(&c2.lits).map(|(x, y)| (0, x.1.clone(), y.1.clone())));
                            if let (Some(x), Some(y)) = (&c1.default, &c2.default) { arms.push((0, x.clone(), y.clone())); }
                            for (n, x, y) in arms {
                                let mut cx = cx.clone();
                                let (mut e1, mut e2) = (e1.clone(), e2.clone());
                                for _ in 0..n { let v = cx.bind(Val::Error); e1.push(v.clone()); e2.push(v); }
                                let (x, y) = (eval(&self.e.g, &e1, &x), eval(&self.e.g, &e2, &y));
                                self.rel(&cx, &x, &y, r);
                            }
                        }
                        _ => { self.loose(cx, &a, &b, "spine"); return }
                    }
                }
            }
            _ => self.loose(cx, &a, &b, "loose"),
        }
    }
    fn same_head(&self, a: &Head, b: &Head) -> bool {
        let o = |d: &DefId| self.def_of.get(d).map_or(*d, |x| x.0);
        match (a, b) {
            (Head::Var(x), Head::Var(y)) => x == y,
            (Head::Meta(x), Head::Meta(y)) => x == y,
            (Head::Def(x), Head::Def(y)) => o(x) == o(y),
            (Head::Prim(p, x), Head::Prim(q, y)) => p == q && x.len() == y.len(),
            _ => false,
        }
    }

    // typing
    fn ty_params(&mut self, c: TyId) -> (Vec<Tm>, Vec<Vec<Tm>>, u32) {
        if let Some(x) = self.group_tys.get(&c) { return x.clone() }
        let (o, k) = match self.ty_of.get(&c) { Some(x) => *x, None if self.ty_relevant(c) => (c, 0), None => (c, self.fresh()) };
        let i = self.t().tys.get(&o).cloned().unwrap_or_default();
        let (ps, fs) = i.solved.unwrap_or_else(|| (self.e.g.tys[o.0 as usize].params.iter().map(|p| p.1.clone()).collect(), self.e.g.tys[o.0 as usize].ctors.iter().map(|c| self.e.g.cons[c.0 as usize].fields.iter().map(|f| f.3.clone()).collect()).collect()));
        let ps = ps.iter().map(|p| self.shift(p, k)).collect();
        let fs = fs.iter().map(|v| v.iter().map(|p| self.shift(p, k)).collect()).collect();
        let s = self.plus(k, i.sort);
        (ps, fs, s)
    }
    fn sort_of(&mut self, cx: &mut Ctx, t: &Tm) -> u32 {
        let ty = self.infer(cx, t);
        match self.whnf(cx, &ty) {
            Val::Univ(u) => u,
            _ => {
                let v = self.eval(cx, t);
                let s = self.levels_of(cx, &v);
                if !s.is_empty() { let line = format!("unsorted `{}`", self.show(cx, &v)); self.log.push(line); }
                let r = self.fresh();
                for x in s { let x = self.plus(x, 1); self.le(x, r); }
                r
            }
        }
    }
    fn check(&mut self, cx: &mut Ctx, t: &Tm, ty: &Val) {
        match t {
            Tm::Lam(_, _, _, b) => match self.whnf(cx, ty) {
                Val::Pi(_, _, _, a, c, _) => {
                    let mut cx = cx.clone();
                    let x = cx.bind((*a).clone());
                    let r = apply_closure(&self.e.g, &c, x);
                    self.check(&mut cx, b, &r);
                }
                other => {
                    if !matches!(other, Val::Error) { let line = format!("lambda at `{}`", self.show(cx, &other)); self.log.push(line); }
                    let mut cx = cx.clone();
                    cx.bind(Val::Error);
                    self.check(&mut cx, b, &Val::Error);
                }
            },
            Tm::Let(_, _, a, v, b) => {
                self.sort_of(cx, a);
                let av = self.eval(cx, a);
                self.check(cx, v, &av);
                let vv = self.eval(cx, v);
                let mut cx = cx.clone();
                cx.define(av, vv);
                self.check(&mut cx, b, ty);
            }
            Tm::Case(s, c) => {
                let st = self.infer(cx, s);
                self.arms(cx, s, &st, c, |k, cx, b| k.check(cx, b, ty));
            }
            Tm::Meta(_) | Tm::Known(_) | Tm::Lit(_) => {}
            _ => {
                let it = self.infer(cx, t);
                if matches!(it, Val::Error) || matches!(ty, Val::Error) {
                    let o = if matches!(it, Val::Error) { ty.clone() } else { it.clone() };
                    let s = self.levels_of(cx, &o);
                    if !s.is_empty() { let line = format!("unknown against `{}` in {t:?}", self.show(cx, &o)); self.log.push(line); self.all_equal(s); }
                    return;
                }
                self.rel(cx, &it, ty, Rel::Le);
            }
        }
    }
    fn arms(&mut self, cx: &Ctx, s: &Tm, st: &Val, c: &Rc<CaseTm>, mut f: impl FnMut(&mut Self, &mut Ctx, &Tm)) {
        let st = self.whnf(cx, st);
        let sv = self.eval(cx, s);
        let sv = self.whnf(cx, &sv);
        let stm = matches!(sv, Val::Neutral(..)).then_some(sv);
        for (con, n, b) in &c.branches {
            let mut cx = cx.clone();
            let own = self.e.g.cons[con.0 as usize].ty;
            let (args, tc) = match &st { Val::TyCon(t, a) if self.origin_ty(*t) == own => (a.to_vec(), Some(*t)), _ => (vec![Val::Error; self.e.g.arity_ty(own)], None) };
            if tc.is_none() && !matches!(st, Val::Error) {
                let l = self.levels_of(&cx, &st);
                if !l.is_empty() || self.ty_relevant(own) { let line = format!("matched `{}` as {}", self.show(&cx, &st), self.e.g.tys[own.0 as usize].name); self.log.push(line); }
            }
            let (_, fs, _) = self.ty_params(tc.unwrap_or(own));
            let tag = self.e.g.cons[con.0 as usize].tag;
            let fs = &fs[tag];
            let mut env: Vec<Val> = args.clone();
            let skip = fs.len().saturating_sub(*n);
            for (k, ft) in fs.iter().enumerate() {
                let v = if k < skip { Val::Error } else { let fv = eval(&self.e.g, &Env::from(env.clone()), ft); cx.bind(fv) };
                env.push(v);
            }
            for (l, r) in self.con_teqs(*con, tc.unwrap_or(own)) {
                let en = Env::from(env.clone());
                let p = (eval(&self.e.g, &en, &l), eval(&self.e.g, &en, &r));
                cx.givens.push(p);
            }
            if let Some(q) = &stm { cx.known.push((q.clone(), Val::Con(*con, env.into()))); }
            f(self, &mut cx, b);
        }
        for (l, b) in &c.lits {
            let mut cx = cx.clone();
            if let Some(q) = &stm { cx.known.push((q.clone(), Val::Lit(l.clone()))); }
            f(self, &mut cx, b);
        }
        if let Some(b) = &c.default { f(self, &mut cx.clone(), b); }
    }
    fn con_teqs(&mut self, c: ConId, at: TyId) -> Vec<(Tm, Tm)> {
        let Some(qs) = self.e.con_teqs.get(&c) else { return Vec::new() };
        let qs: Vec<(Tm, Tm)> = qs.iter().map(|q| (q.lhs.clone(), q.rhs.clone())).collect();
        let k = self.ty_of.get(&at).map_or(0, |x| x.1);
        qs.iter().map(|(a, b)| (self.shift(a, k), self.shift(b, k))).collect()
    }
    fn small(&self, t: Option<TyId>) -> Val { t.map_or(Val::Error, |t| Val::TyCon(t, Rc::new([]))) }
    fn infer(&mut self, cx: &mut Ctx, t: &Tm) -> Val {
        match t {
            Tm::Var(i) => cx.tys[cx.l() - 1 - i].clone(),
            Tm::Def(d) if !self.anon.contains_key(d) => {
                if self.def_of.contains_key(d) || self.group_defs.contains(d) { return eval(&self.e.g, &Env::new(), &self.e.g.defs[d.0 as usize].ty.clone()) }
                let (ty, _) = self.stored_def(*d);
                let k = if self.def_relevant(*d) { 0 } else { self.fresh() };
                let ty = self.shift(&ty, k);
                eval(&self.e.g, &Env::new(), &ty)
            }
            Tm::Univ(u) => Val::Univ(if *u == OPEN_TYPE { *u } else { self.plus(*u, 1) }),
            Tm::Pi(_, _, _, a, b, _) => {
                let i = self.sort_of(cx, a);
                let av = self.eval(cx, a);
                let mut cx = cx.clone();
                cx.bind(av);
                let j = self.sort_of(&mut cx, b);
                let r = self.fresh();
                self.le(i, r);
                self.le(j, r);
                Val::Univ(r)
            }
            Tm::TyConApp(c, args) => {
                let (ps, _, s) = self.ty_params(*c);
                let mut env = Env::new();
                for (a, p) in args.iter().zip(&ps) {
                    let pt = eval(&self.e.g, &env, p);
                    self.arg(cx, &self.e.g.tys[c.0 as usize].name.to_string(), a, &pt);
                    env.push(self.eval(cx, a));
                }
                Val::Univ(s)
            }
            Tm::TyCon(c) => {
                let (ps, _, s) = self.ty_params(*c);
                if ps.is_empty() { return Val::Univ(s) }
                let order = self.e.g.ty_order(*c);
                let mut pos = vec![0; order.len()];
                for (j, k) in order.iter().enumerate() { pos[*k] = j; }
                let mut ty = Tm::Univ(s);
                for (j, &k) in order.iter().enumerate().rev() {
                    let p = rename_free(&ps[k], 0, &|i| j - 1 - pos[k - 1 - i]);
                    let ic = if self.e.g.is_ty_dict(*c, k) { Icit::Impl } else { Icit::Expl };
                    ty = Tm::Pi(Rc::from("a"), Mult::Zero, ic, Rc::new(p), Rc::new(ty), false);
                }
                eval(&self.e.g, &Env::new(), &ty)
            }
            Tm::Con(c) => { let ty = self.con_type(*c); eval(&self.e.g, &Env::new(), &ty) }
            Tm::ConApp(c, args) => {
                let ty = self.con_type(*c);
                let ty = eval(&self.e.g, &Env::new(), &ty);
                let h = self.e.g.cons[c.0 as usize].name.to_string();
                let args: Vec<Rc<Tm>> = args.iter().cloned().map(Rc::new).collect();
                self.apply(cx, &Tm::Con(*c), h, ty, &args.iter().collect::<Vec<_>>())
            }
            Tm::Def(_) | Tm::App(..) if matches!(t.head(), Tm::Def(d) if self.anon.contains_key(d)) => {
                let (h, args) = t.spine();
                let Tm::Def(d) = h else { unreachable!() };
                let mut body = self.e.g.defs[d.0 as usize].body.clone().unwrap();
                let mut c2 = cx.clone();
                // Each parameter is what it is given.
                let gave: Vec<(Val, Val)> = args.iter().map(|a| (self.infer(cx, a), self.eval(cx, a))).collect();
                let mut env = Env::new();
                for (t, v) in gave {
                    let Tm::Lam(_, _, _, b) = &body else { break };
                    body = (**b).clone();
                    c2.define(t, v.clone());
                    env.push(v);
                }
                // Over the parameters alone.
                let n = c2.l();
                let k = env.len();
                let at = |t: &Tm, under: usize| rename_free(t, under, &|i| { debug_assert!(i < k); i });
                let _ = n;
                let base = at(&body, 0);
                let s = self.sort_of(&mut c2, &base);
                let v = self.eval(&c2, &base);
                c2.bind(v);
                for p in self.anon[d].clone() { self.infer(&mut c2, &p); }
                Val::Univ(s)
            }
            Tm::Def(_) => unreachable!(),
            Tm::App(..) => {
                let (h, args) = t.spine();
                if let Tm::Lam(_, _, _, b) = h {
                    let at = self.infer(cx, args[0]);
                    let av = self.eval(cx, args[0]);
                    let mut c2 = cx.clone();
                    c2.define(at, av.clone());
                    let mut r = self.infer(&mut c2, b);
                    let env2 = push(&cx.env, av);
                    let _ = env2;
                    // The variable stands for its value.
                    let q = quote(&self.e.g, c2.l(), &r);
                    r = eval(&self.e.g, &c2.env, &q);
                    if args.len() == 1 { return r }
                    return self.apply(cx, h, "function".into(), r, &args[1..]);
                }
                let ty = self.infer(cx, h);
                let n = match h {
                    Tm::Def(d) => self.e.g.defs[d.0 as usize].name.to_string(),
                    Tm::Con(d) => self.e.g.cons[d.0 as usize].name.to_string(),
                    Tm::TyCon(d) => self.e.g.tys[d.0 as usize].name.to_string(),
                    Tm::Field(_, c, i, _) => self.e.g.cons[c.0 as usize].fields[*i].0.to_string(),
                    _ => "value".into(),
                };
                self.apply(cx, h, n, ty, &args)
            }
            Tm::Let(_, _, a, v, b) => {
                self.sort_of(cx, a);
                let av = self.eval(cx, a);
                self.check(cx, v, &av);
                let vv = self.eval(cx, v);
                let mut c2 = cx.clone();
                c2.define(av, vv);
                let r = self.infer(&mut c2, b);
                let q = quote(&self.e.g, c2.l(), &r);
                eval(&self.e.g, &c2.env, &q)
            }
            Tm::Field(x, c, i, _) => {
                let xt = self.infer(cx, x);
                let own = self.e.g.cons[c.0 as usize].ty;
                match self.whnf(cx, &xt) {
                    Val::TyCon(t, args) if self.origin_ty(t) == own => {
                        let (_, fs, _) = self.ty_params(t);
                        let tag = self.e.g.cons[c.0 as usize].tag;
                        let xv = self.eval(cx, x);
                        let mut env: Vec<Val> = args.to_vec();
                        for j in 0..*i { env.push(field(&self.e.g, xv.clone(), *c, j)); }
                        eval(&self.e.g, &Env::from(env), &fs[tag][*i])
                    }
                    o => { if !matches!(o, Val::Error) || self.ty_relevant(own) { let line = format!("field of `{}`", self.show(cx, &o)); self.log.push(line); } Val::Error }
                }
            }
            Tm::PrimApp(p, args, _) => {
                if let Prim::Forall(_) | Prim::SameValues = p {
                    for a in args { self.forall(cx, a); }
                    return self.small(self.e.g.well_known.bool_ty);
                }
                if let Prim::When = p {
                    for a in &args[..2] { self.infer(cx, a); }
                    // Its body, at the cowns' contents.
                    let ct = self.infer(cx, &args[1]);
                    let mut tys = Vec::new();
                    let ct = self.whnf(cx, &ct);
                    let parts = tuple_ty_parts(&self.e.g, &ct).unwrap_or_else(|| vec![ct]);
                    for p in parts { if let Val::TyCon(_, a) = self.whnf(cx, &p) { tys.push(a.first().cloned().unwrap_or(Val::Error)); } else { tys.push(Val::Error) } }
                    let mut b = &args[2];
                    let mut c2 = cx.clone();
                    for t in &tys { if let Tm::Lam(_, _, _, x) = b { c2.bind(t.clone()); b = x; } }
                    self.infer(&mut c2, b);
                    return Val::Error;
                }
                let tys: Vec<Val> = args.iter().map(|a| self.infer(cx, a)).collect();
                match p {
                    Prim::Eq | Prim::Ne => { if tys.len() == 2 && !matches!(tys[0], Val::Error) && !matches!(tys[1], Val::Error) { self.rel(cx, &tys[0], &tys[1], Rel::Eq); } self.small(self.e.g.well_known.bool_ty) }
                    Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge => self.small(self.e.g.well_known.bool_ty),
                    Prim::Par | Prim::Concat | Prim::Add | Prim::Sub | Prim::Mul | Prim::Div | Prim::Rem | Prim::Neg => tys.into_iter().next().unwrap_or(Val::Error),
                    _ => Val::Error,
                }
            }
            Tm::Case(s, c) => {
                let st = self.infer(cx, s);
                let l = cx.l();
                let mut found: Option<Val> = None;
                let mut all: Vec<(Ctx, Val)> = Vec::new();
                self.arms(cx, s, &st, c, |k, cx, b| { let t = k.infer(cx, b); all.push((cx.clone(), t)); });
                for (c2, t) in all {
                    if matches!(t, Val::Error) { continue }
                    let t = self.whnf(&c2, &t);
                    // Fields its type can't name, or a type of that arm alone.
                    let q = quote(&self.e.g, c2.l(), &t);
                    let mut fv = BTreeSet::new();
                    free_vars(&q, 0, &mut fv);
                    if fv.iter().any(|i| c2.l() - 1 - i >= l) { continue }
                    match (&found, &t) {
                        (None, Val::Univ(u)) => { let r = self.fresh(); self.le(*u, r); found = Some(Val::Univ(r)); }
                        (Some(Val::Univ(r)), Val::Univ(u)) => self.le(*u, *r),
                        (None, _) => found = Some(t),
                        (Some(f), _) => { let f = f.clone(); self.rel(&c2, &t, &f, Rel::Eq); }
                    }
                }
                found.unwrap_or(Val::Error)
            }
            Tm::Lam(_, _, _, b) => { let mut cx = cx.clone(); cx.bind(Val::Error); self.infer(&mut cx, b); Val::Error }
            Tm::Meta(_) | Tm::Lit(_) | Tm::Known(_) | Tm::Error | Tm::Shown(_) => Val::Error,
        }
    }
    fn forall(&mut self, cx: &mut Ctx, t: &Tm) {
        if let Tm::Pi(_, _, _, a, b, _) = t {
            self.sort_of(cx, a);
            let av = self.eval(cx, a);
            let mut cx = cx.clone();
            cx.bind(av);
            self.forall(&mut cx, b);
        } else { self.infer(cx, t); }
    }
    fn arg(&mut self, cx: &mut Ctx, h: &str, a: &Tm, ty: &Val) {
        let was = self.why;
        if self.e.levels_trace {
            let v = self.eval(cx, a);
            let line = format!("`{h}` is given `{}`", self.show(cx, &v));
            self.whys.push(line);
            self.why = self.whys.len() - 1;
        }
        self.check(cx, a, ty);
        self.why = was;
    }
    fn apply(&mut self, cx: &mut Ctx, h: &Tm, name: String, mut ty: Val, args: &[&Rc<Tm>]) -> Val {
        let mut vals = Vec::new();
        for a in args {
            let av = self.eval(cx, a);
            match self.whnf(cx, &ty) {
                Val::Pi(_, _, _, d, c, _) => {
                    self.arg(cx, &name, a, &d);
                    ty = apply_closure(&self.e.g, &c, av.clone());
                }
                o => {
                    if !matches!(o, Val::Error) { let line = format!("`{name}` applied at `{}`", self.show(cx, &o)); self.log.push(line); }
                    self.arg(cx, &name, a, &Val::Error);
                    ty = Val::Error;
                }
            }
            vals.push(av);
        }
        // Type equations wanted.
        let qs: Vec<(Tm, Tm)> = match h {
            Tm::Def(d) => {
                let (o, k) = self.def_of.get(d).copied().unwrap_or((*d, 0));
                let n = self.e.specs.get(&o).map_or(0, |s| s.n_binders);
                if vals.len() < n { Vec::new() } else {
                    let qs = match self.t().defs.get(&o) { Some(DefLv { teqs: Some(q), .. }) => q.clone(), _ => self.e.specs.get(&o).map(|s| s.teqs.iter().map(|q| (q.lhs.clone(), q.rhs.clone())).collect()).unwrap_or_default() };
                    vals.truncate(n);
                    qs.iter().map(|(a, b)| (self.shift(a, k), self.shift(b, k))).collect()
                }
            }
            Tm::Con(c) if vals.len() == self.e.g.arity_con(*c) => { let t = self.e.g.cons[c.0 as usize].ty; let _ = &ty; self.con_teqs(*c, t) }
            _ => Vec::new(),
        };
        for (a, b) in qs {
            let en = Env::from(vals.clone());
            // Over the binders, and the result for a function.
            let mut en2 = en.clone();
            en2.push(Val::Error);
            let over = max_var(&a).max(max_var(&b)).map_or(0, |m| m + 1);
            if over > en2.len() { continue }
            let en = if over > en.len() { en2 } else { en };
            let (x, y) = (eval(&self.e.g, &en, &a), eval(&self.e.g, &en, &b));
            self.rel(cx, &x, &y, Rel::Eq);
        }
        ty
    }
    fn con_type(&mut self, c: ConId) -> Tm {
        let own = self.e.g.cons[c.0 as usize].ty;
        let t = if self.group_tys.contains_key(&own) { own } else { let k = self.fresh(); self.copy_ty(own, k) };
        let (ps, fs, _) = self.ty_params(t);
        let ci = &self.e.g.cons[c.0 as usize];
        let (np, nf) = (ps.len(), fs[ci.tag].len());
        let mut ty = Tm::TyConApp(t, (0..np).map(|i| Tm::Var(np + nf - 1 - i)).collect());
        for (f, i) in fs[ci.tag].iter().zip(&ci.fields).rev() { ty = Tm::Pi(i.0.clone(), i.1, i.2, Rc::new(f.clone()), Rc::new(ty), false); }
        for p in ps.iter().rev() { ty = Tm::Pi(Rc::from("p"), Mult::Zero, Icit::Impl, Rc::new(p.clone()), Rc::new(ty), false); }
        ty
    }

    fn solve(&self) -> Result<Vec<u32>, Vec<usize>> {
        let n = self.nvars as usize + 1;
        let mut val = vec![0i64; n];
        let mut by = vec![usize::MAX; n];
        for round in 0..=n + 1 {
            let mut hot = None;
            for (i, c) in self.cons.iter().enumerate() {
                let need = val[c.a.0 as usize] + c.a.1 as i64 - c.b.1 as i64;
                let b = c.b.0 as usize;
                if need > val[b] { val[b] = need; by[b] = i; hot = Some(b); }
                if b == 0 && val[0] > 0 { return Err(vec![i]) }
            }
            let Some(h) = hot else { return Ok(val.iter().map(|x| *x as u32).collect()) };
            if round > n {
                let mut x = h;
                for _ in 0..n { x = self.cons[by[x]].a.0 as usize; }
                let (s, mut out) = (x, Vec::new());
                loop { let c = by[x]; out.push(c); x = self.cons[c].a.0 as usize; if x == s { break } }
                return Err(out);
            }
        }
        unreachable!()
    }
    fn store(&self, t: &Tm, v: &[u32]) -> Tm {
        let num = |id: u32| { let (x, c) = self.lv[id as usize]; v[x as usize] + c };
        match t {
            Tm::Univ(u) if *u != OPEN_TYPE => Tm::Univ(num(*u)),
            Tm::TyCon(c) => match self.ty_of.get(c) { Some((o, k)) => at_level(Tm::TyCon(*o), num(*k)), None => t.clone() },
            Tm::TyConApp(c, a) => {
                let a: Vec<Tm> = a.iter().map(|x| self.store(x, v)).collect();
                match self.ty_of.get(c) { Some((o, k)) => {
                    // The shift is the type's, not its arguments'.
                    let n = num(*k);
                    if n == 0 { Tm::TyConApp(*o, a) } else { Tm::Let(Rc::from(MARK_HEAD), Mult::Zero, Rc::new(Tm::Univ(n)), Rc::new(Tm::TyConApp(*o, a)), Rc::new(Tm::Var(0))) }
                } None => Tm::TyConApp(*c, a) }
            }
            Tm::Def(d) if self.anon.contains_key(d) => self.store(self.e.g.defs[d.0 as usize].body.as_ref().unwrap(), v),
            Tm::Def(d) => match self.def_of.get(d) { Some((o, k)) => at_level(Tm::Def(*o), num(*k)), None => t.clone() },
            _ => t.map_sub(|x, _| self.store(x, v)),
        }
    }
}


/// What a declaration's levels are of: types and definitions in dependency
/// order, a group at a time.
pub fn check_module(e: &mut Elab, module: &str) {
    let Ok(mode) = std::env::var("CHECKERS_LEVELS2") else { return };
    let started = std::time::Instant::now();
    e.levels_trace = mode != "quiet";
    let keep = e.g.keeping.replace(false);
    let fuel = e.g.fuel.replace(DEFAULT_FUEL);
    let open = e.g.open_module.replace(Some(module.into()));
    let (mut nodes, mut index): (Vec<Result<TyId, DefId>>, HashMap<Result<TyId, DefId>, usize>) = Default::default();
    for (i, t) in e.g.tys.iter().enumerate() { if &*t.module == module && !e.levels.tys.contains_key(&TyId(i as u32)) { nodes.push(Ok(TyId(i as u32))); } }
    for (i, t) in e.g.defs.iter().enumerate() { if &*t.module == module && !e.levels.defs.contains_key(&DefId(i as u32)) { nodes.push(Err(DefId(i as u32))); } }
    for (i, n) in nodes.iter().enumerate() { index.insert(*n, i); }
    // Bodies zonked once.
    let bodies: HashMap<DefId, Option<Tm>> = nodes.iter().filter_map(|n| n.err()).map(|d| (d, e.g.defs[d.0 as usize].body.as_ref().map(|b| zonk_metas(&e.g, 0, b)))).collect();
    fn refs(t: &Tm, g: &Globals, out: &mut Vec<Result<TyId, DefId>>) {
        match t { Tm::TyCon(c) | Tm::TyConApp(c, _) => out.push(Ok(*c)), Tm::Def(d) => out.push(Err(*d)), Tm::Con(c) | Tm::ConApp(c, _) | Tm::Field(_, c, _, _) => out.push(Ok(g.cons[c.0 as usize].ty)), _ => {} }
        if let Tm::Case(_, c) = t { for b in &c.branches { out.push(Ok(g.cons[b.0 .0 as usize].ty)); } }
        t.each_sub(|x, _| refs(x, g, out));
    }
    let zonked: Vec<(DefId, Tm)> = bodies.keys().map(|d| (*d, zonk_metas(&e.g, 0, &e.g.defs[d.0 as usize].ty))).collect();
    for (d, t) in zonked { e.g.defs[d.0 as usize].ty = t; }
    let edges: Vec<Vec<usize>> = nodes.iter().map(|n| {
        let mut out = Vec::new();
        match n {
            Ok(t) => {
                let ti = &e.g.tys[t.0 as usize];
                for p in &ti.params { refs(&p.1, &e.g, &mut out); }
                for c in &ti.ctors { for f in &e.g.cons[c.0 as usize].fields { refs(&f.3, &e.g, &mut out); } for q in e.con_teqs.get(c).into_iter().flatten() { refs(&q.lhs, &e.g, &mut out); refs(&q.rhs, &e.g, &mut out); } }
            }
            Err(d) => {
                refs(&e.g.defs[d.0 as usize].ty, &e.g, &mut out);
                if let Some(Some(b)) = bodies.get(d) { refs(b, &e.g, &mut out); }
                for q in e.specs.get(d).map(|s| &s.teqs).into_iter().flatten() { refs(&q.lhs, &e.g, &mut out); refs(&q.rhs, &e.g, &mut out); }
            }
        }
        let mut v: Vec<usize> = out.iter().filter_map(|r| index.get(r).copied()).collect();
        v.sort_unstable();
        v.dedup();
        v
    }).collect();
    let groups = super::order::sccs(&edges);
    let (mut ok, mut slow) = (0, 0);
    for group in groups {
        let g: Vec<_> = group.iter().map(|i| nodes[*i]).collect();
        group_levels(e, &g, &bodies, &mode, module);
        ok += 1;
        let _ = &mut slow;
    }
    let proofs = PROOFS.with(|p| std::mem::take(&mut *p.borrow_mut()));
    for (d, tele, t) in proofs { proof_levels(e, d, &tele, &t, module); }
    e.g.keeping.set(keep);
    e.g.fuel.set(fuel);
    e.g.open_module.replace(open);
    if mode == "time" { eprintln!("levels {module}: {ok} groups, {} quick, {:.1} ms", QUICK.with(|q| q.replace(0)), started.elapsed().as_secs_f64() * 1000.0); }
}

fn kernel(e: &mut Elab) -> K<'_> {
    K { e, lv: vec![(0, 0)], ids: HashMap::from([((0, 0), 0)]), nvars: 0, cons: vec![], whys: vec!["?".into()], why: 0, ty_copy: Default::default(), ty_of: Default::default(), def_copy: Default::default(), def_of: Default::default(), group_tys: Default::default(), group_defs: Default::default(), group_relevant: false, anon: Default::default(), log: vec![] }
}

fn report(k: &K, name: &str, r: &Result<Vec<u32>, Vec<usize>>) {
    let mut seen = HashSet::new();
    for l in &k.log { if seen.insert(l) { eprintln!("LV-LOG {name}: {l}"); } }
    if let Err(c) = r {
        eprintln!("LV-REFUSED {name}");
        for i in c { let c = &k.cons[*i]; eprintln!("    {:?} <= {:?} because {}", c.a, c.b, k.whys[c.why]); }
    }
}

fn proof_levels(e: &mut Elab, d: DefId, tele: &Tele, t: &Tm, module: &str) {
    if !large(e, t) && tele.iter().all(|x| !large_arg(e, &x.1) && x.2.as_ref().is_none_or(|v| !large(e, v))) { return }
    if has_error(t) || tele.iter().any(|x| has_error(&x.1) || x.2.as_ref().is_some_and(has_error)) { return }
    let (nt, nd) = (e.g.tys.len(), e.g.defs.len());
    let name = format!("{module}.{} (proof)", e.g.defs[d.0 as usize].name);
    let zonked: Tele = tele.iter().enumerate().map(|(l, (n, ty, v))| (n.clone(), zonk_metas(&e.g, l, ty), v.as_ref().map(|v| zonk_metas(&e.g, l, v)))).collect();
    let tele = &zonked;
    let t = &zonk_metas(&e.g, tele.len(), t);
    let mut k = kernel(e);
    let mut cx = Ctx::default();
    for (_, ty, v) in tele {
        let ty = k.annot(ty);
        k.sort_of(&mut cx, &ty);
        let tv = k.eval(&cx, &ty);
        match v {
            None => { cx.bind(tv); }
            Some(v) => { let v = k.annot(v); k.check(&mut cx, &v, &tv); let vv = k.eval(&cx, &v); cx.define(tv, vv); }
        }
    }
    let t = k.annot(t);
    k.infer(&mut cx, &t);
    let r = k.solve();
    report(&k, &name, &r);
    e.g.tys.truncate(nt);
    e.g.defs.truncate(nd);
}

thread_local! { static QUICK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }
/// `Type`, or a declaration whose levels aren't all lowest or not fixed.
fn large(e: &Elab, t: &Tm) -> bool {
    match t {
        Tm::Univ(_) => true,
        Tm::TyCon(c) | Tm::TyConApp(c, _) if e.levels.tys.get(c).is_some_and(|x| x.relevant || x.solved.is_some()) => true,
        Tm::Con(c) | Tm::ConApp(c, _) if e.levels.tys.get(&e.g.cons[c.0 as usize].ty).is_some_and(|x| x.relevant || x.solved.is_some()) => true,
        Tm::Def(d) if e.levels.defs.get(d).is_some_and(|x| x.relevant || x.solved.is_some() || x.teqs.is_some()) => true,
        _ => t.any_sub(|x, _| large(e, x)),
    }
}
/// A signature in which something is given such a type.
fn large_arg(e: &Elab, t: &Tm) -> bool {
    match t { Tm::Univ(_) => false, Tm::Pi(_, _, _, a, b, _) => large_arg(e, a) || large_arg(e, b), _ => large(e, t) }
}
/// How many levels of its own a term would have, each use's included.
fn count(e: &Elab, t: &Tm) -> f64 {
    let mut n = match t {
        Tm::Univ(_) => 1.0,
        Tm::TyCon(c) | Tm::TyConApp(c, _) => e.levels.tys.get(c).map_or(0.0, |x| if x.relevant { x.vars } else { 0.0 }),
        Tm::Def(d) => e.levels.defs.get(d).map_or(0.0, |x| if x.relevant { x.vars } else { 0.0 }),
        _ => 0.0,
    };
    t.each_sub(|x, _| n += count(e, x));
    n
}
fn mentions(e: &Elab, t: &Tm) -> bool {
    match t {
        Tm::Univ(_) => true,
        Tm::TyCon(c) | Tm::TyConApp(c, _) if e.levels.tys.get(c).is_some_and(|x| x.relevant) => true,
        Tm::Def(d) if e.levels.defs.get(d).is_some_and(|x| x.relevant) => true,
        _ => t.any_sub(|x, _| mentions(e, x)),
    }
}

/// Whether raising the levels in a type makes it larger, or smaller.
fn variance(e: &Elab, own: &[TyId], t: &Tm, pos: bool, co: &mut bool, contra: &mut bool) {
    let mut hit = |p: bool| if p { *co = true } else { *contra = true };
    match t {
        Tm::Univ(_) => hit(pos),
        Tm::Pi(_, _, _, a, b, _) => { variance(e, own, a, !pos, co, contra); variance(e, own, b, pos, co, contra); }
        Tm::TyCon(c) | Tm::TyConApp(c, _) => {
            if let Some(i) = e.levels.tys.get(c).filter(|_| !own.contains(c)) { if i.co { hit(pos) } if i.contra { hit(!pos) } }
            if let Tm::TyConApp(_, args) = t {
                let ti = &e.g.tys[c.0 as usize];
                for (i, a) in args.iter().enumerate() {
                    let get = |v: &Vec<bool>| v.get(i).copied().unwrap_or(false);
                    if get(&ti.fixed) { if mentions(e, a) { *co = true; *contra = true; } }
                    else if get(&ti.positive) { variance(e, own, a, pos, co, contra) }
                    else if get(&ti.negative) { variance(e, own, a, !pos, co, contra) }
                    else if mentions(e, a) { *co = true; *contra = true; }
                }
            }
        }
        _ if mentions(e, t) => { *co = true; *contra = true; }
        _ => {}
    }
}

fn group_levels(e: &mut Elab, group: &[Result<TyId, DefId>], bodies: &HashMap<DefId, Option<Tm>>, _mode: &str, module: &str) {
    // Relevance: contents that mention levels.
    let mut relevant = false;
    let mut bad = false;
    for n in group {
        match n {
            Ok(t) => for c in &e.g.tys[t.0 as usize].ctors { for f in &e.g.cons[c.0 as usize].fields { relevant |= mentions(e, &f.3); bad |= has_error(&f.3); } },
            Err(d) => { let b = bodies[d].as_ref(); relevant |= b.is_some_and(|b| mentions(e, b)); bad |= b.is_some_and(has_error) || has_error(&e.g.defs[d.0 as usize].ty); }
        }
    }
    let first = match group[0] { Ok(t) => e.g.tys[t.0 as usize].name.clone(), Err(d) => e.g.defs[d.0 as usize].name.clone() };
    let name = format!("{module}.{first}");
    let mut vars = 0f64;
    for n in group {
        match n {
            Ok(t) => { for p in &e.g.tys[t.0 as usize].params { vars += count(e, &p.1); } for c in &e.g.tys[t.0 as usize].ctors { for f in &e.g.cons[c.0 as usize].fields { vars += count(e, &f.3); } } }
            Err(d) => { vars += count(e, &e.g.defs[d.0 as usize].ty); if relevant { vars += bodies[d].as_ref().map_or(0.0, |b| count(e, b)); } }
        }
    }
    for n in group {
        match n {
            Ok(t) => { e.levels.tys.insert(*t, TyLv { vars, relevant, ..Default::default() }); }
            Err(d) => { e.levels.defs.insert(*d, DefLv { vars, relevant, ..Default::default() }); }
        }
    }
    if std::env::var_os("CHECKERS_LEVELS_VARS").is_some() { eprintln!("VARS {vars} {name}"); }
    if bad { return }
    if let Err(d) = group[0] { if is_anon_alias(&e.g, d) { if relevant { e.levels.defs.get_mut(&d).unwrap().content = BTreeSet::from([0]); } return } }
    // Nothing is given a type that isn't of the lowest level: all are.
    let quick = !relevant && group.iter().all(|n| match n {
        Ok(t) => e.g.tys[t.0 as usize].params.iter().all(|p| !large_arg(e, &p.1)),
        Err(d) => !large_arg(e, &e.g.defs[d.0 as usize].ty) && bodies[d].as_ref().is_none_or(|b| !large(e, b))
            && e.specs.get(d).is_none_or(|s| s.preds.iter().all(|p| !large(e, &p.tm)) && s.teqs.iter().all(|q| !large(e, &q.lhs) && !large(e, &q.rhs))),
    });
    if quick { QUICK.with(|q| q.set(q.get() + 1)); return }
    let (nt, nd) = (e.g.tys.len(), e.g.defs.len());
    let saved: Vec<(DefId, Tm, Option<Tm>)> = group.iter().filter_map(|n| n.err()).map(|d| { let i = &e.g.defs[d.0 as usize]; (d, i.ty.clone(), i.body.clone()) }).collect();
    let mut k = kernel(e);
    k.group_relevant = relevant;
    k.group_defs = group.iter().filter_map(|n| n.err()).collect();
    for n in group { if let Ok(t) = n { let s = k.fresh(); k.group_tys.insert(*t, (vec![], vec![], s)); } }
    let mut teqs: HashMap<DefId, Vec<(Tm, Tm)>> = HashMap::new();
    for n in group {
        match n {
            Ok(t) => {
                let ps: Vec<Tm> = k.e.g.tys[t.0 as usize].params.iter().map(|p| p.1.clone()).collect();
                let fs: Vec<Vec<Tm>> = k.e.g.tys[t.0 as usize].ctors.iter().map(|c| k.e.g.cons[c.0 as usize].fields.iter().map(|f| f.3.clone()).collect()).collect();
                let ps = ps.iter().map(|p| k.annot(p)).collect();
                let fs = fs.iter().map(|f| f.iter().map(|p| k.annot(p)).collect()).collect();
                let s = k.group_tys[t].2;
                k.group_tys.insert(*t, (ps, fs, s));
            }
            Err(d) => {
                let ty = k.e.g.defs[d.0 as usize].ty.clone();
                let ty = k.annot(&ty);
                let body = bodies[d].as_ref().map(|b| k.annot(b));
                let i = &mut k.e.g.defs[d.0 as usize];
                i.ty = ty;
                i.body = body;
                let qs: Vec<(Tm, Tm)> = k.e.specs.get(d).map(|s| s.teqs.iter().map(|q| (q.lhs.clone(), q.rhs.clone())).collect()).unwrap_or_default();
                let qs: Vec<(Tm, Tm)> = qs.iter().map(|(a, b)| (k.annot(a), k.annot(b))).collect();
                teqs.insert(*d, qs);
            }
        }
    }
    for n in group {
        match n {
            Ok(t) => {
                let (ps, fs, s) = k.group_tys[t].clone();
                let mut cx = Ctx::default();
                for p in &ps { k.sort_of(&mut cx, p); let v = k.eval(&cx, p); cx.bind(v); }
                for f in &fs {
                    let mut cx = cx.clone();
                    for p in f { let l = k.sort_of(&mut cx, p); k.le(l, s); let v = k.eval(&cx, p); cx.bind(v); }
                }
            }
            Err(d) => {
                let (ty, body) = { let i = &k.e.g.defs[d.0 as usize]; (i.ty.clone(), i.body.clone()) };
                let mut cx = Ctx::default();
                k.sort_of(&mut cx, &ty);
                if let Some(b) = body {
                    let tv = k.eval(&cx, &ty);
                    k.check(&mut cx, &b, &tv);
                }
                // Its conditions, over its binders and result.
                if let Some(s) = k.e.specs.get(d) {
                    let ps: Vec<Tm> = s.preds.iter().map(|p| p.tm.clone()).collect();
                    let n = s.n_binders;
                    let mut cx = Ctx::default();
                    let mut t = k.eval(&cx, &ty);
                    for _ in 0..n { if let Val::Pi(_, _, _, a, c, _) = k.whnf(&cx, &t) { let x = cx.bind((*a).clone()); t = apply_closure(&k.e.g, &c, x); } }
                    if cx.l() == n {
                        cx.bind(t);
                        for p in ps { if !has_error(&p) && max_var(&p).is_none_or(|m| m <= n) { let p = zonk_metas(&k.e.g, cx.l(), &p); let p = k.annot(&p); k.infer(&mut cx, &p); } }
                    }
                }
            }
        }
    }
    let r = k.solve();
    report(&k, &name, &r);
    let v = r.unwrap_or_else(|_| vec![0; k.nvars as usize + 1]);
    let mut out_tys = Vec::new();
    let mut out_defs = Vec::new();
    for n in group {
        match n {
            Ok(t) => {
                let (ps, fs, s) = &k.group_tys[t];
                let (x, c) = k.lv[*s as usize];
                out_tys.push((*t, v[x as usize] + c, ps.iter().map(|p| k.store(p, &v)).collect::<Vec<_>>(), fs.iter().map(|f| f.iter().map(|p| k.store(p, &v)).collect::<Vec<_>>()).collect::<Vec<_>>()));
            }
            Err(d) => {
                let i = &k.e.g.defs[d.0 as usize];
                out_defs.push((*d, k.store(&i.ty, &v), i.body.as_ref().map(|b| k.store(b, &v)), teqs[d].iter().map(|(a, b)| (k.store(a, &v), k.store(b, &v))).collect::<Vec<_>>()));
            }
        }
    }
    e.g.tys.truncate(nt);
    e.g.defs.truncate(nd);
    for (d, ty, b) in saved { let i = &mut e.g.defs[d.0 as usize]; i.ty = ty; i.body = b; }
    fn nonzero(t: &Tm) -> bool { matches!(t, Tm::Univ(n) if *n != 0 && *n != OPEN_TYPE) || marked(t).is_some() || marked_head(t).is_some() || t.any_sub(|x, _| nonzero(x)) }
    fn content(e: &Elab, t: &Tm, k: u32, out: &mut BTreeSet<u32>) {
        if let Some((n, x)) = marked(t) { return content(e, x, k + n, out) }
        if let Some((n, c, v)) = marked_head(t) { out.extend(e.levels.tys.get(&c).into_iter().flat_map(|x| x.content.iter().map(|m| m + n + k))); for x in v { content(e, x, k, out); } return }
        match t {
            Tm::Univ(n) => { out.insert(k + n); }
            Tm::TyCon(c) | Tm::TyConApp(c, _) => out.extend(e.levels.tys.get(c).into_iter().flat_map(|x| x.content.iter().map(|n| n + k))),
            Tm::Def(d) => out.extend(e.levels.defs.get(d).filter(|x| x.relevant).into_iter().flat_map(|x| x.content.iter().map(|n| n + k))),
            _ => {}
        }
        t.each_sub(|x, _| content(e, x, k, out));
    }
    let own: Vec<TyId> = group.iter().filter_map(|n| n.ok()).collect();
    let mut all = BTreeSet::new();
    if relevant {
        for (_, _, _, fs) in &out_tys { for f in fs.iter().flatten() { content(e, f, 0, &mut all); } }
        for (_, _, b, _) in &out_defs { if let Some(b) = b { content(e, b, 0, &mut all); } }
    }
    let (mut co, mut contra) = (false, false);
    for (_, _, _, fs) in &out_tys { for f in fs.iter().flatten() { variance(e, &own, f, true, &mut co, &mut contra); } }
    for (t, sort, ps, fs) in out_tys {
        let nz = ps.iter().any(nonzero) || fs.iter().flatten().any(nonzero);
        if sort > 0 || nz { if e.levels_trace { eprintln!("LV-TYPE {module}.{} : Type {sort}{}{}", e.g.tys[t.0 as usize].name, if nz { " raised" } else { "" }, if relevant { "" } else { " irrelevant" }); } }
        e.levels.tys.insert(t, TyLv { vars, sort, relevant, content: all.clone(), solved: nz.then_some((ps, fs)), co, contra });
    }
    for (d, ty, b, q) in out_defs {
        let nz = nonzero(&ty) || b.as_ref().is_some_and(nonzero);
        if nz && e.levels_trace { eprintln!("LV-DEF {module}.{} raised", e.g.defs[d.0 as usize].name); }
        let qz = q.iter().any(|(a, b)| nonzero(a) || nonzero(b));
        e.levels.defs.insert(d, DefLv { vars, relevant, content: all.clone(), solved: nz.then_some((ty, b)), teqs: qz.then_some(q) });
    }
}

pub fn note_proof(e: &Elab, d: DefId, cx: &super::Cx, t: Tm) {
    if std::env::var_os("CHECKERS_LEVELS2").is_none() { return }
    let g = &e.g;
    let tele: Tele = (0..cx.lvl()).map(|l| {
        let x = &cx.locals[l];
        let ty = zonk_metas(g, l, &quote(g, l, &x.ty));
        let v = (!x.bound).then(|| match &x.def { Some(d) => zonk_metas(g, l, d), None => zonk_metas(g, l, &quote(g, l, &cx.env[l])) });
        (x.name.clone(), ty, v)
    }).collect();
    PROOFS.with(|p| p.borrow_mut().push((d, tele, t)));
}
