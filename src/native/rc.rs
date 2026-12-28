//! Reference counting, Perceus style (#567; Reinking et al., PLDI 2021).
//!
//! Every variable a function binds is owned: each path through the code
//! consumes it exactly once. Where several parts of an expression use a
//! variable, the last one to run owns it and the earlier ones borrow it
//! (the owner keeps it alive); a borrowed variable is duplicated only where
//! it is kept (returned, stored, passed to a call). Where a branch doesn't
//! use an owned variable, the branch drops it first. Operations that borrow
//! (`Borrow`) drop what they were the last use of right after, but for the
//! value `SetField` stores, whose reference the field takes; the variable
//! bound to that cell is borrowed, the field holding it (`f.dps` fills it,
//! its count staying one). A `match` duplicates the fields its arm uses
//! and drops the value matched on if the arm doesn't use it; when the arm
//! also builds a constructor of the same size, the drop becomes `DropReuse`:
//! if that was the only reference, its memory is built into directly.
//! Where several parts use an owned variable only through its fields, it
//! is taken apart before them (`Rc::unpack`), so that each part owns its
//! fields and an update of one in place doesn't copy it.
//!
//! A definition's function borrows the parameters it only reads and passes
//! on to parameters that are borrowed in turn (`infer_borrowed`, as Lean 4
//! infers them): it neither duplicates nor drops them, and its callers keep
//! the arguments alive over the call, dropping them after it if the call
//! was their last use. A loop passing a value on unchanged then counts it
//! once, not at each step. A closure's code takes every argument owned, and
//! a closure's call in tail position is a tail call of its code (§14), so a
//! function made a closure of borrows nothing. One compiled before code
//! that makes a closure of it (compile-time evaluation adds code as it
//! goes) is entered through code that calls it and then drops those
//! arguments (`owned_entry`).

use super::lower::*;
use std::collections::{BTreeSet, HashMap, HashSet};

pub struct Rc<'p> {
    pub next: u32,
    /// Fields per constructor (to match reuse sizes).
    pub fields_of: &'p dyn Fn(u32) -> usize,
    /// Functions' borrowed parameters (`infer_borrowed`).
    pub borrowed: &'p HashMap<u32, Vec<bool>>,
    /// How many words each function returns.
    pub rets: &'p dyn Fn(u32) -> usize,
}

type Set = BTreeSet<V>;

thread_local! {
    static STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// One step of this pass's work: a node of code visited, by any of its
/// walks (`CHECKERS_RC_STEPS`, so a test can see work grow faster than the
/// code without timing it).
fn step() {
    STEPS.with(|s| s.set(s.get() + 1));
}

/// The steps taken on this thread so far.
pub fn steps() -> u64 {
    STEPS.with(|s| s.get())
}

/// The free variables of an expression and of each part `Rc::node` visits,
/// computed once, bottom-up: asking each node for its subtree's free
/// variables would walk a deeply nested expression once per level.
struct Fv {
    vars: Set,
    /// The free variables used other than through one of their fields
    /// (`Borrow { op: Field(i) | Proj(i), args: [Var x] }`): a variable in
    /// `vars` but not here is only taken apart (`Rc::unpack`).
    whole: Set,
    /// `Let`: the value and the body (the bound variable still free);
    /// `Call`, `Tuple`, `Par`: the arguments; `Apply`: the function, then
    /// the arguments; `Con`: the fields, then the reused cell; `Case`: the
    /// arms' bodies (their fields still free), the literal arms' bodies,
    /// the default. Other nodes have none.
    parts: Vec<Fv>,
    /// How many constructors a matched value's memory could still be reused
    /// for (`Rc::place_reuse`) are in the parts, by their number of fields.
    cells: Vec<(usize, u32)>,
}

impl Fv {
    fn leaf(vars: Set) -> Fv {
        Fv { whole: vars.clone(), vars, parts: Vec::new(), cells: Vec::new() }
    }

    /// Parts whose free variables are all free in the whole.
    fn of_parts(parts: Vec<Fv>) -> Fv {
        let (mut vars, mut whole) = (Set::new(), Set::new());
        for p in &parts {
            vars.extend(p.vars.iter().copied());
            whole.extend(p.whole.iter().copied());
        }
        let cells = Fv::cells_of(&parts);
        Fv { vars, whole, parts, cells }
    }

    /// Two parts, the second binding `bound`.
    fn binding(a: Fv, b: Fv, bound: &[V]) -> Fv {
        let mut vars = a.vars.clone();
        vars.extend(b.vars.iter().filter(|v| !bound.contains(v)).copied());
        let mut whole = a.whole.clone();
        whole.extend(b.whole.iter().filter(|v| !bound.contains(v)).copied());
        let parts = vec![a, b];
        let cells = Fv::cells_of(&parts);
        Fv { vars, whole, parts, cells }
    }

    fn cells_of(parts: &[Fv]) -> Vec<(usize, u32)> {
        let mut cells = Vec::new();
        for (n, k) in parts.iter().flat_map(|p| &p.cells) {
            Fv::add_cells(&mut cells, *n, *k);
        }
        cells
    }

    fn add_cells(cells: &mut Vec<(usize, u32)>, n: usize, k: u32) {
        match cells.iter_mut().find(|(m, _)| *m == n) {
            Some((_, c)) => *c += k,
            None => cells.push((n, k)),
        }
    }

    fn cells(&self, n: usize) -> u32 {
        self.cells.iter().find(|(m, _)| *m == n).map_or(0, |(_, k)| *k)
    }

    fn of(e: &E, fields_of: &dyn Fn(u32) -> usize) -> Fv {
        step();
        let of = |e: &E| Fv::of(e, fields_of);
        match e {
            E::Var(v) => Fv::leaf(Set::from([*v])),
            E::Let(x, a, b) => Fv::binding(of(a), of(b), &[*x]),
            E::Call { args, .. } | E::Tuple(args) | E::Par(args) | E::Multi(args) => Fv::of_parts(args.iter().map(of).collect()),
            E::LetMulti(xs, a, b) => Fv::binding(of(a), of(b), xs),
            E::Apply { f, args, .. } => Fv::of_parts(std::iter::once(&**f).chain(args).map(of).collect()),
            E::Con { con, fields, reuse } => {
                let mut parts: Vec<Fv> = fields.iter().map(of).collect();
                if let Some(r) = reuse {
                    parts.push(Fv::leaf(Set::from([*r])));
                }
                let mut f = Fv::of_parts(parts);
                if reuse.is_none() && fields_of(*con) == fields.len() {
                    Fv::add_cells(&mut f.cells, fields.len(), 1);
                }
                f
            }
            E::Case { scrut, arms, lits, default } => {
                let mut vars = Set::from([*scrut]);
                let mut whole = Set::from([*scrut]);
                let mut parts = Vec::new();
                for a in arms {
                    let p = of(&a.body);
                    let bound: Set = a.fields.iter().flatten().copied().collect();
                    vars.extend(p.vars.difference(&bound).copied());
                    whole.extend(p.whole.difference(&bound).copied());
                    parts.push(p);
                }
                for b in lits.iter().map(|(_, b)| b).chain(default.as_deref()) {
                    let p = of(b);
                    vars.extend(p.vars.iter().copied());
                    whole.extend(p.whole.iter().copied());
                    parts.push(p);
                }
                let cells = Fv::cells_of(&parts);
                Fv { vars, whole, parts, cells }
            }
            E::At(_, b) => Fv::of_parts(vec![of(b)]),
            E::Borrow { op: BOp::Field(_) | BOp::Proj(_), args, .. } if matches!(args.as_slice(), [E::Var(_)]) => {
                let mut f = Fv::leaf(free_vars(e));
                f.whole.clear();
                f
            }
            // No parts are visited: atomic arguments, or code the pass made.
            _ => Fv::leaf(free_vars(e)),
        }
    }
}

/// Which field a projection takes: `(true, i)` for `Field(i)`, `(false, i)`
/// for `Proj(i)`.
type Part = (bool, usize);

impl Rc<'_> {
    /// Code for `e` that consumes exactly the variables in `own`; `fv` is
    /// `Fv::of(&e)`.
    fn rc(&mut self, e: E, fv: Fv, own: Set) -> E {
        step();
        let dead: Vec<V> = own.difference(&fv.vars).copied().collect();
        let own: Set = own.intersection(&fv.vars).copied().collect();
        let body = self.unpack(e, fv, own);
        dead.into_iter().rev().fold(body, |acc, x| E::Drop(x, Box::new(acc)))
    }

    /// `node`, but an owned variable that several parts of `e` only take
    /// apart (`Field`, `Proj`) is taken apart first, once for each field
    /// they use, and dropped: the parts then own those fields. Were it kept
    /// until its last part, a field would have one more reference in the
    /// parts before, and an update of it in place (`array.set`, a cell
    /// reused) would copy it.
    fn unpack(&mut self, mut e: E, mut fv: Fv, mut own: Set) -> E {
        let splits = matches!(e, E::Let(..) | E::LetMulti(..) | E::Call { .. } | E::Apply { .. } | E::Con { .. } | E::Tuple(_) | E::Par(_) | E::Multi(_));
        let xs: Vec<V> = if splits {
            own.iter().filter(|x| !fv.whole.contains(x) && fv.parts.iter().filter(|p| p.vars.contains(x)).count() > 1).copied().collect()
        } else {
            Vec::new()
        };
        let mut taken = Vec::new();
        for x in xs {
            let mut got = Vec::new();
            self.take_apart(&mut e, &mut fv, x, &mut got);
            own.remove(&x);
            own.extend(got.iter().map(|(_, v)| *v));
            taken.push((x, got));
        }
        let mut out = self.node(e, fv.parts, own);
        for (x, got) in taken.into_iter().rev() {
            let n = got.len();
            for (k, ((field, i), v)) in got.into_iter().enumerate().rev() {
                let op = if field { BOp::Field(i) } else { BOp::Proj(i) };
                // The last field taken drops the value.
                let drops = if k + 1 == n { vec![x] } else { Vec::new() };
                out = E::Let(v, Box::new(E::Borrow { op, args: vec![E::Var(x)], drops }), Box::new(out));
            }
        }
        out
    }

    /// `e` (whose free variables are `fv`) with each field of `x` it takes
    /// a variable of `got`, new for each field.
    fn take_apart(&mut self, e: &mut E, fv: &mut Fv, x: V, got: &mut Vec<(Part, V)>) {
        step();
        if !fv.vars.contains(&x) {
            return;
        }
        let subs: Vec<&mut E> = match e {
            E::Borrow { op, args, .. } => {
                let part = match op {
                    BOp::Field(i) => (true, *i),
                    BOp::Proj(i) => (false, *i),
                    _ => unreachable!("only taken apart"),
                };
                let v = match got.iter().find(|(p, _)| *p == part) {
                    Some((_, v)) => *v,
                    None => {
                        let v = self.fresh();
                        got.push((part, v));
                        v
                    }
                };
                debug_assert!(matches!(args.as_slice(), [E::Var(y)] if *y == x));
                *e = E::Var(v);
                *fv = Fv::leaf(Set::from([v]));
                return;
            }
            E::Let(_, a, b) | E::LetMulti(_, a, b) => vec![&mut **a, &mut **b],
            E::Call { args, .. } | E::Tuple(args) | E::Par(args) | E::Multi(args) => args.iter_mut().collect(),
            E::Apply { f, args, .. } => std::iter::once(&mut **f).chain(args.iter_mut()).collect(),
            // The reused cell, the last part, is never `x`.
            E::Con { fields, .. } => fields.iter_mut().collect(),
            E::Case { arms, lits, default, .. } => arms.iter_mut().map(|a| &mut a.body).chain(lits.iter_mut().map(|(_, b)| b)).chain(default.as_deref_mut()).collect(),
            E::At(_, b) => vec![&mut **b],
            _ => unreachable!("only taken apart"),
        };
        for (sub, part) in subs.into_iter().zip(fv.parts.iter_mut()) {
            self.take_apart(sub, part, x, got);
        }
        fv.vars.remove(&x);
        for (_, v) in got.iter() {
            if fv.parts.iter().any(|p| p.vars.contains(v)) {
                fv.vars.insert(*v);
                fv.whole.insert(*v);
            }
        }
    }

    /// Children evaluated in order: each owned variable goes to the last
    /// child that uses it; earlier ones borrow it.
    fn children(&mut self, xs: Vec<E>, fvs: Vec<Fv>, own: &Set) -> (Vec<V>, Vec<E>) {
        let mut owns: Vec<Set> = vec![Set::new(); xs.len()];
        for v in own {
            if let Some(k) = fvs.iter().rposition(|s| s.vars.contains(v)) {
                owns[k].insert(*v);
            }
        }
        let out = xs.into_iter().zip(fvs).zip(owns).map(|((x, f), o)| self.rc(x, f, o)).collect();
        (Vec::new(), out)
    }

    fn fresh(&mut self) -> V {
        self.next += 1;
        self.next - 1
    }

    fn with_dups(dups: Vec<V>, e: E) -> E {
        dups.into_iter().rev().fold(e, |acc, v| E::Dup(v, Box::new(acc)))
    }

    fn node(&mut self, e: E, parts: Vec<Fv>, own: Set) -> E {
        let mut parts = parts.into_iter();
        match e {
            // A borrowed variable that is kept: one more reference.
            E::Var(x) if !own.contains(&x) => E::Dup(x, Box::new(E::Var(x))),
            E::MkClo { f, captured } => {
                let borrowed: Vec<V> = captured.iter().filter(|v| !own.contains(v)).copied().collect();
                Self::with_dups(borrowed, E::MkClo { f, captured })
            }
            E::Var(_)
            | E::Int(_)
            | E::Str(_)
            | E::Bytes(_)
            | E::Static(..)
            | E::Erased
            | E::Unit
            | E::Global(_)
            | E::ConFn(_)
            | E::Fail(_) => e,
            E::Let(x, a, b) => {
                let (fa, fb) = (parts.next().unwrap(), parts.next().unwrap());
                // The body runs last: it owns what both use; the value borrows.
                let in_b = |v: &V| *v != x && fb.vars.contains(v);
                let oa: Set = own.iter().filter(|v| fa.vars.contains(v) && !in_b(v)).copied().collect();
                let mut ob: Set = own.iter().filter(|v| in_b(v)).copied().collect();
                // A cell `SetField` stored is held by its field: borrowed.
                if !matches!(*a, E::Borrow { op: BOp::SetField, .. }) {
                    ob.insert(x);
                }
                let a2 = self.rc(*a, fa, oa);
                let b2 = self.rc(*b, fb, ob);
                E::Let(x, Box::new(a2), Box::new(b2))
            }
            E::LetMulti(xs, a, b) => {
                let (fa, fb) = (parts.next().unwrap(), parts.next().unwrap());
                // As `Let`, binding several variables.
                let in_b = |v: &V| !xs.contains(v) && fb.vars.contains(v);
                let oa: Set = own.iter().filter(|v| fa.vars.contains(v) && !in_b(v)).copied().collect();
                let mut ob: Set = own.iter().filter(|v| in_b(v)).copied().collect();
                ob.extend(xs.iter().copied());
                let a2 = self.rc(*a, fa, oa);
                let b2 = self.rc(*b, fb, ob);
                E::LetMulti(xs, Box::new(a2), Box::new(b2))
            }
            E::Multi(xs) => {
                let (dups, xs) = self.children(xs, parts.collect(), &own);
                Self::with_dups(dups, E::Multi(xs))
            }
            E::Call { f, args, tail } => {
                let Some(b) = self.borrowed.get(&f) else {
                    let (dups, args) = self.children(args, parts.collect(), &own);
                    return Self::with_dups(dups, E::Call { f, args, tail });
                };
                // An argument passed to a borrowed parameter (a variable,
                // or a word that isn't counted: `name_borrowed_args`) is
                // kept alive over the call, and dropped after it if it is
                // owned here; the others are passed owned, as to any call.
                let held: Set = args.iter().zip(b).filter(|(_, b)| **b).filter_map(|(a, _)| if let E::Var(x) = a { Some(*x) } else { None }).collect();
                let rest: Set = own.difference(&held).copied().collect();
                let after: Vec<V> = own.intersection(&held).copied().collect();
                let mut args: Vec<Option<E>> = args.into_iter().map(Some).collect();
                let (mut xs, mut fvs, mut at) = (Vec::new(), Vec::new(), Vec::new());
                for (j, fv) in parts.enumerate() {
                    if !b[j] {
                        xs.push(args[j].take().unwrap());
                        fvs.push(fv);
                        at.push(j);
                    }
                }
                let (dups, xs) = self.children(xs, fvs, &rest);
                for (j, x) in at.into_iter().zip(xs) {
                    args[j] = Some(x);
                }
                let call = Self::with_dups(dups, E::Call { f, args: args.into_iter().map(Option::unwrap).collect(), tail: tail && after.is_empty() });
                if after.is_empty() {
                    return call;
                }
                // The call's result, then the drops.
                let n = (self.rets)(f);
                let rs: Vec<V> = (0..n).map(|_| self.fresh()).collect();
                let result = if n == 1 { E::Var(rs[0]) } else { E::Multi(rs.iter().map(|r| E::Var(*r)).collect()) };
                let body = after.into_iter().rev().fold(result, |acc, x| E::Drop(x, Box::new(acc)));
                if n == 1 {
                    E::Let(rs[0], Box::new(call), Box::new(body))
                } else {
                    E::LetMulti(rs, Box::new(call), Box::new(body))
                }
            }
            E::Apply { f, args, tail } => {
                let mut xs = vec![*f];
                xs.extend(args);
                let (dups, mut xs) = self.children(xs, parts.collect(), &own);
                let f = xs.remove(0);
                Self::with_dups(dups, E::Apply { f: Box::new(f), args: xs, tail })
            }
            E::Con { con, fields, reuse } => {
                let mut xs = fields;
                if let Some(r) = reuse {
                    xs.push(E::Var(r));
                }
                let (dups, mut xs) = self.children(xs, parts.collect(), &own);
                if reuse.is_some() {
                    xs.pop();
                }
                Self::with_dups(dups, E::Con { con, fields: xs, reuse })
            }
            E::Tuple(xs) => {
                let (dups, xs) = self.children(xs, parts.collect(), &own);
                Self::with_dups(dups, E::Tuple(xs))
            }
            E::Par(xs) => {
                let (dups, xs) = self.children(xs, parts.collect(), &own);
                Self::with_dups(dups, E::Par(xs))
            }
            // The value stored takes its reference to the field: consumed
            // if owned here, else one more reference.
            E::Borrow { op: BOp::SetField, args, .. } => {
                let mut own = own;
                let dup = match args.get(2) {
                    Some(E::Var(x)) if !own.remove(x) => vec![*x],
                    _ => Vec::new(),
                };
                Self::with_dups(dup, E::Borrow { op: BOp::SetField, args, drops: own.into_iter().collect() })
            }
            E::Borrow { op, args, .. } => E::Borrow { op, args, drops: own.into_iter().collect() },
            E::Case { scrut, arms, lits, default } => {
                let mut arms2 = Vec::new();
                // A borrowed scrutinee is never dropped here.
                let owned = own.contains(&scrut);
                for mut a in arms {
                    let fv = parts.next().unwrap();
                    let used = fv.vars.contains(&scrut) || !owned;
                    let n = a.fields.len();
                    let mut own_arm: Set = own.clone();
                    own_arm.extend(a.fields.iter().flatten().copied());
                    let fields_used: Vec<V> = a.fields.iter().flatten().copied().collect();
                    let body = if used {
                        self.rc(a.body, fv, own_arm)
                    } else {
                        own_arm.remove(&scrut);
                        // Reuse the matched value's memory for a constructor of
                        // the same size built in this arm.
                        let mut fv = fv;
                        let tok = if n > 0 { self.place_reuse(&mut a.body, &mut fv, n) } else { None };
                        match tok {
                            Some(t) => {
                                own_arm.insert(t);
                                let b = self.rc(a.body, fv, own_arm);
                                E::DropReuse(scrut, t, n, Box::new(b))
                            }
                            None => {
                                let b = self.rc(a.body, fv, own_arm);
                                E::Drop(scrut, Box::new(b))
                            }
                        }
                    };
                    a.body = Self::with_dups(fields_used, body);
                    arms2.push(a);
                }
                let mut lits2 = Vec::new();
                for (l, b) in lits {
                    let fv = parts.next().unwrap();
                    lits2.push((l, self.rc(b, fv, own.clone())));
                }
                let default = default.map(|d| Box::new(self.rc(*d, parts.next().unwrap(), own.clone())));
                E::Case { scrut, arms: arms2, lits: lits2, default }
            }
            E::At(o, b) => E::At(o, Box::new(self.rc(*b, parts.next().unwrap(), own))),
            E::Dup(..) | E::Drop(..) | E::DropReuse(..) => e,
        }
    }

    /// Mark one constructor of `n` fields in `e` (whose free variables are
    /// `fv`) to be built in a reused cell, a new variable: the cell, if
    /// there was one. It is a new free variable of each part on the way to
    /// the constructor; only parts that still hold such a constructor are
    /// searched (`Fv::cells`).
    fn place_reuse(&mut self, e: &mut E, fv: &mut Fv, n: usize) -> Option<V> {
        fn find(e: &mut E, fv: &mut Fv, n: usize, t: V, fields_of: &dyn Fn(u32) -> usize) -> bool {
            step();
            if fv.cells(n) == 0 {
                return false;
            }
            let sub = |e: &mut E, fv: &mut Fv| find(e, fv, n, t, fields_of);
            let found = match e {
                E::Con { con, fields, reuse } => {
                    // Prefer an inner one: the fields are built first.
                    let inner = fields.iter_mut().zip(fv.parts.iter_mut()).any(|(f, p)| sub(f, p));
                    let here = !inner && reuse.is_none() && fields.len() == n && fields_of(*con) == n;
                    if here {
                        *reuse = Some(t);
                        fv.parts.push(Fv::leaf(Set::from([t])));
                    }
                    inner || here
                }
                E::Let(_, a, b) | E::LetMulti(_, a, b) => {
                    let [pa, pb] = fv.parts.as_mut_slice() else { unreachable!() };
                    sub(b, pb) || sub(a, pa)
                }
                E::At(_, b) => sub(b, &mut fv.parts[0]),
                E::Call { args, .. } | E::Tuple(args) | E::Par(args) | E::Multi(args) => args.iter_mut().zip(fv.parts.iter_mut()).any(|(a, p)| sub(a, p)),
                E::Apply { f, args, .. } => {
                    let (pf, pargs) = fv.parts.split_first_mut().unwrap();
                    args.iter_mut().zip(pargs).any(|(a, p)| sub(a, p)) || sub(f, pf)
                }
                // Only in one place: a cell can be reused once.
                E::Case { arms, lits, default, .. } => {
                    let bodies = arms.iter_mut().map(|a| &mut a.body).chain(lits.iter_mut().map(|(_, b)| b)).chain(default.as_deref_mut());
                    bodies.zip(fv.parts.iter_mut()).any(|(b, p)| sub(b, p))
                }
                _ => unreachable!("no constructor to reuse a cell for"),
            };
            debug_assert!(found, "a constructor counted is found");
            if found {
                fv.vars.insert(t);
                fv.whole.insert(t);
                if let Some((_, k)) = fv.cells.iter_mut().find(|(m, _)| *m == n) {
                    *k -= 1;
                }
            }
            found
        }
        let t = self.next;
        if find(e, fv, n, t, self.fields_of) {
            self.next += 1;
            Some(t)
        } else {
            None
        }
    }
}

/// Reference counting for function `i`. Its parameters (and, for a
/// lambda, the captured variables, loaded from its closure) are owned, but
/// for those it borrows (`infer_borrowed`).
pub fn function(i: u32, f: &mut Func, fields_of: &dyn Fn(u32) -> usize, borrowed: &HashMap<u32, Vec<bool>>, rets: &dyn Fn(u32) -> usize) {
    let mine = borrowed.get(&i);
    let mut own: Set = f.params.iter().enumerate().filter(|(j, _)| !mine.is_some_and(|b| b[*j])).map(|(_, v)| *v).collect();
    if let FnKind::Lambda { captured } = &f.kind {
        own.extend(captured.iter().copied());
    }
    let mut next = f.nvars;
    let body = name_borrowed_args(std::mem::replace(&mut f.body, E::Erased), borrowed, &mut next);
    let mut r = Rc { next, fields_of, borrowed, rets };
    let fv = Fv::of(&body, fields_of);
    f.body = r.rc(body, fv, own);
    f.nvars = r.next;
}

/// Which parameters of the functions from `from` on are borrowed (Perceus's
/// borrowing, as Lean 4 infers it): their callers keep the arguments alive
/// over the call and drop them after, so the function neither duplicates
/// what it only reads nor drops it. A definition's function borrows a
/// parameter unless it may consume it: return it, store it, capture it,
/// bind it to another name, pass it to a parameter that isn't borrowed,
/// give it to `++` on the left (which appends in place to what it owns), or
/// match on it in an arm that could build in its memory (reuse), or may do
/// any of these with a part of it (a field, or a field of that). A tail
/// call to a function of the same recursive group passing it a value the
/// caller owns makes that parameter owned too, so that the call stays a
/// tail call (a loop): the caller would have to drop the value after it.
/// Lambdas, wrappers, constants and the functions `closures` names (made
/// closures of, whose code takes every argument owned: borrowing, a closure
/// would call it and then drop, so not in tail position) own their
/// parameters. `known` holds what was inferred for earlier functions; the
/// new ones are added to it.
pub fn infer_borrowed(funcs: &[Func], from: usize, known: &mut HashMap<u32, Vec<bool>>, fields_of: &dyn Fn(u32) -> usize, closures: &[u32]) {
    let closures: HashSet<u32> = closures.iter().copied().collect();
    let new: Vec<usize> = (from..funcs.len())
        .filter(|i| matches!(funcs[*i].kind, FnKind::Global) && !funcs[*i].params.is_empty() && !closures.contains(&(*i as u32)))
        .collect();
    for i in &new {
        known.insert(*i as u32, vec![true; funcs[*i].params.len()]);
    }
    // Recursive groups among the new functions.
    let index: HashMap<usize, usize> = new.iter().enumerate().map(|(k, i)| (*i, k)).collect();
    let edges: Vec<Vec<usize>> = new
        .iter()
        .map(|i| {
            let mut out = Vec::new();
            calls(&funcs[*i].body, &mut |f| {
                if let Some(k) = index.get(&(f as usize)) {
                    out.push(*k);
                }
            });
            out
        })
        .collect();
    let mut group = vec![0; new.len()];
    for (g, scc) in crate::elab::order::sccs(&edges).into_iter().enumerate() {
        for k in scc {
            group[k] = g;
        }
    }
    let group_of = |f: u32| index.get(&(f as usize)).map(|k| group[*k]);
    let reusing: Vec<HashSet<*const E>> = new.iter().map(|i| reusing_cases(&funcs[*i].body, fields_of)).collect();
    // What a function's walk finds depends on what is known of itself and
    // of the functions it calls: when that changes, it is walked again.
    // Parameters only become owned, so this ends, and it ends where walking
    // every function until nothing changes would.
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); new.len()];
    for (k, out) in edges.iter().enumerate() {
        for g in out {
            callers[*g].push(k);
        }
    }
    let mut queued = vec![true; new.len()];
    let mut queue: std::collections::VecDeque<usize> = (0..new.len()).collect();
    while let Some(k) = queue.pop_front() {
        queued[k] = false;
        let i = new[k];
        let f = &funcs[i];
        let mine = known[&(i as u32)].clone();
        let borrowed: Set = f.params.iter().zip(&mine).filter(|(_, b)| **b).map(|(v, _)| *v).collect();
        let mut owned = Set::new();
        let mut theirs = Vec::new();
        let mut cx = Uses { known, borrowed: &borrowed, owned: &mut owned, theirs: &mut theirs, group: group[k], group_of: &group_of, parts: HashMap::new(), held: Set::new(), reusing: &reusing[k] };
        cx.walk_body(&f.body);
        let mut changed = Vec::new();
        let mut set = |g: u32, j: usize| {
            if let Some(b) = known.get_mut(&g) {
                if b[j] {
                    b[j] = false;
                    changed.push(index[&(g as usize)]);
                }
            }
        };
        for (j, v) in f.params.iter().enumerate() {
            if mine[j] && owned.contains(v) {
                set(i as u32, j);
            }
        }
        for (g, j) in theirs {
            set(g, j);
        }
        for g in changed {
            for h in std::iter::once(g).chain(callers[g].iter().copied()) {
                if !queued[h] {
                    queued[h] = true;
                    queue.push_back(h);
                }
            }
        }
    }
    for i in &new {
        if known[&(*i as u32)].iter().all(|b| !b) {
            known.remove(&(*i as u32));
        }
    }
}

/// The functions `e` calls directly.
fn calls(e: &E, out: &mut dyn FnMut(u32)) {
    step();
    if let E::Call { f, .. } = e {
        out(*f);
    }
    each_sub(e, &mut |x| calls(x, out));
}

/// The expressions directly inside `e`.
pub(crate) fn each_sub(e: &E, f: &mut dyn FnMut(&E)) {
    match e {
        E::Let(_, a, b) | E::LetMulti(_, a, b) => {
            f(a);
            f(b);
        }
        E::Call { args, .. } | E::Tuple(args) | E::Par(args) | E::Multi(args) | E::Borrow { args, .. } => args.iter().for_each(f),
        E::Apply { f: h, args, .. } => {
            f(h);
            args.iter().for_each(f);
        }
        E::Con { fields, .. } => fields.iter().for_each(f),
        E::Case { arms, lits, default, .. } => {
            arms.iter().for_each(|a| f(&a.body));
            for (l, b) in lits {
                f(l);
                f(b);
            }
            if let Some(d) = default {
                f(d);
            }
        }
        E::At(_, b) | E::Dup(_, b) | E::Drop(_, b) | E::DropReuse(_, _, _, b) => f(b),
        _ => {}
    }
}

/// How a function's body uses its borrowed parameters (`infer_borrowed`).
struct Uses<'a> {
    known: &'a HashMap<u32, Vec<bool>>,
    borrowed: &'a Set,
    /// Parameters the body may consume.
    owned: &'a mut Set,
    /// Other functions' parameters a tail call needs owned.
    theirs: &'a mut Vec<(u32, usize)>,
    group: usize,
    group_of: &'a dyn Fn(u32) -> Option<usize>,
    /// Variables bound to parts of a borrowed parameter (its fields, by
    /// `match` or by name, and theirs): the parameter each is part of.
    parts: HashMap<V, V>,
    /// Variables bound to a cell `SetField` stored, which its field holds:
    /// never counted, as a borrowed parameter isn't.
    held: Set,
    /// The `match`es that may build in the memory of the value matched on
    /// (`reusing_cases`).
    reusing: &'a HashSet<*const E>,
}

/// The value a projection (`Field`, `Proj`, `ProjRest`) takes apart.
fn projected(e: &E) -> Option<V> {
    match e {
        E::Borrow { op: BOp::Field(_) | BOp::Proj(_) | BOp::ProjRest(_), args, .. } => match args.as_slice() {
            [E::Var(x)] => Some(*x),
            _ => None,
        },
        _ => None,
    }
}

impl Uses<'_> {
    /// The borrowed parameter `x` is, or is part of.
    fn whole(&self, x: V) -> Option<V> {
        if self.borrowed.contains(&x) { Some(x) } else { self.parts.get(&x).copied() }
    }

    /// The body's uses, then: a parameter whose part may be consumed is
    /// consumed too (as Lean 4 infers it). Its part has one more reference
    /// while the parameter is borrowed, so an update of that part in place
    /// (`array.set`, a cell reused) would copy it.
    fn walk_body(&mut self, e: &E) {
        self.walk(e);
        let wholes: Vec<V> = self.owned.iter().filter_map(|x| self.parts.get(x)).copied().collect();
        self.owned.extend(wholes);
    }

    fn walk(&mut self, e: &E) {
        step();
        match e {
            E::Var(x) => {
                self.owned.insert(*x);
            }
            // A part of a borrowed parameter, named.
            E::Let(v, a, b) if projected(a).and_then(|x| self.whole(x)).is_some() => {
                let w = projected(a).and_then(|x| self.whole(x)).unwrap();
                self.parts.insert(*v, w);
                self.walk(b);
            }
            // A part of a borrowed parameter, consumed.
            E::Borrow { .. } if projected(e).and_then(|x| self.whole(x)).is_some() => {
                let w = projected(e).and_then(|x| self.whole(x)).unwrap();
                self.owned.insert(w);
            }
            E::MkClo { captured, .. } => self.owned.extend(captured.iter().copied()),
            // A cell stored in a field: the value stored is consumed, and
            // the variable bound to it is held by the field.
            E::Let(v, a, b) if matches!(**a, E::Borrow { op: BOp::SetField, .. }) => {
                self.walk(a);
                self.held.insert(*v);
                self.walk(b);
            }
            E::Borrow { op: BOp::SetField, args, .. } => {
                if let Some(E::Var(x)) = args.get(2) {
                    self.owned.insert(*x);
                }
            }
            E::Call { f, args, tail } => {
                let b = self.known.get(f);
                for (j, a) in args.iter().enumerate() {
                    let to_borrowed = b.is_some_and(|b| b[j]);
                    // Anything but a parameter this function borrows (or a
                    // word that isn't counted) is the caller's to drop.
                    if to_borrowed && *tail && (self.group_of)(*f) == Some(self.group) {
                        let passed_on = matches!(a, E::Var(x) if self.borrowed.contains(x) || self.held.contains(x));
                        if !passed_on && !matches!(a, E::Int(_) | E::Erased | E::Unit) {
                            self.theirs.push((*f, j));
                        }
                    }
                    match a {
                        E::Var(_) if to_borrowed => {}
                        _ if to_borrowed && projected(a).is_some() => {}
                        _ => self.walk(a),
                    }
                }
            }
            // `++` appends in place to a left side it owns (#567).
            E::Borrow { op: op @ (BOp::Prim(super::ir::Op::Concat, _) | BOp::ConcatPush | BOp::ConcatAll | BOp::ConcatAfter | BOp::ConcatAfterAll), args, .. } => {
                if let Some(E::Var(x)) = args.first() {
                    self.owned.insert(*x);
                }
                // `f.acc`'s accumulator for `f xs ++ s`, taken too.
                if let (BOp::ConcatPush | BOp::ConcatAll, Some(E::Var(x))) = (op, args.get(1)) {
                    self.owned.insert(*x);
                }
            }
            E::Borrow { .. } => {}
            E::Case { scrut, arms, .. } => {
                // An arm not using the value may build in its memory.
                if self.reusing.contains(&(e as *const E)) {
                    self.owned.insert(*scrut);
                }
                if let Some(w) = self.whole(*scrut) {
                    for a in arms {
                        self.parts.extend(a.fields.iter().flatten().map(|f| (*f, w)));
                    }
                }
                each_sub(e, &mut |x| self.walk(x));
            }
            _ => each_sub(e, &mut |x| self.walk(x)),
        }
    }
}

/// The `match`es in `e` with an arm that doesn't use the value matched on
/// and builds a constructor of as many fields as the arm binds (one the
/// value's memory could be reused for, `place_reuse`), found in one walk:
/// each node is numbered in the order visited, so a subtree's nodes are a
/// range of numbers, and whether a variable is used or such a constructor
/// built in it is a search of the numbers where they are.
fn reusing_cases(e: &E, fields_of: &dyn Fn(u32) -> usize) -> HashSet<*const E> {
    struct Scan<'a> {
        at: usize,
        fields_of: &'a dyn Fn(u32) -> usize,
        /// Where each variable is used, in order.
        uses: HashMap<V, Vec<usize>>,
        /// Where a constructor of each number of fields is built, in order.
        cons: HashMap<usize, Vec<usize>>,
        out: HashSet<*const E>,
    }
    fn within(at: Option<&Vec<usize>>, from: usize, to: usize) -> bool {
        at.is_some_and(|at| at.get(at.partition_point(|p| *p < from)).is_some_and(|p| *p < to))
    }
    impl Scan<'_> {
        fn used(&mut self, v: V, here: usize) {
            self.uses.entry(v).or_default().push(here);
        }

        fn scan(&mut self, e: &E) {
            step();
            let here = self.at;
            self.at += 1;
            match e {
                E::Var(v) | E::Dup(v, _) | E::Drop(v, _) | E::DropReuse(v, _, _, _) => self.used(*v, here),
                E::MkClo { captured, .. } => captured.iter().for_each(|v| self.used(*v, here)),
                E::Con { con, fields, reuse } => {
                    if fields.len() == (self.fields_of)(*con) {
                        self.cons.entry(fields.len()).or_default().push(here);
                    }
                    if let Some(r) = reuse {
                        self.used(*r, here);
                    }
                }
                E::Borrow { drops, .. } => drops.iter().for_each(|v| self.used(*v, here)),
                E::Case { scrut, arms, .. } => {
                    self.used(*scrut, here);
                    let mut reuses = false;
                    for a in arms {
                        let from = self.at;
                        self.scan(&a.body);
                        let n = a.fields.len();
                        reuses = reuses || (n > 0 && !within(self.uses.get(scrut), from, self.at) && within(self.cons.get(&n), from, self.at));
                    }
                    if reuses {
                        self.out.insert(e as *const E);
                    }
                    let E::Case { lits, default, .. } = e else { unreachable!() };
                    for (l, b) in lits {
                        self.scan(l);
                        self.scan(b);
                    }
                    if let Some(d) = default {
                        self.scan(d);
                    }
                    return;
                }
                _ => {}
            }
            each_sub(e, &mut |x| self.scan(x));
        }
    }
    let mut s = Scan { at: 0, fields_of, uses: HashMap::new(), cons: HashMap::new(), out: HashSet::new() };
    s.scan(e);
    s.out
}

/// `e` with each argument a call passes to a borrowed parameter a variable:
/// where one isn't, the call's arguments that compute something are bound
/// to variables first, in order, so that the caller can drop the value
/// after the call (`Rc::node`).
pub fn name_borrowed_args(e: E, known: &HashMap<u32, Vec<bool>>, next: &mut u32) -> E {
    step();
    let e = map_sub(e, &mut |x| name_borrowed_args(x, known, next));
    match e {
        E::Call { f, args, tail } if known.get(&f).is_some_and(|b| args.iter().zip(b).any(|(a, b)| *b && !held(a))) => {
            let mut lets = Vec::new();
            let args: Vec<E> = args
                .into_iter()
                .map(|a| match a {
                    _ if held(&a) => a,
                    _ => {
                        let v = *next;
                        *next += 1;
                        lets.push((v, a));
                        E::Var(v)
                    }
                })
                .collect();
            lets.into_iter().rev().fold(E::Call { f, args, tail }, |b, (v, a)| E::Let(v, Box::new(a), Box::new(b)))
        }
        e => e,
    }
}

/// `e` with `f` applied to the expressions directly inside it.
pub(crate) fn map_sub(e: E, f: &mut dyn FnMut(E) -> E) -> E {
    let all = |xs: Vec<E>, f: &mut dyn FnMut(E) -> E| xs.into_iter().map(&mut *f).collect::<Vec<E>>();
    match e {
        E::Let(x, a, b) => E::Let(x, Box::new(f(*a)), Box::new(f(*b))),
        E::LetMulti(xs, a, b) => E::LetMulti(xs, Box::new(f(*a)), Box::new(f(*b))),
        E::Call { f: g, args, tail } => E::Call { f: g, args: all(args, f), tail },
        E::Tuple(xs) => E::Tuple(all(xs, f)),
        E::Par(xs) => E::Par(all(xs, f)),
        E::Multi(xs) => E::Multi(all(xs, f)),
        E::Borrow { op, args, drops } => E::Borrow { op, args: all(args, f), drops },
        E::Apply { f: h, args, tail } => E::Apply { f: Box::new(f(*h)), args: all(args, f), tail },
        E::Con { con, fields, reuse } => E::Con { con, fields: all(fields, f), reuse },
        E::Case { scrut, arms, lits, default } => E::Case {
            scrut,
            arms: arms.into_iter().map(|a| Arm { body: f(a.body), ..a }).collect(),
            lits: lits.into_iter().map(|(l, b)| (f(l), f(b))).collect(),
            default: default.map(|d| Box::new(f(*d))),
        },
        E::At(o, b) => E::At(o, Box::new(f(*b))),
        E::Dup(v, b) => E::Dup(v, Box::new(f(*b))),
        E::Drop(v, b) => E::Drop(v, Box::new(f(*b))),
        E::DropReuse(v, t, n, b) => E::DropReuse(v, t, n, Box::new(f(*b))),
        e => e,
    }
}

/// An argument a caller can pass to a borrowed parameter as it is: a
/// variable it keeps alive over the call, or a word that isn't counted.
fn held(a: &E) -> bool {
    matches!(a, E::Var(_) | E::Int(_) | E::Erased | E::Unit)
}


/// Function `i`, which borrows the parameters `b` marks, as code taking
/// all its arguments owned: it calls `i` and then drops those (a closure's
/// code, `Program::entries`).
pub fn owned_entry(i: u32, f: &Func, b: &[bool]) -> Func {
    let n = f.params.len() as u32;
    let params: Vec<V> = (0..n).collect();
    let call = E::Call { f: i, args: params.iter().map(|v| E::Var(*v)).collect(), tail: false };
    let rs: Vec<V> = (n..n + f.rets as u32).collect();
    let result = if f.rets == 1 { E::Var(rs[0]) } else { E::Multi(rs.iter().map(|r| E::Var(*r)).collect()) };
    let drops = params.iter().zip(b).filter(|(_, b)| **b).rev().fold(result, |acc, (v, _)| E::Drop(*v, Box::new(acc)));
    let body = if f.rets == 1 { E::Let(rs[0], Box::new(call), Box::new(drops)) } else { E::LetMulti(rs.clone(), Box::new(call), Box::new(drops)) };
    let bounds = f.params.iter().zip(&params).filter_map(|(v, w)| Some((*w, *f.bounds.get(v)?))).collect();
    Func { name: f.name.clone(), owner: f.owner, kind: FnKind::Global, params, body, nvars: n + f.rets as u32, rets: f.rets, bounds }
}

/// `e` with each variable bound to another variable (`let x = y`, as
/// `tailrec` writes for a loop's next values) replaced by that variable:
/// so that a parameter passed on unchanged is seen to be.
pub fn forward_aliases(e: E) -> E {
    forward(e, &mut HashMap::new())
}

/// `forward_aliases`, in one walk: `to` maps each alias met so far to the
/// variable it stands for (variables are bound once in a function, so an
/// alias means one variable wherever it is used).
fn forward(e: E, to: &mut HashMap<V, V>) -> E {
    step();
    let r = |v: V, to: &HashMap<V, V>| to.get(&v).copied().unwrap_or(v);
    match e {
        E::Let(x, a, b) if matches!(*a, E::Var(_)) => {
            let E::Var(y) = *a else { unreachable!() };
            let y = r(y, to);
            to.insert(x, y);
            forward(*b, to)
        }
        E::Var(v) => E::Var(r(v, to)),
        E::MkClo { f, captured } => E::MkClo { f, captured: captured.into_iter().map(|v| r(v, to)).collect() },
        E::Case { scrut, arms, lits, default } => map_sub(E::Case { scrut: r(scrut, to), arms, lits, default }, &mut |e| forward(e, to)),
        E::Con { con, fields, reuse } => map_sub(E::Con { con, fields, reuse: reuse.map(|v| r(v, to)) }, &mut |e| forward(e, to)),
        E::Borrow { op, args, drops } => map_sub(E::Borrow { op, args, drops: drops.into_iter().map(|v| r(v, to)).collect() }, &mut |e| forward(e, to)),
        e => map_sub(e, &mut |e| forward(e, to)),
    }
}

/// The definitions `e` uses as values (`E::Global`) and the functions it
/// makes closures of (`E::MkClo`).
pub fn closures_in(e: &E, values: &mut Vec<u32>, closures: &mut Vec<u32>) {
    step();
    match e {
        E::Global(d) => values.push(*d),
        E::MkClo { f, .. } => closures.push(*f),
        // The definitions' functions static data holds, as closures.
        E::Static(v, id) => {
            for x in v.reachable(*id) {
                match v.node(x) {
                    SNode::Global(d) => values.push(*d),
                    SNode::Code(f) => closures.push(*f),
                    _ => {}
                }
            }
        }
        _ => each_sub(e, &mut |x| closures_in(x, values, closures)),
    }
}
