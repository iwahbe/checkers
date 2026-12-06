//! Staging (§8.9, #541, #549, #558, #560): evaluate the compile-time stage away.
//!
//! A partial evaluator over core terms. A function with `comptime`
//! parameters is a compile-time function: each call is expanded with those
//! arguments known, `if`/`match` on known values pick their branch, and
//! known computations run at compile time (in the interpreter). What is left
//! is runtime code with no compile-time calls in it. Runtime arguments of an
//! expanded call are `let`-bound first, so they are evaluated exactly once,
//! in order (#536).

use crate::core::{defs_in, CaseTm, ConId, DefId, Globals, Lit, Mult, Prim, Tm};
use crate::native::eval::Evaluator;
use crate::source::Span;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// One variable of the term being staged.
#[derive(Clone)]
enum Ent {
    /// Known at compile time: a closed term.
    Stat(Tm),
    /// A runtime variable of the output, by level.
    Dyn(usize),
    /// A type (or other erased term), valid at the given output level.
    Ty(Tm, usize),
}

/// The result of staging a term at output level `lvl`.
enum R {
    /// Known: a closed term.
    S(Tm),
    /// Runtime code, over the output context.
    D(Tm),
}

impl R {
    fn tm(self) -> Tm {
        match self {
            R::S(t) | R::D(t) => t,
        }
    }
}

pub type Res<T> = Result<T, String>;

/// Why staging a function failed, and the call in its own body that failed,
/// when there is one.
pub type Failure = (DefId, Option<Span>, String);

/// Runtime arguments `let`-bound before an expansion: name, value, multiplicity.
type Lets = Vec<(crate::core::Name, Tm, Mult)>;

/// Does `t` call a compile-time function, so that it needs staging?
pub fn needs_staging(g: &Globals, t: &Tm) -> bool {
    let mut ds = Vec::new();
    defs_in(t, &mut ds);
    ds.iter().any(|d| !g.defs[d.0 as usize].comptime.is_empty())
}

/// A staged program: new bodies for the functions that call compile-time
/// functions, and the functions staging generated (#570), numbered after the
/// program's own definitions.
#[derive(Default)]
pub struct Staged {
    pub bodies: HashMap<DefId, Tm>,
    pub extra: Vec<(String, Tm)>,
}

/// Stage every function that calls a compile-time function. Failures are
/// returned per function; those functions keep their unstaged bodies (run
/// time computes the same values from them).
pub fn stage_program(g: &Globals) -> (Staged, Vec<Failure>) {
    let mut s = Stager {
        g,
        ev: None,
        depth: 0,
        failed_at: None,
        failure: None,
        active: Vec::new(),
        wanted: HashSet::new(),
        spec_ids: HashMap::new(),
        specs: Vec::new(),
        computable: HashSet::new(),
    };
    let mut out = Staged::default();
    let mut errs = Vec::new();
    for (k, info) in g.defs.iter().enumerate() {
        let Some(body) = &info.body else { continue };
        if !info.comptime.is_empty() || !needs_staging(g, body) {
            continue;
        }
        let d = DefId(k as u32);
        s.depth = 0;
        s.failed_at = None;
        match s.pe(body, &[], 0) {
            Ok(r) => {
                out.bodies.insert(d, r.tm());
            }
            Err(why) => errs.push((d, s.failed_at.take(), why)),
        }
    }
    out.extra = s.specs.into_iter().map(|(n, b)| (n, b.unwrap_or(Tm::Error))).collect();
    (out, errs)
}

struct Stager<'g> {
    g: &'g Globals,
    /// Runs compile-time computations as native code (#555); made on first use.
    ev: Option<Evaluator<'g>>,
    /// Nesting of compile-time expansions, against runaway recursion.
    depth: usize,
    /// The innermost call of the function's own body (not of an expansion)
    /// that failed: where the failure is reported.
    failed_at: Option<Span>,
    /// The runtime error of the last computation that failed at compile
    /// time: why a `comptime` argument isn't known.
    failure: Option<String>,
    /// Expansions in progress, by function and compile-time arguments.
    active: Vec<String>,
    /// Expansions that reached themselves again: they become functions.
    wanted: HashSet<String>,
    /// Generated functions by expansion key (index into `specs`).
    spec_ids: HashMap<String, usize>,
    /// Generated functions: name and body (filled when its expansion ends).
    specs: Vec<(String, Option<Tm>)>,
    /// Definitions found to reach nothing that is never computed when
    /// compiling (`Globals::computable`).
    computable: HashSet<DefId>,
}

const MAX_DEPTH: usize = 10_000;

impl<'g> Stager<'g> {
    fn pe(&mut self, t: &Tm, env: &[Ent], lvl: usize) -> Res<R> {
        Ok(match t {
            Tm::Var(i) => match &env[env.len() - 1 - i] {
                Ent::Stat(s) => R::S(s.clone()),
                Ent::Dyn(l) => R::D(Tm::Var(lvl - 1 - l)),
                Ent::Ty(s, at) => R::D(shift(s, lvl - at, 0)),
            },
            Tm::Lit(_) | Tm::Known(_) | Tm::Def(_) | Tm::Con(_) => R::S(t.clone()),
            Tm::TyCon(_) | Tm::Univ(_) | Tm::Pi(..) | Tm::TupleTy(_) | Tm::TyConApp(..) | Tm::Meta(_) => {
                R::D(resid(t, env, lvl, 0))
            }
            Tm::Lam(x, m, i, b) => {
                let mut env2 = env.to_vec();
                env2.push(Ent::Dyn(lvl));
                let body = self.pe(b, &env2, lvl + 1)?.tm();
                let lam = Tm::Lam(x.clone(), *m, *i, Rc::new(body));
                if closed(&lam, 0) { R::S(lam) } else { R::D(lam) }
            }
            Tm::App(..) => return self.app(t, env, lvl),
            Tm::Let(x, m, ty, v, b) => {
                let mut env2 = env.to_vec();
                if *m == Mult::Zero {
                    env2.push(Ent::Ty(resid(v, env, lvl, 0), lvl));
                    return self.pe(b, &env2, lvl);
                }
                match self.pe(v, env, lvl)? {
                    R::S(s) => {
                        env2.push(Ent::Stat(s));
                        self.pe(b, &env2, lvl)?
                    }
                    R::D(Tm::Var(i)) => {
                        env2.push(Ent::Dyn(lvl - 1 - i));
                        self.pe(b, &env2, lvl)?
                    }
                    R::D(vt) => {
                        env2.push(Ent::Dyn(lvl));
                        let body = self.pe(b, &env2, lvl + 1)?.tm();
                        R::D(Tm::Let(x.clone(), *m, Rc::new(resid(ty, env, lvl, 0)), Rc::new(vt), Rc::new(body)))
                    }
                }
            }
            Tm::Tuple(xs) => {
                let rs = xs.iter().map(|x| self.pe(x, env, lvl)).collect::<Res<Vec<R>>>()?;
                let all = rs.iter().all(|r| matches!(r, R::S(_)));
                let t = Tm::Tuple(rs.into_iter().map(R::tm).collect());
                if all { R::S(t) } else { R::D(t) }
            }
            Tm::ConApp(c, args) => {
                let np = self.g.arity_ty(self.g.cons[c.0 as usize].ty);
                let mut all = true;
                let mut out = Vec::new();
                for (k, a) in args.iter().enumerate() {
                    if k < np {
                        out.push(Tm::Univ(0));
                        continue;
                    }
                    let r = self.pe(a, env, lvl)?;
                    all &= matches!(r, R::S(_));
                    out.push(r.tm());
                }
                let t = Tm::ConApp(*c, out);
                if all { R::S(t) } else { R::D(t) }
            }
            Tm::Proj(x, i, rest) => match self.pe(x, env, lvl)? {
                R::S(s) => match self.whnf(&s) {
                    Some(Tm::Tuple(xs)) => {
                        let xs = flat_tuple(xs);
                        R::S(if *rest && xs.len() > i + 1 { Tm::Tuple(xs[*i..].to_vec()) } else { xs[*i].clone() })
                    }
                    _ => R::S(Tm::Proj(Rc::new(s), *i, *rest)),
                },
                R::D(d) => R::D(Tm::Proj(Rc::new(d), *i, *rest)),
            },
            Tm::Field(x, c, i, at) => match self.pe(x, env, lvl)? {
                R::S(s) => match self.whnf(&s).map(|v| self.boxed(v, *c)) {
                    Some(Tm::ConApp(c2, args)) if c2 == *c => {
                        let np = self.g.arity_ty(self.g.cons[c.0 as usize].ty);
                        R::S(args[np + i].clone())
                    }
                    _ => R::S(Tm::Field(Rc::new(s), *c, *i, *at)),
                },
                R::D(d) => R::D(Tm::Field(Rc::new(d), *c, *i, *at)),
            },
            Tm::PrimApp(p, args) => {
                // `Sub` carries its operand type as a third argument.
                let n = if matches!(p, Prim::Sub | Prim::Eq | Prim::Ne) { 2 } else { args.len() };
                let mut out = Vec::new();
                let mut all = !matches!(p, Prim::When);
                for (k, a) in args.iter().enumerate() {
                    if k >= n {
                        out.push(resid(a, env, lvl, 0));
                        continue;
                    }
                    let r = self.pe(a, env, lvl)?;
                    all &= matches!(r, R::S(_));
                    out.push(r.tm());
                }
                let t = Tm::PrimApp(p.clone(), out);
                if all && closed(&t, 0) && self.g.computable(&t, &mut self.computable) {
                    match self.compute_as(&t, None) {
                        Ok(Some(v)) => R::S(v),
                        Ok(None) => R::D(t),
                        Err(why) => {
                            self.failure = Some(why);
                            R::D(t)
                        }
                    }
                } else {
                    R::D(t)
                }
            }
            Tm::Case(s, c) => return self.case(s, c, env, lvl),
            Tm::Error | Tm::Shown(_) => R::D(Tm::Error),
        })
    }

    /// Compute a closed term at compile time; `None` if it fails there (it
    /// will fail at run time instead) or its value can't be written as a term.
    fn compute(&mut self, t: &Tm) -> Option<Tm> {
        self.compute_as(t, None).ok().flatten()
    }

    /// Compute a closed term at compile time, read back as a value of type
    /// `ty` where it is known (a type stored as its one kept field, #170,
    /// needs it): the runtime error if it fails, `None` if its value can't
    /// be written as a term.
    fn compute_as(&mut self, t: &Tm, ty: Option<&Tm>) -> Res<Option<Tm>> {
        let g = self.g;
        let ev = self.ev.get_or_insert_with(|| Evaluator::new(g));
        let v = ev.eval(t)?;
        let r = match ty {
            Some(ty) => ev.reify_as(v, ty),
            None => ev.reify(v),
        };
        ev.release(v);
        Ok(r)
    }

    /// The type of a closed application of a definition or constructor, if
    /// it is one.
    fn result_type(&self, t: &Tm) -> Option<Tm> {
        let g = self.g;
        let (h, args) = t.spine();
        // A constructor: its type, at the type arguments it is given.
        if let Tm::Con(c) = h {
            let ty = g.cons[c.0 as usize].ty;
            let np = g.arity_ty(ty);
            return (args.len() >= np).then(|| Tm::TyConApp(ty, args[..np].iter().map(|a| (***a).clone()).collect()));
        }
        let Tm::Def(d) = h else { return None };
        let empty = crate::core::Env::new();
        let mut ty = crate::core::eval(g, &empty, &g.defs.get(d.0 as usize)?.ty);
        for a in args {
            let crate::core::Val::Pi(_, _, _, _, c, _) = crate::core::force(g, ty) else { return None };
            ty = crate::core::apply_closure(g, &c, crate::core::eval(g, &empty, a));
        }
        Some(crate::core::quote(g, 0, &ty))
    }

    /// A known value `v` of constructor `c`'s type, as an application of
    /// `c` when the type is stored as its one kept field (#170) and `v`
    /// came back from native code as that field.
    fn boxed(&self, v: Tm, c: ConId) -> Tm {
        let g = self.g;
        let Some(k) = g.unboxed_field(c) else { return v };
        if matches!(&v, Tm::ConApp(c2, _) if *c2 == c) {
            return v;
        }
        // A string literal is `String` of its bytes.
        let v = match v {
            Tm::Lit(Lit::Str(s)) if Some(g.cons[c.0 as usize].ty) == g.well_known.string => Tm::Lit(Lit::Bytes(Rc::from(s.as_bytes()))),
            v => v,
        };
        let ci = &g.cons[c.0 as usize];
        let mut args: Vec<Tm> = (0..g.arity_ty(ci.ty)).map(|_| Tm::Univ(0)).collect();
        for j in 0..ci.fields.len() {
            args.push(if j == k { v.clone() } else { Tm::Tuple(vec![]) });
        }
        Tm::ConApp(c, args)
    }

    /// A known value in constructor or literal form, if it has one. A
    /// known value's node is taken apart one level: its parts stay nodes,
    /// so a `match` on it takes the same stack at any depth.
    fn whnf(&mut self, s: &Tm) -> Option<Tm> {
        match s {
            Tm::Lit(_) | Tm::ConApp(..) | Tm::Tuple(_) => Some(s.clone()),
            // An array or a function has no constructor form.
            Tm::Known(k) if matches!(k.node(), crate::known::Node::Array(..) | crate::known::Node::Closure(_) | crate::known::Node::Pap(_)) => None,
            Tm::Known(k) => Some(crate::core::quote(self.g, 0, &crate::core::known_open(self.g, k))),
            _ => self.compute(s),
        }
    }

    fn app(&mut self, t: &Tm, env: &[Ent], lvl: usize) -> Res<R> {
        let own = self.depth == 0;
        let r = self.app_spine(t, env, lvl);
        if let (true, Err(_), None, Tm::App(.., at)) = (own, &r, self.failed_at, t) {
            self.failed_at = at.span();
        }
        r
    }

    fn app_spine(&mut self, t: &Tm, env: &[Ent], lvl: usize) -> Res<R> {
        let mut spine = Vec::new();
        let mut h = t;
        while let Tm::App(f, a, i, m, _) = h {
            spine.push((a.clone(), *i, *m));
            h = f;
        }
        spine.reverse();
        // Compile-time function: expand.
        if let Tm::Def(d) = h {
            if !self.g.defs[d.0 as usize].comptime.is_empty() {
                return self.expand(*d, &spine, env, lvl);
            }
        }
        let head = self.pe(h, env, lvl)?;
        // A lambda applied (it is output code, over the output context):
        // reduce it, `let`-binding runtime arguments.
        if let R::S(Tm::Lam(..)) | R::D(Tm::Lam(..)) = &head {
            let lam = head.tm();
            return self.beta(&lam, &spine, env, lvl);
        }
        // `(let x = v; f) a` is `let x = v; f a`: v is evaluated first either
        // way, and the function may then reduce.
        if let R::D(Tm::Let(x, m, ty, v, b)) = &head {
            let mut args = Vec::new();
            for (a, i, am) in &spine {
                let at = if *am == Mult::Zero { resid(a, env, lvl, 0) } else { self.pe(a, env, lvl)?.tm() };
                args.push((shift(&at, 1, 0), *i, *am));
            }
            let mut out = (**b).clone();
            for (a, i, am) in args {
                out = Tm::App(Rc::new(out), Rc::new(a), i, am, crate::core::Pos::NONE);
            }
            let ident: Vec<Ent> = (0..=lvl).map(Ent::Dyn).collect();
            let inner = self.pe(&out, &ident, lvl + 1)?.tm();
            return Ok(R::D(Tm::Let(x.clone(), *m, ty.clone(), v.clone(), Rc::new(inner))));
        }
        let mut args = Vec::new();
        let mut all = matches!(head, R::S(_));
        for (a, i, m) in &spine {
            if *m == Mult::Zero {
                args.push((resid(a, env, lvl, 0), *i, *m));
                continue;
            }
            let r = self.pe(a, env, lvl)?;
            all &= matches!(r, R::S(_));
            args.push((r.tm(), *i, *m));
        }
        let mut out = head.tm();
        for (a, i, m) in args {
            out = Tm::App(Rc::new(out), Rc::new(a), i, m, crate::core::Pos::NONE);
        }
        // Everything known, and nothing the call reaches is kept for run
        // time (a `partial` function, `blackbox`): compute it. A value with
        // no term form is known as the call itself; a call that fails is not
        // known (§8.9): it stays runtime code, computed where it is written,
        // so a `let` of it stays a `let` and its error comes at the same
        // point.
        if all && closed(&out, 0) && self.g.computable(&out, &mut self.computable) {
            let erased = erase_types(&out);
            let ty = self.result_type(&out);
            return Ok(match self.compute_as(&erased, ty.as_ref()) {
                Ok(Some(v)) => R::S(v),
                Ok(None) => R::S(out),
                Err(why) => {
                    self.failure = Some(why);
                    R::D(out)
                }
            });
        }
        Ok(R::D(out))
    }

    /// Bind the arguments of an expansion: compile-time ones are known;
    /// runtime ones are `let`-bound unless they are variables.
    fn bind_args(
        &mut self,
        spine: &[(Rc<Tm>, crate::core::Icit, Mult)],
        env: &[Ent],
        lvl: usize,
        comptime: &[usize],
        what: &str,
        names: &[crate::core::Name],
    ) -> Res<(Vec<Ent>, Lets, usize)> {
        let mut ents = Vec::new();
        let mut lets = Vec::new();
        let mut l = lvl;
        for (k, (a, _, m)) in spine.iter().enumerate() {
            if *m == Mult::Zero {
                ents.push(Ent::Ty(resid(a, env, lvl, 0), lvl));
                continue;
            }
            // Earlier `let`s shift the argument's output context.
            self.failure = None;
            let r = self.pe(a, env, lvl)?;
            match r {
                R::S(s) => ents.push(Ent::Stat(s)),
                R::D(_) if comptime.contains(&k) => {
                    return Err(match self.failure.take() {
                        Some(why) => format!("an argument of `{what}` that must be known at compile time fails: {why}"),
                        None => format!("an argument of `{what}` that must be known at compile time isn't"),
                    });
                }
                R::D(Tm::Var(i)) => ents.push(Ent::Dyn(lvl - 1 - i)),
                R::D(d) => {
                    let x = names.get(k).cloned().unwrap_or_else(|| Rc::from("$a"));
                    lets.push((x, shift(&d, l - lvl, 0), *m));
                    ents.push(Ent::Dyn(l));
                    l += 1;
                }
            }
        }
        Ok((ents, lets, l))
    }

    fn expand(&mut self, d: DefId, spine: &[(Rc<Tm>, crate::core::Icit, Mult)], env: &[Ent], lvl: usize) -> Res<R> {
        let info = &self.g.defs[d.0 as usize];
        let name = info.name.to_string();
        // Marked in errors, each a diagnostic's note (§6 rule 8).
        let marked = crate::core::mark(crate::core::Marked::Def(d), &name);
        let comptime = info.comptime.clone();
        let ar = arity(&info.ty);
        let mut body = info.body.clone().ok_or_else(|| format!("`{marked}` has no body to expand"))?;
        if spine.len() < ar {
            return Err(format!("`{marked}` is not called with all its arguments"));
        }
        let mut binders = Vec::new();
        let mut ty = &info.ty;
        while let Tm::Pi(x, m, _, _, b, _) = ty {
            binders.push((x.clone(), *m));
            ty = b;
        }
        for _ in 0..ar {
            let Tm::Lam(_, _, _, b) = body else { return Err(format!("`{marked}` has an unexpected body")) };
            body = (*b).clone();
        }
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(format!("expanding `{marked}` nests too deeply: its compile-time arguments keep changing"));
        }
        let names: Vec<crate::core::Name> = binders.iter().map(|b| b.0.clone()).collect();
        let (ents, lets, l) = self.bind_args(spine, env, lvl, &comptime, &marked, &names)?;
        // The expansion's identity: the function and its compile-time
        // arguments (a known value by its hash).
        let key = format!("{}|{}", d.0, comptime.iter().map(|&k| format!("{:?}", stat_of(&ents[k]))).collect::<Vec<_>>().join("|"));
        // The name of the function it becomes, if it becomes one.
        let spec_name = |g: &Globals| {
            let shown: Vec<String> = comptime
                .iter()
                .map(|&k| match &ents[k] {
                    Ent::Stat(s) => crate::core::show(g, &[], s),
                    _ => "?".into(),
                })
                .collect();
            format!("{name}[{}]", shown.join(", "))
        };
        // Runtime arguments, in order: what a generated function takes.
        let runtime: Vec<usize> = (0..ar).filter(|k| !comptime.contains(k) && binders[*k].1 != Mult::Zero).collect();
        let call = |me: &mut Self, idx: usize| {
            let mut t = Tm::Def(DefId((me.g.defs.len() + idx) as u32));
            for &k in &runtime {
                let a = match &ents[k] {
                    Ent::Stat(s) => s.clone(),
                    Ent::Dyn(j) => Tm::Var(l - 1 - j),
                    Ent::Ty(s, at) => shift(s, l - at, 0),
                };
                t = Tm::App(Rc::new(t), Rc::new(a), crate::core::Icit::Expl, binders[k].1, crate::core::Pos::NONE);
            }
            t
        };
        let done = self.spec_ids.get(&key).is_some_and(|i| self.specs[*i].1.is_some());
        let r = if done || self.active.contains(&key) {
            // The same expansion again, inside itself (recursion on runtime
            // values): call the function it becomes (#570).
            self.wanted.insert(key.clone());
            let idx = {
                let g = self.g;
                self.spec_id(&key, || spec_name(g))
            };
            R::D(call(self, idx))
        } else {
            self.active.push(key.clone());
            let inlined = self.pe(&body, &ents[..ar], l);
            let r = if self.wanted.contains(&key) {
                // It recursed: generate one runtime function for these
                // compile-time arguments, with the runtime ones as parameters.
                let idx = {
                let g = self.g;
                self.spec_id(&key, || spec_name(g))
            };
                if self.specs[idx].1.is_none() {
                    let mut benv = Vec::new();
                    let mut j = 0;
                    for (k, (_, m)) in binders.iter().enumerate() {
                        if comptime.contains(&k) {
                            benv.push(ents[k].clone());
                        } else if *m == Mult::Zero {
                            benv.push(Ent::Ty(Tm::Error, 0));
                        } else {
                            benv.push(Ent::Dyn(j));
                            j += 1;
                        }
                    }
                    let mut fb = self.pe(&body, &benv, j)?.tm();
                    for &k in runtime.iter().rev() {
                        fb = Tm::Lam(binders[k].0.clone(), binders[k].1, crate::core::Icit::Expl, Rc::new(fb));
                    }
                    self.specs[idx].1 = Some(fb);
                }
                R::D(call(self, idx))
            } else {
                inlined?
            };
            self.active.pop();
            r
        };
        let r = self.apply_rest(r, &ents, spine, ar, l)?;
        self.depth -= 1;
        Ok(wrap_lets(r, lets))
    }

    /// `r` applied to the arguments after the first `n`, then staged (a
    /// lambda reduces).
    fn apply_rest(&mut self, r: R, ents: &[Ent], spine: &[(Rc<Tm>, crate::core::Icit, Mult)], n: usize, l: usize) -> Res<R> {
        if spine.len() <= n {
            return Ok(r);
        }
        let mut out = r.tm();
        for (e, (_, i, m)) in ents[n..].iter().zip(&spine[n..]) {
            let a = match e {
                Ent::Stat(s) => s.clone(),
                Ent::Dyn(k) => Tm::Var(l - 1 - k),
                Ent::Ty(s, at) => shift(s, l - at, 0),
            };
            out = Tm::App(Rc::new(out), Rc::new(a), *i, *m, crate::core::Pos::NONE);
        }
        let ident: Vec<Ent> = (0..l).map(Ent::Dyn).collect();
        self.pe(&out, &ident, l)
    }

    fn spec_id(&mut self, key: &str, name: impl FnOnce() -> String) -> usize {
        if let Some(i) = self.spec_ids.get(key) {
            return *i;
        }
        self.specs.push((name(), None));
        self.spec_ids.insert(key.to_string(), self.specs.len() - 1);
        self.specs.len() - 1
    }

    fn beta(&mut self, lam: &Tm, spine: &[(Rc<Tm>, crate::core::Icit, Mult)], env: &[Ent], lvl: usize) -> Res<R> {
        let mut body = lam.clone();
        let mut n = 0;
        let mut names = Vec::new();
        while let (Tm::Lam(x, _, _, b), true) = (&body, n < spine.len()) {
            names.push(x.clone());
            body = (**b).clone();
            n += 1;
        }
        // The lambda's body sees the output context too (its free variables).
        let outer: Vec<Ent> = (0..lvl).map(Ent::Dyn).collect();
        let (ents, lets, l) = self.bind_args(spine, env, lvl, &[], "a function", &names)?;
        let mut benv = outer;
        benv.extend(ents[..n].iter().cloned());
        let r = self.pe(&body, &benv, l)?;
        let r = self.apply_rest(r, &ents, spine, n, l)?;
        Ok(wrap_lets(r, lets))
    }

    fn case(&mut self, s: &Tm, c: &CaseTm, env: &[Ent], lvl: usize) -> Res<R> {
        let sr = self.pe(s, env, lvl)?;
        if let R::S(st) = &sr {
            let con = c.branches.first().map(|b| b.0);
            if let Some(v) = self.whnf(st).map(|v| match con {
                Some(con) => self.boxed(v, con),
                None => v,
            }) {
                // A known value picks its branch.
                let mut env2 = env.to_vec();
                match &v {
                    Tm::ConApp(con, args) => {
                        let np = self.g.arity_ty(self.g.cons[con.0 as usize].ty);
                        if let Some((_, _, b)) = c.branches.iter().find(|(bc, _, _)| bc == con) {
                            for a in &args[np..] {
                                env2.push(Ent::Stat(a.clone()));
                            }
                            return self.pe(b, &env2, lvl);
                        }
                    }
                    Tm::Lit(l) => {
                        if let Some((_, b)) = c.lits.iter().find(|(x, _)| lit_eq(x, l)) {
                            return self.pe(b, env, lvl);
                        }
                    }
                    _ => {}
                }
                if let Some(d) = &c.default {
                    return self.pe(d, env, lvl);
                }
            }
        }
        // Unknown: a runtime `match`, each branch staged.
        let st = sr.tm();
        let mut branches = Vec::new();
        for (con, n, b) in &c.branches {
            let mut env2 = env.to_vec();
            for k in 0..*n {
                env2.push(Ent::Dyn(lvl + k));
            }
            branches.push((*con, *n, self.pe(b, &env2, lvl + n)?.tm()));
        }
        let mut lits = Vec::new();
        for (l, b) in &c.lits {
            lits.push((l.clone(), self.pe(b, env, lvl)?.tm()));
        }
        let default = match &c.default {
            Some(d) => Some(self.pe(d, env, lvl)?.tm()),
            None => None,
        };
        Ok(R::D(Tm::Case(Rc::new(st), Rc::new(CaseTm { branches, lits, default, moot: Vec::new(), arms: Vec::new() }))))
    }
}

fn stat_of(e: &Ent) -> Option<&Tm> {
    match e {
        Ent::Stat(s) => Some(s),
        _ => None,
    }
}

fn wrap_lets(r: R, lets: Lets) -> R {
    if lets.is_empty() {
        return r;
    }
    let mut out = r.tm();
    for (x, v, m) in lets.into_iter().rev() {
        out = Tm::Let(x, m, Rc::new(Tm::Error), Rc::new(v), Rc::new(out));
    }
    R::D(out)
}

fn lit_eq(a: &Lit, b: &Lit) -> bool {
    match (a, b) {
        (Lit::Num(x), Lit::Num(y)) => x == y,
        (Lit::Big(x), Lit::Big(y)) => x == y,
        (Lit::Str(x), Lit::Str(y)) => x == y,
        (Lit::Bytes(x), Lit::Bytes(y)) => x == y,
        _ => false,
    }
}

fn arity(ty: &Tm) -> usize {
    let mut n = 0;
    let mut t = ty;
    while let Tm::Pi(_, _, _, _, b, _) = t {
        n += 1;
        t = b;
    }
    n
}

/// Replace erased arguments (types) by a placeholder, so a term whose value
/// arguments are all known is closed.
fn erase_types(t: &Tm) -> Tm {
    match t {
        Tm::App(f, a, i, m, at) => {
            let a = if *m == Mult::Zero { Tm::Univ(0) } else { (**a).clone() };
            Tm::App(Rc::new(erase_types(f)), Rc::new(a), *i, *m, *at)
        }
        _ => t.clone(),
    }
}

/// Substitute the environment into `t` (no evaluation), giving a term at
/// output level `lvl + depth` (`depth` binders inside `t` so far).
fn resid(t: &Tm, env: &[Ent], lvl: usize, depth: usize) -> Tm {
    match t {
        Tm::Var(i) if *i < depth => t.clone(),
        Tm::Var(i) => match env.get(env.len().wrapping_sub(1 + i - depth)) {
            Some(Ent::Stat(s)) => s.clone(),
            Some(Ent::Dyn(l)) => Tm::Var(lvl + depth - 1 - l),
            Some(Ent::Ty(s, at)) => shift(s, lvl + depth - at, 0),
            None => Tm::Error,
        },
        _ => t.map_sub(|x, n| resid(x, env, lvl, depth + n)),
    }
}

/// Add `by` to the free variables of `t` (those `>= cut`).
pub(crate) fn shift(t: &Tm, by: usize, cut: usize) -> Tm {
    if by == 0 {
        return t.clone();
    }
    match t {
        Tm::Var(i) if *i >= cut => Tm::Var(i + by),
        _ => t.map_sub(|x, n| shift(x, by, cut + n)),
    }
}

/// No variable of `t` reaches outside `depth` binders.
fn closed(t: &Tm, depth: usize) -> bool {
    match t {
        Tm::Var(i) => *i < depth,
        _ => t.all_sub(|x, n| closed(x, depth + n)),
    }
}

// ── printing staged code (`checkers stage`) ─────────────────────────────────

/// A staged definition, in Checkers-like layout. `extra` names the
/// generated functions (numbered after `g.defs`).
pub fn show_def(g: &Globals, name: &str, body: &Tm, extra: &[String]) -> String {
    // Generated functions print by name: make them outer variables.
    let body = &defs_to_vars(body, g.defs.len(), extra.len(), 0);
    let mut ns: Vec<crate::core::Name> = extra.iter().map(|e| Rc::from(e.as_str())).collect();
    let mut params = Vec::new();
    let mut t = body;
    while let Tm::Lam(x, m, _, b) = t {
        let x = fresh(&ns, x);
        if *m != Mult::Zero {
            params.push(x.to_string());
        }
        ns.push(x);
        t = b;
    }
    let mut out = format!("fn {name}");
    for p in &params {
        out += " ";
        out += p;
    }
    out += " =\n";
    block(g, &mut ns, t, 1, &mut out);
    out
}

fn fresh(ns: &[crate::core::Name], x: &crate::core::Name) -> crate::core::Name {
    let base = x.trim_start_matches('$');
    let base = if base.is_empty() { "x" } else { base };
    let mut cand: crate::core::Name = Rc::from(base);
    let mut k = 1;
    while ns.contains(&cand) && base != "_" {
        cand = Rc::from(format!("{base}{k}"));
        k += 1;
    }
    cand
}

fn block(g: &Globals, ns: &mut Vec<crate::core::Name>, t: &Tm, ind: usize, out: &mut String) {
    let pad = "    ".repeat(ind);
    match t {
        Tm::Let(x, m, _, v, b) => {
            let x = if *m == Mult::Zero { x.clone() } else { fresh(ns, x) };
            if *m != Mult::Zero {
                if x.as_ref() == "_" {
                    out.push_str(&format!("{pad}{}\n", crate::core::show(g, ns, v)));
                } else {
                    out.push_str(&format!("{pad}let {x} = {}\n", crate::core::show(g, ns, v)));
                }
            }
            ns.push(x);
            block(g, ns, b, ind, out);
            ns.pop();
        }
        Tm::Case(s, c) => {
            let wk = &g.well_known;
            let arm = |con: Option<ConId>| c.branches.iter().find(|b| Some(b.0) == con).map(|b| &b.2);
            if let (Some(tb), Some(fb), 2) = (arm(wk.true_con), arm(wk.false_con), c.branches.len()) {
                out.push_str(&format!("{pad}if {}\n", crate::core::show(g, ns, s)));
                block(g, ns, tb, ind + 1, out);
                out.push_str(&format!("{pad}else\n"));
                block(g, ns, fb, ind + 1, out);
                return;
            }
            out.push_str(&format!("{pad}match {}\n", crate::core::show(g, ns, s)));
            for (con, n, b) in &c.branches {
                let ci = &g.cons[con.0 as usize];
                let mut names = Vec::new();
                for k in 0..*n {
                    let f = ci.fields.get(k).map(|f| f.0.clone()).unwrap_or_else(|| Rc::from("x"));
                    let x = fresh(ns, &f);
                    ns.push(x.clone());
                    names.push((x, ci.fields.get(k).map(|f| f.2)));
                }
                let shown: Vec<String> = names
                    .iter()
                    .filter(|(_, i)| *i != Some(crate::core::Icit::Impl))
                    .map(|(x, _)| x.to_string())
                    .collect();
                let pat = if Some(*con) == wk.cons && shown.len() == 2 {
                    format!("{} :: {}", shown[0], shown[1])
                } else if Some(*con) == wk.nil {
                    "[]".to_string()
                } else if shown.is_empty() {
                    ci.name.to_string()
                } else {
                    format!("{} {}", ci.name, shown.join(" "))
                };
                out.push_str(&format!("{pad}    {pat} ->\n"));
                block(g, ns, b, ind + 2, out);
                ns.truncate(ns.len() - n);
            }
            for (l, b) in &c.lits {
                let lt = crate::core::show(g, ns, &Tm::Lit(l.clone()));
                out.push_str(&format!("{pad}    {lt} ->\n"));
                block(g, ns, b, ind + 2, out);
            }
            if let Some(d) = &c.default {
                out.push_str(&format!("{pad}    _ ->\n"));
                block(g, ns, d, ind + 2, out);
            }
        }
        _ => out.push_str(&format!("{pad}{}\n", crate::core::show(g, ns, t))),
    }
}

/// Replace references to generated functions by variables bound outside
/// everything (`n` of them, the first outermost).
fn defs_to_vars(t: &Tm, base: usize, n: usize, depth: usize) -> Tm {
    match t {
        Tm::Def(d) if (d.0 as usize) >= base => Tm::Var(depth + n - 1 - (d.0 as usize - base)),
        Tm::Var(i) if *i >= depth => Tm::Var(i + n),
        _ => t.map_sub(|x, k| defs_to_vars(x, base, n, depth + k)),
    }
}

/// A static tuple's components, flattened: a last component that is a tuple
/// of two or more is its components (#673).
fn flat_tuple(mut xs: Vec<Tm>) -> Vec<Tm> {
    while xs.len() >= 2 {
        match xs.last() {
            Some(Tm::Tuple(ys)) if ys.len() >= 2 => {
                let ys = ys.clone();
                xs.pop();
                xs.extend(ys);
            }
            _ => break,
        }
    }
    xs
}
