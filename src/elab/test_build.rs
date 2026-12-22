//! `ckc build --tests` (§17): a program of a module's tests. Its `main` is
//! `std.testing.run` given each test: how to make its inputs from their
//! types, how to show them, and how to run it on them. The inputs' makers
//! are generated here from the types' structure, one generic generator for
//! each type (`$make.T`, given a generator for each of its type
//! parameters), as core terms: the elaborator has checked that each input's
//! type can be made (`Elab::unmade`). Nothing here is checked or proved: it
//! is the compiler's own code, built from what was.

use super::*;
use crate::core::{Env, Pos};

/// The standard library's definitions the tests' program is made of.
struct Std {
    just: DefId,
    bind: DefId,
    guard: DefId,
    such_that: DefId,
    smaller: DefId,
    one_of: DefId,
    int: DefId,
    string: DefId,
    list: DefId,
    array: DefId,
    all_list: DefId,
    all_array: DefId,
    make: DefId,
    verdict: DefId,
    verdict_of: DefId,
    skip: DefId,
    run: DefId,
    debug: DefId,
    concat: DefId,
    source: TyId,
    draws: TyId,
    caps: ConId,
}

/// What a test's program is made of, being built.
pub struct Build<'e> {
    e: &'e mut Elab,
    std: Std,
    /// Each type's generator, made or to be made.
    makers: HashMap<TyId, DefId>,
    todo: Vec<TyId>,
    /// Each type's check of the refinements its parameters bring (a
    /// result's, §17.1), made or to be made.
    checkers: HashMap<TyId, DefId>,
    check_todo: Vec<TyId>,
}

fn app(f: Tm, a: Tm) -> Tm {
    Tm::App(Rc::new(f), Rc::new(a), Icit::Expl, Mult::Many, Pos::NONE)
}

fn app_ty(f: Tm, a: Tm) -> Tm {
    Tm::App(Rc::new(f), Rc::new(a), Icit::Impl, Mult::Zero, Pos::NONE)
}

fn apps(f: Tm, args: impl IntoIterator<Item = Tm>) -> Tm {
    args.into_iter().fold(f, app)
}

fn lam(x: &str, body: Tm) -> Tm {
    Tm::Lam(Rc::from(x), Mult::Many, Icit::Expl, Rc::new(body))
}

fn var(depth: usize, level: usize) -> Tm {
    Tm::Var(depth - 1 - level)
}

fn string(s: &str) -> Tm {
    Tm::Lit(Lit::Str(Rc::from(s)))
}

impl Elab {
    fn testing_def(&self, module: &str, name: &str) -> Result<DefId, Text> {
        self.g
            .defs
            .iter()
            .position(|d| *d.module == *module && *d.name == *name)
            .map(|i| DefId(i as u32))
            .ok_or_else(|| text!("the standard library has no `{}`", verbatim(format!("{module}.{name}"))))
    }

    fn testing_ty(&self, module: &str, name: &str) -> Result<TyId, Text> {
        self.g
            .tys
            .iter()
            .position(|t| *t.module == *module && *t.name == *name)
            .map(|i| TyId(i as u32))
            .ok_or_else(|| text!("the standard library has no `{}`", verbatim(format!("{module}.{name}"))))
    }

    /// The program of module `user`'s tests: its `main`. `Err` holds what
    /// the standard library lacks.
    pub fn test_program(&mut self, user: &str) -> Result<DefId, Text> {
        let t = "std.testing";
        let std = Std {
            just: self.testing_def(t, "just")?,
            bind: self.testing_def(t, "bind")?,
            guard: self.testing_def(t, "guard")?,
            such_that: self.testing_def(t, "such_that")?,
            smaller: self.testing_def(t, "smaller")?,
            one_of: self.testing_def(t, "one_of")?,
            int: self.testing_def(t, "int")?,
            string: self.testing_def(t, "string")?,
            list: self.testing_def(t, "list")?,
            array: self.testing_def(t, "array")?,
            all_list: self.testing_def(t, "all_list")?,
            all_array: self.testing_def(t, "all_array")?,
            make: self.testing_def(t, "make")?,
            verdict: self.testing_def(t, "verdict")?,
            verdict_of: self.testing_def(t, "verdict_of")?,
            skip: self.testing_def(t, "skip")?,
            run: self.testing_def(t, "run")?,
            debug: self
                .g
                .defs
                .iter()
                .position(|d| &*d.module == "std.string" && &*d.name == "debug" && d.body.is_none())
                .map(|i| DefId(i as u32))
                .ok_or_else(|| text!("the standard library has no `std.string.debug`"))?,
            concat: self.testing_def("std.string", "concat")?,
            source: self.testing_ty(t, "Source")?,
            draws: self.testing_ty(t, "Draws")?,
            caps: {
                let c = self.testing_ty(t, "Caps")?;
                self.g.tys[c.0 as usize].ctors[0]
            },
        };
        let saved = self.cur.clone();
        self.cur = user.to_string();
        let mut b = Build { e: self, std, makers: HashMap::new(), todo: Vec::new(), checkers: HashMap::new(), check_todo: Vec::new() };
        let r = b.program(user);
        self.cur = saved;
        r
    }
}

impl Build<'_> {
    fn wk(&self) -> &WellKnown {
        &self.e.g.well_known
    }

    fn eval(&self, env: &[Val], t: &Tm) -> Val {
        without_delta(&self.e.g, || eval(&self.e.g, &Env::from(env.to_vec()), t))
    }

    fn quote(&self, depth: usize, v: &Val) -> Tm {
        without_delta(&self.e.g, || quote(&self.e.g, depth, v))
    }

    fn nat_ty(&self) -> Tm {
        self.wk().nat.map(Tm::Def).unwrap_or(Tm::Error)
    }

    fn int_ty(&self) -> Tm {
        self.wk().int.map(|t| Tm::TyConApp(t, Vec::new())).unwrap_or(Tm::Error)
    }

    fn option(&self, a: Tm) -> Tm {
        self.wk().option.map(|t| Tm::TyConApp(t, vec![a])).unwrap_or(Tm::Error)
    }

    fn pair_ty(&self, a: Tm, b: Tm) -> Tm {
        self.wk().pair.map(|t| Tm::TyConApp(t, vec![a, b])).unwrap_or(Tm::Error)
    }

    fn unit_ty(&self) -> Tm {
        self.wk().unit.map(|t| Tm::TyConApp(t, Vec::new())).unwrap_or(Tm::Error)
    }

    fn unit(&self) -> Tm {
        self.wk().unit_con.map(|c| Tm::ConApp(c, Vec::new())).unwrap_or(Tm::Error)
    }

    fn pair(&self, a_ty: Tm, b_ty: Tm, a: Tm, b: Tm) -> Tm {
        self.wk().pair_con.map(|c| Tm::ConApp(c, vec![a_ty, b_ty, a, b])).unwrap_or(Tm::Error)
    }

    fn some(&self, ty: Tm, x: Tm) -> Tm {
        self.wk().some.map(|c| Tm::ConApp(c, vec![ty, x])).unwrap_or(Tm::Error)
    }

    fn none(&self, ty: Tm) -> Tm {
        self.wk().none.map(|c| Tm::ConApp(c, vec![ty])).unwrap_or(Tm::Error)
    }

    /// A list of `items`, of elements of type `ty`.
    fn list_of(&self, ty: &Tm, items: Vec<Tm>) -> Tm {
        let (Some(nil), Some(cons)) = (self.wk().nil, self.wk().cons) else { return Tm::Error };
        items.into_iter().rev().fold(Tm::ConApp(nil, vec![ty.clone()]), |rest, x| Tm::ConApp(cons, vec![ty.clone(), x, rest]))
    }

    /// `if c then t else f`.
    fn ite(&self, c: Tm, t: Tm, f: Tm) -> Tm {
        let (Some(tc), Some(fc)) = (self.wk().true_con, self.wk().false_con) else { return Tm::Error };
        Tm::Case(Rc::new(c), Rc::new(CaseTm { branches: vec![(fc, 0, f), (tc, 0, t)], lits: vec![], default: None, moot: Vec::new(), arms: Vec::new(), names: Default::default() }))
    }

    /// The type of a generator of `a` (a type at `depth`), at `depth`.
    fn draw_ty(&self, a: &Val, depth: usize) -> Tm {
        let src = Tm::TyConApp(self.std.source, Vec::new());
        let draws = Tm::TyConApp(self.std.draws, Vec::new());
        let result = self.option(self.pair_ty(self.quote(depth + 3, a), draws.clone()));
        let pi = |x: &str, d: Tm, c: Tm| Tm::Pi(Rc::from(x), Mult::Many, Icit::Expl, Rc::new(d), Rc::new(c), false);
        pi("size", self.nat_ty(), pi("src", src, pi("drawn", draws, result)))
    }

    /// `f` at the type arguments `tys` (values, quoted at `depth`).
    fn at_types(&self, f: DefId, tys: &[&Val], depth: usize) -> Tm {
        tys.iter().fold(Tm::Def(f), |t, a| app_ty(t, self.quote(depth, a)))
    }

    /// The generator of type `v` at `depth`: `gens` gives the level of the
    /// generator of each type parameter in scope, by the parameter's level.
    /// `range`: constant bounds known of it beyond its type's (a test's
    /// preconditions').
    fn maker(&mut self, v: &Val, depth: usize, gens: &HashMap<usize, usize>, range: Option<crate::range::Range>) -> Tm {
        let g = &self.e.g;
        let mut v = force_meta(g, v.clone());
        // Refinements: the base type's values that meet their predicates.
        let mut links: Vec<(DefId, Vec<Val>)> = Vec::new();
        loop {
            if let Some(link) = self.e.refined_alias(&v) {
                links.push(link);
            }
            match unfold(&self.e.g, &v) {
                Some(u) => v = force_meta(&self.e.g, u),
                None => break,
            }
        }
        let wk = self.wk().clone();
        let base = match &v {
            Val::TyCon(t, _) if Some(*t) == wk.int => {
                // The constant bounds its predicates give.
                let mut r = range.unwrap_or(crate::range::Range::ANY);
                for (d, _) in &links {
                    for p in self.e.alias_preds.get(d).into_iter().flatten() {
                        r = r.meet(super::interval::subject_range(&p.tm, 0, &|t| self.e.constant(t)));
                    }
                }
                let int = self.int_ty();
                let bound = |b: Option<i128>| match b {
                    Some(n) => self.some(int.clone(), Tm::Lit(Lit::int(n.into()))),
                    None => self.none(int.clone()),
                };
                apps(Tm::Def(self.std.int), [bound(r.lo), bound(r.hi)])
            }
            Val::TyCon(t, _) if Some(*t) == wk.string => Tm::Def(self.std.string),
            Val::TyCon(t, args) if (Some(*t) == wk.array || Some(*t) == wk.list) && args.len() == 1 => {
                let f = if Some(*t) == wk.array { self.std.array } else { self.std.list };
                let elem = self.maker(&args[0], depth, gens, None);
                app(self.at_types(f, &[&args[0]], depth), elem)
            }
            Val::TyCon(t, args) => {
                let t = *t;
                let def = self.maker_def(t);
                let ti = &self.e.g.tys[t.0 as usize];
                let kinds: Vec<bool> = ti.params.iter().map(|(_, ty)| matches!(ty, Tm::Univ(_))).collect();
                let mut call = Tm::Def(def);
                for (a, ty_param) in args.iter().zip(&kinds) {
                    call = if *ty_param { app_ty(call, self.quote(depth, a)) } else { Tm::App(Rc::new(call), Rc::new(self.quote(depth, a)), Icit::Impl, Mult::Many, Pos::NONE) };
                }
                let args = args.clone();
                for (a, ty_param) in args.iter().zip(&kinds) {
                    if *ty_param {
                        let m = self.maker(a, depth, gens, None);
                        call = app(call, m);
                    }
                }
                call
            }
            Val::Neutral(Head::Var(l), sp) if sp.is_empty() => match gens.get(l) {
                Some(gl) => var(depth, *gl),
                None => Tm::Error,
            },
            _ => Tm::Error,
        };
        // Each predicate, from the outermost alias's in.
        let mut out = base;
        let ty = self.quote(depth, &v);
        for (d, args) in links.into_iter().rev() {
            for p in self.e.alias_preds.get(&d).cloned().into_iter().flatten() {
                let mut env = args.clone();
                env.push(Val::var(depth));
                let body = self.quote(depth + 1, &self.eval(&env, &p.tm));
                let f = app_ty(Tm::Def(self.std.such_that), ty.clone());
                out = apps(f, [lam("x", body), out]);
            }
        }
        out
    }

    /// The generator of type `t`, made once.
    fn maker_def(&mut self, t: TyId) -> DefId {
        if let Some(d) = self.makers.get(&t) {
            return *d;
        }
        let name = format!("$make.{}", self.e.g.tys[t.0 as usize].name);
        let d = self.e.new_def(&name);
        self.e.g.defs[d.0 as usize].opaque = true;
        self.makers.insert(t, d);
        self.todo.push(t);
        d
    }

    /// The types each type's fields mention (through their arguments too).
    fn mentioned(&self, t: &Tm, out: &mut Vec<TyId>) {
        let mut todo = vec![t.clone()];
        while let Some(t) = todo.pop() {
            if let Tm::TyConApp(id, _) | Tm::TyCon(id) = &t {
                out.push(*id);
            }
            t.each_sub(|s, _| todo.push(s.clone()));
        }
    }

    /// The types `t`'s values hold, itself included if recursive.
    fn reaches(&self, t: TyId) -> HashSet<TyId> {
        let mut seen = HashSet::new();
        let mut todo = vec![t];
        while let Some(u) = todo.pop() {
            for c in &self.e.g.tys[u.0 as usize].ctors {
                for f in &self.e.g.cons[c.0 as usize].fields {
                    let mut ms = Vec::new();
                    self.mentioned(&f.3, &mut ms);
                    for m in ms {
                        if seen.insert(m) {
                            todo.push(m);
                        }
                    }
                }
            }
        }
        seen
    }

    /// The body of type `t`'s generator: its parameters (implicit), a
    /// generator for each type parameter, then one of its constructors, with
    /// their fields made in order, and its invariants met.
    fn fill_maker(&mut self, t: TyId) {
        let def = self.makers[&t];
        let ti = &self.e.g.tys[t.0 as usize];
        let params: Vec<(Name, Tm)> = ti.params.clone();
        let ctors = ti.ctors.clone();
        let n = params.len();
        let kinds: Vec<bool> = params.iter().map(|(_, ty)| matches!(ty, Tm::Univ(_))).collect();
        let ty_params: Vec<usize> = (0..n).filter(|k| kinds[*k]).collect();
        // Levels: the parameters, then their generators.
        let mut gens = HashMap::new();
        for (j, k) in ty_params.iter().enumerate() {
            gens.insert(*k, n + j);
        }
        let depth = n + ty_params.len();
        let param_vals: Vec<Val> = (0..n).map(Val::var).collect();
        let self_ty = Val::TyCon(t, Rc::from(param_vals.clone()));
        // Which of its types hold `t` again: their fields make it smaller.
        let mut alts_simple = Vec::new();
        let mut alts_rec = Vec::new();
        for c in ctors {
            let ci = &self.e.g.cons[c.0 as usize];
            let fields = ci.fields.clone();
            let mut recursive = 0;
            for f in &fields {
                let mut ms = Vec::new();
                self.mentioned(&f.3, &mut ms);
                if ms.iter().any(|m| *m == t || self.reaches(*m).contains(&t)) {
                    recursive += 1;
                }
            }
            let mut alt = self.fields_maker(c, &fields, &param_vals, depth, &gens, &self_ty);
            if recursive > 0 {
                let f = app_ty(Tm::Def(self.std.smaller), self.quote(depth, &self_ty));
                alt = apps(f, [Tm::Lit(Lit::Num(recursive)), alt]);
                alts_rec.push(alt);
            } else {
                alts_simple.push(alt);
            }
        }
        let draw = self.draw_ty(&self_ty, depth);
        let simple = alts_simple.clone();
        let all: Vec<Tm> = alts_simple.into_iter().chain(alts_rec).collect();
        let f = app_ty(Tm::Def(self.std.one_of), self.quote(depth, &self_ty));
        let chosen = apps(f, [self.list_of(&draw, simple), self.list_of(&draw, all)]);
        // A function of the size, the source and the choices, never a
        // constant: a recursive type's generator mentions itself.
        let chosen = crate::core::rename_free(&chosen, 0, &|v| v + 3);
        let mut body = lam("size", lam("src", lam("drawn", apps(chosen, [Tm::Var(2), Tm::Var(1), Tm::Var(0)]))));
        // The generators' binders, then the parameters'.
        let mut ty = self.draw_ty(&self_ty, depth);
        for (j, k) in ty_params.iter().enumerate().rev() {
            let d = n + j;
            body = lam(&format!("make_{}", params[*k].0), body);
            ty = Tm::Pi(Rc::from(format!("make_{}", params[*k].0)), Mult::Many, Icit::Expl, Rc::new(self.draw_ty(&Val::var(*k), d)), Rc::new(ty), false);
        }
        for k in (0..n).rev() {
            let m = if kinds[k] { Mult::Zero } else { Mult::Many };
            body = Tm::Lam(params[k].0.clone(), m, Icit::Impl, Rc::new(body));
            ty = Tm::Pi(params[k].0.clone(), m, Icit::Impl, Rc::new(params[k].1.clone()), Rc::new(ty), false);
        }
        let info = &mut self.e.g.defs[def.0 as usize];
        info.body = Some(body);
        info.ty = ty;
    }

    /// The generator of constructor `c`'s values: its fields, each made in
    /// turn (a field's type may mention the fields before it), then its
    /// invariants checked.
    fn fields_maker(&mut self, c: ConId, fields: &[(Name, Mult, Icit, Tm)], params: &[Val], depth: usize, gens: &HashMap<usize, usize>, self_ty: &Val) -> Tm {
        let mut env: Vec<Val> = params.to_vec();
        self.fields_from(c, fields, 0, &mut env, depth, gens, self_ty)
    }

    #[allow(clippy::too_many_arguments)]
    fn fields_from(&mut self, c: ConId, fields: &[(Name, Mult, Icit, Tm)], k: usize, env: &mut Vec<Val>, depth: usize, gens: &HashMap<usize, usize>, self_ty: &Val) -> Tm {
        let ty = self.quote(depth, self_ty);
        if k == fields.len() {
            // Every field made: the constructor, if its invariants hold.
            let args: Vec<Tm> = env.iter().map(|v| self.quote(depth, v)).collect();
            let value = Tm::ConApp(c, args);
            let mut ok: Option<Tm> = None;
            for p in self.e.con_invs.get(&c).cloned().into_iter().flatten() {
                let cond = self.quote(depth, &self.eval(env, &p.tm));
                ok = Some(match ok {
                    None => cond,
                    Some(o) => self.ite(o, cond, Tm::ConApp(self.wk().false_con.unwrap_or(c), Vec::new())),
                });
            }
            return match ok {
                None => apps(app_ty(Tm::Def(self.std.just), ty), [value]),
                Some(ok) => apps(app_ty(Tm::Def(self.std.guard), ty), [ok, value]),
            };
        }
        let fty = self.eval(env, &fields[k].3);
        let maker = self.maker(&fty, depth, gens, None);
        env.push(Val::var(depth));
        let rest = self.fields_from(c, fields, k + 1, env, depth + 1, gens, self_ty);
        env.pop();
        let f = app_ty(app_ty(Tm::Def(self.std.bind), self.quote(depth, &fty)), ty);
        apps(f, [maker, lam(&fields[k].0, rest)])
    }

    /// The program: `main args sys` is `std.testing.run` given the tests.
    fn program(&mut self, user: &str) -> Result<DefId, Text> {
        let tests: Vec<DefId> = self.e.tests.iter().filter(|(m, _, _)| m == user).map(|(_, d, _)| *d).collect();
        let test_ty = self.e.testing_ty("std.testing", "Test")?;
        let mut made = Vec::new();
        for t in tests {
            made.push(self.test(t)?);
        }
        while let Some(t) = self.todo.pop() {
            self.fill_maker(t);
        }
        while let Some(t) = self.check_todo.pop() {
            self.fill_checker(t);
        }
        // Each test's key: what its code reaches.
        let made: Vec<Tm> = made.into_iter().map(|(t, mk)| mk(self.key(&t))).collect();
        let list = self.list_of(&Tm::TyConApp(test_ty, Vec::new()), made);
        // `main` takes the arguments and the system: under two binders.
        let list = crate::core::rename_free(&list, 0, &|v| v + 2);
        let body = lam("args", lam("sys", apps(Tm::Def(self.std.run), [list, var(2, 0), var(2, 1)])));
        let run_ty = self.e.g.defs[self.std.run.0 as usize].ty.clone();
        let ty = match run_ty {
            Tm::Pi(_, _, _, _, rest, _) => crate::core::rename_free(&rest, 0, &|v| v.saturating_sub(1)),
            _ => Tm::Error,
        };
        let main = self.e.new_def("$tests");
        let info = &mut self.e.g.defs[main.0 as usize];
        info.body = Some(body);
        info.ty = ty;
        info.opaque = true;
        Ok(main)
    }

    /// Test `d`'s record but for its key: the code its key is of (its
    /// case), and the record given the key.
    #[allow(clippy::type_complexity)]
    fn test(&mut self, d: DefId) -> Result<(Tm, Box<dyn Fn(String) -> Tm>), Text> {
        let spec = self.e.specs.get(&d).cloned().ok_or_else(|| text!("a test without a signature"))?;
        let ty = self.e.g.defs[d.0 as usize].ty.clone();
        let name = self.e.g.defs[d.0 as usize].name.to_string();
        // Its binders and result, from its type.
        let mut binders: Vec<(Name, Mult, Icit, Tm)> = Vec::new();
        let mut rest = ty;
        while let Tm::Pi(x, m, i, a, b, _) = rest {
            binders.push((x, m, i, (*a).clone()));
            rest = (*b).clone();
        }
        let result = rest;
        if binders.iter().any(|b| b.2 != Icit::Expl) {
            return Err(text!("test `{}` has implicit parameters", self.e.named_def(d)));
        }
        let n = binders.len();
        let bounds = self.e.signature_bounds(&binders, &result, &spec.preds);
        let caps: Vec<Option<&'static str>> = binders
            .iter()
            .enumerate()
            .map(|(k, b)| {
                let env: Vec<Val> = (0..k).map(Val::var).collect();
                let v = self.eval(&env, &b.3);
                self.e.capability_of(&v).map(|(_, _, n)| n)
            })
            .collect();
        let inputs: Vec<usize> = (0..n).filter(|k| caps[*k].is_none()).collect();
        // Inputs: made in order, then the tuple `(a, (b, ()))`. Level of
        // binder `k`'s value while making: its own λ's.
        let inputs_term = {
            let mut vals: Vec<Val> = (0..n).map(|_| Val::Error).collect();
            self.inputs_from(&binders, &inputs, &bounds, 0, 0, &mut vals)
        };
        // Showing them: `a = 1, b = [2]`, each input bound by a `let`.
        let show = {
            let mut depth = 1;
            let mut parts = Vec::new();
            let mut env: Vec<Val> = (0..n).map(|_| Val::Error).collect();
            let mut values = Vec::new();
            for (j, k) in inputs.iter().enumerate() {
                values.push((*k, self.proj(var(depth, 0), j)));
                env[*k] = Val::var(depth);
                depth += 1;
            }
            for (j, k) in inputs.iter().enumerate() {
                if j > 0 {
                    parts.push(string(", "));
                }
                parts.push(string(&format!("{} = ", binders[*k].0)));
                let ty = self.eval(&env[..*k], &binders[*k].3);
                parts.push(app(app_ty(Tm::Def(self.std.debug), self.quote(depth, &ty)), var(depth, 1 + j)));
            }
            let s = self.wk().string.map(|t| Tm::TyConApp(t, Vec::new())).unwrap_or(Tm::Error);
            let mut body = app(Tm::Def(self.std.concat), self.list_of(&s, parts));
            for (j, (k, value)) in values.into_iter().enumerate().rev() {
                let kty = self.quote(1 + j, &self.eval(&env[..k], &binders[k].3));
                body = Tm::Let(binders[k].0.clone(), Mult::Many, Rc::new(kty), Rc::new(value), Rc::new(body));
            }
            lam("inputs", body)
        };
        // Running: the binders bound (inputs from the tuple, capabilities
        // from the record), the preconditions checked, the test called, the
        // postconditions checked of its result.
        let run = {
            let mut depth = 2; // inputs, caps
            let mut lets: Vec<Tm> = Vec::new();
            for (k, cap) in caps.iter().enumerate() {
                let value = match cap {
                    Some(cap) => {
                        // `Caps`'s field of the capability's type: `fs` for `Fs`.
                        let fields = &self.e.g.cons[self.std.caps.0 as usize].fields;
                        let field = fields.iter().position(|f| f.0.eq_ignore_ascii_case(cap)).ok_or_else(|| text!("`std.testing.Caps` has no `{}`", field_named(cap)))?;
                        Tm::Field(Rc::new(var(depth, 1)), self.std.caps, field, Pos::NONE)
                    }
                    None => {
                        let j = inputs.iter().position(|i| *i == k).unwrap_or(0);
                        self.proj(var(depth, 0), j)
                    }
                };
                lets.push(value);
                depth += 1;
            }
            // The binders' values: levels 2.. .
            let env: Vec<Val> = (0..n).map(|k| Val::var(2 + k)).collect();
            let call = apps(Tm::Def(d), (0..n).map(|k| var(depth, 2 + k)));
            let rv = self.eval(&env, &result);
            let io = matches!(force(&self.e.g, rv.clone()), Val::TyCon(t, _) if Some(t) == self.wk().io);
            let posts: Vec<&super::Pred> = spec.preds.iter().filter(|p| p.is_post).collect();
            let verdict = if io {
                // What the action gives, and its type's predicates.
                let Val::TyCon(_, a) = force(&self.e.g, rv.clone()) else { unreachable!() };
                let a = a[0].clone();
                let check = self.checker(&a, depth + 1, &HashMap::new(), true);
                let ok = self.all_of(check.map(|c| app(c, Tm::Var(0))).into_iter().collect());
                let f = app_ty(Tm::Def(self.std.verdict_of), self.quote(depth, &a));
                apps(f, [call, lam("given", ok)])
            } else {
                let mut env_r = env.clone();
                env_r.push(Val::var(depth));
                let mut checks: Vec<Tm> = posts.iter().map(|p| self.quote(depth + 1, &self.eval(&env_r, &p.tm))).collect();
                checks.extend(self.checker(&rv, depth + 1, &HashMap::new(), true).map(|c| app(c, Tm::Var(0))));
                let ok = self.all_of(checks);
                Tm::Let(Rc::from("result"), Mult::Many, Rc::new(self.quote(depth, &rv)), Rc::new(call), Rc::new(app(Tm::Def(self.std.verdict), ok)))
            };
            // Predicates are over the binders and the result, which a
            // precondition doesn't mention.
            let mut env_pre = env.clone();
            env_pre.push(Val::Error);
            let pres: Vec<Tm> = spec.preds.iter().filter(|p| !p.is_post && p.alias.is_none()).map(|p| self.quote(depth, &self.eval(&env_pre, &p.tm))).collect();
            let mut body = if pres.is_empty() { verdict } else { self.ite(self.all_of(pres), verdict, Tm::Def(self.std.skip)) };
            for k in (0..n).rev() {
                let kty = self.quote(2 + k, &self.eval(&env[..k], &binders[k].3));
                body = Tm::Let(binders[k].0.clone(), Mult::Many, Rc::new(kty), Rc::new(lets[k].clone()), Rc::new(body));
            }
            lam("inputs", lam("caps", body))
        };
        // The tuple's type, for `make`'s type parameter, which is only
        // passed on: its parts' types where they mention no input.
        let tuple = {
            let mut t = self.unit_ty();
            for k in inputs.iter().rev() {
                let v = self.eval(&(0..*k).map(|_| Val::Error).collect::<Vec<_>>(), &binders[*k].3);
                let q = self.quote(0, &v);
                let q = if mentions_error(&q) { Tm::Univ(0) } else { q };
                t = self.pair_ty(q, t);
            }
            t
        };
        let make = self.std.make;
        let once = if inputs.is_empty() { self.wk().true_con } else { self.wk().false_con };
        let once = once.map(|c| Tm::ConApp(c, Vec::new())).unwrap_or(Tm::Error);
        let case = apps(app_ty(Tm::Def(make), tuple.clone()), [string(&name), string(""), once.clone(), inputs_term.clone(), show.clone(), run.clone()]);
        let built = move |key: String| apps(app_ty(Tm::Def(make), tuple.clone()), [string(&name), string(&key), once.clone(), inputs_term.clone(), show.clone(), run.clone()]);
        Ok((case, Box::new(built)))
    }

    /// Component `j` of a tuple `(a, (b, ()))`.
    fn proj(&self, t: Tm, j: usize) -> Tm {
        let Some(pc) = self.wk().pair_con else { return Tm::Error };
        let mut t = t;
        for _ in 0..j {
            t = Tm::Field(Rc::new(t), pc, 1, Pos::NONE);
        }
        Tm::Field(Rc::new(t), pc, 0, Pos::NONE)
    }

    /// The generator of the inputs from the `i`th on, at `depth`; `vals`
    /// holds the earlier inputs' values.
    fn inputs_from(&mut self, binders: &[(Name, Mult, Icit, Tm)], inputs: &[usize], bounds: &[Option<crate::range::Range>], i: usize, depth: usize, vals: &mut Vec<Val>) -> Tm {
        if i == inputs.len() {
            // The tuple of every input.
            let mut tuple = self.unit();
            let mut tuple_ty = self.unit_ty();
            for k in inputs.iter().rev() {
                let ty = self.quote(depth, &self.eval(&vals[..*k], &binders[*k].3));
                tuple = self.pair(ty.clone(), tuple_ty.clone(), self.quote(depth, &vals[*k]), tuple);
                tuple_ty = self.pair_ty(ty, tuple_ty);
            }
            return apps(app_ty(Tm::Def(self.std.just), tuple_ty), [tuple]);
        }
        let k = inputs[i];
        let ty = self.eval(&vals[..k], &binders[k].3);
        let m = self.maker(&ty, depth, &HashMap::new(), bounds.get(k).copied().flatten());
        vals[k] = Val::var(depth);
        let rest = self.inputs_from(binders, inputs, bounds, i + 1, depth + 1, vals);
        // The type of the rest: the tuple of every input.
        let mut tuple_ty = self.unit_ty();
        for j in inputs.iter().rev() {
            let jt = self.quote(depth, &self.eval(&vals[..*j], &binders[*j].3));
            tuple_ty = self.pair_ty(jt, tuple_ty);
        }
        let f = app_ty(app_ty(Tm::Def(self.std.bind), self.quote(depth, &ty)), tuple_ty);
        apps(f, [m, lam(&binders[k].0, rest)])
    }

    /// A check that a value of type `v` meets the refinements in its type,
    /// at any depth, as a function to `Bool` at `depth`; `None` if there is
    /// nothing to check. `gens` gives the level of the check of each type
    /// parameter in scope; `preds`: whether `v`'s own refinements are checked
    /// (a field's, declared in its type, hold by construction: only what
    /// its type's parameters bring is checked).
    fn checker(&mut self, v: &Val, depth: usize, gens: &HashMap<usize, usize>, preds: bool) -> Option<Tm> {
        let mut v = force_meta(&self.e.g, v.clone());
        let mut links: Vec<(DefId, Vec<Val>)> = Vec::new();
        loop {
            if let Some(link) = self.e.refined_alias(&v) {
                links.push(link);
            }
            match unfold(&self.e.g, &v) {
                Some(u) => v = force_meta(&self.e.g, u),
                None => break,
            }
        }
        let wk = self.wk().clone();
        // Under `\x ->`: the value at level `depth`.
        let inner = depth + 1;
        let base: Option<Tm> = match force(&self.e.g, v.clone()) {
            Val::TyCon(t, args) if (Some(t) == wk.array || Some(t) == wk.list) && args.len() == 1 => {
                let f = if Some(t) == wk.array { self.std.all_array } else { self.std.all_list };
                self.checker(&args[0], inner, gens, preds).map(|c| app(app(self.at_types(f, &[&args[0]], inner), c), Tm::Var(0)))
            }
            Val::TyCon(t, args) if !self.e.g.tys[t.0 as usize].is_abstract => {
                let ti = &self.e.g.tys[t.0 as usize];
                let kinds: Vec<bool> = ti.params.iter().map(|(_, ty)| matches!(ty, Tm::Univ(_))).collect();
                let mut checks = Vec::new();
                for (a, ty_param) in args.iter().zip(&kinds) {
                    if *ty_param {
                        checks.push(self.checker(a, inner, gens, preds));
                    }
                }
                if checks.iter().all(Option::is_none) {
                    None
                } else {
                    let def = self.checker_def(t);
                    let mut call = Tm::Def(def);
                    for (a, ty_param) in args.iter().zip(&kinds) {
                        call = if *ty_param { app_ty(call, self.quote(inner, a)) } else { Tm::App(Rc::new(call), Rc::new(self.quote(inner, a)), Icit::Impl, Mult::Many, Pos::NONE) };
                    }
                    let tru = self.all_of(Vec::new());
                    for c in checks {
                        call = app(call, c.unwrap_or_else(|| lam("_", tru.clone())));
                    }
                    Some(app(call, Tm::Var(0)))
                }
            }
            Val::Neutral(Head::Var(l), sp) if sp.is_empty() => gens.get(&l).map(|gl| app(var(inner, *gl), Tm::Var(0))),
            _ => None,
        };
        let mut conds = Vec::new();
        if preds {
            for (d, args) in links {
                for p in self.e.alias_preds.get(&d).cloned().into_iter().flatten() {
                    let mut env = args.clone();
                    env.push(Val::var(depth));
                    conds.push(self.quote(inner, &self.eval(&env, &p.tm)));
                }
            }
        }
        conds.extend(base);
        if conds.is_empty() {
            return None;
        }
        Some(lam("x", self.all_of(conds)))
    }

    /// The check of type `t`'s values, made once.
    fn checker_def(&mut self, t: TyId) -> DefId {
        if let Some(d) = self.checkers.get(&t) {
            return *d;
        }
        let name = format!("$check.{}", self.e.g.tys[t.0 as usize].name);
        let d = self.e.new_def(&name);
        self.e.g.defs[d.0 as usize].opaque = true;
        self.checkers.insert(t, d);
        self.check_todo.push(t);
        d
    }

    /// The body of type `t`'s check: its parameters (implicit), a check for
    /// each type parameter, the value; each field whose type mentions a type
    /// parameter checked, by constructor.
    fn fill_checker(&mut self, t: TyId) {
        let def = self.checkers[&t];
        let ti = &self.e.g.tys[t.0 as usize];
        let params: Vec<(Name, Tm)> = ti.params.clone();
        let ctors = ti.ctors.clone();
        let n = params.len();
        let kinds: Vec<bool> = params.iter().map(|(_, ty)| matches!(ty, Tm::Univ(_))).collect();
        let ty_params: Vec<usize> = (0..n).filter(|k| kinds[*k]).collect();
        let mut gens = HashMap::new();
        for (j, k) in ty_params.iter().enumerate() {
            gens.insert(*k, n + j);
        }
        // The value, at this level.
        let depth = n + ty_params.len() + 1;
        let param_vals: Vec<Val> = (0..n).map(Val::var).collect();
        let mut branches = Vec::new();
        for c in ctors {
            let fields = self.e.g.cons[c.0 as usize].fields.clone();
            let mut env = param_vals.clone();
            let mut conds = Vec::new();
            for (k, f) in fields.iter().enumerate() {
                let fv = self.eval(&env, &f.3);
                env.push(Val::var(depth + k));
                if f.1 == Mult::Zero || !mentions_vars(&self.e.g, &fv, &ty_params) {
                    continue;
                }
                let inner = depth + fields.len();
                if let Some(check) = self.checker(&fv, inner, &gens, false) {
                    conds.push(app(check, var(inner, depth + k)));
                }
            }
            branches.push((c, fields.len(), self.all_of(conds)));
        }
        let body = Tm::Case(Rc::new(Tm::Var(0)), Rc::new(CaseTm { branches, lits: vec![], default: None, moot: Vec::new(), arms: Vec::new(), names: Default::default() }));
        let mut body = lam("value", body);
        let bool_ty = self.wk().bool_ty.map(|b| Tm::TyConApp(b, Vec::new())).unwrap_or(Tm::Error);
        let self_ty = Val::TyCon(t, Rc::from(param_vals.clone()));
        let pi = |x: &str, d: Tm, c: Tm| Tm::Pi(Rc::from(x), Mult::Many, Icit::Expl, Rc::new(d), Rc::new(c), false);
        let mut ty = pi("value", self.quote(depth - 1, &self_ty), bool_ty.clone());
        for (j, k) in ty_params.iter().enumerate().rev() {
            let d = n + j;
            body = lam(&format!("check_{}", params[*k].0), body);
            let dom = pi("x", self.quote(d, &Val::var(*k)), bool_ty.clone());
            ty = Tm::Pi(Rc::from(format!("check_{}", params[*k].0)), Mult::Many, Icit::Expl, Rc::new(dom), Rc::new(ty), false);
        }
        for k in (0..n).rev() {
            let m = if kinds[k] { Mult::Zero } else { Mult::Many };
            body = Tm::Lam(params[k].0.clone(), m, Icit::Impl, Rc::new(body));
            ty = Tm::Pi(params[k].0.clone(), m, Icit::Impl, Rc::new(params[k].1.clone()), Rc::new(ty), false);
        }
        let info = &mut self.e.g.defs[def.0 as usize];
        info.body = Some(body);
        info.ty = ty;
    }

    /// Every one of `conds`, in order.
    fn all_of(&self, conds: Vec<Tm>) -> Tm {
        let fals = self.wk().false_con.map(|c| Tm::ConApp(c, Vec::new())).unwrap_or(Tm::Error);
        let tru = self.wk().true_con.map(|c| Tm::ConApp(c, Vec::new())).unwrap_or(Tm::Error);
        let mut it = conds.into_iter().rev();
        let Some(last) = it.next() else { return tru };
        it.fold(last, |rest, c| self.ite(c, rest, fals.clone()))
    }

    /// What a test's code depends on: the compiler, and each definition
    /// and type its case reaches, by number and name, with its code and
    /// its constructors' fields. Two programs whose keys are the same run
    /// the test the same way.
    fn key(&self, t: &Tm) -> String {
        let g = &self.e.g;
        let mut defs: std::collections::BTreeSet<DefId> = std::collections::BTreeSet::new();
        let mut tys: std::collections::BTreeSet<TyId> = std::collections::BTreeSet::new();
        let mut todo: Vec<Tm> = vec![t.clone()];
        while let Some(t) = todo.pop() {
            let mut ds = Vec::new();
            crate::core::defs_in(&t, &mut ds);
            for d in ds {
                if defs.insert(d) {
                    if let Some(b) = &g.defs[d.0 as usize].body {
                        todo.push(b.clone());
                    }
                }
            }
            for ty in types_in(g, &t) {
                if tys.insert(ty) {
                    for c in &g.tys[ty.0 as usize].ctors {
                        for f in &g.cons[c.0 as usize].fields {
                            todo.push(f.3.clone());
                        }
                    }
                }
            }
        }
        let mut out = crate::verify::tool_identity();
        for d in defs {
            let info = &g.defs[d.0 as usize];
            let body = info.body.as_ref().map(|b| format!("{:?}", shown_known(g, b))).unwrap_or_else(|| "builtin".into());
            out += &format!("\ndef {} {}.{} {body}", d.0, info.module, info.name);
        }
        for t in tys {
            let info = &g.tys[t.0 as usize];
            out += &format!("\ntype {} {}.{}", t.0, info.module, info.name);
            for c in &info.ctors {
                let ci = &g.cons[c.0 as usize];
                out += &format!(" | {} {} {:?}", c.0, ci.name, ci.fields.iter().map(|f| (f.0.to_string(), f.1, shown_known(g, &f.3))).collect::<Vec<_>>());
            }
        }
        // One line: the key is written on one.
        out.replace('\n', "\u{1}")
    }
}

/// Whether `t` has an error in it: a part of a type that depended on a value
/// not at hand.
fn mentions_error(t: &Tm) -> bool {
    let mut todo = vec![t.clone()];
    while let Some(t) = todo.pop() {
        if matches!(t, Tm::Error) {
            return true;
        }
        t.each_sub(|s, _| todo.push(s.clone()));
    }
    false
}

/// The types and constructors' types `t` names.
fn types_in(g: &Globals, t: &Tm) -> Vec<TyId> {
    let mut out = Vec::new();
    let mut todo = vec![t.clone()];
    while let Some(t) = todo.pop() {
        match &t {
            Tm::TyCon(id) | Tm::TyConApp(id, _) => out.push(*id),
            Tm::Con(c) | Tm::ConApp(c, _) | Tm::Field(_, c, _, _) => out.push(g.cons[c.0 as usize].ty),
            Tm::Case(_, ct) => out.extend(ct.branches.iter().map(|(c, _, _)| g.cons[c.0 as usize].ty)),
            _ => {}
        }
        t.each_sub(|s, _| todo.push(s.clone()));
    }
    out
}

/// `t` with each value known at compile time written out.
fn shown_known(g: &Globals, t: &Tm) -> Tm {
    match t {
        Tm::Known(v) => Tm::Lit(Lit::Str(Rc::from(v.show(g, 0)))),
        _ => t.map_sub(|x, _| shown_known(g, x)),
    }
}

/// Whether type `v` mentions a variable of `levels` (a type's parameters).
fn mentions_vars(g: &Globals, v: &Val, levels: &[usize]) -> bool {
    // Quoted under more binders than any level, each index names a level.
    const ABOVE: usize = 1 << 20;
    let mut free = std::collections::BTreeSet::new();
    crate::core::free_vars(&quote(g, ABOVE, v), 0, &mut free);
    free.iter().any(|i| ABOVE.checked_sub(1 + i).is_some_and(|l| levels.contains(&l)))
}
