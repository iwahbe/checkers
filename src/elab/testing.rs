//! `test` declarations (§17): what checking one adds to checking a
//! `partial fn`. A test's inputs are made from their types when it runs,
//! so each must be a type whose values can be made (E0378); a capability it
//! takes is given to it (`Fs`, `Term` and `Env` confined); its
//! preconditions are run on the inputs (E0379); and it states what it
//! checks, a postcondition (E0380), which a run can check (E0381).

use super::decls::Sig;
use super::making::{Origin, Plan, Slot};
use super::remade::type_fn_params;
use super::*;
use crate::syntax::ast::{Constraint, Ident};

/// The capabilities a test may take (§17), each given to it by its run:
/// `Fs`, `Term` and `Env` confined, the others as they are.
pub const TEST_CAPABILITIES: &[(&str, &str)] = &[
    ("std.terminal", "Term"),
    ("std.files", "Fs"),
    ("std.system", "Env"),
    ("std.system", "Clock"),
    ("std.cown", "Sched"),
    ("std.system", "Proc"),
    ("std.system", "Net"),
    ("std.system", "System"),
];

/// Why a type's values can't be made for a test's input.
#[derive(Clone, Debug)]
pub(super) enum Unmade {
    /// An abstract type: its constructors are hidden (a capability, a
    /// resource, an action, or a type of a library).
    Abstract(TyId),
    /// A function type.
    Function,
    /// A type parameter, by its level.
    Param(usize),
    /// A field that holds a type.
    Type,
    /// A `ghost` field: no run has its value.
    Ghost,
    /// A constructor with a type equation (#209): which types it makes is
    /// a fact, not its fields.
    Equation(ConId),
    /// A refinement whose predicate can't run (`forall`).
    Forall(DefId),
    /// A class's type, at an instance known only when the test runs.
    Class(ConId, usize),
    /// A type function that doesn't compute to a type.
    Stuck,
}

/// A step from a test's input into a type, for a message: a field of a
/// constructor.
pub(super) type Through = Vec<(ConId, usize)>;

/// What a type is, for the refinements in it (`Elab::refining`).
enum Refining {
    /// A refinement, by its alias, of this type.
    Of(DefId, Val),
    /// Not one.
    Not(Val),
}

/// The scope of a test whose parameters have the types `before`.
fn test_scope(g: &Globals, before: &[Val]) -> Vec<Slot> {
    before
        .iter()
        .enumerate()
        .map(|(l, ty)| if crate::core::is_type_former(&quote(g, l, ty)) { Slot::Type(ty.clone(), Origin::Test(l)) } else { Slot::Value(ty.clone()) })
        .collect()
}

impl Elab {
    /// The test's result type `rty` with the refinements its body isn't
    /// checked against removed (§17): the result's own, or, for an action,
    /// those of what it gives. They are checked by running the test.
    pub(super) fn test_result_base(&self, rty: &Val) -> Val {
        self.unrefined(rty)
    }

    /// `v`, not a refinement of a type: that type. Its arguments stay as
    /// they are.
    pub fn unrefined_head(&self, v: &Val) -> Val {
        let mut v = force_meta(&self.g, v.clone());
        loop {
            if self.refined_alias(&v).is_none() {
                break;
            }
            match unfold(&self.g, &v) {
                Some(u) => v = force_meta(&self.g, u),
                None => break,
            }
        }
        v
    }

    /// `v` without refinements, at any depth: its aliases' predicates and
    /// those of its arguments' types (`List Nat` is `List Int`). A
    /// function type is kept as it is: a run can't check a function.
    pub fn unrefined(&self, v: &Val) -> Val {
        let v = self.unrefined_head(v);
        match force(&self.g, v.clone()) {
            Val::TyCon(t, args) => Val::TyCon(t, self.dicts_at(t, args.iter().map(|a| self.unrefined(a)).collect()).into()),
            _ => v,
        }
    }

    /// `args`, type `t`'s, where its types may not be those its header's
    /// dictionaries were found at: each instance's then taken at them. A
    /// class's type (`Seq.Elem s`) is what the dictionary says.
    fn dicts_at(&self, t: TyId, mut args: Vec<Val>) -> Vec<Val> {
        for k in 0..args.len() {
            if self.g.is_ty_dict(t, k) {
                let class = without_delta(&self.g, || eval(&self.g, &args[..k].iter().cloned().collect(), &self.g.tys[t.0 as usize].params[k].1));
                args[k] = self.dict_at(&args[k], &class);
            }
        }
        args
    }

    /// Dictionary `d`, where it is an instance's, as one of `class` (a
    /// class at types, which differ from its own only in refinements): the
    /// instance is the same.
    fn dict_at(&self, d: &Val, class: &Val) -> Val {
        let g = &self.g;
        // One in scope is of the types it was given at.
        if let Val::Neutral(Head::Var(_) | Head::Meta(_), _) = force_meta(g, d.clone()) {
            return d.clone();
        }
        let Val::TyCon(class, tys) = force(g, class.clone()) else { return d.clone() };
        let tys: Vec<(Val, Val)> = tys.iter().map(|t| (t.clone(), force(g, t.clone()))).collect();
        // An instance's variables, from the class's types.
        let vars = |i: &classes::InstInfo| {
            let mut vars: Vec<Option<Val>> = vec![None; i.n_vars];
            for (p, (whole, ty)) in i.pats.iter().zip(&tys) {
                match (p, ty) {
                    (classes::InstPat::Var(v), _) => vars[*v] = Some(whole.clone()),
                    (classes::InstPat::Head(k, vs), Val::TyCon(t, of)) if k == t && of.len() >= vs.len() => {
                        for (v, a) in vs.iter().zip(&of[of.len() - vs.len()..]) {
                            vars[*v] = Some(a.clone());
                        }
                    }
                    _ => return None,
                }
            }
            vars.into_iter().collect::<Option<Vec<Val>>>()
        };
        let Some((_, Val::TyCon(key, _))) = tys.first() else { return d.clone() };
        let found = self.instances.get(&(class, *key)).into_iter().flatten().find_map(|i| vars(i).map(|vars| (i.def, vars)));
        let Some((def, mut args)) = found else { return d.clone() };
        // Then its context's dictionaries, at those.
        let mut elims = Vec::new();
        for (k, (_, _, icit, ty)) in type_fn_params(&g.defs[def.0 as usize].ty).into_iter().enumerate() {
            if k >= args.len() {
                let class = without_delta(g, || eval(g, &args.iter().cloned().collect(), &ty));
                args.push(self.dict_at(&Val::Error, &class));
            }
            elims.push(Elim::App(args[k].clone(), icit));
        }
        Val::Neutral(Head::Def(def), Rc::new(elims))
    }

    /// Whether `v` has a refinement, at any depth.
    pub fn refined_anywhere(&self, v: &Val) -> bool {
        let mut v = force_meta(&self.g, v.clone());
        loop {
            if self.refined_alias(&v).is_some() {
                return true;
            }
            match unfold(&self.g, &v) {
                Some(u) => v = force_meta(&self.g, u),
                None => break,
            }
        }
        match force(&self.g, v) {
            Val::TyCon(_, args) => args.iter().any(|a| self.refined_anywhere(a)),
            _ => false,
        }
    }

    /// The refinements in `v`, over `scope`, that no run can check of a
    /// value of that type (§17.1): the number of each (as `each_refinement`
    /// counts them), why, and the fields it is reached through. Each is
    /// asked about alone, as what a check of it would do (`making`).
    fn unrunnable_refinements(&self, v: &Val, scope: &[Slot]) -> Vec<(usize, Unmade, Through)> {
        let lvl = scope.len();
        let env: crate::core::Env = (0..lvl).map(Val::var).collect();
        let mut out = Vec::new();
        for (k, (d, _)) in self.each_refinement(v, lvl).into_iter().enumerate() {
            let (want, have) = self.with_one(v, lvl, k, &mut 0);
            let (want, have) = without_delta(&self.g, || (eval(&self.g, &env, &want), eval(&self.g, &env, &have)));
            let mut plan = Plan::default();
            let m = plan.check(self, &want, &have, scope);
            match plan.cant(&m) {
                // Of the type it refines, a refinement of its own.
                Some((Unmade::Forall(other), _)) if other != d => {}
                Some((why, through)) => out.push((k, why, through)),
                None => {}
            }
        }
        out
    }

    /// Type `v` as a refinement of another, or as far as its aliases that
    /// refine nothing unfold (and whether one did).
    fn refining(&self, v: &Val) -> (Refining, bool) {
        let mut v = force_meta(&self.g, v.clone());
        let mut unfolded = false;
        loop {
            let base = unfold(&self.g, &v).map(|u| force_meta(&self.g, u));
            match (self.refined_alias(&v), base) {
                (Some((d, _)), Some(base)) => return (Refining::Of(d, base), unfolded),
                (_, Some(u)) => v = u,
                (_, None) => return (Refining::Not(force(&self.g, v)), unfolded),
            }
            unfolded = true;
        }
    }

    /// The refinements written in type `v`, at `lvl`, at any depth, from the
    /// outermost in and from left to right: the alias of each, and the way to
    /// it, by argument (of a function type: its parameter's, then its
    /// result's); `None` is into what an alias stands for.
    fn each_refinement(&self, v: &Val, lvl: usize) -> Vec<(DefId, Vec<Option<usize>>)> {
        let mut out = Vec::new();
        let mut todo = vec![(v.clone(), lvl, Vec::new())];
        while let Some((v, lvl, mut path)) = todo.pop() {
            let (shape, unfolded) = self.refining(&v);
            if unfolded {
                path.push(None);
            }
            let to = |i: usize| path.iter().copied().chain([Some(i)]).collect::<Vec<_>>();
            match shape {
                Refining::Of(d, base) => {
                    let mut inner = path.clone();
                    if !crate::core::is_anon_alias(&self.g, d) {
                        inner.push(None);
                    }
                    out.push((d, path));
                    todo.push((base, lvl, inner));
                }
                // By the place each argument is written in: a dictionary
                // has none, and holds no refinement of its own.
                Refining::Not(Val::TyCon(t, args)) => {
                    let written: Vec<usize> = self.g.ty_order(t).into_iter().filter(|k| !self.g.is_ty_dict(t, *k)).collect();
                    let at = |k: usize| written.iter().position(|w| *w == k);
                    todo.extend(args.iter().enumerate().rev().filter_map(|(k, a)| Some((a.clone(), lvl, to(at(k)?)))));
                }
                Refining::Not(Val::Pi(_, _, _, dom, c, _)) => {
                    todo.push((apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1, to(1)));
                    todo.push(((*dom).clone(), lvl, to(0)));
                }
                Refining::Not(_) => {}
            }
        }
        out
    }

    /// Type `v`, at `lvl`, with only its refinement of number `k`, and
    /// without that one too. `next` is the number of the next one.
    fn with_one(&self, v: &Val, lvl: usize, k: usize, next: &mut usize) -> (Tm, Tm) {
        match self.refining(v).0 {
            Refining::Of(_, base) => {
                *next += 1;
                let one = *next - 1 == k;
                let (with, without) = self.with_one(&base, lvl, k, next);
                if one { (quote(&self.g, lvl, v), without) } else { (with, without) }
            }
            Refining::Not(Val::TyCon(t, args)) => {
                let (with, without): (Vec<Tm>, Vec<Tm>) = args.iter().map(|a| self.with_one(a, lvl, k, next)).unzip();
                let env: crate::core::Env = (0..lvl).map(Val::var).collect();
                let at = |args: Vec<Tm>| {
                    let args = without_delta(&self.g, || args.iter().map(|a| eval(&self.g, &env, a)).collect());
                    let args = self.dicts_at(t, args);
                    Tm::TyConApp(t, without_delta(&self.g, || args.iter().map(|a| quote(&self.g, lvl, a)).collect()))
                };
                (at(with), at(without))
            }
            Refining::Not(Val::Pi(x, m, i, dom, c, once)) => {
                let dom = self.with_one(&dom, lvl, k, next);
                let cod = self.with_one(&apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1, k, next);
                let pi = |d: Tm, c: Tm| Tm::Pi(x.clone(), m, i, Rc::new(d), Rc::new(c), once);
                (pi(dom.0, cod.0), pi(dom.1, cod.1))
            }
            Refining::Not(v) => (quote(&self.g, lvl, &v), quote(&self.g, lvl, &v)),
        }
    }

    /// Type `v`, at `lvl`, without its refinements of the numbers in `drop`,
    /// and as it is written where it has none of them. `next` is the number
    /// of the next one.
    fn without_refinements(&self, v: &Val, lvl: usize, drop: &BTreeSet<usize>, next: &mut usize) -> Tm {
        let start = *next;
        let t = match self.refining(v).0 {
            Refining::Of(_, base) => {
                *next += 1;
                self.without_refinements(&base, lvl, drop, next)
            }
            Refining::Not(Val::TyCon(t, args)) => Tm::TyConApp(t, args.iter().map(|a| self.without_refinements(a, lvl, drop, next)).collect()),
            Refining::Not(Val::Pi(x, m, i, dom, c, once)) => {
                let dom = self.without_refinements(&dom, lvl, drop, next);
                let cod = self.without_refinements(&apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1, drop, next);
                Tm::Pi(x, m, i, Rc::new(dom), Rc::new(cod), once)
            }
            Refining::Not(v) => quote(&self.g, lvl, &v),
        };
        if drop.range(start..*next).next().is_none() { quote(&self.g, lvl, v) } else { t }
    }

    /// The capability type `v` is, by module and name, if it is one.
    pub fn capability_of(&self, v: &Val) -> Option<(TyId, &'static str, &'static str)> {
        let Val::TyCon(t, _) = force(&self.g, v.clone()) else { return None };
        let info = &self.g.tys[t.0 as usize];
        for &(m, n) in TEST_CAPABILITIES {
            if *info.module == *m && *info.name == *n {
                return Some((t, m, n));
            }
        }
        None
    }

    /// Whether `t` is a refinement predicate that can run on a value:
    /// no `forall` (§9.9).
    pub fn forall_free(t: &Tm) -> bool {
        let mut todo = vec![t.clone()];
        while let Some(t) = todo.pop() {
            if let Tm::PrimApp(Prim::Forall(_), _, _) = t {
                return false;
            }
            t.each_sub(|s, _| todo.push(s.clone()));
        }
        true
    }

    /// Why values of type `v` (over a test's parameters, of the types
    /// `before`) can't be made for its input, and through which fields;
    /// `None` if they can: what planning their maker finds (`making`).
    fn unmade(&self, before: &[Val], v: &Val) -> Option<(Unmade, Through)> {
        let mut plan = Plan::default();
        plan.input(self, v, &test_scope(&self.g, before), None);
        plan.unmade
    }

    /// The checks a `test`'s signature adds (§17): its parameters are
    /// inputs made from their types, or capabilities it may take; its
    /// preconditions run; it has a postcondition.
    pub(super) fn check_test_sig(&mut self, did: DefId, name: &Ident, params: &[Ident], constraints: &[Constraint], has_result: bool, sig: &Sig) {
        let typing = |p: &str| {
            constraints.iter().find_map(|c| match c {
                Constraint::Typed { name, ty, .. } if *name.name == *p => Some(ty.span),
                _ => None,
            })
        };
        let typing_expr = |p: &str| {
            constraints.iter().find_map(|c| match c {
                Constraint::Typed { name, ty, .. } if *name.name == *p => Some(ty),
                _ => None,
            })
        };
        let test = self.named_def(did);
        for k in sig.n_implicit..sig.binders.len() {
            if sig.inner.contains(&k) {
                continue;
            }
            let (pname, mult, icit, ty) = sig.binders[k].clone();
            if icit != Icit::Expl {
                continue;
            }
            let at = params.iter().find(|p| *p.name == *pname).map(|p| p.span).unwrap_or(name.span);
            let ty_at = typing(&pname).unwrap_or(at);
            let shown_param = crate::core::local_named(&pname);
            if mult == Mult::Zero {
                self.err(
                    Diagnostic::error("E0378", text!("test `{test}`'s input `{shown_param}` is `ghost`"), at)
                        .with_label(text!("a test's inputs are made and given to it when it runs"))
                        .with_help(text!("remove `ghost`, or make the value inside the test")),
                );
                continue;
            }
            // The binders before `k` are in scope of its type.
            let cx = sig.cx.clone();
            let lvl = k;
            let tv = eval(&self.g, &crate::core::Env::from(cx.env.to_vec()[..lvl].to_vec()), &ty);
            // A capability is given to the test, not made.
            if self.capability_of(&tv).is_some() {
                continue;
            }
            let env = cx.env.to_vec();
            let before: Vec<Val> = (0..lvl).map(|j| eval(&self.g, &crate::core::Env::from(env[..j].to_vec()), &sig.binders[j].3)).collect();
            // The instances its type's header needs, where they are known.
            self.solve_instances(false);
            let Some((why, through)) = self.unmade(&before, &tv) else { continue };
            let shown_ty = self.src_marked(&cx, ty_at, true);
            let inside = self.shown_through(&through);
            let (label, help) = match why {
                Unmade::Abstract(t) => {
                    let ty = self.named_ty(t);
                    if self.capability_of(&Val::TyCon(t, Rc::from(Vec::new()))).is_some() {
                        (text!("`{ty}` is a capability{inside}: no value of it can be made"), text!("take a `{ty}` as a parameter of its own"))
                    } else {
                        (text!("`{ty}` is abstract{inside}: its constructors are hidden"), text!("take the values a `{ty}` is built from, and build it in the test"))
                    }
                }
                Unmade::Function => (text!("a function{inside}: no function can be made from its type"), text!("take the values the function is built from, and build it in the test")),
                Unmade::Param(l) => {
                    let a = sig.cx.locals.get(l).map(|x| crate::core::local_named(&x.name)).unwrap_or_default();
                    (text!("`{a}` is a type parameter: inputs are made from a type written out"), text!("write the type out: `{}`", self.example("xs~List Int")))
                }
                Unmade::Type => (text!("a field that holds a type{inside}"), text!("take the values the type is built from")),
                Unmade::Ghost => (text!("a `ghost` field{inside}: no run has its value"), text!("take the values it is built from, and build it in the test")),
                Unmade::Equation(c) => {
                    let con = self.named_con(c);
                    (text!("`{con}` has a type equation{inside}: which types it makes is a fact"), text!("take the values it is built from, and build it in the test"))
                }
                Unmade::Forall(d) => {
                    let a = self.named_def(d);
                    (text!("`{a}`'s predicate has `forall`{inside}, which can't run"), text!("take a type whose predicates run, and check the rest in the test"))
                }
                Unmade::Class(c, i) => {
                    let a = self.named_class_type(c, i);
                    (text!("`{a}`{inside} is a type each instance gives, and which instance is known only when the test runs"), text!("take the values it is built from, and build it in the test"))
                }
                Unmade::Stuck => (text!("this type doesn't compute to a type{inside}"), text!("write the type out")),
            };
            self.err(
                Diagnostic::error("E0378", text!("test `{test}` can't make its input `{shown_param}~{shown_ty}`"), ty_at)
                    .with_label(label)
                    .with_help(help),
            );
        }
        // Its preconditions run on the inputs made.
        for p in sig.preds.iter().filter(|p| !p.is_post && p.alias.is_none()) {
            if !Self::forall_free(&p.tm) {
                self.err(
                    Diagnostic::error("E0379", text!("test `{test}`'s precondition can't run"), p.span)
                        .with_label(text!("`forall` ranges over every value, which no run can check"))
                        .with_help(text!("check it with a function of the input, which runs, or prove the property as a lemma")),
                );
            }
        }
        for p in sig.preds.iter().filter(|p| p.is_post && !Self::forall_free(&p.tm)) {
            self.err(
                Diagnostic::error("E0381", text!("cannot check this postcondition by running the test"), p.span)
                    .with_label(text!("`forall` ranges over every value, which no run can check"))
                    .with_help(text!("make its variables inputs of the test, or prove the property as a lemma")),
            );
        }
        // It states what it checks (one without a result is E0130): a postcondition, or a refinement of its
        // result's type (of what its action gives).
        let rty = eval(&self.g, &sig.cx.env(), &sig.result);
        let has_post = sig.preds.iter().any(|p| p.is_post) || self.refined_anywhere(&rty);
        // What it states of its result is checked by running: a refinement
        // no run can check is an error.
        let action = matches!(force(&self.g, rty.clone()), Val::TyCon(t, _) if Some(t) == self.g.well_known.io);
        let given = match force(&self.g, rty.clone()) {
            Val::TyCon(_, args) if action && args.len() == 1 => args[0].clone(),
            _ => rty.clone(),
        };
        let env = sig.cx.env.to_vec();
        let before: Vec<Val> = sig.binders.iter().enumerate().map(|(j, b)| eval(&self.g, &crate::core::Env::from(env[..j].to_vec()), &b.3)).collect();
        let mut scope = test_scope(&self.g, &before);
        scope.resize(sig.cx.lvl(), Slot::Value(Val::Error));
        self.solve_instances(false);
        let unrunnable = self.unrunnable_refinements(&given, &scope);
        if let Some((k, why, through)) = unrunnable.first() {
            let typed = typing_expr(&sig.result_name);
            let at = typed.map(|e| e.span).unwrap_or(name.span);
            let r = crate::core::local_named(&sig.result_name);
            let written = self.src_marked(&sig.cx, at, true);
            // The refinement, where it is written: the alias's name, or an
            // inline refinement; or the alias of what holds it.
            let (d, path) = self.each_refinement(&given, scope.len()).swap_remove(*k);
            let path: Vec<Option<usize>> = action.then_some(Some(0)).into_iter().chain(path).collect();
            let place = typed.map(|e| type_at(e, &path)).map(|e| self.refinement_written(e, d, true).unwrap_or(e.span)).unwrap_or(at);
            let inside = self.shown_through(through);
            let label = match why {
                Unmade::Abstract(t) => text!("this refinement is inside `{}`{inside}, a sealed type a run can't look into", self.named_ty(*t)),
                Unmade::Function => text!("this refinement is inside a function type{inside}: a run can't check every input"),
                Unmade::Forall(_) => text!("this refinement's predicate has `forall`, which no run can check"),
                Unmade::Ghost => text!("checking this refinement needs a `ghost` value{inside}, which no run has"),
                Unmade::Class(c, i) => text!("this refinement is inside `{}`{inside}, a type each instance gives, and which instance is known only when the test runs", self.named_class_type(*c, *i)),
                Unmade::Type => text!("this refinement is inside a type that a value holds{inside}, which no run knows"),
                Unmade::Param(_) | Unmade::Equation(_) | Unmade::Stuck => text!("this refinement is inside a type that doesn't compute to a type{inside}"),
            };
            let drop: BTreeSet<usize> = unrunnable.iter().map(|(k, _, _)| *k).collect();
            let without = self.without_refinements(&rty, sig.cx.lvl(), &drop, &mut 0);
            let shown = crate::core::show_marked(&self.g, &sig.cx, &without);
            // After `r~`, a function type is written in parentheses.
            let without = if matches!(without, Tm::Pi(..)) { text!("({shown})") } else { shown };
            self.err(
                Diagnostic::error("E0381", text!("cannot check `{r}~{written}` by running the test"), place)
                    .with_label(label)
                    .with_secondary(at, text!("`{r}`'s type"))
                    .with_help(text!("drop the refinement from `{r}`'s type, `{r}~{without}`, and state what you need of `{r}` as a postcondition, which runs")),
            );
        }
        if !has_post && has_result && unrunnable.is_empty() {
            let r = crate::core::local_named(&sig.result_name);
            let help = if action {
                text!("state what the action must give: `{}`", self.example(&format!("{}~Io (ok~Bool, ok)", sig.result_name)))
            } else {
                text!("state what `{r}` must be: `{}`", self.example(&format!("{0}~Bool, {0}", sig.result_name)))
            };
            self.err(
                Diagnostic::error("E0380", text!("test `{test}` doesn't say what it checks"), name.span)
                    .with_label(text!("no postcondition on `{r}`"))
                    .with_help(help),
            );
        }
    }
}

impl Elab {
    /// The fields a type is reached through, for a message.
    fn shown_through(&self, through: &Through) -> Text {
        let path: Vec<Text> = through.iter().map(|(c, f)| text!("`{}`'s field `{}`", self.named_con(*c), crate::core::local_named(&self.g.cons[c.0 as usize].fields[*f].0))).collect();
        if path.is_empty() { Text::new() } else { text!(" (in {})", path.joined(", in ")) }
    }

    /// The class's type that is field `i` of dictionary `c`.
    pub(super) fn named_class_type(&self, c: ConId, i: usize) -> Text {
        let class = (0..self.g.defs.len() as u32).map(DefId).find(|d| self.g.assoc_def(*d).is_some_and(|(c2, i2, _)| (c2, i2) == (c, i)));
        class.map(|d| self.named_def(d)).unwrap_or_default()
    }

    /// An example of code for a `help:`, as the module refers to the names
    /// in it; a word that names nothing in scope is a local.
    fn example(&self, text: &str) -> Text {
        let cur = self.cur.clone();
        self.mark_written_with(&cur, text, true, &|w| self.written_sym(&cur, w, true).is_none().then(|| crate::core::mark(Marked::Local, w)))
    }
}


impl Elab {
    /// Where, in the type `e` as written, the refinement `d` is written
    /// inside something a run can't look into (`inside`): the alias's name,
    /// or an inline refinement.
    fn refinement_written(&self, e: &crate::syntax::ast::Expr, d: DefId, inside: bool) -> Option<Span> {
        use crate::syntax::ast::ExprKind;
        let anon = crate::core::is_anon_alias(&self.g, d);
        match &e.kind {
            _ if inside && !anon && self.type_named(e, None) == Some(Sym::Def(d)) => Some(e.span),
            ExprKind::Refine(r) if inside && anon && r.arrow.is_none() => Some(e.span),
            ExprKind::Refine(r) => {
                let inner = inside || r.arrow.is_some();
                self.refinement_written(&r.dom, d, inner).or_else(|| r.arrow.as_ref().and_then(|(_, c)| self.refinement_written(c, d, true)))
            }
            ExprKind::Arrow(_, a, b) => self.refinement_written(a, d, true).or_else(|| self.refinement_written(b, d, true)),
            ExprKind::Own(a) => self.refinement_written(a, d, inside),
            ExprKind::Tuple(xs) => xs.iter().find_map(|x| self.refinement_written(x, d, inside)),
            ExprKind::App(..) => {
                // The head, and whether a run can look into it.
                let mut args = Vec::new();
                let mut h = e;
                while let ExprKind::App(f, a) = &h.kind {
                    args.push(&**a);
                    h = f;
                }
                let sealed = match self.type_named(h, None) {
                    Some(Sym::Ty(t)) => {
                        let wk = &self.g.well_known;
                        self.g.tys[t.0 as usize].is_abstract && Some(t) != wk.array && Some(t) != wk.list && Some(t) != wk.io
                    }
                    _ => false,
                };
                args.into_iter().rev().find_map(|a| self.refinement_written(a, d, inside || sealed))
            }
            _ => None,
        }
    }
}

/// The part of type `e`, as written, that `path` leads to
/// (`Elab::each_refinement`), or as far as `e` writes it out.
fn type_at<'a>(mut e: &'a crate::syntax::ast::Expr, path: &[Option<usize>]) -> &'a crate::syntax::ast::Expr {
    use crate::syntax::ast::ExprKind;
    let mut path = path.iter().copied();
    loop {
        // What these are written around is no step of the way.
        match &e.kind {
            ExprKind::Own(a) => {
                e = a;
                continue;
            }
            ExprKind::Refine(r) if r.arrow.is_none() && path.len() > 0 => {
                e = &r.dom;
                continue;
            }
            _ => {}
        }
        let Some(Some(k)) = path.next() else { return e };
        let next = match &e.kind {
            ExprKind::App(..) => {
                let mut args = Vec::new();
                let mut h = e;
                while let ExprKind::App(f, a) = &h.kind {
                    args.push(&**a);
                    h = f;
                }
                args.into_iter().rev().nth(k)
            }
            ExprKind::Arrow(_, a, b) => [&**a, &**b].get(k).copied(),
            ExprKind::Refine(r) => r.types().get(k).copied(),
            // `(a, b, c)` is a pair of `a` and a pair of `b` and `c`.
            ExprKind::Tuple(xs) => {
                let (mut i, mut k) = (0, k);
                while k == 1 && i + 2 < xs.len() {
                    i += 1;
                    let Some(Some(next)) = path.next() else { return e };
                    k = next;
                }
                xs.get(i + k)
            }
            _ => None,
        };
        match next {
            Some(a) => e = a,
            None => return e,
        }
    }
}
