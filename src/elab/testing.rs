//! `test` declarations (§17): what checking one adds to checking a
//! `partial fn`. A test's inputs are made from their types when it runs,
//! so each must be a type whose values can be made (E0378); a capability it
//! takes is given to it (`Fs`, `Term` and `Env` confined); its
//! preconditions are run on the inputs (E0379); and it states what it
//! checks, a postcondition (E0380), which a run can check (E0381).

use super::decls::Sig;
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
pub enum Unmade {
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
    /// A type that holds itself at an argument made from its own (`T a`
    /// with a field `T (List a)`): generators may have no end.
    Endless(TyId),
    /// A type function that doesn't compute to a type.
    Stuck,
}

/// A step from a test's input into a type, for a message: a field of a
/// constructor.
pub type Through = Vec<(ConId, usize)>;

impl Elab {
    /// The test's result type `rty` with the refinements its body isn't
    /// checked against removed (§17): the result's own, or, for an action,
    /// those of what it gives. They are checked by running the test.
    pub(super) fn test_result_base(&self, rty: &Val) -> Val {
        self.unrefined(rty)
    }

    /// `v` without refinements, at any depth: its aliases' predicates and
    /// those of its arguments' types (`List Nat` is `List Int`). A
    /// function type is kept as it is: a run can't check a function.
    pub fn unrefined(&self, v: &Val) -> Val {
        let mut v = force_meta(&self.g, v.clone());
        loop {
            if self.refined_alias(&v).is_none() {
                break;
            }
            match unfold(&self.g, &v) {
                Some(u) => v = force_meta(&self.g, u),
                None => return v,
            }
        }
        match force(&self.g, v.clone()) {
            Val::TyCon(t, args) => Val::TyCon(t, args.iter().map(|a| self.unrefined(a)).collect()),
            _ => v,
        }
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

    /// A refinement in a test's result type that no run can check: inside a
    /// function type, or inside an abstract type a run can't look into, or
    /// one with `forall`. The alias, and why: the function's type, the
    /// abstract type, or neither (`forall`). `inside`: what it is inside.
    pub fn unrunnable_refinement(&self, v: &Val, inside: Option<Option<TyId>>) -> Option<(DefId, Option<Option<TyId>>)> {
        let mut v = force_meta(&self.g, v.clone());
        loop {
            if let Some((d, _)) = self.refined_alias(&v) {
                if inside.is_some() {
                    return Some((d, inside));
                }
                if self.alias_preds.get(&d).into_iter().flatten().any(|p| !Self::forall_free(&p.tm)) {
                    return Some((d, None));
                }
            }
            match unfold(&self.g, &v) {
                Some(u) => v = force_meta(&self.g, u),
                None => break,
            }
        }
        let wk = &self.g.well_known;
        match force(&self.g, v) {
            Val::TyCon(t, args) => {
                // What a run can look into: the built-in sequences, and a
                // type whose constructors are seen.
                let open = Some(t) == wk.array || Some(t) == wk.list || !self.g.tys[t.0 as usize].is_abstract;
                let here = if open { inside } else { inside.or(Some(Some(t))) };
                args.iter().find_map(|a| self.unrunnable_refinement(a, here))
            }
            Val::Pi(_, _, _, dom, clo, _) => {
                // Its result's type, over a parameter no other level is.
                let cod = apply_closure(&self.g, &clo, Val::var(1 << 20));
                self.unrunnable_refinement(&dom, Some(None)).or_else(|| self.unrunnable_refinement(&cod, Some(None)))
            }
            _ => None,
        }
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

    /// Why values of type `v` (over `lvl` locals) can't be made for a test's
    /// input, and through which fields; `None` if they can. Every type it
    /// reaches is looked at once for each list of arguments: finitely many,
    /// as one that may hold itself at ever new ones is refused where it is
    /// met inside itself (`endless`).
    pub fn unmade(&self, lvl: usize, v: &Val) -> Option<(Unmade, Through)> {
        // Each type to look at, the fields it is reached through, and the
        // arguments of the types around it that may be ever new.
        type Around = Vec<(super::endless::Param, String)>;
        let mut todo: Vec<(Val, Through, Around)> = vec![(v.clone(), Vec::new(), Vec::new())];
        let mut seen: HashSet<String> = HashSet::new();
        let endless = self.endless(v);
        let wk = &self.g.well_known;
        while let Some((v, through, mut around)) = todo.pop() {
            let mut v = force_meta(&self.g, v);
            // Refinements: their predicates run on the values made.
            loop {
                if let Some((d, _)) = self.refined_alias(&v) {
                    if self.alias_preds.get(&d).into_iter().flatten().any(|p| !Self::forall_free(&p.tm)) {
                        return Some((Unmade::Forall(d), through));
                    }
                }
                match unfold(&self.g, &v) {
                    Some(u) => v = force_meta(&self.g, u),
                    None => break,
                }
            }
            match v {
                Val::Pi(..) => return Some((Unmade::Function, through)),
                Val::Univ(_) => return Some((Unmade::Type, through)),
                Val::Neutral(Head::Var(l), _) => return Some((Unmade::Param(l), through)),
                // Already reported.
                Val::Error => continue,
                Val::Neutral(..) | Val::Lam(..) | Val::Lit(_) | Val::Con(..) | Val::Known(_) => {
                    return Some((Unmade::Stuck, through));
                }
                Val::TyCon(t, args) => {
                    if Some(t) == wk.int || Some(t) == wk.string {
                        continue;
                    }
                    if Some(t) == wk.array {
                        if let Some(a) = args.first() {
                            todo.push((a.clone(), through, around));
                        }
                        continue;
                    }
                    let info = &self.g.tys[t.0 as usize];
                    if info.is_abstract {
                        return Some((Unmade::Abstract(t), through));
                    }
                    // Each type written one way, so one met again is known.
                    let args: Vec<Val> = args.iter().map(|a| self.plain(a)).collect();
                    let written: Vec<String> = args.iter().map(|a| format!("{:?}", quote(&self.g, lvl, a))).collect();
                    if !seen.insert(format!("{t:?} {written:?}")) {
                        continue;
                    }
                    for (i, a) in written.into_iter().enumerate() {
                        match around.iter().find(|(p, _)| *p == (t, i)) {
                            Some((_, before)) if *before != a => return Some((Unmade::Endless(t), through)),
                            Some(_) => {}
                            None if endless.remakes((t, i)) => around.push(((t, i), a)),
                            None => {}
                        }
                    }
                    for &c in &info.ctors.clone() {
                        if self.con_teqs.get(&c).is_some_and(|q| !q.is_empty()) {
                            return Some((Unmade::Equation(c), through));
                        }
                        let ci = &self.g.cons[c.0 as usize];
                        // The fields' types, over the type's arguments and
                        // the fields before.
                        let mut env: Vec<Val> = args.clone();
                        for (k, (_, m, _, fty)) in ci.fields.iter().enumerate() {
                            let here = env.len();
                            let ft = eval(&self.g, &crate::core::Env::from(env.clone()), fty);
                            let mut th = through.clone();
                            th.push((c, k));
                            if *m == Mult::Zero {
                                // A type a constructor holds, or a value only
                                // proofs see: neither is made.
                                let why = if matches!(force(&self.g, ft), Val::Univ(_)) { Unmade::Type } else { Unmade::Ghost };
                                return Some((why, th));
                            }
                            todo.push((ft, th, around.clone()));
                            env.push(Val::var(lvl + here));
                        }
                    }
                }
            }
        }
        None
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
                    Diagnostic::error("E0378", format!("test `{test}`'s input `{shown_param}` is `ghost`"), at)
                        .with_label("a test's inputs are made and given to it when it runs")
                        .with_help("remove `ghost`, or make the value inside the test"),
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
            let Some((why, through)) = self.unmade(lvl, &tv) else { continue };
            let shown_ty = self.src_marked(&cx, ty_at, true);
            let path: Vec<String> = through.iter().map(|(c, f)| format!("`{}`'s field `{}`", self.named_con(*c), crate::core::local_named(&self.g.cons[c.0 as usize].fields[*f].0))).collect();
            let inside = if path.is_empty() { String::new() } else { format!(" (in {})", path.join(", in ")) };
            let (label, help) = match why {
                Unmade::Abstract(t) => {
                    let ty = self.named_ty(t);
                    if self.capability_of(&Val::TyCon(t, Rc::from(Vec::new()))).is_some() {
                        (format!("`{ty}` is a capability{inside}: no value of it can be made"), format!("take a `{ty}` as a parameter of its own"))
                    } else {
                        (format!("`{ty}` is abstract{inside}: its constructors are hidden"), format!("take the values a `{ty}` is built from, and build it in the test"))
                    }
                }
                Unmade::Function => (format!("a function{inside}: no function can be made from its type"), "take the values the function is built from, and build it in the test".to_string()),
                Unmade::Param(l) => {
                    let a = sig.cx.locals.get(l).map(|x| crate::core::local_named(&x.name)).unwrap_or_default();
                    (format!("`{a}` is a type parameter: inputs are made from a type written out"), format!("write the type out: `{}`", self.example("xs~List Int")))
                }
                Unmade::Type => (format!("a field that holds a type{inside}"), "take the values the type is built from".to_string()),
                Unmade::Ghost => (format!("a `ghost` field{inside}: no run has its value"), "take the values it is built from, and build it in the test".to_string()),
                Unmade::Equation(c) => {
                    let con = self.named_con(c);
                    (format!("`{con}` has a type equation{inside}: which types it makes is a fact"), "take the values it is built from, and build it in the test".to_string())
                }
                Unmade::Forall(d) => {
                    let a = self.named_def(d);
                    (format!("`{a}`'s predicate has `forall`{inside}, which can't run"), "take a type whose predicates run, and check the rest in the test".to_string())
                }
                Unmade::Endless(t) => {
                    let ty = self.named_ty(t);
                    (format!("`{ty}` holds itself at arguments made from its own{inside}: it may hold infinitely many types"), "take the values it is built from, and build it in the test".to_string())
                }
                Unmade::Stuck => (format!("this type doesn't compute to a type{inside}"), "write the type out".to_string()),
            };
            self.err(
                Diagnostic::error("E0378", format!("test `{test}` can't make its input `{shown_param}~{shown_ty}`"), ty_at)
                    .with_label(label)
                    .with_help(help),
            );
        }
        // Its preconditions run on the inputs made.
        for p in sig.preds.iter().filter(|p| !p.is_post && p.alias.is_none()) {
            if !Self::forall_free(&p.tm) {
                self.err(
                    Diagnostic::error("E0379", format!("test `{test}`'s precondition can't run"), p.span)
                        .with_label("`forall` ranges over every value, which no run can check")
                        .with_help("check it with a function of the input, which runs, or prove the property as a lemma"),
                );
            }
        }
        // It states what it checks (one without a result is E0130): a postcondition, or a refinement of its
        // result's type (of what its action gives).
        let rty = eval(&self.g, &sig.cx.env(), &sig.result);
        let has_post = sig.preds.iter().any(|p| p.is_post) || self.refined_anywhere(&rty);
        // What it states of its result is checked by running: a refinement
        // no run can check is an error.
        let given = match force(&self.g, rty.clone()) {
            Val::TyCon(t, args) if Some(t) == self.g.well_known.io && args.len() == 1 => args[0].clone(),
            _ => rty.clone(),
        };
        let unrunnable = self.unrunnable_refinement(&given, None);
        if let Some((d, why)) = unrunnable {
            let typed = typing_expr(&sig.result_name);
            let at = typed.map(|e| e.span).unwrap_or(name.span);
            let r = crate::core::local_named(&sig.result_name);
            let written = self.src_marked(&sig.cx, at, true);
            // The refinement, where it is written: the alias's name, or an
            // inline refinement, inside what a run can't look into.
            let place = typed.and_then(|e| self.refinement_written(e, d, false)).unwrap_or(at);
            let label = match why {
                Some(Some(t)) => format!("this refinement is inside `{}`, a sealed type a run can't look into", self.named_ty(t)),
                Some(None) => "this refinement is inside a function type: a run can't check every input".to_string(),
                None => "this refinement's predicate has `forall`, which no run can check".to_string(),
            };
            let without = self.show_runnable(&sig.cx, &rty);
            self.err(
                Diagnostic::error("E0381", format!("cannot check `{r}~{written}` by running the test"), place)
                    .with_label(label)
                    .with_secondary(at, format!("`{r}`'s type"))
                    .with_help(format!("drop the refinement from `{r}`'s type, `{r}~{without}`, and state what you need of `{r}` as a postcondition, which runs")),
            );
        }
        if !has_post && has_result && unrunnable.is_none() {
            let r = crate::core::local_named(&sig.result_name);
            let rty = eval(&self.g, &sig.cx.env(), &sig.result);
            let action = matches!(force(&self.g, rty), Val::TyCon(t, _) if Some(t) == self.g.well_known.io);
            let help = if action {
                format!("state what the action must give: `{}`", self.example(&format!("{}~Io (ok~Bool, ok)", sig.result_name)))
            } else {
                format!("state what `{r}` must be: `{}`", self.example(&format!("{0}~Bool, {0}", sig.result_name)))
            };
            self.err(
                Diagnostic::error("E0380", format!("test `{test}` doesn't say what it checks"), name.span)
                    .with_label(format!("no postcondition on `{r}`"))
                    .with_help(help),
            );
        }
    }
}

impl Elab {
    /// An example of code for a `help:`, as the module refers to the names
    /// in it; a word that names nothing in scope is a local.
    fn example(&self, text: &str) -> String {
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
        let name = self.g.defs[d.0 as usize].name.to_string();
        match &e.kind {
            ExprKind::Con(n) if inside && !anon && *n == name => Some(e.span),
            ExprKind::Refine(r) if inside && anon && r.arrow.is_none() => Some(e.span),
            ExprKind::Refine(r) => {
                let inner = inside || r.arrow.is_some();
                self.refinement_written(&r.dom, d, inner).or_else(|| r.arrow.as_ref().and_then(|(_, c)| self.refinement_written(c, d, true)))
            }
            ExprKind::Arrow(a, b) => self.refinement_written(a, d, true).or_else(|| self.refinement_written(b, d, true)),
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
                let sealed = match &h.kind {
                    ExprKind::Con(n) => match self.resolve(n, true) {
                        Some(Sym::Ty(t)) => {
                            let wk = &self.g.well_known;
                            self.g.tys[t.0 as usize].is_abstract && Some(t) != wk.array && Some(t) != wk.list && Some(t) != wk.io
                        }
                        _ => false,
                    },
                    _ => false,
                };
                args.into_iter().rev().find_map(|a| self.refinement_written(a, d, inside || sealed))
            }
            _ => None,
        }
    }

    /// `v` with the refinements a run can't check removed, as a
    /// diagnostic shows a type: those inside a function type or a sealed
    /// type, and those with `forall`. The others are kept: a run checks them.
    fn show_runnable(&self, cx: &Cx, v: &Val) -> String {
        let t = quote(&self.g, cx.lvl(), v);
        let t = self.runnable_tm(&t, cx.lvl(), false);
        let shown = crate::core::show_marked(&self.g, cx, &t);
        // After `r~`, a function type is written in parentheses.
        if matches!(t, Tm::Pi(..)) { format!("({shown})") } else { shown }
    }

    fn runnable_tm(&self, t: &Tm, lvl: usize, inside: bool) -> Tm {
        let wk = &self.g.well_known;
        // A refinement alias applied: dropped where a run can't check it.
        let (h, _) = t.spine_cloned();
        if let Tm::Def(d) = h {
            if self.alias_preds.contains_key(d) {
                let unrunnable = inside || self.alias_preds[d].iter().any(|p| !Self::forall_free(&p.tm));
                if unrunnable {
                    let v = eval(&self.g, &crate::core::Env::from((0..lvl).map(Val::var).collect::<Vec<_>>()), t);
                    if let Some(u) = unfold(&self.g, &v) {
                        let base = quote(&self.g, lvl, &u);
                        return self.runnable_tm(&base, lvl, inside);
                    }
                }
            }
        }
        match t {
            Tm::TyConApp(id, args) => {
                let sealed = self.g.tys[id.0 as usize].is_abstract && Some(*id) != wk.array && Some(*id) != wk.list && Some(*id) != wk.io;
                Tm::TyConApp(*id, args.iter().map(|a| self.runnable_tm(a, lvl, inside || sealed)).collect())
            }
            Tm::Pi(..) => t.map_sub(|x, n| self.runnable_tm(x, lvl + n, true)),
            _ => t.map_sub(|x, n| self.runnable_tm(x, lvl + n, inside)),
        }
    }
}
