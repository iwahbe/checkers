//! `test` declarations (§17): what checking one adds to checking a
//! `partial fn`. A test's inputs are made from their types when it runs,
//! so each must be a type whose values can be made (E0377); a capability it
//! takes is given to it confined, so only the capabilities that can be
//! confined may be taken (E0380); its preconditions are run on the inputs
//! (E0378); and it states what it checks, a postcondition (E0379).

use super::decls::Sig;
use super::*;
use crate::syntax::ast::{Constraint, Ident};

/// The capabilities a test may take (§17): each is given to it confined.
pub const TEST_CAPABILITIES: &[(&str, &str)] =
    &[("std.terminal", "Term"), ("std.files", "Fs"), ("std.system", "Env"), ("std.system", "Clock"), ("std.cown", "Sched")];

/// The capabilities a test can't take, and why.
const REFUSED: &[(&str, &str, &str)] = &[
    ("std.system", "System", "it holds every capability, and a test is given only those it names"),
    ("std.system", "Proc", "a process it started could reach outside the test's temporary directory"),
    ("std.system", "Net", "the network is outside the test"),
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
    /// A type whose recursion grows its arguments (`T a` with a field `T
    /// (List a)`): generators would have no end.
    Nested(TyId),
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
        let all = TEST_CAPABILITIES.iter().map(|(m, n)| (*m, *n)).chain(REFUSED.iter().map(|(m, n, _)| (*m, *n)));
        for (m, n) in all {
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
    /// reaches is looked at once for each list of arguments.
    pub fn unmade(&self, lvl: usize, v: &Val) -> Option<(Unmade, Through)> {
        let mut todo: Vec<(Val, Through)> = vec![(v.clone(), Vec::new())];
        let mut seen: HashSet<String> = HashSet::new();
        let mut kinds: HashMap<TyId, String> = HashMap::new();
        let wk = &self.g.well_known;
        while let Some((v, through)) = todo.pop() {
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
                            todo.push((a.clone(), through));
                        }
                        continue;
                    }
                    let info = &self.g.tys[t.0 as usize];
                    if info.is_abstract {
                        return Some((Unmade::Abstract(t), through));
                    }
                    let key = format!("{t:?} {:?}", args.iter().map(|a| quote(&self.g, lvl, a)).collect::<Vec<_>>());
                    if !seen.insert(key.clone()) {
                        continue;
                    }
                    // The same type with other arguments, inside itself:
                    // recursion that grows them.
                    if let Some(k) = kinds.get(&t) {
                        if *k != key && through.iter().any(|(c, _)| self.g.cons[c.0 as usize].ty == t) {
                            return Some((Unmade::Nested(t), through));
                        }
                    }
                    kinds.insert(t, key);
                    for &c in &info.ctors.clone() {
                        if self.con_teqs.get(&c).is_some_and(|q| !q.is_empty()) {
                            return Some((Unmade::Equation(c), through));
                        }
                        let ci = &self.g.cons[c.0 as usize];
                        // The fields' types, over the type's arguments and
                        // the fields before.
                        let mut env: Vec<Val> = args.to_vec();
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
                            todo.push((ft, th));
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
                    Diagnostic::error("E0377", format!("test `{test}`'s input `{shown_param}` is `ghost`"), at)
                        .with_label("a test's inputs are made and given to it when it runs")
                        .with_help("remove `ghost`, or make the value inside the test"),
                );
                continue;
            }
            // The binders before `k` are in scope of its type.
            let cx = sig.cx.clone();
            let lvl = k;
            let tv = eval(&self.g, &crate::core::Env::from(cx.env.to_vec()[..lvl].to_vec()), &ty);
            if let Some((t, m, n)) = self.capability_of(&tv) {
                if let Some((_, _, why)) = REFUSED.iter().find(|(rm, rn, _)| *rm == m && *rn == n) {
                    let shown = self.named_ty(t);
                    let allowed: Vec<String> = TEST_CAPABILITIES.iter().map(|(m, n)| format!("`{}`", self.std_named(m, n))).collect();
                    let help = if n == "System" {
                        format!("take the capabilities the test uses, each a parameter of its own: {}", allowed.join(", "))
                    } else {
                        format!("a test may take {}", allowed.join(", "))
                    };
                    self.err(
                        Diagnostic::error("E0380", format!("a test can't take `{shown}`: {why}"), ty_at)
                            .with_label(format!("`{shown_param}` is a `{shown}`"))
                            .with_help(help),
                    );
                }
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
                Unmade::Nested(t) => {
                    let ty = self.named_ty(t);
                    (format!("`{ty}` holds itself at other arguments{inside}: its values have no bound"), "take the values it is built from, and build it in the test".to_string())
                }
                Unmade::Stuck => (format!("this type doesn't compute to a type{inside}"), "write the type out".to_string()),
            };
            self.err(
                Diagnostic::error("E0377", format!("test `{test}` can't make its input `{shown_param}~{shown_ty}`"), ty_at)
                    .with_label(label)
                    .with_help(help),
            );
        }
        // Its preconditions run on the inputs made.
        for p in sig.preds.iter().filter(|p| !p.is_post && p.alias.is_none()) {
            if !Self::forall_free(&p.tm) {
                self.err(
                    Diagnostic::error("E0378", format!("test `{test}`'s precondition can't run"), p.span)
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
            let at = typing(&sig.result_name).unwrap_or(name.span);
            let alias = self.named_def(d);
            let r = crate::core::local_named(&sig.result_name);
            let label = match why {
                Some(Some(t)) => format!("`{alias}` is inside `{}`, whose values a run can't look into", self.named_ty(t)),
                Some(None) => format!("`{alias}` is inside a function, which a run can't check"),
                None => format!("`{alias}`'s predicate has `forall`, which can't run"),
            };
            self.err(
                Diagnostic::error("E0381", format!("test `{test}`'s result can't be checked by running it"), at)
                    .with_label(label)
                    .with_help(format!("give `{r}` a type a run can check, and state the rest as a postcondition that runs")),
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
                Diagnostic::error("E0379", format!("test `{test}` doesn't say what it checks"), name.span)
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

