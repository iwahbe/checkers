//! Termination (§5.3): structural recursion, `decreasing` measures, `partial`,
//! and measures guessed for recursion that is none of these (#641).

use super::through::{dictionary_unsolved, unsolved, OwnCall};
use super::*;

/// A call between two functions of the module, neither with a measure: what
/// a guessed measure must make smaller (#641).
#[derive(Clone)]
pub struct RecCall {
    pub caller: DefId,
    pub callee: DefId,
    /// The callee's binders' values (implicit ones first).
    pub args: Vec<Val>,
    /// Where it is, with the facts there; its goal is filled in per measure.
    pub ob: Obligation,
}

/// A call between two functions of the module, neither with a measure,
/// which may be recursion (`RecCall`): where it is kept, not yet made an
/// obligation, as most such calls aren't recursion (#641).
#[derive(Clone)]
pub struct NotedCall {
    pub caller: DefId,
    pub callee: DefId,
    pub args: Vec<Val>,
    pub at: KeptOb,
}

/// A measure: its components over a function's binders, and its text.
pub type Measure = (Vec<Tm>, Text);

/// What checking the termination of a module's functions finds
/// (`termination_verdict`), before it is applied.
#[derive(Default)]
pub struct Verdict {
    pub errors: Vec<Diagnostic>,
    /// The total members of each group recursing by `decreasing` measures,
    /// whose calls' measure obligations are to be proved.
    pub measured: Vec<Vec<DefId>>,
    /// The groups whose measure is guessed (#641).
    pub guesses: Vec<GuessGroup>,
}

/// A recursive group whose measure is guessed in the proofs phase (#641).
#[derive(Clone)]
pub struct GuessGroup {
    pub module: String,
    pub members: Vec<DefId>,
    /// Each member's candidates, in the order they are tried.
    pub candidates: Vec<Vec<Measure>>,
    pub calls: Vec<RecCall>,
    /// The recursive calls to report E0301 at, best first: those of a
    /// cycle that isn't structurally smaller, losing its parameter first
    /// (#124).
    pub prefer: Vec<Span>,
    /// What is reported if no candidate is proved, where some member's are
    /// all sizes (a tree's): the cycle whose parameters aren't structurally
    /// smaller, which says more than a size that isn't.
    pub unshrunk: Option<Diagnostic>,
}

impl Elab {
    /// A call that may be recursion with no measure written (#641).
    pub fn note_rec_call(&mut self, cx: &Cx, callee: DefId, args: &[Rc<Tm>], span: Span) {
        let Some(caller) = self.cur_fn else { return };
        if !self.notes_rec_call(caller, callee) {
            return;
        }
        let args: Vec<Val> = args.iter().map(|a| self.eval(cx, a)).collect();
        self.note_rec_call_at(cx, caller, callee, args, span, None);
    }

    /// Whether a call from `caller` to `callee` is noted (`note_rec_call`):
    /// both of this module, total, with no measure written.
    pub(super) fn notes_rec_call(&self, caller: DefId, callee: DefId) -> bool {
        let total = |m: Option<&FnMeta>| m.is_some_and(|m| !m.partial && !m.decreasing);
        total(self.fn_meta.get(&caller)) && total(self.fn_meta.get(&callee)) && *self.g.defs[callee.0 as usize].module == *self.cur
    }

    /// `note_rec_call`, its arguments' values known.
    pub(super) fn note_rec_call_at(&mut self, cx: &Cx, caller: DefId, callee: DefId, args: Vec<Val>, span: Span, via: Option<Text>) {
        let name = self.named_def(caller);
        let at = self.keep_obligation(cx, span, ObKind::Measure { func: name, measure: Text::new(), via, uneven: None }, Text::new(), Val::Error);
        self.rec_calls.push(NotedCall { caller, callee, args, at });
    }

    /// The calls a use brings in with the conditions of what it uses
    /// (§5.3): a function's signature, a refinement alias's predicates, a
    /// type's conditions on its parameters, a constructor's invariants, at
    /// this use's arguments, and in turn the conditions of what those use.
    /// The prover assumes the postcondition of every call in them here, as
    /// of a call written here, so each is a call made here: by `cur_fn`, at
    /// `span`, the use.
    ///
    /// A value a local holds is that local here (`Cx::quote_held`), and so
    /// is the part of an application a local holds (`a1.count`, `a1` a
    /// part a `let` pattern takes from `walk a t`): the calls in a `let`'s
    /// value are checked where it is defined, and a use of the last of a
    /// chain of `let`s doesn't walk the whole chain again.
    ///
    /// A class's function at an instance of this module is the instance's
    /// own there, with its own signature (§9.8), so where a dictionary
    /// isn't known yet the use waits, and so it does where anything else in
    /// its conditions isn't (an implicit argument a later argument fixes):
    /// until its body is checked, or for the module's end.
    ///
    /// A function used as a value, or given only some of its arguments, may
    /// be called with any others its own preconditions allow: `called`, what
    /// is known of them.
    pub fn spec_calls(&mut self, cx: &Cx, t: &Tm, span: Span, head: Span, called: Called) {
        let Some(owner) = self.cur_fn.or(self.cur_const) else { return };
        // An instance's dictionary holds its functions: what uses one of
        // them there is what the dictionary is given to (`member_brings`).
        if matches!(head_of(t), Tm::Def(d) if self.inst_member_of.get(d) == Some(&owner)) {
            return;
        }
        let member = self.has_instances() && matches!(head_of(t), Tm::Def(d) if self.is_class_member(*d));
        if !member && !self.has_conditions(head_of(t)) {
            return;
        }
        let ghost = self.in_spec > 0 || self.in_proof > 0 || self.in_erased > 0 || self.in_have > 0;
        let u = PendingUse { cx: cx.clone(), call: t.clone(), span, head, owner, ghost, called, givens: self.givens.clone() };
        match self.conditions_calls(&u, false) {
            Some(found) => found.into_iter().for_each(|c| self.spec_call(owner, span, c)),
            None => self.pending_uses.push(u),
        }
    }

    /// A call `t` of a class's function that syntax makes (an operator,
    /// a sequence pattern, a `do` block's line), not written by the
    /// function's name: `spec_calls`, as for one that is.
    pub(super) fn implied_call(&mut self, cx: &Cx, t: &Tm, span: Span) {
        self.spec_calls(cx, t, span, span, Called::default());
    }

    /// The uses that waited (`spec_calls`), every unknown solved now that
    /// will be.
    pub(super) fn pending_spec_calls(&mut self) {
        let waited = std::mem::take(&mut self.pending_uses);
        self.waited_uses(waited, true);
    }

    /// The uses by `owner` that waited, its body checked: those whose
    /// unknowns are solved now.
    pub(super) fn owners_spec_calls(&mut self, owner: DefId) {
        let (mine, others) = std::mem::take(&mut self.pending_uses).into_iter().partition(|u| u.owner == owner);
        self.pending_uses = others;
        self.waited_uses(mine, false);
    }

    fn waited_uses(&mut self, waited: Vec<PendingUse>, last: bool) {
        let (saved, givens) = (self.cur_fn, self.givens.clone());
        for mut u in waited {
            self.cur_fn = Some(u.owner);
            self.givens = u.givens.clone();
            u.call = crate::core::zonk_metas(&self.g, u.cx.lvl(), &u.call);
            match self.conditions_calls(&u, last) {
                Some(found) => found.into_iter().for_each(|c| self.spec_call(u.owner, u.span, c)),
                None => self.pending_uses.push(u),
            }
        }
        self.cur_fn = saved;
        self.givens = givens;
    }

    /// The calls the conditions of use `u` make (`spec_calls`), or `None`
    /// if something in them isn't known yet, unless this is the `last` time
    /// to ask.
    fn conditions_calls(&mut self, u: &PendingUse, last: bool) -> Option<Vec<SpecCall>> {
        let (cx, span) = (&u.cx, u.span);
        let instances = self.has_instances();
        let known_now = |e: &Self, cx: &Cx, t: &Tm| if instances { crate::core::zonk_metas(&e.g, cx.lvl(), t) } else { t.clone() };
        let t = &known_now(self, cx, &u.call);
        let mut calls = Vec::new();
        let mut tops = vec![self.held_app(cx, t)];
        let mut who = head_of(t).clone();
        if instances {
            match self.own_member_call(cx, t) {
                OwnCall::Waits if !last => return None,
                // At arguments that can't be told.
                OwnCall::Own(own, None) => calls.extend(self.at_any_arguments(cx, own, t, span)),
                OwnCall::Own(own, Some(direct)) => {
                    // Written in a proof or a type, a call of the
                    // instance's own, not a use of its dictionary.
                    if u.ghost {
                        let args = Some(direct.spine().1.iter().map(|a| self.eval(cx, a)).collect());
                        let member = t.head().clone();
                        self.calls.retain(|c| !(c.caller == u.owner && c.span == u.head && self.dict_defs.contains(&c.callee) && matches!(member, Tm::Def(m) if c.used == [m])));
                        calls.push(SpecCall { cx: cx.clone(), callee: own, args, at: u.head, by: By::Itself });
                    }
                    tops.push(self.held_app(cx, &direct));
                    who = Tm::Def(own);
                }
                _ => {}
            }
        }
        // The use itself (a call's own postcondition speaks of it) is
        // checked where it is written.
        let mut seen: HashSet<(u64, String)> = tops.iter().map(|top| (0, by_levels(cx, top))).collect();
        let who = self.conditions_owner(&who);
        let mut todo: Vec<Follow> =
            tops.into_iter().map(|app| Follow { cx: cx.clone(), path: 0, app, called: u.called.clone(), open: Vec::new(), within: Vec::new() }).collect();
        while let Some(Follow { cx, path, app: t, called, open, mut within }) = todo.pop() {
            if let Tm::Def(d) = t.head() {
                // A class's function's is its instance's own too, below.
                if self.specs.contains_key(d) && !self.is_class_member(*d) {
                    if within.contains(d) {
                        continue;
                    }
                    within.push(*d);
                }
            }
            let (cx, v, conds) = self.conditions(cx, &t, called);
            // A call's postcondition speaks of the call itself, its result:
            // it and the applications in it are where they are written.
            let mut inner = Vec::new();
            self.condition_apps(&cx, path, &open, &cx.quote_held(&self.g, &v), &mut inner);
            let itself: HashSet<String> = inner.into_iter().map(|a| by_levels(&a.cx, &a.tm)).collect();
            for (cx, cond) in conds {
                let mut apps = Vec::new();
                let cond = cx.quote_held(&self.g, &cond);
                if !last && unsolved(&cond) {
                    return None;
                }
                self.condition_apps(&cx, path, &open, &cond, &mut apps);
                for App { cx, path, tm: app, open, arm } in apps {
                    let known = !uses_levels(&cx, &app, &open);
                    let app = known_now(self, &cx, &app);
                    let key = by_levels(&cx, &app);
                    if itself.contains(&key) || !seen.insert((path, key)) {
                        continue;
                    }
                    // A class's function at an instance of this module: the
                    // instance's own, shown as the class's (as written).
                    let mut direct = None;
                    if instances {
                        match self.own_member_call(&cx, &app) {
                            OwnCall::Waits if !last => return None,
                            OwnCall::Own(own, d) => {
                                if d.is_none() || !known {
                                    calls.extend(self.at_any_arguments(&cx, own, &app, u.span));
                                }
                                direct = Some((own, d.filter(|_| known)));
                            }
                            _ => {}
                        }
                        if !last && dictionary_unsolved(&app) {
                            return None;
                        }
                        // What it gives a dictionary may use its instance's
                        // functions at any arguments.
                        for (d, by) in self.dicts_given(&app) {
                            calls.push(SpecCall { cx: cx.clone(), callee: d, args: None, at: u.span, by: By::Dict(by) });
                        }
                    }
                    let (h, args) = app.spine();
                    let shown_head = h;
                    let own_head = direct.as_ref().map(|(own, _)| Tm::Def(*own));
                    let h = own_head.as_ref().unwrap_or(h);
                    if let Tm::Def(g) = h {
                        // A class's dictionary: its functions are checked
                        // where they are defined (#615).
                        if (self.fn_meta.contains_key(g) || self.is_const(*g)) && !self.dict_defs.contains(g) && *self.g.defs[g.0 as usize].module == *self.cur {
                            // On a lambda's parameter its arguments aren't
                            // values here: a use whose measure can't be
                            // compared, shown by the function's name only.
                            let args = match &direct {
                                Some((_, d)) => d.as_ref().map(|d| d.spine().1),
                                None => known.then_some(args),
                            };
                            let args: Option<Vec<Val>> = args.map(|xs| xs.iter().map(|a| self.eval(&cx, a)).collect());
                            // On an arm's fields it doesn't name: the
                            // function's name and the arm.
                            let on_fields = arm.con.filter(|_| known && has_field(&app));
                            let call = crate::core::show_marked(&self.g, &sections_blank(&cx), &by_names(&cx, if known && on_fields.is_none() { &app } else { shown_head }));
                            let (through, mut via) = match &who {
                                Who::Signature(f) => (text!("the signature of {f}"), text!("the signature of {f} calls `{call}` here")),
                                Who::Type(t) => (text!("the type {t}"), text!("the type {t} calls `{call}` here")),
                                Who::Constructor(c) => (text!("the invariants of {c}"), text!("the invariants of {c} call `{call}` here")),
                            };
                            // Arguments a function used as a value may be given.
                            let any: Vec<Text> = (u.cx.lvl()..cx.lvl())
                                .filter(|l| known && on_fields.is_none() && cx.locals[*l].bound && *cx.locals[*l].name != *"_" && uses_levels(&cx, &app, &[*l]))
                                .map(|l| text!("`{}`", crate::core::marked_local(&cx, l, &cx.locals[l].name)))
                                .collect();
                            if !any.is_empty() {
                                via += text!(", for any {}", any.joined(" and "));
                            }
                            if let Some(c) = on_fields {
                                // A list's `::`, as it is written.
                                let con = if Some(c) == self.g.well_known.cons { verbatim("::") } else { crate::core::show_marked(&self.g, &cx, &Tm::Con(c)) };
                                via += text!(", in its arm for `{con}`");
                            } else if known {
                                // The arms whose names it uses, as they are written.
                                let wheres: Vec<Text> = self.nest_wheres(&cx, &arm.wheres).iter().filter(|(_, ls)| uses_levels(&cx, &app, ls)).map(|(s, _)| s.clone()).collect();
                                if !wheres.is_empty() {
                                    via += text!(", where {}", wheres.joined(" and "));
                                }
                            }
                            calls.push(SpecCall { cx: cx.clone(), callee: *g, args, at: span, by: By::Condition { through, via } });
                        }
                    }
                    let follow = |app: Tm| Follow { cx: cx.clone(), path, app, called: Called::default(), open: open.clone(), within: within.clone() };
                    if let Some(d) = direct.and_then(|(_, d)| d) {
                        todo.push(follow(self.held_app(&cx, &d)));
                    }
                    if self.has_conditions(shown_head) {
                        todo.push(follow(self.held_app(&cx, &app)));
                    }
                }
            }
        }
        Some(calls)
    }

    /// A use by `app` of `own`, an instance's function or lemma, by the
    /// class's name, at arguments that can't be told: with all its
    /// signature uses, as one through the dictionary.
    fn at_any_arguments(&self, cx: &Cx, own: DefId, app: &Tm, at: Span) -> Option<SpecCall> {
        let (&callee, Tm::Def(member)) = (self.inst_member_of.get(&own)?, app.head()) else { return None };
        Some(SpecCall { cx: cx.clone(), callee, args: None, at, by: By::Dict(vec![*member]) })
    }

    /// The applications of declarations in `t`, a condition over the
    /// locals of `cx` (`spec_calls`). In a `match`'s arm its fields are
    /// the scrutinee's, and the arm's path condition a fact, as for a
    /// `match` in a body; `path` names the arms it is in (the same arms,
    /// the same name). A lambda's parameter is a local of an application's
    /// own that stands for any value (`App::open`), as those of `cx` in
    /// `open` do.
    fn condition_apps(&self, cx: &Cx, path: u64, open: &[usize], t: &Tm, out: &mut Vec<App>) {
        self.condition_apps_in(cx, path, &Arms { open: open.to_vec(), ..Arms::default() }, t, 0, out);
    }

    /// `condition_apps` under `lam` binders of `t`'s own, whose variables
    /// aren't values in `cx`.
    fn condition_apps_in(&self, cx: &Cx, path: u64, arm: &Arms, t: &Tm, lam: usize, out: &mut Vec<App>) {
        let mut push = |app: Tm| {
            let mut fv = BTreeSet::new();
            crate::core::free_vars(&app, 0, &mut fv);
            let mut app = App { cx: cx.clone(), path, tm: app, open: arm.open.clone(), arm: arm.clone() };
            if fv.iter().all(|i| *i >= lam) {
                app.tm = crate::core::rename_free(&app.tm, 0, &|i| i - lam);
            } else {
                app.open.extend((0..lam).map(|_| app.cx.bind("_", Val::Error, Mult::Zero)));
            }
            out.push(app);
        };
        match t {
            Tm::App(..) | Tm::Def(_) | Tm::TyCon(_) | Tm::Con(_) => {
                let (h, args) = t.spine();
                // Given more arguments than it takes (`f n j`, for an `f n`
                // that gives a function), the call is `f n`: what its value
                // is then given, a `forall`'s `j` too, isn't its argument.
                let takes = match h {
                    Tm::Def(d) => self.specs.get(d).map(|s| s.n_binders).or_else(|| self.fn_meta.get(d).map(|m| m.n_binders())),
                    _ => None,
                };
                if matches!(h, Tm::Def(_) | Tm::TyCon(_) | Tm::Con(_)) {
                    push(takes.map_or(t, |n| applied_to(t, n)).clone());
                } else {
                    self.condition_apps_in(cx, path, arm, h, lam, out);
                }
                for a in args {
                    self.condition_apps_in(cx, path, arm, a, lam, out);
                }
            }
            Tm::TyConApp(_, xs) | Tm::ConApp(_, xs) => {
                let h = match t {
                    Tm::TyConApp(tid, _) => Tm::TyCon(*tid),
                    Tm::ConApp(c, _) => Tm::Con(*c),
                    _ => unreachable!(),
                };
                push(xs.iter().fold(h, |f, x| Tm::App(Rc::new(f), Rc::new(x.clone()), Icit::Expl, Mult::Many, Default::default())));
                for x in xs {
                    self.condition_apps_in(cx, path, arm, x, lam, out);
                }
            }
            // A `match` on a value here: each arm with its fields as the
            // scrutinee's and its path condition a fact.
            Tm::Case(s, c) if lam == 0 && !uses_levels(cx, s, &arm.open) => {
                self.condition_apps_in(cx, path, arm, s, 0, out);
                let sv = self.fact(cx, s);
                let is = |k: ConId| {
                    let (tt, ff) = (self.bool_lit(true), self.bool_lit(false));
                    let n = self.g.cons[k.0 as usize].fields.len();
                    let test = crate::core::CaseTm { branches: vec![(k, n, tt)], lits: vec![], default: Some(ff), moot: Vec::new(), arms: Vec::new(), names: Default::default() };
                    self.fact(cx, &Tm::Case(s.clone(), Rc::new(test)))
                };
                // Each field the arm names is a local of its own here,
                // holding the field: a call on it is shown by its name.
                let visit = |which: String, con: Option<(ConId, &[Name])>, facts: Vec<Val>, fields: Vec<Val>, body: &Tm, out: &mut Vec<App>| {
                    let mut acx = cx.clone();
                    for f in facts {
                        acx.assume(f);
                    }
                    let mut env = cx.env();
                    let mut arms = arm.clone();
                    if let Some((k, names)) = con {
                        let mut levels = Vec::new();
                        for (i, (f, x)) in fields.iter().zip(names).enumerate() {
                            let ty = (&**x != "_").then(|| self.subject_type(cx, &Tm::Field(s.clone(), k, i, Default::default()))).flatten();
                            levels.push(ty.map(|ty| {
                                let l = acx.define(x, ty, f.clone(), Mult::Zero);
                                if let Some(at) = self.binder_span(x) {
                                    acx.local_mut(l).span = Some(at);
                                }
                                l
                            }));
                        }
                        arms.con = Some(k);
                        arms.wheres.push(Where { scrut: sv.clone(), con: k, fields: levels });
                    }
                    for f in fields {
                        env.push(f);
                    }
                    let b = acx.quote_held(&self.g, &eval(&self.g, &env, body));
                    use std::hash::{Hash, Hasher};
                    let mut h = std::collections::hash_map::DefaultHasher::new();
                    (path, format!("{s:?}"), which).hash(&mut h);
                    self.condition_apps_in(&acx, h.finish(), &arms, &b, 0, out);
                };
                for (j, (k, n, body)) in c.branches.iter().enumerate() {
                    let fields = (0..*n).map(|i| self.eval(cx, &Tm::Field(s.clone(), *k, i, Default::default()))).collect();
                    let blank: Vec<Name> = vec![Rc::from("_"); *n];
                    let names = c.names.of(&c.branches, j).unwrap_or(&blank);
                    visit(format!("{k:?}"), (*n > 0).then_some((*k, names)), vec![is(*k)], fields, body, out);
                }
                for (l, body) in &c.lits {
                    let eq = Self::prim_val(Prim::Eq, vec![sv.clone(), Val::Lit(l.clone())]);
                    visit(format!("{l:?}"), None, vec![eq], Vec::new(), body, out);
                }
                if let Some(d) = &c.default {
                    let mut facts: Vec<Val> = c.branches.iter().map(|(k, _, _)| self.is_bool(is(*k), false)).collect();
                    for (l, _) in &c.lits {
                        facts.push(self.is_bool(Self::prim_val(Prim::Eq, vec![sv.clone(), Val::Lit(l.clone())]), false));
                    }
                    visit("_".into(), None, facts, Vec::new(), d, out);
                }
            }
            _ => {
                t.any_sub(|x, n| {
                    self.condition_apps_in(cx, path, arm, x, lam + n, out);
                    false
                });
            }
        }
    }

    /// The arms a call is in, as their patterns are written: `` `xs` is
    /// `y :: rest` ``, each field by the local it is (`_` where the arm
    /// names none). A field no local is that a later arm takes apart is
    /// shown as that arm's pattern, so a tuple is one: `` `p` is `(y, _,
    /// rest)` ``, not `p` and then `p.second`. With each, the locals it shows.
    fn nest_wheres(&self, cx: &Cx, wheres: &[Where]) -> Vec<(Text, Vec<usize>)> {
        // Over the context with `_` in it: one more variable.
        let blank = [Name::from("_")];
        let names = crate::core::Under(cx, &blank);
        let lvl = cx.lvl();
        let scrut = |w: &Where| crate::core::shift(&cx.quote_held(&self.g, &w.scrut), 1, 0);
        let mut taken = vec![false; wheres.len()];
        // The pattern of arm `k`, the arms after it it takes in marked.
        fn pattern(e: &super::Elab, wheres: &[Where], k: usize, scrut: &dyn Fn(&Where) -> Tm, lvl: usize, taken: &mut [bool], levels: &mut Vec<usize>) -> Tm {
            let w = &wheres[k];
            let np = e.g.arity_ty(e.g.cons[w.con.0 as usize].ty);
            let mut args = vec![Tm::Error; np];
            for (i, f) in w.fields.iter().enumerate() {
                args.push(match f {
                    Some(l) => {
                        levels.push(*l);
                        Tm::Var(lvl - l)
                    }
                    None => {
                        let field = Tm::Field(Rc::new(scrut(w)), w.con, i, Default::default());
                        match (k + 1..wheres.len()).find(|j| !taken[*j] && crate::core::tm_eq(&scrut(&wheres[*j]), &field)) {
                            Some(j) => {
                                taken[j] = true;
                                pattern(e, wheres, j, scrut, lvl, taken, levels)
                            }
                            None => Tm::Var(0),
                        }
                    }
                });
            }
            Tm::ConApp(w.con, args)
        }
        let mut out = Vec::new();
        for k in 0..wheres.len() {
            if taken[k] {
                continue;
            }
            let mut levels = Vec::new();
            let pat = pattern(self, wheres, k, &scrut, lvl, &mut taken, &mut levels);
            let pat = crate::core::show_marked(&self.g, &names, &pat);
            out.push((text!("`{}` is `{pat}`", crate::core::show_marked(&self.g, &names, &scrut(&wheres[k]))), levels));
        }
        out
    }

    /// What a use of `h` brings conditions from, as a note names it.
    fn conditions_owner(&self, h: &Tm) -> Who {
        let shown = |t: &Tm| text!("`{}`", crate::core::show_marked(&self.g, &Vec::<Name>::new(), t));
        match h {
            Tm::Def(d) if self.alias_preds.contains_key(d) => Who::Type(shown(h)),
            Tm::TyCon(t) | Tm::TyConApp(t, _) => Who::Type(shown(&Tm::TyCon(*t))),
            Tm::Con(c) | Tm::ConApp(c, _) => Who::Constructor(shown(&Tm::Con(*c))),
            _ => Who::Signature(shown(h)),
        }
    }

    /// Whether `d` is a constant (`let`).
    pub(super) fn is_const(&self, d: DefId) -> bool {
        self.def_class.get(&d) == Some(&"constant")
    }

    /// Whether `h` is a declaration of this module with conditions that
    /// `conditions` gives.
    fn has_conditions(&self, h: &Tm) -> bool {
        let here = |m: &Name| **m == *self.cur;
        match h {
            Tm::Def(d) => {
                here(&self.g.defs[d.0 as usize].module) && (self.alias_preds.contains_key(d) || self.specs.contains_key(d))
            }
            Tm::TyCon(t) | Tm::TyConApp(t, _) => here(&self.g.tys[t.0 as usize].module) && self.ty_conds.contains_key(t),
            Tm::Con(c) | Tm::ConApp(c, _) => {
                let t = self.g.cons[c.0 as usize].ty;
                here(&self.g.tys[t.0 as usize].module) && (self.con_invs.contains_key(c) || self.ty_conds.contains_key(&t))
            }
            _ => false,
        }
    }

    /// Application `t`, over the locals of `cx`, with each value a local
    /// holds as that local (`Cx::quote_held`). A constructor or type
    /// without all its arguments, whose value is a lambda, as written.
    fn held_app(&self, cx: &Cx, t: &Tm) -> Tm {
        let (h, args) = t.spine();
        match h {
            Tm::Con(c) if args.len() < self.g.arity_con(*c) => t.clone(),
            Tm::TyCon(c) if args.len() < self.g.tys[c.0 as usize].params.len() => t.clone(),
            _ => cx.quote_held(&self.g, &self.eval(cx, t)),
        }
    }

    /// The conditions the application `t` brings with it (`spec_calls`),
    /// at its arguments, each with the context it is in: a value about
    /// which they speak and the use doesn't give (an alias's subject) is a
    /// new local there. So is each argument `t` lacks, a function's used as
    /// a value: it may be called with any its own preconditions allow, so
    /// they are facts for what follows them, and each parameter's type is
    /// one's for those after it, but not for its own conditions. `called` is
    /// what more is known of them. With them, `t` in full and
    /// its context.
    #[allow(clippy::type_complexity)]
    fn conditions(&mut self, mut cx: Cx, t: &Tm, called: Called) -> (Cx, Val, Vec<(Cx, Val)>) {
        let (h, args): (Tm, Vec<Tm>) = match t.clone() {
            Tm::TyConApp(tid, xs) => (Tm::TyCon(tid), xs),
            Tm::ConApp(c, xs) => (Tm::Con(c), xs),
            t => {
                let (h, args) = t.spine();
                (h.clone(), args.into_iter().map(|a| (**a).clone()).collect())
            }
        };
        let given = args.len();
        let mut ty = eval(&self.g, &crate::core::Env::new(), &match &h {
            Tm::Def(d) => self.g.defs[d.0 as usize].ty.clone(),
            Tm::TyCon(t) => Elab::pi_of(&self.g.ty_binders(*t).into_iter().map(|(n, i, ty)| (n, Mult::Many, i, ty)).collect::<Vec<_>>(), Tm::Univ(0)),
            Tm::Con(c) => self.con_type(*c),
            _ => {
                let v = self.eval(&cx, t);
                return (cx, v, Vec::new());
            }
        });
        let takes = match &h {
            Tm::Def(d) => self.specs.get(d).map_or(usize::MAX, |s| s.n_binders),
            Tm::TyCon(t) => self.g.tys[t.0 as usize].params.len(),
            Tm::Con(c) => self.g.arity_con(*c),
            _ => 0,
        };
        // Its parameters' types: refinements in them are aliases, whose
        // conditions are found in turn.
        let mut out = Vec::new();
        let mut env: Vec<Val> = args.iter().take(takes).map(|a| self.eval(&cx, a)).collect();
        let mut whole = self.eval(&cx, &h);
        let Called { mut elem, ty: mut given_to } = called;
        for k in 0..takes {
            let Val::Pi(x, m, i, dom, c, _) = self.force(&ty) else { break };
            out.push((cx.clone(), (*dom).clone()));
            if k == env.len() {
                let l = cx.bind(&x, (*dom).clone(), m);
                if let Some(e) = elem.take_if(|_| i == Icit::Expl) {
                    let local = cx.local_mut(l);
                    (local.sub, local.sub_cond) = (Some(e.p), e.cond);
                }
                if let Some(Val::Pi(_, _, Icit::Expl, dom, c, _)) = given_to.take_if(|_| i == Icit::Expl).map(|t| self.force(&t)) {
                    if let Some((d, args)) = self.refined_alias(&dom) {
                        for c in self.alias_chain(None, d, args) {
                            let mut env = c.args;
                            env.push(Val::var(l));
                            cx.assume(self.fact_pred(&c.pred, env));
                        }
                    }
                    given_to = Some(apply_closure(&self.g, &c, Val::var(l)));
                }
                env.push(Val::var(l));
            }
            whole = crate::core::app(&self.g, whole, env[k].clone(), i);
            ty = apply_closure(&self.g, &c, env[k].clone());
        }
        // An error's.
        if takes != usize::MAX && env.len() < takes {
            return (cx, whole, Vec::new());
        }
        let any = env.len() > given;
        let inst = |e: &Elab, cx: &mut Cx, ps: &[Pred], env: &[Val], out: &mut Vec<(Cx, Val)>| {
            for p in ps {
                out.push((cx.clone(), e.inst_pred(p, env.to_vec())));
                if any && !p.is_post {
                    cx.assume(e.fact_pred(p, env.to_vec()));
                }
            }
        };
        match &h {
            Tm::Def(d) if self.alias_preds.contains_key(d) => {
                let base = crate::core::unfold(&self.g, &whole).unwrap_or(Val::Error);
                let l = cx.bind("_", base, Mult::Zero);
                // Its base aliases' conditions too (§7.1).
                out.clear();
                for c in self.alias_chain(None, *d, env) {
                    let mut env = c.args;
                    env.push(Val::var(l));
                    out.push((cx.clone(), self.inst_pred(&c.pred, env)));
                }
            }
            Tm::Def(d) => {
                let Some(spec) = self.specs.get(d).cloned() else { return (cx, whole, Vec::new()) };
                env.push(whole.clone());
                let (posts, pres): (Vec<Pred>, Vec<Pred>) = spec.preds.iter().cloned().partition(|p| p.is_post);
                inst(self, &mut cx, &pres, &env, &mut out);
                out.push((cx.clone(), ty));
                inst(self, &mut cx, &posts, &env, &mut out);
            }
            Tm::TyCon(tid) => {
                out.clear();
                inst(self, &mut cx, &self.ty_conds.get(tid).cloned().unwrap_or_default(), &env, &mut out);
            }
            Tm::Con(c) => {
                out.clear();
                // Its type's too, at the parameters it is given.
                let tid = self.g.cons[c.0 as usize].ty;
                inst(self, &mut cx, &self.ty_conds.get(&tid).cloned().unwrap_or_default(), &env[..self.g.arity_ty(tid)], &mut out);
                inst(self, &mut cx, &self.con_invs.get(c).cloned().unwrap_or_default(), &env, &mut out);
            }
            _ => {}
        }
        (cx, whole, out)
    }

    /// A call that a use by `caller` at `span` brings in with the
    /// conditions of what it uses (`spec_calls`), or the use itself, an
    /// instance's own function or lemma by the class's name.
    ///
    /// It is checked structurally as a call written here is (§5.3): each
    /// explicit argument that is a parameter of `caller`, or a strict part
    /// of one, is recorded as such.
    fn spec_call(&mut self, caller: DefId, span: Span, c: SpecCall) {
        let SpecCall { cx, callee, args, at, by } = c;
        let cx = &cx;
        let (through, via) = match by {
            By::Itself => (None, None),
            By::Condition { through, via } => (Some(through), Some(via)),
            // In a type an instance gives: not a use by its functions.
            By::Dict(_) if self.dict_defs.contains(&caller) => return,
            By::Dict(used) => {
                self.calls.push(CallRec { caller, callee, args: Vec::new(), same: Vec::new(), span: at, conds: Vec::new(), through: None, used, code: false, compared: None });
                return;
            }
        };
        let n = self.specs.get(&callee).map_or_else(|| self.fn_meta.get(&callee).map_or(0, |m| m.n_binders()), |s| s.n_binders);
        let args = args.filter(|a| a.len() >= n);
        let mut rec = CallRec { caller, callee, args: Vec::new(), same: Vec::new(), span: at, conds: Vec::new(), through, used: Vec::new(), code: false, compared: Some(args.is_some()) };
        if let (Some(args), Some(m)) = (&args, self.fn_meta.get(&callee)) {
            for k in 0..m.params.len() {
                let Some(v) = args.get(expl_binder(m.n_implicit, &m.inner, k)) else { break };
                let (part, same) = arg_shape(cx, v);
                if let Some((_, Some(c))) = part {
                    rec.conds.push((k, c));
                }
                rec.args.push(part.map(|(p, _)| p));
                rec.same.push(same);
            }
        }
        self.calls.push(rec);
        if let Some(via) = &via {
            self.spec_vias.entry((at, callee)).or_insert_with(|| via.clone());
        }
        let Some(args) = args else { return };
        let measured = |d: DefId| self.specs.get(&d).is_some_and(|s| s.measure.is_some());
        let (mine, theirs) = (measured(caller), measured(callee));
        if mine && theirs {
            self.measure_obligation(cx, callee, &args[..n], span, via);
            return;
        }
        if !mine && !theirs && self.notes_rec_call(caller, callee) {
            self.note_rec_call_at(cx, caller, callee, args[..n].to_vec(), span, via);
        }
    }

    /// The promises the module's function bodies make (#102): explicit
    /// parameter `k` of `f` is a function called only with strict parts of
    /// parameter `j` if every use of `k` in `f`'s body is such a call, or
    /// passes `k` to a function that promises it. The largest set of
    /// promises that holds, as functions may pass their parameters to each
    /// other (or themselves) recursively.
    fn body_promises(&mut self) -> HashSet<ElemAlt> {
        let fns: Vec<DefId> = std::mem::take(&mut self.body_fns);
        let uses = std::mem::take(&mut self.param_uses);
        let held = self.promises(&fns, &uses);
        for f in &fns {
            let mut ps: Vec<(usize, usize)> = held.iter().filter(|x| x.0 == *f).map(|x| (x.1, x.2)).collect();
            ps.sort();
            self.body_elems.insert(*f, ps);
        }
        held
    }

    /// The promises that hold of the bodies checked so far, which the
    /// module's end decides for all its bodies (`body_promises`).
    pub(super) fn promises_so_far(&self) -> HashSet<ElemAlt> {
        self.promises(&self.body_fns, &self.param_uses)
    }

    /// The promises of `fns`' bodies that hold (`body_promises`), from the
    /// uses of their parameters.
    fn promises(&self, fns: &[DefId], uses: &HashMap<(DefId, usize), Vec<ParamUse>>) -> HashSet<ElemAlt> {
        let mut held: HashSet<ElemAlt> = HashSet::new();
        for f in fns {
            let n = self.fn_meta.get(f).map_or(0, |m| m.params.len());
            for k in 0..n {
                for j in (0..n).filter(|j| *j != k) {
                    held.insert((*f, k, j));
                }
            }
        }
        let empty = Vec::new();
        loop {
            let failed: Vec<ElemAlt> = held
                .iter()
                .copied()
                .filter(|&(f, k, j)| {
                    let us = uses.get(&(f, k)).unwrap_or(&empty);
                    !us.iter().all(|u| u.iter().any(|&(p, c)| p == j && self.cond_holds(c, &held)))
                })
                .collect();
            if failed.is_empty() {
                break;
            }
            for x in failed {
                held.remove(&x);
            }
        }
        held
    }

    /// Whether condition `c` holds: one of its promises does (#102), in
    /// the callee's signature (a precondition that is a membership), or
    /// read from its body (this module's, in `held`, or a `transparent`
    /// function's of another module).
    fn cond_holds(&self, c: Option<u32>, held: &HashSet<ElemAlt>) -> bool {
        let Some(c) = c else { return true };
        self.elem_conds[c as usize].iter().any(|&(d, k, j)| {
            self.specs.get(&d).is_some_and(|s| {
                s.elems.iter().any(|e| e.k == k && e.j == j && self.memberships.borrow().get(&(e.pred, e.c, e.s)) == Some(&true))
            }) || held.contains(&(d, k, j))
                || (*self.g.defs[d.0 as usize].module != *self.cur
                    && self.transparent.contains(&d)
                    && self.body_elems.get(&d).is_some_and(|ps| ps.contains(&(k, j))))
        })
    }

    /// Why condition `cond`, made where `rec` is passed to a function, fails
    /// (#102): E0301's help.
    fn unkept_help(&self, cond: u32, rec: DefId) -> Option<Text> {
        let (head, arg, j) = self.elem_cond_at.get(&cond)?;
        let &(d, k, _) = self.elem_conds[cond as usize].first()?;
        let j = *j;
        let rec = self.named_def(rec);
        let params = self.fn_meta.get(&d).map(|m| m.params.clone()).unwrap_or_default();
        let local = |x: &str| crate::core::mark(crate::core::Marked::Local, x);
        let (pk, pj) = (local(&params.get(k)?.0), local(&params.get(j)?.0));
        let promise = self.specs.get(&d).and_then(|s| s.elems.iter().find(|e| e.k == k && e.j == j).copied());
        let why = match promise {
            Some(e) => {
                let pred = self.named_def(e.pred);
                if self.body_visible(e.pred) && !self.g.defs[e.pred.0 as usize].opaque {
                    text!(
                        "`{pred}`, in its precondition on `{pk}`, isn't a membership: it must be true only of something equal to a part of `{pj}`"
                    )
                } else {
                    text!("`{pred}`, in its precondition on `{pk}`, is sealed, so it can't be seen to be a membership")
                }
            }
            None if self.body_visible(d) => text!(
                "it uses `{pk}` other than by calling it with a part of `{pj}` or passing it on to a function that does"
            ),
            None => text!(
                "its body is sealed; its signature can promise it with a precondition on `{pk}` such as `{}`",
                self.prelude_example(&text!("{pk}~(x~a -> b, contains {pj} x)"), true)
            ),
        };
        Some(text!("`{head}` isn't known to call `{rec}` only with parts of `{arg}`: {why}"))
    }

    /// Decide, for each signature promise a condition names, whether its
    /// predicate is a membership (#102).
    pub(super) fn decide_memberships(&self) {
        // Whether a body is visible depends on the module checked.
        self.memberships.borrow_mut().clear();
        let mut todo = Vec::new();
        for alts in &self.elem_conds {
            for &(d, k, j) in alts {
                for e in self.specs.get(&d).map(|s| s.elems.as_slice()).unwrap_or(&[]) {
                    if e.k == k && e.j == j {
                        todo.push((e.pred, e.c, e.s));
                    }
                }
            }
        }
        for key in todo {
            if !self.memberships.borrow().contains_key(&key) {
                let mut visiting = HashSet::new();
                let m = self.is_membership(key, &mut visiting);
                self.memberships.borrow_mut().insert(key, m);
            }
        }
    }

    /// Whether predicate `pred` is true only where its explicit argument
    /// `s` equals (`==`, which compares structure) a strict part of its
    /// explicit argument `c`, as its body shows (#102): its body must be
    /// visible, as for proofs. A recursive use of a predicate being decided
    /// is assumed to be one: it is total, so this is an induction on its
    /// recursion.
    fn is_membership(&self, key: (DefId, usize, usize), visiting: &mut HashSet<(DefId, usize, usize)>) -> bool {
        if let Some(m) = self.memberships.borrow().get(&key).copied() {
            return m;
        }
        if !visiting.insert(key) {
            return true;
        }
        let (pred, c, s) = key;
        let info = &self.g.defs[pred.0 as usize];
        let partial = self.fn_meta.get(&pred).is_some_and(|m| m.partial);
        let Some(body) = info.body.clone().filter(|_| !info.opaque && !partial && self.body_visible(pred)) else {
            return false;
        };
        let mut ctx = Vec::new();
        let mut t = &body;
        let mut explicit = 0;
        while let Tm::Lam(_, _, i, b) = t {
            ctx.push(match i {
                Icit::Impl => Kind::Other,
                Icit::Expl => {
                    explicit += 1;
                    if explicit - 1 == c {
                        Kind::Container
                    } else if explicit - 1 == s {
                        Kind::Subject
                    } else {
                        Kind::Other
                    }
                }
            });
            t = b;
        }
        let t = t.clone();
        self.only_if_member(&t, &mut ctx, visiting)
    }

    /// Whether `t`, a `Bool`, is `True` only where the subject equals a
    /// strict part of the container (#102).
    fn only_if_member(&self, t: &Tm, ctx: &mut Vec<Kind>, visiting: &mut HashSet<(DefId, usize, usize)>) -> bool {
        let wk = &self.g.well_known;
        let (tc, fc) = (wk.true_con, wk.false_con);
        match t {
            Tm::ConApp(con, args) => args.is_empty() && Some(*con) == fc,
            Tm::Con(con) => Some(*con) == fc,
            Tm::PrimApp(Prim::Eq, xs, _) if xs.len() == 2 => {
                let (a, b) = (kind_of(&xs[0], ctx), kind_of(&xs[1], ctx));
                matches!((a, b), (Kind::Part, Kind::Subject) | (Kind::Subject, Kind::Part))
            }
            Tm::Let(_, _, _, v, b) => {
                let k = kind_of(v, ctx);
                ctx.push(k);
                let r = self.only_if_member(b, ctx, visiting);
                ctx.pop();
                r
            }
            Tm::Case(scrut, ct) => {
                let field = match kind_of(scrut, ctx) {
                    Kind::Container | Kind::Part => Kind::Part,
                    _ => Kind::Other,
                };
                let ct = ct.clone();
                for (con, n, b) in &ct.branches {
                    let before = ctx.len();
                    ctx.extend(std::iter::repeat_n(field, *n));
                    let mut ok = self.only_if_member(b, ctx, visiting);
                    ctx.truncate(before);
                    // `if c then b else …`: `c` true too.
                    if !ok && *n == 0 && Some(*con) == tc {
                        ok = self.only_if_member(scrut, ctx, visiting);
                    }
                    if !ok {
                        return false;
                    }
                }
                ct.lits.iter().all(|(_, b)| self.only_if_member(b, ctx, visiting))
                    && ct.default.as_ref().is_none_or(|b| self.only_if_member(b, ctx, visiting))
            }
            Tm::App(..) => {
                // A class's function at a known instance: the instance's.
                if let Some(u) = self.member_at_instance(ctx.len(), t) {
                    return self.only_if_member(&u, ctx, visiting);
                }
                let (head, args) = t.spine();
                let Tm::Def(d) = head else { return false };
                let d = *d;
                let expl: Vec<Kind> = args
                    .iter()
                    .zip(app_icits(t))
                    .filter(|(_, i)| *i == Icit::Expl)
                    .map(|(a, _)| kind_of(a, ctx.as_slice()))
                    .collect();
                for (s2, ks) in expl.iter().enumerate() {
                    if *ks != Kind::Subject {
                        continue;
                    }
                    for (c2, kc) in expl.iter().enumerate() {
                        if matches!(kc, Kind::Container | Kind::Part) && self.is_membership((d, c2, s2), visiting) {
                            return true;
                        }
                    }
                }
                false
            }
            _ => false,
        }
    }

    /// `calls` with each use of an instance's dictionary in a proof or a
    /// type (§9.8) as what it relies on: such a use builds no dictionary,
    /// so it uses the instance's functions, as a call of them does (the
    /// class's lemma is the instance's own), and
    /// relies on its lemmas only where the definition used does
    /// (`relies_on_lemmas`); then it is a use of the whole dictionary, as
    /// in code. Those, by caller and span: the definition used, and the
    /// references by which it relies on a class's lemma.
    #[allow(clippy::type_complexity)]
    fn ghost_dict_calls(&self, calls: Vec<CallRec>, whole: bool) -> (Vec<CallRec>, HashMap<(DefId, Span), (DefId, Vec<(DefId, DefId, Span)>)>) {
        let mut relying = HashMap::new();
        if !calls.iter().any(|c| self.dict_defs.contains(&c.callee)) {
            return (calls, relying);
        }
        // The module's own references, not yet among `def_refs`.
        let refs = self.refs(calls.iter().chain(&self.calls));
        let brings = if whole { self.member_brings(&refs) } else { HashMap::new() };
        let mut out = Vec::with_capacity(calls.len());
        let call = |c: &CallRec, callee: DefId, through: Option<Text>| CallRec {
            caller: c.caller,
            callee,
            args: Vec::new(),
            same: Vec::new(),
            span: c.span,
            conds: Vec::new(),
            through,
            used: Vec::new(),
            code: c.code,
            compared: Some(false),
        };
        // What the signature of a function of the dictionary uses.
        let brought = |out: &mut Vec<CallRec>, c: &CallRec, m: DefId| {
            for f in brings.get(&m).into_iter().flatten() {
                out.push(call(c, *f, Some(text!("the signature of `{}`", self.named_def(m)))));
            }
        };
        let one = |out: &mut Vec<CallRec>, c: &CallRec, m: DefId| {
            out.push(call(c, m, None));
            brought(out, c, m);
        };
        for c in calls {
            if !self.dict_defs.contains(&c.callee) || self.dict_defs.contains(&c.caller) {
                out.push(c);
                continue;
            }
            // The class's function or lemma itself: the instance's own.
            let member = matches!(c.used[..], [used] if self.is_class_member(used));
            // Compiled: the whole dictionary, and of those it holds, what
            // is used of them; a call of the class's function brings in
            // what its signature uses where it is written (`spec_calls`).
            if c.code {
                if self.is_own_dict(c.callee) {
                    let users = self.users(&c.used, &refs);
                    for m in self.functions_used(c.callee, &users, true, &refs) {
                        out.push(call(&c, m, Some(text!("`instance {}`", self.named_def(c.callee)))));
                        brought(&mut out, &c, m);
                    }
                    if !member {
                        for m in self.functions_used(c.callee, &users, false, &refs) {
                            if self.inst_member_of.get(&m) == Some(&c.callee) {
                                brought(&mut out, &c, m);
                            }
                        }
                    }
                }
                out.push(c);
                continue;
            }
            // In a proof or a type, as a call of it is.
            if member {
                match self.own_member(c.callee, c.used[0]) {
                    Some(m) => one(&mut out, &c, m),
                    None => out.push(c),
                }
                continue;
            }
            let users = self.users(&c.used, &refs);
            if let Some((used, path)) = users.iter().find_map(|u| Some((*u, self.relies_on_lemmas(*u, &refs.calls)?))) {
                relying.insert((c.caller, c.span), (used, path));
                out.push(c);
                continue;
            }
            for f in self.functions_used(c.callee, &users, false, &refs) {
                one(&mut out, &c, f);
            }
        }
        (out, relying)
    }

    pub(super) fn is_lemma(&self, d: DefId) -> bool {
        self.class_lemmas.contains(&d) || self.def_class.get(&d) == Some(&"lemma")
    }

    /// How a use of `d` relies on a class's lemma (§9.8): through a
    /// reference to one (`have l x`, an instance's or the class's) in `d`,
    /// or in what it uses in turn, whose proofs may rest on it. A
    /// dictionary used is its functions, never its lemmas, which only a
    /// `have` brings in. Each reference on the way, from `d` to the lemma:
    /// the definition making it, the one it refers to, and where it is.
    /// `local`: the module's own references.
    fn relies_on_lemmas(&self, d: DefId, local: &HashMap<DefId, Vec<(DefId, Span)>>) -> Option<Vec<(DefId, DefId, Span)>> {
        let class_lemma = |x: DefId| self.class_lemmas.contains(&x) || (self.inst_member_of.contains_key(&x) && self.def_class.get(&x) == Some(&"lemma"));
        // Each definition reached: the reference that reached it.
        let mut from: HashMap<DefId, (DefId, Span)> = HashMap::new();
        let mut todo = vec![d];
        while let Some(x) = todo.pop() {
            let refs = self.def_refs.get(&x).into_iter().flatten().chain(local.get(&x).into_iter().flatten());
            for &(y, at) in refs {
                if self.dict_defs.contains(&x) && self.is_lemma(y) {
                    continue;
                }
                if class_lemma(y) {
                    let mut path = vec![(x, y, at)];
                    let mut z = x;
                    while let Some(&(w, at)) = from.get(&z) {
                        path.push((w, z, at));
                        z = w;
                    }
                    path.reverse();
                    return Some(path);
                }
                if y != d && !from.contains_key(&y) {
                    from.insert(y, (x, at));
                    todo.push(y);
                }
            }
        }
        None
    }

    /// Constant `d`, whose value needs itself by `calls` (E0225), by the
    /// shortest way: a call a signature brings in is shown where it is.
    fn constant_needs_itself(&self, d: DefId, calls: &[CallRec]) -> Diagnostic {
        let mut by: HashMap<DefId, Vec<&CallRec>> = HashMap::new();
        for c in calls {
            by.entry(c.caller).or_default().push(c);
        }
        let mut from: HashMap<DefId, &CallRec> = HashMap::new();
        let mut queue = std::collections::VecDeque::from([d]);
        while let Some(x) = queue.pop_front().filter(|_| !from.contains_key(&d)) {
            for c in by.get(&x).into_iter().flatten() {
                if let std::collections::hash_map::Entry::Vacant(e) = from.entry(c.callee) {
                    e.insert(c);
                    queue.push_back(c.callee);
                }
            }
        }
        let mut way = Vec::new();
        let mut x = d;
        while let Some(c) = from.get(&x) {
            way.push(*c);
            x = c.caller;
            if x == d {
                break;
            }
        }
        way.reverse();
        let chain: Vec<Sym> = std::iter::once(d).chain(way.iter().map(|c| c.callee)).map(Sym::Def).collect();
        let mut e = self.depends_on_itself(&chain);
        for c in way {
            if let (Some(t), Some(_)) = (self.via(c), &c.through) {
                e = e.with_secondary(c.span, t.clone());
            }
        }
        e
    }

    /// `told`: the declarations whose cycle is reported already
    /// (`check_needs`).
    pub(super) fn check_termination(&mut self, told: &HashSet<DefId>) {
        self.resolve_elem_preds();
        self.decide_memberships();
        let held = self.body_promises();
        let mut fns: Vec<DefId> = std::mem::take(&mut self.module_fns);
        let calls: Vec<CallRec> = std::mem::take(&mut self.calls);
        // A constant's value makes calls too, and can't need itself.
        for c in &calls {
            if self.is_const(c.caller) && !fns.contains(&c.caller) {
                fns.push(c.caller);
            }
        }
        fns.retain(|d| !told.contains(d));
        let rec_calls: Vec<NotedCall> = std::mem::take(&mut self.rec_calls);
        // What the module's definitions use, for those checked later (§9.8).
        for c in &calls {
            self.def_refs.entry(c.caller).or_default().push((c.callee, c.span));
        }
        let v = self.termination_verdict(&fns, calls, &held, &rec_calls, true);
        self.elem_conds.clear();
        self.elem_cond_at.clear();
        self.spec_vias.clear();
        for d in v.errors {
            self.err(d);
        }
        // `decreasing` measures are proof obligations at each call in the group (§5.3).
        for total in &v.measured {
            for (caller, callee, ob) in std::mem::take(&mut self.measure_obs) {
                if total.contains(&caller) && total.contains(&callee) {
                    let ob = self.with_reps(ob);
                    self.obligations.push(ob);
                } else {
                    self.measure_obs.push((caller, callee, ob));
                }
            }
        }
        // No measure written: one is guessed, and proved, later (#641).
        for g in v.guesses {
            self.guessed.extend(g.members.iter().copied());
            self.guess_groups.push(g);
        }
    }

    /// The termination of `fns` (§5.3), whose calls are `calls`, with the
    /// promises `held` their bodies make (#102): what checking it reports
    /// and needs proved, without applying it, so it can also be asked of a
    /// module's functions before the module is checked (§8.9: they are
    /// proved on demand). `whole`: the module is
    /// checked, so what its signatures use is known.
    pub fn termination_verdict(&self, fns: &[DefId], calls: Vec<CallRec>, held: &HashSet<ElemAlt>, rec_calls: &[NotedCall], whole: bool) -> Verdict {
        let mut v = Verdict::default();
        let (mut calls, relying) = self.ghost_dict_calls(calls, whole);
        // Parts that hold only if a promise does (#102).
        let mut unkept: HashMap<Span, Text> = HashMap::new();
        for c in &mut calls {
            for &(i, cond) in &c.conds {
                if !self.cond_holds(Some(cond), held) {
                    c.args[i] = None;
                    if let Some(help) = self.unkept_help(cond, c.callee) {
                        unkept.entry(c.span).or_insert(help);
                    }
                }
            }
        }
        let idx: HashMap<DefId, usize> = fns.iter().enumerate().map(|(i, d)| (*d, i)).collect();
        let n = fns.len();
        let mut edges: Vec<Vec<usize>> = vec![Vec::new(); n];
        for c in &calls {
            if let (Some(&a), Some(&b)) = (idx.get(&c.caller), idx.get(&c.callee)) {
                edges[a].push(b);
            }
        }
        // In one order whatever order the calls were found in (an
        // instance's functions are reached through its dictionary in no
        // particular order), so the groups, and their measures'
        // obligations, come in one order too.
        for e in &mut edges {
            e.sort_unstable();
            e.dedup();
        }

        // A total function may not call a partial one.
        for c in &calls {
            let caller = self.fn_meta.get(&c.caller).cloned().unwrap_or_default();
            let callee = self.fn_meta.get(&c.callee).cloned().unwrap_or_default();
            // A default an instance takes (#338) makes its default's
            // calls, which the default's check in the class reports.
            if !caller.partial && callee.partial && !self.copy_defs.contains_key(&c.caller) {
                let shown = super::classes::shown_fn(&self.named_def(c.caller));
                // A class's function can't be made `partial` (a lemma's
                // references are E0302 where they are made).
                let help = if caller.member {
                    text!("a class's functions, in every instance, must terminate, so {shown} may call only functions that terminate")
                } else {
                    text!("mark {shown} as `partial fn` too")
                };
                v.errors.push(
                    Diagnostic::error("E0302", text!("`{}` is `partial`, so {shown} cannot call it", self.named_def(c.callee)), c.span).with_help(help),
                );
            }
        }

        for scc in super::order::sccs(&edges) {
            let recursive = scc.len() > 1 || edges[scc[0]].contains(&scc[0]);
            if !recursive {
                continue;
            }
            let members: Vec<DefId> = scc.iter().map(|&i| fns[i]).collect();
            // A constant whose value needs itself through these.
            if let Some(&k) = scc.iter().find(|&&i| self.is_const(fns[i])) {
                v.errors.push(self.constant_needs_itself(fns[k], &calls));
                continue;
            }
            // What a call passes isn't known where one name is two (E0350).
            if members.iter().any(|d| self.twice_in.contains(d)) {
                continue;
            }
            let metas: Vec<FnMeta> = members.iter().map(|d| self.fn_meta.get(d).cloned().unwrap_or_default()).collect();
            if metas.iter().all(|m| m.partial || m.decreasing) {
                // `decreasing` measures are proof obligations at each call in the group (§5.3).
                let total: Vec<DefId> = members.iter().zip(&metas).filter(|(_, m)| !m.partial).map(|(d, _)| *d).collect();
                v.errors.extend(self.measure_kinds(&total));
                v.measured.push(total.clone());
                // A recursive use that isn't a full call can't have its measure checked.
                for c in calls.iter().filter(|c| total.contains(&c.caller) && members.contains(&c.callee)) {
                    if !c.compared.unwrap_or_else(|| self.saturated_heads.contains(&c.span)) {
                        let name = self.named_def(c.callee);
                        // Brought in with what a use uses, on a lambda's
                        // parameter in its conditions.
                        if let Some(via) = self.via(c) {
                            v.errors.push(
                                Diagnostic::error(
                                    "E0303",
                                    text!("`{name}` is called here on a lambda's parameter in a condition, so its `decreasing` measure can't be checked"),
                                    c.span,
                                )
                                .with_label(text!("recursive call inside a condition's lambda"))
                                .with_note(via.clone())
                                .with_help(text!("state the condition without calling `{name}` inside a lambda, e.g. with a `match`, or make the recursion structural")),
                            );
                            continue;
                        }
                        v.errors.push(
                            Diagnostic::error(
                                "E0303",
                                text!("`{name}` is used here as a value, so its `decreasing` measure can't be checked"),
                                c.span,
                            )
                            .with_label(text!("recursive use without all its arguments"))
                            .with_help(text!("call it with all its arguments here, e.g. inside a lambda, or make the recursion structural")),
                        );
                    }
                }
                continue;
            }
            let inner: Vec<&CallRec> = calls
                .iter()
                .filter(|c| members.contains(&c.caller) && members.contains(&c.callee))
                .collect();
            let cycle = match size_change(&members, &metas, &inner) {
                Ok(()) => continue,
                Err(cycle) => cycle,
            };
            // Recursion through an instance's dictionary (#615): a use of
            // the class's function at the instance's own type.
            if let Some(c) = inner.iter().find(|c| self.dict_defs.contains(&c.callee) && !self.dict_defs.contains(&c.caller)) {
                let inst = self.named_def(c.callee);
                // In a proof or a type, through what the use relies on.
                if let Some((used, path)) = relying.get(&(c.caller, c.span)) {
                    let caller = self.named_def(c.caller);
                    let shown = self.named_def(*used);
                    let mut d = Diagnostic::error("E0301", text!("`{caller}` relies on itself: `{shown}` relies on the lemmas of `instance {inst}`"), c.span)
                        .with_label(text!("`{shown}` at this instance's own type"));
                    for (k, &(owner, to, at)) in path.iter().enumerate() {
                        let module = self.g.defs[owner.0 as usize].module.to_string();
                        let (owner, to) = (self.named_def(owner), self.named_def(to));
                        let text = if k + 1 == path.len() { text!("`{owner}` uses the class's lemma `{to}` here") } else { text!("`{owner}` uses `{to}` here") };
                        d = d.with_secondary_in(module, at, text);
                    }
                    v.errors.push(d);
                    continue;
                }
                let plain = self.fn_meta.get(&c.caller).map(|m| m.name.clone()).unwrap_or_default();
                let own = crate::core::mark(crate::core::Marked::Def(c.caller), plain.rsplit('.').next().unwrap_or(""));
                let caller = self.named_def(c.caller);
                let mut d = Diagnostic::error("E0301", text!("`{caller}` uses `instance {inst}` itself, so it can't be shown to terminate"), c.span)
                    .with_label(text!("the class's function at this instance's own type"));
                if self.inst_member_of.contains_key(&c.caller) {
                    d = d.with_help(text!("inside the instance, call its own `{own}` (on a smaller part of a parameter), which is checked like any recursion"));
                } else if let Some(via) = inner.iter().find(|x| (x.caller, x.span) == (c.caller, c.span) && !self.dict_defs.contains(&x.callee)).and_then(|x| self.via(x)) {
                    // The signature of what it uses there leads back to it.
                    d = d.with_note(via.clone());
                } else {
                    // Not the instance's own: how the instance uses it, once
                    // for each place (a default's calls are all at the
                    // instance's header).
                    let of = |f: &DefId| self.inst_member_of.get(f) == Some(&c.callee);
                    let mut shown = HashSet::new();
                    for x in inner.iter().filter(|x| of(&x.caller) && !of(&x.callee) && !self.dict_defs.contains(&x.callee) && shown.insert(x.span)) {
                        d = d.with_secondary(x.span, text!("`{}` uses `{}` here", self.named_def(x.caller), self.named_def(x.callee)));
                    }
                }
                v.errors.push(d);
                continue;
            }
            // Report at a call of a cycle that isn't smaller (#109), made by a
            // function without `decreasing`: one passed to a function that
            // isn't known to call it only with parts first (#102), then one
            // that passes on no parameter and no part of one (where the cycle
            // loses what it was recursing on, #124), then one that passes no
            // strict part. A call passing a parameter on unchanged keeps it.
            let unmarked = |c: &CallRec| {
                let k = members.iter().position(|d| *d == c.caller).unwrap();
                !metas[k].partial && !metas[k].decreasing
            };
            let rank = |c: &CallRec| {
                if unkept.contains_key(&c.span) {
                    0
                } else if c.args.iter().chain(&c.same).all(Option::is_none) {
                    1
                } else if c.args.iter().all(Option::is_none) {
                    2
                } else {
                    3
                }
            };
            let in_cycle: Vec<&CallRec> = if cycle.is_empty() { inner.clone() } else { cycle.iter().map(|&i| inner[i]).collect() };
            let mut prefer: Vec<&CallRec> = in_cycle.iter().copied().filter(|c| unmarked(c)).collect();
            prefer.sort_by_key(|c| rank(c));
            for c in inner.iter().copied() {
                if unmarked(c) && !prefer.iter().any(|x| std::ptr::eq(*x, c)) {
                    prefer.push(c);
                }
            }
            // No measure written: one is guessed, and proved, later (#641).
            let spans: Vec<Span> = prefer.iter().map(|c| c.span).collect();
            let guess = self.guess_measure(&members, &metas, &inner, rec_calls, spans);
            let sized = |cs: &Vec<Measure>| cs.iter().all(|m| m.0.iter().all(|t| self.is_size_tm(t)));
            if let Some(g) = guess.as_ref().filter(|g| !g.candidates.iter().any(sized)) {
                v.guesses.push(g.clone());
                continue;
            }
            let bad = prefer.first().copied();
            let unshrunk = 'why: {
                // Through defaults an instance takes (#338): reported at the
                // instance, naming the functions to give there.
                if let (Some(c), Some(copy)) = (bad, members.iter().find_map(|d| self.copy_defs.get(d))) {
                    let short = |d: DefId| match self.copy_defs.get(&d) {
                        Some(c) => self.default_named(d, c).name,
                        None => {
                            let n = self.fn_meta.get(&d).map(|m| m.name.rsplit('.').next().unwrap_or("").to_string()).unwrap_or_default();
                            crate::core::mark(crate::core::Marked::Def(d), &n)
                        }
                    };
                    let copy_d = members.iter().copied().find(|d| self.copy_defs.contains_key(d)).unwrap_or(c.caller);
                    let inst = self.default_named(copy_d, copy).inst;
                    let at = in_cycle.iter().position(|x| std::ptr::eq(*x, c)).unwrap_or(0);
                    let turn: Vec<&CallRec> = in_cycle[at..].iter().chain(&in_cycle[..at]).copied().collect();
                    let mut route: Vec<Text> = turn.iter().map(|x| text!("`{}`", short(x.caller))).collect();
                    route.push(text!("`{}`", short(c.caller)));
                    route.dedup();
                    let mut names: Vec<Text> = members.iter().map(|d| text!("`{}`", short(*d))).collect();
                    names.sort_by_key(|n| crate::core::plain(n));
                    let mut defaults: Vec<Text> = members.iter().filter(|d| self.copy_defs.contains_key(d)).map(|d| text!("`{}`", short(*d))).collect();
                    defaults.sort_by_key(|n| crate::core::plain(n));
                    let both = |xs: &[Text], conj: Text| match xs.split_last() {
                        Some((last, rest)) if !rest.is_empty() => text!("{} {conj} {last}", rest.joined(", ")),
                        _ => xs.joined(""),
                    };
                    let kind = if defaults.len() == 1 { text!("the default") } else { text!("the defaults") };
                    let (msg, note) = if members.len() == 1 {
                        (
                            text!("cannot show that {} terminates at `instance {}`: no argument gets structurally smaller where it calls itself", names[0], inst),
                            None,
                        )
                    } else {
                        (
                            text!("cannot show that {} terminate at `instance {}`: they call each other, and no argument gets structurally smaller", both(&names, text!("and")), inst),
                            Some(text!("the cycle: {}", route.joined(" → "))),
                        )
                    };
                    let mut d = Diagnostic::error("E0301", msg, copy.header).with_label(text!("takes {kind} {}", both(&defaults, text!("and"))));
                    if let Some(note) = note {
                        d = d.with_note(note);
                    }
                    let help = if members.len() == 1 {
                        text!("give {} in the instance, or make the class's default recurse on a part of a parameter it matched on", defaults[0])
                    } else {
                        text!("give {} in the instance", both(&defaults, text!("or")))
                    };
                    break 'why Some(d.with_help(help));
                }
                if let Some(c) = bad {
                    let k = members.iter().position(|d| *d == c.caller).unwrap();
                    let name = self.named_def(c.caller);
                    let name_of = |d: DefId| self.named_def(d);
                    // The cycle, from the call reported: `a` → `b` → `a`.
                    let at = in_cycle.iter().position(|x| std::ptr::eq(*x, c)).unwrap_or(0);
                    let mut turn: Vec<&CallRec> = in_cycle[at..].iter().chain(&in_cycle[..at]).copied().collect();
                    // One call, repeated: it is the cycle.
                    if turn.iter().all(|x| std::ptr::eq(*x, c)) {
                        turn.truncate(1);
                    }
                    let mut route: Vec<Text> = turn.iter().map(|x| text!("`{}`", name_of(x.caller))).collect();
                    route.push(text!("`{name}`"));
                    // The cycle's other calls, each labelled where it is.
                    let steps: Vec<(Span, Text)> = if !cycle.is_empty() && turn.len() > 1 {
                        turn.iter()
                            .filter(|x| x.span != c.span)
                            .map(|x| {
                                let call = match &x.through {
                                    Some(t) => text!("`{}` calls `{}` here, through {t}", name_of(x.caller), name_of(x.callee)),
                                    None => text!("`{}` calls `{}` here", name_of(x.caller), name_of(x.callee)),
                                };
                                (x.span, call)
                            })
                            .collect()
                    } else {
                        Vec::new()
                    };
                    let msg = if members.len() == 1 && turn.len() <= 1 {
                        text!("cannot show that `{name}` terminates: no argument gets structurally smaller in this recursive call")
                    } else if members.len() == 1 {
                        text!("cannot show that `{name}` terminates: no argument gets structurally smaller over these recursive calls in turn")
                    } else if cycle.is_empty() {
                        let names: Vec<Text> = members.iter().map(|&d| text!("`{}`", self.named_def(d))).collect();
                        text!("cannot show that {} terminate: they call each other, and no argument gets structurally smaller", names.joined(", "))
                    } else {
                        let names: Vec<Text> = members.iter().map(|&d| text!("`{}`", self.named_def(d))).collect();
                        text!(
                            "cannot show that {} terminate: they call each other, and no argument gets structurally smaller around {}",
                            names.joined(", "),
                            route.joined(" → ")
                        )
                    };
                    let is_lemma = !metas[k].is_fn;
                    let (msg, label, help) = if is_lemma {
                        (
                            text!("`{name}` uses itself, but not on a smaller argument, so this is not an induction"),
                            text!("the induction hypothesis"),
                            text!(
                                "use `{name}` only on a part of a parameter you matched on, such as `{}` in `{}`, or add `{}` as the first line of its proof",
                                self.prelude_example("rest", false),
                                self.prelude_example("x :: rest", false),
                                self.prelude_example("decreasing <measure>", false)
                            ),
                        )
                    } else {
                        (
                            msg,
                            text!("recursive call"),
                            text!(
                                "recurse on a part of a parameter you matched on, or add `{}` as the first line of `{name}`, or mark it `partial`",
                                self.prelude_example("decreasing <measure>", false)
                            ),
                        )
                    };
                    let help = unkept.get(&c.span).cloned().unwrap_or(help);
                    let mut d = Diagnostic::error("E0301", msg, c.span).with_label(label);
                    for (at, call) in steps {
                        d = d.with_secondary(at, call);
                    }
                    if let Some(via) = self.via(c) {
                        d = d.with_note(via.clone());
                    }
                    break 'why Some(d.with_help(help));
                }
                None
            };
            match guess {
                Some(g) => v.guesses.push(GuessGroup { unshrunk, ..g }),
                None => v.errors.extend(unshrunk),
            }
        }
        // A dictionary's function brings in what its signature uses.
        let notes: HashMap<Span, Text> =
            calls.iter().filter(|c| self.via(c).is_none()).filter_map(|c| Some((c.span, text!("{} uses `{}`", c.through.as_ref()?, self.named_def(c.callee))))).collect();
        for d in v.errors.iter_mut().chain(v.guesses.iter_mut().filter_map(|g| g.unshrunk.as_mut())) {
            if let Some(n) = notes.get(&d.span).filter(|_| d.notes.is_empty()) {
                d.notes.insert(0, n.clone());
            }
        }
        v
    }

    /// Where `c` is a call a use brings in with what it uses: a note saying
    /// which (`spec_calls`).
    fn via(&self, c: &CallRec) -> Option<&Text> {
        c.through.as_ref().and_then(|_| self.spec_vias.get(&(c.span, c.callee)))
    }
}

impl Elab {
    /// A group that calls each other shares one measure, so each part of its
    /// written measures must be a number in all that have it or a size in
    /// all (§5.3): E0304 at the first, in the source, with a part that
    /// differs from an earlier one's.
    fn measure_kinds(&self, group: &[DefId]) -> Option<Diagnostic> {
        let mut measured: Vec<(DefId, &[bool], Text, Span)> = group
            .iter()
            .filter_map(|d| {
                let s = self.specs.get(d)?;
                s.measure.as_ref().map(|(_, t, sp)| (*d, &s.sized[..], t.clone(), *sp))
            })
            .collect();
        measured.sort_by_key(|m| m.3.start);
        // Each part's kind, from the first measure that has it.
        let mut firsts: Vec<usize> = Vec::new();
        let (first, odd, k) = measured.iter().enumerate().find_map(|(j, m)| {
            let k = (0..firsts.len().min(m.1.len())).find(|&k| measured[firsts[k]].1[k] != m.1[k]);
            firsts.resize(firsts.len().max(m.1.len()), j);
            k.map(|k| (&measured[firsts[k]], m, k))
        })?;
        let names: Vec<Text> = measured.iter().map(|m| text!("`{}`", self.named_def(m.0))).collect();
        let names = match names.split_last() {
            Some((last, rest)) if !rest.is_empty() => text!("{} and {last}", rest.joined(", ")),
            _ => names.joined(""),
        };
        let is_fn = |d: DefId| self.fn_meta.get(&d).is_some_and(|m| m.is_fn);
        let verb = if measured.iter().all(|m| !is_fn(m.0)) { text!("use") } else { text!("call") };
        let what = |sized: bool| if sized { text!("a size") } else { text!("a number") };
        let whose = if first.1.len() == 1 {
            text!("`{}`'s measure, `{}`, is {}", self.named_def(first.0), first.2, what(first.1[k]))
        } else {
            text!("part {} of `{}`'s measure, `{}`, is {}", k + 1, self.named_def(first.0), first.2, what(first.1[k]))
        };
        let must = if measured.iter().any(|m| m.1.len() > 1) {
            text!("part {} of their measures must be a size in all that have it, or a number in all", k + 1)
        } else if measured.len() == 2 {
            text!("their measures must both be sizes or both be numbers")
        } else {
            text!("their measures must all be sizes or all be numbers")
        };
        Some(
            Diagnostic::error("E0304", text!("{names} {verb} each other, so {must}"), odd.3)
                .with_label(if odd.1.len() == 1 { what(odd.1[k]) } else { text!("part {} is {}", k + 1, what(odd.1[k])) })
                .with_note(whose)
                .with_help(text!("a size only compares with a size: measure both by a size, or both by a number")),
        )
    }

    /// Is `inner` within `outer`? In a default an instance takes (#338),
    /// each span is one of its own: compared as the spans it copies.
    fn span_within(&self, inner: Span, outer: Span) -> bool {
        let orig = |s: Span| self.copied_from.get(&(self.cur.clone(), s.start)).map_or(s, |c| c.1);
        let (i, o) = (orig(inner), orig(outer));
        i == o || o.start <= i.start && i.end <= o.end
    }
    /// Set up guessing a measure for a recursive group with none written
    /// (#641): every member a total function, every recursive call a full
    /// call, and candidates for each. False if it can't be.
    fn guess_measure(&self, members: &[DefId], metas: &[FnMeta], inner: &[&CallRec], rec_calls: &[NotedCall], prefer: Vec<Span>) -> Option<GuessGroup> {
        if metas.iter().any(|m| m.partial || m.decreasing) {
            return None;
        }
        let calls: Vec<&NotedCall> = rec_calls.iter().filter(|c| members.contains(&c.caller) && members.contains(&c.callee)).collect();
        // Each recursive call must be one we can compare measures at.
        let noted = |c: &CallRec| {
            let brought = |r: &NotedCall| matches!(&r.at.kind, ObKind::Measure { via: Some(_), .. });
            c.compared != Some(false)
                && calls.iter().any(|r| (r.caller, r.callee) == (c.caller, c.callee) && brought(r) == c.through.is_some() && self.span_within(c.span, r.at.span))
        };
        if !inner.iter().all(|c| noted(c)) {
            return None;
        }
        let calls: Vec<RecCall> = calls
            .into_iter()
            .map(|c| RecCall { caller: c.caller, callee: c.callee, args: c.args.clone(), ob: self.kept_obligation(&c.at) })
            .collect();
        let mut candidates = Vec::new();
        for d in members {
            let own: Vec<&RecCall> = calls.iter().filter(|c| c.caller == *d).collect();
            let cs = self.measure_candidates(*d, &own);
            if cs.is_empty() {
                return None;
            }
            candidates.push(cs);
        }
        Some(GuessGroup { module: self.cur.clone(), members: members.to_vec(), candidates, calls, prefer, unshrunk: None })
    }

    /// The `size` (§5.3) of parameter `k` of `n`, of type `dom`.
    fn size_of(&self, n: usize, k: usize, dom: &Val) -> Option<Tm> {
        let pos = crate::core::Pos::NONE;
        let at = Tm::App(Rc::new(Tm::Def(self.size_fn()?)), Rc::new(quote(&self.g, n, dom)), Icit::Impl, crate::core::Mult::Zero, pos);
        Some(Tm::App(Rc::new(at), Rc::new(Tm::Var(n - 1 - k)), Icit::Expl, crate::core::Mult::Many, pos))
    }

    /// The measure `comps` of `d`, over its binders, with the `size` of
    /// each parameter whose `len` it is; `None` if it is none's.
    pub(super) fn measure_by_size(&self, d: DefId, comps: &[Tm]) -> Option<Vec<Tm>> {
        let n = self.specs.get(&d)?.n_binders;
        let mut any = false;
        // The parameter whose `len` a term is.
        let len_of = |t: &Tm| {
            let x = match t {
                Tm::PrimApp(Prim::Len, xs, _) => (*xs.first()?).clone(),
                _ => match t.spine() {
                    (Tm::Def(d), args) if Some(*d) == self.g.well_known.len => args.last()?.as_ref().clone(),
                    _ => return None,
                },
            };
            match x {
                Tm::Var(i) if i < n => Some(n - 1 - i),
                _ => None,
            }
        };
        let by = comps
            .iter()
            .map(|t| match len_of(t) {
                Some(k) => {
                    let mut ty = &self.g.defs[d.0 as usize].ty;
                    for _ in 0..k {
                        let Tm::Pi(_, _, _, _, rest, _) = ty else { return None };
                        ty = rest;
                    }
                    let Tm::Pi(_, _, _, dom, _, _) = ty else { return None };
                    let env: Env = (0..k).map(Val::var).collect::<crate::core::Env>();
                    any = true;
                    self.size_of(n, k, &self.force(&crate::core::eval(&self.g, &env, dom)))
                }
                None => Some(t.clone()),
            })
            .collect::<Option<Vec<Tm>>>()?;
        any.then_some(by)
    }

    /// The measures to try for `d` (#641 a): its parameters' sizes, the
    /// distances the comparisons guarding its recursive calls bound, and
    /// sums of two sizes; each over `d`'s binders.
    fn measure_candidates(&self, d: DefId, calls: &[&RecCall]) -> Vec<Measure> {
        let Some(spec) = self.specs.get(&d) else { return Vec::new() };
        let n = spec.n_binders;
        let wk = &self.g.well_known;
        // The binders' names, for the measures' text.
        let mut names: Vec<Name> = Vec::new();
        let local = |x: &str| crate::core::mark(crate::core::Marked::Local, x);
        let mut sizes: Vec<Measure> = Vec::new();
        // Parameters' `size`s (§5.3): tried after the rest, and never added
        // to anything, as a size isn't a number.
        let mut of_size: Vec<Measure> = Vec::new();
        let mut ty = self.g.defs[d.0 as usize].ty.clone();
        let mut k = 0;
        while let Tm::Pi(x, _, icit, dom, body, _) = ty.clone() {
            if k >= n {
                break;
            }
            let env: Env = (0..k).map(Val::var).collect::<crate::core::Env>();
            let dv = self.force(&crate::core::eval(&self.g, &env, &dom));
            let var = Tm::Var(n - 1 - k);
            if icit == Icit::Expl {
                match &dv {
                    Val::TyCon(id, _) if Some(*id) == wk.int => sizes.push((vec![var.clone()], local(&x))),
                    Val::TyCon(id, _) if [wk.list, wk.string, wk.array].contains(&Some(*id)) => {
                        let len = crate::core::std_named(&self.g, wk.len, "len");
                        sizes.push((vec![Tm::PrimApp(Prim::Len, vec![var.clone()], crate::core::Pos::NONE)], text!("{len} {}", local(&x))))
                    }
                    _ => {}
                }
                // Its size (§5.3): less where it holds less, however deep
                // (the rest `uncons` leaves, a worklist whose first item's
                // parts take its place). A string's is its length, and a
                // number's its distance from zero, tried above.
                match dv {
                    Val::Univ(_) | Val::Pi(..) => {}
                    Val::TyCon(id, _) if [wk.int, wk.string].contains(&Some(id)) => {}
                    dv => {
                        if let Some((f, t)) = self.size_fn().zip(self.size_of(n, k, &dv)) {
                            of_size.push((vec![t], text!("{} {}", self.named_def(f), local(&x))));
                        }
                    }
                }
            }
            names.push(x.clone());
            ty = (*body).clone();
            k += 1;
        }
        let mut out: Vec<Measure> = sizes.clone();
        let push = |m: Measure, out: &mut Vec<Measure>| {
            if !out.iter().any(|o| o.1 == m.1) {
                out.push(m);
            }
        };
        // Guards' distances.
        for c in calls {
            let lvl = c.ob.ctx.len();
            for f in c.ob.facts.iter() {
                let t = quote(&self.g, lvl, f);
                let mut found = Vec::new();
                comparisons(&self.g, &t, true, &mut found);
                for (a, b, strict) in found {
                    let (Some(a), Some(b)) = (reindex(&a, lvl, n, 0), reindex(&b, lvl, n, 0)) else { continue };
                    // Against zero (`0 <= n`, `x < 0`), the distance is the
                    // other side itself, or its negation.
                    let zero = |t: &Tm| matches!(t, Tm::Lit(Lit::Num(0)));
                    let mut dist = match (zero(&a), zero(&b)) {
                        (true, _) => b,
                        (_, true) => Tm::PrimApp(Prim::Neg, vec![a], crate::core::Pos::NONE),
                        _ => Tm::PrimApp(Prim::Sub, vec![b, a], crate::core::Pos::NONE),
                    };
                    if !strict && !matches!(&dist, Tm::Var(_)) {
                        dist = Tm::PrimApp(Prim::Add, vec![dist, Tm::Lit(Lit::Num(1))], crate::core::Pos::NONE);
                    }
                    // Not a constant: it must mention a parameter.
                    let mut lv = Vec::new();
                    super::free_levels_pub(&dist, n, 0, &mut lv);
                    if lv.is_empty() {
                        continue;
                    }
                    let text = crate::core::show_marked(&self.g, &names, &dist);
                    push((vec![dist], text), &mut out);
                }
            }
        }
        // Sums of two sizes (a merge's `length xs + length ys`).
        for i in 0..sizes.len() {
            for j in i + 1..sizes.len() {
                let t = Tm::PrimApp(Prim::Add, vec![sizes[i].0[0].clone(), sizes[j].0[0].clone()], crate::core::Pos::NONE);
                push((vec![t], text!("{} + {}", sizes[i].1, sizes[j].1)), &mut out);
            }
        }
        out.truncate(10);
        for m in of_size {
            push(m, &mut out);
        }
        out
    }
}

/// The comparisons `t` (a fact, true when `pol`) says hold: `(a, b, strict)`
/// for `a < b` (strict) or `a <= b`; through `and`, `or` (false), `not`.
fn comparisons(g: &Globals, t: &Tm, pol: bool, out: &mut Vec<(Tm, Tm, bool)>) {
    let wk = &g.well_known;
    let is_con = |t: &Tm, c: Option<ConId>| matches!(t, Tm::ConApp(k, a) if Some(*k) == c && a.is_empty());
    match t {
        Tm::PrimApp(Prim::Eq, xs, _) if xs.len() == 2 && (is_con(&xs[1], wk.true_con) || is_con(&xs[1], wk.false_con)) => {
            comparisons(g, &xs[0], pol == is_con(&xs[1], wk.true_con), out);
        }
        Tm::PrimApp(p @ (Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge), xs, _) if xs.len() == 2 => {
            let (a, b) = (xs[0].clone(), xs[1].clone());
            // As `lo < hi` or `lo <= hi`.
            let (lo, hi, strict) = match (p, pol) {
                (Prim::Lt, true) => (a, b, true),
                (Prim::Le, true) => (a, b, false),
                (Prim::Gt, true) => (b, a, true),
                (Prim::Ge, true) => (b, a, false),
                (Prim::Lt, false) => (b, a, false),
                (Prim::Le, false) => (b, a, true),
                (Prim::Gt, false) => (a, b, false),
                _ => (a, b, true),
            };
            out.push((lo, hi, strict));
        }
        Tm::Case(c, ct) if ct.lits.is_empty() && ct.default.is_none() && ct.branches.len() == 2 => {
            let br = |k: Option<ConId>| ct.branches.iter().find(|b| Some(b.0) == k && b.1 == 0).map(|b| &b.2);
            let (Some(tb), Some(fb)) = (br(wk.true_con), br(wk.false_con)) else { return };
            if pol && is_con(fb, wk.false_con) {
                // `c and tb`
                comparisons(g, c, true, out);
                comparisons(g, tb, true, out);
            } else if !pol && is_con(tb, wk.true_con) {
                // not (`c or fb`)
                comparisons(g, c, false, out);
                comparisons(g, fb, false, out);
            } else if is_con(tb, wk.false_con) && is_con(fb, wk.true_con) {
                // `not c`
                comparisons(g, c, !pol, out);
            }
        }
        _ => {}
    }
}

/// `t`, a term at level `from`, as a term at level `to` (`to <= from`), if
/// every local it mentions is below `to`.
fn reindex(t: &Tm, from: usize, to: usize, depth: usize) -> Option<Tm> {
    let go = |x: &Tm, d: usize| reindex(x, from, to, d);
    Some(match t {
        Tm::Var(i) if *i < depth => Tm::Var(*i),
        Tm::Var(i) => {
            let lvl = from.checked_sub(1 + (*i - depth))?;
            if lvl >= to {
                return None;
            }
            Tm::Var(to - 1 - lvl + depth)
        }
        Tm::App(a, b, i, m, at) => Tm::App(Rc::new(go(a, depth)?), Rc::new(go(b, depth)?), *i, *m, *at),
        Tm::PrimApp(p, xs, pos) => Tm::PrimApp(p.clone(), xs.iter().map(|x| go(x, depth)).collect::<Option<_>>()?, *pos),
        Tm::ConApp(c, xs) => Tm::ConApp(*c, xs.iter().map(|x| go(x, depth)).collect::<Option<_>>()?),
        Tm::Field(b, c, k, at) => Tm::Field(Rc::new(go(b, depth)?), *c, *k, *at),
        Tm::Def(_) | Tm::Con(_) | Tm::TyCon(_) | Tm::Lit(_) => t.clone(),
        Tm::TyConApp(id, xs) => Tm::TyConApp(*id, xs.iter().map(|x| go(x, depth)).collect::<Option<_>>()?),
        // Anything else without the caller's locals (a type: `size`'s
        // at a known type, `List Int`) is the same over any binders.
        _ => {
            let mut fv = std::collections::BTreeSet::new();
            crate::core::free_vars(t, depth, &mut fv);
            if !fv.is_empty() {
                return None;
            }
            t.clone()
        }
    })
}

/// How an argument relates to a parameter of the caller (#109).
const NONE: u8 = 0;
const SAME: u8 = 1;
const SMALLER: u8 = 2;

/// A size-change graph (#109): from the caller's parameters to the
/// callee's, `rel[i * to_arity + j]` how the callee's parameter `j` relates
/// to the caller's parameter `i`, made by the calls `path` in turn.
#[derive(Clone)]
struct Graph {
    from: usize,
    to: usize,
    rel: Vec<u8>,
    path: Vec<usize>,
}

/// More than this many graphs and the group is refused, as not shown to
/// terminate.
const MAX_GRAPHS: usize = 20_000;

/// Size-change termination (#109; Lee, Jones and Ben-Amram, POPL 2001).
/// Each call relates each of the callee's parameters to the caller's: a
/// strict part of one (`<`), one itself (`=`), or neither. The group
/// terminates if every cycle of calls, composed, makes some parameter
/// strictly smaller: every composed graph from a function to itself that is
/// idempotent has a `<` from a parameter to itself. Otherwise, the calls
/// (indices into `calls`) of a cycle that isn't smaller, or none if there
/// were too many graphs to tell.
fn size_change(members: &[DefId], metas: &[FnMeta], calls: &[&CallRec]) -> Result<(), Vec<usize>> {
    let arity: Vec<usize> = metas.iter().map(|m| m.params.len()).collect();
    let pos = |d: DefId| members.iter().position(|m| *m == d).unwrap();
    let base: Vec<Graph> = calls
        .iter()
        .enumerate()
        .map(|(k, c)| {
            let (from, to) = (pos(c.caller), pos(c.callee));
            let (af, at) = (arity[from], arity[to]);
            let mut rel = vec![NONE; af * at];
            for j in 0..at {
                if let Some(i) = c.args.get(j).copied().flatten().filter(|i| *i < af) {
                    rel[i * at + j] = SMALLER;
                } else if let Some(i) = c.same.get(j).copied().flatten().filter(|i| *i < af) {
                    rel[i * at + j] = SAME;
                }
            }
            Graph { from, to, rel, path: vec![k] }
        })
        .collect();
    let compose = |g: &Graph, h: &Graph| -> Vec<u8> {
        let (a, b, c) = (arity[g.from], arity[g.to], arity[h.to]);
        let mut rel = vec![NONE; a * c];
        for i in 0..a {
            for j in 0..b {
                let x = g.rel[i * b + j];
                if x == NONE {
                    continue;
                }
                for k in 0..c {
                    let y = h.rel[j * c + k];
                    if y != NONE {
                        let r = if x == SMALLER || y == SMALLER { SMALLER } else { SAME };
                        rel[i * c + k] = rel[i * c + k].max(r);
                    }
                }
            }
        }
        rel
    };
    // Every composition of calls, breadth first, so a cycle reported is a
    // short one.
    let mut seen: HashSet<(usize, usize, Vec<u8>)> = HashSet::new();
    let mut all: Vec<Graph> = Vec::new();
    for g in &base {
        if seen.insert((g.from, g.to, g.rel.clone())) {
            all.push(g.clone());
        }
    }
    let mut next = 0;
    while next < all.len() {
        if all.len() > MAX_GRAPHS {
            return Err(Vec::new());
        }
        let g = all[next].clone();
        next += 1;
        for h in base.iter().filter(|h| h.from == g.to) {
            let rel = compose(&g, h);
            if seen.insert((g.from, h.to, rel.clone())) {
                let mut path = g.path.clone();
                path.extend(&h.path);
                all.push(Graph { from: g.from, to: h.to, rel, path });
            }
        }
    }
    for g in all.iter().filter(|g| g.from == g.to) {
        let a = arity[g.from];
        let idempotent = compose(g, g) == g.rel;
        if idempotent && !(0..a).any(|i| g.rel[i * a + i] == SMALLER) {
            return Err(g.path.clone());
        }
    }
    Ok(())
}

/// What a local of a predicate being decided is (#102).
#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Container,
    Part,
    Subject,
    Other,
}

/// `t`'s kind: a local's, or a field of the container or of a part.
fn kind_of(t: &Tm, ctx: &[Kind]) -> Kind {
    match t {
        Tm::Var(i) => ctx.len().checked_sub(i + 1).map_or(Kind::Other, |l| ctx[l]),
        Tm::Field(a, _, _, _) => match kind_of(a, ctx) {
            Kind::Container | Kind::Part => Kind::Part,
            _ => Kind::Other,
        },
        _ => Kind::Other,
    }
}

/// The plicity of each argument of an application, outermost last.
fn app_icits(t: &Tm) -> Vec<Icit> {
    let mut out = Vec::new();
    let mut h = t;
    while let Tm::App(f, _, i, _, _) = h {
        out.push(*i);
        h = f;
    }
    out.reverse();
    out
}

/// Application `t` without its arguments past the first `n`.
fn applied_to(t: &Tm, n: usize) -> &Tm {
    let mut past = t.spine().1.len().saturating_sub(n);
    let mut t = t;
    while let (Tm::App(f, ..), 1..) = (t, past) {
        (t, past) = (f, past - 1);
    }
    t
}

/// The declaration `t` applies, in either form of application.
fn head_of(t: &Tm) -> &Tm {
    match t {
        Tm::TyConApp(..) | Tm::ConApp(..) => t,
        _ => t.head(),
    }
}

/// What a use brings conditions from (`spec_calls`): shown, for a note.
enum Who {
    Signature(Text),
    Type(Text),
    Constructor(Text),
}

/// A call found for a use (`conditions_calls`).
struct SpecCall {
    cx: Cx,
    callee: DefId,
    /// Its arguments, if they are values there.
    args: Option<Vec<Val>>,
    /// Where it is recorded.
    at: Span,
    by: By,
}

/// What brings a call in (`SpecCall`).
enum By {
    /// The use itself.
    Itself,
    /// A condition: whose, for a label, and a note saying so.
    Condition { through: Text, via: Text },
    /// A dictionary given to these, in a condition (`CallRec::used`).
    Dict(Vec<DefId>),
}

/// An application in a condition (`condition_apps`): where it is, with
/// the facts of the arms it is in, which arm, and whether its arguments
/// are values there (not on a lambda's parameter).
struct App {
    cx: Cx,
    path: u64,
    tm: Tm,
    /// The locals of `cx` that stand for any value: the parameters of the
    /// lambdas it is in.
    open: Vec<usize>,
    /// The arms it is in.
    arm: Arms,
}

/// The arms of a condition's `match`es a call is in (`condition_apps`).
#[derive(Clone, Default)]
struct Arms {
    /// The innermost that binds fields: its constructor.
    con: Option<ConId>,
    /// Each that binds fields, outermost first.
    wheres: Vec<Where>,
    /// The locals that stand for any value there (`App::open`).
    open: Vec<usize>,
}

/// An arm that binds fields: the value matched, its constructor, and the
/// local each field is, where the arm names it.
#[derive(Clone)]
struct Where {
    scrut: Val,
    con: ConId,
    fields: Vec<Option<usize>>,
}

/// An application whose conditions are to be followed (`conditions_calls`).
struct Follow {
    cx: Cx,
    path: u64,
    app: Tm,
    called: Called,
    /// `App::open`.
    open: Vec<usize>,
    /// The functions whose signatures it is in: one that needs itself
    /// (through an instance, `check_needs` reports it) is not followed
    /// again, at other arguments each time.
    within: Vec<DefId>,
}

/// `t`, over the locals of `cx`, written the same in any context that
/// extends `cx`.
fn by_levels(cx: &Cx, t: &Tm) -> String {
    let n = cx.lvl();
    format!("{:?}", crate::core::rename_free(t, 0, &|i| n.wrapping_sub(i + 1)))
}

/// Whether `t`, over the locals of `cx`, uses one of the locals `ls`.
fn uses_levels(cx: &Cx, t: &Tm, ls: &[usize]) -> bool {
    let mut fv = BTreeSet::new();
    crate::core::free_vars(t, 0, &mut fv);
    fv.iter().any(|i| cx.lvl().checked_sub(1 + i).is_some_and(|l| ls.contains(&l)))
}

/// Whether `t` reads a field (an arm's, in `condition_apps`).
fn has_field(t: &Tm) -> bool {
    matches!(t, Tm::Field(..)) || t.any_sub(|x, _| has_field(x))
}

/// What an argument value `v` of a call a signature brings in is, as a
/// call in the body sees its argument (`spec_call`): a strict part of
/// parameter `p` if condition `c` holds (`(p, c)`), as a local bound to
/// one is, or a field of one (an arm's, in a condition's `match`); and
/// parameter `p` itself.
fn arg_shape(cx: &Cx, v: &Val) -> (Option<(usize, Option<u32>)>, Option<usize>) {
    let Val::Neutral(Head::Var(l), sp) = v else { return (None, None) };
    let Some(x) = cx.locals.get(*l) else { return (None, None) };
    if sp.is_empty() {
        return (x.sub.map(|p| (p, x.sub_cond)), x.param);
    }
    if !sp.iter().all(|e| matches!(e, Elim::Field(..))) {
        return (None, None);
    }
    let part = match (x.sub, x.param) {
        (Some(p), _) => Some((p, x.sub_cond)),
        (None, Some(p)) => Some((p, None)),
        (None, None) => None,
    };
    (part, None)
}

/// `cx`, for a message: an operator section's parameter (`$a1` in `(+ 1)`),
/// which the source doesn't name, is `_`.
fn sections_blank(cx: &Cx) -> Cx {
    let mut shown = cx.clone();
    for l in (0..cx.lvl()).filter(|l| cx.locals[*l].bound && cx.locals[*l].name.starts_with('$')) {
        if cx.unnamed(l).is_none() {
            shown.local_mut(l).name = "_".into();
        }
    }
    shown
}

/// `t`, over the locals of `cx`, with each field a pattern takes apart
/// (a local named `$…`) shown by the name the pattern binds it to, the
/// innermost local whose value it is.
fn by_names(cx: &Cx, t: &Tm) -> Tm {
    let n = cx.lvl();
    crate::core::rename_free(t, 0, &|i| {
        let Some(l) = n.checked_sub(i + 1).filter(|l| cx.locals[*l].name.starts_with('$')) else { return i };
        let named = (l + 1..n).rev().find(|&k| {
            !cx.locals[k].name.starts_with('$') && matches!(&cx.env[k], Val::Neutral(Head::Var(x), sp) if *x == l && sp.is_empty())
        });
        named.map_or(i, |k| n - k - 1)
    })
}
