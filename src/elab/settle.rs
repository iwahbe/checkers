//! A module's own functions proved on demand (§8.9): a value known at
//! compile time may need a function of the module being checked, or of a
//! module being proved (an imported one too), which runs only once it is
//! proved. Its recursive group and every function it reaches are proved
//! then, in dependency order, their termination and their obligations, and
//! the proofs phase uses those proofs rather than asking again.

use super::*;
use crate::native::called::{Called, Memo, Reach, Reached};

/// What was proved before the proofs phase (§8.9), which that phase then
/// takes as proved.
#[derive(Default)]
pub struct Early {
    /// This module's functions (and constants) found proved: they may run.
    pub settled: HashSet<DefId>,
    /// Those found not to be (an error, an obligation not proved, or
    /// something not checked yet that can't be now): they don't run.
    pub unsettled: HashSet<DefId>,
    /// Those being proved now: they don't run yet (a call of one in its own
    /// obligations, whose value would be a fact, isn't known).
    pub proving: HashSet<DefId>,
    /// Fields whose types' obligations were asked for (`field_proved`), and
    /// whether they are proved.
    pub fields: HashMap<(ConId, usize), bool>,
    /// Recursive groups whose guessed measure was proved (#641), each with
    /// how many obligations that took. The other obligations proved say so
    /// themselves (`KeptOb::proved`).
    pub guesses: HashMap<Vec<DefId>, usize>,
}

/// What `Elab::may_run` found, kept between its calls.
#[derive(Default)]
pub struct Runs<'a> {
    by: Option<Owners<'a>>,
    /// Definitions found proved, with everything they reach, where that is
    /// neither the printer nor `size`: what those call depends on the run.
    ran: HashSet<DefId>,
    /// Whether what was reached is proved itself.
    proved: HashMap<Reached, bool>,
    described: Memo,
}

/// The program's obligations: each definition's, and those of no
/// definition, by module.
#[derive(Default)]
struct Owners<'a> {
    owned: HashMap<Reached, Vec<&'a KeptOb>>,
    loose: HashMap<String, Vec<&'a KeptOb>>,
}

impl Elab {
    /// May `d`, of the module being checked or proved, run at compile time?
    /// Only once it is proved: its recursive group and every function it
    /// reaches in its module, each group proved here, dependencies first,
    /// if not already.
    pub fn settle(&self, d: DefId) -> bool {
        {
            let early = self.early.borrow();
            if early.settled.contains(&d) {
                return true;
            }
            if early.unsettled.contains(&d) || early.proving.contains(&d) {
                return false;
            }
        }
        // What `d` reaches in its module, and the calls between them.
        let module = self.g.defs[d.0 as usize].module.clone();
        let mine = |x: DefId| self.g.defs.get(x.0 as usize).is_some_and(|i| i.module == module);
        let mut nodes: Vec<DefId> = vec![d];
        let mut index: HashMap<DefId, usize> = HashMap::from([(d, 0)]);
        let mut edges: Vec<Vec<usize>> = Vec::new();
        let mut k = 0;
        while k < nodes.len() {
            let x = nodes[k];
            let mut used = Vec::new();
            if let Some(b) = &self.g.defs[x.0 as usize].body {
                crate::core::defs_in(b, &mut used);
            }
            let mut out = Vec::new();
            for u in used.into_iter().filter(|u| mine(*u)) {
                let n = *index.entry(u).or_insert_with(|| {
                    nodes.push(u);
                    nodes.len() - 1
                });
                out.push(n);
            }
            edges.push(out);
            k += 1;
        }
        for scc in super::order::sccs(&edges) {
            let members: Vec<DefId> = scc.iter().map(|&i| nodes[i]).collect();
            if members.iter().all(|m| self.early.borrow().settled.contains(m)) {
                continue;
            }
            if members.iter().any(|m| self.early.borrow().proving.contains(m)) {
                return false;
            }
            self.early.borrow_mut().proving.extend(members.iter().copied());
            let ok = members.iter().all(|m| !self.early.borrow().unsettled.contains(m)) && self.settle_group(&module, &members);
            let mut early = self.early.borrow_mut();
            for m in &members {
                early.proving.remove(m);
            }
            if ok {
                early.settled.extend(members);
            } else {
                // Nothing that reaches it runs either.
                early.unsettled.extend(members);
                early.unsettled.insert(d);
                return false;
            }
        }
        true
    }

    /// Whether a call of a class's function may still have obligations to
    /// add at the module's end: its dictionary isn't known yet, or was
    /// found through a refinement alias (#226). One known otherwise has
    /// none.
    fn class_call_waits(&self, p: &PendingPre) -> bool {
        let (Tm::Def(f), spine) = p.call.spine() else { return false };
        let Some(lay) = self.method_layout(*f) else { return false };
        let Some(Tm::Meta(m)) = spine.get(lay.dict).map(|d| d.head()) else { return false };
        let m = *m;
        let unsolved = matches!(force_meta(&self.g, Val::Neutral(Head::Meta(m), Rc::new(Vec::new()))), Val::Neutral(Head::Meta(_), _));
        unsolved || self.alias_dicts.iter().any(|a| a.meta == Some(m))
    }

    /// Prove one recursive group of module `module`'s functions, whose
    /// callees in the module are proved: false if it can't be, now.
    fn settle_group(&self, module: &str, members: &[DefId]) -> bool {
        let set: HashSet<DefId> = members.iter().copied().collect();
        // Each one checked already, a function or a constant: not a
        // constant whose value needs itself, nor one waiting for its body.
        for m in members {
            let info = &self.g.defs[m.0 as usize];
            let is_fn = self.fn_meta.get(m).is_some_and(|f| f.is_fn);
            if info.body.is_none() || ((members.len() > 1 || self.calls_itself(*m)) && !is_fn) {
                return false;
            }
        }
        // Nor one that isn't known to have levels (SPEC §4): it may never end.
        if self.loading.last().is_some_and(|l| l == module) && !members.iter().all(|m| self.has_levels(*m)) {
            return false;
        }
        let with_errors = self.decls_with_errors(Some(module), &[]);
        if members.iter().any(|m| with_errors.contains(&Sym::Def(*m))) {
            return false;
        }
        // Where they are.
        let spans: Vec<Span> = self
            .decl_spans
            .get(module)
            .map(|ds| ds.iter().filter(|(_, s)| matches!(s, Some(Sym::Def(x)) if set.contains(x))).map(|(sp, _)| *sp).collect())
            .unwrap_or_default();
        let inside = |s: Span| spans.iter().any(|d| d.start <= s.start && s.end <= d.end);
        let owned = |o: &Option<DefId>, s: Span| o.is_some_and(|o| set.contains(&o)) || inside(s);
        let mut guesses = Vec::new();
        let mut measures: Vec<&KeptOb> = Vec::new();
        if self.loading.last().is_some_and(|l| l == module) {
            // The module is being checked: nothing may wait for its end
            // (dictionaries settled only once every body is checked), and
            // termination is checked as its end will check it.
            let waiting = self.pending_uses.iter().any(|p| set.contains(&p.owner))
                || self.pending_class_pres.iter().any(|p| owned(&p.owner, p.span))
                || self.class_calls.iter().any(|p| owned(&p.owner, p.span) && self.class_call_waits(p))
                || self.class_local_calls.iter().any(|(_, p)| owned(&p.owner, p.span))
                || self.alias_dicts.iter().any(|a| owned(&a.owner, a.span))
                || self.class_value_uses.iter().any(|u| inside(u.2))
                || self.waiting.iter().any(|w| inside(w.3))
                || self.late_refinements.iter().any(|r| owned(&r.owner, r.span));
            if waiting {
                return false;
            }
            let fns: Vec<DefId> = members.iter().copied().filter(|m| self.module_fns.contains(m)).collect();
            if !fns.is_empty() {
                self.decide_memberships();
                let held = self.promises_so_far();
                let calls: Vec<CallRec> = self.calls.iter().filter(|c| set.contains(&c.caller)).cloned().collect();
                let rec_calls: Vec<termination::NotedCall> = self.rec_calls.iter().filter(|c| set.contains(&c.caller)).cloned().collect();
                let v = self.termination_verdict(&fns, calls, &held, &rec_calls, false);
                if !v.errors.is_empty() {
                    return false;
                }
                for total in &v.measured {
                    let kept = self.measure_obs.iter().filter(|(a, b, _)| total.contains(a) && total.contains(b));
                    measures.extend(kept.map(|(_, _, o)| o));
                }
                guesses = v.guesses;
            }
        } else {
            // Its end is past: termination was checked there, its errors
            // are among the module's, its measures' obligations among the
            // obligations below, and its guessed measures are to prove.
            let early = self.early.borrow();
            guesses = self
                .guess_groups
                .iter()
                .filter(|g| g.module == module && g.members.iter().any(|m| set.contains(m)) && !early.guesses.contains_key(&g.members))
                .cloned()
                .collect();
        }
        // Their obligations, those of their signatures too.
        let mut obs: Vec<&KeptOb> = self.obligations.iter().filter(|o| o.module == module && owned(&o.owner, o.span)).collect();
        obs.extend(measures);
        self.prove_these(module, obs, guesses.iter().collect())
    }

    /// Module `m`'s proofs are done (`crate::verify::proofs`): what was
    /// kept for them, its obligations, branches to ask about and
    /// conditions to ask whether they can hold, is let go. Its proofs are
    /// remembered (`module_proofs`), so nothing asks for them again.
    pub fn proofs_done(&mut self, m: &str) {
        self.obligations.retain(|o| o.module != m);
        self.probes.retain(|p| p.ob.module != m);
        self.vacuities.retain(|v| v.ob.module != m);
    }

    /// Is type function `d` (a function whose result is a type) proved, its
    /// termination too, so that a type it computes is computed to completion
    /// (§8.9)? Then it unfolds without fuel (`DefInfo::free`); until then it
    /// may never end (#711), so it takes fuel. Asked when its body is
    /// checked and again at its module's end: a failure that only means
    /// "not yet" (something it waits for is checked later) is forgotten,
    /// so it doesn't keep a value that needs it from being known later.
    pub fn settle_type_fn(&mut self, d: DefId) {
        let info = &self.g.defs[d.0 as usize];
        if info.free || info.opaque || info.body.is_none() || !crate::core::is_type_former(&info.ty) {
            return;
        }
        let unsettled = self.early.borrow().unsettled.clone();
        if self.settle(d) {
            self.g.defs[d.0 as usize].free = true;
        } else {
            self.early.borrow_mut().unsettled = unsettled;
        }
    }

    /// May `ts`, closed lemma `def`'s statement, of module `module` at
    /// `span`, run (§13)? Only if the code it runs is proved: the
    /// lemma's own obligations, and those of every
    /// function and constant it reaches, through their bodies, with their
    /// termination (a measure, written or guessed), none of them `partial`;
    /// and so for what the runtime calls to show and measure values
    /// (`Reach`), which is returned for the evaluator to give it.
    /// What isn't proved yet is proved now, a definition's at once, and the
    /// proofs phase takes it as proved; what isn't proved is reported
    /// there. A module proved already with no errors, or remembered so,
    /// needs nothing more.
    pub fn may_run<'a>(&'a self, module: &str, span: Span, def: DefId, ts: &[&Tm], memo: &mut Runs<'a>) -> Option<Called> {
        let by = memo.by.get_or_insert_with(|| self.obligations_by_owner());
        // The lemma's own obligations.
        let inside = |s: Span| span.start <= s.start && s.end <= span.end;
        let loose = by.loose.get(module).into_iter().flatten().copied().filter(|o| inside(o.span));
        let own: Vec<&KeptOb> = loose.chain(by.owned.get(&Reached::Def(def)).into_iter().flatten().copied()).collect();
        if !self.prove_these(module, own, Vec::new()) {
            return None;
        }
        let mut reach = Reach::new(&self.g, memo.described.clone());
        ts.iter().for_each(|t| reach.run(t));
        self.all_proved(reach, memo)
    }

    /// May a value of closed type `ty` be shown as a false closed lemma's
    /// sides are, in the derived form (§9.11)? As `may_run`.
    pub fn may_show<'a>(&'a self, ty: &Tm, memo: &mut Runs<'a>) -> Option<Called> {
        let mut reach = Reach::new(&self.g, memo.described.clone());
        reach.derive(ty);
        self.all_proved(reach, memo)
    }

    /// Is everything `reach` gives proved, and none of it `partial`? What
    /// the runtime may call, if so.
    fn all_proved<'a>(&'a self, mut reach: Reach<'a>, memo: &mut Runs<'a>) -> Option<Called> {
        while let Some(x) = reach.next_reached() {
            if let Reached::Def(d) = x {
                if memo.ran.contains(&d) {
                    reach.pass(d);
                    continue;
                }
            }
            let known = memo.proved.get(&x).copied();
            let proved = known.unwrap_or_else(|| self.itself_proved(x, memo.by.get_or_insert_with(|| self.obligations_by_owner())));
            memo.proved.insert(x, proved);
            if !proved {
                return None;
            }
            if let Reached::Def(d) = x {
                reach.enter(d);
            }
        }
        if !reach.calls() {
            memo.ran.extend(reach.defs());
        }
        Some(reach.called())
    }

    /// Are `x`'s own obligations proved, and its group's guessed measure,
    /// and is it not `partial`?
    fn itself_proved(&self, x: Reached, by: &Owners) -> bool {
        let obs: Vec<&KeptOb> = by.owned.get(&x).into_iter().flatten().copied().collect();
        match x {
            Reached::Def(d) => {
                if self.fn_meta.get(&d).is_some_and(|f| f.partial) {
                    return false;
                }
                let Some(info) = self.g.defs.get(d.0 as usize) else { return false };
                if info.body.is_none() || self.early.borrow().settled.contains(&d) || self.proved_already(&info.module) {
                    return true;
                }
                let gs: Vec<&termination::GuessGroup> = self.guess_groups.iter().filter(|g| g.members.contains(&d)).collect();
                self.prove_these(&info.module, obs, gs)
            }
            Reached::Field(c, _) => {
                let module = &self.g.tys[self.g.cons[c.0 as usize].ty.0 as usize].module;
                self.proved_already(module) || self.prove_these(module, obs, Vec::new())
            }
        }
    }

    /// Are the obligations in the type of constructor `c`'s field `k`
    /// proved, so that it may be computed (§8.9)? As `def_proved`.
    pub fn field_proved(&self, c: ConId, k: usize) -> bool {
        let t = self.g.cons[c.0 as usize].ty;
        let m = &*self.g.tys[t.0 as usize].module;
        if !self.on_demand(m) {
            return self.module_proved(m);
        }
        if let Some(p) = self.early.borrow().fields.get(&(c, k)) {
            return *p;
        }
        let here = |o: &&KeptOb| o.module == m && self.field_around(t, o.span) == Some((c, k));
        let ok = !self.decls_with_errors(Some(m), &[]).contains(&Sym::Ty(t)) && self.prove_these(m, self.obligations.iter().filter(here).collect(), Vec::new());
        self.early.borrow_mut().fields.insert((c, k), ok);
        ok
    }

    /// The field of type `t`'s constructors whose type, as written, holds
    /// `span`.
    fn field_around(&self, t: TyId, span: Span) -> Option<(ConId, usize)> {
        self.g.tys[t.0 as usize].ctors.iter().find_map(|c| {
            let k = self.field_types_at.get(c)?.iter().position(|s| s.is_some_and(|s| s.start <= span.start && span.end <= s.end))?;
            Some((*c, k))
        })
    }

    /// What the declaration of module `module` that holds `span` declares.
    fn declared_around(&self, module: &str, span: Span) -> Option<Sym> {
        self.decl_spans.get(module)?.iter().find(|(s, _)| s.start <= span.start && span.end <= s.end)?.1
    }

    /// Each obligation by what it belongs to: its owner, or the definition
    /// whose declaration it is in (a signature's), or the field whose type
    /// it is in; the others by module.
    fn obligations_by_owner(&self) -> Owners<'_> {
        let mut by = Owners::default();
        for o in &self.obligations {
            let decl = || match self.declared_around(&o.module, o.span)? {
                Sym::Def(d) => Some(Reached::Def(d)),
                Sym::Ty(t) => self.field_around(t, o.span).map(|(c, k)| Reached::Field(c, k)),
                _ => None,
            };
            match o.owner.map(Reached::Def).or_else(decl) {
                Some(x) => by.owned.entry(x).or_default().push(o),
                None => by.loose.entry(o.module.clone()).or_default().push(o),
            }
        }
        by
    }

    /// Prove obligations `obs` and guessed measures `gs` of module `module`
    /// now, those not proved yet (`prove_now`): whether all are.
    fn prove_these(&self, module: &str, mut obs: Vec<&KeptOb>, mut gs: Vec<&termination::GuessGroup>) -> bool {
        // One that isn't an obligation, its type not being `Nat`, isn't
        // asked, so it isn't marked proved either.
        obs.retain(|o| !o.proved.get() && o.only_if_nat.as_ref().is_none_or(|t| crate::verify::smt::is_nat(self, t)));
        gs.retain(|g| !self.early.borrow().guesses.contains_key(&g.members));
        if obs.is_empty() && gs.is_empty() {
            return true;
        }
        let opened: Vec<Obligation> = obs.iter().map(|o| self.kept_obligation(o)).collect();
        let these: Vec<&Obligation> = opened.iter().collect();
        let Some(counts) = crate::verify::prove_now(self, module, &these, &gs) else { return false };
        for o in obs {
            o.proved.set(true);
        }
        self.early.borrow_mut().guesses.extend(gs.into_iter().map(|g| g.members.clone()).zip(counts));
        true
    }

    /// Was module `m` proved already, or remembered so (#628), with no
    /// errors?
    fn proved_already(&self, m: &str) -> bool {
        crate::verify::proved_before(self, m).is_some_and(|v| !v.diags.iter().any(|d| d.is_error()))
    }

    /// Does constant or function `d` use itself?
    fn calls_itself(&self, d: DefId) -> bool {
        let mut used = Vec::new();
        if let Some(b) = &self.g.defs[d.0 as usize].body {
            crate::core::defs_in(b, &mut used);
        }
        used.contains(&d)
    }
}
