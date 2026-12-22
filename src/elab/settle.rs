//! A module's own functions proved on demand (§8.9): a value known at
//! compile time may need a function of the module being checked, or of a
//! module being proved (an imported one too), which runs only once it is
//! proved. Its recursive group and every function it reaches are proved
//! then, in dependency order, their termination and their obligations, and
//! the proofs phase uses those proofs rather than asking again.

use super::*;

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
    /// Obligations proved, by their index in `Elab::obligations`.
    pub obs: HashSet<usize>,
    /// Measure obligations proved, which termination checking adds to
    /// `Elab::obligations` only at the module's end: by where and what.
    pub measures: Vec<(Span, ObKind)>,
    /// Recursive groups whose guessed measure was proved (#641).
    pub guesses: HashSet<Vec<DefId>>,
    /// How many obligations each module had proved so.
    pub counts: HashMap<String, usize>,
}

/// What `Elab::may_run` found, kept between its calls.
#[derive(Default)]
pub struct Runs {
    by: Option<Owners>,
    /// Definitions found proved, with everything they reach.
    ran: HashSet<DefId>,
    /// Definitions with an obligation not proved.
    unproved: HashSet<DefId>,
}

/// Obligations by index in `Elab::obligations`: each definition's, and
/// those of no definition, by module.
#[derive(Default)]
struct Owners {
    owned: HashMap<DefId, Vec<usize>>,
    loose: HashMap<String, Vec<usize>>,
}

impl Early {
    /// Was obligation `o`, at index `k`, proved already?
    pub fn proved(&self, k: usize, o: &KeptOb) -> bool {
        self.obs.contains(&k) || matches!(o.kind, ObKind::Measure { .. }) && self.measures.iter().any(|(s, kind)| *s == o.span && *kind == o.kind)
    }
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
        let mut measures: Vec<Obligation> = Vec::new();
        if self.loading.last().is_some_and(|l| l == module) {
            // The module is being checked: nothing may wait for its end
            // (dictionaries settled only once every body is checked), and
            // termination is checked as its end will check it.
            let waiting = self.pending_class_pres.iter().any(|p| owned(&p.owner, p.span))
                || self.class_calls.iter().any(|p| owned(&p.owner, p.span) && self.class_call_waits(p))
                || self.class_local_calls.iter().any(|(_, p)| owned(&p.owner, p.span))
                || self.alias_dicts.iter().any(|a| owned(&a.owner, a.span))
                || self.class_value_uses.iter().any(|u| inside(u.2))
                || self.waiting.iter().any(|w| inside(w.3));
            if waiting {
                return false;
            }
            let fns: Vec<DefId> = members.iter().copied().filter(|m| self.module_fns.contains(m)).collect();
            if !fns.is_empty() {
                self.decide_memberships();
                let held = self.promises_so_far();
                let calls: Vec<CallRec> = self.calls.iter().filter(|c| set.contains(&c.caller)).cloned().collect();
                let rec_calls: Vec<termination::NotedCall> = self.rec_calls.iter().filter(|c| set.contains(&c.caller)).cloned().collect();
                let v = self.termination_verdict(&fns, calls, &held, &rec_calls);
                if !v.errors.is_empty() {
                    return false;
                }
                for total in &v.measured {
                    let kept = self.measure_obs.iter().filter(|(a, b, _)| total.contains(a) && total.contains(b));
                    measures.extend(kept.map(|(_, _, o)| self.kept_obligation(o)));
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
                .filter(|g| g.module == module && g.members.iter().any(|m| set.contains(m)) && !early.guesses.contains(&g.members))
                .cloned()
                .collect();
        }
        // Their obligations, those of their signatures too.
        let early = self.early.borrow();
        let (ks, mut opened): (Vec<usize>, Vec<Obligation>) = self
            .obligations
            .iter()
            .enumerate()
            .filter(|(k, o)| o.module == module && owned(&o.owner, o.span) && !early.proved(*k, o))
            .map(|(k, o)| (k, self.kept_obligation(o)))
            .unzip();
        drop(early);
        let n = opened.len();
        opened.extend(measures);
        let obs: Vec<&Obligation> = opened.iter().collect();
        let gs: Vec<&termination::GuessGroup> = guesses.iter().collect();
        let Some(proved) = crate::verify::prove_now(self, module, &obs, &gs) else { return false };
        let mut early = self.early.borrow_mut();
        early.obs.extend(ks);
        early.measures.extend(obs[n..].iter().map(|o| (o.span, o.kind.clone())));
        early.guesses.extend(guesses.into_iter().map(|g| g.members));
        *early.counts.entry(module.to_string()).or_default() += proved;
        true
    }

    /// Module `m`'s proofs are done (`crate::verify::proofs`): what was
    /// kept for them, its obligations, branches to ask about and
    /// conditions to ask whether they can hold, is let go. Its proofs are
    /// remembered (`module_proofs`), so nothing asks for them again.
    pub fn proofs_done(&mut self, m: &str) {
        let early = self.early.get_mut();
        let mut kept = 0;
        let index: Vec<Option<usize>> = self
            .obligations
            .iter()
            .map(|o| {
                (o.module != m).then(|| {
                    kept += 1;
                    kept - 1
                })
            })
            .collect();
        early.obs = early.obs.iter().filter_map(|&k| index[k]).collect();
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

    /// May `t`, part of closed lemma `def`'s statement, of module `module`
    /// at `span`, run (§13)? Only if the code it runs is proved: the
    /// lemma's own obligations, and those of every
    /// function and constant it reaches, through their bodies, with their
    /// termination (a measure, written or guessed), none of them `partial`.
    /// What isn't proved yet is proved now, a definition's at once, and the
    /// proofs phase takes it as proved; what isn't proved is reported
    /// there. A module proved already with no errors, or remembered so,
    /// needs nothing more.
    pub fn may_run(&self, module: &str, span: Span, def: DefId, t: &Tm, memo: &mut Runs) -> bool {
        let by = memo.by.get_or_insert_with(|| self.obligations_by_owner());
        // The lemma's own obligations.
        let inside = |s: Span| span.start <= s.start && s.end <= span.end;
        let loose = by.loose.get(module).into_iter().flatten().copied().filter(|&k| inside(self.obligations[k].span));
        let own: Vec<usize> = loose.chain(by.owned.get(&def).into_iter().flatten().copied()).collect();
        if !self.prove_these(module, own, Vec::new()) {
            return false;
        }
        let mut todo = Vec::new();
        crate::core::defs_in(t, &mut todo);
        let mut seen = HashSet::new();
        while let Some(d) = todo.pop() {
            if memo.ran.contains(&d) || !seen.insert(d) {
                continue;
            }
            if memo.unproved.contains(&d) || self.fn_meta.get(&d).is_some_and(|f| f.partial) {
                return false;
            }
            let Some(info) = self.g.defs.get(d.0 as usize) else { return false };
            let Some(b) = &info.body else { continue };
            crate::core::defs_in(b, &mut todo);
            if self.early.borrow().settled.contains(&d) || self.proved_already(&info.module) {
                continue;
            }
            // Its obligations, and its group's guessed measure.
            let early = self.early.borrow();
            let ks: Vec<usize> = by.owned.get(&d).into_iter().flatten().copied().collect();
            let gs: Vec<usize> = (0..self.guess_groups.len()).filter(|&g| self.guess_groups[g].members.contains(&d) && !early.guesses.contains(&self.guess_groups[g].members)).collect();
            drop(early);
            if !self.prove_these(&info.module, ks, gs) {
                memo.unproved.insert(d);
                return false;
            }
        }
        memo.ran.extend(seen);
        true
    }

    /// Each obligation by the definition it belongs to: its owner, or the
    /// declaration it is in (a signature's); the others by module.
    fn obligations_by_owner(&self) -> Owners {
        let mut by = Owners::default();
        for (k, o) in self.obligations.iter().enumerate() {
            let decl = || {
                self.decl_spans.get(&o.module)?.iter().find_map(|(s, sym)| match sym {
                    Some(Sym::Def(d)) if s.start <= o.span.start && o.span.end <= s.end => Some(*d),
                    _ => None,
                })
            };
            match o.owner.or_else(decl) {
                Some(d) => by.owned.entry(d).or_default().push(k),
                None => by.loose.entry(o.module.clone()).or_default().push(k),
            }
        }
        by
    }

    /// Prove obligations `ks` and guessed measures `gs` of module `module`
    /// now, those not proved yet (`prove_now`): whether all are.
    fn prove_these(&self, module: &str, ks: Vec<usize>, gs: Vec<usize>) -> bool {
        let early = self.early.borrow();
        let ks: Vec<usize> = ks.into_iter().filter(|&k| !early.proved(k, &self.obligations[k])).collect();
        let gs: Vec<&termination::GuessGroup> = gs.into_iter().map(|g| &self.guess_groups[g]).filter(|g| !early.guesses.contains(&g.members)).collect();
        drop(early);
        if ks.is_empty() && gs.is_empty() {
            return true;
        }
        let opened: Vec<Obligation> = ks.iter().map(|&k| self.kept_obligation(&self.obligations[k])).collect();
        let these: Vec<&Obligation> = opened.iter().collect();
        let Some(proved) = crate::verify::prove_now(self, module, &these, &gs) else { return false };
        let mut early = self.early.borrow_mut();
        early.obs.extend(ks);
        early.guesses.extend(gs.into_iter().map(|g| g.members.clone()));
        *early.counts.entry(module.to_string()).or_default() += proved;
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
