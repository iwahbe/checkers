//! Declarations with errors, and what mentions one (§12 *Past errors*):
//! code with a type error is never compiled or run, by a closed lemma, for
//! a value known at compile time, or to show a value.

use super::*;
use crate::core::{Mentions, ANY_LEVEL};

impl Elab {
    /// Record that the declaration being elaborated, if one is, has an
    /// error: also one not filed again (the same error at the same place, in
    /// code several declarations are given, such as an instance's type).
    pub(super) fn note_error(&mut self) {
        self.errors += 1;
        self.with_errors.extend(self.declaring);
        // What was found free of errors may mention it.
        self.error_free.get_mut().clear();
        self.runnable_defs.get_mut().clear();
    }

    /// The type an instance gives its class's type (`ExprKind::InstType`),
    /// the module's `n`th: an error in it is reported at its first use
    /// elaborated, and the uses after are silent, their type what the
    /// error left (§12 *Errors that follow from an error*).
    pub(super) fn inst_type(&mut self, cx: &mut Cx, n: u32, t: &crate::syntax::ast::Expr) -> (Tm, Val) {
        let (errors, diags) = (self.errors, self.diags.len());
        let reported = self.wrong_inst_types.iter().any(|(k, _)| *k == n);
        let ty = self.elab_type(cx, t);
        if reported {
            self.diags.truncate(diags);
        } else if self.errors > errors {
            self.wrong_inst_types.push((n, self.diags.len()));
        }
        (ty, Val::Univ(0))
    }

    /// Diagnostics after the first `len` were dropped: an instance's type
    /// whose error was among them is still to be reported.
    pub(super) fn unreport_inst_types(&mut self, len: usize) {
        self.wrong_inst_types.retain(|(_, diags)| *diags <= len);
    }

    /// The declarations with errors, those of `module` or of every module:
    /// elaborated with one, or with one reported in them. `extra` adds
    /// errors not in `diags`.
    pub(super) fn decls_with_errors(&self, module: Option<&str>, extra: &[(String, Span)]) -> HashSet<Sym> {
        let mut out: HashSet<Sym> = self.with_errors.iter().copied().collect();
        let filed = self.diags.iter().filter(|(_, d)| d.is_error()).map(|(m, d)| (m, d.span));
        for (m, sp) in filed.chain(extra.iter().map(|(m, sp)| (m, *sp))) {
            if module.is_some_and(|only| only != m) {
                continue;
            }
            let at = self.real_span(m, sp).start;
            let decls = self.decl_spans.get(m).into_iter().flatten();
            out.extend(decls.filter(|(d, _)| covers(d, at)).filter_map(|(_, id)| *id));
        }
        out
    }

    /// What `s` mentions: a definition's type and body, a type's parameters
    /// and fields; with `specs`, what is specified of it too, which code
    /// that runs doesn't reach.
    fn mentioned_by(&self, s: Sym, specs: bool) -> Mentions {
        let mut out = Mentions::default();
        let mut add = |t: &Tm| self.g.mentions(t, &mut out);
        match s {
            Sym::Def(d) => {
                let info = &self.g.defs[d.0 as usize];
                add(&info.ty);
                info.body.iter().for_each(&mut add);
                if specs {
                    if let Some(s) = self.specs.get(&d) {
                        s.preds.iter().chain(&s.ensures).for_each(|p| add(&p.tm));
                        s.lets.iter().chain(s.late.iter().map(|l| &l.ty)).for_each(&mut add);
                    }
                    self.alias_preds.get(&d).into_iter().flatten().for_each(|p| add(&p.tm));
                }
            }
            Sym::Ty(t) => {
                let info = &self.g.tys[t.0 as usize];
                info.params.iter().for_each(|(_, ty)| add(ty));
                for c in &info.ctors {
                    self.g.cons[c.0 as usize].fields.iter().for_each(|f| add(&f.3));
                    if specs {
                        self.con_invs.get(c).into_iter().flatten().for_each(|p| add(&p.tm));
                    }
                }
                if specs {
                    self.ty_conds.get(&t).into_iter().flatten().for_each(|p| add(&p.tm));
                }
            }
            Sym::Con(_) | Sym::Len | Sym::Univ => {}
        }
        out
    }

    /// Does type `v`, at level `lvl`, hold a reported error's type, at any
    /// depth: written in it, or what a part of it is computed to (a class's
    /// type, `Option (C.Part (List Int))`, whose instance gives a type with
    /// an error)? What would be wrong with it follows from that error (§12).
    pub(super) fn type_in_error(&self, lvl: usize, v: &Val) -> bool {
        fn written(t: &Tm) -> bool {
            matches!(t, Tm::Error) || t.any_sub(|x, _| written(x))
        }
        if !self.reported_error() {
            return false;
        }
        if written(&crate::core::zonk_metas(&self.g, lvl, &quote(&self.g, lvl, v))) {
            return true;
        }
        let mut work = vec![(lvl, v.clone())];
        while let Some((lvl, v)) = work.pop() {
            match self.force(&v) {
                Val::Error => return true,
                Val::TyCon(_, args) => work.extend(args.iter().map(|a| (lvl, a.clone()))),
                Val::Pi(_, _, _, a, c, _) => {
                    work.push((lvl, (*a).clone()));
                    work.push((lvl + 1, apply_closure(&self.g, &c, Val::var(lvl))));
                }
                Val::Lam(_, _, _, c) => work.push((lvl + 1, apply_closure(&self.g, &c, Val::var(lvl)))),
                Val::Neutral(_, sp) => work.extend(sp.iter().filter_map(|e| if let Elim::App(a, _) = e { Some((lvl, a.clone())) } else { None })),
                _ => {}
            }
        }
        false
    }

    /// Does closed term `t`, or what running it reaches, hold code with a
    /// type error, reported or not? What the runtime's printer reaches too:
    /// the program's `Debug` instances, and the types it computes the
    /// fields' types of (`Globals::runtime_callees`, `Globals::reads_types`).
    pub(super) fn reaches_errors(&self, t: &Tm) -> bool {
        let with_errors = self.decls_with_errors(None, &[]);
        let mut seen = HashSet::new();
        let mut found = Mentions::default();
        self.g.mentions(t, &mut found);
        let mut todo = Vec::new();
        loop {
            if found.error {
                return true;
            }
            todo.extend(syms(&found));
            let Some(s) = todo.pop() else { break };
            found = Mentions::default();
            if self.error_free.borrow().contains(&s) || !seen.insert(s) {
                continue;
            }
            if with_errors.contains(&s) {
                return true;
            }
            found = self.mentioned_by(s, false);
            if let Sym::Def(d) = s {
                found.defs.extend(self.g.runtime_callees(d));
                if self.g.reads_types(d) {
                    found.tys.extend(crate::native::field_fns(&self.g).iter().map(|(c, ..)| self.g.cons[c.0 as usize].ty));
                }
            }
        }
        // The printer reaches more as modules load.
        if !seen.iter().any(|s| matches!(s, Sym::Def(d) if self.g.reads_types(*d))) {
            self.error_free.borrow_mut().extend(seen);
        }
        false
    }

    /// Check as far as possible past errors (#599): set aside the obligations
    /// and closed lemmas of declarations with errors, and those that mention a
    /// definition or type with errors (or one that uses such, transitively).
    /// `extra` adds errors not in `diags`: the checked file's syntax errors.
    /// Where none is reported, code with a type error anyway (an error term,
    /// `Tm::Error`) is a checkers bug: it is set aside the same way, never
    /// run, and each definition, type or closed lemma holding it is returned
    /// as an internal error, by module, so that the program isn't run either.
    pub fn set_aside_broken(&mut self, extra: &[(String, Span)]) -> Vec<(String, Diagnostic)> {
        let reported = !extra.is_empty() || self.diags.iter().any(|(_, d)| d.is_error());
        let defs = (0..self.g.defs.len() as u32).map(|k| Sym::Def(DefId(k)));
        let tys = (0..self.g.tys.len() as u32).map(|k| Sym::Ty(TyId(k)));
        let nodes: Vec<(Sym, Mentions)> = defs.chain(tys).map(|s| (s, self.mentioned_by(s, true))).collect();
        let lemmas: Vec<Mentions> = self
            .closed_lemmas
            .iter()
            .map(|c| {
                let mut out = Mentions::default();
                c.pres.iter().chain([&c.tm]).for_each(|t| self.g.mentions(t, &mut out));
                out
            })
            .collect();
        let mut unreported = Vec::new();
        if !reported {
            let bug = |what: &Text, span: Span| {
                Diagnostic::error("internal", text!("{what} has a type error that no error reports"), span).with_note(text!("this is a bug in checkers: this code is not run"))
            };
            for (s, _) in nodes.iter().filter(|(_, m)| m.error) {
                let module = match s {
                    Sym::Ty(t) => &self.g.tys[t.0 as usize].module,
                    Sym::Def(d) => &self.g.defs[d.0 as usize].module,
                    _ => continue,
                };
                let at = self.decl_spans.get(&**module).and_then(|v| v.iter().find(|(_, x)| x == &Some(*s)).map(|(sp, _)| *sp));
                unreported.push((module.to_string(), bug(&text!("`{}`", self.named_sym(*s)), at.unwrap_or_default())));
            }
            for (c, _) in self.closed_lemmas.iter().zip(&lemmas).filter(|(_, m)| m.error) {
                unreported.push((c.module.clone(), bug(&text!("lemma `{}`", self.named_def(c.def)), c.span)));
            }
            if unreported.is_empty() {
                return unreported;
            }
        }
        let with_errors = self.decls_with_errors(None, extra);
        // Close over uses: what mentions a declaration with errors is set
        // aside too (closed lemmas run it, and proofs may unfold it).
        let mut users: HashMap<Sym, Vec<Sym>> = HashMap::new();
        for (s, m) in &nodes {
            syms(m).for_each(|used| users.entry(used).or_default().push(*s));
        }
        let mut todo: Vec<Sym> = nodes.iter().filter(|(_, m)| m.error).map(|(s, _)| *s).chain(with_errors.iter().copied()).collect();
        let mut aside: HashSet<Sym> = HashSet::new();
        while let Some(s) = todo.pop() {
            if aside.insert(s) {
                todo.extend(users.get(&s).into_iter().flatten());
            }
        }
        let bad = |m: &Mentions| m.error || syms(m).any(|s| aside.contains(&s));
        // An obligation or lemma in a declaration with errors, as written:
        // what an instance is given from its class is in the instance.
        let mut spans: HashMap<&str, Vec<Span>> = HashMap::new();
        for (m, ds) in &self.decl_spans {
            for (sp, _) in ds.iter().filter(|(_, id)| id.is_some_and(|s| with_errors.contains(&s))) {
                spans.entry(m).or_default().push(*sp);
            }
        }
        // Those that declare nothing (a name declared twice) by their errors.
        let filed = self.diags.iter().filter(|(_, d)| d.is_error()).map(|(m, d)| (m, d.span));
        for (m, sp) in filed.chain(extra.iter().map(|(m, sp)| (m, *sp))) {
            let at = self.real_span(m, sp).start;
            let decls = self.decl_spans.get(m).into_iter().flatten();
            for (d, _) in decls.filter(|(d, id)| id.is_none() && covers(d, at)) {
                spans.entry(m).or_default().push(*d);
            }
        }
        let inside = |m: &str, sp: Span| {
            let at = self.real_span(m, sp).start;
            spans.get(m).is_some_and(|v| v.iter().any(|d| d.start <= at && at < d.end))
        };
        let owned = |o: Option<DefId>| o.is_some_and(|d| with_errors.contains(&Sym::Def(d)));
        // The printer calls a type's own `Debug` instance, which the type
        // doesn't mention: a lemma showing a value of a type whose instance
        // is set aside runs it.
        let insts: HashMap<TyId, DefId> = self.g.well_known.debug_insts.iter().copied().collect();
        let shown_aside = insts.values().any(|f| aside.contains(&Sym::Def(*f)));
        let graph: HashMap<Sym, &Mentions> = nodes.iter().map(|(s, m)| (*s, m)).collect();
        let shows_bad = |m: &Mentions| {
            let mut todo: Vec<Sym> = syms(m).collect();
            let mut seen = HashSet::new();
            let mut prints = false;
            let mut called = Vec::new();
            while let Some(s) = todo.pop() {
                if !seen.insert(s) {
                    continue;
                }
                if aside.contains(&s) {
                    return true;
                }
                todo.extend(graph.get(&s).into_iter().flat_map(|m| syms(m)));
                match s {
                    Sym::Def(d) if self.g.reads_types(d) => prints = true,
                    Sym::Ty(t) => called.extend(insts.get(&t).map(|f| Sym::Def(*f))),
                    _ => {}
                }
                if prints {
                    todo.append(&mut called);
                }
            }
            false
        };
        let kept: Vec<bool> = self
            .closed_lemmas
            .iter()
            .zip(&lemmas)
            .map(|(c, m)| !inside(&c.module, c.span) && !aside.contains(&Sym::Def(c.def)) && !bad(m) && !(shown_aside && shows_bad(m)))
            .collect();
        let proved: Vec<bool> = self
            .obligations
            .iter()
            .map(|k| {
                if inside(&k.module, k.span) || owned(k.owner) {
                    return false;
                }
                let o = self.kept_obligation(k);
                // Any level above its variables will do. Not the context's
                // length: a meta left unsolved in a header is applied to
                // every binder then in scope, the result's too, which an
                // obligation's context leaves out.
                let bad = |v: &Val| {
                    let mut out = Mentions::default();
                    self.g.mentions(&quote(&self.g, ANY_LEVEL, v), &mut out);
                    bad(&out)
                };
                !(bad(&o.goal)
                    || o.facts.iter().any(bad)
                    || o.only_if_nat.as_ref().is_some_and(bad)
                    || o.ctx.iter().any(|l| bad(l.ty) || l.def.is_some_and(bad)))
            })
            .collect();
        drop(graph);
        let mut k = kept.into_iter();
        self.closed_lemmas.retain(|_| k.next().unwrap());
        let mut k = proved.into_iter();
        self.obligations.retain(|_| k.next().unwrap());
        for s in aside {
            match s {
                Sym::Def(d) => {
                    self.g.set_aside.insert(d);
                }
                Sym::Ty(t) => {
                    self.g.set_aside_tys.insert(t);
                }
                _ => {}
            }
        }
        unreported
    }
}

/// Is `at` in the declaration written at `d`?
fn covers(d: &Span, at: u32) -> bool {
    d.start <= at && at < d.end.max(d.start + 1)
}

/// The definitions and types mentioned.
fn syms(m: &Mentions) -> impl Iterator<Item = Sym> + '_ {
    m.defs.iter().map(|d| Sym::Def(*d)).chain(m.tys.iter().map(|t| Sym::Ty(*t)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `text` elaborated: no error reported.
    fn elaborated(text: &str) -> Elab {
        let file = crate::source::SourceFile::new("m.ck".to_string(), text.to_string());
        let (m, diags) = crate::syntax::parse_module(text);
        assert!(diags.is_empty());
        let e = check_module("m", &file, &m, None);
        assert!(!e.diags.iter().any(|(_, d)| d.is_error()));
        e
    }

    /// What `set_aside_broken` reports, and the closed lemmas of `m` left.
    fn aside(e: &mut Elab) -> (Vec<String>, usize) {
        let said = e.set_aside_broken(&[]).into_iter().map(|(_, d)| crate::core::plain(&d.message)).collect();
        (said, e.closed_lemmas.iter().filter(|c| c.module == "m").count())
    }

    const PROGRAM: &str = "module m

class Bundle s
    type Part : Bundle Part
    fn count x -> n : x~s, n~Int

instance Bundle Int
    type Part = Int
    fn count x
        x

record Box
    value~Int

fn inner x -> r : Bundle s, x~s, r~Int
    count x

lemma by_dictionary
    ensures inner 1 == 1

lemma by_type
    ensures Box 1 == Box 1

lemma neither
    ensures 1 == 1
";

    #[test]
    fn none_set_aside() {
        assert_eq!(crate::with_big_stack(|| aside(&mut elaborated(PROGRAM))), (Vec::new(), 3));
    }

    /// A type error no error reports, in an instance's type for a class's
    /// type: its dictionary is an internal error, and what reaches it, here
    /// by a dictionary found for a call, is set aside.
    #[test]
    fn unreported_in_dictionary() {
        let found = crate::with_big_stack(|| {
            let mut e = elaborated(PROGRAM);
            let d = e.g.defs.iter().position(|d| &*d.module == "m" && &*d.name == "Bundle Int").unwrap();
            let Some(Tm::ConApp(c, mut args)) = e.g.defs[d].body.clone().map(applied) else { panic!("a dictionary is a record") };
            args[0] = Tm::Error;
            e.g.defs[d].body = Some(Tm::ConApp(c, args));
            aside(&mut e)
        });
        assert_eq!(found, (vec!["`Bundle Int` has a type error that no error reports".to_string()], 2));
    }

    /// One in a type's field.
    #[test]
    fn unreported_in_type() {
        let found = crate::with_big_stack(|| {
            let mut e = elaborated(PROGRAM);
            let c = e.g.cons.iter().position(|c| &*c.name == "Box" && &*e.g.tys[c.ty.0 as usize].module == "m").unwrap();
            e.g.cons[c].fields[0].3 = Tm::Error;
            aside(&mut e)
        });
        assert_eq!(found, (vec!["`Box` has a type error that no error reports".to_string()], 2));
    }

    /// A constructor's application as one node.
    fn applied(t: Tm) -> Tm {
        match t.spine() {
            (Tm::Con(c), args) => Tm::ConApp(*c, args.into_iter().map(|a| (**a).clone()).collect()),
            _ => t,
        }
    }
}
