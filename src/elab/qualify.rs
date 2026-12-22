//! Names in messages: two different declarations of the same name in one
//! diagnostic (`T` from two modules) are each shown as the module the
//! diagnostic is in refers to it: unqualified if that name is it there
//! (or by the name an import list gives it), a constructor through its
//! type (`Shape.Circle`), else through the qualifier of an import of its
//! module (`b.T`), else by its module's full name. Other names are shown
//! as declared, if the module refers to them so, except
//! another package's private declarations, which are never named (§6
//! rule 9).
//!
//! The printer marks each global it names (`core::show_marked`); a
//! diagnostic's text is unmarked once it is complete, when it is filed.

use super::index::Target;
use super::{Cx, Elab, ModuleInfo, Sym};
use crate::core::{marks, show_marked, unmark, Icit, Marked, Scope, Tm, TyId};
use crate::diag::Diagnostic;
use crate::source::Span;
use std::collections::{BTreeMap, BTreeSet};

/// A place a diagnostic's labels point at: module, span, label.
type Place = (String, crate::source::Span, String);

impl Elab {
    /// The module that declares `m`.
    fn home_of(&self, m: Marked) -> &str {
        match m {
            Marked::Def(d) => &self.g.defs[d.0 as usize].module,
            Marked::Ty(t) => &self.g.tys[t.0 as usize].module,
            Marked::Con(c) => &self.g.tys[self.g.cons[c.0 as usize].ty.0 as usize].module,
            Marked::Var { .. } | Marked::Meta(_) | Marked::Written { .. } | Marked::Local => "",
        }
    }

    /// `m` is a declaration that a module of another package than
    /// `module`'s keeps private (§6 rule 9): a diagnostic in `module`
    /// never names it.
    pub fn hidden_from(&self, module: &str, m: Marked) -> bool {
        let (name, sym) = match m {
            Marked::Def(d) => (&self.g.defs[d.0 as usize].name, Sym::Def(d)),
            Marked::Ty(t) => (&self.g.tys[t.0 as usize].name, Sym::Ty(t)),
            Marked::Con(c) => (&self.g.cons[c.0 as usize].name, Sym::Con(c)),
            Marked::Var { .. } | Marked::Meta(_) | Marked::Written { .. } | Marked::Local => return false,
        };
        let home = self.home_of(m);
        if self.package_of(home) == self.package_of(module) {
            return false;
        }
        // An instance's function, or the function building its dictionary.
        if let Sym::Def(d) = sym {
            if self.inst_fns.contains(&d) || self.dict_defs.contains(&d) {
                return false;
            }
        }
        // Declared by its module under its name (not an instance's
        // function, nor one the compiler made), and not exported, nor
        // re-exported to `module` by another module (§6 rule 12).
        self.modules.get(home).is_some_and(|mi| {
            let (all, exported) = if matches!(sym, Sym::Ty(_)) { (&mi.types, &mi.exported_types) } else { (&mi.values, &mi.exported_values) };
            all.get(&**name) == Some(&sym) && !exported.contains(&**name)
        }) && self.reexported_to(module, sym, name).is_none()
            // An enum's constructor is reached through its type too (§6 rule 15).
            && !self.type_of_con(m).is_some_and(|(t, tname, open)| open && self.reexported_to(module, Sym::Ty(t), &tname).is_some())
    }

    /// The type an enum's constructor `m` is reached through, its name, and
    /// whether it isn't abstract. A record's is written by its own name.
    fn type_of_con(&self, m: Marked) -> Option<(TyId, String, bool)> {
        let Marked::Con(c) = m else { return None };
        let t = self.g.cons[c.0 as usize].ty;
        let ti = &self.g.tys[t.0 as usize];
        (!ti.is_record).then(|| (t, ti.name.to_string(), !ti.is_abstract))
    }

    /// The first module, in the order they were loaded, that re-exports
    /// `sym` (declared as `name`) to `module`, and the name it gives it
    /// (§6 rule 12).
    pub fn reexported_to(&self, module: &str, sym: Sym, name: &str) -> Option<(&str, &str)> {
        self.reexporters.get(&sym)?.iter().find_map(|r| Some((r.as_str(), self.reexported_as(module, r, sym, name)?)))
    }

    /// The name module `r` re-exports `sym` (declared as `name`) to
    /// `module` by, if it does.
    fn reexported_as(&self, module: &str, r: &str, sym: Sym, name: &str) -> Option<&str> {
        let mi = self.modules.get(r)?;
        mi.reexports_sym(sym, name).into_iter().find(|(n, ty_ns)| self.sees(module, r, n, *ty_ns)).map(|(n, _)| n.as_str())
    }

    /// Record, for native code, the functions a runtime error in a program
    /// whose code is in `module` never names (`Globals::hidden`): those
    /// `hidden_from` it.
    pub fn hide_private(&self, module: &str) {
        let hidden = (0..self.g.defs.len() as u32).map(crate::core::DefId).filter(|d| self.hidden_from(module, Marked::Def(*d))).collect();
        *self.g.hidden.borrow_mut() = hidden;
    }

    /// The module of `full` (`std.core.string_le`), a declaration a
    /// module of another package than `module`'s keeps private (§6 rule
    /// 9), if it is one.
    pub fn hidden_home(&self, module: &str, full: &str) -> Option<String> {
        let (home, name) = full.rsplit_once('.')?;
        let sym = self.modules.get(home)?.values.get(name)?;
        let m = match *sym {
            Sym::Def(d) => Marked::Def(d),
            Sym::Con(c) => Marked::Con(c),
            Sym::Ty(t) => Marked::Ty(t),
            _ => return None,
        };
        self.hidden_from(module, m).then(|| home.to_string())
    }

    /// How a diagnostic in `module` speaks of the sealed function `s`, the
    /// first of `collect_sealed`'s, in a term under the locals `names`: by
    /// its name, or, when it is another package's private function (§6
    /// rule 9), by what was called to reach it. With whether that is
    /// plural (`<=`, `<`, `>=` and `>` on `String`), and whether the
    /// function is such a private one.
    pub fn sealed_subject<S: Scope + ?Sized>(&self, module: &str, s: &crate::elab::Sealed, names: &S) -> (String, bool, bool) {
        if !self.hidden_from(module, Marked::Def(s.def)) {
            return (format!("`{}`", show_marked(&self.g, names, &Tm::Def(s.def))), false, false);
        }
        let Some(via) = &s.via else { return ("this".to_string(), false, true) };
        let mut h = via;
        let mut implicit = Vec::new();
        while let Tm::App(f, a, i, _, _) = h {
            if *i == Icit::Impl {
                implicit.push(a.clone());
            }
            h = f;
        }
        implicit.reverse();
        let Tm::Def(f) = h else { return ("this".to_string(), false, true) };
        let called = &self.g.defs[f.0 as usize];
        // A class's function at an instance: its operators, or its name,
        // at the instance's types.
        let class = self.class_defs.values().find(|c| {
            *c.module == *called.module
                && c.members.iter().any(|m| matches!(m, crate::syntax::ast::ClassMember::Fn { name, .. } if *name.name == *called.name))
        });
        let Some(class) = class.filter(|_| self.g.well_known.class_fns.contains(f)) else {
            return (format!("`{}`", show_marked(&self.g, names, &Tm::Def(*f))), false, true);
        };
        let at: Vec<String> = implicit.iter().take(class.params.len()).map(|t| show_marked(&self.g, names, t)).collect();
        let at = at.join("`, `");
        let ops: Vec<&str> = if *called.module == *"std.core" { crate::elab::Elab::spellings(&called.name) } else { Vec::new() };
        match ops.as_slice() {
            [] => (format!("`{}.{}` at `{at}`", class.name, called.name), false, true),
            [one] => (format!("`{one}` on `{at}`"), false, true),
            [init @ .., last] => {
                let init: Vec<String> = init.iter().map(|o| format!("`{o}`")).collect();
                (format!("{} and `{last}` on `{at}`", init.join(", ")), true, true)
            }
        }
    }

    /// The class a class's type (`Seq.Elem`) is of, and the type's name.
    fn class_type_of(&self, m: Marked) -> Option<(TyId, String)> {
        let Marked::Def(d) = m else { return None };
        let (con, _, _) = self.g.assoc_def(d)?;
        let class = self.g.cons[con.0 as usize].ty;
        let member = self.g.defs[d.0 as usize].name.rsplit('.').next()?.to_string();
        Some((class, member))
    }

    /// A class's or an instance's function or lemma.
    fn is_member(&self, m: Marked) -> bool {
        let Marked::Def(d) = m else { return false };
        self.class_methods.contains(&d) || self.class_lemmas.contains(&d) || self.inst_fns.contains(&d) || self.inst_member_of.contains_key(&d) || self.dict_defs.contains(&d)
    }

    /// How `module` refers to `m`, named `name` (§6 rule 8): unqualified,
    /// by the name an import list gives it if not its own, a constructor
    /// through its type, or with a qualifier; and whether that is one name.
    pub(super) fn referred_as(&self, module: &str, m: Marked, name: &str) -> (String, bool) {
        let home = self.home_of(m).to_string();
        let Some(mi) = self.modules.get(module) else { return (format!("{home}.{name}"), false) };
        let sym = match m {
            Marked::Def(d) => Sym::Def(d),
            Marked::Ty(t) => Sym::Ty(t),
            Marked::Con(c) => Sym::Con(c),
            Marked::Var { .. } | Marked::Meta(_) | Marked::Written { .. } | Marked::Local => return (name.to_string(), true),
        };
        if [true, false].into_iter().any(|type_pos| in_scope(mi, name, type_pos) == Some(sym)) {
            return (name.to_string(), true);
        }
        if home == module {
            return (name.to_string(), true);
        }
        // The name an import list gives it (`x as y`).
        let given = mi.alias_at.keys().filter(|(n, ty_ns)| in_scope(mi, n, *ty_ns) == Some(sym)).map(|(n, _)| n);
        if let Some(n) = given.min_by_key(|n| (n.len(), *n)) {
            return (n.clone(), true);
        }
        // An enum's constructor through its type (§6 rule 15).
        let ty = self.type_of_con(m).filter(|x| x.2).map(|(t, tname, _)| (t, self.referred_as(module, Marked::Ty(t), &tname)));
        if let Some((_, (t, true))) = &ty {
            return (format!("{t}.{name}"), false);
        }
        // The shortest qualifier for its module, or a module re-exporting
        // it there (§6 rule 12), then the first.
        let through = |to: &str| if to == home { Some(name) } else { self.reexported_as(module, to, sym, name) };
        let q = mi.qualifiers.iter().filter_map(|(q, to)| Some((q, through(to)?))).min_by_key(|(q, _)| (q.len(), *q));
        if let Some((q, n)) = q {
            return (format!("{q}.{n}"), false);
        }
        // Its type through one.
        if let Some((t, (r, _))) = &ty {
            if mi.qualifiers.values().any(|to| *to == home || self.reexported_as(module, to, Sym::Ty(*t), "").is_some()) {
                return (format!("{r}.{name}"), false);
            }
        }
        // By its module's full name, or, where its module doesn't show it
        // to `module`, by one re-exporting it, or its type, there.
        if !self.sees(module, &home, name, true) && !self.sees(module, &home, name, false) {
            if let Some((r, n)) = self.reexported_to(module, sym, name) {
                return (format!("{r}.{n}"), false);
            }
            if let Some((t, (r, _))) = &ty {
                if self.reexported_to(module, Sym::Ty(*t), "").is_some() {
                    return (format!("{r}.{name}"), false);
                }
            }
        }
        (format!("{home}.{name}"), false)
    }

    /// How each marked global in `texts` is shown in `module`: the name
    /// as declared, or, for two different declarations of one name, as
    /// the module refers to each. With a `help:` saying where each comes
    /// from when one of them is imported unqualified.
    ///
    /// A local hidden where the diagnostic is, by a later one of its name,
    /// is told apart too: shown with a number (`a1`), and labels show
    /// where each is bound (`Named::labels`). So is an unknown after the
    /// first of its name (`?a1`); the note that says what the unknowns are
    /// has a label at the call each comes from.
    fn names_for(&self, module: &str, texts: &[&str]) -> Named {
        let mut by_name: BTreeMap<String, BTreeSet<Marked>> = BTreeMap::new();
        let mut vars: BTreeMap<String, BTreeMap<u32, Marked>> = BTreeMap::new();
        // Unknowns in order of first appearance.
        let mut metas: Vec<(Marked, String)> = Vec::new();
        let mut shown = BTreeMap::new();
        for t in texts {
            for (m, n) in marks(t) {
                match m {
                    Marked::Meta(_) => {
                        if !metas.iter().any(|x| x.0 == m) {
                            metas.push((m, n));
                        }
                    }
                    Marked::Var { level, .. } => {
                        vars.entry(n).or_default().insert(level, m);
                    }
                    // A local, shown as written.
                    Marked::Local => {}
                    // Another package's private declaration: not named.
                    _ if self.hidden_from(module, m) => {
                        shown.insert(m, "…".to_string());
                    }
                    _ => {
                        by_name.entry(n).or_default().insert(m);
                    }
                }
            }
        }
        let mut helps = Vec::new();
        let (notes, labels) = self.name_locals(module, texts, &vars, &mut shown);
        let redefined = self.name_redefined(module, texts, &mut by_name, &mut shown);
        name_unknowns(&metas, &mut shown);
        for (name, ms) in &by_name {
            // A record's constructor shares its type's name: one module's
            // declarations of a name are one name.
            let homes: BTreeSet<&str> = ms.iter().map(|m| self.home_of(*m)).collect();
            // Nothing to tell apart: each mark is shown as its text says
            // (one declaration may be named two ways, `C T.f` and, inside
            // the instance, `f`), but one whose name means something else
            // in the module, or nothing, is shown as the module refers to
            // it (`std.Seq` where the module declares its own `Seq`). Not
            // a class's or an instance's member: it is named as one, by
            // its class or instance (`Make Int.make`, "its `make`").
            if homes.len() < 2 {
                for m in ms {
                    // A class's type (`Seq.Elem`): through its class.
                    if let Some((class, member)) = self.class_type_of(*m) {
                        let cname = self.g.tys[class.0 as usize].name.to_string();
                        let (r, _) = self.referred_as(module, Marked::Ty(class), &cname);
                        if r != cname {
                            shown.insert(*m, format!("{r}.{member}"));
                        }
                        continue;
                    }
                    if *self.marked_name(*m) == **name && !self.is_member(*m) {
                        let (r, _) = self.referred_as(module, *m, name);
                        if r != *name {
                            shown.insert(*m, r);
                        }
                    }
                }
                continue;
            }
            let mut refs: Vec<(Marked, String, bool)> = ms
                .iter()
                .map(|m| {
                    let (r, plain) = self.referred_as(module, *m, name);
                    (*m, r, plain)
                })
                .collect();
            // Two still shown alike (a type and another module's
            // constructor, both unqualified): by their modules' names.
            let alike = |refs: &[(Marked, String, bool)], i: usize| {
                refs.iter().enumerate().any(|(j, r)| j != i && r.1 == refs[i].1 && self.home_of(r.0) != self.home_of(refs[i].0))
            };
            let clash: Vec<usize> = (0..refs.len()).filter(|i| alike(&refs, *i)).collect();
            for i in clash {
                let home = self.home_of(refs[i].0).to_string();
                refs[i].1 = format!("{home}.{name}");
                refs[i].2 = false;
            }
            let imported = refs.iter().find(|r| r.2 && self.home_of(r.0) != module);
            if let Some((m, r, _)) = imported {
                let mut parts = vec![format!("`{r}` here is from module `{}`, imported unqualified", self.home_of(*m))];
                let mut seen = BTreeSet::new();
                for (o, ro, _) in &refs {
                    if ro != r && seen.insert(ro.clone()) {
                        parts.push(format!("`{ro}` is from module `{}`", self.home_of(*o)));
                    }
                }
                helps.push(parts.join("; "));
            }
            for (m, r, _) in refs {
                shown.insert(m, r);
            }
        }
        // Where each declaration defined again is, and the one its name
        // refers to.
        let mut places: Vec<Place> = labels.into_iter().map(|(at, text)| (module.to_string(), at, text)).collect();
        for (e, first, name) in redefined {
            if let Some(f) = first {
                let shown_first = shown.get(&f).cloned().unwrap_or_else(|| self.referred_as(module, f, &name).0);
                if let Some((home, sp)) = self.declared_at(f) {
                    if !places.iter().any(|p| p.0 == home && p.1 == sp) {
                        places.push((home, sp, format!("`{shown_first}` is defined here")));
                    }
                }
            }
            if let Some((home, sp)) = self.declared_at(e) {
                places.push((home, sp, format!("`{}` is the `{name}` defined again here", shown[&e])));
            }
        }
        Named { shown, help: (!helps.is_empty()).then(|| helps.join("; ")), notes, labels: places }
    }

    /// Names for the locals marked in `texts` (`vars`, by name and
    /// level): the one the name means where the diagnostic is by its name;
    /// one hidden there by another of its name numbered (`a1`, a name not
    /// otherwise in the texts). Labels show where each is bound: `` `a1`
    /// is this `a` `` at the one hidden, `` this `a` hides `a1` `` at the
    /// one hiding it; a note says it where the one hidden has no place in
    /// the source.
    fn name_locals(
        &self,
        module: &str,
        texts: &[&str],
        vars: &BTreeMap<String, BTreeMap<u32, Marked>>,
        shown: &mut BTreeMap<Marked, String>,
    ) -> (Vec<String>, Vec<(Span, String)>) {
        let mut taken: BTreeSet<String> = texts
            .iter()
            .flat_map(|t| {
                crate::core::unmark(t, &mut |_, n| n.to_string())
                    .split(|c: char| !c.is_alphanumeric() && c != '_')
                    .map(str::to_string)
                    .collect::<Vec<_>>()
            })
            .collect();
        let mut notes = Vec::new();
        // Labels by place, in order: two said at one place are one label.
        let mut labels: Vec<(Span, Vec<String>)> = Vec::new();
        let mut label = |at: Span, text: String| match labels.iter_mut().find(|l| l.0 == at) {
            Some(l) => l.1.push(text),
            None => labels.push((at, vec![text])),
        };
        for (name, levels) in vars {
            // Innermost first: the lowest number for the nearest.
            for m in levels.values().rev() {
                let Marked::Var { at, hidden_by: Some(by), avoid, .. } = *m else {
                    shown.insert(*m, name.clone());
                    continue;
                };
                // Not a name in the texts, nor one in scope there: a local,
                // or one the module declares or imports.
                let declared = |n: &str| self.modules.get(module).is_some_and(|mi| in_scope(mi, n, false).is_some());
                let mut k = 1;
                while taken.contains(&format!("{name}{k}")) || (k <= 64 && avoid & (1 << (k - 1)) != 0) || declared(&format!("{name}{k}")) {
                    k += 1;
                }
                let renamed = format!("{name}{k}");
                taken.insert(renamed.clone());
                shown.insert(*m, renamed.clone());
                match at.and_then(|a| self.name_span(module, a)) {
                    Some(a) => {
                        label(a, format!("`{renamed}` is this `{name}`"));
                        if let Some(b) = by.and_then(|b| self.name_span(module, b)) {
                            label(b, format!("this `{name}` hides `{renamed}`"));
                        }
                    }
                    None => notes.push(format!("`{renamed}` is an outer `{name}`, hidden here by another `{name}`")),
                }
            }
        }
        (notes, labels.into_iter().map(|(at, ts)| (at, ts.join("; "))).collect())
    }

    /// The place of the name that starts at `at` in `module`'s source (a
    /// local's binding, a function's use), if it has one.
    pub(super) fn name_span(&self, module: &str, at: u32) -> Option<Span> {
        let sp = self.real_span(module, Span { start: at, end: at });
        if at >= super::SYNTHETIC && sp == Span::default() {
            return None;
        }
        let text = &self.sources.get(module)?.text;
        let rest = text.get(sp.start as usize..)?;
        let len: usize = rest.chars().take_while(|c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.')).map(char::len_utf8).sum();
        (len > 0).then(|| Span { start: sp.start, end: sp.start + len as u32 })
    }

    /// A diagnostic of module `module` as filed: its places in the source
    /// (`real_span`), each other place's file where it is another module's
    /// (a place in a module without source, or code the compiler made
    /// without a place in the source, is left out), and the names in its
    /// text as `module` refers to them (`name_globals`). Every diagnostic
    /// is filed through this.
    pub fn finish(&self, module: &str, d: &mut Diagnostic) {
        d.span = self.real_span(module, d.span);
        self.resolve_written(module, d);
        // Names first: telling two of one name apart may add labels.
        self.name_globals(module, d);
        let labels = std::mem::take(&mut d.secondary);
        for mut l in labels {
            if l.module.as_deref() == Some(module) {
                l.module = None;
            }
            // Filed already (a code block's diagnostic, shown in the
            // file whose documentation holds it).
            if l.file.is_some() {
                d.secondary.push(l);
                continue;
            }
            let m = l.module.clone().unwrap_or_else(|| module.to_string());
            let made = l.span.start >= super::SYNTHETIC;
            l.span = self.real_span(&m, l.span);
            if made && l.span == crate::source::Span::default() {
                continue;
            }
            if l.module.is_some() {
                let Some(f) = self.sources.get(&m) else { continue };
                l.file = Some(std::sync::Arc::new(crate::source::SourceFile::new(f.name.clone(), f.text.clone())));
            }
            d.secondary.push(l);
        }
    }

    /// The names `d` gives as written (`Marked::Written`), each marked as
    /// the declaration it is in `module`, or left as written if it is none.
    fn resolve_written(&self, module: &str, d: &mut Diagnostic) {
        let resolve = |s: &mut String| {
            if !s.contains('\u{1}') {
                return;
            }
            *s = unmark(s, &mut |m, n| match m {
                Marked::Written { type_pos } => match self.written_sym(module, n, type_pos) {
                    Some(Sym::Def(d)) => self.named_def(d),
                    Some(Sym::Ty(t)) => self.named_ty(t),
                    Some(Sym::Con(c)) => self.named_con(c),
                    _ => n.to_string(),
                },
                m => crate::core::mark(m, n),
            });
        };
        resolve(&mut d.message);
        d.label.iter_mut().for_each(resolve);
        d.help.iter_mut().for_each(resolve);
        d.notes.iter_mut().for_each(resolve);
        d.secondary.iter_mut().for_each(|l| resolve(&mut l.text));
    }

    /// Names for the declarations marked in `texts` (`by_name`, which
    /// loses them) that their module declares after another of their name
    /// (E0350): the name never refers to them, so each is shown with a
    /// number (`A1`, a name not otherwise in the texts, nor another's shown
    /// in them, nor in scope in `module`). Each with the declaration its
    /// name refers to in its module, and its name.
    fn name_redefined(
        &self,
        module: &str,
        texts: &[&str],
        by_name: &mut BTreeMap<String, BTreeSet<Marked>>,
        shown: &mut BTreeMap<Marked, String>,
    ) -> Vec<(Marked, Option<Marked>, String)> {
        let mut taken: BTreeSet<String> = texts
            .iter()
            .flat_map(|t| {
                unmark(t, &mut |_, n| n.to_string())
                    .split(|c: char| !c.is_alphanumeric() && c != '_')
                    .map(str::to_string)
                    .collect::<Vec<_>>()
            })
            .collect();
        taken.extend(shown.values().cloned());
        let declared = |n: &str| self.modules.get(module).is_some_and(|mi| in_scope(mi, n, true).is_some() || in_scope(mi, n, false).is_some());
        let mut found = Vec::new();
        for (name, ms) in by_name.iter_mut() {
            let mut redefined: Vec<Marked> = ms.iter().copied().filter(|m| self.redefined.contains(m)).collect();
            if redefined.is_empty() {
                continue;
            }
            ms.retain(|m| !self.redefined.contains(m));
            // In the order they are defined.
            redefined.sort_by_key(|e| self.declared_at(*e).map(|(h, sp)| (h, sp.start)));
            for e in redefined {
                let mut k = 1;
                while taken.contains(&format!("{name}{k}")) || declared(&format!("{name}{k}")) {
                    k += 1;
                }
                let renamed = format!("{name}{k}");
                taken.insert(renamed.clone());
                shown.insert(e, renamed);
                // The one the name refers to in the module defining both.
                let first = self.modules.get(self.home_of(e)).and_then(|mi| {
                    let sym = if matches!(e, Marked::Ty(_)) { mi.types.get(&**name) } else { mi.values.get(&**name) };
                    match *sym? {
                        Sym::Def(d) => Some(Marked::Def(d)),
                        Sym::Ty(t) => Some(Marked::Ty(t)),
                        Sym::Con(c) => Some(Marked::Con(c)),
                        _ => None,
                    }
                });
                found.push((e, first, name.clone()));
            }
        }
        found
    }

    /// The module declaring `m` and the span of its name there.
    fn declared_at(&self, m: Marked) -> Option<(String, crate::source::Span)> {
        let t = match m {
            Marked::Def(d) => Target::Def(d),
            Marked::Ty(t) => Target::Ty(t),
            Marked::Con(c) => Target::Con(c),
            Marked::Var { .. } | Marked::Meta(_) | Marked::Written { .. } | Marked::Local => return None,
        };
        let (home, sp) = self.decl_at.get(&t)?;
        Some((home.clone(), self.real_span(home, *sp)))
    }

    /// `d`'s text with the globals it names shown as `module` refers to
    /// them (see `names_for`).
    fn name_globals(&self, module: &str, d: &mut Diagnostic) {
        let mut texts: Vec<&str> = vec![&d.message];
        texts.extend(d.label.as_deref());
        texts.extend(d.help.as_deref());
        texts.extend(d.notes.iter().map(|n| n.as_str()));
        texts.extend(d.secondary.iter().map(|l| l.text.as_str()));
        if names_checked() {
            for (name, text) in self.unmarked(module, &texts) {
                let message = crate::core::plain(&d.message);
                // Where it is, when not in the message: a label, a note.
                let place = if text == message { message } else { format!("{message}\" in \"{text}") };
                unmarked_found(format!("{} `{name}`", d.code), place);
            }
        }
        if !texts.iter().any(|t| t.contains('\u{1}')) {
            return;
        }
        let Named { shown, help, notes, labels } = self.names_for(module, &texts);
        let mut f = |s: &str| crate::core::articles(&unmark(s, &mut |m: Marked, n: &str| shown.get(&m).cloned().unwrap_or_else(|| n.to_string())));
        d.message = f(&d.message);
        d.label = d.label.as_deref().map(&mut f);
        d.help = d.help.as_deref().map(&mut f);
        for n in &mut d.notes {
            *n = f(n);
        }
        for l in &mut d.secondary {
            l.text = f(&l.text);
        }
        d.notes.extend(notes);
        // Their files are found when the diagnostic is filed (`finish`).
        for (home, span, text) in labels {
            let module = (home != module).then_some(home);
            d.secondary.push(crate::diag::Label { module, span, text, file: None });
        }
        if let Some(h) = help {
            match d.help {
                None => d.help = Some(h),
                Some(_) => d.notes.push(h),
            }
        }
    }

    /// Text for a tool (hover, completion) with the globals it names
    /// shown as `module` refers to them (see `names_for`).
    pub fn named_in(&self, module: &str, s: &str) -> String {
        if !s.contains('\u{1}') {
            return s.to_string();
        }
        let shown = self.names_for(module, &[s]).shown;
        crate::core::articles(&unmark(s, &mut |m, n| shown.get(&m).cloned().unwrap_or_else(|| n.to_string())))
    }
}

thread_local! {
    /// The names given without marks found on this thread, while
    /// `collect_unmarked` collects them.
    static UNMARKED: std::cell::RefCell<Option<Vec<(String, String)>>> = const { std::cell::RefCell::new(None) };
}

/// Whether a diagnostic's names given without marks are reported: with
/// `CHECKERS_NAME_CHECK=1`, on standard error, and on a thread collecting
/// them (`collect_unmarked`). A diagnostic names a declaration only through
/// a mark (`Elab::named_def`, `show_marked`), so that filing it can tell it
/// apart from another of its name (§6 rule 8); one named in plain text is a
/// compiler bug.
fn names_checked() -> bool {
    UNMARKED.with(|u| u.borrow().is_some()) || std::env::var_os("CHECKERS_NAME_CHECK").is_some()
}

/// `what` (a code and a name: `E0450 \`Nat\``) is given without a mark in
/// a diagnostic whose message is `message`.
fn unmarked_found(what: String, message: String) {
    let collecting = UNMARKED.with(|u| u.borrow_mut().as_mut().map(|v| v.push((what.clone(), message.clone()))).is_some());
    if !collecting {
        eprintln!("checkers bug: {what} named without a mark in \"{message}\"");
    }
}

/// Collects, on this thread, each name a diagnostic gives without a mark
/// (for the golden tests), until `take_unmarked`.
pub fn collect_unmarked() {
    UNMARKED.with(|u| *u.borrow_mut() = Some(Vec::new()));
}

/// The names collected since `collect_unmarked`, each a code and a name
/// (`E0450 \`Nat\``) with its diagnostic's message; collecting stops.
pub fn take_unmarked() -> Vec<(String, String)> {
    UNMARKED.with(|u| u.borrow_mut().take()).unwrap_or_default()
}

impl Elab {
    /// `text`, as written in `module` (a type, or an expression when
    /// `type_pos` is false), with each name in it that is a declaration
    /// there marked, as `module` resolves it: so that a diagnostic quoting
    /// what was written names declarations as one naming them itself does
    /// (§6 rule 8). A local of the text's context (`locals`) is marked as
    /// one (`Marked::Local`); a qualified name (`b.T`), and words inside
    /// string or character literals are left as written.
    pub fn mark_written(&self, module: &str, text: &str, type_pos: bool, locals: &[&str]) -> String {
        self.mark_written_by(module, text, type_pos, &|w| locals.contains(&w))
    }

    /// An instance's types as written in `module` (`Ord (List a)`), as a
    /// message quotes them: each lower-case name a type variable, as the
    /// parser reads an instance's head, so a local (`Marked::Local`); the
    /// rest marked as `module` resolves them (`mark_written`).
    pub fn head_shown(&self, module: &str, text: &str) -> String {
        self.mark_written_with(module, text, true, &|w| w.starts_with(|c: char| c.is_lowercase() || c == '_').then(|| crate::core::mark(Marked::Local, w)))
    }

    /// `text`, an example a message gives (`instance Ord (List a) : Ord
    /// a`), as a program that imports only the prelude writes it: each name
    /// the prelude gives marked as that declaration, each other name the
    /// example's own, a local (`Marked::Local`). Names marked already (the
    /// program's own, put in) are kept.
    pub fn prelude_example(&self, text: &str, type_pos: bool) -> String {
        let prelude = super::stdlib::PRELUDE;
        self.mark_written_with(prelude, text, type_pos, &|w| self.written_sym(prelude, w, type_pos).is_none().then(|| crate::core::mark(Marked::Local, w)))
    }

    /// `mark_written`, with `is_local` saying whether a word is a local of
    /// the text's context: in a context, asked of its map of names
    /// (`Cx::lookup`), so that quoting a text costs nothing for each local
    /// in scope.
    pub fn mark_written_by(&self, module: &str, text: &str, type_pos: bool, is_local: &dyn Fn(&str) -> bool) -> String {
        self.mark_written_with(module, text, type_pos, &|w| is_local(w).then(|| crate::core::mark(Marked::Local, w)))
    }

    /// `mark_written`, with `local` giving, for a word that is a local of
    /// the text's context, how it is shown (`core::marked_local`, or as
    /// written). A local followed by `.` is one too: its field.
    pub fn mark_written_with(&self, module: &str, text: &str, type_pos: bool, local: &dyn Fn(&str) -> Option<String>) -> String {
        self.mark_text(module, text, type_pos, local, false)
    }

    /// `text`, a predicate written in the current module in `cx` (a
    /// declaration's precondition, invariant, condition or promise), as
    /// any diagnostic quotes it, in this module or another: each name in
    /// it that is a declaration marked as this module resolves it, now
    /// (`mark_written` leaves this module's to the filing, which resolves
    /// them in the module the diagnostic is in); its locals, the
    /// declaration's parameters, as written (`Marked::Local`).
    pub fn text_kept(&self, cx: &Cx, text: &str) -> String {
        self.text_kept_as(cx, text, false)
    }

    /// `text_kept`, for a type when `type_pos`.
    pub fn text_kept_as(&self, cx: &Cx, text: &str, type_pos: bool) -> String {
        self.mark_text(&self.cur, text, type_pos, &|w| cx.lookup(w).is_some().then(|| crate::core::mark(Marked::Local, w)), true)
    }

    /// `mark_written_with`; with `now`, the current module's names are
    /// resolved as it sees them now, not when the diagnostic is filed.
    /// Names already marked in `text` (a value shown in it) are kept, but
    /// for a local, which is named as `local` names it, if it is one.
    fn mark_text(&self, module: &str, text: &str, type_pos: bool, local: &dyn Fn(&str) -> Option<String>, now: bool) -> String {
        // The module being checked: its names are resolved when the
        // diagnostic is filed, once its declarations exist.
        let mi = self.modules.get(module);
        if mi.is_none() && module != self.cur {
            return text.to_string();
        }
        let later = module == self.cur && !now;
        // A local marked already (a text kept, quoted again): as this
        // context names it, if it is one of its locals.
        let relocal;
        let text = if text.contains('\u{1}') {
            relocal = unmark(text, &mut |m, n| match m {
                Marked::Local => local(n).unwrap_or_else(|| crate::core::mark(m, n)),
                m => crate::core::mark(m, n),
            });
            relocal.as_str()
        } else {
            text
        };
        let mut out = String::with_capacity(text.len());
        let mut done = 0;
        for w in written_words(text) {
            out.push_str(&text[done..w.start]);
            done = w.end;
            let word = &text[w.start..w.end];
            if let Some(shown) = local(word) {
                out.push_str(&shown);
                continue;
            }
            // In the module being checked, its own declarations may not be
            // declared yet: resolved when the diagnostic is filed.
            let sym = (!w.qualified && !later).then(|| mi.and_then(|mi| in_scope(mi, word, type_pos))).flatten();
            match sym {
                Some(Sym::Def(d)) => out.push_str(&self.named_def(d)),
                Some(Sym::Ty(t)) => out.push_str(&self.named_ty(t)),
                Some(Sym::Con(c)) => out.push_str(&self.named_con(c)),
                // Not a declaration yet (one being declared): resolved when
                // the diagnostic is filed.
                None if !w.qualified && later => out.push_str(&crate::core::written(word, type_pos)),
                _ => out.push_str(word),
            }
        }
        out.push_str(&text[done..]);
        out
    }

    /// The declaration `name` of standard-library module `module` (a type
    /// first, then a value), as a diagnostic's own wording names it (`Nat`
    /// in "numbers (`Nat` or `Int`)"): marked, so that it is told apart from
    /// a program's own of that name (§6 rule 8).
    /// A name the prelude re-exports, named as `std_named` names it, from
    /// the module declaring it.
    pub fn prelude_named(&self, name: &str) -> String {
        self.std_named(prelude_home(name), name)
    }

    pub fn std_named(&self, module: &str, name: &str) -> String {
        let sym = self.modules.get(module).and_then(|m| m.types.get(name).or_else(|| m.values.get(name)).copied());
        match sym {
            Some(Sym::Def(d)) => self.named_def(d),
            Some(Sym::Ty(t)) => self.named_ty(t),
            Some(Sym::Con(c)) => self.named_con(c),
            _ => name.to_string(),
        }
    }

    /// What `name`, as written in `module`, is there (in a type when
    /// `type_pos`).
    pub fn written_sym(&self, module: &str, name: &str, type_pos: bool) -> Option<Sym> {
        in_scope(self.modules.get(module)?, name, type_pos)
    }

    /// A class's type written `C.T` in `module`, as a diagnostic names it:
    /// whole, and by `T` alone, each marked where the class is known there.
    pub fn class_type_named(&self, module: &str, full: &str) -> (String, String) {
        let (class, short) = full.rsplit_once('.').unwrap_or(("", full));
        let tid = match self.written_sym(module, class, true) {
            Some(Sym::Ty(t)) if self.class_defs.contains_key(&t) => Some(t),
            _ => None,
        };
        let def = tid.and_then(|t| self.assoc_defs.get(&(t, short.to_string())).copied());
        let short_n = def.map_or(short.to_string(), |d| crate::core::mark(Marked::Def(d), short));
        match tid {
            Some(t) => (format!("{}.{short_n}", self.named_ty(t)), short_n),
            None => (full.to_string(), short_n),
        }
    }

    /// The names in `texts`' quoted texts (between backquotes) given
    /// without marks that are declarations in scope in `module`: each name
    /// `mark_written` would mark, none of a qualified name's parts, a field,
    /// or words in literals. Each with the text it is in.
    fn unmarked(&self, module: &str, texts: &[&str]) -> Vec<(String, String)> {
        let Some(mi) = self.modules.get(module) else { return Vec::new() };
        let mut out = Vec::new();
        for t in texts {
            // Marked names aren't looked at: each stands for a word.
            let plain = unmark(t, &mut |_, _| "\u{2}".to_string());
            for (i, seg) in plain.split('`').enumerate() {
                if i % 2 == 0 {
                    continue;
                }
                for w in written_words(seg) {
                    let word = &seg[w.start..w.end];
                    // `len` and `Type` are built in: one of each, never marked.
                    let declared = |t| in_scope(mi, word, t).is_some_and(|s| !matches!(s, Sym::Len | Sym::Univ));
                    if !w.qualified && (declared(false) || declared(true)) && !out.iter().any(|o: &(String, String)| o.0 == word) {
                        out.push((word.to_string(), crate::core::plain(t)));
                    }
                }
            }
        }
        out
    }
}

/// A name in a text as written, as `Elab::mark_written` finds them: its
/// place, and whether it is a qualifier (`b` in `b.T`).
struct WrittenWord {
    start: usize,
    end: usize,
    qualified: bool,
}

/// The names in `text`, a type or an expression as written: neither a
/// name already marked, a field (`x.f`, `T.f`: after a `.`), nor words
/// inside string or character literals.
fn written_words(text: &str) -> Vec<WrittenWord> {
    let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    let chars: Vec<(usize, char)> = text.char_indices().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i].1;
        // A name marked already.
        if c == '\u{1}' {
            while i < chars.len() && chars[i].1 != '\u{3}' {
                i += 1;
            }
            i += 1;
            continue;
        }
        // A literal.
        if c == '"' || (c == '\'' && (i == 0 || !ident(chars[i - 1].1))) {
            let mut j = i + 1;
            while j < chars.len() && chars[j].1 != c {
                j += if chars[j].1 == '\\' { 2 } else { 1 };
            }
            i = j + 1;
            continue;
        }
        if !(c.is_alphabetic() || c == '_') || (i > 0 && (ident(chars[i - 1].1) || chars[i - 1].1 == '.')) {
            i += 1;
            continue;
        }
        let mut j = i;
        while j < chars.len() && ident(chars[j].1) {
            j += 1;
        }
        let end = chars.get(j).map_or(text.len(), |x| x.0);
        let qualified = chars.get(j).is_some_and(|x| x.1 == '.') && chars.get(j + 1).is_some_and(|x| x.1.is_alphabetic() || x.1 == '_');
        out.push(WrittenWord { start: chars[i].0, end, qualified });
        i = j;
    }
    out
}

/// How the names marked in a diagnostic's texts are shown, and what it
/// gains to tell apart two of one name: a `help:` saying where same-named
/// declarations come from, notes, and labels (§6 rule 8).
struct Named {
    shown: BTreeMap<Marked, String>,
    help: Option<String>,
    notes: Vec<String>,
    /// Module, place and text.
    labels: Vec<Place>,
}

/// Names for the unknowns marked in a diagnostic, in order of first
/// appearance: the first of a name by it, each later one by it with the
/// lowest number (`a1`) that is no other unknown's name there.
fn name_unknowns(metas: &[(Marked, String)], shown: &mut BTreeMap<Marked, String>) {
    let mut taken: BTreeSet<String> = metas.iter().map(|(_, n)| n.clone()).collect();
    let mut first: BTreeSet<&str> = BTreeSet::new();
    for (m, name) in metas {
        if first.insert(name) {
            shown.insert(*m, name.clone());
            continue;
        }
        let mut k = 1;
        while taken.contains(&format!("{name}{k}")) {
            k += 1;
        }
        let renamed = format!("{name}{k}");
        taken.insert(renamed.clone());
        shown.insert(*m, renamed);
    }
}

/// What `name` is in `mi`'s scope, as `Elab::resolve` finds it.
fn in_scope(mi: &ModuleInfo, name: &str, type_pos: bool) -> Option<Sym> {
    let firsts = if type_pos { [&mi.types, &mi.import_types] } else { [&mi.values, &mi.import_values] };
    let seconds = if type_pos { [&mi.values, &mi.import_values] } else { [&mi.types, &mi.import_types] };
    firsts.into_iter().chain(seconds).find_map(|map| map.get(name).copied())
}

/// The standard library module declaring `name`, a name the prelude
/// re-exports from it.
pub fn prelude_home(name: &str) -> &'static str {
    match name {
        "List" => "std.collection.list",
        "Array" | "Bytes" => "std.collection.array",
        "String" | "valid_utf8" => "std.string",
        "Seq" | "View" | "Split" | "len" | "uncons" | "contains" | "count" | "all" | "any" | "take" | "drop" => "std.seq",
        _ => "std.core",
    }
}
