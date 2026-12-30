//! Unused code (#633): declarations no root reaches (W020), constructors
//! nothing reached builds (W023), record fields nothing reached reads (W024).
//!
//! Every resolved name is a reference from the declaration it is written
//! in (found by its span) to what it names. Marking from the roots (`main`
//! and every export; every lemma, test and instance) over those
//! references finds what is used, mutual recursion that nothing else
//! reaches included.

use super::classes::Origin;
use super::index::Target;
use super::*;
use crate::syntax::ast::{DeclKind, Export};

/// How a name is used.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RefKind {
    /// Named: a function called or passed, a type in a signature.
    Use,
    /// A constructor applied: a value built.
    Build,
    /// A constructor in a pattern: matched, not built.
    Match,
    /// A field read: `r.f`, or bound by a pattern.
    Read,
}

/// One reference, at `span` in `module`.
#[derive(Clone, Debug)]
pub struct Ref {
    pub module: String,
    pub span: Span,
    pub target: Target,
    pub kind: RefKind,
}

/// A declaration of a program module, after classes are desugared.
#[derive(Clone, Debug)]
pub struct Entry {
    pub span: Span,
    /// Its name and where it is written.
    pub name: Option<(String, Span)>,
    /// `function`, `lemma`, `constant`, `enum`, `record`, `type`, `class`, `instance` or `test`.
    pub what: &'static str,
    pub sym: Option<Sym>,
    pub export: bool,
    /// Declared `internal` (§6 rule 10).
    pub internal: bool,
    pub origin: Origin,
}

/// What references come from.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Owner {
    Root,
    Node(Target),
}

/// The outcome: warnings by module, and the declarations found unused
/// (their branches aren't asked about, #633 d).
pub struct Unused {
    pub warnings: Vec<(String, Diagnostic)>,
    pub dead: Vec<(String, Span)>,
}

impl Elab {
    /// Record a reference from the code being elaborated (not the standard
    /// library's loaded for it).
    pub fn reference(&mut self, span: Span, t: Target, kind: RefKind) {
        if self.loaded_std() || self.completing.is_some() {
            return;
        }
        self.refs.push(Ref { module: self.cur.clone(), span, target: t, kind });
    }

    /// A value of type `ty` formatted or compared: each of its fields read.
    pub fn observe(&mut self, span: Span, ty: Val) {
        if !self.loaded_std() && self.completing.is_none() {
            self.observed.push((self.cur.clone(), span, ty));
        }
    }

    /// `used`, and the types of the modules `own` that whoever uses one of
    /// them gets values of (§9.7): those its interface names (§6 rule 2),
    /// and theirs. A module can take such a value apart by its type alone
    /// (§5.2, `x.f`), so nothing it writes need name the type.
    fn given_with(&self, used: &[Target], own: &[String]) -> Vec<Target> {
        let mut out: Vec<Target> = Vec::new();
        let mut seen: HashSet<Target> = HashSet::new();
        let mut todo: Vec<Target> = used.to_vec();
        while let Some(t) = todo.pop() {
            let home = match t {
                Target::Def(d) => &self.g.defs[d.0 as usize].module,
                Target::Ty(t) => &self.g.tys[t.0 as usize].module,
                Target::Con(c) => &self.g.tys[self.g.cons[c.0 as usize].ty.0 as usize].module,
                _ => continue,
            };
            if !own.iter().any(|m| **m == **home) || !seen.insert(t) {
                continue;
            }
            out.push(t);
            match t {
                Target::Con(c) => todo.push(Target::Ty(self.g.cons[c.0 as usize].ty)),
                Target::Def(d) => {
                    // An alias: what it stands for.
                    let info = &self.g.defs[d.0 as usize];
                    if crate::core::is_type_former(&info.ty) {
                        info.body.iter().for_each(|b| super::exposed::globals_of(b, &mut todo));
                    }
                }
                _ => {}
            }
            todo.extend(self.interface_names(t).into_iter().map(|(_, _, t)| t).filter(|t| match t {
                Target::Def(d) => crate::core::is_type_former(&self.g.defs[d.0 as usize].ty),
                _ => true,
            }));
        }
        out
    }

    /// The fields an observed value of type `ty` has, its parts' included.
    fn observed_fields(&self, ty: &Val, seen: &mut HashSet<TyId>, read: &mut HashSet<(ConId, Rc<str>)>) {
        // High enough for any local the type mentions.
        let t = quote(&self.g, 1024, &crate::core::force_meta(&self.g, ty.clone()));
        self.observed_tm(&t, seen, read);
    }

    fn observed_tm(&self, t: &Tm, seen: &mut HashSet<TyId>, read: &mut HashSet<(ConId, Rc<str>)>) {
        let mut ids = Vec::new();
        ty_cons(t, &mut ids);
        for id in ids {
            if !seen.insert(id) {
                continue;
            }
            for c in &self.g.tys[id.0 as usize].ctors {
                for f in &self.g.cons[c.0 as usize].fields {
                    read.insert((*c, f.0.clone()));
                    self.observed_tm(&f.3, seen, read);
                }
            }
        }
    }

    /// Record module `name`'s declarations.
    pub fn note_decls(&mut self, name: &str, m: &ast::Module, ids: &[Option<Sym>]) {
        if self.loaded_std() {
            return;
        }
        let mut v = Vec::new();
        for (k, (d, id)) in m.decls.iter().zip(ids).enumerate() {
            let origin = self.decl_origin.get(k).cloned().unwrap_or_default();
            let what = match (&d.kind, &origin) {
                (_, Origin::ClassRecord) => "class",
                (DeclKind::Fn { test: true, .. }, _) => "test",
                (DeclKind::Fn { .. }, _) => "function",
                (DeclKind::Lemma { .. }, _) => "lemma",
                (DeclKind::Const { .. }, _) => "constant",
                (DeclKind::Enum { .. }, _) => "enum",
                (DeclKind::Record { .. }, _) => "record",
                (DeclKind::Alias { .. }, _) => "type",
                _ => "instance",
            };
            let name = super::decls::decl_name(d).map(|n| (n.name.clone(), n.span));
            // An `internal` declaration is a root only while a module
            // importing its module isn't loaded (§6 rule 10, §9.7).
            v.push(Entry { span: d.span, name, what, sym: *id, export: d.export != Export::No && !d.internal, internal: d.internal, origin });
        }
        self.decl_table.insert(name.to_string(), v);
    }

    /// Unused declarations, constructors and fields of the modules `own`
    /// (the program's own, #633); `root` is the module checked.
    pub fn unused(&self, root: &str, own: &[String]) -> Unused {
        let main = self.modules.get(root).and_then(|m| m.values.get("main").copied());
        let program = main.is_some();
        let main = main.map(|s| self.named_sym(s)).unwrap_or_default();
        // Neither `main` nor any export: nothing says what the module is
        // for, so each declaration is a root (#633 h).
        // Re-exported to every importer (§6 rule 12): roots, as exports are.
        let reexported = |m: &str| -> Vec<Sym> {
            let Some(mi) = self.modules.get(m) else { return Vec::new() };
            let types = mi.reexported_types.iter().filter(|(n, _)| mi.exported_types.contains(*n));
            let values = mi.reexported_values.iter().filter(|(n, _)| mi.exported_values.contains(*n));
            types.chain(values).map(|(_, s)| *s).collect()
        };
        let scratch = !program && self.decl_table.get(root).is_none_or(|v| v.iter().all(|e| !e.export)) && reexported(root).is_empty();
        // What a module re-exports to its package alone (`internal import`).
        let reexported_internal = |m: &str| -> Vec<Sym> {
            let Some(mi) = self.modules.get(m) else { return Vec::new() };
            let types = mi.reexported_types.iter().filter(|(n, _)| mi.internal_types.contains(*n));
            let values = mi.reexported_values.iter().filter(|(n, _)| mi.internal_values.contains(*n));
            types.chain(values).map(|(_, s)| *s).collect()
        };
        // What a module of their package that isn't loaded can use of the
        // modules with `internal` declarations or re-exports (§9.7): those
        // it names are roots, as exports are, with what it gets by them.
        let mut elsewhere: HashMap<String, HashSet<String>> = HashMap::new();
        let mut by_pkg: HashMap<String, HashSet<&str>> = HashMap::new();
        for m in own {
            let internal = self.decl_table.get(m).is_some_and(|v| v.iter().any(|e| e.internal)) || !reexported_internal(m).is_empty();
            if internal {
                by_pkg.entry(self.package_of(m)).or_default().insert(m.as_str());
            }
        }
        for (pkg, targets) in &by_pkg {
            elsewhere.extend(stdlib::used_elsewhere(pkg, self.base_dir.as_deref(), targets, own));
        }
        // Each class function or lemma stands for its class.
        let mut member_of: HashMap<DefId, TyId> = HashMap::new();
        for m in own {
            let entries = self.decl_table.get(m).map(|v| v.as_slice()).unwrap_or(&[]);
            // The classes, by where they start: a class's functions are
            // inside it, and classes don't nest, so the one a function is in
            // is the last to start before it.
            let mut classes: Vec<(Span, TyId)> = entries
                .iter()
                .filter_map(|c| match (&c.origin, c.sym) {
                    (Origin::ClassRecord, Some(Sym::Ty(t))) => Some((c.span, t)),
                    _ => None,
                })
                .collect();
            classes.sort_by_key(|c| c.0.start);
            for e in entries {
                if let (Origin::ClassMethod | Origin::ClassLemma | Origin::ClassDefault | Origin::ClassLeftOut, Some(Sym::Def(d))) = (&e.origin, e.sym) {
                    let before = classes.partition_point(|c| c.0.start <= e.span.start);
                    let class = classes[..before].iter().rev().find(|c| e.span.end <= c.0.end).map(|c| c.1);
                    if let Some(t) = class {
                        member_of.insert(d, t);
                    }
                }
            }
        }
        let node_of = |e: &Entry| -> Owner {
            match (&e.origin, e.sym) {
                (Origin::InstDict(_) | Origin::InstMember(_) | Origin::InstType, _) => Owner::Root,
                (Origin::ClassMethod | Origin::ClassLemma | Origin::ClassDefault | Origin::ClassLeftOut, Some(Sym::Def(d))) => match member_of.get(&d) {
                    Some(t) => Owner::Node(Target::Ty(*t)),
                    None => Owner::Root,
                },
                (_, _) if matches!(e.what, "lemma" | "instance" | "test") => Owner::Root,
                (_, Some(Sym::Def(d))) => Owner::Node(Target::Def(d)),
                (_, Some(Sym::Ty(t))) => Owner::Node(Target::Ty(t)),
                _ => Owner::Root,
            }
        };
        // The declaration a reference is written in: the innermost one
        // containing it (a class's functions are inside the class).
        let spans: HashMap<&str, Spans> = own
            .iter()
            .filter_map(|m| Some((m.as_str(), Spans::new(self.decl_table.get(m)?))))
            .collect();
        let owner_at = |m: &str, sp: Span| -> Owner {
            if sp.start >= SYNTHETIC {
                return Owner::Root;
            }
            let (Some(entries), Some(spans)) = (self.decl_table.get(m), spans.get(m)) else { return Owner::Root };
            spans.innermost(sp).map_or(Owner::Root, |k| node_of(&entries[k]))
        };
        // What a use of `t` also uses.
        let implied = |t: Target| -> Option<Target> {
            match t {
                Target::Con(c) | Target::Field(c, _) => Some(Target::Ty(self.g.cons[c.0 as usize].ty)),
                Target::Def(d) => member_of.get(&d).map(|t| Target::Ty(*t)),
                _ => None,
            }
        };
        let mut edges: HashMap<Owner, Vec<(Target, RefKind)>> = HashMap::new();
        for r in &self.refs {
            if own.contains(&r.module) {
                edges.entry(owner_at(&r.module, r.span)).or_default().push((r.target, r.kind));
            }
        }
        // Roots: `main` and every export; and everything lemmas and
        // instances name.
        let mut live: HashSet<Target> = HashSet::new();
        let mut built: HashSet<ConId> = HashSet::new();
        let mut read: HashSet<(ConId, Rc<str>)> = HashSet::new();
        let mut work: Vec<Owner> = vec![Owner::Root];
        let mark = |t: Target, live: &mut HashSet<Target>, work: &mut Vec<Owner>| {
            let mut t = Some(t);
            while let Some(x) = t {
                if !live.insert(x) {
                    break;
                }
                work.push(Owner::Node(x));
                t = implied(x);
            }
        };
        for m in own {
            for e in self.decl_table.get(m).map(|v| v.as_slice()).unwrap_or(&[]) {
                let is_main = m == root && e.name.as_ref().is_some_and(|n| n.0 == "main") && (e.what == "function" || e.what == "constant" && e.export);
                if !(is_main || e.export || (scratch && m == root)) {
                    continue;
                }
                if let Owner::Node(t) = node_of(e) {
                    mark(t, &mut live, &mut work);
                    // An exported type's constructors and fields are its
                    // interface (all of a module's, #633 h).
                    if let Target::Ty(tid) = t {
                        for c in &self.g.tys[tid.0 as usize].ctors {
                            built.insert(*c);
                            for f in &self.g.cons[c.0 as usize].fields {
                                read.insert((*c, f.0.clone()));
                            }
                        }
                    }
                }
            }
        }
        let target = |sym: Sym| match sym {
            Sym::Def(d) => Some(member_of.get(&d).map_or(Target::Def(d), |t| Target::Ty(*t))),
            Sym::Ty(t) => Some(Target::Ty(t)),
            Sym::Con(c) => Some(Target::Con(c)),
            _ => None,
        };
        let mut used: Vec<Target> = Vec::new();
        for (m, names) in &elsewhere {
            let Some(mi) = self.modules.get(m) else { continue };
            let named = names.iter().flat_map(|n| [(n, true), (n, false)]);
            used.extend(named.filter(|(n, ty_ns)| mi.is_internal(n, *ty_ns)).filter_map(|(n, ty_ns)| target(mi.sym(n, ty_ns)?)));
            // The types its instances give their classes' types: a value of
            // one comes from the class's functions, whoever names them.
            for e in self.decl_table.get(m).into_iter().flatten() {
                if let (Origin::InstDict(_), Some(Sym::Def(d))) = (&e.origin, e.sym) {
                    let mut found = Vec::new();
                    self.g.defs[d.0 as usize].body.iter().for_each(|b| super::exposed::globals_of(b, &mut found));
                    used.extend(found.into_iter().filter(|t| matches!(t, Target::Ty(_))));
                }
            }
        }
        let exported = own.iter().flat_map(|m| reexported(m)).filter_map(target);
        for t in exported.chain(self.given_with(&used, own)) {
            mark(t, &mut live, &mut work);
            match t {
                Target::Ty(tid) if !self.g.tys[tid.0 as usize].is_abstract => {
                    for c in &self.g.tys[tid.0 as usize].ctors {
                        built.insert(*c);
                        for f in &self.g.cons[c.0 as usize].fields {
                            read.insert((*c, f.0.clone()));
                        }
                    }
                }
                Target::Con(c) => {
                    built.insert(c);
                }
                _ => {}
            }
        }
        let mut done: HashSet<Owner> = HashSet::new();
        while let Some(o) = work.pop() {
            if !done.insert(o) {
                continue;
            }
            for (t, kind) in edges.get(&o).map(|v| v.as_slice()).unwrap_or(&[]) {
                match (kind, t) {
                    (RefKind::Build, Target::Con(c)) => {
                        built.insert(*c);
                    }
                    (RefKind::Read, Target::Field(c, k)) => {
                        if let Some(f) = self.g.cons[c.0 as usize].fields.get(*k) {
                            read.insert((*c, f.0.clone()));
                        }
                    }
                    _ => {}
                }
                mark(*t, &mut live, &mut work);
            }
        }
        // Formatting or comparing a value reads its fields.
        let mut seen = HashSet::new();
        for (m, sp, ty) in &self.observed {
            if own.contains(m) && match owner_at(m, *sp) {
                Owner::Root => true,
                Owner::Node(t) => live.contains(&t),
            } {
                self.observed_fields(ty, &mut seen, &mut read);
            }
        }
        // Who uses each target: the declarations naming it, or naming
        // something that uses it.
        let mut users_of: HashMap<Target, Vec<Target>> = HashMap::new();
        for (o, ts) in &edges {
            let Owner::Node(u) = o else { continue };
            for (x, _) in ts {
                users_of.entry(*x).or_default().push(*u);
                if let Some(y) = implied(*x) {
                    users_of.entry(y).or_default().push(*u);
                }
            }
        }
        // Each record's fields, where they are declared.
        let mut fields_of: HashMap<ConId, Vec<(&str, Span)>> = HashMap::new();
        for (k, (dm, sp)) in &self.decl_at {
            if let Target::Field(c, _) = k {
                fields_of.entry(*c).or_default().push((dm.as_str(), *sp));
            }
        }
        let mut out = Unused { warnings: Vec::new(), dead: Vec::new() };
        let name_of = |t: Target| -> Text {
            match t {
                Target::Def(d) => self.named_def(d),
                Target::Ty(t) => self.named_ty(t),
                _ => Text::new(),
            }
        };
        for m in own {
            let text = self.sources.get(m).map(|f| f.text.as_str()).unwrap_or("");
            for e in self.decl_table.get(m).map(|v| v.as_slice()).unwrap_or(&[]) {
                if !matches!(e.origin, Origin::Written | Origin::ClassRecord) || matches!(e.what, "lemma" | "instance" | "test") {
                    continue;
                }
                let (Some((name, at)), Owner::Node(t)) = (&e.name, node_of(e)) else { continue };
                if !live.contains(&t) {
                    out.dead.push((m.clone(), e.span));
                    // The unused declarations that use this one.
                    let mut users: Vec<Text> =
                        users_of.get(&t).map(|v| v.as_slice()).unwrap_or(&[]).iter().filter(|u| **u != t).map(|u| name_of(*u)).filter(|n| !n.is_empty()).collect();
                    users.sort_by_key(|u| crate::core::plain(u));
                    users.dedup();
                    let shown = Some(name_of(t)).filter(|n| !n.is_empty()).unwrap_or_else(|| verbatim(name));
                    let mut d = Diagnostic::warning("W020", text!("{} `{shown}` is never used", wording(e.what)), *at)
                        .with_label(if program { text!("neither `{main}` nor an export reaches it") } else { text!("nothing exported reaches it") });
                    if !users.is_empty() {
                        let list = users.iter().map(|u| text!("`{u}`")).collect::<Vec<_>>().joined(", ");
                        let them = if users.len() == 1 { text!("it is unused too") } else { text!("they are unused too") };
                        d = d.with_note(text!("only {list} use{} it, and {them}", if users.len() == 1 { text!("s") } else { text!("") }));
                    }
                    // Every module of its package that could use an
                    // `internal` one is loaded (§9.7).
                    d = d.with_help(if e.internal {
                        text!("remove it, or export it if other packages should use it")
                    } else {
                        text!("remove it, or export it if other modules should use it")
                    });
                    out.warnings.push((m.clone(), d));
                    continue;
                }
                // A used type: its constructors built, its fields read.
                let Target::Ty(tid) = t else { continue };
                if e.what == "class" {
                    continue;
                }
                let info = &self.g.tys[tid.0 as usize];
                let mut never_built = false;
                for c in &info.ctors {
                    // `auto` and a lemma's call build a proof (§7.2).
                    if built.contains(c) || Some(*c) == self.g.well_known.proof_con {
                        continue;
                    }
                    never_built = true;
                    let at = self.decl_at.get(&Target::Con(*c)).map_or(*at, |x| x.1);
                    let cname = self.named_con(*c);
                    let d = if info.is_record {
                        Diagnostic::warning("W023", text!("record `{cname}` is never built"), at)
                            .with_label(text!("nothing used makes one"))
                            .with_help(text!("remove it, or build one where it is needed"))
                    } else {
                        Diagnostic::warning("W023", text!("constructor `{cname}` is never built"), at)
                            .with_label(text!("nothing used makes this value"))
                            .with_help(text!("remove it, with any `match` arm for it"))
                    };
                    out.warnings.push((m.clone(), d));
                }
                if !info.is_record || never_built {
                    continue;
                }
                let c = info.ctors[0];
                let mut fields: Vec<(Span, String)> = fields_of
                    .get(&c)
                    .map(|v| v.as_slice())
                    .unwrap_or(&[])
                    .iter()
                    .filter(|(dm, _)| dm == m)
                    .map(|(_, sp)| (*sp, text.get(sp.start as usize..sp.end as usize).unwrap_or("").to_string()))
                    .collect();
                fields.sort_by_key(|f| f.0.start);
                for (sp, fname) in fields {
                    if !read.contains(&(c, Rc::from(fname.as_str()))) {
                        out.warnings.push((
                            m.clone(),
                            Diagnostic::warning("W024", text!("field `{}` of `{}` is never read", field_named(&fname), self.named_ty(tid)), sp)
                                .with_label(text!("nothing used reads it"))
                                .with_help(text!("remove it")),
                        ));
                    }
                }
            }
        }
        out
    }
}

/// A module's declarations' spans, to find the innermost one containing a
/// span in time logarithmic in their number. Two declarations' spans are
/// disjoint, or one is inside the other (a class's functions are inside
/// the class), so the ones containing a span are a chain: the last to
/// start before it, and its enclosing ones.
struct Spans {
    /// Each span, its entry and the nearest span around it, by start
    /// (and the longer first); of equal spans, the first entry's alone.
    by_start: Vec<(Span, usize, Option<usize>)>,
}

impl Spans {
    fn new(entries: &[Entry]) -> Spans {
        let mut order: Vec<usize> = (0..entries.len()).filter(|k| entries[*k].span.start < SYNTHETIC).collect();
        // Stable: of equal spans, the first entry comes first.
        order.sort_by_key(|k| (entries[*k].span.start, std::cmp::Reverse(entries[*k].span.end)));
        order.dedup_by_key(|k| entries[*k].span);
        let mut by_start: Vec<(Span, usize, Option<usize>)> = Vec::with_capacity(order.len());
        // The spans still open at each start, the innermost last.
        let mut open: Vec<usize> = Vec::new();
        for k in order {
            let sp = entries[k].span;
            while open.last().is_some_and(|o| by_start[*o].0.end < sp.end) {
                open.pop();
            }
            by_start.push((sp, k, open.last().copied()));
            open.push(by_start.len() - 1);
        }
        Spans { by_start }
    }

    /// The entry with the shortest span containing `sp`.
    fn innermost(&self, sp: Span) -> Option<usize> {
        let mut at = self.by_start.partition_point(|e| e.0.start <= sp.start).checked_sub(1);
        while let Some(i) = at {
            let (span, k, parent) = self.by_start[i];
            if sp.end <= span.end {
                return Some(k);
            }
            at = parent;
        }
        None
    }
}

/// The type constructors `t` mentions.
fn ty_cons(t: &Tm, out: &mut Vec<TyId>) {
    match t {
        Tm::TyCon(id) => out.push(*id),
        Tm::TyConApp(id, v) => {
            out.push(*id);
            v.iter().for_each(|x| ty_cons(x, out));
        }
        Tm::App(a, b, ..) | Tm::Pi(_, _, _, a, b, _) => {
            ty_cons(a, out);
            ty_cons(b, out);
        }
        _ => {}
    }
}
