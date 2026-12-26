//! Modules, imports, and declarations.

use super::*;
use super::classes::DEFAULT_REF;
use super::stdlib::PRELUDE;
use crate::syntax::ast::{Constraint, DeclKind, Export, Expr, ExprKind, Ident, Reexport};
use crate::syntax::token::Kw;
use std::collections::{BTreeMap, BTreeSet};

/// A type at its arguments, each reduced to whether it has a value (#666).
type TypeInstance = (TyId, Vec<bool>);

/// A constructor invariant while its fields are elaborated: the predicate,
/// its text and span, the level it was made at, and the field's alias if it
/// comes from a refinement-alias field type, and the aliases it
/// comes through (`ChainPred::path`).
type FieldInv = (Tm, Text, Span, usize, Option<(usize, DefId)>, super::refine::Chain);
/// A declaration's name's local and its type, if it is the declaration's.
type NameLocal<'a> = dyn Fn(&Cx, &str) -> Option<(usize, Val)> + 'a;

/// Signature of a function or lemma, elaborated into a context.
pub struct Sig {
    pub cx: Cx,
    /// (name, mult, icit, type) for every binder, implicit ones first.
    pub binders: Vec<(Name, Mult, Icit, Tm)>,
    pub result: Tm,
    pub n_implicit: usize,
    /// Header predicates, over the binders then the result (§7.1).
    pub preds: Vec<Pred>,
    pub result_name: String,
    /// Named preconditions (#632): name and index in `preds`.
    pub hyps: Vec<(String, usize)>,
    /// Parameters whose refinements mention later parameters (#102): the
    /// binder, and its refined type over all the binders. The binder's own
    /// type in `binders` is the type without its refinements.
    pub late: Vec<Late>,
    /// Implicit binders among the explicit ones (all at `n_implicit` or
    /// later): the dictionaries of clauses naming a parameter, each right
    /// after the last one it names (`t~ghost Type, Parse t`, #161).
    pub inner: Vec<usize>,
    /// Its type equations (#209), over the binders.
    pub teqs: Vec<super::tyeq::TyEq>,
    /// Its parameters' types' equations (#209, #812), at any depth: they
    /// hold in the body, and are asked of each call as its own are.
    pub ty_teqs: Vec<super::tyeq::TypeTeq>,
}

/// Some of a module's declarations, by index, each with what it registered,
/// in the module's order.
type Sel = [(usize, Option<Sym>)];

/// A name to suggest for a declaration whose own, `n`, is taken (`x_2`,
/// `Shape2`): of the same form, so the naming warnings have nothing to say.
fn another_name(n: &str) -> String {
    if n.starts_with(|c: char| c.is_uppercase()) { format!("{n}2") } else { format!("{n}_2") }
}

impl Elab {
    pub fn elab_module(&mut self, name: &str, m: &ast::Module, is_stdlib: bool) {
        if self.loading.iter().any(|n| n == name) {
            return;
        }
        self.loading.push(name.to_string());
        super::kept::elaborating();
        self.deps_changes += 1;
        self.cur = name.to_string();
        let declaring = self.declaring.take();
        self.stdlib_mode = is_stdlib;
        let instances = m.decls.iter().any(|d| matches!(d.kind, ast::DeclKind::Instance { .. })).then_some(Vis::Public);
        self.modules.insert(name.to_string(), ModuleInfo { name: name.to_string(), instances, ..Default::default() });

        self.imports(m, name);
        self.g.meta_scope(name.into());
        // `CHECKERS_ELAB_TIME=1`: each module's elaboration time, its imports'
        // not included (to find what makes the types phase slow).
        let started = std::time::Instant::now();
        self.cur = name.to_string();
        self.stdlib_mode = is_stdlib;
        // Classes and instances become records, functions and lemmas (#615).
        self.pending_insts.clear();
        self.desc_uses.clear();
        self.desc_reported.clear();
        let once = self.names_once(m);
        let (desugared, origins) = self.desugar_classes(once);
        self.decl_origin = origins;
        let m = &desugared;
        let ids = self.register(m);
        self.register_classes(m, &ids);
        // The standard library's `not` and `len`, as messages name them.
        for (module, name) in [("std.core", "not"), ("std.seq", "len")] {
            if self.cur == module {
                if let Some(Sym::Def(d)) = self.modules.get(module).and_then(|mi| mi.values.get(name)).copied() {
                    let wk = &mut self.g.well_known;
                    *if name == "not" { &mut wk.not } else { &mut wk.len } = Some(d);
                }
            }
        }
        self.decl_spans.insert(name.to_string(), m.decls.iter().zip(&ids).map(|(d, id)| (d.span, *id)).collect());
        self.note_decls(name, m, &ids);
        self.phase_type_params(m, &ids);
        let tys: Vec<TyId> = ids.iter().flatten().filter_map(|s| if let Sym::Ty(t) = s { Some(*t) } else { None }).collect();
        self.mark_class_params(&tys);
        self.declaring = None;
        self.register_module_type_bases();
        // Declarations in the order of what they use, not of the file (#557).
        // Each instance's dictionary, with its class's record if the class
        // is this module's.
        let records: HashMap<TyId, usize> =
            ids.iter().enumerate().filter_map(|(k, id)| if let Some(Sym::Ty(t)) = id { Some((*t, k)) } else { None }).collect();
        let dicts: Vec<(usize, Option<usize>)> = self
            .decl_origin
            .iter()
            .enumerate()
            .filter_map(|(k, o)| match o {
                super::classes::Origin::InstDict(ix) => Some((k, *ix)),
                _ => None,
            })
            .map(|(k, ix)| {
                let p = &self.pending_insts[ix];
                let class = p.class.or_else(|| match self.resolve(&p.class_name, true) {
                    Some(Sym::Ty(t)) => Some(t),
                    _ => None,
                });
                let own = class.filter(|t| self.class_defs.get(t).is_some_and(|c| c.module == self.cur));
                (k, own.and_then(|t| records.get(&t).copied()))
            })
            .collect();
        let classes: Vec<(String, Vec<String>)> = self
            .class_defs
            .values()
            .filter(|c| c.module == self.cur)
            .map(|c| (c.name.clone(), c.members.iter().filter(|m| !matches!(m, ast::ClassMember::Type { .. })).map(|m| m.name().name.clone()).collect()))
            .collect();
        // A default's copy at an instance after the default (#338): which
        // of its references are at the class's parameter is known there.
        let default_of: HashMap<&str, usize> = self.default_decls.iter().map(|(j, key)| (key.as_str(), *j)).collect();
        let after: Vec<(usize, usize)> = self
            .default_copies
            .iter()
            .filter_map(|(k, c)| default_of.get(c.key.as_str()).map(|j| (*k, *j)))
            // What it proves of a default's values is what its class's check
            // leaves to it.
            .chain(m.decls.iter().enumerate().filter_map(|(k, d)| {
                let (key, _) = self.taken_checks.get(&decl_name(d)?.name)?;
                self.type_defaults.iter().find(|(_, t)| t.key == *key).map(|(j, _)| (k, *j))
            }))
            .collect();
        // Each instance's members, with its dictionary.
        let dict_of: HashMap<usize, usize> = self.decl_origin.iter().enumerate().filter_map(|(k, o)| if let super::classes::Origin::InstDict(ix) = o { Some((*ix, k)) } else { None }).collect();
        let members: Vec<(usize, usize)> = self
            .decl_origin
            .iter()
            .enumerate()
            .filter_map(|(k, o)| if let super::classes::Origin::InstMember(ix) = o { dict_of.get(ix).map(|d| (k, *d)) } else { None })
            .collect();
        let types = super::order::ClassTypes {
            typed: &self.after_type_checks,
            asked: self.type_defaults.iter().map(|(k, t)| (*k, t.bases.iter().chain(&t.preds).chain(t.relied.iter().map(|(_, e)| e)).collect())).collect(),
            checks: self.type_checks.keys().copied().collect(),
        };
        let plan = super::order::plan(m, &dicts, &classes, &after, &members, &types);
        for chain in &plan.cycles {
            let name = |k: usize| {
                let plain = decl_name(&m.decls[k]).map(|n| n.name.clone()).unwrap_or_default();
                ids[k].map_or_else(|| verbatim(&plain), |s| self.named_sym(s))
            };
            let span = decl_name(&m.decls[chain[0]]).map(|n| n.span).unwrap_or(m.decls[chain[0]].span);
            let shown: Vec<Text> = chain.iter().map(|k| text!("`{}`", name(*k))).collect();
            let msg = if chain.len() <= 2 {
                text!("`{}` depends on itself", name(chain[0]))
            } else {
                text!("`{}` depends on itself: {}", name(chain[0]), shown.joined(" → "))
            };
            let aliases = chain.iter().all(|k| matches!(m.decls[*k].kind, ast::DeclKind::Alias { .. }));
            let help = if aliases {
                text!("an alias stands for its definition, so this would never end; a type can contain itself only through an `enum` or a `record`")
            } else {
                text!("a type, signature or constant can't need its own value; break the chain (recursion between function bodies is fine)")
            };
            self.err(Diagnostic::error("E0225", msg, span).with_help(help));
        }
        for k in &plan.unchecked {
            if let Some(Sym::Ty(t)) = ids[*k] {
                self.cycle_tys.insert(t);
            }
        }
        let mut sigs: HashMap<usize, Sig> = HashMap::new();
        for group in &plan.groups {
            // The group's declarations alone, in the module's order: each
            // phase visits these, not the whole module (#926).
            let mut keep: Vec<usize> = group.iter().map(|n| n.decl()).collect();
            keep.sort_unstable();
            keep.dedup();
            let mask: Vec<(usize, Option<Sym>)> = keep.into_iter().filter(|k| ids[*k].is_some()).map(|k| (k, ids[k])).collect();
            let label = mask.iter().map(|(_, id)| self.scope_label(*id)).collect::<Vec<_>>().join(" ");
            self.g.meta_scope(label.into());
            match group[0] {
                super::order::Node::Head(k) => match &m.decls[k].kind {
                    DeclKind::Enum { .. } | DeclKind::Record { .. } | DeclKind::Alias { .. } => {
                        self.phase_aliases(m, &mask);
                        self.phase_type_conds(m, &mask);
                        self.phase_ctors(m, &mask);
                        self.group_polarity(&mask);
                    }
                    DeclKind::Const { .. } => self.phase_consts(m, &mask),
                    _ => {
                        sigs.extend(self.phase_signatures(m, &mask));
                        self.phase_lemma_statements(m, &mask, &mut sigs);
                        self.phase_measures(m, &mask, &sigs);
                    }
                },
                super::order::Node::Body(k) => {
                    let one: HashMap<usize, Sig> = sigs.remove(&k).map(|s| (k, s)).into_iter().collect();
                    let (errors, diags) = (self.with_errors.len(), self.diags.len());
                    self.phase_bodies(m, &mask, one, false);
                    let failed = self.with_errors.len() > errors || self.diags[diags..].iter().any(|(_, d)| d.is_error());
                    self.class_type_checked(k, failed);
                    // A type function, proved, computes types to completion.
                    if let Some(Sym::Def(d)) = ids[k] {
                        self.settle_type_fn(d);
                    }
                }
                super::order::Node::Types(k) => {
                    if let (Some(Sym::Def(d)), Some(sig)) = (ids[k], sigs.get(&k)) {
                        self.phase_instance_types(&m.decls[k], d, sig);
                    }
                }
                super::order::Node::Dicts(_) | super::order::Node::TypeDicts(_) => unreachable!("a plan's groups don't hold the dictionaries' node"),
            }
            self.declaring = None;
            self.check_marks(false);
        }
        // Each dictionary has its body.
        for (k, _) in &dicts {
            if let Some(Sym::Def(d)) = ids[*k] {
                self.g.inst_types.remove(&d);
            }
        }
        self.elab_class_type_preds();
        self.phase_positivity(m, &ids);
        let all: Vec<(usize, Option<Sym>)> = ids.iter().copied().enumerate().collect();
        self.phase_bodies(m, &all, HashMap::new(), true);
        self.check_marks(true);
        self.g.meta_scope(format!("{name}#end").into());
        self.retry_late();
        for (did, binders, result, preds) in std::mem::take(&mut self.pending_bounds) {
            let b = self.signature_bounds(&binders, &result, &preds);
            if b.iter().any(Option::is_some) {
                self.bounds.insert(did, b);
            }
        }
        // Those that couldn't be proved before the module's end.
        for d in self.module_fns.clone() {
            self.settle_type_fn(d);
        }
        self.check_termination();
        self.settle_default_copies();
        // A transparent function's private helpers are visible to the prover
        // too, or its body would say nothing (#537): close the set over calls.
        // An exported function it calls is not a helper: its signature is its
        // interface, so it stays sealed (#244); so does an `internal` one,
        // as an export does within its package (§6 rule 10).
        let exported: HashSet<DefId> = m
            .decls
            .iter()
            .zip(&ids)
            .filter_map(|(d, id)| match (&d.kind, id) {
                (DeclKind::Fn { .. }, Some(Sym::Def(did))) if d.export == Export::Yes => Some(*did),
                _ => None,
            })
            .collect();
        let mut stack: Vec<DefId> = self.transparent.iter().copied().filter(|d| *self.g.defs[d.0 as usize].module == *name).collect();
        while let Some(d) = stack.pop() {
            let mut used = Vec::new();
            if let Some(b) = &self.g.defs[d.0 as usize].body {
                defs_in(b, &mut used);
            }
            for u in used {
                // An instance's function a dictionary holds isn't its helper:
                // it is sealed unless marked `transparent` (#249).
                if self.inst_fns.contains(&u) {
                    continue;
                }
                let info = &self.g.defs[u.0 as usize];
                if *info.module == *name && info.body.is_some() && !info.opaque && !exported.contains(&u) && self.transparent.insert(u) {
                    stack.push(u);
                }
            }
        }
        // Seal the module's functions (#537): importers see signatures only.
        for (d, id) in m.decls.iter().zip(&ids) {
            if let (DeclKind::Fn { .. }, Some(Sym::Def(did))) = (&d.kind, id) {
                // A transparent function's private helpers stay unsealed too.
                if d.export != Export::Transparent && !self.transparent.contains(did) {
                    self.g.defs[did.0 as usize].sealed = true;
                }
            }
        }
        self.g.known_disk.borrow_mut().sealed();
        self.loading.pop();
        self.declaring = declaring;
        self.deps_changes += 1;
        if std::env::var_os("CHECKERS_ELAB_TIME").is_some() {
            eprintln!("{name}: {:.1} ms", started.elapsed().as_secs_f64() * 1000.0);
        }
    }

    // ── imports ─────────────────────────────────────────────────────────────

    fn imports(&mut self, m: &ast::Module, name: &str) {
        // The prelude (§6 rule 13): every module outside `std` imports what
        // `std.prelude` exports, each by name, with no qualifier. Its own
        // imports come after, so a name it imports is that.
        if self.package_of(name) != "std" && self.load_stdlib(PRELUDE) {
            self.cur = name.to_string();
            self.add_import(name, PRELUDE);
            let p = &self.modules[PRELUDE];
            let ts: Vec<String> = p.exported_types.iter().cloned().collect();
            let vs: Vec<String> = p.exported_values.iter().cloned().collect();
            let syms: Vec<(String, bool, Sym)> = ts
                .into_iter()
                .map(|n| (n, true))
                .chain(vs.into_iter().map(|n| (n, false)))
                .filter_map(|(n, ty_ns)| {
                    let s = self.sees(name, PRELUDE, &n, ty_ns).then(|| self.modules[PRELUDE].sym(&n, ty_ns)).flatten()?;
                    Some((n, ty_ns, s))
                })
                .collect();
            let me = self.modules.get_mut(name).unwrap();
            for (n, ty_ns, s) in syms {
                if ty_ns {
                    me.import_types.insert(n, s);
                } else {
                    me.import_values.insert(n, s);
                }
            }
        }
        // A template's calls are of `std.string`'s classes (#132), which
        // it may use without importing them.
        if m.templates && name != "std.string" {
            self.load_stdlib("std.string");
            self.cur = name.to_string();
        }
        let unread = &mut self.modules.get_mut(name).unwrap().unread;
        unread.names.extend(m.imports.unread.names.iter().cloned());
        unread.qualifiers.extend(m.imports.unread.names.iter().cloned());
        unread.any_name |= m.imports.unread.any_name;
        unread.any_qualifier |= m.imports.unread.any_qualifier;
        for imp in &m.imports {
            let path = imp.path.dotted();
            self.cur = name.to_string();
            let from_std = path.starts_with("std.");
            let here = self.package_of(name);
            let (dep, allowed, key) = self.import_source(name, &path);
            if let Some(d) = &dep {
                if !allowed {
                    let who = if here == "." { text!("this program") } else { text!("package `{}`", module_named(&here)) };
                    let shown = module_named(d);
                    let mut diag = Diagnostic::error("E0227", text!("`{shown}` is not a dependency of {who}"), imp.path.span)
                        .with_label(text!("{who} doesn't list `{shown}` in its `dependencies`"));
                    diag = if *d == here {
                        let rel = &path[d.len() + 1..];
                        diag.with_help(text!("a package imports its own modules by their path in it: `import {}`", module_named(rel)))
                    } else {
                        diag.with_help(text!("add `{shown}` to `dependencies` in checkers.json"))
                    };
                    self.err(diag);
                    self.import_failed(name, imp);
                    continue;
                }
            }
            let found = self.load_import(name, &path, &key, dep.as_deref());
            self.cur = name.to_string();
            let path = key;
            if found {
                self.index_module(imp.path.span, &path);
                self.add_import(name, &path);
            }
            if !found {
                let d = if from_std {
                    let all: Vec<String> = super::stdlib::modules_for(&here);
                    let d = Diagnostic::error("E0220", text!("unknown module `{}`", module_named(&path)), imp.path.span).with_label(text!("no such standard library module"));
                    // One whose name ends with its last part (`std.list` is
                    // `std.collection.list`); else every module.
                    let last = path.rsplit('.').next().unwrap_or_default();
                    match all.iter().find(|m| m.ends_with(&format!(".{last}")) && **m != path) {
                        Some(m) => d.with_help(text!("did you mean `import {}`?", module_named(m))),
                        None => d.with_help(text!("the standard library modules are: {}", all.iter().map(|m| module_named(m)).collect::<Vec<_>>().joined(", "))),
                    }
                } else {
                    let written = imp.path.dotted();
                    let (pkg, rel) = match &dep {
                        Some(d) => (d.clone(), written[d.len() + 1..].to_string()),
                        None => (here.clone(), written.clone()),
                    };
                    let file = verbatim(format!("{}.ck", rel.replace('.', "/")));
                    let label = if pkg == "." {
                        text!("no file `{file}` beside this program")
                    } else {
                        text!("no file `{file}` in package `{}`", module_named(&pkg))
                    };
                    let d = Diagnostic::error("E0220", text!("unknown module `{}`", module_named(&written)), imp.path.span).with_label(label);
                    // The standard library's module of that name, or ending
                    // with it (`list` is `std.collection.list`).
                    let found = if super::stdlib::source(&format!("std.{written}")).is_some() {
                        Some(format!("std.{written}"))
                    } else {
                        super::stdlib::modules().into_iter().find(|m| m.ends_with(&format!(".{written}")))
                    };
                    match found {
                        Some(m) => d.with_help(text!("the standard library's modules are under `std`: `import {}`", module_named(&m))),
                        None => d,
                    }
                };
                self.err(d);
                self.import_failed(name, imp);
                continue;
            }
            if self.loading.contains(&path) && path != name {
                self.err(Diagnostic::error("E0222", text!("module `{}` imports itself (import cycle)", module_named(&path)), imp.path.span));
                self.import_failed(name, imp);
                continue;
            }
            // Its syntax errors are reported, and nothing of it is read.
            if self.modules[&path].broken {
                self.import_failed(name, imp);
                continue;
            }
            // A module that gives this one nothing (§6 rule 11).
            let theirs = self.package_of(&path);
            let same_package = theirs == here;
            let mi = &self.modules[&path];
            if path != name && !mi.gives(same_package) {
                let has_internal = !(mi.internal_types.is_empty() && mi.internal_values.is_empty());
                let mut d = Diagnostic::error("E0297", text!("module `{}` exports nothing", module_named(&path)), imp.path.span)
                    .with_label(text!("nothing here this module can use"));
                if same_package {
                    d = d.with_help(text!("mark what this module uses from `{}` `internal` there", module_named(&path)));
                } else if has_internal {
                    d = d.with_note(text!("`{}` is internal to `{}`", module_named(&path), module_named(&theirs)));
                }
                self.err(d);
                self.import_failed(name, imp);
                continue;
            }
            // Referred to by its last component, unless renamed (#613);
            // not at all with a list (§6 rule 15).
            if let Some(qual) = imp.qualifier().map(|q| q.name.clone()) {
                let taken = self.modules[name].qualifiers.get(&qual).filter(|p| **p != path).cloned();
                if let Some(other) = taken {
                    self.err(
                        Diagnostic::error("E0226", text!("two imports are both called `{}`", module_named(&qual)), imp.path.span)
                            .with_label(text!("`{}` already names `{}`", module_named(&qual), module_named(&other)))
                            .with_help(text!("rename one: `import {} as {}`, with a name of your choice", module_named(&path), module_named(&format!("{qual}_2")))),
                    );
                    continue;
                }
                self.modules.get_mut(name).unwrap().qualifiers.insert(qual, path.clone());
            }
            // A re-export without a list passes on everything the module
            // exports (§6 rule 12), as `import m` gives all of it through
            // its qualifier; it brings no name in unqualified.
            if let (Some((how, _)), None) = (imp.reexport, &imp.items) {
                let vis = if how == Reexport::Export { Vis::Public } else { Vis::Package };
                let src = &self.modules[&path];
                let mut all: Vec<(String, bool, Sym)> = src
                    .exported_types
                    .iter()
                    .filter_map(|n| Some((n.clone(), true, src.sym(n, true)?)))
                    .chain(src.exported_values.iter().filter_map(|n| Some((n.clone(), false, src.sym(n, false)?))))
                    .collect();
                all.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
                for (n, ty_ns, s) in all {
                    if self.reexport(name, &n, ty_ns, s, vis, imp.path.span, imp) {
                        self.name_given(name, &path, &n, &n, ty_ns, None);
                    }
                }
            }
            if imp.unfinished {
                self.modules.get_mut(name).unwrap().unread.modules.push(path.clone());
            }
            if let Some(items) = &imp.items {
                let names = items.iter().map(|i| ListedName { name: i.name.name.clone(), at: i.name.span, local: i.local().name.clone() }).collect();
                self.modules.get_mut(name).unwrap().listed.push(Listed { module: path.clone(), path: imp.path.dotted(), names });
                for item in items {
                    // Exactly the name written (§6 rule 15), with the name
                    // it is given here: a type and a value of that name
                    // (a record and its constructor) are one name.
                    let (it, local) = (&item.name, item.local());
                    let src = &self.modules[&path];
                    let t = self.sees(name, &path, &it.name, true).then(|| src.sym(&it.name, true)).flatten();
                    let v = self.sees(name, &path, &it.name, false).then(|| src.sym(&it.name, false)).flatten();
                    if t.is_none() && v.is_none() {
                        let mut d = Diagnostic::error(
                            "E0221",
                            text!("module `{}` has no export named `{}`", module_named(&path), verbatim(&it.name)),
                            it.span,
                        );
                        if self.declares_privately(&path, &it.name) {
                            d = self.private_help(d, name, &path, &it.name);
                        } else if let Some(h) = self.inside_help(name, &path, &it.name, None) {
                            d = d.with_help(h);
                        }
                        self.err(d);
                        self.modules.get_mut(name).unwrap().unread.names.insert(local.name.clone());
                        continue;
                    }
                    if let Some(s) = t.or(v) {
                        self.index_import(it.span, s);
                        if let Some(a) = &item.alias {
                            self.index_import(a.span, s);
                        }
                    }
                    let names = t.map(|s| (true, s)).into_iter().chain(v.map(|s| (false, s)));
                    let mut reported = false;
                    for (ty_ns, s) in names {
                        let n = local.name.clone();
                        // Two imports of one name for different
                        // declarations (§6 rule 14): the name stays the
                        // first's. Two re-exports are E0299, below.
                        let me = &self.modules[name];
                        let key = (n.clone(), ty_ns);
                        if let Some(&first_at) = me.imported_at.get(&key) {
                            let imports = if ty_ns { &me.import_types } else { &me.import_values };
                            let first = imports.get(&n).copied().unwrap_or(s);
                            let reexported = if ty_ns { &me.reexported_types } else { &me.reexported_values };
                            let both_reexported = imp.reexport.is_some() && reexported.get(&n) == Some(&first);
                            if first != s && !both_reexported {
                                if !reported {
                                    reported = true;
                                    self.import_clash(first, first_at, s, local.span, &imp.path.dotted(), item);
                                }
                                continue;
                            }
                        }
                        self.modules.get_mut(name).unwrap().imported_at.entry(key).or_insert(local.span);
                        // A re-export that clashes with another (E0299)
                        // leaves the name to the first.
                        if let Some((how, _)) = imp.reexport {
                            let vis = if how == Reexport::Export { Vis::Public } else { Vis::Package };
                            if !self.reexport(name, &n, ty_ns, s, vis, local.span, imp) {
                                continue;
                            }
                        }
                        self.name_given(name, &path, &it.name, &n, ty_ns, item.alias.as_ref().map(|a| a.span));
                        let me = self.modules.get_mut(name).unwrap();
                        if ty_ns {
                            me.import_types.insert(n, s);
                        } else {
                            me.import_values.insert(n, s);
                        }
                    }
                }
            }
        }
        self.check_reexported(name);
    }

    /// Module `name` has the name `n` (a type's when `ty_ns`) for what
    /// `from` calls `theirs`: written at `alias` in `name`'s own import
    /// (`theirs as n`), or as `from` calls it. Where the name comes from,
    /// if not the declaration's own (`ModuleInfo::alias_at`).
    fn name_given(&mut self, name: &str, from: &str, theirs: &str, n: &str, ty_ns: bool, alias: Option<Span>) {
        let at = match alias {
            Some(_) if theirs == n => None,
            Some(at) => Some((name.to_string(), at)),
            None => None,
        }
        .or_else(|| (theirs == n).then(|| self.modules[from].renamed_at(theirs, ty_ns).cloned()).flatten());
        if let Some(at) = at {
            self.modules.get_mut(name).unwrap().alias_at.entry((n.to_string(), ty_ns)).or_insert(at);
        }
    }

    /// Two imports bring in one name for different declarations, `first`
    /// written at `first_at` and `second` at `at`, `item` of an import of
    /// `path` (§6 rule 14).
    fn import_clash(&mut self, first: Sym, first_at: Span, second: Sym, at: Span, path: &str, item: &ast::ImportItem) {
        let local = &item.local().name;
        let other = |n: &str| local_named(n);
        let d = Diagnostic::error("E0228", text!("two imported declarations are both called `{}`", other(local)), at)
            .with_label(text!("`{}` is imported here too", self.named_sym(second)))
            .with_secondary(first_at, text!("`{}` is imported here", self.named_sym(first)))
            .with_help(text!(
                "give one of them another name: `import {} ({} as {})`, with a name of your choice",
                module_named(path),
                other(&item.name.name),
                other(&another_name(local))
            ));
        self.err(d);
    }

    /// Module `module` re-exports `sym` as `name` (a type when `ty_ns`) to
    /// those `vis` says, written at `at` (§6 rule 12). Two different
    /// declarations re-exported by one name are E0299: then `false`, and
    /// the name stays the first's. `imp`: the import that does it.
    #[allow(clippy::too_many_arguments)]
    fn reexport(&mut self, module: &str, name: &str, ty_ns: bool, sym: Sym, vis: Vis, at: Span, imp: &ast::Import) -> bool {
        let me = &self.modules[module];
        if let Some(first) = me.sym(name, ty_ns).filter(|_| me.reexports(name, ty_ns)) {
            if first != sym {
                let first_at = me.reexported_at.get(&(name.to_string(), ty_ns)).copied();
                let mut d = Diagnostic::error("E0299", text!("two re-exports are both called `{}`", local_named(name)), at)
                    .with_label(text!("`{}` is re-exported here too", self.named_sym(sym)));
                if let Some(f) = first_at {
                    d = d.with_secondary(f, text!("`{}` is re-exported here", self.named_sym(first)));
                }
                // Its name in the module imported, where it is listed.
                let theirs = imp.items.iter().flatten().find(|i| i.local().name == name).map_or(name, |i| i.name.name.as_str());
                let (kw, path) = (if vis == Vis::Public { Kw::Export } else { Kw::Internal }, module_named(&imp.path.dotted()));
                let (theirs, other) = (local_named(theirs), local_named(&another_name(name)));
                let list = if imp.items.is_some() { Text::new() } else { text!(", listing the other names it re-exports too") };
                self.err(d.with_help(text!("give one of them another name: `{kw} import {path} ({theirs} as {other})`, with a name of your choice{list}")));
                return false;
            }
        }
        let me = self.modules.get_mut(module).unwrap();
        let (map, exported, internal) = if ty_ns {
            (&mut me.reexported_types, &mut me.exported_types, &mut me.internal_types)
        } else {
            (&mut me.reexported_values, &mut me.exported_values, &mut me.internal_values)
        };
        let new = map.insert(name.to_string(), sym).is_none();
        match vis {
            Vis::Public => {
                internal.remove(name);
                exported.insert(name.to_string());
            }
            _ if exported.contains(name) => {}
            _ => {
                internal.insert(name.to_string());
            }
        }
        if new {
            me.reexported_at.insert((name.to_string(), ty_ns), at);
            self.reexporters.entry(sym).or_default().push(module.to_string());
        }
        true
    }

    /// Where module `name`'s import of `path` comes from (#613): the first
    /// component says whether `std`, a dependency (#608), or else this
    /// package's own files. The dependency, if one; whether `name` may
    /// import from it; and the module's name in this build.
    fn import_source(&self, name: &str, path: &str) -> (Option<String>, bool, String) {
        let from_std = path.starts_with("std.");
        let here = self.package_of(name);
        let first = path.split('.').next().unwrap_or("").to_string();
        let pkgs = super::stdlib::packages();
        let dep = (!from_std && path.contains('.') && pkgs.dirs.contains_key(&first)).then(|| first.clone());
        let allowed = dep.as_ref().is_none_or(|d| here != "std" && pkgs.uses.get(&here).is_some_and(|u| u.contains(d)));
        let key = match (&dep, here.as_str()) {
            (Some(_), _) => path.to_string(),
            (None, _) if from_std => path.to_string(),
            (None, ".") | (None, "std") => path.to_string(),
            (None, p) => format!("{p}.{path}"),
        };
        (dep, allowed, key)
    }

    /// Load the module `name` imports as `path`, known as `key` in this
    /// build (`import_source`): whether it is found.
    fn load_import(&mut self, name: &str, path: &str, key: &str, dep: Option<&str>) -> bool {
        let here = self.package_of(name);
        self.modules.contains_key(key)
            || match (dep, here.as_str()) {
                _ if path.starts_with("std.") => self.load_stdlib(path),
                (Some(d), _) => self.load_package(d, &path[d.len() + 1..]),
                (None, ".") => self.load_user(path, crate::source::Span::default()),
                (None, "std") => false,
                (None, p) => {
                    let p = p.to_string();
                    self.load_package(&p, path)
                }
            }
    }

    /// Load, in the order its checking would (`imports`), every module the
    /// module `m`, named `name`, imports, and everything they import: the
    /// state its checking starts from once its imports are loaded, which the
    /// next build can reuse (`kept`). In steps: the prelude (and
    /// `std.string`, for a module with templates), then each import in turn;
    /// those before step `from` are taken already. `at` is given the state
    /// and the number of steps taken where a later build may start from it:
    /// before a step that may load a module that isn't the standard
    /// library's (one that can change while the standard library doesn't),
    /// and after the last; each time some module was loaded since, every one
    /// so far found. Whether every one was found, and loaded without the
    /// module itself (a cycle through it loads it as one of its imports'
    /// imports: `None`, and the state is not that of its checking).
    pub fn preload(&mut self, name: &str, m: &ast::Module, from: usize, at: &mut dyn FnMut(&Elab, usize)) -> Option<bool> {
        let mut found = true;
        let mut given = self.modules.len();
        for step in from..=m.imports.len() {
            self.loading.push(name.to_string());
            let saved = std::mem::take(&mut self.cur);
            if step == 0 {
                if self.package_of(name) != "std" {
                    found &= self.load_stdlib(PRELUDE);
                }
                if m.templates && name != "std.string" {
                    self.load_stdlib("std.string");
                }
            } else {
                let path = m.imports[step - 1].path.dotted();
                let (dep, allowed, key) = self.import_source(name, &path);
                found &= allowed && self.load_import(name, &path, &key, dep.as_deref());
            }
            self.cur = saved;
            self.loading.pop();
            let touched = self.sources.contains_key(name) || self.modules.contains_key(name) || self.module_deps.values().any(|ds| ds.iter().any(|d| d == name));
            if touched {
                return None;
            }
            // A state after a module not found isn't kept: the file may
            // be made.
            let before_own = m.imports.get(step).is_none_or(|next| !next.path.dotted().starts_with("std."));
            if found && before_own && self.modules.len() > given {
                given = self.modules.len();
                at(self, step + 1);
            }
        }
        Some(found)
    }

    /// Note what `imp`, an import of module `module` that failed, would
    /// have brought, so that its uses aren't reported again.
    fn import_failed(&mut self, module: &str, imp: &ast::Import) {
        let unread = &mut self.modules.get_mut(module).unwrap().unread;
        // With a list too: a use of the module's name it doesn't bring is
        // of the module that failed.
        if let Some(q) = imp.alias.as_ref().or(imp.path.parts.last()) {
            unread.qualifiers.insert(q.name.clone());
        }
        unread.names.extend(imp.items.iter().flatten().map(|i| i.local().name.clone()));
        unread.any_name |= imp.unfinished;
    }

    /// Whether an import of module `module` with an error may have brought
    /// `name`, which means nothing there.
    pub fn may_be_imported(&self, module: &str, name: &str) -> bool {
        self.modules.get(module).is_some_and(|m| {
            m.unread.any_name
                || m.unread.names.contains(name)
                || m.unread.modules.iter().any(|from| [true, false].into_iter().any(|ty_ns| self.sees(module, from, name, ty_ns)))
        })
    }

    /// Whether an import of module `module` with an error may have brought
    /// `q`, which names no module there, as a qualifier.
    pub fn may_be_qualifier(&self, module: &str, q: &str) -> bool {
        self.modules.get(module).is_some_and(|m| m.unread.any_qualifier || m.unread.qualifiers.contains(q))
    }

    /// Whether `name`, which means nothing here, is one an import with an
    /// error may have brought: the declaration using it has that error.
    pub(super) fn unread_name(&mut self, name: &str) -> bool {
        let unread = self.may_be_imported(&self.cur, name);
        if unread {
            self.note_error();
        }
        unread
    }

    /// The package module `m` belongs to: a dependency's name, `std`, or
    /// `.` for the program's own (#608).
    pub fn package_of(&self, m: &str) -> String {
        if m.starts_with("std.") {
            return "std".to_string();
        }
        self.module_pkg.get(m).cloned().unwrap_or_else(|| ".".to_string())
    }

    /// Can the module being checked change module `m`: is `m` in its
    /// package? Advice to change a declaration is given only where it can
    /// (SPEC §6 rule 7).
    pub fn can_change(&self, m: &str) -> bool {
        self.package_of(m) == self.package_of(&self.cur)
    }

    // ── name resolution ─────────────────────────────────────────────────────

    pub fn resolve(&self, name: &str, type_pos: bool) -> Option<Sym> {
        if name.starts_with('$') {
            if let Some(s) = self.generated_sym(name, type_pos).or_else(|| self.template_sym(name)) {
                return Some(s);
            }
        }
        let m = self.module();
        let firsts = if type_pos { [&m.types, &m.import_types] } else { [&m.values, &m.import_values] };
        let seconds = if type_pos { [&m.values, &m.import_values] } else { [&m.types, &m.import_types] };
        for map in firsts.into_iter().chain(seconds) {
            if let Some(s) = map.get(name) {
                return Some(*s);
            }
        }
        if name == "Type" {
            return Some(Sym::Univ);
        }
        None
    }

    /// What the name `e` means where it is written, in a type when
    /// `type_pos` (§6 rule 15): `x` or `T`; `m.x` or `m.T`, through an
    /// import's qualifier; or, through any of those, a class's function or
    /// lemma (`C.f`) or an enum's constructor (`Shape.Circle`). What asks
    /// which declaration an expression names asks here, so that every form
    /// of a name means the same. In an expression (`cx`) a local hides a
    /// declaration or a qualifier of its name: then, and where `e` is no
    /// such name, `None`.
    pub fn named(&self, e: &Expr, cx: Option<&Cx>, type_pos: bool) -> Option<Sym> {
        let global = |n: &str| cx.is_none_or(|cx| cx.lookup(n).is_none());
        match &e.kind {
            // In a default an instance takes: the function it stands for.
            ExprKind::Var(n) if n.starts_with(DEFAULT_REF) => self.named(&self.default_ref(n)?, cx, type_pos),
            ExprKind::Con(n) => self.resolve(n, type_pos),
            ExprKind::Var(n) if global(n) => self.resolve(n, type_pos),
            ExprKind::Field(q, n) => match &q.kind {
                ExprKind::Var(q) if global(q) => self.resolve_qualified(&self.qualifier(q)?, &n.name, type_pos),
                ExprKind::Var(_) => None,
                _ => match self.named(q, cx, true)? {
                    Sym::Ty(t) => match self.class_defs.get(&t) {
                        Some(c) => self.class_member(c, &n.name),
                        None => self.constructor(t, &n.name).filter(|_| self.sealed_from(t).is_none()).map(Sym::Con),
                    },
                    _ => None,
                },
            },
            _ => None,
        }
    }

    pub fn qualifier(&self, q: &str) -> Option<String> {
        self.module().qualifiers.get(q).cloned()
    }

    /// A module this one imports that declares `name` without exporting
    /// it, for a `help:` on an unknown or unexported name.
    pub fn private_in_imports(&self, name: &str) -> Option<String> {
        let m = self.module();
        let mut imported: Vec<&String> = m.qualifiers.values().chain(m.listed.iter().map(|l| &l.module)).collect();
        imported.sort();
        imported.dedup();
        imported.into_iter().find(|m| self.declares_privately(m, name)).cloned()
    }

    /// A `help:` for `name`, a function of a class in scope that isn't in
    /// scope bare (§9.8): the shortest spelling that names it here, `C.f`,
    /// `q.f` or `q.C.f` (the first shortest in order of the text where
    /// several classes have it), with its class as the module names it.
    pub fn class_fn_help(&self, name: &str) -> Option<Text> {
        let m = self.module();
        // Each class in scope, with the spellings that name it here.
        let mut classes: BTreeMap<TyId, Vec<String>> = BTreeMap::new();
        for (c, s) in m.types.iter().chain(&m.import_types) {
            if let Sym::Ty(t) = s {
                classes.entry(*t).or_default().push(c.clone());
            }
        }
        for (q, module) in &m.qualifiers {
            let Some(mi) = self.modules.get(module) else { continue };
            for c in mi.types.keys().chain(mi.reexported_types.keys()).filter(|c| self.sees(&self.cur, module, c, true)) {
                if let Some(Sym::Ty(t)) = mi.sym(c, true) {
                    classes.entry(t).or_default().push(format!("{q}.{c}"));
                }
            }
        }
        let shortest = |xs: Vec<String>| xs.into_iter().min_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
        let mut best: Option<(String, Text)> = None;
        for (t, spellings) in classes {
            let Some(c) = self.class_defs.get(&t) else { continue };
            if !c.members.iter().any(|mb| matches!(mb, ast::ClassMember::Fn { name: f, .. } if f.name == name)) {
                continue;
            }
            // `q.f` through a qualifier of the class's module, which
            // exports its functions as it exports the class.
            let through_module = m
                .qualifiers
                .iter()
                .filter(|(_, module)| **module == c.module && self.sees(&self.cur, module, name, false))
                .map(|(q, _)| format!("{q}.{name}"));
            let Some(f) = shortest(spellings.iter().map(|s| format!("{s}.{name}")).chain(through_module).collect()) else { continue };
            if best.as_ref().is_none_or(|(b, _)| (f.len(), &f) < (b.len(), b)) {
                best = Some((f, crate::core::mark(Marked::Ty(t), &shortest(spellings).unwrap_or_default())));
            }
        }
        let (f, class) = best?;
        Some(text!("`{}` is a function of the class `{class}`: write `{}`", verbatim(name), self.mark_written(&self.cur, &f, false, &[])))
    }

    /// A `help:` for `name`, not in scope in the module being checked,
    /// where an import of it gives what `name` is another way (§6 rule 15):
    /// by the name after `as`, through its type if it is a constructor, or
    /// by listing it too.
    pub fn listed_help(&self, name: &str) -> Option<Text> {
        let m = self.module();
        // Listed, under another name.
        if let Some(n) = m.listed.iter().flat_map(|l| &l.names).find(|n| n.name == name && n.local != name) {
            return Some(text!("it is imported here as `{l}`: write `{l}`", l = local_named(&n.local)));
        }
        // A constructor of a type in scope.
        let mut types: Vec<(&String, TyId)> = m
            .types
            .iter()
            .chain(&m.import_types)
            .filter_map(|(n, s)| if let Sym::Ty(t) = s { Some((n, *t)) } else { None })
            .filter(|(n, t)| self.constructor(*t, name).is_some() && self.sealed_from(*t).is_none() && self.resolve(n, true) == Some(Sym::Ty(*t)))
            .collect();
        types.sort_by_key(|(n, _)| (n.len(), *n));
        if let Some((n, t)) = types.first() {
            let con = Sym::Con(self.constructor(*t, name)?);
            // The import listing its type, of a module that gives the
            // constructor by its own name too.
            let gives = |l: &&Listed| {
                l.names.iter().any(|x| x.local == **n) && self.resolve_qualified(&l.module, name, false) == Some(con)
            };
            let list = match m.listed.iter().find(gives) {
                Some(l) => text!(", or list it too: `import {} ({}, {})`", module_named(&l.path), self.item_written(l, n), local_named(name)),
                None => Text::new(),
            };
            return Some(text!("`{0}` is a constructor of `{1}`: write `{1}.{0}`{list}", local_named(name), local_named(n)));
        }
        None
    }

    /// The name `local` as the list `l` writes it: `x`, or `x as y`.
    fn item_written(&self, l: &Listed, local: &str) -> Text {
        match l.names.iter().find(|x| x.local == local) {
            Some(x) if x.name != x.local => text!("{} as {}", local_named(&x.name), local_named(&x.local)),
            _ => local_named(local),
        }
    }

    /// A `help:` for `q.name` where `q` isn't in scope, but is the last
    /// part of a module imported with a list, which brings no qualifier
    /// (§6 rule 15). `name` is `None` for `q` alone.
    pub fn list_qualifier_help(&self, q: &str, name: Option<&str>) -> Option<Text> {
        let m = self.module();
        let l = m.listed.iter().find(|l| l.path.rsplit('.').next() == Some(q))?;
        let brings = text!("an import with a list brings only the names in it, not the module `{}`", module_named(q));
        let listed = m.listed.iter().filter(|x| x.module == l.module).flat_map(|x| &x.names).find(|n| Some(n.name.as_str()) == name);
        Some(match listed {
            Some(n) => text!("{brings}: write `{}`, or add `import {}`", local_named(&n.local), module_named(&l.path)),
            None => text!("{brings}: add `import {}`", module_named(&l.path)),
        })
    }

    /// A `help:` for `name`, which `module` doesn't give `from`, where
    /// `module` gives another module's declaration of that name by another
    /// name, or gives a type with a constructor of that name (§6 rule 12):
    /// what to write. `module`'s qualifier here is `q`, if it has one.
    pub fn inside_help(&self, from: &str, module: &str, name: &str, q: Option<&str>) -> Option<Text> {
        let mi = self.modules.get(module)?;
        let home = module_named(module);
        let mut types: Vec<(&String, TyId)> = mi
            .types
            .iter()
            .chain(&mi.reexported_types)
            .filter(|(n, _)| self.sees(from, module, n, true))
            .filter_map(|(n, s)| if let Sym::Ty(t) = s { Some((n, *t)) } else { None })
            .filter(|(_, t)| self.constructor(*t, name).is_some() && self.sealed_from(*t).is_none())
            .collect();
        types.sort_by_key(|(n, _)| (n.len(), *n));
        let declared = |s: &Sym| match s {
            Sym::Def(d) => &*self.g.defs[d.0 as usize].name == name,
            Sym::Ty(t) => &*self.g.tys[t.0 as usize].name == name,
            Sym::Con(c) => &*self.g.cons[c.0 as usize].name == name,
            _ => false,
        };
        let mut renamed: Vec<&String> = [(&mi.reexported_types, true), (&mi.reexported_values, false)]
            .into_iter()
            .flat_map(|(names, ty_ns)| names.iter().map(move |(n, s)| (n, s, ty_ns)))
            .filter(|(n, s, ty_ns)| declared(s) && self.sees(from, module, n, *ty_ns))
            .map(|(n, _, _)| n)
            .collect();
        renamed.sort_by_key(|n| (n.len(), *n));
        if let Some(n) = renamed.first() {
            let (declared, n) = (local_named(name), local_named(n));
            return Some(match q {
                Some(q) => text!("`{home}` re-exports `{declared}` as `{n}`: write `{}.{n}`", local_named(q)),
                None => text!("`{home}` re-exports `{declared}` as `{n}`: import `{n}`"),
            });
        }
        let (n, _) = types.first()?;
        let (con, ty) = (local_named(name), local_named(n));
        Some(match q {
            Some(q) => text!("`{con}` is a constructor of `{ty}`: write `{}.{ty}.{con}`", local_named(q)),
            None => text!("`{con}` is a constructor of `{ty}`, which `{home}` gives without its constructors' names: import `{ty}` and write `{ty}.{con}`"),
        })
    }

    /// The constructors reached through the type `t` (`Shape.Circle`): an
    /// enum's. A record's is one name with its type, written alone (§6 rule
    /// 15).
    pub fn constructors_through(&self, t: TyId) -> &[ConId] {
        let ti = &self.g.tys[t.0 as usize];
        if ti.is_record { &[] } else { &ti.ctors }
    }

    /// The constructor `name` reached through `t`, if there is one.
    pub fn constructor(&self, t: TyId, name: &str) -> Option<ConId> {
        self.constructors_through(t).iter().copied().find(|c| *self.g.cons[c.0 as usize].name == *name)
    }

    /// `module` declares `name` and the module being checked doesn't see
    /// it: it isn't exported, nor `internal` to this package (§6 rule 10).
    pub fn declares_privately(&self, module: &str, name: &str) -> bool {
        self.modules.get(module).is_some_and(|m| {
            (m.values.contains_key(name) && !self.sees(&self.cur, module, name, false))
                || (m.types.contains_key(name) && !self.sees(&self.cur, module, name, true))
        })
    }

    /// Whether module `from` sees the type (`ty_ns`) or value `name` that
    /// `module` declares: exported, or `internal` and `from` in its
    /// package (§6 rule 10).
    pub fn sees(&self, from: &str, module: &str, name: &str, ty_ns: bool) -> bool {
        self.modules.get(module).is_some_and(|m| m.shows(name, ty_ns, self.package_of(from) == self.package_of(module)))
    }

    /// Explain on `d` that `module` declares `name` and module `from`
    /// doesn't see it. Within one package, a `help:` names the change to
    /// `module` that would allow the use: `internal`, which keeps it in
    /// the package (§6 rules 7, 10); another package's private names get a
    /// `note:` instead, since the fix isn't the user's to make (the
    /// standard library, a dependency).
    pub fn private_help(&self, d: Diagnostic, from: &str, module: &str, name: &str) -> Diagnostic {
        let same_package = self.package_of(from) == self.package_of(module);
        let mi = &self.modules[module];
        // A constructor has no visibility of its own: it is visible exactly
        // where its type is and its type isn't `abstract`.
        let ctor_tid = match mi.values.get(name) {
            Some(Sym::Con(c)) => Some(self.g.cons[c.0 as usize].ty),
            _ => None,
        };
        let ctor_ty = ctor_tid.map(|t| &self.g.tys[t.0 as usize]);
        let ty_seen = |t: &TyInfo| self.sees(from, module, &t.name, true);
        let abstract_ty = ctor_ty.filter(|t| t.is_abstract && ty_seen(t)).and(ctor_tid);
        // A constructor of a type `from` doesn't see, named apart from it
        // (a record's constructor shares its type's name).
        let private_ty = ctor_ty.filter(|t| !ty_seen(t) && *t.name != *name);
        // Named as `module` declares it: marked only where `from` has the
        // name too, to tell the two apart.
        let declared = |t: &TyInfo| match (ctor_tid, self.written_sym(from, &t.name, true)) {
            (Some(tid), Some(_)) => self.named_ty(tid),
            _ => verbatim(&t.name),
        };
        let (home, shown) = (module_named(module), verbatim(name));
        match (same_package, abstract_ty) {
            (true, Some(tid)) => {
                let keyword = if mi.is_internal(&self.g.tys[tid.0 as usize].name, true) { text!("internal") } else { text!("export") };
                d.with_help(text!(
                    "`{}` is `{keyword} abstract` in `{home}`, so its constructors are private; drop `abstract` there to use them here",
                    self.named_ty(tid)
                ))
            }
            (true, None) => match private_ty {
                Some(t) if t.is_abstract => d.with_help(text!(
                    "`{home}` keeps `{}` private; mark it `internal` without `abstract` there to use its constructor `{shown}` here",
                    declared(t)
                )),
                Some(t) => d.with_help(text!(
                    "`{home}` keeps `{}` private; mark it `internal` there to use its constructor `{shown}` here",
                    declared(t)
                )),
                None => d.with_help(text!("`{home}` keeps `{shown}` private; mark it `internal` there to use it here")),
            },
            (false, Some(tid)) => d.with_note(text!("`{}` is abstract: its values come only from `{home}`'s functions", self.named_ty(tid))),
            (false, None) => {
                // Internal to its package, itself or through its type.
                let internal = mi.is_internal(name, true) || mi.is_internal(name, false) || ctor_ty.is_some_and(|t| mi.is_internal(&t.name, true));
                if internal {
                    d.with_note(text!("`{shown}` is internal to `{}`", module_named(&self.package_of(module))))
                } else {
                    d.with_note(text!("`{shown}` is private to `{home}`"))
                }
            }
        }
    }

    pub fn resolve_qualified(&self, module: &str, name: &str, type_pos: bool) -> Option<Sym> {
        self.resolve_qualified_from(&self.cur, module, name, type_pos)
    }

    /// `module.name` as module `from` writes it: what `from` sees.
    pub fn resolve_qualified_from(&self, from: &str, module: &str, name: &str, type_pos: bool) -> Option<Sym> {
        let m = self.modules.get(module)?;
        let t = self.sees(from, module, name, true).then(|| m.sym(name, true)).flatten();
        let v = self.sees(from, module, name, false).then(|| m.sym(name, false)).flatten();
        if type_pos {
            t.or(v)
        } else {
            v.or(t)
        }
    }

    // ── registration ────────────────────────────────────────────────────────

    fn declare(&mut self, name: &Ident, ty_ns: bool, sym: Sym, vis: Vis) {
        let me = self.modules.get_mut(&self.cur).unwrap();
        // A name the module re-exports (§6 rule 12) is that declaration.
        let reexported = me.reexported_at.get(&(name.name.to_string(), ty_ns)).copied();
        let map = if ty_ns { &mut me.types } else { &mut me.values };
        if let Some(at) = reexported {
            let first = self.modules[&self.cur].sym(&name.name, ty_ns).unwrap_or(sym);
            let d = Diagnostic::error("E0350", text!("`{}` is defined twice in this module", self.named_sym(first)), name.span)
                .with_secondary(at, text!("`{}` is re-exported here", self.named_sym(first)));
            self.err(d);
            match sym {
                Sym::Def(d) => self.redefined.insert(crate::core::Marked::Def(d)),
                Sym::Ty(t) => self.redefined.insert(crate::core::Marked::Ty(t)),
                Sym::Con(c) => self.redefined.insert(crate::core::Marked::Con(c)),
                _ => false,
            };
            return;
        }
        if let Some(&first) = map.get(&name.name) {
            // Named as the first, which the name refers to.
            let at = self.decl_at.get(&match first {
                Sym::Def(d) => index::Target::Def(d),
                Sym::Ty(t) => index::Target::Ty(t),
                Sym::Con(c) => index::Target::Con(c),
                _ => index::Target::Univ,
            });
            let mut d = Diagnostic::error("E0350", text!("`{}` is defined twice in this module", self.named_sym(first)), name.span);
            if let Some((_, at)) = at {
                d = d.with_secondary(*at, text!("first defined here"));
            }
            self.err(d);
            match sym {
                Sym::Def(d) => self.redefined.insert(crate::core::Marked::Def(d)),
                Sym::Ty(t) => self.redefined.insert(crate::core::Marked::Ty(t)),
                Sym::Con(c) => self.redefined.insert(crate::core::Marked::Con(c)),
                _ => false,
            };
            return;
        }
        map.insert(name.name.clone(), sym);
        let me = self.modules.get_mut(&self.cur).unwrap();
        let set = match (vis, ty_ns) {
            (Vis::Private, _) => return,
            (Vis::Public, true) => &mut me.exported_types,
            (Vis::Public, false) => &mut me.exported_values,
            (Vis::Package, true) => &mut me.internal_types,
            (Vis::Package, false) => &mut me.internal_values,
        };
        set.insert(name.name.clone());
    }

    /// Index a declaration: its name, and its header as written (for hover):
    /// up to the line its body starts on.
    fn index_header(&mut self, t: index::Target, name: Span, d: &ast::Decl) {
        // A declaration made by desugaring, with no name of its own (#615).
        if name.start == name.end {
            return;
        }
        // The source borrowed, not copied: a copy for each declaration is the
        // module's text times its declarations (#926).
        let text: &str = self.sources.get(&self.cur).map(|f| &f.text[..]).unwrap_or_default();
        let start = d.span.start as usize;
        let body = match &d.kind {
            DeclKind::Fn { body, decreasing, .. } => Some(decreasing.as_ref().map(|e| e.span.start).unwrap_or(body.span.start)),
            DeclKind::Lemma { lets, ensures, .. } => Some(lets.first().map(|l| l.0.span.start).unwrap_or(ensures.span.start)),
            DeclKind::Enum { ctors, .. } => ctors.first().map(|c| c.span.start),
            // A class's clauses on its parameters are fields written in its
            // header (#1272).
            DeclKind::Record { fields, .. } => fields.iter().find(|f| !f.name.name.starts_with("$super#")).map(|f| f.span.start),
            _ => None,
        };
        // A body where the declaration ends isn't written: a header being
        // written, or a class's function.
        let body = body.filter(|&b| b < d.span.end);
        let end = match body {
            // Up to the start of the body's line, if it is on a later line.
            Some(b) => {
                let b = (b as usize).min(text.len());
                match text.get(start..b).and_then(|h| h.rfind('\n')) {
                    Some(k) => start + k,
                    None => b,
                }
            }
            None => (d.span.end as usize).min(text.len()),
        };
        // Without the comment lines between the header and the body (a
        // field's description, #617).
        let mut lines: Vec<&str> = text.get(start..end).unwrap_or("").lines().collect();
        while lines.len() > 1 && lines.last().is_some_and(|l| l.trim().is_empty() || l.trim_start().starts_with('#')) {
            lines.pop();
        }
        let header = lines.join("\n").trim_end().to_string();
        self.decl_sig.insert(t, header);
        self.index_decl(name, t);
    }

    pub(crate) fn new_def(&mut self, name: &str) -> DefId {
        self.g.defs.push(DefInfo {
            name: Rc::from(name),
            module: Rc::from(self.cur.as_str()),
            ty: Tm::Error,
            body: None,
            opaque: false,
            sealed: false,
            free: false,
            measure: None,
        });
        DefId(self.g.defs.len() as u32 - 1)
    }

    /// A new type: an `enum`'s or a `record`'s, its constructors to come.
    fn new_ty(&mut self, name: &Ident, params: &[ast::Param], is_record: bool, is_abstract: bool) -> TyId {
        self.g.tys.push(TyInfo {
            name: Rc::from(name.name.as_str()),
            module: Rc::from(self.cur.as_str()),
            params: Vec::new(),
            ctors: Vec::new(),
            is_record,
            is_abstract,
            positive: params.iter().map(|p| p.polarity == Some(ast::Polarity::Pos)).collect(),
            negative: params.iter().map(|p| p.polarity == Some(ast::Polarity::Neg)).collect(),
            fixed: vec![false; params.len()],
            dicts: 0,
            order: Vec::new(),
            plain: false,
        });
        TyId(self.g.tys.len() as u32 - 1)
    }

    /// Allocate ids for every declaration; returns one entry per decl.
    fn register(&mut self, m: &ast::Module) -> Vec<Option<Sym>> {
        let mut ids = Vec::new();
        for (k_decl, d) in m.decls.iter().enumerate() {
            let vis = Vis::of(d);
            let id = match &d.kind {
                // The prelude's `Type` is the universe itself (#620): its
                // declaration gives it a place and a description.
                DeclKind::Enum { name, ctors, .. }
                    if self.cur == "std.core" && name.name == "Type" && ctors.is_empty() && d.export == Export::Abstract =>
                {
                    self.declare(name, true, Sym::Univ, vis);
                    self.index_header(index::Target::Univ, name.span, d);
                    Some(Sym::Univ)
                }
                DeclKind::Enum { name, params, ctors, .. } => {
                    let abstract_ = d.export == Export::Abstract;
                    let tid = self.new_ty(name, params, false, abstract_);
                    self.declare(name, true, Sym::Ty(tid), vis);
                    self.index_header(index::Target::Ty(tid), name.span, d);
                    for (tag, c) in ctors.iter().enumerate() {
                        let cid = ConId(self.g.cons.len() as u32);
                        self.g.cons.push(ConInfo { name: Rc::from(c.name.name.as_str()), ty: tid, tag, fields: Vec::new() });
                        self.g.tys[tid.0 as usize].ctors.push(cid);
                        self.declare(&c.name, false, Sym::Con(cid), vis.unless(abstract_));
                        let text = format!("{}  (of `{}`)", self.src_text(c.span).trim(), name.name);
                        self.decl_sig.insert(index::Target::Con(cid), text);
                        self.index_decl(c.name.span, index::Target::Con(cid));
                        for (k, p) in c.params.iter().enumerate() {
                            self.index_decl(p.span, index::Target::Field(cid, k));
                        }
                    }
                    self.well_known(&name.name, tid);
                    Some(Sym::Ty(tid))
                }
                DeclKind::Record { name, params, .. } => {
                    let abstract_ = d.export == Export::Abstract;
                    let tid = self.new_ty(name, params, true, abstract_);
                    self.declare(name, true, Sym::Ty(tid), vis);
                    let cid = ConId(self.g.cons.len() as u32);
                    self.g.cons.push(ConInfo { name: Rc::from(name.name.as_str()), ty: tid, tag: 0, fields: Vec::new() });
                    self.g.tys[tid.0 as usize].ctors.push(cid);
                    // A class's dictionary is built only by instances (#615).
                    let is_class = matches!(self.decl_origin.get(k_decl), Some(super::classes::Origin::ClassRecord));
                    if !is_class {
                        self.declare(name, false, Sym::Con(cid), vis.unless(abstract_));
                    }
                    self.index_header(index::Target::Ty(tid), name.span, d);
                    {
                        let rec = name.name.clone();
                        self.decl_sig.insert(index::Target::Con(cid), self.decl_sig.get(&index::Target::Ty(tid)).cloned().unwrap_or_default());
                        self.decl_at.insert(index::Target::Con(cid), (self.cur.clone(), name.span));
                        if let DeclKind::Record { fields, .. } = &d.kind {
                            for f in fields {
                                let k = fields.iter().position(|g| g.name.name == f.name.name).unwrap_or(0);
                                let text = format!("{}  (field of `{rec}`)", self.src_text(f.span).trim());
                                self.decl_sig.insert(index::Target::Field(cid, k), text);
                                self.index_decl(f.name.span, index::Target::Field(cid, k));
                            }
                        }
                    }
                    self.well_known(&name.name, tid);
                    Some(Sym::Ty(tid))
                }
                DeclKind::Alias { name, .. } => {
                    let id = self.new_def(&name.name);
                    self.declare(name, true, Sym::Def(id), vis);
                    if self.cur == "std.collection.array" && name.name == "Bytes" {
                        self.g.well_known.bytes = Some(id);
                    }
                    if self.cur == "std.core" {
                        use checkers_rt::array::Layout;
                        let layout = match name.name.as_str() {
                            "Nat" => {
                                self.g.well_known.nat = Some(id);
                                None
                            }
                            "U8" => Some(Layout::U8),
                            "I8" => Some(Layout::I8),
                            "U16" => Some(Layout::U16),
                            "U32" | "Char" => Some(Layout::U32),
                            "I32" => Some(Layout::I32),
                            "U64" => Some(Layout::U64),
                            "I64" => Some(Layout::I64),
                            _ => None,
                        };
                        if let Some(l) = layout {
                            self.g.well_known.layouts.push((id, l as u8));
                        }
                    }
                    self.def_class.insert(id, "type");
                    self.index_header(index::Target::Def(id), name.span, d);
                    Some(Sym::Def(id))
                }
                // A test (§17) has no name in scope: tests are named apart
                // from everything else, and no code calls one.
                DeclKind::Fn { test: true, name, .. } => {
                    let id = self.new_def(&name.name);
                    let cur = self.cur.clone();
                    let twice = self.tests.iter().find(|(m, t, _)| *m == cur && *self.g.defs[t.0 as usize].name == *name.name).map(|(_, _, at)| *at);
                    if let Some(at) = twice {
                        self.err(
                            Diagnostic::error("E0350", text!("test `{}` is defined twice in this module", self.named_def(id)), name.span)
                                .with_secondary(at, text!("first defined here"))
                                .with_help(text!("give each test of a module a name of its own")),
                        );
                    }
                    self.tests.push((cur, id, name.span));
                    self.def_class.insert(id, "test");
                    self.index_header(index::Target::Def(id), name.span, d);
                    Some(Sym::Def(id))
                }
                DeclKind::Fn { name, .. } | DeclKind::Lemma { name, .. } | DeclKind::Const { name, .. } => {
                    let id = self.new_def(&name.name);
                    self.declare(name, false, Sym::Def(id), vis);
                    let class = match &d.kind {
                        DeclKind::Lemma { .. } => "lemma",
                        DeclKind::Const { .. } => "constant",
                        _ => "function",
                    };
                    self.def_class.insert(id, class);
                    self.index_header(index::Target::Def(id), name.span, d);
                    Some(Sym::Def(id))
                }
                DeclKind::Class { .. } | DeclKind::Instance { .. } => None,
            };
            self.note_twice(d, id);
            ids.push(id);
        }
        // The built-in length, which the `Seq` instances of the built-in
        // sequence types give as their `len`; private to their modules.
        if super::BUILTIN_LEN_MODULES.contains(&self.cur.as_str()) {
            let me = self.modules.get_mut(&self.cur).unwrap();
            me.values.insert(super::BUILTIN_LEN.into(), Sym::Len);
        }
        ids
    }

    fn well_known(&mut self, name: &str, tid: TyId) {
        let wk = &mut self.g.well_known;
        let ctors = self.g.tys[tid.0 as usize].ctors.clone();
        match (self.cur.as_str(), name) {
            ("std.core", "Bool") => {
                wk.bool_ty = Some(tid);
                wk.false_con = ctors.first().copied();
                wk.true_con = ctors.get(1).copied();
            }
            ("std.core", "Int") => wk.int = Some(tid),
            ("std.core", "Unit") => {
                wk.unit = Some(tid);
                wk.unit_con = ctors.first().copied();
            }
            ("std.core", "Pair") => {
                wk.pair = Some(tid);
                wk.pair_con = ctors.first().copied();
            }
            ("std.string", "String") => wk.string = Some(tid),
            ("std.collection.array", "Array") => wk.array = Some(tid),
            ("std.core", "Size") => wk.size = Some(tid),
            ("std.collection.list", "List") => {
                wk.list = Some(tid);
                wk.nil = ctors.first().copied();
                wk.cons = ctors.get(1).copied();
            }
            ("std.core", "Option") => {
                wk.option = Some(tid);
                wk.none = ctors.first().copied();
                wk.some = ctors.get(1).copied();
            }
            ("std.core", "Result") => {
                wk.result = Some(tid);
                wk.ok = ctors.first().copied();
                wk.err = ctors.get(1).copied();
            }
            ("std.future", "Future") => wk.future = Some(tid),
            ("std.cown", "Cown") => wk.cown = Some(tid),
            ("std.cown", "Sched") => wk.sched = Some(tid),
            ("std.io", "Io") => wk.io = Some(tid),
            ("std.io", "IoOnce") => wk.io_once = Some(tid),
            _ => return,
        }
        // The compiler uses it: it is no unused code (W020), private or not.
        let at = Span { start: super::SYNTHETIC, end: super::SYNTHETIC };
        self.reference(at, super::index::Target::Ty(tid), super::unused::RefKind::Use);
    }

    /// `main` is `fn main args sys -> code : args~List Bytes, sys~System,
    /// code~Io ExitCode` (#517, §8.2): what isn't written is that, what is
    /// must agree (E0366).
    fn check_main(&mut self, sig: &Sig, at: Span) {
        let params: Vec<(Name, Val)> =
            (sig.n_implicit..sig.binders.len()).filter(|k| !sig.inner.contains(k)).map(|k| (sig.binders[k].0.clone(), self.eval(&sig.cx, &sig.binders[k].3))).collect();
        let res = self.eval(&sig.cx, &sig.result);
        let mut wrong = self.main_mismatches(&sig.cx, &params, &sig.result_name, &res);
        if wrong.is_empty() {
            for p in sig.preds.iter().filter(|p| !p.is_post && p.alias.is_none()) {
                wrong.push(text!("`{}` is a precondition, which the runtime can't prove", p.text));
            }
        }
        self.report_main(wrong, at, None);
    }

    /// An exported `let main` (#668): its value's type must be #517's. The
    /// result is the value as a function of the two parameters the runtime
    /// passes, whatever computes it.
    fn check_main_const(&mut self, value: Tm, ty: &Val, at: Span) -> Tm {
        let mut cx = Cx::default();
        let mut params: Vec<(Name, Val)> = Vec::new();
        let mut mults = Vec::new();
        let mut cur = ty.clone();
        match self.force(ty) {
            Val::Error => return value,
            Val::Pi(..) => {}
            _ => {
                let shown = self.show_written(&cx, ty);
                let main = self.mark_written(&self.cur.clone(), "main", false, &[]);
                let l = |x: &str| crate::core::mark(crate::core::Marked::Local, x);
                let help = text!("declare it with `fn {main} {} {} -> {}`", l("args"), l("sys"), l("code"));
                self.report_main(vec![text!("`{main}` is `{shown}`, not a function")], at, Some(help));
                return value;
            }
        }
        while let Val::Pi(x, m, _, dom, c, _) = self.force(&cur) {
            let l = cx.lvl();
            cx.bind(&x, (*dom).clone(), m);
            params.push((x, (*dom).clone()));
            mults.push(m);
            cur = apply_closure(&self.g, &c, Val::var(l));
        }
        let mut wrong = self.main_mismatches(&cx, &params, "code", &cur);
        if wrong.is_empty() {
            for ((x, _), m) in params.iter().zip(&mults) {
                if *m == Mult::Zero {
                    wrong.push(text!("`{}` is `ghost`, but the runtime passes it", crate::core::mark(crate::core::Marked::Local, x)));
                }
            }
        }
        if !wrong.is_empty() {
            self.report_main(wrong, at, None);
            return value;
        }
        let arg = |t: Tm, k: usize| Tm::App(Rc::new(t), Rc::new(Tm::Var(1 - k)), Icit::Expl, mults[k], crate::core::Pos::NONE);
        let body = arg(arg(value, 0), 1);
        params.iter().zip(&mults).rev().fold(body, |b, ((x, _), m)| Tm::Lam(x.clone(), *m, Icit::Expl, Rc::new(b)))
    }

    /// Does a value of type `v` have to satisfy a predicate, of `v` or of an
    /// alias it is defined with? `type Args = a~List Bytes` only names its base.
    fn has_precondition(&self, v: &Val) -> bool {
        let mut v = crate::core::force_meta(&self.g, v.clone());
        loop {
            if self.refined_alias(&v).is_some_and(|(d, _)| !self.alias_preds[&d].is_empty()) {
                return true;
            }
            match crate::core::unfold(&self.g, &v) {
                Some(u) => v = crate::core::force_meta(&self.g, u),
                None => return false,
            }
        }
    }

    /// Each part of `main`'s parameters and result that isn't #517's.
    fn main_mismatches(&mut self, cx: &Cx, params: &[(Name, Val)], result_name: &str, res: &Val) -> Vec<Text> {
        let ty = |e: &Self, m: &str, n: &str| e.g.tys.iter().position(|t| &*t.module == m && &*t.name == n).map(|i| Val::TyCon(TyId(i as u32), vec![].into()));
        let wk = self.g.well_known.clone();
        let (Some(system), Some(exit), Some(_), Some(list)) =
            (ty(self, "std.system", "System"), ty(self, "std.system", "ExitCode"), wk.bytes, wk.list)
        else {
            return Vec::new();
        };
        // The arguments as the operating system gives them: bytes (§13.4).
        let args = Val::TyCon(list, vec![self.bytes()].into());
        let lvl = cx.lvl();
        let local = |x: &str| crate::core::mark(crate::core::Marked::Local, x);
        let mut wrong: Vec<Text> = Vec::new();
        if params.len() != 2 {
            let plural = if params.len() == 1 { text!("") } else { text!("s") };
            wrong.push(text!("it takes {} parameter{plural}, not 2", params.len()));
        } else {
            let shown_args = text!("{} {}", self.prelude_named("List"), self.prelude_named("Bytes"));
            let shown_system = self.std_named("std.system", "System");
            for ((name, have), (want, shown)) in params.iter().zip([(args, shown_args), (system, shown_system)]) {
                if unify(&self.g, lvl, &want, have).is_err() {
                    let is = self.show_written(cx, have);
                    let why = if crate::core::plain(&is) == "Bool" { text!(" (a name alone among the constraints is a condition, so a `{is}`)") } else { Text::new() };
                    wrong.push(text!("`{}` is `{is}`, not `{shown}`{why}", local(name)));
                } else if self.has_precondition(have) {
                    wrong.push(text!("`{}` has a precondition, which the runtime can't prove", local(name)));
                }
            }
        }
        // An action giving the exit code (§8.2).
        let action = self.ty_val(wk.io, vec![exit]);
        if unify(&self.g, lvl, &action, res).is_err() {
            let want = text!("{} {}", self.std_named("std.io", "Io"), self.std_named("std.system", "ExitCode"));
            wrong.push(text!("`{}` is `{}`, not `{want}`", local(result_name), self.show_written(cx, res)));
        }
        wrong
    }

    fn report_main(&mut self, wrong: Vec<Text>, at: Span, help: Option<Text>) {
        let Some(first) = wrong.first() else { return };
        let main = self.mark_written(&self.cur.clone(), "main", false, &[]);
        let mut d = Diagnostic::error("E0366", text!("this isn't `{main}`'s signature"), at).with_label(first.clone());
        for w in &wrong[1..] {
            d = d.with_note(w.clone());
        }
        let l = |x: &str| crate::core::mark(crate::core::Marked::Local, x);
        let (args, sys, code) = (l("args"), l("sys"), l("code"));
        let (list, bytes) = (self.prelude_named("List"), self.prelude_named("Bytes"));
        let (system, io, exit) = (self.std_named("std.system", "System"), self.std_named("std.io", "Io"), self.std_named("std.system", "ExitCode"));
        d = d.with_note(text!("`{main}` is `fn {main} {args} {sys} -> {code} : {args}~{list} {bytes}, {sys}~{system}, {code}~{io} {exit}`; a type left out is that one"));
        self.err(match help {
            Some(h) => d.with_help(h),
            None => d,
        });
    }

    // ── phases ──────────────────────────────────────────────────────────────

    /// Several typings of one name combine (`x~Int, x~Nat`): the first is
    /// its type, and each later one is elaborated here, in `cx`, where every
    /// name it may mention is bound. Its base type must be the name's
    /// (E0372 otherwise), and it is returned, `(local, type, level, span)`,
    /// the type over the first `level` locals, for its refinement's facts
    /// (`alias_facts`): conditions on the name, as the first's are.
    /// A refinement inside a type (`List Nat`) doesn't combine: typings of
    /// a name one of which has one must be the same type (E0372).
    /// `local` gives a name's local and its type, or `None` for a name
    /// that isn't the declaration's (E0355, E0353).
    fn combine_typings(&mut self, cx: &mut Cx, cs: &[Constraint], local: &NameLocal) -> Vec<(usize, Tm, usize, Span)> {
        let mut facts = Vec::new();
        let mut done: HashSet<&str> = HashSet::new();
        for c in cs {
            let Constraint::Typed { name, ty: first, .. } = c else { continue };
            if !done.insert(&name.name) {
                continue;
            }
            let later: Vec<&Expr> = cs
                .iter()
                .filter_map(|c| match c {
                    Constraint::Typed { name: n, ty, .. } if n.name == name.name => Some(ty),
                    _ => None,
                })
                .skip(1)
                .collect();
            if later.is_empty() {
                continue;
            }
            // A name that isn't the declaration's: `stray_typings`.
            let Some((l, base)) = local(cx, &name.name) else { continue };
            let at = cx.lvl();
            let mut inside = self.refined_below_top(&base, at);
            let mut same = true;
            for e in later {
                let t = self.elab_type(cx, e);
                let v = self.eval(cx, &t);
                if unify(&self.g, at, &base, &v).is_err() {
                    let n = &crate::core::mark(crate::core::Marked::Local, &name.name);
                    self.err(
                        Diagnostic::error(
                            "E0372",
                            text!("`{n}` is given two types that don't agree: `{}` and `{}`", self.src_marked(cx, first.span, true), self.src_marked(cx, e.span, true)),
                            e.span,
                        )
                        .with_label(text!("`{n}` already has the type `{}`", self.src_marked(cx, first.span, true)))
                        .with_help(text!("each typing of `{n}` may refine its type, as `{}` does, but they must have one base type", self.prelude_example(&text!("{n}~Int, {n}~Nat"), true))),
                    );
                    continue;
                }
                inside |= self.refined_below_top(&v, at);
                same &= self.same_type(&base, &v);
                if inside && !same {
                    let n = &crate::core::mark(crate::core::Marked::Local, &name.name);
                    self.err(
                        Diagnostic::error("E0372", text!("`{n}`'s types can't be combined: a refinement inside a type doesn't combine"), e.span)
                            .with_label(text!("`{n}` already has the type `{}`", self.src_marked(cx, first.span, true)))
                            .with_help(text!("give `{n}` one type with every refinement inside it")),
                    );
                    break;
                }
                facts.push((l, t, at, e.span));
            }
        }
        facts
    }

    /// Does `v`'s type have a refinement other than of the whole value:
    /// inside it (`List Nat`), or of a function's parameter or result?
    fn refined_below_top(&self, v: &Val, lvl: usize) -> bool {
        let p = self.peel(v);
        self.refined_inside(&p, lvl) || self.refined_alias(&p).is_some() && matches!(self.base(&p), Val::Pi(..))
    }

    /// Typings of names that aren't the declaration's (`y~Int` in `fn f x`):
    /// each is reported with `report`, and its type is still elaborated in
    /// `cx`, so that a name in it that doesn't exist is reported too.
    pub(super) fn stray_typings(&mut self, cx: &mut Cx, cs: &[Constraint], declared: &dyn Fn(&str) -> bool, report: &dyn Fn(&Ident) -> Diagnostic) {
        for c in cs {
            if let Constraint::Typed { name, ty, .. } = c {
                if !declared(&name.name) {
                    self.err(report(name));
                    let _ = self.elab_type(cx, ty);
                }
            }
        }
    }

    fn typed_constraint<'a>(cs: &'a [Constraint], name: &str) -> Option<(&'a Expr, ast::Mult)> {
        cs.iter().find_map(|c| match c {
            Constraint::Typed { name: n, mult, ty, .. } if n.name == name => Some((ty, *mult)),
            _ => None,
        })
    }

    /// `typed_constraint`, with where its multiplicity's keyword is.
    fn typed_constraint_kw<'a>(cs: &'a [Constraint], name: &str) -> Option<(&'a Expr, ast::Mult, Span)> {
        cs.iter().find_map(|c| match c {
            Constraint::Typed { name: n, mult, kw, ty } if n.name == name => Some((ty, *mult, *kw)),
            _ => None,
        })
    }

    /// `own` on a parameter of type `ty`: a lemma's does something only
    /// on a function or an action (E0410 otherwise).
    fn own_param(&mut self, cx: &Cx, ty: Tm, span: Span, kw: Span) -> Tm {
        if self.sig_lemma {
            self.own_type_at(cx, ty, span, Some((kw, "a lemma's parameter")))
        } else {
            self.own_type(cx, ty, span)
        }
    }

    /// `ghost` on a lemma's parameter `x~ghost T` does nothing (E0410):
    /// a lemma exists only for proofs. On a type parameter (`t~ghost Type`)
    /// it says the lemma takes a type, as a function's does (§9.8).
    fn ghost_param(&mut self, m: ast::Mult, kw: Span, ty: &Expr) {
        if self.sig_lemma && m == ast::Mult::Ghost && !is_kind(ty) {
            self.no_effect(m, kw, "a lemma's parameter", text!("a lemma's parameters exist only for proofs"), None);
        }
    }

    pub fn mult_of(m: ast::Mult) -> Mult {
        match m {
            ast::Mult::Many => Mult::Many,
            ast::Mult::Ghost => Mult::Zero,
            ast::Mult::Own => Mult::One,
        }
    }

    /// Elaborate an expression that must be a type.
    pub fn elab_type(&mut self, cx: &mut Cx, e: &Expr) -> Tm {
        self.elab_type_former(cx, e, false).0
    }

    /// Elaborate an expression that must be a type, or with `former` a
    /// type constructor too (`Option`, a parameter `f~ghost (Type ->
    /// Type)`): a side of a type equation (#209). With its kind.
    pub fn elab_type_former(&mut self, cx: &mut Cx, e: &Expr, former: bool) -> (Tm, Val) {
        if self.wrong_class_type(e) {
            return (Tm::Error, Val::Error);
        }
        // A tuple after `~` is a tuple type: each component is a type.
        if let ExprKind::Tuple(items) = &e.kind {
            let parts = items.iter().map(|it| self.elab_type(cx, it)).collect();
            return (crate::core::tuple_ty_tm(&self.g, parts), Val::Univ(0));
        }
        let saved = cx.type_pos;
        cx.type_pos = true;
        self.in_spec += 1;
        let (t, ty) = self.infer(cx, e);
        self.in_spec -= 1;
        cx.type_pos = saved;
        let forced = self.force(&ty);
        if former && matches!(forced, Val::Pi(..)) && is_type_former(&quote(&self.g, cx.lvl(), &forced)) {
            return (t, forced);
        }
        match forced {
            Val::Univ(_) | Val::Error => (t, ty),
            Val::Neutral(Head::Meta(_), _) => {
                self.unify_at(cx, &Val::Univ(0), &ty, e.span, "this");
                (t, ty)
            }
            _ => {
                let shown = self.show_written(cx, &ty);
                self.err(
                    Diagnostic::error("E0202", text!("expected a type, found a value of type `{shown}`"), e.span)
                        .with_help(text!("after `~` write a type, such as `{}` or `{} {}`", self.prelude_named("Nat"), self.prelude_named("List"), self.prelude_named("String"))),
                );
                (Tm::Error, Val::Error)
            }
        }
    }

    /// Check a predicate (refinement, invariant, `ensures`) as `Bool`; it becomes
    /// part of a specification (§7.1).
    pub fn elab_pred(&mut self, cx: &mut Cx, e: &Expr, is_post: bool) -> Pred {
        let b = self.bool_ty();
        let saved = cx.type_pos;
        cx.type_pos = false;
        self.in_spec += 1;
        let tm = self.check(cx, e, &b, false);
        // The unknowns it solved, put in: one stands for a type over every
        // local in scope (`[]`'s elements), so a precondition would seem to
        // mention the result.
        let tm = crate::core::zonk_metas(&self.g, cx.lvl(), &tm);
        self.in_spec -= 1;
        cx.type_pos = saved;
        // Quoted wherever the declaration is used: its names marked now.
        let text = self.text_kept(cx, &self.expr_text(e));
        Pred { tm, text, span: e.span, is_post, alias: None, via: Default::default() }
    }

    fn phase_type_params(&mut self, m: &ast::Module, ids: &[Option<Sym>]) {
        for (d, id) in m.decls.iter().zip(ids) {
            self.declaring = *id;
            let (tname, params, cs) = match &d.kind {
                DeclKind::Enum { name, params, constraints, .. } | DeclKind::Record { name, params, constraints, .. } => {
                    (name, params, constraints)
                }
                _ => continue,
            };
            let Some(Sym::Ty(tid)) = id else { continue };
            self.g.fuel.set(DEFAULT_FUEL);
            let mut cx = Cx::default();
            let mut out = Vec::new();
            for p in params {
                let ty = match Self::typed_constraint(cs, &p.name.name) {
                    Some((e, _)) => self.elab_type(&mut cx, e),
                    None => Tm::Univ(0),
                };
                let v = self.eval(&cx, &ty);
                cx.bind(&p.name.name, v, Mult::Zero);
                out.push((Rc::from(p.name.name.as_str()), ty));
            }
            // A type's parameters are erased (§2): `ghost` and `own` do
            // nothing there.
            for c in cs {
                if let Constraint::Typed { mult, kw, .. } = c {
                    self.no_effect(*mult, *kw, "a type's parameter", text!("a type's parameters exist only in types"), None);
                }
            }
            let declared = |n: &str| params.iter().any(|p| p.name.name == n);
            let shown = self.mark_written(&self.cur.clone(), &tname.name, true, &[]);
            self.stray_typings(&mut cx, cs, &declared, &|name| {
                Diagnostic::error("E0355", text!("`{}` is not a parameter of `{shown}`", verbatim(&name.name)), name.span)
                    .with_help(text!("constraints can only give types to names in the header"))
            });
            // The later typings' refinements are conditions on the type,
            // as the first's are (`phase_type_conds`).
            let names: Vec<&str> = params.iter().map(|p| p.name.name.as_str()).collect();
            let facts = self.combine_typings(&mut cx, cs, &|cx, n| {
                let l = cx.lookup(n).filter(|_| names.contains(&n))?;
                Some((l, cx.locals[l].ty.clone()))
            });
            if !facts.is_empty() {
                self.ty_param_typings.insert(*tid, facts);
            }
            self.g.tys[tid.0 as usize].params = out;
            self.solve_deferred();
        }
    }

    /// A type's conditions on its parameters (`lo <= hi` in `record P lo hi :
    /// lo~Nat, hi~Nat, lo <= hi`), in dependency order, so that the functions
    /// they call have their signatures (#136). Each may rely on those before it.
    /// The refinements of the parameters' types come first (`lo >= 0` from
    /// `lo~Nat`, every typing's): they are conditions as the predicates are.
    fn phase_type_conds(&mut self, m: &ast::Module, sel: &Sel) {
        for &(k, ref id) in sel {
            self.declaring = *id;
            let d = &m.decls[k];
            let (tname, params, cs) = match &d.kind {
                DeclKind::Enum { name, params, constraints, .. } | DeclKind::Record { name, params, constraints, .. } => (name, params, constraints),
                _ => continue,
            };
            let Some(Sym::Ty(tid)) = id else { continue };
            self.iface = self.iface_of(k, d, *id, super::exposed::Part::Clause);
            self.g.fuel.set(DEFAULT_FUEL);
            let mut cx = self.bind_type_params(*tid);
            let mut preds = Vec::new();
            let mut ptys = self.g.tys[tid.0 as usize].params.clone();
            // Its class clauses (#385): the type's last parameters, its
            // dictionaries, implicit; the conditions after them may use them.
            let mut dicts = Vec::new();
            for c in cs {
                let Constraint::Pred(e) = c else { continue };
                if self.class_clause(e).is_none() {
                    continue;
                }
                let ty = self.elab_type(&mut cx, e);
                let mut free = BTreeSet::new();
                free_vars(&ty, 0, &mut free);
                if free.is_empty() {
                    self.err(
                        Diagnostic::error("E0373", text!("`{}` mentions none of `{}`'s parameters", self.src_marked(&cx, e.span, true), self.mark_written(&self.cur.clone(), &tname.name, true, &[])), e.span)
                            .with_label(text!("a class clause in a type's header is a condition on the type's parameters"))
                            .with_help(text!("write the clause on the functions that need it")),
                    );
                    continue;
                }
                let v = self.eval(&cx, &ty);
                let name = format!("$d{}", dicts.len());
                cx.bind(&name, v.clone(), Mult::Many);
                dicts.push((Rc::from(name.as_str()), ty));
                for l in self.mark_by_clause(&mut cx, &v, &|_, l| l < ptys.len()) {
                    ptys[l].1 = self.local_kind(&cx, l);
                    self.g.tys[tid.0 as usize].params[l].1 = ptys[l].1.clone();
                }
            }
            if !dicts.is_empty() {
                // The type takes each dictionary right after the last
                // parameter its clause mentions, through the dictionaries
                // it mentions (`Ord (Seq.Elem s)`), so that the parameters
                // after it may be left open (`Box a` for `Functor`, §9.8).
                let np = ptys.len();
                let mut anchor: Vec<usize> = Vec::new();
                for (j, (_, ty)) in dicts.iter().enumerate() {
                    let mut free = BTreeSet::new();
                    free_vars(ty, 0, &mut free);
                    let at = free
                        .iter()
                        .map(|i| np + j - 1 - i)
                        .map(|l| if l < np { l } else { anchor[l - np] })
                        .max()
                        .unwrap_or(0);
                    anchor.push(at);
                }
                let mut order = Vec::new();
                for p in 0..np {
                    order.push(p);
                    order.extend((0..dicts.len()).filter(|j| anchor[*j] == p).map(|j| np + j));
                }
                let ti = &mut self.g.tys[tid.0 as usize];
                ti.dicts = dicts.len();
                ti.params.extend(dicts);
                if order.iter().enumerate().any(|(j, k)| j != *k) {
                    ti.order = order;
                }
            }
            let mut typings: Vec<(usize, Tm, usize, Span)> = Vec::new();
            for (k, (p, (_, t))) in params.iter().zip(&ptys).enumerate() {
                let span = Self::typed_constraint(cs, &p.name.name).map_or(p.name.span, |(e, _)| e.span);
                typings.push((k, t.clone(), k, span));
            }
            typings.extend(self.ty_param_typings.remove(tid).unwrap_or_default());
            for (k, t, at, span) in typings {
                for (fact, text, _, via) in self.alias_facts(&cx, at, &t, Val::var(k)) {
                    let tm = quote(&self.g, cx.lvl(), &fact);
                    cx.assume(fact);
                    preds.push(Pred { tm, text, span, is_post: false, alias: None, via });
                }
            }
            for c in cs {
                if let Constraint::Pred(e) | Constraint::Named(_, e) = c {
                    if matches!(c, Constraint::Pred(_)) && self.class_clause(e).is_some() {
                        continue;
                    }
                    // A type equation (#209): a condition on the type, the
                    // type checker's.
                    if let Some((a, b)) = self.teq_sides_at(&cx, e) {
                        if let Some((l, r)) = self.elab_teq(&mut cx, e, a, b) {
                            let q = super::tyeq::TyEq { lhs: l, rhs: r, text: self.text_kept_as(&cx, &self.src_text(e.span), true), span: e.span };
                            self.ty_teqs.entry(*tid).or_default().push(q);
                        }
                        continue;
                    }
                    let p = self.elab_pred(&mut cx, e, false);
                    let v = self.fact(&cx, &p.tm);
                    cx.assume(v);
                    preds.push(p);
                }
            }
            self.iface = None;
            self.solve_deferred();
            let conds = preds.iter().map(|p| Some(p.text.clone())).collect();
            self.ask_vacuity(&cx, VacuityKind::TypeParams, &tname.name, tname.span, conds, None);
            if !preds.is_empty() {
                self.ty_conds.insert(*tid, preds);
            }
        }
    }

    fn bind_type_params(&mut self, tid: TyId) -> Cx {
        let mut cx = Cx::default();
        let params = self.g.tys[tid.0 as usize].params.clone();
        for (n, t) in params {
            let v = self.eval(&cx, &t);
            cx.bind(&n, v, Mult::Zero);
        }
        cx
    }

    fn phase_aliases(&mut self, m: &ast::Module, sel: &Sel) {
        for &(k, ref id) in sel {
            self.declaring = *id;
            let d = &m.decls[k];
            let DeclKind::Alias { name: alias_name, params, constraints } = &d.kind else { continue };
            let Some(Sym::Def(did)) = id else { continue };
            self.g.fuel.set(DEFAULT_FUEL);
            let mut cx = Cx::default();
            let marks_from = self.mark_wants.len();
            let mut ptys = Vec::new();
            // A parameter's type is what the alias's definition makes it
            // (`lo <= n` with `n~Int` makes `lo` an `Int`), and a type when
            // nothing decides.
            for p in params {
                let mt = self.fresh_meta(&cx);
                let mv = self.eval(&cx, &mt);
                cx.bind(&p.name, mv, Mult::Zero);
                ptys.push(mt);
            }
            let Some(Constraint::Typed { name, ty, mult, kw }) = constraints.first() else {
                continue; // reported by the parser
            };
            // `x~own (A -> B)` means the type `A -> B`; `own (A -> B)` is
            // written in it.
            let help = (*mult == ast::Mult::Own && matches!(ty.kind, ExprKind::Arrow(..)))
                .then(|| text!("remove `own`; an alias of a function to call exactly once writes it in the type, in parentheses: `(own (…))`"));
            self.no_effect(*mult, *kw, "a type alias's binder", text!("its binder names the alias's values in its predicates"), help);
            self.iface = self.iface_of(k, d, *id, super::exposed::Part::Definition);
            let t = self.elab_type(&mut cx, ty);
            let tv = self.eval(&cx, &t);
            let l = cx.bind(&name.name, tv, Mult::Zero);
            self.bound_at(&mut cx, l, name.span);
            self.g.alias_subject.insert(*did, Rc::from(name.name.as_str()));
            // Each predicate may rely on its type's and those before it
            // (§7.1): `type Mid = n~Small, n > 3, n - 3 < 6`.
            let facts_before = cx.facts.len();
            for (fact, ..) in self.alias_facts(&cx, l, &t, Val::var(l)) {
                cx.assume(fact);
            }
            for c in &constraints[1..] {
                match c {
                    Constraint::Pred(e) | Constraint::Named(_, e) => {
                        let p = self.elab_pred(&mut cx, e, false);
                        let v = self.fact(&cx, &p.tm);
                        cx.assume(v);
                        self.alias_preds.entry(*did).or_default().push(p);
                    }
                    Constraint::Typed { name, .. } => {
                        self.err(Diagnostic::error(
                            "E0351",
                            text!("a type alias has exactly one binder; the rest must be predicates"),
                            name.span,
                        ));
                    }
                }
            }
            cx.facts.truncate(facts_before);
            self.iface = None;
            self.solve_deferred();
            for l in self.mark_by_uses(&mut cx, marks_from, &|l| l < params.len()) {
                ptys[l] = self.local_kind(&cx, l);
            }
            // Whether its predicates can all hold, with its type's (E0457).
            let mut all = cx.clone();
            let mut conds = Vec::new();
            for (fact, text, _, _) in self.alias_facts(&cx, l, &t, Val::var(l)) {
                all.assume(fact);
                conds.push(Some(text));
            }
            for p in self.alias_preds.get(did).cloned().unwrap_or_default() {
                let v = self.fact(&all, &p.tm);
                all.assume(v);
                conds.push(Some(p.text));
            }
            let kind = VacuityKind::Alias { subject: local_named(&name.name) };
            self.ask_vacuity(&all, kind, &alias_name.name, alias_name.span, conds, None);
            let mut pty_terms = Vec::new();
            for (i, pt) in ptys.iter().enumerate() {
                let z = crate::core::zonk_metas(&self.g, i, pt);
                let h = z.head();
                if matches!(h, Tm::Meta(_)) {
                    let pv = crate::core::eval(&self.g, &cx.env.prefix(i), pt);
                    let _ = crate::core::unify(&self.g, i, &pv, &Val::Univ(0));
                }
                pty_terms.push(crate::core::zonk_metas(&self.g, i, pt));
            }
            let mut body = t;
            let mut ty = Tm::Univ(0);
            for (p, pt) in params.iter().zip(pty_terms).rev() {
                body = Tm::Lam(Rc::from(p.name.as_str()), Mult::Zero, Icit::Expl, Rc::new(body));
                ty = Tm::Pi(Rc::from(p.name.as_str()), Mult::Zero, Icit::Expl, Rc::new(pt), Rc::new(ty), Arrow::Fn);
            }
            let info = &mut self.g.defs[did.0 as usize];
            info.body = Some(body);
            info.ty = ty;
            info.free = true;
            self.solve_deferred();
        }
    }

    fn phase_ctors(&mut self, m: &ast::Module, sel: &Sel) {
        for &(k, ref id) in sel {
            self.declaring = *id;
            let d = &m.decls[k];
            let Some(Sym::Ty(tid)) = id else { continue };
            self.iface = self.iface_of(k, d, *id, super::exposed::Part::Fields);
            let ctors = self.g.tys[tid.0 as usize].ctors.clone();
            match &d.kind {
                DeclKind::Enum { name: tname, ctors: cs, .. } => {
                    for (c, cid) in cs.iter().zip(ctors) {
                        let names: Vec<&Ident> = c.params.iter().collect();
                        self.elab_fields(*tid, cid, (&c.name, tname.span), &names, &c.constraints, &[]);
                    }
                }
                DeclKind::Record { name: tname, fields, .. } => {
                    let names: Vec<&Ident> = fields.iter().map(|f| &f.name).collect();
                    let cs: Vec<Constraint> = fields
                        .iter()
                        .map(|f| Constraint::Typed {
                            name: f.name.clone(),
                            mult: f.mult,
                            kw: Span::empty_at(f.ty.span.start),
                            ty: f.ty.clone(),
                        })
                        .collect();
                    let preds: Vec<&Expr> = fields.iter().flat_map(|f| f.preds.iter()).collect();
                    self.elab_fields(*tid, ctors[0], (tname, tname.span), &names, &cs, &preds);
                }
                _ => {}
            }
            self.iface = None;
        }
    }

    /// `con`: the constructor's name, and where its type's is written.
    /// The obligations made since `from` in `cs`'s typings get the facts
    /// of the conditions `preds` (over `cx`) that don't depend on them
    /// (`rely_on_conditions`). `base`: over how many locals a typing of a
    /// name was elaborated, given whether it is the name's first (`None`
    /// for a name that isn't the declaration's). `named`: the name a
    /// refinement alias's binder has.
    fn rely_on_typings(
        &mut self,
        from: usize,
        cs: &[Constraint],
        cx: &Cx,
        preds: &[Pred],
        base: &dyn Fn(&str, bool) -> Option<usize>,
        named: &dyn Fn(usize) -> Option<String>,
    ) {
        let typed: Vec<(&Ident, &Expr)> = cs
            .iter()
            .filter_map(|c| match c {
                Constraint::Typed { name, ty, .. } => Some((name, ty)),
                _ => None,
            })
            .collect();
        let typings: Vec<(Span, Option<usize>)> = typed
            .iter()
            .enumerate()
            .map(|(i, (name, ty))| {
                (ty.span, base(&name.name, !typed[..i].iter().any(|(n, _)| n.name == name.name)))
            })
            .collect();
        let conds: Vec<(Span, Tm, Option<usize>)> = preds
            .iter()
            .map(|p| {
                let typing = match p.alias {
                    // A refinement alias's: its name's first typing.
                    Some((k, _)) => named(k).and_then(|n| typed.iter().position(|(m, _)| m.name == n)),
                    None => typed.iter().position(|(_, ty)| ty.span.start <= p.span.start && p.span.end <= ty.span.end),
                };
                (p.span, p.tm.clone(), typing)
            })
            .collect();
        self.rely_on_conditions(from, &typings, &conds, cx);
    }

    fn elab_fields(&mut self, tid: TyId, cid: ConId, con: (&Ident, Span), names: &[&Ident], cs: &[Constraint], extra_preds: &[&Expr]) {
        self.g.fuel.set(DEFAULT_FUEL);
        let obligations_from = self.obligations.len();
        let mut cx = self.bind_type_params(tid);
        // Its type equations hold in its fields (#209).
        let env = cx.env.clone();
        let eqs = self.ty_teqs.get(&tid).cloned().unwrap_or_default().iter().map(|q| (eval(&self.g, &env, &q.lhs), eval(&self.g, &env, &q.rhs), q.text.clone())).collect();
        self.givens.clear();
        self.assume_teqs_in(&mut cx, eqs);
        // Each fact assumed, as written, to ask whether they can all hold.
        let mut conds = vec![None; cx.facts.len()];
        // The type's conditions on its parameters hold in its fields (#136).
        for p in self.ty_conds.get(&tid).cloned().unwrap_or_default() {
            let v = self.fact(&cx, &p.tm);
            cx.assume(v);
            conds.push(Some(p.text));
        }
        let mut fields: Vec<(Name, Mult, Icit, Tm)> = Vec::new();
        // Where each field's type is written.
        let mut types_at: Vec<Option<Span>> = Vec::new();
        let mut invs: Vec<FieldInv> = Vec::new();
        // Auto-bound implicit fields (#504), e.g. `m` in `xs~Vec a m`.
        let declared: HashSet<String> = names.iter().map(|n| n.name.clone()).collect();
        let mut autos = Vec::new();
        for c in cs {
            if let Constraint::Typed { ty, .. } = c {
                self.collect_free(&cx, ty, &declared, &mut autos);
            }
        }
        for a in &autos {
            let mv = self.fresh_meta(&cx);
            let v = self.eval(&cx, &mv);
            cx.bind(a, v, Mult::Zero);
            fields.push((Rc::from(a.as_str()), Mult::Zero, Icit::Impl, mv));
            types_at.push(None);
        }
        let is_class = self.class_defs.contains_key(&tid);
        let methods = self.class_defs.get(&tid).map(|c| c.methods()).unwrap_or_default();
        for n in names {
            let (ty, mult) = match Self::typed_constraint(cs, &n.name) {
                Some((e, m)) if is_class => {
                    // A class's function (#385): its implied clauses are
                    // implicit parameters of its field, as of the function.
                    // Its type is the function's signature, which its
                    // reading function's signature checks as a signature
                    // (§9.3): a parameter's type's equations and conditions
                    // hold there, and are asked at calls (#899). So they
                    // aren't asked of the field too.
                    let sig = methods.contains(&n.name);
                    let saved = if sig { Some((self.ty_cond_defer.replace(Vec::new()), std::mem::replace(&mut self.sig_types, true))) } else { None };
                    // A clause on one of the class's types (`$Item#0`): part
                    // of the class's interface. Its functions are checked
                    // as their reading functions' signatures.
                    let iface = match n.name.strip_prefix('$').and_then(|f| f.split_once('#')) {
                        Some((member, _)) if !sig => self.class_type_iface(tid, member, super::exposed::Part::Clause),
                        _ => None,
                    };
                    let ty = self.in_iface(iface, |el| el.member_type(&mut cx, e));
                    if let Some((defer, sig_types)) = saved {
                        (self.ty_cond_defer, self.sig_types) = (defer, sig_types);
                    }
                    let mult = Self::mult_of(m);
                    let ty = if mult == Mult::One { self.own_type(&cx, ty, e.span) } else { ty };
                    (ty, mult)
                }
                Some((e, m)) => {
                    let ty = self.elab_type(&mut cx, e);
                    let mult = Self::mult_of(m);
                    let ty = if mult == Mult::One { self.own_type(&cx, ty, e.span) } else { ty };
                    (ty, mult)
                }
                None => {
                    self.err(
                        Diagnostic::error("E0352", text!("constructor field `{}` needs a type", field_named(&n.name)), n.span)
                            .with_help(text!("add a constraint such as `{}`", self.prelude_example(&text!("{}~Nat", crate::core::mark(crate::core::Marked::Local, &n.name)), true))),
                    );
                    (Tm::Error, Mult::Many)
                }
            };
            // A class function's `own` and `ghost` parameters (#643 i).
            let key = {
                let ti = &self.g.tys[tid.0 as usize];
                format!("{}.{}.{}", ti.module, ti.name, n.name)
            };
            let ty = match self.class_mults.get(&key).cloned() {
                Some(mults) => self.mult_params(&mut cx.clone(), &ty, &mults),
                None => ty,
            };
            let v = self.eval(&cx, &ty);
            let at = cx.lvl();
            let l = cx.bind(&n.name, v, mult);
            cx.local_mut(l).span = Some(n.span);
            // A refinement-alias field type is an invariant (§7.1).
            for (fact, text, alias, via) in self.alias_facts(&cx, at, &ty, Val::var(l)) {
                let tm = quote(&self.g, cx.lvl(), &fact);
                invs.push((tm, text, n.span, cx.lvl(), Some((at, alias)), via));
            }
            fields.push((Rc::from(n.name.as_str()), mult, Icit::Expl, ty));
            types_at.push(Self::typed_constraint(cs, &n.name).map(|(e, _)| e.span));
        }
        // A field's typings after the first: their refinements are
        // invariants too.
        let facts = self.combine_typings(&mut cx, cs, &|cx, n| {
            let l = cx.lookup(n).filter(|_| declared.contains(n))?;
            Some((l, cx.locals[l].ty.clone()))
        });
        for (l, t, at, span) in facts {
            for (fact, text, _, via) in self.alias_facts(&cx, at, &t, Val::var(l)) {
                let tm = quote(&self.g, cx.lvl(), &fact);
                cx.assume(fact);
                invs.push((tm, text, span, cx.lvl(), None, via));
            }
        }
        self.stray_typings(&mut cx, cs, &|n| declared.contains(n), &|name| {
            Diagnostic::error("E0353", text!("`{}` is not a field of this constructor", verbatim(&name.name)), name.span)
        });
        // Each condition may rely on those before it, as a signature's do
        // (fields' types are facts already through their locals).
        let mut teqs = Vec::new();
        for c in cs {
            match c {
                Constraint::Pred(e) | Constraint::Named(_, e) => {
                    // A type equation (#209): it fixes the type this
                    // constructor builds; the type checker's, never the
                    // prover's.
                    if let (Constraint::Pred(_), Some((a, b))) = (c, self.teq_sides_at(&cx, e)) {
                        if let Some((l, r)) = self.elab_teq(&mut cx, e, a, b) {
                            teqs.push(super::tyeq::TyEq { lhs: l, rhs: r, text: self.text_kept_as(&cx, &self.src_text(e.span), true), span: e.span });
                        }
                        continue;
                    }
                    let p = self.in_part(super::exposed::Part::Invariant, |el| el.elab_pred(&mut cx, e, false));
                    let v = self.fact(&cx, &p.tm);
                    cx.assume(v);
                    invs.push((p.tm, p.text, p.span, cx.lvl(), None, p.via));
                }
                Constraint::Typed { .. } => {}
            }
        }
        if !teqs.is_empty() {
            self.con_teqs.insert(cid, teqs);
        }
        for e in extra_preds {
            if let Some((a, b)) = self.teq_sides_at(&cx, e) {
                if let Some((l, r)) = self.elab_teq(&mut cx, e, a, b) {
                    let q = super::tyeq::TyEq { lhs: l, rhs: r, text: self.text_kept_as(&cx, &self.src_text(e.span), true), span: e.span };
                    self.con_teqs.entry(cid).or_default().push(q);
                }
                continue;
            }
            let p = self.in_part(super::exposed::Part::Invariant, |el| el.elab_pred(&mut cx, e, false));
            let v = self.fact(&cx, &p.tm);
            cx.assume(v);
            invs.push((p.tm, p.text, p.span, cx.lvl(), None, p.via));
        }
        // Every invariant as a term over params ++ fields.
        let total = cx.lvl();
        // `fields_with_eqs` reads the equations over params ++ fields.
        debug_assert_eq!(total, self.g.arity_ty(tid) + fields.len());
        let preds: Vec<Pred> = invs
            .into_iter()
            .map(|(tm, text, span, lvl, alias, via)| {
                let v = eval(&self.g, &cx.env.prefix(lvl), &tm);
                // A field's refinement alias, by its position among params ++ fields.
                Pred { tm: quote(&self.g, total, &v), text, span, is_post: false, alias, via }
            })
            .collect();
        // The fields' types' calls, from the invariants (§7.1).
        let base = |n: &str, first: bool| cx.lookup(n).filter(|_| declared.contains(n)).map(|l| if first { l } else { total });
        let named = |k: usize| Some(cx.locals[k].name.to_string());
        self.rely_on_typings(obligations_from, cs, &cx, &preds, &base, &named);
        // Whether the invariants can all hold, with the type's conditions
        // (E0457).
        let mut all = cx.clone();
        all.facts.truncate(conds.len());
        for p in &preds {
            let v = self.fact(&all, &p.tm);
            all.assume(v);
            conds.push(Some(p.text.clone()));
        }
        if preds.is_empty() {
            conds.clear();
        }
        self.ask_vacuity(&all, VacuityKind::Fields, &con.0.name, con.0.span, conds, Some(con.1));
        if !preds.is_empty() {
            self.con_invs.insert(cid, preds);
        }
        self.solve_deferred();
        // Default auto-bound field types that weren't determined to `Type`.
        for (i, f) in fields.iter().enumerate() {
            if f.2 == Icit::Impl {
                let lvl = self.g.arity_ty(tid) + i;
                let ty = cx.locals[lvl].ty.clone();
                if let Val::Neutral(Head::Meta(_), _) = self.force(&ty) {
                    let _ = unify(&self.g, lvl, &ty, &Val::Univ(0));
                }
            }
        }
        // Quote field types with solved metas.
        let np = self.g.arity_ty(tid);
        let mut out = Vec::new();
        for (i, (n, m, ic, _)) in fields.iter().enumerate() {
            let v = cx.locals[np + i].ty.clone();
            out.push((n.clone(), *m, *ic, quote(&self.g, np + i, &v)));
        }
        self.g.cons[cid.0 as usize].fields = out;
        self.field_types_at.insert(cid, types_at);
        // A plain product (§14): its fields its type parameters, and
        // nothing said of them.
        let ti = &self.g.tys[tid.0 as usize];
        let plain = ti.ctors.len() == 1 && !self.con_invs.contains_key(&cid) && !self.con_teqs.get(&cid).is_some_and(|q| !q.is_empty()) && self.g.plain_shape(cid);
        self.g.tys[tid.0 as usize].plain = plain;
        self.givens.clear();
    }

    /// Free lower-case names in a type expression that are not declared,
    /// not in scope, and not globals: candidates for auto-binding (#504).
    pub fn collect_free(&self, cx: &Cx, e: &Expr, declared: &HashSet<String>, out: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Var(n) => {
                if !declared.contains(n)
                    && cx.lookup(n).is_none()
                    && self.resolve(n, true).is_none()
                    && self.qualifier(n).is_none()
                    && !out.contains(n)
                    && n != "_"
                    && !Self::is_cursor(n)
                {
                    out.push(n.clone());
                }
            }
            ExprKind::App(a, b) | ExprKind::Arrow(_, a, b) | ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                self.collect_free(cx, a, declared, out);
                self.collect_free(cx, b, declared, out);
            }
            ExprKind::Tuple(v) | ExprKind::List(v) => v.iter().for_each(|x| self.collect_free(cx, x, declared, out)),
            ExprKind::Neg(x) | ExprKind::Own(x) => self.collect_free(cx, x, declared, out),
            // A refinement binds its own names; its predicates name no types.
            ExprKind::Refine(r) => {
                let mut inner = declared.clone();
                inner.extend(r.binders());
                for t in r.types() {
                    self.collect_free(cx, t, &inner, out);
                }
            }
            ExprKind::Field(x, _) => {
                // `q.name` qualifies or projects; it never introduces a type variable `q`.
                if let ExprKind::Var(q) = &x.kind {
                    if !declared.contains(q) && cx.lookup(q).is_none() {
                        return;
                    }
                }
                self.collect_free(cx, x, declared, out)
            }
            _ => {}
        }
    }

    fn phase_positivity(&mut self, m: &ast::Module, ids: &[Option<Sym>]) {
        let tys: Vec<TyId> = ids.iter().flatten().filter_map(|s| if let Sym::Ty(t) = s { Some(*t) } else { None }).collect();
        self.polarity_fixpoint(&tys);
        self.check_polarity_marks(m, ids);
        let all = self.module_fields(&tys);
        let groups = self.type_groups(&tys, &all);
        let rejected = self.check_strict_positivity(m, ids, &all, &groups);
        self.check_recursive_types_have_values(m, ids, &rejected, &groups);
    }

    /// E0367 (#666). A type already rejected by E0354 gets no second error.
    fn check_recursive_types_have_values(&mut self, m: &ast::Module, ids: &[Option<Sym>], rejected: &BTreeSet<TyId>, groups: &TypeGroups) {
        for (k, (d, id)) in m.decls.iter().zip(ids).enumerate() {
            let Some(Sym::Ty(tid)) = id else { continue };
            // A class's dictionary is built only by its instances, never by
            // recursion: one holding its own (a clause of the class on one
            // of its types) is made when asked for.
            if matches!(self.decl_origin.get(k), Some(super::classes::Origin::ClassRecord)) {
                continue;
            }
            if rejected.contains(tid) || self.has_values(*tid) || !groups.recursive.contains(tid) {
                continue;
            }
            let name = self.named_ty(*tid);
            let ti = &self.g.tys[tid.0 as usize];
            let help = if ti.is_record {
                text!("hold the recursive field in a type that can be empty, such as `{} {name}` or `{} {name}`", self.prelude_named("Option"), self.prelude_named("List"))
            } else {
                text!("add a constructor that needs no value of `{name}`, such as one with no fields")
            };
            self.err(
                Diagnostic::error("E0367", text!("`{name}` has no values: building one always needs a value of `{name}` first"), d.span)
                    .with_label(text!("no constructor can build the first value"))
                    .with_help(help),
            );
        }
    }

    /// Does `tid` have a value when each of its parameters has one? This is
    /// the least fixed point of `instance_has_values`: each pass may use what
    /// earlier passes found, and a pass that finds nothing new ends the search.
    fn has_values(&self, tid: TyId) -> bool {
        let root = (tid, vec![true; self.g.arity_ty(tid)]);
        let mut known = BTreeSet::new();
        loop {
            let before = known.len();
            let found = self.instance_has_values(&root, &mut known, &mut BTreeSet::new());
            if found || known.len() == before {
                return found;
            }
        }
    }

    /// One pass over a type at its arguments, each argument reduced to whether
    /// it has a value. That keeps the instances finite under polymorphic
    /// recursion (`Nested (a, a)` inside `Nested a`).
    fn instance_has_values(&self, inst: &TypeInstance, known: &mut BTreeSet<TypeInstance>, seen: &mut BTreeSet<TypeInstance>) -> bool {
        let ti = &self.g.tys[inst.0 .0 as usize];
        if ti.ctors.is_empty() {
            return ti.is_abstract;
        }
        if known.contains(inst) {
            return true;
        }
        if !seen.insert(inst.clone()) {
            return false;
        }
        let found = ti.ctors.iter().any(|c| {
            let mut env = inst.1.clone();
            self.g.cons[c.0 as usize].fields.iter().all(|(_, _, _, t)| {
                let ok = self.type_has_values(t, &env, known, seen);
                env.push(true);
                ok
            })
        });
        if found {
            known.insert(inst.clone());
        }
        found
    }

    /// `env` says, for each variable in scope, whether it has a value. A form
    /// that isn't a known type former counts as having one (#666 c).
    fn type_has_values(&self, t: &Tm, env: &[bool], known: &mut BTreeSet<TypeInstance>, seen: &mut BTreeSet<TypeInstance>) -> bool {
        match t.spine().0 {
            Tm::Var(i) if matches!(t, Tm::Var(_)) => env.len().checked_sub(1 + i).and_then(|l| env.get(l)).copied().unwrap_or(true),
            Tm::Pi(_, _, _, a, b, _) => {
                let mut inner = env.to_vec();
                inner.push(true);
                self.is_empty_enum(a) || self.type_has_values(b, &inner, known, seen)
            }
            h @ (Tm::TyCon(id) | Tm::TyConApp(id, _)) => {
                let held = if let Tm::TyConApp(_, args) = h { args.as_slice() } else { &[] };
                let applied = t.spine().1;
                let mut args: Vec<bool> = held.iter().chain(applied.iter().map(|a| a.as_ref())).map(|a| self.type_has_values(a, env, known, seen)).collect();
                args.resize(self.g.arity_ty(*id), true);
                self.instance_has_values(&(*id, args), known, seen)
            }
            _ => true,
        }
    }

    fn is_empty_enum(&self, t: &Tm) -> bool {
        matches!(t.spine().0, Tm::TyCon(id) | Tm::TyConApp(id, _) if {
            let ti = &self.g.tys[id.0 as usize];
            ti.ctors.is_empty() && !ti.is_abstract
        })
    }

    /// #511: marks only on abstract types, each one true of the constructors;
    /// importers then see only the marks.
    fn check_polarity_marks(&mut self, m: &ast::Module, ids: &[Option<Sym>]) {
        for (d, id) in m.decls.iter().zip(ids) {
            let Some(Sym::Ty(tid)) = id else { continue };
            let params = match &d.kind {
                DeclKind::Enum { params, .. } | DeclKind::Record { params, .. } => params,
                _ => continue,
            };
            let ti = &self.g.tys[tid.0 as usize];
            let (name, abstract_, has_ctors) = (self.named_ty(*tid), ti.is_abstract, !ti.ctors.is_empty());
            if !abstract_ {
                for p in params {
                    if let Some(pol) = p.polarity {
                        let mark = if pol == ast::Polarity::Pos { text!("+") } else { text!("-") };
                        self.err(
                            Diagnostic::error("E0360", text!("`{mark}{}` marks the polarity of a parameter, but only abstract types are marked", local_named(&p.name.name)), p.name.span)
                                .with_label(text!("not an abstract type"))
                                .with_help(text!("remove the `{mark}`: the polarity of `{name}`'s parameters is worked out from its constructors")),
                        );
                    }
                }
                continue;
            }
            if has_ctors {
                // The fields are over the parameters, then the dictionaries of
                // the header's class clauses (#385), then the fields.
                let np = self.g.arity_ty(*tid);
                for (j, p) in params.iter().enumerate() {
                    let Some(pol) = p.polarity else { continue };
                    if let Some((c, q)) = self.param_equation(*tid, j) {
                        let mark = if pol == ast::Polarity::Pos { text!("+") } else { text!("-") };
                        let x = local_named(&p.name.name);
                        let (msg, note) = match c {
                            Some(c) => (
                                text!("`{name}` marks `{mark}{x}`, but constructor `{}` fixes `{x}` with `{}`", self.named_con(c), q.text),
                                text!("a value of `{name}` says which type `{x}` is, so it must match exactly"),
                            ),
                            None => (
                                text!("`{name}` marks `{mark}{x}`, but its equation `{}` mentions `{x}`", q.text),
                                text!("`{}` holds only of equal types, so `{x}` must match exactly", q.text),
                            ),
                        };
                        self.err(
                            Diagnostic::error("E0359", msg, p.name.span)
                                .with_label(text!("declared `{mark}` here"))
                                .with_note(note)
                                .with_help(text!("remove the mark")),
                        );
                        continue;
                    }
                    let ctors = self.g.tys[tid.0 as usize].ctors.clone();
                    'ctors: for c in ctors {
                        let names: Vec<Name> = self.g.cons[c.0 as usize].fields.iter().map(|f| f.0.clone()).collect();
                        let fields = self.fields_with_eqs(c);
                        for (fname, t) in names.iter().zip(&fields) {
                            let idx = np + fields.len() - 1 - j;
                            let ok = match pol {
                                ast::Polarity::Pos => self.var_positive(t, idx, true),
                                ast::Polarity::Neg => self.var_negative(t, idx, true),
                            };
                            if ok && self.var_fixed(t, idx) {
                                let mark = if pol == ast::Polarity::Pos { text!("+") } else { text!("-") };
                                let x = local_named(&p.name.name);
                                let why = self.fixed_by(*tid, j).unwrap_or_default();
                                self.err(
                                    Diagnostic::error("E0359", text!("`{name}` marks `{mark}{x}`, but a value of field `{}` says which type `{x}` is", field_named(fname)), p.name.span)
                                        .with_label(text!("declared `{mark}` here"))
                                        .with_note(text!("{why}, so `{x}` must match exactly"))
                                        .with_help(text!("remove the mark")),
                                );
                                break 'ctors;
                            }
                            if !ok {
                                let (mark, wrong) = if pol == ast::Polarity::Pos { (text!("+"), text!("to the left of an `->`")) } else { (text!("-"), text!("in a positive position")) };
                                self.err(
                                    Diagnostic::error("E0359", text!("`{name}` marks `{mark}{}`, but field `{fname}` has `{}` {wrong}", local_named(&p.name.name), local_named(&p.name.name), fname = field_named(fname)), p.name.span)
                                        .with_label(text!("declared `{mark}` here"))
                                        .with_help(text!("importers rely on the mark: change the field, or remove the mark")),
                                );
                                break 'ctors;
                            }
                        }
                    }
                }
            }
            // Importers, and the rest of this module, see only the marks.
            let ti = &mut self.g.tys[tid.0 as usize];
            ti.positive = params.iter().map(|p| p.polarity == Some(ast::Polarity::Pos)).collect();
            ti.negative = params.iter().map(|p| p.polarity == Some(ast::Polarity::Neg)).collect();
        }
    }

    /// The polarity of the parameters of a group of types declared
    /// together, as soon as their constructors are: the bodies checked
    /// before `phase_positivity` compare refinements inside them by it, so
    /// `Pair Nat (j~Nat, i < j)` is a `Pair Nat (j~Nat, i <= j)` as `(Nat,
    /// (j~Nat, i < j))` is a `(Nat, (j~Nat, i <= j))` (#554). An abstract
    /// type's marks are what the rest of the module sees.
    fn group_polarity(&mut self, sel: &Sel) {
        let tys: Vec<TyId> = sel
            .iter()
            .filter_map(|(_, s)| if let Some(Sym::Ty(t)) = s { Some(*t) } else { None })
            .filter(|t| !self.g.tys[t.0 as usize].is_abstract)
            .collect();
        self.polarity_fixpoint(&tys);
    }

    /// Parameter polarity (used for nested occurrences, e.g. `List Json`
    /// inside `Json`): start optimistic and compute a fixpoint. Which are
    /// strictly positive first, as which occur only negatively is worked
    /// out from it.
    fn polarity_fixpoint(&mut self, tys: &[TyId]) {
        for t in tys {
            if !self.g.tys[t.0 as usize].ctors.is_empty() {
                let np = self.g.arity_ty(*t);
                self.g.tys[t.0 as usize].positive = vec![true; np];
                self.g.tys[t.0 as usize].fixed = (0..np).map(|p| self.param_equation(*t, p).is_some()).collect();
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for t in tys {
                let now = |el: &Self| (el.g.tys[t.0 as usize].positive.clone(), el.g.tys[t.0 as usize].fixed.clone());
                let before = now(self);
                self.compute_polarity(*t);
                if now(self) != before {
                    changed = true;
                }
            }
        }
        let own: Vec<TyId> = tys.iter().copied().filter(|t| !self.g.tys[t.0 as usize].ctors.is_empty()).collect();
        for t in &own {
            self.g.tys[t.0 as usize].negative = vec![true; self.g.arity_ty(*t)];
        }
        let mut changed = true;
        while changed {
            changed = false;
            for t in &own {
                let np = self.g.arity_ty(*t);
                let mut neg = vec![true; np];
                for c in &self.g.tys[t.0 as usize].ctors {
                    let fields = self.fields_with_eqs(*c);
                    for (p, slot) in neg.iter_mut().enumerate() {
                        let idx = np + fields.len() - 1 - p;
                        *slot &= fields.iter().all(|f| self.var_negative(f, idx, true));
                    }
                }
                if self.g.tys[t.0 as usize].negative != neg {
                    changed = true;
                    self.g.tys[t.0 as usize].negative = neg;
                }
            }
        }
    }

    fn compute_polarity(&mut self, tid: TyId) {
        {
            let tid = &tid;
            let np = self.g.arity_ty(*tid);
            let ctors = self.g.tys[tid.0 as usize].ctors.clone();
            if ctors.is_empty() {
                return; // abstract/builtin: declared polarity
            }
            let mut pos = vec![true; np];
            let mut fixed = self.g.tys[tid.0 as usize].fixed.clone();
            for c in &ctors {
                let fields = self.fields_with_eqs(*c);
                let n = fields.len();
                for t in &fields {
                    for (p, slot) in pos.iter_mut().enumerate() {
                        // Var index of parameter p at depth np + n
                        let idx = np + n - 1 - p;
                        if !self.var_positive(t, idx, true) {
                            *slot = false;
                        }
                        fixed[p] |= self.var_fixed(t, idx);
                    }
                }
            }
            self.g.tys[tid.0 as usize].positive = pos;
            self.g.tys[tid.0 as usize].fixed = fixed;
        }
    }

    /// A type equation of `tid` that mentions parameter `p`: one of its
    /// header's (with `None`), else the first of a constructor's. Such a
    /// parameter is invariant (SPEC §7.5): equal types have the same values
    /// at every place (§9.3), and a constructor's equation fixes the
    /// parameter for its values.
    pub fn param_equation(&self, tid: TyId, p: usize) -> Option<(Option<ConId>, super::tyeq::TyEq)> {
        let np = self.g.arity_ty(tid);
        let mentions = |q: &super::tyeq::TyEq, idx: usize| occurs_var(&q.lhs, idx) || occurs_var(&q.rhs, idx);
        // The header's are over the parameters.
        if let Some(q) = self.ty_teqs.get(&tid).and_then(|qs| qs.iter().find(|q| mentions(q, np - 1 - p))) {
            return Some((None, q.clone()));
        }
        self.g.tys[tid.0 as usize].ctors.iter().find_map(|c| {
            let teqs = self.con_teqs.get(c)?;
            // Over the type's parameters, then the constructor's fields.
            let idx = np + self.g.cons[c.0 as usize].fields.len() - 1 - p;
            teqs.iter().find(|q| mentions(q, idx)).map(|q| (Some(*c), q.clone()))
        })
    }

    /// Why parameter `p` of `tid` is fixed (`TyInfo::fixed`), as a clause
    /// that ends a sentence about it: the equation that mentions it, of the
    /// type or of one a field holds it in.
    pub fn fixed_by(&self, tid: TyId, p: usize) -> Option<Text> {
        let mut seen = vec![(tid, p)];
        let mut at = (tid, p);
        // The fields that hold it on the way to the equation.
        let mut held = Vec::new();
        loop {
            let (t, p) = at;
            if let Some((c, q)) = self.param_equation(t, p) {
                let by = match c {
                    Some(c) => text!("constructor `{}` of `{}` fixes its parameter with `{}`", self.named_con(c), self.named_ty(t), q.text),
                    None => text!("`{}` needs `{}`", self.named_ty(t), q.text),
                };
                held.push(by);
                return Some(held.joined(", and "));
            }
            let np = self.g.arity_ty(t);
            let (f, next) = self.g.tys[t.0 as usize].ctors.iter().find_map(|c| {
                let names = &self.g.cons[c.0 as usize].fields;
                let n = names.len();
                self.fields_with_eqs(*c).iter().zip(names.iter()).find_map(|(ft, f)| Some((f.0.clone(), self.fixing(ft, np + n - 1 - p, &seen)?)))
            })?;
            held.push(text!("field `{}` of `{}` holds it in {} `{}`", field_named(&f), self.named_ty(t), super::tyeq::article(&self.named_ty(next.0)), self.named_ty(next.0)));
            seen.push(next);
            at = next;
        }
    }

    /// The type, and its fixed parameter, that `t` holds variable `idx` in
    /// (`var_fixed`), other than those `seen`.
    fn fixing(&self, t: &Tm, idx: usize, seen: &[(TyId, usize)]) -> Option<(TyId, usize)> {
        if let Tm::TyConApp(t2, args) = t {
            let fixed = &self.g.tys[t2.0 as usize].fixed;
            let here = args.iter().enumerate().find(|(k, a)| fixed.get(*k).copied().unwrap_or(false) && occurs_var(a, idx) && !seen.contains(&(*t2, *k)));
            if let Some((k, _)) = here {
                return Some((*t2, k));
            }
        }
        let mut found = None;
        t.any_sub(|x, k| {
            found = self.fixing(x, idx + k, seen);
            found.is_some()
        });
        found
    }

    /// The types of constructor `c`'s fields as its `match` arms see them
    /// (SPEC §9.3): each over the type's parameters and all the fields,
    /// with the equations of the constructor and of its type put in. A
    /// variable an equation relates stands for the tuple of every type it
    /// equals, itself included, so each of them is where the variable is:
    /// `f~(t -> Int)` with `t == Bad` is `f~((t, Bad) -> Int)`.
    pub(super) fn fields_with_eqs(&self, c: ConId) -> Vec<Tm> {
        let ci = &self.g.cons[c.0 as usize];
        let n = ci.fields.len();
        let depth = self.g.arity_ty(ci.ty) + n;
        let mut eqs = Vec::new();
        for q in self.ty_teqs.get(&ci.ty).into_iter().flatten() {
            let up = |t: &Tm| crate::core::rename_free(t, 0, &|j| j + n);
            split_teq(&up(&q.lhs), &up(&q.rhs), &mut eqs);
        }
        for q in self.con_teqs.get(&c).into_iter().flatten() {
            split_teq(&q.lhs, &q.rhs, &mut eqs);
        }
        // The classes of equal types.
        let mut classes: Vec<Vec<Tm>> = Vec::new();
        for (a, b) in eqs {
            let find = |cs: &Vec<Vec<Tm>>, x: &Tm| cs.iter().position(|c| c.iter().any(|m| crate::core::tm_eq(m, x)));
            match (find(&classes, &a), find(&classes, &b)) {
                (Some(i), Some(j)) if i != j => {
                    let moved = classes.remove(i.max(j));
                    classes[i.min(j)].extend(moved);
                }
                (Some(_), Some(_)) => {}
                (Some(i), None) => classes[i].push(b),
                (None, Some(j)) => classes[j].push(a),
                (None, None) => classes.push(vec![a, b]),
            }
        }
        let mut tys = self.con_tys(c);
        classes.iter_mut().flatten().for_each(|t| *t = self.open_marks(t, &mut tys));
        ci.fields
            .iter()
            .enumerate()
            .map(|(i, f)| {
                let t = self.unfold_types(&crate::core::rename_free(&f.3, 0, &|j| j + (n - i)), depth, &mut Vec::new());
                let t = self.open_marks(&t, &mut tys);
                if classes.is_empty() { t } else { put_classes(&self.g, &t, 0, &classes, &mut Vec::new()) }
            })
            .collect()
    }

    /// `t`, over `depth` variables, with each definition in it that gives
    /// a type unfolded, wherever it is: an alias stands for its definition
    /// (SPEC §5.2), so `f~Takes` with `type Takes = f~(Bad -> Nat)` holds
    /// `Bad` to the left of an `->`. A definition that gives something else
    /// (a function a refinement calls) is left as it is. `open` holds the
    /// definitions being unfolded that can reach themselves: a recursive
    /// type function stuck on a variable is left as it is inside its own
    /// unfolding, so the unfolding ends; the checks take its arguments
    /// where its parameters put them (`def_polarity`).
    pub(super) fn unfold_types(&self, t: &Tm, depth: usize, open: &mut Vec<DefId>) -> Tm {
        if let Some(d) = crate::core::head_def(t) {
            let info = &self.g.defs[d.0 as usize];
            // A class's type is what an instance gives, not known while the
            // type is checked (SPEC §9.8): it is left as it is.
            if !open.contains(&d) && info.body.is_some() && crate::core::is_type_former(&info.ty) && self.g.assoc_def(d).is_none() {
                let v = force(&self.g, eval(&self.g, &self.g.id_env(depth), t));
                if !matches!(&v, Val::Neutral(Head::Def(e), _) if *e == d) {
                    let u = quote(&self.g, depth, &v);
                    let recursive = self.reaches_itself(d);
                    if recursive {
                        open.push(d);
                    }
                    let r = self.unfold_types(&u, depth, open);
                    if recursive {
                        open.pop();
                    }
                    return r;
                }
            }
        }
        t.map_sub(|x, k| self.unfold_types(x, depth + k, open))
    }

    /// The polarity of the parameters of `d`, a definition a type holds
    /// as a call left stuck by `unfold_types`: for each parameter, whether
    /// it is strictly positive, whether it occurs only negatively, and
    /// whether it is fixed (`var_fixed`), in what `d` gives (SPEC §5.2).
    /// Worked out as a type's parameters are,
    /// a fixpoint starting from both, over `d` and the recursive functions
    /// giving types that its body reaches, each call to one of them taken
    /// at the polarity found so far. Anything else promises nothing: a
    /// definition with no body, one giving no type, a class's type.
    pub(crate) fn def_polarity(&self, d: DefId) -> ParamPolarity {
        if let Some(p) = self.def_polarity.borrow().get(&d) {
            return p.clone();
        }
        let arity = |e: DefId| {
            let mut n = 0;
            let mut t = &self.g.defs[e.0 as usize].ty;
            while let Tm::Pi(_, _, _, _, b, _) = t {
                n += 1;
                t = b;
            }
            n
        };
        let open = |e: DefId| {
            let info = &self.g.defs[e.0 as usize];
            info.body.is_some() && crate::core::is_type_former(&info.ty) && self.g.assoc_def(e).is_none() && self.reaches_itself(e)
        };
        if !open(d) {
            let n = arity(d);
            return (vec![false; n], vec![false; n], vec![false; n]);
        }
        // `d` and the recursive functions giving types that it reaches
        // through functions giving types: only those are unfolded, so only
        // calls of those are left stuck.
        let mut group = vec![d];
        let mut seen = BTreeSet::from([d]);
        let mut k = 0;
        while k < group.len() {
            let mut out = Vec::new();
            if let Some(b) = &self.g.defs[group[k].0 as usize].body {
                crate::core::defs_in(b, &mut out);
            }
            for e in out {
                let info = &self.g.defs[e.0 as usize];
                if seen.insert(e) && info.body.is_some() && crate::core::is_type_former(&info.ty) {
                    group.push(e);
                }
            }
            k += 1;
        }
        group.retain(|e| *e == d || open(*e));
        // Each one's body, as `unfold_types` gives a call of it on its
        // parameters.
        let bodies: Vec<(usize, Tm)> = group
            .iter()
            .map(|e| {
                let n = arity(*e);
                let mut t = Tm::Def(*e);
                let mut ty = &self.g.defs[e.0 as usize].ty;
                let mut k = 0;
                while let Tm::Pi(_, m, i, _, b, _) = ty {
                    t = Tm::App(Rc::new(t), Rc::new(Tm::Var(n - 1 - k)), *i, *m, crate::core::Pos::NONE);
                    ty = b;
                    k += 1;
                }
                let mut tys = Vec::new();
                let mut kind = eval(&self.g, &crate::core::Env::new(), &self.g.defs[e.0 as usize].ty);
                while let Val::Pi(_, _, _, a, c, _) = force(&self.g, kind) {
                    kind = apply_closure(&self.g, &c, Val::var(tys.len()));
                    tys.push((*a).clone());
                }
                tys.truncate(n);
                (n, self.open_marks(&self.unfold_types(&t, n, &mut Vec::new()), &mut tys))
            })
            .collect();
        for ((n, _), e) in bodies.iter().zip(&group) {
            self.def_polarity.borrow_mut().insert(*e, (vec![true; *n], vec![true; *n], vec![false; *n]));
        }
        let mut changed = true;
        while changed {
            changed = false;
            for ((n, body), e) in bodies.iter().zip(&group) {
                let pos: Vec<bool> = (0..*n).map(|p| self.var_positive(body, n - 1 - p, true)).collect();
                let neg: Vec<bool> = (0..*n).map(|p| self.var_negative(body, n - 1 - p, true)).collect();
                let fixed: Vec<bool> = (0..*n).map(|p| self.var_fixed(body, n - 1 - p)).collect();
                let now = (pos, neg, fixed);
                if self.def_polarity.borrow().get(e) != Some(&now) {
                    changed = true;
                    self.def_polarity.borrow_mut().insert(*e, now);
                }
            }
        }
        self.def_polarity.borrow()[&d].clone()
    }

    /// The arguments of a call `t` with definition `d` at its head, each
    /// with whether `d` holds it strictly positively and whether only
    /// negatively (`def_polarity`).
    fn def_args<'t>(&self, d: DefId, t: &'t Tm) -> Vec<(&'t Tm, bool, bool)> {
        let (pos, neg, _) = self.def_polarity(d);
        let (_, args) = t.spine();
        args.into_iter()
            .enumerate()
            .map(|(k, a)| (&**a, pos.get(k).copied().unwrap_or(false), neg.get(k).copied().unwrap_or(false)))
            .collect()
    }

    /// The function giving a type, left stuck by `unfold_types`, whose
    /// argument holding `me` is why `t` fails `ty_positive`, if that
    /// (rather than an `->` or a type constructor) is the first reason.
    fn def_holder(&self, t: &Tm, me: TyId) -> Option<DefId> {
        // `Some(None)`: `t` fails for another reason first.
        fn go(el: &Elab, t: &Tm, me: TyId) -> Option<Option<DefId>> {
            if el.ty_positive(t, me) {
                return None;
            }
            match t {
                Tm::Pi(_, _, _, a, b, _) if !occurs_ty(a, me) => go(el, b, me),
                Tm::TyConApp(t2, args) if *t2 != me => {
                    let positive = el.g.tys[t2.0 as usize].positive.clone();
                    args.iter().enumerate().find_map(|(k, a)| if positive.get(k).copied().unwrap_or(false) { go(el, a, me) } else { occurs_ty(a, me).then_some(None) })
                }
                Tm::Case(s, c) if !occurs_ty(s, me) => case_arms(c).find_map(|(_, b)| go(el, b, me)),
                Tm::App(..) => match t.spine().0 {
                    Tm::Def(d) => el.def_args(*d, t).into_iter().find_map(|(a, p, _)| if p { go(el, a, me) } else { occurs_ty(a, me).then_some(Some(*d)) }),
                    _ => Some(None),
                },
                _ => Some(None),
            }
        }
        go(self, t, me).flatten()
    }

    /// The first definition in `t`, over `depth` variables, that gives a
    /// type in which `me` isn't strictly positive once unfolded.
    fn hiding_def(&self, t: &Tm, depth: usize, me: TyId) -> Option<DefId> {
        // An inline refinement has no name to give.
        if let Some(d) = crate::core::head_def(t).filter(|d| !crate::core::is_anon_alias(&self.g, *d)) {
            let u = self.unfold_types(t, depth, &mut Vec::new());
            if crate::core::head_def(&u) != Some(d) && !self.ty_positive(&u, me) {
                return Some(d);
            }
        }
        let mut found = None;
        t.any_sub(|x, k| {
            found = self.hiding_def(x, depth + k, me);
            found.is_some()
        });
        found
    }

    /// Does definition `d`'s body reach `d` through the definitions it
    /// mentions?
    fn reaches_itself(&self, d: DefId) -> bool {
        let mut seen = BTreeSet::new();
        let mut stack = vec![d];
        while let Some(x) = stack.pop() {
            let mut out = Vec::new();
            if let Some(b) = &self.g.defs[x.0 as usize].body {
                crate::core::defs_in(b, &mut out);
            }
            for y in out {
                if y == d {
                    return true;
                }
                if seen.insert(y) {
                    stack.push(y);
                }
            }
        }
        false
    }

    /// The types of the module's types that hold each other, each group
    /// a strongly connected component of "has a field that mentions".
    /// The edges are found from the types each field mentions, so the
    /// time is the fields' size, not that times the module's types (#926).
    fn type_groups(&self, tys: &[TyId], fields: &HashMap<TyId, Vec<Vec<Tm>>>) -> TypeGroups {
        let at: HashMap<TyId, usize> = tys.iter().enumerate().map(|(k, t)| (*t, k)).collect();
        let mut recursive = HashSet::new();
        let edges: Vec<Vec<usize>> = tys
            .iter()
            .map(|from| {
                let mut named = Vec::new();
                fields[from].iter().flatten().for_each(|t| tys_in(t, &mut named));
                let mut to: Vec<usize> = named.iter().filter_map(|t| at.get(t).copied()).collect();
                to.sort_unstable();
                to.dedup();
                if named.contains(from) {
                    recursive.insert(*from);
                }
                to
            })
            .collect();
        let mut group = HashMap::new();
        for (g, members) in super::order::sccs(&edges).into_iter().enumerate() {
            if members.len() > 1 {
                recursive.extend(members.iter().map(|k| tys[*k]));
            }
            group.extend(members.into_iter().map(|k| (tys[k], g)));
        }
        TypeGroups { group, recursive }
    }

    /// Each constructor's field types with its equations put in
    /// (`fields_with_eqs`), by type.
    fn module_fields(&self, tys: &[TyId]) -> HashMap<TyId, Vec<Vec<Tm>>> {
        tys.iter().map(|t| (*t, self.g.tys[t.0 as usize].ctors.iter().map(|c| self.fields_with_eqs(*c)).collect())).collect()
    }

    /// Strict positivity of each type in the constructors of the types
    /// declared with it that hold each other (SPEC §5.2), its own
    /// included, with their equations put in. Gives the types that fail it.
    fn check_strict_positivity(
        &mut self,
        m: &ast::Module,
        ids: &[Option<Sym>],
        all: &HashMap<TyId, Vec<Vec<Tm>>>,
        groups: &TypeGroups,
    ) -> BTreeSet<TyId> {
        let mut rejected = BTreeSet::new();
        for (d, id) in m.decls.iter().zip(ids) {
            let Some(Sym::Ty(tid)) = id else { continue };
            let ctors = self.g.tys[tid.0 as usize].ctors.clone();
            let holder = self.named_ty(*tid);
            for (ci, c) in ctors.iter().enumerate() {
                let fields = self.g.cons[c.0 as usize].fields.clone();
                let n = fields.len();
                for (fi, (fname, _, _, written)) in fields.iter().enumerate() {
                    let t = &all[tid][ci][fi];
                    // The types of its group the field mentions (one it
                    // doesn't is positive in it): the type itself first,
                    // then the others in order.
                    let mut group = Vec::new();
                    tys_in(t, &mut group);
                    group.retain(|x| groups.group.get(x) == groups.group.get(tid));
                    group.sort_by_key(|x| (x != tid, *x));
                    group.dedup();
                    let Some(&me) = group.iter().find(|me| !self.ty_positive(t, **me)) else { continue };
                    let name = self.named_ty(me);
                    // Where the field's type is written, and in it what
                    // puts `me` where it isn't strictly positive.
                    let at = field_ty_ast(d, ci, fname).map_or(d.span, |e| self.positivity_blame(e, me, &decl_locals(d)));
                    let fname = field_named(fname);
                    let field = if me == *tid { text!("field `{fname}`") } else { text!("field `{fname}` of `{holder}`") };
                    let mut before = self.con_tys(*c);
                    before.truncate(self.g.arity_ty(*tid) + fi);
                    let whole = self.unfold_types(written, before.len(), &mut Vec::new());
                    let taker = self.marked_taker(&whole, &mut before, me, &self.g.tys[tid.0 as usize].params);
                    let diag = if let Some(a) = self.assoc_holder(t, me) {
                        Diagnostic::error("E0354", text!("`{name}` occurs in {field} as the argument of `{a}`, a type each instance gives, which may use it in a negative position"), at)
                            .with_help(text!("a recursive type can't hold a class's type at itself: the instance's type isn't known while `{name}` is checked; write that type in the field"))
                    } else if let Some(f) = self.param_holder(t, me, &self.g.tys[tid.0 as usize].params.clone(), n) {
                        Diagnostic::error("E0354", text!("`{name}` occurs in {field} as an argument of `{f}`, a parameter, which may use it in a negative position"), at)
                            .with_help(text!("a recursive type may appear only directly or as an argument of a type that holds only values of it, like `{}`; `{f}` could be any type constructor, unless its kind says that it only holds values of its argument: `{}`", self.prelude_named("List"), self.prelude_example(&text!("{f}~(+Type -> Type)"), true)))
                    } else if let Some(f) = self.def_holder(t, me) {
                        let f = self.named_def(f);
                        Diagnostic::error("E0354", text!("`{name}` occurs in {field} as an argument of `{f}`, which may use it in a negative position"), at)
                            .with_help(text!("a recursive type may appear only where it is strictly positive; `{f}` uses that parameter to the left of an `->`"))
                    } else { match self.unmarked_holder(t, me) {
                        // Inside a type constructor that doesn't promise positivity.
                        Some(h) => {
                            let hi = &self.g.tys[h.0 as usize];
                            let hname = self.named_ty(h);
                            let diag = Diagnostic::error("E0354", text!("`{name}` occurs in {field} as an argument of `{hname}`, which may use it in a negative position"), at);
                            if !hi.is_abstract {
                                diag.with_help(text!("a recursive type may appear only where it is strictly positive; `{hname}` uses that parameter to the left of an `->`"))
                            } else {
                                let diag = diag.with_note(text!("a recursive type may appear only directly or in a parameter marked `+`, and `{hname}`'s parameter has no mark"));
                                if self.can_change(&hi.module) {
                                    diag.with_help(text!("`{hname}`'s module can mark it `+` if `{hname}` only holds values of it"))
                                } else {
                                    diag
                                }
                            }
                        }
                        None if taker.is_some() => {
                            let f = taker.unwrap();
                            Diagnostic::error("E0354", text!("`{name}` occurs in {field} as an argument of `{f}`, whose kind says `-`: it takes values of it"), at)
                                .with_help(text!("a recursive type may be an argument only of a type constructor that holds values of it: `{}`", self.prelude_example(&text!("{f}~(+Type -> Type)"), true)))
                        }
                        None if me == *tid => Diagnostic::error("E0354", text!("`{name}` occurs in a negative position in {field}"), at)
                            .with_help(text!("a type may not appear to the left of `->` in its own constructors; this would make the logic inconsistent")),
                        None => Diagnostic::error("E0354", text!("`{name}` occurs in a negative position in {field}"), at)
                            .with_help(text!("`{name}` holds `{holder}`, so it may not appear to the left of `->` in `{holder}`'s constructors, as in its own; this would make the logic inconsistent")),
                    }};
                    // The field's type as written, its definitions
                    // unfolded, doesn't show it: the constructor's
                    // equations do.
                    let depth = self.g.arity_ty(*tid) + fi;
                    // A definition in the field's type gives a type that fails.
                    let diag = match self.hiding_def(written, depth, me) {
                        Some(h) => diag.with_note(text!("field `{fname}`'s type is checked with `{}` unfolded to its definition", self.named_def(h))),
                        None => diag,
                    };
                    let written = self.unfold_types(written, depth, &mut Vec::new());
                    let diag = if group.iter().all(|me| self.ty_positive(&written, *me)) {
                        let texts: Vec<Text> =
                            self.ty_teqs.get(tid).into_iter().flatten().chain(self.con_teqs.get(c).into_iter().flatten()).map(|q| text!("`{}`", q.text)).collect();
                        let con = self.named_con(*c);
                        let s = if texts.len() == 1 { text!("s") } else { text!("") };
                        diag.with_note(text!("in a `match` arm for `{con}`, {} hold{s}, so `{name}` is in field `{fname}`'s type", texts.joined(", ")))
                    } else {
                        diag
                    };
                    self.err(diag);
                    rejected.insert(*tid);
                    rejected.insert(me);
                }
            }
        }
        rejected
    }

    /// Does variable `idx` occur in `t` only strictly positively (never to
    /// the left of an `->`)? `pos` is false under such an arrow.
    pub(super) fn var_positive(&self, t: &Tm, idx: usize, pos: bool) -> bool {
        match t {
            Tm::Var(i) => pos || *i != idx,
            Tm::Pi(_, _, _, a, b, _) => !occurs_var(a, idx) && self.var_positive(b, idx + 1, pos),
            Tm::TyConApp(t2, args) => {
                let positive = self.g.tys[t2.0 as usize].positive.clone();
                args.iter().enumerate().all(|(k, a)| {
                    if positive.get(k).copied().unwrap_or(false) {
                        self.var_positive(a, idx, pos)
                    } else {
                        !occurs_var(a, idx)
                    }
                })
            }
            // A function giving a type, left stuck, holds each argument
            // where its parameter puts it.
            Tm::App(..) if matches!(t.spine().0, Tm::Def(_)) => {
                let Tm::Def(d) = t.spine().0 else { unreachable!() };
                self.def_args(*d, t).into_iter().all(|(a, p, _)| if p { self.var_positive(a, idx, pos) } else { !occurs_var(a, idx) })
            }
            // A type constructor parameter applied (M25) promises nothing
            // about its argument.
            Tm::App(..) => {
                let (h, args) = t.spine();
                self.var_positive(h, idx, pos) && args.iter().all(|a| !occurs_var(a, idx))
            }
            // A type computed by a `match` or an `if` may be any of its arms.
            Tm::Case(s, c) => !occurs_var(s, idx) && case_arms(c).all(|(n, b)| self.var_positive(b, idx + n, pos)),
            // What holds a type constructor's values only holds it applied.
            Tm::Lam(_, _, _, b) => self.var_positive(b, idx + 1, pos),
            // Any other form promises nothing about what it holds.
            other => !occurs_var(other, idx),
        }
    }

    /// Does `t` hold variable `idx` in a parameter that a value fixes
    /// (`TyInfo::fixed`), at any depth? A position `var_positive` and
    /// `var_negative` both refuse is invariant already.
    pub(super) fn var_fixed(&self, t: &Tm, idx: usize) -> bool {
        let held = |a: &Tm, fixed: bool| if fixed { occurs_var(a, idx) } else { self.var_fixed(a, idx) };
        match t {
            Tm::Pi(_, _, _, a, b, _) => self.var_fixed(a, idx) || self.var_fixed(b, idx + 1),
            Tm::TyConApp(t2, args) => {
                let fixed = &self.g.tys[t2.0 as usize].fixed;
                args.iter().enumerate().any(|(k, a)| held(a, fixed.get(k).copied().unwrap_or(false)))
            }
            Tm::App(..) => {
                let (h, args) = t.spine();
                let fixed = match h {
                    Tm::Def(d) => self.def_polarity(*d).2,
                    _ => Vec::new(),
                };
                args.iter().enumerate().any(|(k, a)| held(a, fixed.get(k).copied().unwrap_or(false)))
            }
            Tm::Case(_, c) => case_arms(c).any(|(n, b)| self.var_fixed(b, idx + n)),
            Tm::Lam(_, _, _, b) => self.var_fixed(b, idx + 1),
            _ => false,
        }
    }

    /// Does variable `idx` occur in `t` only negatively (#511 `-`)? `pos` is
    /// the polarity of the current position.
    pub(super) fn var_negative(&self, t: &Tm, idx: usize, pos: bool) -> bool {
        match t {
            Tm::Var(i) => !pos || *i != idx,
            Tm::Pi(_, _, _, a, b, _) => self.var_negative(a, idx, !pos) && self.var_negative(b, idx + 1, pos),
            Tm::TyConApp(t2, args) => {
                let ti = &self.g.tys[t2.0 as usize];
                let (positive, negative) = (ti.positive.clone(), ti.negative.clone());
                args.iter().enumerate().all(|(k, a)| {
                    if positive.get(k).copied().unwrap_or(false) {
                        self.var_negative(a, idx, pos)
                    } else if negative.get(k).copied().unwrap_or(false) {
                        self.var_negative(a, idx, !pos)
                    } else {
                        !occurs_var(a, idx)
                    }
                })
            }
            Tm::App(..) if matches!(t.spine().0, Tm::Def(_)) => {
                let Tm::Def(d) = t.spine().0 else { unreachable!() };
                self.def_args(*d, t).into_iter().all(|(a, p, n)| {
                    if p {
                        self.var_negative(a, idx, pos)
                    } else if n {
                        self.var_negative(a, idx, !pos)
                    } else {
                        !occurs_var(a, idx)
                    }
                })
            }
            Tm::App(..) => {
                let (h, args) = t.spine();
                self.var_negative(h, idx, pos) && args.iter().all(|a| !occurs_var(a, idx))
            }
            Tm::Case(s, c) => !occurs_var(s, idx) && case_arms(c).all(|(n, b)| self.var_negative(b, idx + n, pos)),
            Tm::Lam(_, _, _, b) => self.var_negative(b, idx + 1, pos),
            other => !occurs_var(other, idx),
        }
    }

    /// The type constructor parameter (M25) applied to an argument holding
    /// `me`, by name: `f` in `kids~f (Rose f a)`. `t` is a field type under
    /// the type's parameters and the constructor's earlier fields.
    fn param_holder(&self, t: &Tm, me: TyId, params: &[(Name, Tm)], field: usize) -> Option<Text> {
        fn go(t: &Tm, me: TyId, depth: usize, params: &[(Name, Tm)], extra: usize) -> Option<Text> {
            match t {
                Tm::App(..) => {
                    let (h, args) = t.spine();
                    if let Tm::Var(i) = h {
                        if args.iter().any(|a| occurs_ty(a, me)) {
                            // Its level among the type's parameters, if it is one.
                            let lvl = (depth + extra).checked_sub(1 + i)?;
                            return params.get(lvl).map(|p| local_named(&p.0));
                        }
                    }
                    args.iter().find_map(|a| go(a, me, depth, params, extra))
                }
                Tm::Pi(_, _, _, a, b, _) => go(a, me, depth, params, extra).or_else(|| go(b, me, depth + 1, params, extra)),
                Tm::TyConApp(_, args) => args.iter().find_map(|a| go(a, me, depth, params, extra)),
                Tm::Case(_, c) => case_arms(c).find_map(|(n, b)| go(b, me, depth + n, params, extra)),
                _ => None,
            }
        }
        go(t, me, 0, params, params.len() + field)
    }

    /// A class's type (#133) at a type holding `me`: `Display.Options` in
    /// `List (Display.Options Tree)`.
    fn assoc_holder(&self, t: &Tm, me: TyId) -> Option<Text> {
        if let (Tm::Def(d), args) = t.spine() {
            if self.g.assoc_def(*d).is_some_and(|(_, _, n)| args.iter().take(n).any(|a| occurs_ty(a, me))) {
                return Some(self.named_def(*d));
            }
        }
        let mut found = None;
        t.any_sub(|x, _| {
            found = self.assoc_holder(x, me);
            found.is_some()
        });
        found
    }

    /// The type constructor that holds `me` in a parameter not known to be
    /// strictly positive, if that (rather than an `->`) is why `t` fails.
    fn unmarked_holder(&self, t: &Tm, me: TyId) -> Option<TyId> {
        match t {
            Tm::TyConApp(t2, args) if *t2 != me => {
                let positive = self.g.tys[t2.0 as usize].positive.clone();
                args.iter().enumerate().find_map(|(k, a)| {
                    if positive.get(k).copied().unwrap_or(false) {
                        self.unmarked_holder(a, me)
                    } else if occurs_ty(a, me) {
                        Some(*t2)
                    } else {
                        None
                    }
                })
            }
            Tm::Pi(_, _, _, a, b, _) if !occurs_ty(a, me) => self.unmarked_holder(b, me),
            Tm::Case(_, c) => case_arms(c).find_map(|(_, b)| self.unmarked_holder(b, me)),
            _ => None,
        }
    }

    /// The span to blame in `e`, a field's type as written, for `me` not
    /// being strictly positive in it (E0354): the occurrence of `me` to the
    /// left of an `->`, or in the argument of a type or function that may
    /// use it negatively, following the rules of `ty_positive`. `locals`
    /// are the declaration's parameters and fields, which may stand for
    /// any type. Where the text doesn't show it (an alias unfolded, an
    /// equation), the whole type.
    fn positivity_blame(&self, e: &Expr, me: TyId, locals: &[&str]) -> Span {
        let blamed = self.positivity_culprit(e, me, locals).unwrap_or(e);
        self.first_mention(blamed, me).map_or(blamed.span, |x| x.span)
    }

    /// Does `e`, a type as written, name the type constructor `me`?
    fn names_ty(&self, e: &Expr, me: TyId) -> bool {
        self.type_named(e, None) == Some(Sym::Ty(me))
    }

    /// The first place `e` names `me`, in the order of the text.
    fn first_mention<'e>(&self, e: &'e Expr, me: TyId) -> Option<&'e Expr> {
        if self.names_ty(e, me) {
            return Some(e);
        }
        // The parts that are types: not an `if`'s condition, a `match`'s
        // scrutinee or a refinement's predicates.
        let parts: Vec<&Expr> = match &e.kind {
            ExprKind::Arrow(_, a, b) | ExprKind::App(a, b) => vec![a, b],
            ExprKind::Refine(r) => r.types(),
            ExprKind::Own(x) => vec![x],
            ExprKind::Tuple(ts) | ExprKind::List(ts) => ts.iter().collect(),
            ExprKind::If(_, a, b) => vec![a, b],
            ExprKind::Match(_, arms) => arms.iter().map(|arm| &arm.body).collect(),
            _ => Vec::new(),
        };
        parts.into_iter().find_map(|x| self.first_mention(x, me))
    }

    /// The part of `e` that puts `me` where it isn't strictly positive, if
    /// the text shows one.
    fn positivity_culprit<'e>(&self, e: &'e Expr, me: TyId, locals: &[&str]) -> Option<&'e Expr> {
        self.first_mention(e, me)?;
        match &e.kind {
            ExprKind::Arrow(_, a, b) => if self.first_mention(a, me).is_some() { Some(a) } else { self.positivity_culprit(b, me, locals) },
            ExprKind::Refine(r) => match &r.arrow {
                Some((_, b)) if self.first_mention(&r.dom, me).is_none() => self.positivity_culprit(b, me, locals),
                Some(_) => Some(&r.dom),
                None => self.positivity_culprit(&r.dom, me, locals),
            },
            ExprKind::Own(x) => self.positivity_culprit(x, me, locals),
            ExprKind::Tuple(ts) => ts.iter().find_map(|t| self.positivity_culprit(t, me, locals)),
            ExprKind::If(_, a, b) => self.positivity_culprit(a, me, locals).or_else(|| self.positivity_culprit(b, me, locals)),
            ExprKind::Match(_, arms) => arms.iter().find_map(|arm| self.positivity_culprit(&arm.body, me, locals)),
            ExprKind::App(..) => {
                let mut args = Vec::new();
                let mut h = e;
                while let ExprKind::App(f, a) = &h.kind {
                    args.push(&**a);
                    h = f;
                }
                args.reverse();
                // Whether the head holds each argument strictly positively.
                let positive: Vec<bool> = match &h.kind {
                    _ if self.names_ty(h, me) => Vec::new(),
                    ExprKind::Var(n) if locals.contains(&n.as_str()) => Vec::new(),
                    _ => match self.named(h, None, true) {
                        Some(Sym::Ty(t)) => self.g.tys[t.0 as usize].positive.clone(),
                        Some(Sym::Def(d)) => {
                            // The explicit parameters', as the text gives them.
                            let (pos, _, _) = self.def_polarity(d);
                            let mut ty = &self.g.defs[d.0 as usize].ty;
                            let mut out = Vec::new();
                            let mut k = 0;
                            while let Tm::Pi(_, _, i, _, b, _) = ty {
                                if *i == Icit::Expl {
                                    out.push(pos.get(k).copied().unwrap_or(false));
                                }
                                ty = b;
                                k += 1;
                            }
                            out
                        }
                        _ => Vec::new(),
                    },
                };
                args.into_iter().enumerate().find_map(|(k, a)| {
                    if positive.get(k).copied().unwrap_or(false) {
                        self.positivity_culprit(a, me, locals)
                    } else {
                        self.first_mention(a, me).map(|_| a)
                    }
                })
            }
            _ => None,
        }
    }

    /// Does the type `me` occur in `t`, a field of one of its constructors,
    /// only strictly positively: never to the left of an `->`, however many
    /// (SPEC §3, #670)? The rule `var_positive` holds a parameter to.
    fn ty_positive(&self, t: &Tm, me: TyId) -> bool {
        match t {
            Tm::TyConApp(t2, args) if *t2 == me => args.iter().all(|a| !occurs_ty(a, me)),
            Tm::Pi(_, _, _, a, b, _) => !occurs_ty(a, me) && self.ty_positive(b, me),
            Tm::TyConApp(t2, args) => {
                let positive = self.g.tys[t2.0 as usize].positive.clone();
                args.iter().enumerate().all(|(k, a)| {
                    if positive.get(k).copied().unwrap_or(false) {
                        self.ty_positive(a, me)
                    } else {
                        !occurs_ty(a, me)
                    }
                })
            }
            Tm::App(..) if matches!(t.spine().0, Tm::Def(_)) => {
                let Tm::Def(d) = t.spine().0 else { unreachable!() };
                self.def_args(*d, t).into_iter().all(|(a, p, _)| if p { self.ty_positive(a, me) } else { !occurs_ty(a, me) })
            }
            Tm::App(..) => {
                let (h, args) = t.spine();
                self.ty_positive(h, me) && args.iter().all(|a| !occurs_ty(a, me))
            }
            // A type computed by a `match` or an `if` may be any of its arms.
            Tm::Case(s, c) => !occurs_ty(s, me) && case_arms(c).all(|(_, b)| self.ty_positive(b, me)),
            // What holds a type constructor's values only holds it applied.
            Tm::Lam(_, _, _, b) => self.ty_positive(b, me),
            Tm::TyCon(_) => true,
            // Any other form promises nothing about what it holds.
            other => !occurs_ty(other, me),
        }
    }

    fn phase_consts(&mut self, m: &ast::Module, sel: &Sel) {
        for &(k, ref id) in sel {
            self.declaring = *id;
            let d = &m.decls[k];
            let DeclKind::Const { name, value } = &d.kind else { continue };
            let Some(Sym::Def(did)) = id else { continue };
            self.g.fuel.set(DEFAULT_FUEL);
            let mut cx = Cx::default();
            let (mut t, ty) = self.infer(&mut cx, value);
            self.solve_deferred();
            if name.name == "main" && d.export != Export::No && !d.internal && self.root.as_deref() == Some(self.cur.as_str()) {
                t = self.check_main_const(t, &ty, name.span);
            }
            let tyt = quote(&self.g, 0, &ty);
            let tyt = crate::core::zonk_metas(&self.g, 0, &tyt);
            self.iface = self.iface_of(k, d, *id, super::exposed::Part::Type);
            self.check_exposed_type(&tyt, name.span);
            self.iface = None;
            let t = crate::core::zonk_metas(&self.g, 0, &t);
            let info = &mut self.g.defs[did.0 as usize];
            // A constant can't need its own value (#557): a type one
            // unfolds as an alias does.
            info.free = crate::core::is_type_former(&tyt);
            info.ty = tyt;
            info.body = Some(t);
        }
    }

    /// Bind clause `k`'s dictionary (`Ord a`, #615), an implicit parameter.
    fn bind_dict(&mut self, cx: &mut Cx, binders: &mut Vec<(Name, Mult, Icit, Tm)>, k: usize, e: &Expr) {
        let ty = self.elab_type(cx, e);
        let v = self.eval(cx, &ty);
        let name = format!("$d{k}");
        let m = self.dict_mult(&ty);
        cx.bind(&name, v, m);
        binders.push((Rc::from(name.as_str()), m, Icit::Impl, ty));
        self.mark_binders(cx, binders);
    }

    /// The last binder, a class clause's dictionary, says of the type
    /// constructors it is about what the class's kinds do.
    fn mark_binders(&mut self, cx: &mut Cx, binders: &mut [(Name, Mult, Icit, Tm)]) {
        let ty = cx.locals[cx.lvl() - 1].ty.clone();
        for l in self.mark_by_clause(cx, &ty, &|_, _| true) {
            binders[l].3 = self.local_kind(cx, l);
        }
    }

    /// Bind `name`, a class function's own type variable of kind `a`, or
    /// the dictionary of its own `clause`. The dictionary's type is given
    /// back; a variable's kind is read once what follows is elaborated,
    /// with the marks its clauses ask.
    pub(super) fn bind_own_var(&mut self, cx: &mut Cx, name: &str, a: Tm, av: Val, m: Mult, clause: bool) -> Option<Tm> {
        cx.bind(name, av.clone(), m);
        if clause {
            // Not the class's own parameters', which are its header's.
            self.mark_by_clause(cx, &av, &|cx, l| cx.locals[l].name.starts_with('\''));
        }
        let kind = !clause && matches!(self.force(&av), Val::Pi(..));
        (!kind).then_some(a)
    }

    /// The class clauses of the types `e` writes (#385), a parameter's or
    /// the result's type, that nothing in scope gives: implied clauses,
    /// each bound here as an implicit parameter, before the parameter `e`
    /// is the type of. `e` is elaborated as a trial to find them, once more
    /// for each found, since one may need another (`Ord (Seq.Elem s)` after
    /// `Seq s`).
    fn bind_implied(&mut self, cx: &mut Cx, binders: &mut Vec<(Name, Mult, Icit, Tm)>, inner: &mut Vec<usize>, e: &Expr) {
        for (name, ty) in self.implied_into(cx, e) {
            inner.push(binders.len());
            binders.push((name, self.dict_mult(&ty), Icit::Impl, ty));
        }
        // Each clause marks those it is about, once all are bound.
        for k in inner.clone() {
            let ty = cx.locals[k].ty.clone();
            for l in self.mark_by_clause(cx, &ty, &|_, _| true) {
                binders[l].3 = self.local_kind(cx, l);
            }
        }
    }

    /// A class's function's field type (`'a ~ Type -> {'$c0 ~ C a} -> x~A ->
    /// B`, as desugared): after its own type variables and clauses, the
    /// implied clauses of the rest (#385), as implicit parameters, so the
    /// field's type is the function's.
    fn member_type(&mut self, cx: &mut Cx, e: &Expr) -> Tm {
        if let ExprKind::Refine(r) = &e.kind {
            if let (Some(p), Some((None, rest))) = (&r.param, &r.arrow) {
                if p.name.starts_with('\'') {
                    let a = self.elab_type(cx, &r.dom);
                    let av = self.eval(cx, &a);
                    let clause = self.class_clause(&r.dom).is_some();
                    let m = if clause { self.dict_mult(&a) } else { Mult::Zero };
                    let a = self.bind_own_var(cx, &p.name, a, av, m, clause);
                    let b = self.member_type(cx, rest);
                    let a = a.unwrap_or_else(|| self.local_kind(cx, cx.lvl() - 1));
                    cx.pop();
                    return Tm::Pi(Rc::from(&p.name[1..]), m, Icit::Impl, Rc::new(a), Rc::new(b), Arrow::Fn);
                }
            }
        }
        let implied = self.implied_into(cx, e);
        let mut t = self.elab_type(cx, e);
        for (name, ty) in implied.into_iter().rev() {
            cx.pop();
            let m = self.dict_mult(&ty);
            t = Tm::Pi(name, m, Icit::Impl, Rc::new(ty), Rc::new(t), Arrow::Fn);
        }
        t
    }

    /// A class function's field type with its `own` and `ghost` parameters
    /// marked: the explicit parameters after its implicit type parameters,
    /// in order. An `own` parameter of a function type is that function,
    /// to call exactly once (§8.4), as in the function's signature.
    fn mult_params(&self, cx: &mut Cx, t: &Tm, mults: &[Mult]) -> Tm {
        let (x, m, i, a, b, o) = match t {
            Tm::Pi(x, m, i @ Icit::Impl, a, b, o) => (x, *m, i, a.clone(), b, o),
            Tm::Pi(x, m, i, a, b, o) if !mults.is_empty() => match mults[0] {
                Mult::Many => (x, *m, i, a.clone(), b, o),
                Mult::One => (x, Mult::One, i, self.action_type(cx, a).or_else(|| self.fn_type(cx, a)).map_or_else(|| a.clone(), Rc::new), b, o),
                m => (x, m, i, a.clone(), b, o),
            },
            _ => return t.clone(),
        };
        let rest = if *i == Icit::Impl { mults } else { &mults[1..] };
        let v = self.eval(cx, &a);
        cx.bind(x, v, Mult::Zero);
        let b = self.mult_params(cx, b, rest);
        cx.pop();
        Tm::Pi(x.clone(), m, *i, a, Rc::new(b), *o)
    }

    /// The implied clauses of the type `e` (#385), each bound in `cx` as a
    /// dictionary: their names and types, each over the locals before it.
    pub fn implied_into(&mut self, cx: &mut Cx, e: &Expr) -> Vec<(Name, Tm)> {
        let mut out: Vec<(Name, Tm)> = Vec::new();
        if !self.names_type_with_clauses(e) {
            return out;
        }
        let mut bound: Vec<Val> = Vec::new();
        loop {
            let found = self.trial(|el| {
                let saved = el.type_dict_reqs.replace(Vec::new());
                let mut probe = cx.clone();
                let _ = el.elab_type(&mut probe, e);
                // Those found make the types of those that follow them
                // known (`Seq.Elem s` once `Seq s` is).
                el.solve_instances(false);
                let reqs = std::mem::replace(&mut el.type_dict_reqs, saved).unwrap_or_default();
                reqs.iter().find_map(|r| el.implied_clause(r, probe.lvl()))
            });
            let Some(ty) = found else { break };
            // Bound already and still not found: the dictionary in scope
            // doesn't serve it; it is wanted, and reported, as anywhere.
            let shown = format!("{ty:?}");
            if bound.iter().any(|b| format!("{:?}", quote(&self.g, cx.lvl(), b)) == shown) {
                break;
            }
            let v = self.eval(cx, &ty);
            let name: Name = Rc::from(format!("$i{}", cx.lvl()).as_str());
            cx.bind(&name, v.clone(), self.dict_mult(&ty));
            bound.push(v);
            out.push((name, ty));
        }
        out
    }

    /// Elaborate `fn name params -> result : constraints` into a context and Π-type.
    // The loop over binders also visits the result slot (`k == nb`).
    #[allow(clippy::needless_range_loop)]
    pub fn signature(&mut self, params: &[Ident], result: Option<&Ident>, cs: &[Constraint]) -> Sig {
        let vacuity = self.sig_vacuity.take();
        // A type written here is checked against its conditions with every
        // precondition known, wherever it is written (#136).
        let saved_defer = self.ty_cond_defer.replace(Vec::new());
        let saved_sig_types = std::mem::replace(&mut self.sig_types, true);
        let obligations_from = self.obligations.len();
        let marks_from = self.mark_wants.len();
        let mut cx = Cx::default();
        let mut binders = Vec::new();
        let mut declared: HashSet<String> = params.iter().map(|p| p.name.clone()).collect();
        if let Some(r) = result {
            declared.insert(r.name.clone());
        }
        let mut autos = Vec::new();
        // Class clauses (`Ord a`, #615): implicit parameters, the dictionaries.
        let class_clauses: Vec<&Expr> = cs
            .iter()
            .filter_map(|c| match c {
                Constraint::Pred(e) if self.class_clause(e).is_some() => Some(e),
                _ => None,
            })
            .collect();
        for c in cs {
            if let Constraint::Typed { ty, .. } = c {
                self.collect_free(&cx, ty, &declared, &mut autos);
            }
        }
        for e in &class_clauses {
            self.collect_free(&cx, e, &declared, &mut autos);
        }
        // A type equation's names are types too (#209).
        for c in cs {
            if let Constraint::Pred(e) = c {
                if self.teq_sides(cs, e).is_some() {
                    self.collect_free(&cx, e, &declared, &mut autos);
                }
            }
        }
        // A clause naming a parameter (`t~ghost Type, Parse t`, #161): its
        // dictionary comes right after the last parameter it names, so
        // the call's argument for that parameter decides it.
        let after: Vec<Option<usize>> =
            class_clauses.iter().map(|e| params.iter().rposition(|p| mentions_free(e, &p.name))).collect();
        for a in &autos {
            // Applied to arguments (`f a`), it is a type constructor (M25).
            let arity = cs
                .iter()
                .filter_map(|c| match c {
                    Constraint::Typed { ty, .. } => Some(super::classes::applied_arity(ty, a)),
                    _ => None,
                })
                .max()
                .unwrap_or(0);
            let mv = if arity == 0 {
                self.fresh_meta(&cx)
            } else {
                let sp = Span { start: 0, end: 0 };
                let ty = |sp| Expr { kind: ExprKind::Con("Type".into()), span: sp };
                let mut kind = ty(sp);
                for _ in 0..arity {
                    kind = Expr { kind: ExprKind::Arrow(None, Box::new(ty(sp)), Box::new(kind)), span: sp };
                }
                self.elab_type(&mut cx, &kind)
            };
            let v = self.eval(&cx, &mv);
            cx.bind(a, v, Mult::Zero);
            binders.push((Rc::from(a.as_str()), Mult::Zero, Icit::Impl, mv));
        }
        for (k, e) in class_clauses.iter().enumerate() {
            if after[k].is_none() {
                self.bind_dict(&mut cx, &mut binders, k, e);
            }
        }
        // An instance's function (§9.8): its implied clauses come before
        // its parameters, whichever of them has the type: its head's are
        // its context's, and the others the class's field takes after its
        // own type variables and clauses. One whose type needs a parameter
        // comes right before the first that needs it, below.
        if self.inst_fn_sig {
            for e in params.iter().chain(result).filter_map(|p| Self::typed_constraint(cs, &p.name)).map(|(e, _)| e) {
                self.bind_implied(&mut cx, &mut binders, &mut Vec::new(), e);
            }
        }
        let n_implicit = binders.len();
        let mut inner = Vec::new();
        // A refinement may mention a later parameter (#102): the parameter's
        // type is elaborated without its refinements here, and with them once
        // every parameter is in scope.
        let mut late_exprs: Vec<(usize, &Expr)> = Vec::new();
        for (k, p) in params.iter().enumerate() {
            if let Some((e, _)) = Self::typed_constraint(cs, &p.name) {
                self.bind_implied(&mut cx, &mut binders, &mut inner, e);
            }
            let (ty, mult) = match Self::typed_constraint_kw(cs, &p.name) {
                Some((e, m, kw)) if params[k + 1..].iter().any(|q| q.name != p.name && mentions_free(e, &q.name)) => {
                    late_exprs.push((binders.len(), e));
                    // Its names are indexed when it is elaborated in full.
                    let saved = (self.index_of.take(), self.index_all.take());
                    let ty = self.elab_type(&mut cx, &strip_refinements(e));
                    (self.index_of, self.index_all) = saved;
                    let mult = Self::mult_of(m);
                    let ty = if mult == Mult::One { self.own_param(&cx, ty, e.span, kw) } else { ty };
                    self.ghost_param(m, kw, e);
                    (ty, mult)
                }
                Some((e, m, kw)) => {
                    let ty = self.elab_type(&mut cx, e);
                    let mult = Self::mult_of(m);
                    let ty = if mult == Mult::One { self.own_param(&cx, ty, e.span, kw) } else { ty };
                    self.ghost_param(m, kw, e);
                    (ty, mult)
                }
                None => (self.fresh_meta(&cx), Mult::Many),
            };
            let v = self.eval(&cx, &ty);
            let l = cx.bind(&p.name, v, mult);
            cx.local_mut(l).param = Some(k);
            self.bound_at(&mut cx, l, p.span);
            binders.push((Rc::from(p.name.as_str()), mult, Icit::Expl, ty));
            for (j, e) in class_clauses.iter().enumerate() {
                if after[j] == Some(k) {
                    inner.push(binders.len());
                    self.bind_dict(&mut cx, &mut binders, j, e);
                }
            }
        }
        let mut late = Vec::new();
        for (b, e) in late_exprs {
            let full = self.elab_type(&mut cx, e);
            let nb = binders.len();
            // The same type as its base: unifying them solves what the
            // refinements' elaboration left open.
            let fv = self.eval(&cx, &full);
            let bv = self.eval(&cx, &rename_free(&binders[b].3, 0, &|i| i + (nb - b)));
            let _ = unify(&self.g, cx.lvl(), &fv, &bv);
            let full = crate::core::zonk_metas(&self.g, nb, &full);
            let mut free = std::collections::BTreeSet::new();
            free_vars(&full, 0, &mut free);
            let deps: Vec<usize> = free.iter().map(|i| nb - 1 - i).filter(|j| *j > b).collect();
            cx.local_mut(b).refined = Some(self.eval(&cx, &full));
            late.push(Late { binder: b, ty: full, deps, n: nb });
        }
        if let Some((e, _)) = result.and_then(|r| Self::typed_constraint(cs, &r.name)) {
            self.bind_implied(&mut cx, &mut binders, &mut inner, e);
        }
        let result_ty = match result.and_then(|r| Self::typed_constraint_kw(cs, &r.name)) {
            Some((e, m, kw)) => {
                let ty = self.elab_type(&mut cx, e);
                // A result is never erased.
                if m == ast::Mult::Ghost {
                    self.no_effect(m, kw, "a function's result", text!("a call's result is its value, never erased"), None);
                }
                // A result declared `own`: a function the caller uses
                // exactly once (§8.4); on another type it does nothing.
                if Self::mult_of(m) == Mult::One { self.own_type_at(&cx, ty, e.span, Some((kw, "a function's result"))) } else { ty }
            }
            // Not written: the same type at every call, so it may mention the
            // type parameters but not the values (`fib (x - 1) + fib (x - 2)`).
            None => self.fresh_meta_over_types(&cx),
        };
        let what = if result.is_some() { text!("a parameter or the result") } else { text!("a parameter") };
        self.stray_typings(&mut cx, cs, &|n| declared.contains(n), &|name| {
            Diagnostic::error("E0355", text!("`{}` is not {what}", verbatim(&name.name)), name.span)
                .with_help(text!("constraints can only give types to names in the header"))
        });
        // A parameter's or the result's typings after the first: their
        // refinements are preconditions and postconditions.
        let result_base = self.eval(&cx, &result_ty);
        let nb_here = binders.len();
        let rname_here = result.map(|r| r.name.as_str());
        let pnames: Vec<&str> = params.iter().map(|p| p.name.as_str()).collect();
        let extra = self.combine_typings(&mut cx, cs, &|cx, n| {
            if Some(n) == rname_here {
                return Some((nb_here, result_base.clone()));
            }
            let l = cx.lookup(n).filter(|_| pnames.contains(&n))?;
            Some((l, cx.locals[l].ty.clone()))
        });
        let deferred = std::mem::replace(&mut self.ty_cond_defer, saved_defer).unwrap_or_default();
        self.sig_types = saved_sig_types;
        // Type constructors named only in the signature have the marks it
        // asks of them.
        for l in self.mark_by_uses(&mut cx, marks_from, &|l| l < autos.len()) {
            binders[l].3 = self.local_kind(&cx, l);
        }
        // Types' equations on their parameters (#209): where a parameter's
        // type has one, at any depth, it holds (a value of it exists).
        let mut ty_givens = Vec::new();
        let mut ty_teqs = Vec::new();
        let nb_all = binders.len() + 1;
        for (k, b) in binders.iter().enumerate() {
            let v = eval(&self.g, &cx.env.prefix(k), &b.3);
            for (tid, args, q) in self.ty_teqs_in(k, &v) {
                let quoted = args.iter().map(|a| quote(&self.g, nb_all, a)).collect();
                let env = crate::core::Env::from(args);
                ty_givens.push((eval(&self.g, &env, &q.lhs), eval(&self.g, &env, &q.rhs), q.text.clone()));
                ty_teqs.push(super::tyeq::TypeTeq { tid, args: quoted, q });
            }
        }
        // Predicates may mention the result, so check them with it in scope.
        let rv = self.eval(&cx, &result_ty);
        let rname = result.map(|r| r.name.clone()).unwrap_or_else(|| "_result".to_string());
        let nb = binders.len();
        let rl = cx.bind(&rname, rv, Mult::Zero);
        if let Some(r) = result {
            self.bound_at(&mut cx, rl, r.span);
        }
        // Each name a constraint gives a type to (`x~Nat`) is a use of it.
        for c in cs {
            if let Constraint::Typed { name, .. } = c {
                if let Some(l) = cx.lookup(&name.name) {
                    self.index_local(&cx, l, name.span);
                }
            }
        }
        let mut preds = Vec::new();
        // Refinement-alias types on parameters (preconditions) and the result (postcondition).
        for k in 0..=nb {
            let (ty, span) = if k < nb {
                let span = params.iter().find(|p| *p.name == *binders[k].0).map(|p| p.span).unwrap_or_default();
                (binders[k].3.clone(), span)
            } else {
                (result_ty.clone(), result.map(|r| r.span).unwrap_or_default())
            };
            for (fact, text, alias, via) in self.alias_facts(&cx, k, &ty, Val::var(k)) {
                let tm = quote(&self.g, cx.lvl(), &fact);
                preds.push(Pred { tm, text, span, is_post: k == nb, alias: Some((k, alias)), via });
            }
        }
        for (k, t, at, span) in extra {
            for (fact, text, _, via) in self.alias_facts(&cx, at, &t, Val::var(k)) {
                let tm = quote(&self.g, cx.lvl(), &fact);
                preds.push(Pred { tm, text, span, is_post: k == nb, alias: None, via });
            }
        }
        // While the signature is elaborated, each condition is known to the
        // ones after it, so a call in one may rely on those before (M17);
        // the body gets its facts its own way, so these are dropped after.
        let facts_before = cx.facts.len();
        for p in &preds {
            let v = self.fact(&cx, &p.tm);
            cx.assume(v);
        }
        let mut hyps = Vec::new();
        let mut teqs = Vec::new();
        for c in cs {
            if let Constraint::Pred(e) | Constraint::Named(_, e) = c {
                if class_clauses.iter().any(|x| std::ptr::eq(*x, e)) {
                    continue;
                }
                let is_post = result.is_some_and(|r| mentions(e, &r.name));
                // A type equation (#209): the type checker's, never the prover's.
                if let (Constraint::Pred(_), Some((a, b))) = (c, self.teq_sides_at(&cx, e)) {
                    if is_post {
                        self.teq_promised(e, "a type equation can only be assumed, not promised");
                        continue;
                    }
                    if let Some((l, r)) = self.elab_teq(&mut cx, e, a, b) {
                        // Over the binders and the result, as the predicates are.
                        let (lv, rv) = (self.eval(&cx, &l), self.eval(&cx, &r));
                        let (lhs, rhs) = (quote(&self.g, cx.lvl(), &lv), quote(&self.g, cx.lvl(), &rv));
                        teqs.push(super::tyeq::TyEq { lhs, rhs, text: self.text_kept_as(&cx, &self.src_text(e.span), true), span: e.span });
                    }
                    continue;
                }
                let named = matches!(c, Constraint::Named(..));
                if let Constraint::Named(n, _) = c {
                    if is_post {
                        self.err(
                            Diagnostic::error("E0289", text!("`{}` names a postcondition; only preconditions are named", local_named(&n.name)), n.span)
                                .with_help(text!("name a precondition, to use it in the body with `have`")),
                        );
                    }
                    if let Some(bad) = super::expr::negative_forall(e, true) {
                        self.err(
                            Diagnostic::error("E0289", text!("this `forall` would have to be assumed where the function is called"), bad)
                                .with_label(text!("a `forall` before `implies` or under `{}`", self.prelude_named("not")))
                                .with_help(text!("make it a precondition of its own: `{}`", self.prelude_example("name: forall …", false))),
                        );
                    }
                    hyps.push((n.name.clone(), preds.len()));
                }
                if named {
                    self.forall_ok += 1;
                }
                let part = if is_post { super::exposed::Part::Post } else { super::exposed::Part::Pre };
                let p = self.in_part(part, |el| el.elab_pred(&mut cx, e, is_post));
                if named {
                    self.forall_ok -= 1;
                }
                let v = self.fact(&cx, &p.tm);
                cx.assume(v);
                preds.push(p);
            }
        }
        // The typings' calls, from the conditions (§7.1).
        let late_at: Vec<usize> = late.iter().map(|l| l.binder).collect();
        // A first typing at its name's level, unless it names a later
        // parameter; the others with every parameter in scope.
        let base = |n: &str, first: bool| cx.lookup(n).map(|l| if !first || late_at.contains(&l) { nb } else { l });
        let named = |k: usize| if k < nb { Some(binders[k].0.to_string()) } else { result.map(|r| r.name.clone()) };
        self.rely_on_typings(obligations_from, cs, &cx, &preds, &base, &named);
        // A precondition never mentions the result, which the body doesn't
        // bind; an unknown left open in one, elaborated with the result in
        // scope, is made not to depend on it, as a function type's
        // predicate's is (`forget_var`, #576).
        for p in preds.iter_mut().filter(|p| !p.is_post) {
            crate::core::forget_var(&self.g, cx.lvl(), &p.tm, rl);
            p.tm = crate::core::zonk_metas(&self.g, cx.lvl(), &p.tm);
        }
        // The types' conditions, from the preconditions only.
        cx.facts.truncate(facts_before);
        for p in preds.iter().filter(|p| !p.is_post) {
            let v = self.fact(&cx, &p.tm);
            cx.assume(v);
        }
        // Whether the preconditions can all hold (E0457).
        if let Some((kind, name, at)) = vacuity {
            let mut conds = vec![None; facts_before];
            conds.extend(preds.iter().filter(|p| !p.is_post).map(|p| Some(p.text.clone())));
            self.ask_vacuity(&cx, kind, &name, at, conds, None);
        }
        self.in_spec += 1;
        for d in deferred {
            self.oblige_deferred_cond(&cx, d);
        }
        self.in_spec -= 1;
        cx.facts.truncate(facts_before);
        cx.pop();
        // Where the result's type has one, it is wanted: with the
        // signature's equations and its parameters' types' assumed.
        let nb = binders.len();
        let saved_givens = std::mem::take(&mut self.givens);
        let env = cx.env.clone();
        let mut eqs: Vec<(Val, Val, Text)> = teqs.iter().map(|q| {
            let e = crate::core::push(&env, Val::var(nb));
            (eval(&self.g, &e, &q.lhs), eval(&self.g, &e, &q.rhs), q.text.clone())
        }).collect();
        eqs.extend(ty_givens.iter().cloned());
        // Its preconditions are known there too.
        for p in preds.iter().filter(|p| !p.is_post) {
            let v = self.stated(|| eval(&self.g, &crate::core::push(&env, Val::var(nb)), &p.tm));
            cx.assume(v);
        }
        self.assume_teqs_in(&mut cx, eqs);
        let rv = self.eval(&cx, &result_ty);
        for (tid, args, q) in self.ty_teqs_in(nb, &rv) {
            let at = result.map_or(Span::default(), |r| Self::typed_constraint(cs, &r.name).map_or(r.span, |(e, _)| e.span));
            self.want_type_teq(&cx, tid, &args, &q, at);
        }
        self.givens = saved_givens;
        cx.facts.truncate(facts_before);
        Sig { cx, binders, result: result_ty, n_implicit, preds, result_name: rname, hyps, late, inner, teqs, ty_teqs }
    }

    /// The preconditions of a signature's function parameters that relate
    /// their argument to another parameter: `k~(x~A -> B, pred … j … x …)`,
    /// explicit parameters counted. Termination reads one as a promise
    /// where `pred` is a membership (#102).
    /// With them, the promises whose predicate is a class's function at an
    /// instance not known yet (its dictionary is found later): their index,
    /// and the predicate's term over its number of binders, to be resolved
    /// to the instance's function then (`resolve_elem_preds`).
    pub fn elem_promises(&self, sig: &Sig) -> (Vec<ElemPromise>, Vec<(usize, Tm, usize)>) {
        let nb = sig.binders.len();
        let mut out = Vec::new();
        let mut pending = Vec::new();
        for b in (sig.n_implicit..nb).filter(|b| !sig.inner.contains(b)) {
            // The type and the number of binders it is over.
            let (ty, lvl) = match sig.late.iter().find(|l| l.binder == b) {
                Some(l) => (&l.ty, nb),
                None => (&sig.binders[b].3, b),
            };
            let Tm::Pi(_, _, Icit::Expl, dom, _, _) = ty else { continue };
            let (Tm::Def(alias), captured) = dom.spine() else { continue };
            let Some(preds) = self.alias_preds.get(alias) else { continue };
            for p in preds {
                // A class's function at a known instance: the instance's.
                let n = crate::core::max_var(&p.tm).map_or(0, |m| m + 1);
                let resolved = self.member_at_instance(n, &p.tm);
                let class_fn = resolved.is_none() && matches!(p.tm.head(), Tm::Def(d) if self.class_methods.contains(d));
                let tm = resolved.unwrap_or_else(|| p.tm.clone());
                for (pred, q, c, s) in pred_subject(&tm) {
                    // `Var(1 + q)` is the alias's captured local `captured.len() - 1 - q`.
                    let Some(cap) = captured.len().checked_sub(q + 1).and_then(|i| captured.get(i)) else { continue };
                    let Tm::Var(i) = &***cap else { continue };
                    let Some(level) = lvl.checked_sub(i + 1) else { continue };
                    let ix = |b| super::expl_index(sig.n_implicit, &sig.inner, b);
                    if let (Some(k), Some(j), true) = (ix(b), ix(level), level != b) {
                        if class_fn {
                            pending.push((out.len(), p.tm.clone(), n));
                        }
                        out.push(ElemPromise { k, j, pred, c, s });
                    }
                }
            }
        }
        (out, pending)
    }

    /// The promises whose predicate is a class's function, at the instance
    /// found since (`elem_promises`): that instance's function.
    pub fn resolve_elem_preds(&mut self) {
        let pending = std::mem::take(&mut self.elem_pending);
        for (d, i, t, n) in pending {
            match self.member_at_instance(n, &t).as_ref().map(|u| u.head()) {
                Some(Tm::Def(f)) => {
                    let f = *f;
                    if let Some(e) = self.specs.get_mut(&d).and_then(|s| s.elems.get_mut(i)) {
                        e.pred = f;
                    }
                }
                _ => self.elem_pending.push((d, i, t, n)),
            }
        }
    }

    /// The type variables (by level) of a signature's `own` parameters
    /// (`x~own a`, `xs~own List a`): in its body, each may be a resource,
    /// so a value of a type that mentions one is used exactly once (§8.4).
    fn own_tyvars(&self, sig: &Sig) -> Vec<usize> {
        if sig.cx.lvl() != sig.binders.len() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (k, (_, m, i, ty)) in sig.binders.iter().enumerate() {
            if *m != Mult::One || *i != Icit::Expl {
                continue;
            }
            let mut fv = std::collections::BTreeSet::new();
            free_vars(ty, 0, &mut fv);
            for j in fv.into_iter().filter_map(|i| k.checked_sub(1 + i)) {
                if matches!(self.force(&sig.cx.locals[j].ty), Val::Univ(_)) && !out.contains(&j) {
                    out.push(j);
                }
            }
        }
        out
    }

    pub fn pi_of(binders: &[(Name, Mult, Icit, Tm)], result: Tm) -> Tm {
        let mut t = result;
        for (n, m, i, ty) in binders.iter().rev() {
            t = Tm::Pi(n.clone(), *m, *i, Rc::new(ty.clone()), Rc::new(t), Arrow::Fn);
        }
        t
    }

    pub fn lam_of(binders: &[(Name, Mult, Icit, Tm)], body: Tm) -> Tm {
        let mut t = body;
        for (n, m, i, _) in binders.iter().rev() {
            t = Tm::Lam(n.clone(), *m, *i, Rc::new(t));
        }
        t
    }

    fn phase_signatures(&mut self, m: &ast::Module, sel: &Sel) -> HashMap<usize, Sig> {
        let mut sigs = HashMap::new();
        for &(k, ref id) in sel {
            self.declaring = *id;
            let d = &m.decls[k];
            let Some(Sym::Def(did)) = id else { continue };
            self.g.fuel.set(DEFAULT_FUEL);
            self.sig_inst = self.sig_inst_of(k);
            self.instance_sig = matches!(self.decl_origin.get(k), Some(super::classes::Origin::InstMember(_) | super::classes::Origin::InstType | super::classes::Origin::InstDict(_))).then_some(*did);
            self.inst_fn_sig = matches!(self.decl_origin.get(k), Some(super::classes::Origin::InstMember(_)));
            // An instance's function whose signature doesn't have the
            // class's shape (#225): the class's type.
            let mut class_ty = None;
            let sig = match &d.kind {
                DeclKind::Fn { name, params, result, constraints, partial, decreasing, body, test } => {
                    // A test may call `partial` code, as a `partial fn` may (§17).
                    let partial = &(*partial || *test);
                    let diags_before = self.diags.len();
                    // An instance's function without a signature of its own
                    // has the class's, asked about where the class declares it.
                    // A class's default (#338) has its class's function's.
                    if (!self.member_heads.contains_key(&k) || self.inst_refines.contains_key(&k)) && !self.default_decls.contains_key(&k) {
                        let explicit = params.iter().map(|p| local_named(&p.name)).collect();
                        self.sig_vacuity = Some((VacuityKind::Pre { params: explicit, lemma: false }, name.name.clone(), name.span));
                    }
                    self.iface = self.iface_of(k, d, *id, super::exposed::Part::Signature);
                    let mut sig = self.signature(params, result.as_ref(), constraints);
                    self.iface = None;
                    let sig_failed = self.diags.len() > diags_before;
                    if name.name == "main" && d.export != Export::No && !d.internal && self.root.as_deref() == Some(self.cur.as_str()) {
                        self.check_main(&sig, name.span);
                    }
                    if let Some(m) = head_meta(&sig.result) {
                        self.result_metas.insert(m, *did);
                    }
                    if d.export == Export::Transparent {
                        self.transparent.insert(*did);
                    }
                    // Parameters of a resource type are `own` whether or not it is written (#533).
                    for k in (sig.n_implicit..sig.binders.len()).filter(|k| !sig.inner.contains(k)) {
                        let b = &sig.binders[k];
                        if b.1 == Mult::Zero || !self.type_linear(&b.3) {
                            continue;
                        }
                        let name = b.0.to_string();
                        let span = params.iter().find(|p| p.name == name).map(|p| p.span).unwrap_or(d.span);
                        let pos = sig.cx.locals.iter().position(|l| *l.name == name);
                        let shown = match pos {
                            Some(pos) => {
                                sig.cx.local_mut(pos).mult = Mult::One;
                                let ty = sig.cx.locals[pos].ty.clone();
                                self.show_resource(&sig.cx, &ty)
                            }
                            None => text!("resource"),
                        };
                        sig.binders[k].1 = Mult::One;
                        self.resource_vars.insert((*did, name), (span, shown));
                    }
                    let builtin = is_builtin(body);
                    if builtin && self.never_known(*did) {
                        self.g.run_time_only.borrow_mut().insert(*did);
                    }
                    if builtin && !self.stdlib_mode {
                        self.err(Diagnostic::error(
                            "E0356",
                            text!("`__builtin` bodies are only allowed in the standard library"),
                            body.result.span,
                        ));
                    } else if builtin
                        && checkers_rt::builtins::symbol(&format!("{}.{}", self.cur, name.name)).is_none()
                        && !crate::native::ir::COMPILED.contains(&format!("{}.{}", self.cur, name.name).as_str())
                    {
                        self.err(
                            Diagnostic::error(
                                "E0361",
                                text!("the runtime has no builtin `{}`", verbatim(format!("{}.{}", self.cur, name.name))),
                                body.result.span,
                            )
                            .with_label(text!("no implementation in this `ckc`"))
                            .with_help(text!(
                                "add it to `rt/src/builtins/{}.rs`, or give `{}` a body in Checkers",
                                // One file per module, by its last part (`std.collection.bag`'s is `bag.rs`).
                                verbatim(self.cur.rsplit('.').next().unwrap_or_default()),
                                verbatim(&name.name)
                            )),
                        );
                    }
                    self.fn_meta.insert(
                        *did,
                        FnMeta {
                            name: name.name.clone(),
                            span: name.span,
                            partial: *partial,
                            decreasing: decreasing.is_some(),
                            is_fn: true,
                            member: self.member_heads.contains_key(&k) || self.default_decls.contains_key(&k),
                            params: params
                                .iter()
                                .zip(sig.binders.iter().skip(sig.n_implicit).filter(|b| b.2 == Icit::Expl))
                                .map(|(p, b)| (p.name.clone(), b.1, p.span))
                                .collect(),
                            n_implicit: sig.n_implicit,
                            inner: sig.inner.clone(),
                            builtin,
                            result: result.as_ref().map(|r| r.name.clone()),
                        },
                    );
                    let (elems, pending) = self.elem_promises(&sig);
                    self.elem_pending.extend(pending.into_iter().map(|(i, t, n)| (*did, i, t, n)));
                    self.specs.insert(
                        *did,
                        Spec {
                            preds: sig.preds.clone(),
                            n_binders: sig.binders.len(),
                            n_implicit: sig.n_implicit,
                            late: sig.late.clone(),
                            elems,
                            inner: sig.inner.clone(),
                            teqs: sig.teqs.clone(),
                            ty_teqs: sig.ty_teqs.clone(),
                            binder_names: sig.binders.iter().map(|b| b.0.clone()).collect(),
                            ..Default::default()
                        },
                    );
                    if self.inst_refines.contains_key(&k) {
                        self.refined_inst_fns.insert(*did);
                        class_ty = self.check_inst_refines(k, *did, d, &sig, sig_failed);
                    }
                    if *test && !sig_failed {
                        self.check_test_sig(*did, name, params, constraints, result.is_some(), &sig);
                    }
                    sig
                }
                DeclKind::Lemma { name, params, constraints, decreasing, .. } => {
                    // An instance's lemma has the class's statement.
                    if !self.member_heads.contains_key(&k) {
                        let explicit = params.iter().map(|p| local_named(&p.name)).collect();
                        self.sig_vacuity = Some((VacuityKind::Pre { params: explicit, lemma: true }, name.name.clone(), name.span));
                    }
                    self.iface = self.iface_of(k, d, *id, super::exposed::Part::Statement);
                    self.sig_lemma = true;
                    let sig = self.signature(params, None, constraints);
                    self.sig_lemma = false;
                    self.iface = None;
                    self.fn_meta.insert(
                        *did,
                        FnMeta {
                            name: name.name.clone(),
                            span: name.span,
                            is_fn: false,
                            decreasing: decreasing.is_some(),
                            params: params
                                .iter()
                                .zip(sig.binders.iter().skip(sig.n_implicit).filter(|b| b.2 == Icit::Expl))
                                .map(|(p, b)| (p.name.clone(), b.1, p.span))
                                .collect(),
                            n_implicit: sig.n_implicit,
                            inner: sig.inner.clone(),
                            ..Default::default()
                        },
                    );
                    // A lemma returns `Unit`; its content is the `ensures` clause.
                    let u = crate::core::unit_ty_tm(&self.g);
                    let rv = self.eval(&sig.cx, &sig.result);
                    let uv = self.unit();
                    let _ = unify(&self.g, sig.cx.lvl(), &rv, &uv);
                    let _ = u;
                    sig
                }
                _ => continue,
            };
            // A function's bounds, where its type is its signature's: found
            // at the module's end, once what its signature calls is known
            // (a bound `count 7 xs`, whose dictionary is found later).
            if matches!(d.kind, DeclKind::Fn { .. }) && class_ty.is_none() {
                self.pending_bounds.push((*did, sig.binders.clone(), sig.result.clone(), sig.preds.clone()));
            }
            let ty = class_ty.take().unwrap_or_else(|| Self::pi_of(&sig.binders, sig.result.clone()));
            self.g.defs[did.0 as usize].ty = ty;
            if let DeclKind::Fn { partial: true, .. } | DeclKind::Fn { test: true, .. } = &d.kind {
                self.g.defs[did.0 as usize].opaque = true;
            }
            // An instance's dictionary's implied clauses (#385), from its
            // head: found where it is used, after its context.
            if matches!(self.decl_origin.get(k), Some(super::classes::Origin::InstDict(_))) && !sig.inner.is_empty() {
                let tys = sig.inner.iter().map(|b| sig.binders[*b].3.clone()).collect();
                self.inst_implied.insert(*did, tys);
            }
            sigs.insert(k, sig);
        }
        self.sig_inst = None;
        self.instance_sig = None;
        self.inst_fn_sig = false;
        sigs
    }

    /// The types an instance gives for its class's types, known before its
    /// dictionary (`did`, declared by `d`) has a body: what reads one from it
    /// (`Seq.Elem Bits`, in a signature) computes it (`Globals::inst_types`).
    /// Elaborated as a trial, since the dictionary's body, which holds them,
    /// reports what is wrong with them; where something is, they aren't known.
    fn phase_instance_types(&mut self, d: &ast::Decl, did: DefId, sig: &Sig) {
        let given = super::order::types_given(d);
        if given.is_empty() {
            return;
        }
        self.g.fuel.set(DEFAULT_FUEL);
        let saved_givens = std::mem::take(&mut self.givens);
        let saved_fn = self.cur_fn.replace(did);
        let types = self.trial(|e| {
            let errors = e.diags.len();
            let mut cx = sig.cx.clone();
            let mut env = cx.env.to_vec();
            env.push(Val::var(cx.lvl()));
            e.assume_sig_teqs(sig, &mut cx, &crate::core::Env::from(env));
            let types: Vec<Tm> = given.iter().map(|t| e.check(&mut cx, t, &Val::Univ(0), false)).collect();
            e.solve_deferred();
            let types: Vec<Tm> = types.into_iter().map(|t| crate::core::zonk_metas(&e.g, 0, &Self::lam_of(&sig.binders, t))).collect();
            let mut unknown = HashSet::new();
            types.iter().for_each(|t| crate::core::metas_in(t, &mut unknown));
            let good = !e.diags[errors..].iter().any(|(_, d)| d.is_error()) && unknown.is_empty();
            good.then_some(types)
        });
        self.cur_fn = saved_fn;
        self.givens = saved_givens;
        if let Some(types) = types {
            self.g.inst_types.insert(did, types);
        }
    }

    /// Declaration `id` of this module, by qualified name, as unknowns
    /// made elaborating it are named (`Globals::meta_scope`).
    fn scope_label(&self, id: Option<Sym>) -> String {
        let name: &str = match id {
            Some(Sym::Def(d)) => &self.g.defs[d.0 as usize].name,
            Some(Sym::Ty(t)) => &self.g.tys[t.0 as usize].name,
            Some(Sym::Con(c)) => &self.g.cons[c.0 as usize].name,
            _ => "",
        };
        format!("{}.{name}", self.cur)
    }

    fn phase_bodies(&mut self, m: &ast::Module, sel: &Sel, mut sigs: HashMap<usize, Sig>, checks: bool) {
        for &(k, ref id) in sel {
            self.declaring = *id;
            let d = &m.decls[k];
            self.g.meta_scope(self.scope_label(*id).into());
            self.g.fuel.set(DEFAULT_FUEL);
            // A body's type equations hold in it alone (#209).
            self.givens.clear();
            // Completing (#626): only the body the cursor is in.
            if let Some((module, at)) = &self.completing {
                let here = *module == self.cur && d.span.start <= *at && *at <= d.span.end;
                if !here && matches!(d.kind, DeclKind::Fn { .. } | DeclKind::Lemma { .. }) {
                    continue;
                }
            }
            let diags_before = self.diags.len();
            match &d.kind {
                DeclKind::Fn { body, decreasing, .. } => {
                    let Some(Sym::Def(did)) = id else { continue };
                    let Some(mut sig) = sigs.remove(&k) else { continue };
                    if is_builtin(body) {
                        let name = format!("{}.{}", self.cur, self.g.defs[did.0 as usize].name);
                        self.g.defs[did.0 as usize].body = None;
                        self.g.defs[did.0 as usize].opaque = true;
                        let _ = name;
                        continue;
                    }
                    self.cur_fn = Some(*did);
                    self.module_fns.push(*did);
                    self.body_fns.push(*did);
                    let rty = self.eval(&sig.cx, &sig.result);
                    self.assume_pres(&mut sig);
                    // Type equations that can't all hold (#209): the body never runs.
                    if let Some((a, b)) = self.contradiction() {
                        self.err(Diagnostic::warning("W022", super::tyeq::never_runs(&a, &b), body.span).with_label(text!("no call can meet these type equations")));
                    } else {
                        // By their refinements: the prover's to say.
                        for f in self.teq_facts(sig.cx.lvl()) {
                            let says = super::tyeq::never_runs(&f.texts.0, &f.texts.1);
                            self.probe_teqs(&sig.cx, body.span, ProbeKind::Body, body.span, sig.cx.facts.len(), says);
                        }
                    }
                    let posts: Vec<Pred> = sig.preds.iter().filter(|p| p.is_post).cloned().collect();
                    let fname = self.named_def(*did);
                    // A test's postcondition, and its result's refinements,
                    // are checked by running it, never proved (§17).
                    let test = matches!(d.kind, DeclKind::Fn { test: true, .. });
                    let rty = if test { self.test_result_base(&rty) } else { rty };
                    // A class's function: each instance proves its postconditions (#615).
                    let checked = !posts.is_empty() && !self.class_methods.contains(did) && !test;
                    self.post_target =
                        checked.then(|| PostTarget { posts, func: fname, binders: sig.cx.env.to_vec(), result: sig.result_name.clone(), invariants: Vec::new() });
                    let _ = decreasing;
                    self.own_tyvars = self.own_tyvars(&sig);
                    self.fn_result = true;
                    let bt = self.check_block(&mut sig.cx, body, &rty, true);
                    self.fn_result = false;
                    self.post_target = None;
                    self.solve_deferred();
                    if let Some(asked) = self.type_defaults.get(&k).cloned() {
                        let t = self.eval(&sig.cx, &bt);
                        self.check_type_default(&mut sig.cx.clone(), &asked, t);
                    }
                    self.own_tyvars.clear();
                    for (f, name, span, cx, ty) in std::mem::take(&mut self.resources_to_show) {
                        let shown = self.show_resource(&cx, &ty);
                        self.resource_vars.insert((f, name), (span, shown));
                    }
                    self.report_unsolved_sig(*did, &sig, d.span);
                    // Dictionaries found after the body was checked (#615).
                    let full = crate::core::zonk_metas(&self.g, 0, &Self::lam_of(&sig.binders, bt));
                    // How often each variable is used isn't known where one
                    // name is two; a class's type's check is no code.
                    let is_type_check = self.type_checks.contains_key(&k) || self.type_defaults.contains_key(&k);
                    if !self.twice_in.contains(did) && !is_type_check {
                        crate::usage::check_fn(self, *did, &full);
                    }
                    // Nothing uses it: what is kept of it is its errors and
                    // obligations.
                    self.g.defs[did.0 as usize].body = (!is_type_check).then_some(full);
                    self.cur_fn = None;
                    // A class's default (#338): what its check in the class
                    // reports, a copy at an instance would repeat.
                    if let Some(key) = self.default_decls.get(&k) {
                        if self.diags[diags_before..].iter().any(|(_, d)| d.is_error()) {
                            self.failed_defaults.insert(key.clone());
                        }
                    }
                    if let Some(c) = self.default_copies.get(&k) {
                        let ds = self.diags.split_off(diags_before);
                        self.copy_diags.push((c.key.clone(), ds));
                    }
                }
                DeclKind::Lemma { name, lets, ensures, proof, .. } => {
                    let Some(Sym::Def(did)) = id else { continue };
                    let Some(mut sig) = sigs.remove(&k) else { continue };
                    self.cur_fn = Some(*did);
                    self.module_fns.push(*did);
                    self.assume_pres(&mut sig);
                    // A default's value's predicate, proved in the class.
                    if self.taken_checks.get(&name.name).is_some_and(|c| c.1 != "base" && !self.left_to_instances.contains(c)) {
                        self.cur_fn = None;
                        continue;
                    }
                    // A class's type's base type at an instance (#360).
                    if let Some((bases, x, own)) = self.class_type_bases_at.get(&name.name).cloned() {
                        if !self.class_type_base_holds(&sig.cx, &name.name, &bases, &x, own, ensures.span) || own {
                            self.cur_fn = None;
                            continue;
                        }
                    }
                    let ens = match self.lemma_stmts.remove(did) {
                        Some((cx, ens)) => {
                            sig.cx = cx;
                            ens
                        }
                        None => {
                            self.lemma_lets(&mut sig.cx, lets);
                            self.forall_ok += 1;
                            let ens = self.elab_pred(&mut sig.cx, ensures, false);
                            self.forall_ok -= 1;
                            self.solve_deferred();
                            ens
                        }
                    };
                    // A closed lemma whose statement can run is decided by
                    // running it (§7.2): its proof is never used. Where
                    // nothing fixes a type in it, that may not decide it.
                    let closed = self.closed_lemma(*did, &sig, &ens.tm, ensures.span);
                    let unfixed = closed.as_ref().is_some_and(|c| c.pres.iter().chain([&c.tm]).any(|t| self.unfixed(t)));
                    if let Some(mut c) = closed.filter(|_| proof.is_none() || !unfixed) {
                        if unfixed {
                            let goal = self.eval(&sig.cx, &ens.tm);
                            let text = self.text_marked(&sig.cx, sig.cx.lvl(), &ens.text, false, &[]);
                            c.open = Some(self.keep_obligation(&sig.cx, ensures.span, ObKind::Lemma { name: self.named_def(*did) }, text, goal));
                        }
                        if let Some(p) = proof {
                            let name = self.named_def(*did);
                            self.err(
                                Diagnostic::error("E0377", text!("lemma `{name}` is decided by running it, so it takes no proof"), p.span)
                                    .with_label(text!("this proof would never be used"))
                                    .with_help(text!("remove the proof: a lemma with no parameters whose statement can run is run, never proved")),
                            );
                        }
                        self.closed_lemmas.push(c);
                        self.cur_fn = None;
                        continue;
                    }
                    let goal = self.eval(&sig.cx, &ens.tm);
                    match proof {
                        None => {
                            let kind = match self.class_type_checks.get(&name.name) {
                                Some((n, g)) => {
                                    let cur = self.cur.clone();
                                    ObKind::ClassType { name: self.class_type_named(&cur, n).0, given: self.mark_written(&cur, g, true, &[]), base: None }
                                }
                                None => ObKind::Lemma { name: self.named_def(*did) },
                            };
                            let text = self.text_marked(&sig.cx, sig.cx.lvl(), &ens.text, false, &[]);
                            self.oblige(&sig.cx, ensures.span, kind, text, goal, None);
                        }
                        Some(block) => {
                            // Concluding a `forall` (#635): its variables are
                            // in scope in the proof, its premises facts.
                            let goal = self.intro_forall(&mut sig.cx, &ens.tm, goal);
                            let saved = self.proof_goal.replace((goal, ens.text.clone()));
                            let unit = self.unit();
                            self.in_proof += 1;
                            let _ = self.check_block(&mut sig.cx, block, &unit, true);
                            self.in_proof -= 1;
                            self.proof_goal = saved;
                            self.solve_deferred();
                        }
                    }
                    self.cur_fn = None;
                }
                _ => {}
            }
        }
        self.declaring = None;
        // A body's type equations hold in it alone (#209): not in what is
        // checked after it.
        self.givens.clear();
        self.g.fuel.set(DEFAULT_FUEL);
        // Once every body in the module is checked, every dictionary its
        // instances build is known (#225).
        if checks {
            self.class_call_obligations();
            self.alias_dict_obligations();
            self.distinct_cown_obligations();
            self.settled_metas = self.g.metas.borrow().len();
            for (cx, t, span) in std::mem::take(&mut self.pending_par) {
                self.check_par_component(&cx, &t, span);
            }
            self.check_eq_instances();
        }
        self.resolve_insts();
    }

    /// A lemma's statement (its `let`s and `ensures`), before any body, so a
    /// `have` may use a lemma declared later.
    fn phase_lemma_statements(&mut self, m: &ast::Module, sel: &Sel, sigs: &mut HashMap<usize, Sig>) {
        for &(k, ref id) in sel {
            self.declaring = *id;
            let d = &m.decls[k];
            let DeclKind::Lemma { name, lets, ensures, decreasing, .. } = &d.kind else { continue };
            let Some(Sym::Def(did)) = id else { continue };
            let Some(sig) = sigs.get(&k) else { continue };
            // A class's type's predicate at an instance whose type isn't its
            // base type (#360): reported by the base's check, not stated.
            if let Some((bases, x, _)) = self.class_type_bases_at.get(&name.name).cloned() {
                if !self.class_type_base_holds(&sig.cx, &name.name, &bases, &x, false, ensures.span) {
                    continue;
                }
            }
            self.g.fuel.set(DEFAULT_FUEL);
            self.sig_inst = self.sig_inst_of(k);
            self.instance_sig = matches!(self.decl_origin.get(k), Some(super::classes::Origin::InstMember(_) | super::classes::Origin::InstType | super::classes::Origin::InstDict(_))).then_some(*did);
            self.inst_fn_sig = matches!(self.decl_origin.get(k), Some(super::classes::Origin::InstMember(_)));
            let mut cx = sig.cx.clone();
            // Its type equations hold in its statement, as in its proof (#209).
            let saved_givens = std::mem::take(&mut self.givens);
            let mut env = cx.env.to_vec();
            env.push(Val::var(cx.lvl()));
            self.assume_sig_teqs(sig, &mut cx, &crate::core::Env::from(env));
            // The hypotheses are known while the conclusion is elaborated (M17).
            // They were elaborated with a (lemma-less) result in scope.
            let mut with_result = cx.clone();
            with_result.bind("_result", Val::Univ(0), Mult::Zero);
            let hyps: Vec<Val> = sig.preds.iter().map(|p| self.fact(&with_result, &p.tm)).collect();
            for v in hyps {
                cx.assume(v);
            }
            self.iface = self.iface_of(k, d, *id, super::exposed::Part::Statement);
            let lets_tm = self.lemma_lets(&mut cx, lets);
            let iface = self.iface.take();
            // The induction's measure (#76), over the parameters and `let`s;
            // kept over the parameters alone, the `let`s replaced by their values.
            let measure = decreasing.as_ref().map(|e| {
                let saved = self.cur_fn.replace(*did);
                let (comps, sized) = self.check_measure(&mut cx, e);
                self.solve_deferred();
                self.cur_fn = saved;
                let n = sig.binders.len();
                let comps = comps.iter().map(|t| quote(&self.g, n, &self.eval(&cx, t))).collect();
                ((comps, self.text_kept(&cx, &self.src_text(e.span)), e.span), sized)
            });
            let (measure, sized) = measure.unzip();
            // A lemma may conclude a `forall` (#635), positively.
            if let Some(bad) = super::expr::negative_forall(ensures, true) {
                self.err(
                    Diagnostic::error("E0289", text!("this lemma would have to show a `forall` false, which takes a value it fails for"), bad)
                        .with_label(text!("a `forall` before `implies` or under `{}`", self.prelude_named("not")))
                        .with_help(text!("conclude what holds of that value instead")),
                );
            }
            self.forall_ok += 1;
            self.iface = iface;
            let ens = self.elab_pred(&mut cx, ensures, true);
            self.iface = None;
            self.forall_ok -= 1;
            self.solve_deferred();
            self.givens = saved_givens;
            self.lemma_stmts.insert(*did, (cx, ens.clone()));
            let spec = Spec {
                preds: sig.preds.clone(),
                n_binders: sig.binders.len(),
                n_implicit: sig.n_implicit,
                lets: lets_tm,
                ensures: Some(ens),
                measure,
                sized: sized.unwrap_or_default(),
                late: sig.late.clone(),
                elems: Vec::new(),
                inner: sig.inner.clone(),
                teqs: sig.teqs.clone(),
                ty_teqs: sig.ty_teqs.clone(),
                binder_names: sig.binders.iter().map(|b| b.0.clone()).collect(),
            };
            self.specs.insert(*did, spec);
        }
        self.sig_inst = None;
        self.instance_sig = None;
        self.inst_fn_sig = false;
    }

    /// Elaborate a lemma's header `let`s into `cx`, returning their terms.
    fn lemma_lets(&mut self, cx: &mut Cx, lets: &[(ast::Pattern, Expr)]) -> Vec<Tm> {
        let mut out = Vec::new();
        for (p, e) in lets {
            self.in_spec += 1;
            let (t, ty) = self.infer(cx, e);
            self.in_spec -= 1;
            match &p.kind {
                ast::PatKind::Var(n) => {
                    let v = self.eval(cx, &t);
                    cx.define_by(n, ty, v, Mult::Zero, t.clone());
                    out.push(t);
                }
                _ => {
                    self.err(Diagnostic::error("E0357", text!("`let` in a lemma header binds a single name"), p.span));
                }
            }
        }
        out
    }

    /// The preconditions are facts in the body (§7.1).
    fn assume_pres(&mut self, sig: &mut Sig) {
        let mut env = sig.cx.env.to_vec();
        env.push(Val::var(sig.cx.lvl())); // the result slot; preconditions don't mention it
        let env = crate::core::Env::from(env);
        self.cur_hyps.clear();
        // Its type equations hold in the body (#209).
        self.givens.clear();
        let mut cx = sig.cx.clone();
        self.assume_sig_teqs(sig, &mut cx, &env);
        sig.cx = cx;
        for (k, p) in sig.preds.iter().enumerate().filter(|(_, p)| !p.is_post) {
            let v = self.stated(|| eval(&self.g, &env, &p.tm));
            if let Some((n, _)) = sig.hyps.iter().find(|(_, i)| *i == k) {
                self.cur_hyps.push((n.clone(), v.clone()));
            }
            sig.cx.assume(v);
        }
    }

    /// A signature's type equations, its own and its types' headers', as
    /// givens, and what they say of values facts in `cx`, with the
    /// dictionaries its own equations make the same (#209).
    fn assume_sig_teqs(&mut self, sig: &Sig, cx: &mut Cx, env: &crate::core::Env) {
        let mut eqs: Vec<(Val, Val, Text)> = sig.teqs.iter().map(|q| (eval(&self.g, env, &q.lhs), eval(&self.g, env, &q.rhs), q.text.clone())).collect();
        let written = eqs.clone();
        for t in &sig.ty_teqs {
            let at = crate::core::Env::from(t.args.iter().map(|a| eval(&self.g, env, a)).collect::<Vec<_>>());
            eqs.push((eval(&self.g, &at, &t.q.lhs), eval(&self.g, &at, &t.q.rhs), t.q.text.clone()));
        }
        self.assume_teqs_in(cx, eqs);
        let dicts = self.clause_dict_teqs(&sig.cx, &written);
        self.assume_dict_teqs(dicts);
    }

    /// Every function's `decreasing` measure, before any body, so calls to
    /// functions defined later can be checked against it (§5.3). A lemma's
    /// is checked with its statement, where its `let`s are in scope.
    fn phase_measures(&mut self, m: &ast::Module, sel: &Sel, sigs: &HashMap<usize, Sig>) {
        for &(k, ref id) in sel {
            self.declaring = *id;
            let d = &m.decls[k];
            let DeclKind::Fn { decreasing: Some(e), .. } = &d.kind else { continue };
            let (Some(Sym::Def(did)), Some(sig)) = (id, sigs.get(&k)) else { continue };
            self.g.fuel.set(DEFAULT_FUEL);
            let mut sig = Sig {
                cx: sig.cx.clone(),
                binders: sig.binders.clone(),
                result: sig.result.clone(),
                n_implicit: sig.n_implicit,
                preds: sig.preds.clone(),
                result_name: sig.result_name.clone(),
                hyps: sig.hyps.clone(),
                late: sig.late.clone(),
                inner: sig.inner.clone(),
                teqs: sig.teqs.clone(),
                ty_teqs: sig.ty_teqs.clone(),
            };
            self.cur_fn = Some(*did);
            self.assume_pres(&mut sig);
            let (comps, sized) = self.check_measure(&mut sig.cx, e);
            self.solve_deferred();
            let text = self.text_kept(&sig.cx, &self.src_text(e.span));
            // Over the binders alone, for native code (§8.9).
            if sig.cx.lvl() == sig.binders.len() {
                self.g.defs[did.0 as usize].measure = Some(comps.clone());
            }
            if let Some(spec) = self.specs.get_mut(did) {
                spec.measure = Some((comps, text, e.span));
                spec.sized = sized;
            }
            self.cur_fn = None;
        }
    }

    /// A measure: a `Nat` or a size, or a tuple of them compared
    /// lexicographically; and which of them are sizes.
    fn check_measure(&mut self, cx: &mut Cx, e: &Expr) -> (Vec<Tm>, Vec<bool>) {
        let items: Vec<&Expr> = match &e.kind {
            ExprKind::Tuple(items) => items.iter().collect(),
            _ => vec![e],
        };
        // For the prover: never compiled.
        self.in_proof += 1;
        let r = items.into_iter().map(|it| self.check_measure_part(cx, it)).unzip();
        self.in_proof -= 1;
        r
    }

    /// One part of a measure: a size (`size xs`) as it is, else a `Nat`;
    /// and whether it is a size.
    fn check_measure_part(&mut self, cx: &mut Cx, e: &Expr) -> (Tm, bool) {
        let sized = self.trial(|el| {
            let (_, ty) = el.infer(cx, e);
            el.is_size_ty(&ty)
        });
        if sized {
            return (self.infer(cx, e).0, true);
        }
        let n = self.nat();
        (self.check(cx, e, &n, false), false)
    }

    fn report_unsolved_sig(&mut self, did: DefId, sig: &Sig, span: Span) {
        let mut cx = Cx::default();
        for (n, m, _, t) in &sig.binders {
            let v = self.eval(&cx, t);
            // Unknown only for an error reported already (#627 c): a
            // dictionary not found.
            let unknowns = self.unknowns(cx.lvl(), &v);
            let blamed = !unknowns.is_empty() && unknowns.iter().all(|m| self.follows_error(m));
            if has_unsolved(&self.g, cx.lvl(), &v) && !blamed {
                let fname = self.named_def(did);
                self.err(
                    Diagnostic::error(
                        "E0203",
                        text!("cannot infer the type of `{}` in `{fname}`", local_named(n)),
                        span,
                    )
                    .with_help(text!("add a constraint such as `{}` to the header", self.prelude_example(&text!("{}~Nat", crate::core::mark(crate::core::Marked::Local, n)), true))),
                );
                return;
            }
            cx.bind(n, v, *m);
        }
    }
}

pub(super) fn is_builtin(b: &ast::Block) -> bool {
    b.stmts.is_empty() && matches!(&b.result.kind, ExprKind::Var(n) if n == "__builtin")
}

/// A type with the predicates of its refinements removed: `(x~a -> Bool,
/// p x)` is `(x~a -> Bool)`, the type a parameter has before the later
/// parameters its predicates mention are in scope (#102).
fn strip_refinements(e: &Expr) -> Expr {
    let go = |x: &Expr| Box::new(strip_refinements(x));
    let kind = match &e.kind {
        ExprKind::Refine(r) => ExprKind::Refine(Box::new(ast::RefineTy {
            param: r.param.clone(),
            own: r.own,
            dom: strip_refinements(&r.dom),
            arrow: r.arrow.as_ref().map(|(n, t)| (n.clone(), strip_refinements(t))),
            preds: Vec::new(),
        })),
        ExprKind::App(a, b) => ExprKind::App(go(a), go(b)),
        ExprKind::Arrow(m, a, b) => ExprKind::Arrow(*m, go(a), go(b)),
        ExprKind::Tuple(xs) => ExprKind::Tuple(xs.iter().map(strip_refinements).collect()),
        ExprKind::List(xs) => ExprKind::List(xs.iter().map(strip_refinements).collect()),
        ExprKind::Par(xs) => ExprKind::Par(xs.iter().map(strip_refinements).collect()),
        k => k.clone(),
    };
    Expr { kind, span: e.span }
}

/// Whether the type `e` mentions `name` where a refinement's own names
/// (`x` of `(x~Int -> Int, x >= 5)`) don't hide it.
pub(crate) fn mentions_free(e: &Expr, name: &str) -> bool {
    match &e.kind {
        ExprKind::Var(n) => n == name,
        ExprKind::Refine(r) => {
            if r.types().into_iter().take(1).any(|t| mentions_free(t, name)) {
                return true;
            }
            // The result type is in the parameter's scope; the predicates
            // in both names' scopes.
            let bound = r.binders();
            if r.param.as_ref().is_some_and(|p| p.name == name) {
                return false;
            }
            if r.arrow.as_ref().is_some_and(|(_, t)| mentions_free(t, name)) {
                return true;
            }
            !bound.iter().any(|b| b == name) && r.preds.iter().any(|p| mentions(p, name))
        }
        ExprKind::App(a, b) | ExprKind::Arrow(_, a, b) => mentions_free(a, name) || mentions_free(b, name),
        ExprKind::Tuple(v) | ExprKind::List(v) | ExprKind::Par(v) => v.iter().any(|x| mentions_free(x, name)),
        _ => mentions(e, name),
    }
}

/// Whether `name` occurs free in `e`, anywhere in it (a `match`, a
/// lambda, a block): a predicate mentioning a function's result is its
/// postcondition.
pub(super) fn mentions(e: &Expr, name: &str) -> bool {
    super::classes::mentions_var(e, name)
}

/// Does variable `idx` occur anywhere in `t`?
pub fn occurs_var(t: &Tm, idx: usize) -> bool {
    match t {
        Tm::Var(i) => *i == idx,
        _ => t.any_sub(|x, n| occurs_var(x, idx + n)),
    }
}

/// Does the type `me` occur anywhere in `t`?
/// The equations `a == b` holds between parts of its sides: a type's
/// arguments, a tuple's parts, a function's parameter and result (when the
/// result doesn't depend on it). A type constructor is injective, so `List
/// t == List Bad` says `t == Bad`.
fn split_teq(a: &Tm, b: &Tm, out: &mut Vec<(Tm, Tm)>) {
    // A type at its arguments: those it holds, then those applied to it.
    fn args(t: &Tm) -> Option<(TyId, Vec<Tm>)> {
        let (h, applied) = t.spine_cloned();
        let (id, held): (TyId, &[Tm]) = match h {
            Tm::TyCon(id) => (*id, &[]),
            Tm::TyConApp(id, xs) => (*id, xs),
            _ => return None,
        };
        Some((id, held.iter().cloned().chain(applied).collect()))
    }
    if let (Some((x, xs)), Some((y, ys))) = (args(a), args(b)) {
        if x == y && xs.len() == ys.len() {
            xs.iter().zip(&ys).for_each(|(p, q)| split_teq(p, q, out));
            return;
        }
    }
    match (a, b) {
        (Tm::Pi(_, _, _, a1, b1, _), Tm::Pi(_, _, _, a2, b2, _)) => {
            split_teq(a1, a2, out);
            let mut free = BTreeSet::new();
            crate::core::free_vars(b1, 0, &mut free);
            crate::core::free_vars(b2, 0, &mut free);
            if !free.contains(&0) {
                let down = |t: &Tm| crate::core::rename_free(t, 0, &|j| j - 1);
                split_teq(&down(b1), &down(b2), out);
            }
        }
        _ => out.push((a.clone(), b.clone())),
    }
}

/// `t`, under `k` binders inside the scope of `classes`, with each
/// variable of a class replaced by the tuple of the class's members, theirs
/// replaced in turn (except those of `open`, being replaced).
fn put_classes(g: &crate::core::Globals, t: &Tm, k: usize, classes: &[Vec<Tm>], open: &mut Vec<usize>) -> Tm {
    match t {
        Tm::Var(i) if *i >= k && !open.contains(&(i - k)) => {
            let x = Tm::Var(i - k);
            let Some(class) = classes.iter().find(|c| c.iter().any(|m| crate::core::tm_eq(m, &x))) else { return t.clone() };
            open.push(i - k);
            let parts = class.iter().map(|m| put_classes(g, m, 0, classes, open)).collect();
            open.pop();
            crate::core::rename_free(&crate::core::tuple_ty_tm(g, parts), 0, &|j| j + k)
        }
        _ => t.map_sub(|x, n| put_classes(g, x, k + n, classes, open)),
    }
}

/// The types of a module that hold each other (`Elab::type_groups`).
struct TypeGroups {
    /// Each type's strongly connected component of "has a field that
    /// mentions", by number.
    group: HashMap<TyId, usize>,
    /// The types that reach themselves through their fields: a cycle can't
    /// leave the module that declares it.
    recursive: HashSet<TyId>,
}

/// The type written for field `fname` of constructor `ci` of the type
/// `d` declares.
fn field_ty_ast<'d>(d: &'d ast::Decl, ci: usize, fname: &str) -> Option<&'d Expr> {
    match &d.kind {
        DeclKind::Enum { ctors, .. } => ctors.get(ci)?.constraints.iter().find_map(|c| match c {
            Constraint::Typed { name, ty, .. } if name.name == fname => Some(ty),
            _ => None,
        }),
        DeclKind::Record { fields, .. } => fields.iter().find(|f| f.name.name == fname).map(|f| &f.ty),
        _ => None,
    }
}

/// The names a type declaration binds: its parameters, its constructors'
/// parameters and its fields.
fn decl_locals(d: &ast::Decl) -> Vec<&str> {
    match &d.kind {
        DeclKind::Enum { params, ctors, .. } => params.iter().map(|p| p.name.name.as_str()).chain(ctors.iter().flat_map(|c| c.params.iter().map(|p| p.name.as_str()))).collect(),
        DeclKind::Record { params, fields, .. } => params.iter().map(|p| p.name.name.as_str()).chain(fields.iter().map(|f| f.name.name.as_str())).collect(),
        _ => Vec::new(),
    }
}

/// The type constructors `t` mentions (each where `occurs_ty` finds it),
/// added to `out`.
fn tys_in(t: &Tm, out: &mut Vec<TyId>) {
    if let Tm::TyCon(x) | Tm::TyConApp(x, _) = t {
        out.push(*x);
    }
    t.each_sub(|x, _| tys_in(x, out));
}

pub fn occurs_ty(t: &Tm, me: TyId) -> bool {
    matches!(t, Tm::TyCon(x) | Tm::TyConApp(x, _) if *x == me) || t.any_sub(|x, _| occurs_ty(x, me))
}

pub fn has_unsolved(g: &Globals, l: usize, v: &Val) -> bool {
    has_meta(&quote(g, l, v))
}

pub(super) fn decl_name(d: &ast::Decl) -> Option<&Ident> {
    match &d.kind {
        DeclKind::Fn { name, .. }
        | DeclKind::Lemma { name, .. }
        | DeclKind::Const { name, .. }
        | DeclKind::Enum { name, .. }
        | DeclKind::Record { name, .. }
        | DeclKind::Alias { name, .. }
        | DeclKind::Class { name, .. } => Some(name),
        DeclKind::Instance { .. } => None,
    }
}

/// The meta at the head of a term, if any.
fn head_meta(t: &Tm) -> Option<MetaId> {
    match t {
        Tm::Meta(m) => Some(*m),
        Tm::App(f, ..) => head_meta(f),
        _ => None,
    }
}

/// A term's head and its arguments.
/// A `match`'s arms, each with the number of binders it is under.
fn case_arms(c: &CaseTm) -> impl Iterator<Item = (usize, &Tm)> {
    let branches = c.branches.iter().map(|(_, n, b)| (*n, b));
    branches.chain(c.lits.iter().map(|(_, b)| (0, b))).chain(c.default.iter().map(|b| (0, b)))
}

/// `p` as a call `pred a0 a1 …` with the refinement's subject (`Var 0`) as
/// explicit argument `s` and a captured local (`Var (1 + q)`) as explicit
/// argument `c`: each such `(pred, q, c, s)` (#102).
fn pred_subject(p: &Tm) -> Vec<(DefId, usize, usize, usize)> {
    let mut h = p;
    let mut expl = Vec::new();
    while let Tm::App(f, a, i, _, _) = h {
        if *i == Icit::Expl {
            expl.push(&**a);
        }
        h = f;
    }
    expl.reverse();
    let Tm::Def(d) = h else { return Vec::new() };
    let mut out = Vec::new();
    for (s, x) in expl.iter().enumerate() {
        if !matches!(x, Tm::Var(0)) {
            continue;
        }
        for (c, e) in expl.iter().enumerate() {
            if let Tm::Var(e) = e {
                if *e >= 1 {
                    out.push((*d, e - 1, c, s));
                }
            }
        }
    }
    out
}

/// Is `e` `Type`? A class's members seen from another module have their
/// names resolved where the class is (`members_for_instance`), so there
/// `Type` is the universe's symbol (#198).
fn is_type_con(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Con(t) if t == "Type" || *t == Elab::sym_name(Sym::Univ))
}

/// The kind `name` is given among `cs` as a `ghost` parameter, if it is
/// one (#161): `Type`, `Type -> Type`, and so on.
pub(crate) fn ghost_kind<'c>(cs: &'c [Constraint], name: &str) -> Option<&'c Expr> {
    cs.iter().find_map(|c| match c {
        Constraint::Typed { name: n, mult: ast::Mult::Ghost, ty, .. } if n.name == name && is_kind(ty) => Some(ty),
        _ => None,
    })
}

/// Is `e` a kind: `Type`, `Type -> Type`, and so on?
pub(crate) fn is_kind(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Arrow(_, a, b) => is_kind(a) && is_kind(b),
        _ => is_type_con(e),
    }
}

/// How many types a kind takes, if each is a `Type` (`Type -> Type` takes
/// one); `None` for a kind taking a type constructor.
pub(crate) fn kind_arity(e: &Expr) -> Option<usize> {
    match &e.kind {
        ExprKind::Arrow(_, a, b) if is_type_con(a) => kind_arity(b).map(|n| n + 1),
        _ => is_type_con(e).then_some(0),
    }
}

/// The kind of a type taking `n` types, as written: `Type -> Type` for one.
pub(crate) fn kind_text(n: usize) -> Text {
    vec![text!("Type"); n + 1].joined(" -> ")
}

