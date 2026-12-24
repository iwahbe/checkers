//! What a declaration's interface names (§6 rule 2) is at least as visible
//! as the declaration: `export` > `internal` > private, `internal` only
//! within its package (E0374). A body may name anything its module sees;
//! only what importers see of a declaration is checked: a function's or
//! lemma's signature, a type's parameters' clauses and conditions and,
//! unless it is abstract, its fields and invariants, a class's functions'
//! signatures, lemmas' statements and types (their clauses, base types,
//! conditions and defaults), an alias's definition and a constant's type.

use super::classes::Origin;
use super::index::Target;
use super::*;
use crate::syntax::ast::Export;

/// The part of a declaration's interface being elaborated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    /// A function's parameters' and result's types, and its class clauses.
    Signature,
    Pre,
    Post,
    /// A lemma's statement.
    Statement,
    /// A type's fields' types.
    Fields,
    Invariant,
    /// A type's parameters' class clauses and conditions.
    Clause,
    /// An alias's definition.
    Definition,
    /// A constant's type.
    Type,
    /// A class's type's base type.
    Base,
    /// A class's type's condition on its values.
    Condition,
    /// A class's type's default.
    Default,
}

impl Part {
    fn text(self) -> Text {
        match self {
            Part::Signature => text!("signature"),
            Part::Pre => text!("precondition"),
            Part::Post => text!("postcondition"),
            Part::Statement => text!("statement"),
            Part::Fields => text!("fields"),
            Part::Invariant => text!("invariant"),
            Part::Clause => text!("class clause"),
            Part::Definition => text!("definition"),
            Part::Type => text!("type"),
            Part::Base => text!("base type"),
            Part::Condition => text!("condition"),
            Part::Default => text!("default"),
        }
    }
}

/// The declaration whose interface is being elaborated.
#[derive(Clone, Debug)]
pub struct Iface {
    /// The declaration: a function, lemma, type, alias or constant, or the
    /// class whose function or lemma `member` is.
    pub who: Target,
    pub member: Option<String>,
    pub vis: Vis,
    pub part: Part,
}

impl Elab {
    /// The interface of declaration `d` (`id`), the `k`th of the module,
    /// if it has one that is checked: it is `export` or `internal`, and it
    /// is not an instance's, nor made from a class's but for its functions
    /// and lemmas.
    pub fn iface_of(&self, k: usize, d: &ast::Decl, id: Option<Sym>, part: Part) -> Option<Iface> {
        let vis = Vis::of(d);
        if vis == Vis::Private {
            return None;
        }
        let origin = self.decl_origin.get(k).cloned().unwrap_or_default();
        let (who, member) = match (origin, id?) {
            (Origin::ClassMethod | Origin::ClassLemma, Sym::Def(did)) => {
                let name = &self.g.defs[did.0 as usize].name;
                let class = self.class_defs.values().find(|c| {
                    c.module == self.cur
                        && c.members.iter().any(|m| matches!(m, ast::ClassMember::Fn { name: n, .. } | ast::ClassMember::Lemma { name: n, .. } if *n.name == **name))
                })?;
                (Target::Ty(class.tid), Some(name.to_string()))
            }
            (Origin::Written, Sym::Def(did)) => (Target::Def(did), None),
            (Origin::Written, Sym::Ty(t)) => {
                // An abstract type's fields and invariants aren't shown;
                // the clauses and conditions on its parameters are.
                if d.export == Export::Abstract && part != Part::Clause {
                    return None;
                }
                (Target::Ty(t), None)
            }
            _ => return None,
        };
        Some(Iface { who, member, vis, part })
    }

    /// The interface of class `tid`'s type `member`, if the class is
    /// `export` or `internal`.
    pub fn class_type_iface(&self, tid: TyId, member: &str, part: Part) -> Option<Iface> {
        let (_, vis) = self.visibility(Target::Ty(tid))?;
        (vis != Vis::Private).then(|| Iface { who: Target::Ty(tid), member: Some(member.to_string()), vis, part })
    }

    /// Elaborate `f` as part `iface` of an interface, if there is one.
    pub fn in_iface<T>(&mut self, iface: Option<Iface>, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = std::mem::replace(&mut self.iface, iface);
        let r = f(self);
        self.iface = saved;
        r
    }

    /// The declarations a type expression `e` names, checked as part of
    /// the interface being elaborated, without elaborating it: a class's
    /// type's default, elaborated only at the instances that take it.
    pub fn check_exposed_expr(&mut self, e: &ast::Expr) {
        use crate::syntax::ast::ExprKind;
        let target = |s: Sym| match s {
            Sym::Def(d) => Some(Target::Def(d)),
            Sym::Ty(t) => Some(Target::Ty(t)),
            Sym::Con(c) => Some(Target::Con(c)),
            _ => None,
        };
        match &e.kind {
            ExprKind::Con(n) | ExprKind::Var(n) => {
                if let Some(t) = self.resolve(n, true).and_then(target) {
                    self.check_exposed(e.span, t);
                }
            }
            ExprKind::Field(x, name) => {
                let qualified = match &x.kind {
                    ExprKind::Var(q) => self.qualifier(q),
                    _ => None,
                };
                match qualified {
                    Some(m) => {
                        if let Some(t) = self.resolve_qualified(&m, &name.name, true).and_then(target) {
                            self.check_exposed(name.span, t);
                        }
                    }
                    None => self.check_exposed_expr(x),
                }
            }
            ExprKind::App(a, b) | ExprKind::Arrow(a, b) | ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                self.check_exposed_expr(a);
                self.check_exposed_expr(b);
            }
            ExprKind::Tuple(v) | ExprKind::List(v) => v.iter().for_each(|x| self.check_exposed_expr(x)),
            ExprKind::Neg(x) | ExprKind::Own(x) | ExprKind::InstType(_, x) => self.check_exposed_expr(x),
            ExprKind::Refine(r) => {
                for t in r.types() {
                    self.check_exposed_expr(t);
                }
            }
            _ => {}
        }
    }

    /// Elaborate `f` as part `part` of the interface being elaborated, if
    /// one is.
    pub fn in_part<T>(&mut self, part: Part, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.iface.as_ref().map(|i| i.part);
        let keep = saved == Some(Part::Statement);
        if let Some(i) = self.iface.as_mut().filter(|_| !keep) {
            i.part = part;
        }
        let r = f(self);
        if let (Some(i), Some(p)) = (self.iface.as_mut(), saved) {
            i.part = p;
        }
        r
    }

    /// Who sees `t` outside its module, and its module; `None` for what no
    /// module declares by name (an instance's function, a compiler's).
    pub fn visibility(&self, t: Target) -> Option<(Name, Vis)> {
        let (home, name, ty_ns, sym) = match t {
            Target::Def(d) => {
                let info = &self.g.defs[d.0 as usize];
                (info.module.clone(), info.name.clone(), false, Sym::Def(d))
            }
            Target::Ty(t) => {
                let info = &self.g.tys[t.0 as usize];
                (info.module.clone(), info.name.clone(), true, Sym::Ty(t))
            }
            Target::Con(c) | Target::Field(c, _) => {
                let info = &self.g.cons[c.0 as usize];
                (self.g.tys[info.ty.0 as usize].module.clone(), info.name.clone(), false, Sym::Con(c))
            }
            Target::Univ => return None,
        };
        let mi = self.modules.get(&*home)?;
        let all = if ty_ns { &mi.types } else { &mi.values };
        if all.get(&*name) != Some(&sym) {
            return None;
        }
        let vis = if mi.shows(&name, ty_ns, false) {
            Vis::Public
        } else if mi.is_internal(&name, ty_ns) {
            Vis::Package
        } else {
            Vis::Private
        };
        Some((home, vis))
    }

    /// `t`, named at `span`: E0374 where the interface being elaborated
    /// is more visible than it.
    pub fn check_exposed(&mut self, span: Span, t: Target) {
        let Some(iface) = self.iface.clone() else { return };
        if span.start >= SYNTHETIC || iface.who == t {
            return;
        }
        let Some((home, vis)) = self.visibility(t) else { return };
        // Another package's declaration is named only where it is exported.
        if self.package_of(&home) != self.package_of(&self.cur) {
            return;
        }
        let enough = |v: Vis| matches!((iface.vis, v), (Vis::Public, Vis::Public) | (Vis::Package, Vis::Public | Vis::Package) | (Vis::Private, _));
        if enough(vis) {
            return;
        }
        // A field read: reported only where its type is shown and
        // `abstract`; a type not shown is reported where it is named.
        if let Target::Field(c, _) = t {
            let ty = self.g.cons[c.0 as usize].ty;
            if !self.visibility(Target::Ty(ty)).is_some_and(|(_, v)| enough(v)) {
                return;
            }
        }
        let shown = vis;
        let subject = self.named_in_target(iface.who);
        let is = if iface.vis == Vis::Public { text!("exported") } else { text!("`internal`") };
        let part = iface.part.text();
        let verb = if iface.part == Part::Fields { text!("name") } else { text!("names") };
        let whose = match &iface.member {
            Some(m) => text!("the {part} of its `{}`", self.mark_written(&self.cur.clone(), m, false, &[])),
            None => text!("its {part}"),
        };
        let named = match t {
            Target::Con(c) => text!("the constructor `{}`", self.named_con(c)),
            _ => self.named_target(t),
        };
        let which = match shown {
            Vis::Package => text!("`internal` to the package"),
            _ => text!("private to `{}`", module_named(&home)),
        };
        let msg = text!("`{subject}` is {is}, but {whose} {verb} {named}, which is {which}");
        let label = if shown == Vis::Package { text!("`internal`") } else { text!("private") };
        let mut d = Diagnostic::error("E0374", msg, span).with_label(label);
        // Where the name is declared.
        let (at, decl_label) = match t {
            Target::Con(c) | Target::Field(c, _) if self.g.tys[self.g.cons[c.0 as usize].ty.0 as usize].is_abstract => {
                let ty = self.g.cons[c.0 as usize].ty;
                (Target::Ty(ty), text!("`{}` is declared `abstract` here", self.named_ty(ty)))
            }
            Target::Field(c, _) => (Target::Con(c), self.declared_label(iface.vis, shown)),
            t => (t, self.declared_label(iface.vis, shown)),
        };
        if let Some((m, sp)) = self.decl_at.get(&at).cloned() {
            let sp = self.real_span(&m, sp);
            if sp.end > sp.start {
                d = d.with_secondary_in(m, sp, decl_label);
            }
        }
        d = d.with_help(self.exposed_help(&iface, t, shown));
        self.err(d);
    }

    fn declared_label(&self, of: Vis, named: Vis) -> Text {
        match (of, named) {
            (_, Vis::Package) => text!("declared `internal` here"),
            (Vis::Package, _) => text!("declared here, without `internal`"),
            _ => text!("declared here, without `export`"),
        }
    }

    /// The `help:` of an E0374: show the declaration named, or hide the
    /// one whose interface names it.
    fn exposed_help(&self, iface: &Iface, t: Target, shown: Vis) -> Text {
        let mark = if iface.vis == Vis::Public { text!("export") } else { text!("internal") };
        let mark_it = |n: &Text| match (iface.vis, shown) {
            (Vis::Public, Vis::Package) => text!("export `{n}` instead of `internal`"),
            (Vis::Public, _) => text!("export `{n}`"),
            _ => text!("mark `{n}` `internal`"),
        };
        let subject = self.named_in_target(iface.who);
        // The other fix: the declaration naming it kept from importers.
        let hide = match (iface.who, &iface.member) {
            (Target::Ty(who), None) if matches!(iface.part, Part::Fields | Part::Invariant) => {
                let kw = if self.g.tys[who.0 as usize].is_record { text!("record") } else { text!("enum") };
                text!("make `{subject}` abstract (`{} abstract {kw} {subject}`)", if iface.vis == Vis::Public { text!("export") } else { text!("internal") })
            }
            _ if iface.vis == Vis::Public && shown == Vis::Package => text!("make `{subject}` `internal`"),
            _ => text!("make `{subject}` private"),
        };
        match t {
            Target::Ty(ty) => {
                let named = self.named_ty(ty);
                let info = &self.g.tys[ty.0 as usize];
                if self.class_defs.contains_key(&ty) || info.ctors.is_empty() {
                    text!("{}, or {hide}", mark_it(&named))
                } else {
                    let kw = if info.is_record { text!("record") } else { text!("enum") };
                    text!("{} (`{mark} abstract {kw} {named}` keeps its {} private), or {hide}", mark_it(&named), if info.is_record { text!("fields") } else { text!("constructors") })
                }
            }
            Target::Def(f) => {
                let named = self.named_def(f);
                if self.g.alias_subject.contains_key(&f) {
                    text!("{}, or {hide}", mark_it(&named))
                } else if iface.part == Part::Pre {
                    text!("{}, so callers can state it and prove it; its body stays sealed", mark_it(&named))
                } else {
                    text!("{} (its body stays sealed), or {hide}", mark_it(&named))
                }
            }
            Target::Con(c) | Target::Field(c, _) => {
                let ty = self.g.cons[c.0 as usize].ty;
                let named = self.named_ty(ty);
                // Its type is shown enough: only `abstract` hides it.
                let ty_shown = self.visibility(Target::Ty(ty)).is_some_and(|(_, v)| v == Vis::Public || v == Vis::Package && iface.vis == Vis::Package);
                if self.g.tys[ty.0 as usize].is_abstract && ty_shown {
                    text!("drop `abstract` from `{named}`, or {hide}")
                } else {
                    text!("{}, or {hide}", mark_it(&named))
                }
            }
            Target::Univ => hide,
        }
    }

    /// The type or the function `t`, by its name alone.
    fn named_in_target(&self, t: Target) -> Text {
        match t {
            Target::Def(d) => self.named_def(d),
            Target::Ty(t) => self.named_ty(t),
            Target::Con(c) | Target::Field(c, _) => self.named_con(c),
            Target::Univ => text!("Type"),
        }
    }

    /// `t` as a message names it, in backticks: a field by its type.
    fn named_target(&self, t: Target) -> Text {
        if let Target::Field(c, k) = t {
            let ty = self.g.cons[c.0 as usize].ty;
            let field = self.g.cons[c.0 as usize].fields.get(k).map(|f| field_named(&f.0)).unwrap_or_default();
            return text!("`{}`'s field `{field}`", self.named_ty(ty));
        }
        text!("`{}`", self.named_in_target(t))
    }

    /// Module `module`'s re-exports to every importer of declarations
    /// `internal` to its package (§6 rule 12): what each one's interface
    /// names (rule 2) must be exported, by its own module or by an `export
    /// import` of `module`. Otherwise E0374, at the name in the `export
    /// import`.
    pub fn check_reexported(&mut self, module: &str) {
        let Some(mi) = self.modules.get(module) else { return };
        let mut names: Vec<(String, bool, Sym, Span)> = mi
            .reexported_types
            .iter()
            .map(|(n, s)| (n, true, s))
            .chain(mi.reexported_values.iter().map(|(n, s)| (n, false, s)))
            .filter(|(n, ty_ns, _)| if *ty_ns { mi.exported_types.contains(*n) } else { mi.exported_values.contains(*n) })
            .filter_map(|(n, ty_ns, s)| Some((n.clone(), ty_ns, *s, *mi.reexported_at.get(&(n.clone(), ty_ns))?)))
            .collect();
        names.sort_by_key(|x| (x.3.start, x.1));
        let shown_by_module = |e: &Self, t: Target| {
            let sym = match t {
                Target::Def(d) => Sym::Def(d),
                Target::Ty(t) => Sym::Ty(t),
                Target::Con(c) | Target::Field(c, _) => Sym::Con(c),
                Target::Univ => return true,
            };
            let mi = &e.modules[module];
            mi.reexports_sym(sym, "").into_iter().any(|(n, ty_ns)| if ty_ns { mi.exported_types.contains(n) } else { mi.exported_values.contains(n) })
        };
        for (_, _, sym, at) in names {
            let who = match sym {
                Sym::Def(d) => Target::Def(d),
                Sym::Ty(t) => Target::Ty(t),
                // Its fields are its type's interface, so its type is what
                // it names (§6 rule 15).
                Sym::Con(c) => Target::Con(c),
                _ => continue,
            };
            let Some((home, Vis::Package)) = self.visibility(who) else { continue };
            if self.package_of(&home) != self.package_of(module) {
                continue;
            }
            let interface = match who {
                Target::Con(c) => vec![(Part::Type, None, Target::Ty(self.g.cons[c.0 as usize].ty))],
                _ => self.interface_names(who),
            };
            for (part, member, t) in interface {
                if t == who || matches!(t, Target::Con(c) if Target::Ty(self.g.cons[c.0 as usize].ty) == who) {
                    continue;
                }
                // Named through its type: the type is what is reported.
                let t = match t {
                    Target::Con(c) if !self.g.tys[self.g.cons[c.0 as usize].ty.0 as usize].is_abstract => Target::Ty(self.g.cons[c.0 as usize].ty),
                    t => t,
                };
                let Some((named_home, Vis::Package)) = self.visibility(t) else { continue };
                if self.package_of(&named_home) != self.package_of(module) || shown_by_module(self, t) {
                    continue;
                }
                let subject = self.named_target(who);
                let whose = match &member {
                    Some(m) => text!("the {} of its `{}`", part.text(), self.mark_written(&home, m, false, &[])),
                    None => text!("its {}", part.text()),
                };
                let verb = if part == Part::Fields { text!("name") } else { text!("names") };
                let named = match t {
                    Target::Con(c) => text!("the constructor `{}`", self.named_con(c)),
                    _ => self.named_target(t),
                };
                let msg = text!("{subject} is re-exported, but {whose} {verb} {named}, which is `internal` to the package");
                let mut d = Diagnostic::error("E0374", msg, at).with_label(text!("re-exported to every importer"));
                if let Some((m, sp)) = self.decl_at.get(&t).cloned() {
                    let sp = self.real_span(&m, sp);
                    if sp.end > sp.start {
                        d = d.with_secondary_in(m, sp, text!("declared `internal` here"));
                    }
                }
                let raw = match t {
                    Target::Def(d) => self.g.defs[d.0 as usize].name.to_string(),
                    Target::Ty(t) => self.g.tys[t.0 as usize].name.to_string(),
                    Target::Con(c) | Target::Field(c, _) => self.g.cons[c.0 as usize].name.to_string(),
                    Target::Univ => continue,
                };
                let pkg = self.package_of(&named_home);
                let path = match pkg.as_str() {
                    "." | "std" => named_home.to_string(),
                    p => named_home.strip_prefix(&format!("{p}.")).unwrap_or(&named_home).to_string(),
                };
                // As the import names it: by its own name, in its module.
                let raw = local_named(&raw);
                d = d.with_help(text!("re-export {named} too (`export import {path} ({raw})`), or export it", path = module_named(&path)));
                self.err(d);
                break;
            }
        }
    }

    /// What importers see of declaration `who` (§6 rule 2), as the parts
    /// it is in and the declarations each names: a function's signature,
    /// preconditions and postconditions, a lemma's statement, a type's
    /// parameters' types and, unless it is abstract, its constructors'
    /// fields and invariants; a class's functions' signatures.
    pub(super) fn interface_names(&self, who: Target) -> Vec<(Part, Option<String>, Target)> {
        let mut out = Vec::new();
        let mut add = |part: Part, member: Option<String>, tm: &Tm| {
            let mut found = Vec::new();
            globals_of(tm, &mut found);
            for t in found {
                if !out.iter().any(|(_, _, x)| *x == t) {
                    out.push((part, member.clone(), t));
                }
            }
        };
        match who {
            Target::Def(d) => {
                let lemma = self.lemma_stmts.contains_key(&d);
                add(if lemma { Part::Statement } else { Part::Signature }, None, &self.g.defs[d.0 as usize].ty);
                if let Some(spec) = self.specs.get(&d) {
                    for p in &spec.preds {
                        let part = if lemma { Part::Statement } else if p.is_post { Part::Post } else { Part::Pre };
                        add(part, None, &p.tm);
                    }
                    for l in &spec.lets {
                        add(Part::Statement, None, l);
                    }
                    if let Some(e) = &spec.ensures {
                        add(Part::Statement, None, &e.tm);
                    }
                }
            }
            Target::Ty(t) => {
                let info = &self.g.tys[t.0 as usize];
                let class = self.class_defs.contains_key(&t);
                for (_, p) in &info.params {
                    add(Part::Clause, None, p);
                }
                if !info.is_abstract {
                    for c in &info.ctors {
                        for (f, _, _, ty) in &self.g.cons[c.0 as usize].fields {
                            if class {
                                add(Part::Signature, Some(f.to_string()), ty);
                            } else {
                                add(Part::Fields, None, ty);
                            }
                        }
                        for p in self.con_invs.get(c).into_iter().flatten() {
                            add(Part::Invariant, None, &p.tm);
                        }
                    }
                }
            }
            _ => {}
        }
        out
    }

    /// A constant's type, which no source writes: each declaration it
    /// names, at the constant's name.
    pub fn check_exposed_type(&mut self, ty: &Tm, at: Span) {
        let mut found = Vec::new();
        globals_of(ty, &mut found);
        for t in found {
            self.check_exposed(at, t);
        }
    }
}

/// The types and functions `t` names, in order, each once.
pub(super) fn globals_of(t: &Tm, out: &mut Vec<Target>) {
    let here = match t {
        Tm::Def(d) => Some(Target::Def(*d)),
        Tm::TyCon(ty) | Tm::TyConApp(ty, _) => Some(Target::Ty(*ty)),
        Tm::Con(c) | Tm::ConApp(c, _) => Some(Target::Con(*c)),
        _ => None,
    };
    if let Some(h) = here.filter(|h| !out.contains(h)) {
        out.push(h);
    }
    t.any_sub(|s, _| {
        globals_of(s, out);
        false
    });
}
