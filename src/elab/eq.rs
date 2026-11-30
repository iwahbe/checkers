//! `==` never compares functions, nor capabilities, cowns, futures, files
//! or process handles (#614), nor values of a type that isn't known to
//! compare: one computed from a value, or holding such types without end.
//!
//! (a) `==`/`!=` in compiled code (function bodies, `check`s) on a type that
//! is or contains a function type, or one that isn't known, is E0263. A
//! type its callers decide is allowed, and recorded: a type parameter of
//! the function being checked (`a`), one applied (`f Int`), a class's type
//! at one (`C.Name a`). The function now requires each use to give it a
//! type that compares.
//!
//! (b) Each use of a generic function in compiled code records its type
//! arguments (`Inst`), and so does each use of an instance's dictionary,
//! whose functions are generic in the instance's type variables. After a
//! module's bodies, the requirements are closed over those uses (a caller
//! passing its own parameter on inherits the requirement) and every use is
//! checked: E0264.

use super::*;

/// Why a type can't be compared.
enum Bad {
    /// It is, or contains, this function type or built-in type without
    /// equality.
    NoEq(Val),
    /// It is, or contains, this type headed by a variable that the
    /// function's callers don't decide.
    Var(Val),
    /// It holds this type, which holds types without end, computed from
    /// its arguments: whether one is a function can't be known.
    Unsure(Val),
    /// It is, or holds, this type computed from a value (in this field):
    /// whether it is a function can't be known.
    Unknown(Val, Option<Rc<reach::Origin>>),
}

/// The walk for `==`: a value is compared part by part, field by field and
/// element by element.
struct Comparable;

impl reach::Holds for Comparable {
    fn look(&self, e: &Elab, t: &Val) -> reach::Look {
        use reach::Look;
        match t {
            Val::Pi(..) => Look::Hit,
            // An array compares element by element (#624).
            Val::TyCon(id, args) if Some(*id) == e.g.well_known.array => match args.first() {
                Some(a) => Look::Parts(vec![a.clone()]),
                None => Look::Leaf,
            },
            Val::TyCon(id, _) if e.no_equality(*id).is_some() => Look::Hit,
            Val::TupleTy(ts) => Look::Parts(ts.to_vec()),
            Val::TyCon(id, args) => Look::Fields(*id, args.to_vec()),
            // A type parameter, one applied, or a class's type at one: what
            // it is, the caller decides.
            Val::Neutral(Head::Var(l), sp)
                if sp.iter().all(|x| matches!(x, Elim::App(..)))
                    || matches!(sp.as_slice(), [Elim::Field(c, i)] if e.g.is_dict_type_field(*c, *i)) =>
            {
                Look::Var(*l)
            }
            // Not solved: reported where it is.
            Val::Neutral(Head::Meta(_), _) => Look::Leaf,
            // Computed from a value.
            Val::Neutral(..) | Val::Error => Look::Unknown,
            _ => Look::Leaf,
        }
    }

    fn field(&self, _: &Elab, _: ConId, _: usize) -> bool {
        true
    }

    fn by_head(&self) -> bool {
        true
    }
}

impl Elab {
    /// The names of `d`'s leading binders.
    fn binder_names(&self, d: DefId) -> Vec<Name> {
        let mut out = Vec::new();
        let mut v = eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty);
        while let Val::Pi(x, _, _, _, c, _) = self.force(&v) {
            v = apply_closure(&self.g, &c, Val::var(out.len()));
            out.push(x.clone());
        }
        out
    }

    /// What a built-in type without equality is (#614 c): `None` for the
    /// built-in types that compare and for every declared type.
    fn no_equality(&self, id: TyId) -> Option<&'static str> {
        let ti = &self.g.tys[id.0 as usize];
        if !ti.is_abstract || !ti.ctors.is_empty() || !ti.module.starts_with("std.") {
            return None;
        }
        match &*ti.name {
            "Int" | "String" | "Bytes" | "Bag" | "Decimal" | "IoError" => None,
            "Cown" => Some("a cown"),
            "Future" => Some("a future"),
            "File" => Some("a file"),
            "Child" | "Killer" => Some("a process handle"),
            _ => Some("a capability"),
        }
    }

    /// What a type that can't be compared is, or contains: "it is a
    /// function type", "it contains a capability, `Term`".
    fn why_not(&self, names: &[Name], lvl: usize, ty: &Val, bad: &Val) -> String {
        let what = |v: &Val| match self.force(v) {
            Val::TyCon(id, _) => self.no_equality(id).unwrap_or("a function"),
            _ => "a function",
        };
        if matches!(self.force(ty), Val::Pi(..)) {
            "it is a function type".to_string()
        } else if tm_eq(&quote(&self.g, lvl, ty), &quote(&self.g, lvl, bad)) {
            format!("it is {}", what(bad))
        } else {
            format!("it contains {}, `{}`", what(bad), crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, bad)))
        }
    }

    /// Why a type holding `t` (`Bad::Unsure`) can't be compared.
    fn unsure_why(&self, names: &[Name], lvl: usize, t: &Val) -> String {
        let shown = crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, t));
        format!("it holds `{shown}`, whose parts' types are computed from its arguments at every depth, so whether one is a function can't be known")
    }

    /// Why a type holding `t` (`Bad::Unknown`), a type computed from a
    /// value, can't be compared: "its field `v` has type `ty b`, computed
    /// from its field `b`, …".
    fn unknown_why(&self, names: &[Name], lvl: usize, ty: &Val, t: &Val, origin: &Option<Rc<reach::Origin>>) -> String {
        let same = |v: &Val| tm_eq(&quote(&self.g, lvl, &self.force(ty)), &quote(&self.g, lvl, &self.force(v)));
        let shown = |v: &Val| crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, v));
        let Some(o) = origin else {
            return if same(t) {
                "it is computed from a value, so whether it is a function can't be known".to_string()
            } else {
                format!("it contains `{}`, computed from a value, so whether that is a function can't be known", shown(t))
            };
        };
        let ci = &self.g.cons[o.con.0 as usize];
        let ti = &self.g.tys[ci.ty.0 as usize];
        // The field's type in its own context: the type's parameters, then
        // the earlier fields.
        let mut scope: Vec<Name> = ti.params.iter().map(|(n, _)| n.clone()).collect();
        scope.extend(ci.fields[..o.field].iter().map(|f| f.0.clone()));
        let fty = &ci.fields[o.field].3;
        let mut free = std::collections::BTreeSet::new();
        crate::core::free_vars(fty, 0, &mut free);
        let from: Vec<String> = free.iter().filter(|j| **j < o.field).rev().map(|j| format!("`{}`", ci.fields[o.field - 1 - j].0)).collect();
        let from = match from.as_slice() {
            [one] => format!("its field {one}"),
            [init @ .., last] => format!("its fields {} and {last}", init.join(", ")),
            [] => "its fields".to_string(),
        };
        let field = format!(
            "field `{}` has type `{}`, computed from {from}, so whether that is a function can't be known",
            ci.fields[o.field].0,
            crate::core::show_marked(&self.g, &scope, fty)
        );
        if same(&o.ty) {
            format!("its {field}")
        } else {
            format!("it contains `{}`, whose {field}", shown(&o.ty))
        }
    }

    /// Check `ty` (at level `lvl`, in a body of `owner`): the types its
    /// callers decide that it needs comparable (in the context of the
    /// owner's binders: each type and how many binders it needs), or why
    /// it can't be.
    fn check_comparable(&self, ty: &Val, lvl: usize, owner: Option<DefId>) -> Result<Vec<(Tm, usize)>, Bad> {
        let vars = match self.reach(&Comparable, lvl, ty) {
            (reach::Found::Nothing, vars) => vars,
            (reach::Found::Hit(t), _) => return Err(Bad::NoEq(t)),
            (reach::Found::Unsure(t), _) => return Err(Bad::Unsure(t)),
            // A type that isn't known only through an error already reported.
            (reach::Found::Unknown(Val::Error, None), vars) => vars,
            (reach::Found::Unknown(t, o), _) => return Err(Bad::Unknown(t, o)),
        };
        let binders = owner.map(|d| self.binder_names(d).len()).unwrap_or(0);
        let mut out: Vec<(Tm, usize)> = Vec::new();
        for (_, t) in vars {
            // The owner's binders are the body's first levels: the type
            // must mention nothing else.
            let mut free = std::collections::BTreeSet::new();
            crate::core::free_vars(&quote(&self.g, lvl, &t), 0, &mut free);
            let n = free.iter().map(|i| lvl - i).max().unwrap_or(0);
            if n > binders {
                return Err(Bad::Var(t));
            }
            let tm = quote(&self.g, n, &t);
            if !out.iter().any(|(u, m)| *m == n && tm_eq(u, &tm)) {
                out.push((tm, n));
            }
        }
        Ok(out)
    }

    /// Record that `owner` requires each of `reqs` comparable, because of
    /// `root`'s comparison (shown there as `shown`, or as the type itself
    /// when `None`). Whether any was new.
    fn require(&mut self, owner: DefId, reqs: Vec<(Tm, usize)>, root: Option<(DefId, String)>) -> bool {
        let names = self.binder_names(owner);
        let mine = self.eq_reqs.entry(owner).or_default();
        let mut changed = false;
        for (ty, n) in reqs {
            if mine.iter().any(|r| r.n == n && tm_eq(&r.ty, &ty)) {
                continue;
            }
            let (root, shown) = root.clone().unwrap_or_else(|| (owner, crate::core::show_marked(&self.g, &names[..n], &ty)));
            mine.push(CmpReq { ty, n, root, shown });
            changed = true;
        }
        changed
    }

    /// (a): a `==` or `!=` in compiled code.
    pub(super) fn solve_comparable(&mut self, d: &Deferred) {
        let names = d.names.to_vec();
        let shown = crate::core::show_marked(&self.g, &names, &quote(&self.g, d.lvl, &d.ty));
        let why = match self.check_comparable(&d.ty, d.lvl, d.owner) {
            Ok(reqs) => {
                if let Some(owner) = d.owner {
                    self.require(owner, reqs, None);
                }
                return;
            }
            Err(Bad::NoEq(f)) => {
                let why = self.why_not(&names, d.lvl, &d.ty, &f);
                let mut diag = Diagnostic::error("E0263", format!("{} can't compare `{shown}`: {why}", d.what), d.span)
                    .with_label(format!("has type `{shown}`"));
                if matches!(self.force(&f), Val::Pi(..)) {
                    diag = diag.with_help("compare what the functions return instead, such as `f x == g x`");
                }
                self.err(diag);
                return;
            }
            Err(Bad::Unknown(t, o)) => self.unknown_why(&names, d.lvl, &d.ty, &t, &o),
            Err(Bad::Unsure(t)) => self.unsure_why(&names, d.lvl, &t),
            Err(Bad::Var(t)) => self.var_why(&names, d.lvl, &d.ty, &t),
        };
        self.err(Diagnostic::error("E0263", format!("{} can't compare `{shown}`: {why}", d.what), d.span).with_label(format!("has type `{shown}`")));
    }

    /// Why a type holding `t` (`Bad::Var`), headed by a variable the
    /// function's callers don't decide, can't be compared.
    fn var_why(&self, names: &[Name], lvl: usize, ty: &Val, t: &Val) -> String {
        if tm_eq(&quote(&self.g, lvl, &self.force(ty)), &quote(&self.g, lvl, &self.force(t))) {
            "it could be a function type".to_string()
        } else {
            format!("it contains `{}`, which could be a function type", crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, t)))
        }
    }

    /// A requirement of `callee`'s at a use of it: its type at the use's
    /// arguments, or `None` where the use doesn't give the binders it needs.
    fn req_at(&self, r: &CmpReq, i: &Inst) -> Option<Val> {
        let args = i.args.get(..r.n)?;
        Some(eval(&self.g, &crate::core::Env::from(args.to_vec()), &r.ty))
    }

    /// (b): close the requirements over this module's uses of generic
    /// functions and dictionaries, then check every use.
    pub(super) fn resolve_insts(&mut self) {
        let mut uses = std::mem::take(&mut self.insts);
        uses.extend(std::mem::take(&mut self.dict_insts));
        self.resolve_descs(&uses);
        loop {
            let mut changed = false;
            for i in &uses {
                let Some(caller) = i.caller else { continue };
                for r in self.eq_reqs.get(&i.callee).cloned().unwrap_or_default() {
                    let Some(at) = self.req_at(&r, i) else { continue };
                    if let Ok(reqs) = self.check_comparable(&at, i.lvl, Some(caller)) {
                        changed |= self.require(caller, reqs, Some((r.root, r.shown.clone())));
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut reported = std::collections::HashSet::new();
        for i in &uses {
            for r in self.eq_reqs.get(&i.callee).cloned().unwrap_or_default() {
                let Some(at) = self.req_at(&r, i) else { continue };
                let names = i.names.to_vec();
                let bad = match self.check_comparable(&at, i.lvl, i.caller) {
                    Ok(_) => continue,
                    Err(Bad::NoEq(f)) => self.why_not(&names, i.lvl, &at, &f),
                    Err(Bad::Var(t)) => self.var_why(&names, i.lvl, &at, &t),
                    Err(Bad::Unsure(t)) => self.unsure_why(&names, i.lvl, &t),
                    Err(Bad::Unknown(t, o)) => self.unknown_why(&names, i.lvl, &at, &t, &o),
                };
                let param = crate::core::show_marked(&self.g, &self.binder_names(i.callee)[..r.n], &r.ty);
                if !reported.insert((i.span.start, i.span.end, param.clone())) {
                    continue;
                }
                let callee = self.g.defs[i.callee.0 as usize].name.to_string();
                // A dictionary: its instance's functions compare them.
                let callee = if self.instances.values().flatten().any(|x| x.def == i.callee) {
                    format!("the instance `{callee}`")
                } else {
                    format!("`{callee}`")
                };
                let root = self.g.defs[r.root.0 as usize].name.to_string();
                let root_home = &self.g.defs[r.root.0 as usize].module;
                let through = if r.root == i.callee {
                    String::new()
                } else if self.hidden_from(&self.cur, crate::core::Marked::Def(r.root)) {
                    // Another package's private function isn't named (§6 rule 9).
                    format!(" (through a private function of `{root_home}`)")
                } else if r.shown == param {
                    format!(" (through `{root}`)")
                } else {
                    format!(" (through `{root}`, as `{}`)", r.shown)
                };
                // A class's type at a known instance is the instance's.
                let shown = crate::core::show_marked(&self.g, &names, &self.reduce_assoc(i.lvl, &quote(&self.g, i.lvl, &at)));
                self.err(
                    Diagnostic::error(
                        "E0264",
                        format!("{callee} compares values of type `{param}` with `==`{through}, so `{param}` can't be `{shown}`: {bad}"),
                        i.span,
                    )
                    .with_label(format!("`{param}` is `{shown}` here")),
                );
            }
        }
    }
}
