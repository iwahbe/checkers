//! `==` never compares functions, nor capabilities, cowns, futures, files
//! or process handles (#614), nor values of a type that isn't known to
//! compare: one computed from a value, or holding such types without end;
//! nor values with a ghost field (#818): the prover compares such a
//! field, but it isn't kept when the program runs.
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
//! checked: E0264. A class's function's own type variables (`u` in `fn
//! same x y : x~u, y~u` of `class Same t`) are given by the lambda an
//! instance's dictionary wraps its function in, which its uses don't decide:
//! a requirement on one, of an instance's function or a class's default, is
//! reported where that function compares them (E0263, or E0264 at a use).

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
            Val::TyCon(id, _) if e.no_equality(*id).is_some() || e.ghost_field(*id).is_some() => Look::Hit,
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
            "Int" | "String" | "Bytes" | "Bag" | "Decimal" | "IoError" | "Size" => None,
            "Cown" => Some("a cown"),
            "Future" => Some("a future"),
            "File" => Some("a file"),
            "Child" | "Killer" => Some("a process handle"),
            // An action is a function of the world (§8.1).
            "Io" | "IoOnce" if &*ti.module == "std.io" => Some("an action"),
            "World" if &*ti.module == "std.io" => Some("the world"),
            _ => Some("a capability"),
        }
    }

    /// A field of `id`'s constructors that isn't kept when the program
    /// runs, though the prover's `==` compares it (#818): one of
    /// multiplicity 0 (`ghost`, or implicit), whose value isn't a type.
    /// The prover keeps no type-valued field, so neither compares those.
    pub(super) fn ghost_field(&self, id: TyId) -> Option<(ConId, usize)> {
        let ti = &self.g.tys[id.0 as usize];
        if ti.is_abstract {
            return None;
        }
        let is_kind = |mut t: &Tm| loop {
            match t {
                Tm::Univ(_) => return true,
                Tm::Pi(_, _, _, _, b, _) => t = b,
                _ => return false,
            }
        };
        ti.ctors.iter().find_map(|c| {
            let fields = &self.g.cons[c.0 as usize].fields;
            fields.iter().position(|f| f.1 == Mult::Zero && !is_kind(&f.3)).map(|i| (*c, i))
        })
    }

    /// A type's ghost field, as a message names it: "field `tag`", or
    /// "constructor `Line`'s field `n`" for a type with several.
    fn ghost_field_shown(&self, id: TyId) -> Option<String> {
        let (c, i) = self.ghost_field(id)?;
        let ci = &self.g.cons[c.0 as usize];
        let field = &ci.fields[i].0;
        Some(if self.g.tys[id.0 as usize].ctors.len() == 1 {
            format!("field `{field}`")
        } else {
            format!("constructor `{}`'s field `{field}`", self.named_con(c))
        })
    }

    /// What a type that can't be compared is, or contains: "it is a
    /// function type", "it contains a capability, `Term`", "it has a ghost
    /// field `tag` is ghost, …".
    fn why_not(&self, names: &crate::core::NameScope, lvl: usize, ty: &Val, bad: &Val) -> String {
        let (what, ghost) = match self.force(bad) {
            Val::TyCon(id, _) => match self.no_equality(id) {
                Some(w) => (w, None),
                None => ("a function", self.ghost_field_shown(id)),
            },
            _ => ("a function", None),
        };
        let shown = || crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, bad));
        let same = tm_eq(&quote(&self.g, lvl, ty), &quote(&self.g, lvl, bad));
        match ghost {
            Some(field) if same => format!("its {field} is ghost, and isn't kept when the program runs"),
            Some(field) => format!("it contains `{}`, whose {field} is ghost, and isn't kept when the program runs", shown()),
            None if matches!(self.force(ty), Val::Pi(..)) => "it is a function type".to_string(),
            None if same => format!("it is {what}"),
            None => format!("it contains {what}, `{}`", shown()),
        }
    }

    /// Why a type holding `t` (`Bad::Unsure`) can't be compared.
    fn unsure_why(&self, names: &crate::core::NameScope, lvl: usize, t: &Val) -> String {
        let shown = crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, t));
        format!("it holds `{shown}`, whose parts' types are computed from its arguments at every depth, so whether one is a function can't be known")
    }

    /// Why a type holding `t` (`Bad::Unknown`), a type computed from a
    /// value, can't be compared: "its field `v` has type `ty b`, computed
    /// from its field `b`, …".
    fn unknown_why(&self, names: &crate::core::NameScope, lvl: usize, ty: &Val, t: &Val, origin: &Option<Rc<reach::Origin>>) -> String {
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
    /// when `None`), through `from` in `owner`. Whether any was new.
    fn require(&mut self, owner: DefId, reqs: Vec<(Tm, usize)>, root: Option<(DefId, String)>, from: CmpFrom) -> bool {
        let names = self.binder_names(owner);
        let mine = self.eq_reqs.entry(owner).or_default();
        let mut changed = false;
        for (ty, n) in reqs {
            if mine.iter().any(|r| r.n == n && tm_eq(&r.ty, &ty)) {
                continue;
            }
            let (root, shown) = root.clone().unwrap_or_else(|| (owner, crate::core::show_marked(&self.g, &names[..n], &ty)));
            mine.push(CmpReq { ty, n, root, shown, from: from.clone() });
            changed = true;
        }
        changed
    }

    /// (a): a `==` or `!=` in compiled code.
    pub(super) fn solve_comparable(&mut self, d: &Deferred) {
        let bad = match self.check_comparable(&d.ty, d.lvl, d.owner) {
            Ok(reqs) => {
                if let Some(owner) = d.owner {
                    self.require(owner, reqs, None, CmpFrom::Cmp { span: d.span, what: d.what.clone(), ty: d.ty.clone(), lvl: d.lvl, names: d.names.clone() });
                }
                return;
            }
            Err(bad) => bad,
        };
        // The names in scope, only for a message: copying them at every
        // comparison would take time growing with the square of the locals.
        let names = d.names.scope();
        let shown = crate::core::show_marked(&self.g, &names, &quote(&self.g, d.lvl, &d.ty));
        let why = match bad {
            Bad::NoEq(f) => {
                let why = self.why_not(&names, d.lvl, &d.ty, &f);
                let mut diag = Diagnostic::error("E0263", format!("{} can't compare `{shown}`: {why}", d.what), d.span)
                    .with_label(format!("has type `{shown}`"));
                match self.force(&f) {
                    Val::Pi(..) => diag = diag.with_help("compare what the functions return instead, such as `f x == g x`"),
                    Val::TyCon(id, _) if self.is_action(&Val::TyCon(id, vec![].into())) => {
                        diag = diag.with_help("compare what the actions give instead: bind each with `<-` in a `do` block")
                    }
                    Val::TyCon(id, _) if self.no_equality(id).is_none() => {
                        diag = diag.with_help("compare the fields that are kept when the program runs instead")
                    }
                    _ => {}
                }
                self.err(diag);
                return;
            }
            Bad::Unknown(t, o) => self.unknown_why(&names, d.lvl, &d.ty, &t, &o),
            Bad::Unsure(t) => self.unsure_why(&names, d.lvl, &t),
            Bad::Var(t) => self.var_why(&names, d.lvl, &d.ty, &t),
        };
        self.err(Diagnostic::error("E0263", format!("{} can't compare `{shown}`: {why}", d.what), d.span).with_label(format!("has type `{shown}`")));
    }

    /// Why a type holding `t` (`Bad::Var`), headed by a variable the
    /// function's callers don't decide, can't be compared.
    fn var_why(&self, names: &crate::core::NameScope, lvl: usize, ty: &Val, t: &Val) -> String {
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

    /// `std.bag`'s builtins count values with `==` (§13.2): each compares
    /// values of its type parameters, as a function whose body uses `==` on
    /// them does.
    fn bag_reqs(&mut self) {
        let bag: Vec<DefId> = (0..self.g.defs.len())
            .filter(|&i| {
                let d = &self.g.defs[i];
                &*d.module == "std.bag" && d.body.is_none() && !self.eq_reqs.contains_key(&DefId(i as u32))
            })
            .map(|i| DefId(i as u32))
            .collect();
        for d in bag {
            // Its leading binders that are types.
            let mut reqs = Vec::new();
            let mut v = eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty);
            let mut k = 0;
            while let Val::Pi(_, _, _, dom, c, _) = self.force(&v) {
                if matches!(self.force(&dom), Val::Univ(_)) {
                    reqs.push((quote(&self.g, k + 1, &Val::var(k)), k + 1));
                }
                v = apply_closure(&self.g, &c, Val::var(k));
                k += 1;
            }
            // A signature not elaborated yet: at a later call.
            if !reqs.is_empty() {
                self.require(d, reqs, None, CmpFrom::Builtin);
            }
        }
    }

    /// (b): close the requirements over this module's uses of generic
    /// functions and dictionaries, then check every use.
    pub(super) fn resolve_insts(&mut self) {
        self.bag_reqs();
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
                        let from = CmpFrom::Use { span: i.span, callee: i.callee, req: Rc::new(r.clone()), ty: at, lvl: i.lvl, names: i.names.clone() };
                        changed |= self.require(caller, reqs, Some((r.root, r.shown.clone())), from);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut reported = std::collections::HashSet::new();
        // Requirements on a class's function's own type variables, of the
        // class's defaults and of instances' functions: each reported where
        // the function compares them.
        let mut own_errors = self.default_own_vars();
        for i in &uses {
            for r in self.eq_reqs.get(&i.callee).cloned().unwrap_or_default() {
                let Some(at) = self.req_at(&r, i) else { continue };
                let Err(bad) = self.check_comparable(&at, i.lvl, i.caller) else { continue };
                // An instance's dictionary giving its function a type
                // variable of the class's function's own: reported where
                // the instance's function compares it.
                // A default it takes is reported in the class.
                if let (Bad::Var(t), Some(caller)) = (&bad, i.caller) {
                    if self.inst_member_of.get(&i.callee) == Some(&caller) {
                        let own = self.inst_fn_own_var(i, &r, t);
                        if let Some((k, (class, member))) = own.zip(self.inst_fn_class_fn(i.callee)) {
                            if !self.copy_defs.contains_key(&i.callee) {
                                own_errors.push((i.callee, r.clone(), k, class, member));
                            }
                            continue;
                        }
                    }
                }
                let names = i.names.scope();
                let bad = match bad {
                    Bad::NoEq(f) => self.why_not(&names, i.lvl, &at, &f),
                    Bad::Var(t) => self.var_why(&names, i.lvl, &at, &t),
                    Bad::Unsure(t) => self.unsure_why(&names, i.lvl, &t),
                    Bad::Unknown(t, o) => self.unknown_why(&names, i.lvl, &at, &t, &o),
                };
                // A class's type at a known instance is the instance's.
                let shown = crate::core::show_marked(&self.g, &names, &self.reduce_assoc(i.lvl, &quote(&self.g, i.lvl, &at)));
                let param = crate::core::show_marked(&self.g, &self.binder_names(i.callee)[..r.n], &r.ty);
                if reported.insert((i.span.start, i.span.end, param)) {
                    self.err(self.use_error(i.callee, &r, &shown, &bad, i.span));
                }
            }
        }
        let mut seen = std::collections::HashSet::new();
        for (f, r, k, class, member) in own_errors {
            if let Some(diag) = self.own_var_error(f, &r, k, class, &member) {
                if seen.insert((diag.span.start, diag.span.end, diag.message.clone())) {
                    self.err(diag);
                }
            }
        }
    }

    /// The binder of the instance's function `i.callee` (used by its
    /// dictionary, `i`) that its requirement `r` needs, given there as `t`:
    /// a variable of the lambda the dictionary wraps the function in, one
    /// of the class's function's own type variables.
    fn inst_fn_own_var(&self, i: &Inst, r: &CmpReq, t: &Val) -> Option<usize> {
        let Val::Neutral(Head::Var(l), _) = self.force(t) else { return None };
        let k = i.args.iter().position(|a| matches!(self.force(a), Val::Neutral(Head::Var(m), sp) if m == l && sp.is_empty()))?;
        (k < r.n).then_some(k)
    }

    /// The class and the name of the class's function that `f`, an
    /// instance's function, is.
    fn inst_fn_class_fn(&self, f: DefId) -> Option<(TyId, String)> {
        let dict = self.inst_member_of.get(&f)?;
        let inst = self.instances.values().flatten().find(|x| x.def == *dict)?;
        let member = inst.members.iter().find(|(_, d)| **d == f)?.0.clone();
        Some((inst.class, member))
    }

    /// The requirements of this module's classes' defaults on their own type
    /// variables (`u` in `fn same a b -> r : a~u, b~u, r~Bool` of `class
    /// Same t`, not `t`): the function, the requirement, the variable's
    /// binder, the class and the function's name.
    fn default_own_vars(&self) -> Vec<(DefId, CmpReq, usize, TyId, String)> {
        let mut defaults: Vec<(DefId, &String)> = self
            .default_defs
            .iter()
            .filter(|(d, _)| *self.g.defs[d.0 as usize].module == *self.cur && self.eq_reqs.contains_key(d))
            .map(|(d, k)| (*d, k))
            .collect();
        defaults.sort_unstable_by_key(|(d, _)| *d);
        let mut out = Vec::new();
        for (d, key) in defaults {
            // `default_key`: the class's module, its name, the function's.
            let mut parts = key.rsplitn(3, '.');
            let (Some(member), Some(class), Some(module)) = (parts.next(), parts.next(), parts.next()) else { continue };
            let Some(cd) = self.class_defs.values().find(|c| c.module == module && c.name == class) else { continue };
            let own = self.own_type_vars(d, cd.tid);
            for r in &self.eq_reqs[&d] {
                let mut free = std::collections::BTreeSet::new();
                crate::core::free_vars(&r.ty, 0, &mut free);
                // The binders it mentions, by level.
                if let Some(k) = free.iter().map(|i| r.n - 1 - i).find(|k| own.contains(k)) {
                    out.push((d, r.clone(), k, cd.tid, member.to_string()));
                }
            }
        }
        out
    }

    /// The binders of `d`, a default of class `class`'s, that are types its
    /// function's signature binds of its own: neither the class's types nor
    /// its dictionary, nor its other parameters.
    fn own_type_vars(&self, d: DefId, class: TyId) -> Vec<usize> {
        let mut v = eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty);
        let (mut types, mut class_types) = (Vec::new(), Vec::new());
        let mut k = 0;
        while let Val::Pi(_, _, _, dom, c, _) = self.force(&v) {
            match self.force(&dom) {
                // Its dictionary, of the class at its types.
                Val::TyCon(t, tys) if t == class && class_types.is_empty() => {
                    for ty in tys.iter() {
                        if let Val::Neutral(Head::Var(l), sp) = self.force(ty) {
                            if sp.is_empty() {
                                class_types.push(l);
                            }
                        }
                    }
                }
                _ if crate::core::is_type_former(&quote(&self.g, k, &dom)) => types.push(k),
                _ => {}
            }
            v = apply_closure(&self.g, &c, Val::var(k));
            k += 1;
        }
        types.retain(|k| !class_types.contains(k));
        types
    }

    /// E0264 at a use (at `span`) of `callee`, whose requirement `r` it
    /// gives the type `shown`, which can't compare: `why`.
    fn use_error(&self, callee: DefId, r: &CmpReq, shown: &str, why: &str, span: Span) -> Diagnostic {
        let param = crate::core::show_marked(&self.g, &self.binder_names(callee)[..r.n], &r.ty);
        let name = self.named_def(callee);
        // A dictionary: its instance's functions compare them.
        let name = if self.instances.values().flatten().any(|x| x.def == callee) {
            format!("the instance `{name}`")
        } else {
            format!("`{name}`")
        };
        let root = self.named_def(r.root);
        let root_home = &self.g.defs[r.root.0 as usize].module;
        let through = if r.root == callee {
            String::new()
        } else if self.hidden_from(&self.cur, crate::core::Marked::Def(r.root)) {
            // Another package's private function isn't named (§6 rule 9).
            format!(" (through a private function of `{root_home}`)")
        } else if r.shown == param {
            format!(" (through `{root}`)")
        } else {
            format!(" (through `{root}`, as `{}`)", r.shown)
        };
        Diagnostic::error("E0264", format!("{name} compares values of type `{param}` with `==`{through}, so `{param}` can't be `{shown}`: {why}"), span)
            .with_label(format!("`{param}` is `{shown}` here"))
    }

    /// `f`, a class's default or an instance's function, requires `r`,
    /// which holds its binder `k`: one of the class's function's own type
    /// variables (`u` in `fn same a b : a~u, b~u` of `class Same t`). The
    /// class's signature lets it be any type, a function type included, so
    /// no instance can compare values of it: the error is where `f` does,
    /// a comparison or a use of a function that compares them.
    fn own_var_error(&self, f: DefId, r: &CmpReq, k: usize, class: TyId, member: &str) -> Option<Diagnostic> {
        let names = self.binder_names(f);
        let var = crate::core::show_marked(&self.g, &names[..r.n], &quote(&self.g, r.n, &Val::var(k)));
        let cd = self.class_defs.get(&class)?;
        // Named in the class: inside an instance, its own name is the
        // instance's function.
        let class_fn = match self.class_fn_sym(&cd.module, member) {
            Some(Sym::Def(d)) => crate::core::mark(crate::core::Marked::Def(d), member),
            _ => return None,
        };
        let class_name = self.named_ty(class);
        let any = format!("class `{class_name}`'s `{class_fn}` lets `{var}` be any type, a function type included, so its instances can't compare values of it");
        let show = |ty: &Val, lvl: usize, names: &Names| {
            let names = names.scope();
            let same = tm_eq(&quote(&self.g, lvl, &self.force(ty)), &quote(&self.g, lvl, &Val::var(k)));
            (crate::core::show_marked(&self.g, &names, &quote(&self.g, lvl, ty)), same)
        };
        let why = |same: bool| if same { any.clone() } else { format!("it contains `{var}`, and {any}") };
        let diag = match &r.from {
            CmpFrom::Cmp { span, what, ty, lvl, names } => {
                let (shown, same) = show(ty, *lvl, names);
                Diagnostic::error("E0263", format!("{what} can't compare `{shown}`: {}", why(same)), *span).with_label(format!("has type `{shown}`"))
            }
            CmpFrom::Use { span, callee, req, ty, lvl, names } => {
                let (shown, same) = show(ty, *lvl, names);
                self.use_error(*callee, req, &shown, &why(same), *span)
            }
            CmpFrom::Builtin => return None,
        };
        // Where the class declares it.
        let declared = cd.members.iter().find(|m| matches!(m, crate::syntax::ast::ClassMember::Fn { name, .. } if name.name == member)).map(|m| m.name().span);
        Some(match declared {
            Some(sp) => diag.with_secondary_in(cd.module.clone(), sp, format!("declared in class `{class_name}`")),
            None => diag,
        })
    }
}
