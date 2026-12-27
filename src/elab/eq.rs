//! `==` compares values part by part, so generic code compares values of a
//! type it doesn't know only with the clause `Eq` on that type (#1274), and
//! never compares functions, nor capabilities, cowns, futures, files or
//! process handles (#614), nor values of a type that isn't known to
//! compare: one computed from a value, or holding such types without end;
//! nor values with a ghost field (#818): the prover compares such a field,
//! but it isn't kept when the program runs.
//!
//! `Eq` is a class with no functions. Its dictionary at a type is found
//! where a clause's is (`find_dict`): one in scope, or, for a type that
//! isn't a variable, made here from the type's parts: the type is walked
//! part by part and field by field (`eq_leaves`), and each type it meets
//! that the walk can't decide (headed by a variable: `a`, `f Int`,
//! `C.Name a`) needs `Eq` found in turn. Another module's abstract type is
//! not walked: its module's `instance Eq` decides it.
//!
//! `==`/`!=` in compiled code (function bodies, closed lemmas that run) on a type that
//! doesn't compare is E0263.

use super::*;

/// Why a type can't be compared.
pub(crate) enum Bad {
    /// It is, or contains, this function type or built-in type without
    /// equality, or another module's abstract type whose module declares
    /// no `instance Eq`.
    NoEq(Val),
    /// It holds this type, which holds types without end, computed from
    /// its arguments: whether one is a function can't be known.
    Unsure(Val),
    /// It is, or holds, this type computed from a value (in this field):
    /// whether it is a function can't be known.
    Unknown(Val, Option<Rc<reach::Origin>>),
    /// It is, or holds, this type, headed by a variable, which has no
    /// `Eq` where it is compared.
    Var(Val),
}

/// The walk for `==`: a value is compared part by part, field by field and
/// element by element.
struct Comparable;

impl reach::Holds for Comparable {
    fn look(&self, e: &Elab, t: &Val) -> reach::Look {
        use reach::Look;
        match t {
            Val::Pi(..) => Look::Hit,
            // An array compares element by element (#624), and a bag value
            // by value.
            Val::TyCon(id, args) if Some(*id) == e.g.well_known.array || e.is_bag(*id) => match args.first() {
                Some(a) => Look::Parts(vec![a.clone()]),
                None => Look::Leaf,
            },
            Val::TyCon(id, _) if e.no_equality(*id).is_some() => Look::Hit,
            // Another module's abstract type: its fields aren't seen, so its
            // module's instance decides it.
            Val::TyCon(id, args) if e.fields_hidden(*id) => match e.eq_instance_parts(*id, args) {
                Some(Some(parts)) => Look::Parts(parts),
                Some(None) => Look::Need,
                None => Look::Hit,
            },
            Val::TyCon(id, _) if e.ghost_field(*id).is_some() => Look::Hit,
            Val::TyCon(id, args) => Look::Fields(*id, args.to_vec()),
            // A type parameter, one applied, or a class's type at one: what
            // it is, the caller decides.
            Val::Neutral(Head::Var(l), sp)
                if sp.iter().all(|x| matches!(x, Elim::App(..)))
                    || e.g.class_type_read(sp).is_some() =>
            {
                Look::Var(*l)
            }
            // Not solved yet: decided once it is, or reported where it is.
            Val::Neutral(Head::Meta(_), _) => Look::Need,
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
    /// The prelude's `Eq`.
    pub(super) fn eq_class(&self) -> Option<TyId> {
        self.eq_tid
    }

    /// The multiplicity of a dictionary parameter of type `ty`: `Eq`'s
    /// holds nothing, so it is erased (ghost), to the prover too, where
    /// every `Eq` dictionary is then the same.
    pub(super) fn dict_mult(&self, ty: &Tm) -> Mult {
        match ty.head() {
            Tm::TyCon(id) | Tm::TyConApp(id, _) if Some(*id) == self.eq_tid => Mult::Zero,
            _ => Mult::Many,
        }
    }

    /// Whether `t` is `Eq`'s dictionary type (`Eq a`), unknowns put in.
    pub fn is_eq_dict_tm(&self, t: &Tm) -> bool {
        let Some(eq) = self.eq_tid else { return false };
        match t.head() {
            Tm::TyCon(id) | Tm::TyConApp(id, _) => *id == eq,
            Tm::Meta(m) => matches!(self.g.meta(*m).map(|v| crate::core::force(&self.g, v)), Some(Val::TyCon(id, _)) if id == eq),
            _ => false,
        }
    }

    /// `std.collection.bag`'s `Bag`.
    fn is_bag(&self, id: TyId) -> bool {
        let ti = &self.g.tys[id.0 as usize];
        &*ti.module == "std.collection.bag" && &*ti.name == "Bag"
    }

    /// Whether `id` is another module's abstract type, whose fields this
    /// module doesn't see.
    pub(super) fn fields_hidden(&self, id: TyId) -> bool {
        let ti = &self.g.tys[id.0 as usize];
        ti.is_abstract && !ti.ctors.is_empty() && *ti.module != *self.cur
    }

    /// The declared `instance Eq` for type constructor `id`, if any.
    fn eq_instance(&self, id: TyId) -> Option<&super::classes::InstInfo> {
        let eq = self.eq_class()?;
        self.instances.get(&(eq, id))?.first()
    }

    /// Where `id` at `args` compares by its module's `instance Eq`: the
    /// types its context needs `Eq` of (`k` and `v` for `instance Eq (Map
    /// k v) : Eq k, Eq v`), or `Some(None)` if its context has other
    /// classes, to be found as any instance's context is. `None` if there
    /// is no such instance.
    fn eq_instance_parts(&self, id: TyId, args: &[Val]) -> Option<Option<Vec<Val>>> {
        let eq = self.eq_class()?;
        let inst = self.eq_instance(id)?;
        let Some(super::classes::InstPat::Head(_, vs)) = inst.pats.first() else { return Some(None) };
        if args.len() < vs.len() {
            return Some(None);
        }
        let mut bound: Vec<Option<Val>> = vec![None; inst.n_vars];
        for (v, a) in vs.iter().zip(&args[args.len() - vs.len()..]) {
            bound[*v] = Some(a.clone());
        }
        let mut parts = Vec::new();
        for (c, vs) in &inst.context {
            let ([v], true) = (vs.as_slice(), *c == eq) else { return Some(None) };
            let Some(Some(a)) = bound.get(*v) else { return Some(None) };
            parts.push(a.clone());
        }
        Some(Some(parts))
    }

    /// The names of `d`'s leading binders.
    pub(super) fn binder_names(&self, d: DefId) -> Vec<Name> {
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
    fn no_equality(&self, id: TyId) -> Option<Text> {
        if Some(id) == self.g.well_known.proof {
            return Some(text!("a proof"));
        }
        let ti = &self.g.tys[id.0 as usize];
        if !ti.is_abstract || !ti.ctors.is_empty() || !ti.module.starts_with("std.") {
            return None;
        }
        match &*ti.name {
            "Int" | "String" | "Bytes" | "Bag" | "Decimal" | "IoError" | "Size" => None,
            "Cown" => Some(text!("a cown")),
            "Future" => Some(text!("a future")),
            "File" => Some(text!("a file")),
            "Child" | "Killer" => Some(text!("a process handle")),
            "Conn" => Some(text!("a connection")),
            "Listener" => Some(text!("a listener")),
            "Stopper" => Some(text!("a way to stop a socket")),
            // An action is a function of the world (§8.1).
            "Io" | "IoOnce" if &*ti.module == "std.io" => Some(text!("an action")),
            "World" if &*ti.module == "std.io" => Some(text!("the world")),
            _ => Some(text!("a capability")),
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
    fn ghost_field_shown(&self, id: TyId) -> Option<Text> {
        let (c, i) = self.ghost_field(id)?;
        let ci = &self.g.cons[c.0 as usize];
        let field = field_named(&ci.fields[i].0);
        Some(if self.g.tys[id.0 as usize].ctors.len() == 1 {
            text!("field `{field}`")
        } else {
            text!("constructor `{}`'s field `{field}`", self.named_con(c))
        })
    }

    /// What a type that can't be compared is, or contains: "it is a
    /// function type", "it contains a capability, `Term`", "it has a ghost
    /// field `tag` is ghost, …".
    fn why_not<S: crate::core::Scope + ?Sized>(&self, names: &S, lvl: usize, ty: &Val, bad: &Val) -> Text {
        let shown = || crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, bad));
        let same = tm_eq(&quote(&self.g, lvl, ty), &quote(&self.g, lvl, bad));
        let (what, ghost) = match self.force(bad) {
            Val::TyCon(id, _) if self.no_equality(id).is_none() && self.fields_hidden(id) => {
                let home = module_named(&self.g.tys[id.0 as usize].module);
                let eq = self.eq_class().map(|c| self.named_ty(c)).unwrap_or_else(|| text!("Eq"));
                return if same {
                    text!("it is abstract, and `{home}` declares no `instance {eq}` for it")
                } else {
                    text!("it contains `{}`, which is abstract, and `{home}` declares no `instance {eq}` for it", shown())
                };
            }
            Val::TyCon(id, _) => match self.no_equality(id) {
                Some(w) => (w, None),
                None => (text!("a function"), self.ghost_field_shown(id)),
            },
            _ => (text!("a function"), None),
        };
        match ghost {
            Some(field) if same => text!("its {field} is ghost, and isn't kept when the program runs"),
            Some(field) => text!("it contains `{}`, whose {field} is ghost, and isn't kept when the program runs", shown()),
            None if matches!(self.force(ty), Val::Pi(..)) => text!("it is a function type"),
            None if same || (matches!(self.force(ty), Val::TyCon(..)) && tm_eq(&quote(&self.g, lvl, &self.force(ty)), &quote(&self.g, lvl, &self.force(bad)))) => {
                text!("it is {what}")
            }
            None => text!("it contains {what}, `{}`", shown()),
        }
    }

    /// Why a type holding `t` (`Bad::Unsure`) can't be compared.
    fn unsure_why<S: crate::core::Scope + ?Sized>(&self, names: &S, lvl: usize, t: &Val) -> Text {
        let shown = crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, t));
        text!("it holds `{shown}`, whose parts' types are computed from its arguments at every depth, so whether one is a function can't be known")
    }

    /// Why a type holding `t` (`Bad::Unknown`), a type computed from a
    /// value, can't be compared: "its field `v` has type `ty b`, computed
    /// from its field `b`, …".
    fn unknown_why<S: crate::core::Scope + ?Sized>(&self, names: &S, lvl: usize, ty: &Val, t: &Val, origin: &Option<Rc<reach::Origin>>) -> Text {
        let same = |v: &Val| tm_eq(&quote(&self.g, lvl, &self.force(ty)), &quote(&self.g, lvl, &self.force(v)));
        let shown = |v: &Val| crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, v));
        let Some(o) = origin else {
            return if same(t) {
                text!("it is computed from a value, so whether it is a function can't be known")
            } else {
                text!("it contains `{}`, computed from a value, so whether that is a function can't be known", shown(t))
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
        let from: Vec<Text> = free.iter().filter(|j| **j < o.field).rev().map(|j| text!("`{}`", field_named(&ci.fields[o.field - 1 - j].0))).collect();
        let from = match from.as_slice() {
            [one] => text!("its field {one}"),
            [init @ .., last] => text!("its fields {} and {last}", init.joined(", ")),
            [] => text!("its fields"),
        };
        let field = text!(
            "field `{}` has type `{}`, computed from {from}, so whether that is a function can't be known",
            field_named(&ci.fields[o.field].0),
            crate::core::show_marked(&self.g, &scope, fty)
        );
        if same(&o.ty) {
            text!("its {field}")
        } else {
            text!("it contains `{}`, whose {field}", shown(&o.ty))
        }
    }

    /// The types headed by a variable, or that a walk leaves to their
    /// instances, in `ty` (at level `lvl`): each needs `Eq` where `ty` is
    /// compared. Or why `ty` can't be compared at all.
    pub(super) fn eq_leaves(&self, ty: &Val, lvl: usize) -> Result<Vec<Val>, Bad> {
        let vars = match self.reach(&Comparable, lvl, ty) {
            (reach::Found::Nothing, vars) => vars,
            (reach::Found::Hit(t), _) => return Err(Bad::NoEq(t)),
            (reach::Found::Unsure(t), _) => return Err(Bad::Unsure(t)),
            // A type that isn't known only through an error already reported.
            (reach::Found::Unknown(Val::Error, None), vars) => vars,
            (reach::Found::Unknown(t, o), _) => return Err(Bad::Unknown(t, o)),
        };
        let mut out: Vec<(Tm, Val)> = Vec::new();
        for (_, t) in vars {
            let tm = quote(&self.g, lvl, &t);
            if !out.iter().any(|(u, _)| tm_eq(u, &tm)) {
                out.push((tm, t));
            }
        }
        Ok(out.into_iter().map(|(_, t)| t).collect())
    }

    /// Why `ty`, holding the bad type `bad`, can't be compared: "it is a
    /// function type", "it contains `a`, which could be a function type".
    fn bad_why<S: crate::core::Scope + ?Sized>(&self, names: &S, lvl: usize, ty: &Val, bad: &Bad) -> Text {
        match bad {
            Bad::NoEq(f) => self.why_not(names, lvl, ty, f),
            Bad::Unknown(t, o) => self.unknown_why(names, lvl, ty, t, o),
            Bad::Unsure(t) => self.unsure_why(names, lvl, t),
            Bad::Var(t) => self.var_why(names, lvl, ty, t),
        }
    }

    /// The dictionary of `Eq` at `ty`, a type with no instance of its own
    /// (`find_dict`): `Eq` holds of each type the walk of its parts leaves
    /// to be decided. `None` where the type is left to an instance, or
    /// isn't known yet.
    pub(super) fn eq_structural(&mut self, req: &super::classes::InstReq, ty: &Val, outer: &mut Vec<(TyId, Vec<Tm>)>) -> Option<Result<Tm, super::classes::NoDict>> {
        let eq = self.eq_class()?;
        let t = self.force(ty);
        match self.shape(req.lvl, &t) {
            super::classes::Shape::Known(key, _) if self.instances.contains_key(&(eq, key)) => return None,
            super::classes::Shape::Unknown => return None,
            _ => {}
        }
        let leaves = match self.eq_leaves(&t, req.lvl) {
            Ok(l) => l,
            Err(bad) => {
                self.note_eq_missing(&t, bad);
                return Some(Err(super::classes::NoDict::None));
            }
        };
        let whole = quote(&self.g, req.lvl, &t);
        for leaf in leaves {
            if tm_eq(&quote(&self.g, req.lvl, &leaf), &whole) {
                // Headed by a variable, with no `Eq` for it in scope.
                self.note_eq_missing(&t, Bad::Var(leaf));
                return Some(Err(super::classes::NoDict::None));
            }
            if let Err(e) = self.find_dict(req, eq, std::slice::from_ref(&leaf), outer) {
                return Some(Err(e));
            }
        }
        Some(Ok(self.eq_dict(req.lvl, &t)))
    }

    /// `Eq`'s dictionary at `ty`, as a term at level `lvl`: it holds no
    /// functions, so every one at a type is the same.
    pub(super) fn eq_dict(&self, lvl: usize, ty: &Val) -> Tm {
        let eq = self.eq_class().expect("the prelude's `Eq`");
        let c = self.g.tys[eq.0 as usize].ctors[0];
        Tm::ConApp(c, vec![quote(&self.g, lvl, ty)])
    }

    /// The innermost type `Eq` wasn't found for, and why: what to report.
    fn note_eq_missing(&mut self, ty: &Val, bad: Bad) {
        if self.eq_missing.is_none() {
            self.eq_missing = Some((ty.clone(), bad));
        }
    }

    /// Why `Eq` wasn't found for `ty` (at level `lvl`), as an E0284 for it
    /// says after the type: ": it is a function type". Empty if not known.
    pub(super) fn eq_missing_why<S: crate::core::Scope + ?Sized>(&mut self, names: &S, lvl: usize, ty: &Val) -> Text {
        let Some((t, bad)) = self.eq_missing.take() else { return Text::new() };
        if !tm_eq(&quote(&self.g, lvl, &self.force(&t)), &quote(&self.g, lvl, &self.force(ty))) {
            return Text::new();
        }
        text!(": {}", self.bad_why(names, lvl, &t, &bad))
    }

    /// The clause `Eq t`, as a message writes it.
    fn eq_clause_shown(&self, shown: &Text) -> Text {
        let eq = self.eq_class().map(|c| self.named_ty(c)).unwrap_or_else(|| text!("Eq"));
        if shown.contains(' ') {
            text!("{eq} ({shown})")
        } else {
            text!("{eq} {shown}")
        }
    }

    /// Where the clause `Eq t` for `t`, headed by the variable at level
    /// `l`, goes for code in `owner` to compare values of it: a `help:`.
    fn eq_help(&self, owner: Option<DefId>, l: usize, clause: &Text) -> Option<Text> {
        let owner = owner?;
        // A type variable of the class's function's own: the clause goes
        // in the class's signature of it.
        if let Some((class, f)) = self.class_own_var(owner, l) {
            return Some(text!("add `{clause}` to `{f}`'s signature in class `{}`", self.named_ty(class)));
        }
        // An instance's function, or its dictionary: its variables are
        // the instance's, whose context gives clauses.
        if let Some(inst) = self.inst_of(owner) {
            if !self.is_inst_var(inst, owner, l) {
                return None;
            }
            let h = self.instance_header(owner)?;
            return Some(if h.contains(" : ") {
                text!("add `{clause}` to the instance's context: `{h}, {clause}`")
            } else {
                text!("add `{clause}` to the instance's context: `{h} : {clause}`")
            });
        }
        // A class's default is checked in the class, with the clause on
        // the class's parameters: none of its own to add.
        if self.default_defs.contains_key(&owner) {
            return None;
        }
        (l < self.binder_names(owner).len()).then(|| text!("add `{clause}` to `{}`'s signature", self.named_def(owner)))
    }

    /// The instance of this module whose dictionary or function `owner` is.
    fn inst_of(&self, owner: DefId) -> Option<&super::classes::InstInfo> {
        self.instances.values().flatten().find(|i| i.module == self.cur && (i.def == owner || i.members.values().any(|m| *m == owner)))
    }

    /// Whether binder `l` of `owner`, `inst`'s dictionary or one of its
    /// functions, is one of the instance's type variables. A function's
    /// signature binds them by name, in the order they occur in it, which
    /// puts the class's function's own type variables among them (`u` in
    /// `fn same x y z : x~u, y~u, z~t` comes first).
    fn is_inst_var(&self, inst: &super::classes::InstInfo, owner: DefId, l: usize) -> bool {
        if owner == inst.def {
            return l < inst.n_vars;
        }
        let vars = self.binder_names(inst.def);
        let vars = &vars[..inst.n_vars.min(vars.len())];
        self.binder_names(owner).get(l).is_some_and(|x| vars.contains(x))
    }

    /// The class and its function (named in the class) whose own type
    /// variable (`u` in `fn same x y : x~u, y~u` of `class Same t`, not
    /// `t`) binder `l` of `owner` is, where `owner` is an instance's
    /// function or a class's default.
    pub(super) fn class_own_var(&self, owner: DefId, l: usize) -> Option<(TyId, Text)> {
        let (class, member) = if let Some(inst) = self.inst_of(owner) {
            if owner == inst.def || self.is_inst_var(inst, owner, l) {
                return None;
            }
            let member = inst.members.iter().find(|(_, d)| **d == owner)?.0.clone();
            (inst.class, member)
        } else {
            // `default_key`: the class's module, its name, the function's.
            let key = self.default_defs.get(&owner)?;
            let mut parts = key.rsplitn(3, '.');
            let (member, class, module) = (parts.next()?, parts.next()?, parts.next()?);
            let cd = self.class_defs.values().find(|c| c.module == module && c.name == class)?;
            if !self.own_type_vars(owner, cd.tid).contains(&l) {
                return None;
            }
            (cd.tid, member.to_string())
        };
        if self.binder_names(owner).get(l)?.starts_with('$') {
            return None;
        }
        let cd = self.class_defs.get(&class)?;
        // Named in the class: inside an instance, its own name is the
        // instance's function.
        let f = match self.class_fn_sym(&cd.module, &member) {
            Some(Sym::Def(d)) => crate::core::mark(crate::core::Marked::Def(d), &member),
            _ => local_named(&member),
        };
        Some((class, f))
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

    /// Why `ty`, holding `v`, can't be compared in `owner`, where `v` is a
    /// class's function's own type variable: the class's signature lets it
    /// be any type, a function type included.
    fn own_var_why<S: crate::core::Scope + ?Sized>(&self, names: &S, lvl: usize, ty: &Val, v: &Val, owner: Option<DefId>) -> Option<Text> {
        let Val::Neutral(Head::Var(l), sp) = self.force(v) else { return None };
        if !sp.is_empty() {
            return None;
        }
        let (class, f) = self.class_own_var(owner?, l)?;
        let var = crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, v));
        let any = text!("class `{}`'s `{f}` lets `{var}` be any type, a function type included, so its instances can't compare values of it", self.named_ty(class));
        Some(if tm_eq(&quote(&self.g, lvl, &self.force(ty)), &quote(&self.g, lvl, v)) { any } else { text!("it contains `{var}`, and {any}") })
    }

    /// `==` or `!=` in compiled code: its operands' type must compare.
    pub(super) fn solve_comparable(&mut self, d: &Deferred) {
        let given = d.scope.as_ref().map(|cx| self.given_clauses(cx)).unwrap_or_default();
        // A clause in scope gives `Eq` at the type itself (`Eq (k, v)`).
        let ty = quote(&self.g, d.lvl, &self.force(&d.ty));
        if given.iter().any(|(_, c, ts)| Some(*c) == self.eq_class() && ts.len() == 1 && tm_eq(&quote(&self.g, d.lvl, &self.force(&ts[0])), &ty)) {
            return;
        }
        let bad = match self.eq_leaves(&d.ty, d.lvl) {
            Ok(leaves) if leaves.is_empty() => return,
            Ok(leaves) => match self.eq_leaves_found(d, leaves, &given) {
                Some(bad) => bad,
                None => return,
            },
            Err(bad) => bad,
        };
        // What is wrong with a type that has an error in it is that error.
        if self.type_in_error(d.lvl, &d.ty) {
            return;
        }
        // The names in scope, only for a message: copying them at every
        // comparison would take time growing with the square of the locals.
        let names = d.names.scope();
        let shown = crate::core::show_marked(&self.g, &names, &quote(&self.g, d.lvl, &d.ty));
        let why = match &bad {
            Bad::Var(v) => self.own_var_why(&names, d.lvl, &d.ty, v, d.owner),
            _ => None,
        };
        let why = why.unwrap_or_else(|| self.bad_why(&names, d.lvl, &d.ty, &bad));
        let mut diag = Diagnostic::error("E0263", text!("{} can't compare `{shown}`: {why}", d.what), d.span).with_label(text!("has type `{shown}`"));
        // Compared with `None`: whether it holds a value needs no `Eq`.
        if let Some(help) = d.none_test.as_ref().and_then(|t| self.none_test_help(&d.what, t)) {
            self.err(diag.with_help(help));
            return;
        }
        match &bad {
            Bad::NoEq(f) => match self.force(f) {
                Val::Pi(..) => diag = diag.with_help(text!("compare what the functions return instead, such as `{}`", self.prelude_example("f x == g x", false))),
                Val::TyCon(id, _) if self.is_action(&Val::TyCon(id, vec![].into())) => {
                    diag = diag.with_help(text!("compare what the actions give instead: bind each with `<-` in a `do` block"))
                }
                Val::TyCon(id, _) if self.fields_hidden(id) => {
                    if let Some(h) = self.eq_instance_help(id) {
                        diag = diag.with_help(h);
                    }
                }
                Val::TyCon(id, _) if self.no_equality(id).is_none() => diag = diag.with_help(text!("compare the fields that are kept when the program runs instead")),
                _ => {}
            },
            Bad::Var(v) => {
                if let Val::Neutral(Head::Var(l), _) = self.force(v) {
                    let clause = self.eq_clause_shown(&crate::core::show_marked(&self.g, &names, &quote(&self.g, d.lvl, v)));
                    if let Some(h) = self.eq_help(d.owner, l, &clause) {
                        diag = diag.with_help(h);
                    }
                }
            }
            _ => {}
        }
        self.err(diag);
    }

    /// The `help:` for `what` (`==` or `!=`) comparing `side` (as quoted,
    /// and whether it is one term) with `None`, at a type that can't be
    /// compared: `std.core`'s `is_none` or `is_some`, which need no `Eq`.
    fn none_test_help(&self, what: &str, (side, atom): &(Text, bool)) -> Option<Text> {
        let (f, says) = if what == "`!=`" { ("is_some", text!("holds a value")) } else { ("is_none", text!("holds no value")) };
        let def = match self.modules.get("std.core")?.values.get(f)? {
            Sym::Def(d) => *d,
            _ => return None,
        };
        let arg = if *atom { side.clone() } else { text!("({side})") };
        // Named as this module refers to it, by a path that resolves
        // there: `is_some` in scope, else through `std.core` as imported
        // (`core.is_some`), else in full (`std.core.is_some`).
        Some(text!("`{} {arg}` says whether `{side}` {says}, without comparing it", self.named_def(def)))
    }

    /// `Eq` for each of the types `d`'s comparison leaves to be decided:
    /// `None` if each has it, else why one hasn't.
    fn eq_leaves_found(&mut self, d: &Deferred, leaves: Vec<Val>, given: &[(usize, TyId, Vec<Val>)]) -> Option<Bad> {
        let eq = self.eq_class()?;
        for leaf in leaves {
            let req = super::classes::InstReq {
                meta: Val::Error,
                class: eq,
                tys: vec![leaf.clone()],
                lvl: d.lvl,
                names: d.names.clone(),
                described: Vec::new(),
                span: d.span,
                owner: d.owner,
                in_spec: true,
                ghost: false,
                given: given.to_vec(),
                holder: None,
                assoc: None,
                fallback: None,
                cx: None,
                of_type: None,
                instance_sig: None,
                delayed: true,
                taken: false,
                used_by: None,
                logic: true,
            };
            self.eq_missing = None;
            self.ctx_missing = None;
            match self.find_dict(&req, eq, std::slice::from_ref(&leaf), &mut Vec::new()) {
                Ok(_) => {}
                // Not known: reported where it is.
                Err(super::classes::NoDict::Unknown) => {}
                Err(_) => {
                    return Some(match self.eq_missing.take() {
                        // The leaf itself, a variable.
                        Some((t, Bad::Var(_))) if tm_eq(&quote(&self.g, d.lvl, &self.force(&t)), &quote(&self.g, d.lvl, &self.force(&leaf))) => Bad::Var(leaf),
                        // Inside an abstract type's instance's context: the
                        // abstract type is what doesn't compare.
                        _ => Bad::NoEq(leaf),
                    });
                }
            }
        }
        None
    }

    /// The `help:` for comparing another module's abstract type `id` that
    /// has no `instance Eq`: the instance its module can declare, where
    /// that module is in this package (§6 rule 7) and its fields compare.
    pub(super) fn eq_instance_help(&self, id: TyId) -> Option<Text> {
        let ti = &self.g.tys[id.0 as usize];
        if self.package_of(&ti.module) != self.package_of(&self.cur) {
            return None;
        }
        let eq = self.eq_class()?;
        let n = ti.params.len() - ti.dicts;
        let names: Vec<Name> = ti.params.iter().map(|(x, _)| x.clone()).collect();
        let generic = Val::TyCon(id, (0..ti.params.len()).map(Val::var).collect::<Vec<_>>().into());
        // The parameters its fields need `Eq` of.
        let mut needs: Vec<Text> = Vec::new();
        for (f, _) in self.field_types_of(&generic, id) {
            for leaf in self.eq_leaves(&f, ti.params.len()).ok()? {
                match self.force(&leaf) {
                    Val::Neutral(Head::Var(l), sp) if sp.is_empty() && l < n => {
                        let c = self.eq_clause_shown(&local_named(&names[l]));
                        if !needs.contains(&c) {
                            needs.push(c);
                        }
                    }
                    _ => return None,
                }
            }
        }
        let head = std::iter::once(self.named_ty(id)).chain(names[..n].iter().map(|x| local_named(x))).collect::<Vec<_>>().joined(" ");
        let head = if n > 0 { text!("({head})") } else { head };
        let ctx = if needs.is_empty() { Text::new() } else { text!(" : {}", needs.joined(", ")) };
        Some(text!("declare `instance {} {head}{ctx}` in `{}`", self.named_ty(eq), module_named(&ti.module)))
    }

    /// The types of the fields of type constructor `id` at `t`'s
    /// arguments, each with its constructor and position. An earlier
    /// field's value isn't known here: it is `Val::Error`.
    fn field_types_of(&self, t: &Val, id: TyId) -> Vec<(Val, (ConId, usize))> {
        let Val::TyCon(_, args) = t else { return Vec::new() };
        let mut out = Vec::new();
        for c in self.g.tys[id.0 as usize].ctors.clone() {
            for (i, f) in self.g.cons[c.0 as usize].fields.iter().enumerate() {
                let mut env = args.to_vec();
                env.extend(std::iter::repeat_n(Val::Error, i));
                out.push((eval(&self.g, &crate::core::Env::from(env), &f.3), (c, i)));
            }
        }
        out
    }

    /// This module's `instance Eq`s, each checked against its type's
    /// fields: each field's type must compare, with the instance's
    /// context.
    pub(super) fn check_eq_instances(&mut self) {
        let Some(eq) = self.eq_class() else { return };
        let mine: Vec<super::classes::InstInfo> =
            self.instances.iter().filter(|((c, _), _)| *c == eq).flat_map(|(_, v)| v.iter()).filter(|i| i.module == self.cur).cloned().collect();
        for inst in mine {
            let Some(super::classes::InstPat::Head(id, vs)) = inst.pats.first().cloned() else { continue };
            let (n, dicts, one_ctor) = {
                let ti = &self.g.tys[id.0 as usize];
                if ti.ctors.is_empty() {
                    continue;
                }
                (ti.params.len(), ti.dicts, ti.ctors.len() == 1)
            };
            if vs.len() + dicts != n {
                continue;
            }
            // The instance's variables, then its context's dictionaries.
            let names: Vec<Name> = self.binder_names(inst.def);
            let mut args: Vec<Val> = vs.iter().map(|v| Val::var(*v)).collect();
            args.extend(std::iter::repeat_n(Val::Error, dicts));
            let mut given: Vec<(usize, TyId, Vec<Val>)> =
                inst.context.iter().enumerate().map(|(k, (c, cvs))| (inst.n_vars + k, *c, cvs.iter().map(|v| Val::var(*v)).collect())).collect();
            // Its type's header's clauses (#385), implied after its context.
            let base = inst.n_vars + inst.context.len();
            let implied = self.inst_implied.get(&inst.def).cloned().unwrap_or_default();
            for (k, t) in implied.iter().enumerate() {
                if let Val::TyCon(c, cargs) = self.force(&eval(&self.g, &self.g.id_env(base + k), t)) {
                    given.push((base + k, c, cargs.to_vec()));
                }
            }
            let lvl = base + implied.len();
            let ty = Val::TyCon(id, args.into());
            let ty_shown = crate::core::show_marked(&self.g, &names, &quote(&self.g, lvl, &ty));
            // A type whose fields every module that sees it sees: `Eq` is
            // found from them, so the instance says nothing.
            if !self.g.tys[id.0 as usize].is_abstract {
                let eq_name = self.named_ty(eq);
                self.err(
                    Diagnostic::warning(
                        "W025",
                        text!("`instance {eq_name}` for `{ty_shown}` is redundant: `{ty_shown}`'s fields are visible wherever it is, so `{eq_name}` is found from them"),
                        inst.span,
                    )
                    .with_label(text!("this instance can go"))
                    .with_help(text!("remove the instance")),
                );
            }
            for (ft, (c, i)) in self.field_types_of(&ty, id) {
                let bad = match self.eq_leaves(&ft, lvl) {
                    Err(bad) => Some(bad),
                    Ok(leaves) => {
                        let d = Deferred {
                            none_test: None,
                            givens: Vec::new(),
                            scope: None,
                            ty: ft.clone(),
                            kind: OpClass::Comparable,
                            span: inst.span,
                            what: Text::new(),
                            lvl,
                            names: names[..lvl.min(names.len())].iter().cloned().collect(),
                            owner: Some(inst.def),
                            lit: None,
                            site: None,
                        };
                        self.eq_leaves_found(&d, leaves, &given)
                    }
                };
                let Some(bad) = bad else { continue };
                if self.type_in_error(lvl, &ft) {
                    continue;
                }
                let why = self.bad_why(&names, lvl, &ft, &bad);
                let why = if why.starts_with("it ") { why.part(3..) } else { why };
                let field = field_named(&self.g.cons[c.0 as usize].fields[i].0);
                let field = if one_ctor { text!("field `{field}`") } else { text!("constructor `{}`'s field `{field}`", self.named_con(c)) };
                let mut diag = Diagnostic::error("E0263", text!("`{ty_shown}`'s {field} {why}, so `{ty_shown}` can't be compared"), inst.span)
                    .with_label(text!("`{ty_shown}`'s values can't be compared"));
                if let Bad::Var(v) = &bad {
                    if let Val::Neutral(Head::Var(l), _) = self.force(v) {
                        let clause = self.eq_clause_shown(&crate::core::show_marked(&self.g, &names, &quote(&self.g, lvl, v)));
                        if let Some(h) = self.eq_help(Some(inst.def), l, &clause) {
                            diag = diag.with_help(h);
                        }
                    }
                }
                self.err(diag);
                break;
            }
        }
    }

    /// Why a type holding `t` (`Bad::Var`), headed by a variable, can't
    /// be compared.
    fn var_why<S: crate::core::Scope + ?Sized>(&self, names: &S, lvl: usize, ty: &Val, t: &Val) -> Text {
        if tm_eq(&quote(&self.g, lvl, &self.force(ty)), &quote(&self.g, lvl, &self.force(t))) {
            text!("it could be a function type")
        } else {
            text!("it contains `{}`, which could be a function type", crate::core::show_marked(&self.g, names, &quote(&self.g, lvl, t)))
        }
    }

    /// The uses of generic functions and dictionaries in this module's
    /// compiled code: the type parameters each needs described (#170).
    /// A dictionary a call of a class's function is given, where the call
    /// is its instance's function's (`known_instance`, §14), isn't built:
    /// the call is a use of that function, with the arguments it is given.
    pub(super) fn resolve_insts(&mut self) {
        let mut uses = std::mem::take(&mut self.insts);
        let calls: HashMap<MetaId, (usize, Tm)> = std::mem::take(&mut self.class_call_insts).into_iter().map(|(m, l, t)| (m, (l, t))).collect();
        for (dict, meta) in std::mem::take(&mut self.dict_insts) {
            match meta.and_then(|m| calls.get(&m)).and_then(|(l, call)| self.direct_use(&dict, *l, call)) {
                Some(direct) => uses.extend(direct),
                None => uses.push(dict),
            }
        }
        self.resolve_descs(&uses);
    }

    /// The use of a known instance's function that `call` (of a class's
    /// function, at level `lvl`) is, in the place of `dict`, the use of
    /// the dictionary it is given (none, where the function takes no type
    /// arguments); `None` where the call reads a dictionary built for it.
    fn direct_use(&self, dict: &Inst, lvl: usize, call: &Tm) -> Option<Option<Inst>> {
        if lvl != dict.lvl {
            return None;
        }
        let call = crate::core::zonk_metas(&self.g, lvl, call);
        let direct = crate::native::ir::known_instance(&self.g, &call)?;
        let mut spine = Vec::new();
        let mut h = &direct;
        while let Tm::App(f, a, i, _, _) = h {
            spine.push((a.clone(), *i));
            h = f;
        }
        let Tm::Def(f) = h else { return None };
        // Its arguments by position: the implicit ones, and the explicit
        // type arguments it is given (§9.11).
        let env = self.g.id_env(lvl);
        let implicit = spine.iter().rev().take_while(|(_, i)| *i == Icit::Impl).count();
        let explicit = self.type_former_binders(*f).into_iter().filter(|(k, _, imp)| !imp && *k < spine.len()).map(|(k, _, _)| k + 1).max();
        let n = explicit.unwrap_or(0).max(implicit);
        let args: Vec<Val> = spine.iter().rev().take(n).map(|(a, _)| eval(&self.g, &env, a)).collect();
        if args.is_empty() {
            return Some(None);
        }
        Some(Some(Inst { callee: *f, args, ..dict.clone() }))
    }
}
