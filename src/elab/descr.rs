//! Showing values by type (#170, §9.11). A function that shows values of
//! a type parameter (`debug`), itself or through a function it calls with
//! it, is passed that type's descriptor rather than only its layout, so
//! the runtime shows them as their type says. The requirement is closed
//! over each module's uses of generic functions, as #614 (b)'s is for
//! `==`; each type argument it reaches must be known when the program is
//! compiled: one that depends on a value known only at run time is E0293.

use super::*;
use std::collections::BTreeSet;

/// Why a type can't be described when the program is compiled.
enum Why {
    /// It depends on this variable, which isn't a type parameter.
    Var(usize),
    /// It holds a field (type, constructor, field) whose type is computed
    /// from something not kept when the program runs (at this level).
    NotKept(TyId, ConId, usize, usize),
}

impl Elab {
    /// The positions of `d`'s leading binders that are types or type
    /// constructors.
    fn type_formers(&self, d: DefId) -> Vec<(usize, Name)> {
        self.type_former_binders(d).into_iter().map(|(k, x, _)| (k, x)).collect()
    }

    /// The same, with whether each is implicit.
    pub(super) fn type_former_binders(&self, d: DefId) -> Vec<(usize, Name, bool)> {
        let mut out = Vec::new();
        let mut v = eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty);
        let mut k = 0;
        while let Val::Pi(x, _, icit, dom, c, _) = self.force(&v) {
            if crate::core::is_type_former(&quote(&self.g, k, &dom)) {
                out.push((k, x.clone(), icit == Icit::Impl));
            }
            v = apply_closure(&self.g, &c, Val::var(k));
            k += 1;
        }
        out
    }

    /// The type variables a descriptor of `ty` is built from (`vars`), and
    /// the variables it depends on that aren't types (`values`): what it
    /// is can only be known when the program runs.
    /// However deep the type: a worklist.
    fn desc_vars(&self, ty: &Val, lvl: usize, vars: &mut BTreeSet<usize>, values: &mut BTreeSet<usize>) {
        let mut work = vec![ty.clone()];
        while let Some(ty) = work.pop() {
            match self.force(&ty) {
                // A type a sealed function gives (§6), or one computed from
                // its call, or a type constructor that is a function: from
                // every variable it mentions.
                ty @ (Val::Neutral(Head::Def(_) | Head::Prim(..), _) | Val::Lam(..)) => {
                    let mut free = BTreeSet::new();
                    crate::core::free_vars(&quote(&self.g, lvl, &ty), 0, &mut free);
                    vars.extend(free.into_iter().map(|i| lvl - 1 - i));
                }
                Val::TyCon(id, args) => {
                    let params = self.g.tys[id.0 as usize].params.clone();
                    let needed = crate::core::value_params_needed(&self.g, id);
                    for (k, a) in args.iter().enumerate() {
                        if params.get(k).is_some_and(|(_, t)| crate::core::is_type_former(t)) {
                            work.push(a.clone());
                        } else if needed.contains(&k) {
                            // A value the type's fields' types are computed
                            // from: in the descriptor, so known when compiled.
                            let mut free = BTreeSet::new();
                            crate::core::free_vars(&quote(&self.g, lvl, a), 0, &mut free);
                            values.extend(free.into_iter().map(|i| lvl - 1 - i));
                        }
                    }
                }
                Val::Neutral(Head::Var(l), sp) => match sp.as_slice() {
                    [] => {
                        vars.insert(l);
                    }
                    // A class's type kept in a dictionary (#133).
                    [Elim::Field(c, i)] if self.g.is_dict_type_field(*c, *i) => {}
                    // A type constructor parameter applied (M25), or a type
                    // computed from a value (`if b then U8 else Int`): which
                    // of the two the variable is decides.
                    _ => {
                        vars.insert(l);
                        for e in sp.iter() {
                            if let Elim::App(a, _) = e {
                                work.push(a.clone());
                            } else {
                                values.insert(l);
                            }
                        }
                    }
                },
                _ => {}
            }
        }
    }

    /// A field of `id`'s, or of a type its fields hold, whose type is
    /// computed from something not kept when the program runs: its type,
    /// constructor, field, and that something's level (the type's
    /// parameters, then the fields).
    fn not_kept(&self, id: TyId, seen: &mut BTreeSet<u32>) -> Option<(TyId, ConId, usize, usize)> {
        if !seen.insert(id.0) {
            return None;
        }
        for c in self.g.tys[id.0 as usize].ctors.clone() {
            let ci = &self.g.cons[c.0 as usize];
            let np = self.g.arity_ty(id);
            for k in 0..ci.fields.len() {
                if !self.g.is_runtime_field(c, k) || ci.fields[k].2 != Icit::Expl {
                    continue;
                }
                if let crate::core::FieldType::NotKept(l) = crate::core::field_type(&self.g, c, k) {
                    return Some((id, c, k, l));
                }
                let env = (0..np + k).map(Val::var).collect::<crate::core::Env>();
                let mut found = None;
                self.each_tycon(&eval(&self.g, &env, &ci.fields[k].3), np + k, &mut |t| {
                    if found.is_none() {
                        found = self.not_kept(t, seen);
                    }
                });
                if found.is_some() {
                    return found;
                }
            }
        }
        None
    }

    /// `f` on each type constructor `ty`, under `lvl` variables, applies,
    /// however deep: a worklist. In a type a function computes, those its
    /// code mentions: which one it gives is known when the program runs.
    fn each_tycon(&self, ty: &Val, lvl: usize, f: &mut dyn FnMut(TyId)) {
        let mut work = vec![ty.clone()];
        while let Some(ty) = work.pop() {
            match self.force(&ty) {
                Val::TyCon(id, args) => {
                    f(id);
                    work.extend(args.iter().rev().cloned());
                }
                Val::Lit(_) | Val::Univ(_) => {}
                ty => {
                    let mut seen = BTreeSet::new();
                    let mut code = vec![quote(&self.g, lvl, &ty)];
                    while let Some(t) = code.pop() {
                        self.types_in(&t, f, &mut |d| {
                            let info = &self.g.defs[d.0 as usize];
                            if crate::core::is_type_former(&info.ty) && seen.insert(d) {
                                code.extend(info.body.clone());
                            }
                        });
                    }
                }
            }
        }
    }

    /// `f` on each type constructor `t` mentions, `g` on each definition.
    fn types_in(&self, t: &Tm, f: &mut dyn FnMut(TyId), g: &mut dyn FnMut(DefId)) {
        match t {
            Tm::TyCon(id) | Tm::TyConApp(id, _) => f(*id),
            Tm::Def(d) => g(*d),
            _ => {}
        }
        t.each_sub(|x, _| self.types_in(x, f, g));
    }

    /// The type parameters of `owner` that `ty` (at level `lvl`) needs
    /// described, or why it can't be described. The variables at
    /// `described`'s levels are given their descriptors (`Cx::described`).
    fn check_described(&self, ty: &Val, lvl: usize, owner: Option<DefId>, described: &[usize]) -> Result<Vec<usize>, Why> {
        let (mut vars, mut values) = (BTreeSet::new(), BTreeSet::new());
        self.desc_vars(ty, lvl, &mut vars, &mut values);
        let params = owner.map(|d| self.type_formers(d)).unwrap_or_default();
        if let Some(l) = values.iter().next() {
            return Err(Why::Var(*l));
        }
        let mut seen = BTreeSet::new();
        let mut found = None;
        self.each_tycon(ty, lvl, &mut |t| {
            if found.is_none() {
                found = self.not_kept(t, &mut seen);
            }
        });
        if let Some((t, c, k, l)) = found {
            return Err(Why::NotKept(t, c, k, l));
        }
        let mut out = Vec::new();
        for l in vars {
            if described.contains(&l) {
                continue;
            }
            if params.iter().any(|(k, _)| *k == l) {
                out.push(l);
            } else {
                return Err(Why::Var(l));
            }
        }
        Ok(out)
    }

    /// The levels of the variables the class's types in a dictionary are
    /// built from, where `t` (under `depth` binders from the top of a
    /// function's body) builds one (#133): kept as descriptors (#170).
    fn dict_type_vars(&self, t: &Tm, depth: usize, out: &mut BTreeSet<usize>) {
        let (h, args) = t.spine();
        let con = match (t, h) {
            (Tm::ConApp(c, _), _) => Some(*c),
            (_, Tm::Con(c)) if args.len() == self.g.arity_con(*c) => Some(*c),
            _ => None,
        };
        if let Some(c) = con {
            let all: Vec<&Tm> = match t {
                Tm::ConApp(_, xs) => xs.iter().collect(),
                _ => args.iter().map(|a| &***a).collect(),
            };
            let np = self.g.arity_ty(self.g.cons[c.0 as usize].ty);
            for k in 0..self.g.cons[c.0 as usize].fields.len() {
                if self.g.is_dict_type_field(c, k) {
                    if let Some(a) = all.get(np + k) {
                        let mut free = BTreeSet::new();
                        crate::core::free_vars(a, 0, &mut free);
                        out.extend(free.into_iter().filter(|i| *i < depth).map(|i| depth - 1 - i));
                    }
                }
            }
        }
        t.each_sub(|x, n| self.dict_type_vars(x, depth + n, out));
    }

    /// The type parameters of `i`'s caller that its callee's requirement
    /// needs described, with why.
    fn desc_found(&self, i: &Inst, found: &mut Vec<(DefId, Vec<usize>, EqReq)>) {
        let (Some(caller), Some(reqs)) = (i.caller, self.desc_reqs.get(&i.callee)) else { return };
        for (k, why) in reqs {
            let Some(arg) = i.args.get(*k) else { continue };
            if let Ok(params) = self.check_described(arg, i.lvl, Some(caller), &i.described) {
                found.push((caller, params, why.clone()));
            }
        }
    }

    /// Add what `desc_found` found to the callers' requirements: the
    /// callers whose requirement grew.
    fn desc_grow(&mut self, found: Vec<(DefId, Vec<usize>, EqReq)>) -> Vec<DefId> {
        let mut grew = Vec::new();
        for (caller, params, why) in found {
            let names = self.type_formers(caller);
            let mine = self.desc_reqs.entry(caller).or_default();
            for p in params {
                if let std::collections::btree_map::Entry::Vacant(e) = mine.entry(p) {
                    let name = names.iter().find(|(q, _)| *q == p).map(|(_, n)| n.clone()).unwrap_or_else(|| why.param.clone());
                    e.insert(EqReq { root: why.root, param: name });
                    grew.push(caller);
                }
            }
        }
        grew.sort_unstable();
        grew.dedup();
        grew
    }

    /// Close the requirement over this module's uses of generic functions,
    /// record it for code generation, then check every use.
    pub(super) fn resolve_descs(&mut self, insts: &[Inst]) {
        if self.g.well_known.debug.is_none() {
            // `std.string`'s `debug`, the derived `Debug` (#126): the
            // runtime's printer, a builtin.
            self.g.well_known.debug =
                self.g.defs.iter().position(|d| &*d.module == "std.string" && &*d.name == "debug" && d.body.is_none()).map(|i| DefId(i as u32));
        }
        // The functions whose requirements this call changes: only theirs
        // are copied out at the end, not every function's after each group
        // of a module's declarations (#926).
        let mut changed_reqs: Vec<DefId> = Vec::new();
        // The runtime's printer, and the prelude's `size`, which counts a
        // value's elements by its type (§5.3).
        for root in [self.g.well_known.debug, self.size_fn()].into_iter().flatten() {
            if !self.desc_reqs.contains_key(&root) {
                if let Some((k, name)) = self.type_formers(root).into_iter().next() {
                    self.desc_reqs.entry(root).or_default().insert(k, EqReq { root, param: name });
                    changed_reqs.push(root);
                }
            }
        }
        // A class's function's own type variables (`u` in `fn measure xs :
        // xs~List u` of `class Measure t`), each an implicit parameter of its
        // field in the dictionary (§9.8): whichever instance's function the
        // dictionary holds may show values of them, so every call gives
        // their descriptors, and the dictionary's field passes them on.
        let mut fresh: Vec<DefId> = self.class_methods.iter().filter(|f| !self.class_methods_described.contains(f)).copied().collect();
        fresh.sort_unstable();
        for f in fresh {
            let Some(layout) = self.method_layout(f) else { continue };
            self.class_methods_described.insert(f);
            for (k, name, implicit) in self.type_former_binders(f) {
                if implicit && k != layout.dict && layout.class_type(k).is_none() {
                    self.desc_reqs.entry(f).or_default().entry(k).or_insert(EqReq { root: f, param: name });
                    changed_reqs.push(f);
                }
            }
        }
        // An instance whose class's types are built from its own types: its
        // dictionary keeps their descriptors. Each dictionary once, when its
        // body is known.
        let mut waiting = Vec::new();
        for d in std::mem::take(&mut self.dicts_to_describe) {
            let Some(body) = self.g.defs[d.0 as usize].body.clone() else {
                waiting.push(d);
                continue;
            };
            let mut vars = BTreeSet::new();
            self.dict_type_vars(&body, 0, &mut vars);
            let names = self.type_formers(d);
            for l in vars {
                if let Some((_, name)) = names.iter().find(|(k, _)| *k == l) {
                    self.desc_reqs.entry(d).or_default().entry(l).or_insert(EqReq { root: d, param: name.clone() });
                    changed_reqs.push(d);
                }
            }
        }
        self.dicts_to_describe = waiting;
        // The module's uses, by the function each calls, kept until its
        // end: a requirement found later (a dictionary's, once its
        // instance's functions are checked) reaches the callers checked
        // before it. Each use is looked at again only when its callee's
        // requirement grows.
        for i in insts {
            self.desc_uses.entry(i.callee).or_default().push(i.clone());
        }
        // This call's uses first; then, whenever a function's requirement
        // grows, every use of it the module has.
        let mut found = Vec::new();
        for i in insts {
            self.desc_found(i, &mut found);
        }
        let mut work = changed_reqs.clone();
        work.extend(self.desc_grow(found));
        while let Some(callee) = work.pop() {
            changed_reqs.push(callee);
            let mut found = Vec::new();
            if let Some(uses) = self.desc_uses.get(&callee) {
                for i in uses {
                    self.desc_found(i, &mut found);
                }
            }
            work.extend(self.desc_grow(found));
        }
        changed_reqs.sort_unstable();
        changed_reqs.dedup();
        for d in &changed_reqs {
            self.g.well_known.desc_params.insert(*d, self.desc_reqs[d].keys().copied().collect());
        }
        // Every use whose callee's requirement is new or grew: those of
        // this call, and the module's earlier ones of a function whose
        // requirement grew.
        let mut to_check: Vec<Inst> = insts.to_vec();
        for d in &changed_reqs {
            to_check.extend(self.desc_uses.get(d).into_iter().flatten().cloned());
        }
        for i in &to_check {
            let reqs: Vec<(usize, EqReq)> = match self.desc_reqs.get(&i.callee) {
                Some(r) => r.iter().map(|(k, v)| (*k, v.clone())).collect(),
                None => continue,
            };
            for (k, why) in reqs {
                let Some(arg) = i.args.get(k) else { continue };
                let Err(why_not) = self.check_described(arg, i.lvl, i.caller, &i.described) else { continue };
                if !self.desc_reported.insert((i.span.start, i.span.end, k)) {
                    continue;
                }
                let callee = self.named_def(i.callee);
                let param = self.type_formers(i.callee).into_iter().find(|(p, _)| *p == k).map(|(_, n)| local_named(&n)).unwrap_or_default();
                let root = self.named_def(why.root);
                let root_home = module_named(&self.g.defs[why.root.0 as usize].module);
                // A class's function: whichever instance's function a
                // dictionary holds may show or measure them.
                let by_class = self.class_methods_described.contains(&why.root);
                let through = if why.root == i.callee {
                    if by_class { text!(" (through its instances)") } else { Text::new() }
                } else if self.hidden_from(&self.cur, crate::core::Marked::Def(why.root)) {
                    // Another package's private function isn't named (§6 rule 9).
                    text!(" (through a private function of `{root_home}`)")
                } else if by_class && *local_named(&why.param) == *param {
                    text!(" (through the instances of `{root}`)")
                } else if by_class {
                    text!(" (through the instances of `{root}`, as `{}`)", local_named(&why.param))
                } else if *local_named(&why.param) == *param {
                    text!(" (through `{root}`)")
                } else {
                    text!(" (through `{root}`, as `{}`)", local_named(&why.param))
                };
                let arg_tm = quote(&self.g, i.lvl, arg);
                let names = i.names.scope();
                let shown = crate::core::show_marked(&self.g, &names, &arg_tm);
                let verb = if by_class {
                    text!("may show or measure")
                } else if self.is_size_fn(why.root) {
                    text!("measures")
                } else {
                    text!("shows")
                };
                let label = match why_not {
                    // The type is the variable itself: a type given only
                    // when the program runs.
                    Why::Var(l) if matches!(arg_tm, Tm::Var(v) if i.lvl - 1 - v == l) => {
                        text!("`{param}` is `{shown}` here, a type known only when the program runs")
                    }
                    Why::Var(l) => {
                        let var = i.lvl.checked_sub(1 + l).map_or_else(|| text!("_"), |v| crate::core::show_marked(&self.g, &names, &Tm::Var(v)));
                        text!("`{param}` is `{shown}` here, which depends on `{var}`")
                    }
                    Why::NotKept(t, c, k, l) => {
                        let ti = &self.g.tys[t.0 as usize];
                        let np = ti.params.len();
                        let ci = &self.g.cons[c.0 as usize];
                        let from = if l < np { local_named(&ti.params[l].0) } else { field_named(&ci.fields[l - np].0) };
                        text!(
                            "`{param}` is `{shown}` here, and the type of `{}`'s field `{}` is computed from `{from}`, which isn't kept when the program runs",
                            self.named_ty(t), field_named(&ci.fields[k].0)
                        )
                    }
                };
                self.err(
                    Diagnostic::error(
                        "E0293",
                        text!("`{callee}` {verb} values of type `{param}`{through}, so `{param}` must be known when the program is compiled"),
                        i.span,
                    )
                    .with_label(label),
                );
            }
        }
    }
}
