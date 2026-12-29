//! What dictionaries hold, as strict positivity takes them (SPEC §5.2).
//!
//! A type whose header has a class's clause (`record W t : Carrier t`) may
//! have a field of the class's type (`c~Carrier.C t`), so what a `W Unit`
//! holds is what `Carrier`'s instance for `Unit` gives. Its dictionary is a
//! parameter of the type, and stands for several types: each the class gives
//! is a parameter of its own here, after the written ones, and the
//! dictionary's own place holds all that can be read from it (its class's
//! types, and those of the dictionaries that its clauses hold).
//!
//! What an instance gives is a type of its own too (`DictTy`), whose
//! parameters are the instance's: `Carrier.C Unit` is that type, with the one
//! field `Bad -> Int` where the instance has `type C = Bad -> Int`. So an
//! instance is one of the declarations that hold each other, wherever it is
//! declared, and a type it gives is checked as a type's field is.
//!
//! `DictVars::canon` writes a type this way.

use super::*;

/// A type that an instance gives for a type of its class, or all of them,
/// with those of the dictionaries its own holds.
pub struct DictTy {
    /// The function building the instance's dictionary.
    pub inst: DefId,
    /// The field of the class's record; `None`: all that can be read.
    pub read: Option<usize>,
    pub module: String,
    /// Of the instance's parameters, as `TyInfo` has them.
    pub uses: Uses,
    /// Those it holds only negatively, as `TyInfo::negative`.
    pub negative: Vec<bool>,
}

/// How a type holds its parameters (`TyInfo`'s fields of these names).
#[derive(Default, PartialEq)]
pub struct Uses {
    pub positive: Vec<bool>,
    pub phantom: Vec<bool>,
    pub links: Vec<(usize, usize, bool)>,
    pub fixed: Vec<bool>,
}

/// `Uses`, wherever it is kept.
#[derive(Clone, Copy)]
pub(super) struct UsesOf<'a> {
    pub(super) positive: &'a [bool],
    pub(super) negative: &'a [bool],
    pub(super) phantom: &'a [bool],
    pub(super) links: &'a [(usize, usize, bool)],
    pub(super) fixed: &'a [bool],
}

/// The parameters that dictionaries add, for a declaration with `np`
/// parameters as written and `nf` fields after them.
pub(super) struct DictVars {
    np: usize,
    nf: usize,
    /// The dictionary (a parameter, by position), and the type read from it.
    reads: Vec<(usize, ConId, usize)>,
}

/// A dictionary, as written in a type.
enum Dict {
    /// The variable, by index.
    Var(usize),
    /// One held by the dictionary the variable is.
    Within(usize),
    /// An instance's, at its arguments.
    Inst(DefId, Vec<Tm>),
    /// None was found, which is reported (E0284).
    Missing,
    Unknown,
}

/// The number of the `k`th of `Elab::dict_tys`: from the last one down, so
/// that none is a declared type's.
fn numbered(k: usize) -> TyId {
    TyId(u32::MAX - k as u32)
}

impl DictVars {
    /// How many parameters there are with those added.
    pub(super) fn arity(&self) -> usize {
        self.np + self.reads.len()
    }

    /// How many variables it has as written.
    pub(super) fn written(&self) -> usize {
        self.np + self.nf
    }

    /// The parameters that hold what the dictionaries `of` give: the
    /// dictionaries, and the types read from them.
    pub(super) fn held_by(&self, of: &[usize]) -> Vec<usize> {
        let read = self.reads.iter().enumerate().filter(|(_, r)| of.contains(&r.0)).map(|(k, _)| self.np + k);
        of.iter().copied().chain(read).collect()
    }

    /// The dictionary, and the type read from it, that parameter `p` is.
    pub(super) fn read(&self, p: usize) -> Option<(usize, ConId, usize)> {
        self.reads.get(p.checked_sub(self.np)?).copied()
    }

    /// The types of the variables, those added too, by level. `params` and
    /// `fields` are as written, each over those before it.
    pub(super) fn tys<'t>(&self, el: &Elab, params: impl IntoIterator<Item = &'t Tm>, fields: impl IntoIterator<Item = &'t Tm>) -> Vec<Val> {
        let at = |t: &Tm, depth: usize| eval(&el.g, &el.g.id_env(depth), t);
        let mut out: Vec<Val> = params.into_iter().enumerate().map(|(k, t)| at(t, k)).collect();
        // A class's types are of type `Type`.
        out.extend(self.reads.iter().map(|_| Val::Univ(0)));
        for (k, t) in fields.into_iter().enumerate() {
            let t = crate::core::rename_free(t, 0, &|i| if i < k { i } else { i + self.reads.len() });
            out.push(at(&t, self.arity() + k));
        }
        out
    }

    /// The index of written variable `i`, once the parameters are added.
    fn var(&self, i: usize) -> usize {
        if i < self.nf { i } else { i + self.reads.len() }
    }

    /// `t`, under `under` binders inside the declaration: each class's type
    /// a type or a parameter of its own, and each type that takes
    /// dictionaries at the types read from them too.
    pub(super) fn canon(&self, el: &Elab, t: &Tm, under: usize) -> Tm {
        let depth = under + self.np + self.nf;
        if let Some((dict, c, i)) = el.class_type_read(t) {
            if let Some(r) = self.read_of(el, &dict, c, i, under) {
                return r;
            }
        }
        match t {
            Tm::Var(i) if *i >= under => Tm::Var(under + self.var(i - under)),
            Tm::TyCon(_) | Tm::TyConApp(..) | Tm::App(..) => {
                let Some((id, args)) = super::positivity::type_at(t) else { return t.map_sub(|x, k| self.canon(el, x, under + k)) };
                let params = &el.g.tys[id.0 as usize].params;
                if args.is_empty() || args.len() != params.len() {
                    return t.map_sub(|x, k| self.canon(el, x, under + k));
                }
                Tm::TyConApp(id, self.args(el, params.iter().map(|p| &p.1), &args, under))
            }
            // A dictionary given to a function.
            Tm::Field(..) if matches!(el.dict_named(t, depth), Dict::Var(_) | Dict::Within(_)) => self.dict(el, t, under),
            _ => t.map_sub(|x, k| self.canon(el, x, under + k)),
        }
    }

    /// The arguments `args` for parameters of types `params`, with the types
    /// read from each dictionary after them.
    fn args<'t>(&self, el: &Elab, params: impl Iterator<Item = &'t Tm>, args: &[Tm], under: usize) -> Vec<Tm> {
        let mut out = Vec::new();
        let mut read = Vec::new();
        for (p, a) in params.zip(args) {
            let Some(c) = el.dict_con(p) else {
                out.push(self.canon(el, a, under));
                continue;
            };
            out.push(self.dict(el, a, under));
            for i in el.types_read(c) {
                let field = || Tm::Field(Rc::new(a.clone()), c, i, crate::core::Pos::NONE).map_sub(|x, k| self.canon(el, x, under + k));
                read.push(self.read_of(el, a, c, i, under).unwrap_or_else(field));
            }
        }
        out.extend(read);
        out
    }

    /// Type `i` read from `dict`, of the class whose record is built by `c`.
    fn read_of(&self, el: &Elab, dict: &Tm, c: ConId, i: usize, under: usize) -> Option<Tm> {
        match el.dict_named(dict, under + self.np + self.nf) {
            Dict::Var(v) => {
                let level = (self.np + self.nf).checked_sub(1 + v.checked_sub(under)?)?;
                let p = self.reads.iter().position(|r| *r == (level, c, i));
                // Not a parameter for each: the dictionary's own place.
                Some(Tm::Var(under + p.map_or_else(|| self.var(v - under), |p| self.nf + self.reads.len() - 1 - p)))
            }
            Dict::Within(v) => Some(Tm::Var(under + self.var(v.checked_sub(under)?))),
            Dict::Inst(d, args) => self.inst(el, d, Some(i), &args, under),
            Dict::Missing => Some(Tm::Univ(0)),
            Dict::Unknown => None,
        }
    }

    /// All that can be read from `dict`.
    fn dict(&self, el: &Elab, dict: &Tm, under: usize) -> Tm {
        let known = match el.dict_named(dict, under + self.np + self.nf) {
            Dict::Var(v) | Dict::Within(v) if v >= under => Some(Tm::Var(under + self.var(v - under))),
            Dict::Inst(d, args) => self.inst(el, d, None, &args, under),
            Dict::Missing => Some(Tm::Univ(0)),
            _ => None,
        };
        known.unwrap_or_else(|| dict.map_sub(|x, k| self.canon(el, x, under + k)))
    }

    fn inst(&self, el: &Elab, d: DefId, read: Option<usize>, args: &[Tm], under: usize) -> Option<Tm> {
        // A class without types: its dictionaries hold none.
        if read.is_none() && !el.class_gives_types(el.dict_class(d)?) {
            return Some(Tm::Univ(0));
        }
        let id = el.dict_ty_of(d, read)?;
        let params = el.def_params(d);
        Some(Tm::TyConApp(id, self.args(el, params.iter().copied(), args, under)))
    }
}

impl Elab {
    /// The type an instance gives that `id` numbers, if it is one.
    pub(super) fn dict_ty(&self, id: TyId) -> Option<&DictTy> {
        self.dict_tys.get((u32::MAX - id.0) as usize)
    }

    fn dict_ty_of(&self, inst: DefId, read: Option<usize>) -> Option<TyId> {
        self.dict_ty_at.get(&(inst, read)).map(|k| numbered(*k))
    }

    /// The types instance `inst` gives, if it is one.
    pub(super) fn dict_tys_of(&self, inst: DefId) -> Vec<TyId> {
        let Some(&c) = self.dict_class(inst).and_then(|c| self.g.tys[c.0 as usize].ctors.first()) else { return Vec::new() };
        self.types_read(c).into_iter().map(Some).chain([None]).filter_map(|read| self.dict_ty_of(inst, read)).collect()
    }

    /// How type `id`, declared or given by an instance, holds its parameters.
    pub(super) fn uses(&self, id: TyId) -> UsesOf<'_> {
        match self.dict_ty(id) {
            Some(DictTy { uses: u, negative, .. }) => UsesOf { positive: &u.positive, negative, phantom: &u.phantom, links: &u.links, fixed: &u.fixed },
            None => {
                let ti = &self.g.tys[id.0 as usize];
                UsesOf { positive: &ti.positive, negative: &ti.negative, phantom: &ti.phantom, links: &ti.links, fixed: &ti.fixed }
            }
        }
    }

    /// Sets how `id`, a type an instance gives, holds its parameters.
    pub(super) fn set_dict_uses(&mut self, id: TyId, uses: Uses) {
        self.dict_tys[(u32::MAX - id.0) as usize].uses = uses;
    }

    /// `UsesOf::negative` of `id`, to set.
    pub(super) fn negative_mut(&mut self, id: TyId) -> &mut Vec<bool> {
        match self.dict_ty(id) {
            Some(_) => &mut self.dict_tys[(u32::MAX - id.0) as usize].negative,
            None => &mut self.g.tys[id.0 as usize].negative,
        }
    }

    /// The types of the parameters of `id`, a type an instance gives.
    pub(super) fn dict_ty_params(&self, id: TyId) -> Vec<&Tm> {
        self.dict_ty(id).map_or_else(Vec::new, |t| self.def_params(t.inst))
    }

    /// The types the instances `insts` of this module give, each of its own.
    pub(super) fn add_dict_tys(&mut self, insts: &[DefId]) -> Vec<TyId> {
        let mut out = Vec::new();
        for d in insts {
            let Some(class) = self.dict_class(*d).filter(|c| self.class_gives_types(*c)) else { continue };
            let Some(&c) = self.g.tys[class.0 as usize].ctors.first() else { continue };
            for read in self.types_read(c).into_iter().map(Some).chain([None]) {
                let k = self.dict_tys.len();
                self.dict_tys.push(DictTy { inst: *d, read, module: self.cur.clone(), uses: Uses::default(), negative: Vec::new() });
                self.dict_ty_at.insert((*d, read), k);
                out.push(numbered(k));
            }
        }
        out
    }

    /// What `id`, a type an instance gives, is: its fields, over the
    /// instance's parameters, which `vars` has. None where the instance is
    /// wrong, which is reported.
    pub(super) fn dict_ty_fields(&self, id: TyId) -> Option<(DictVars, Vec<Tm>)> {
        // Steps of its own: what an instance gives never depends on what was
        // computed before it, nor what comes after on it.
        let saved = self.g.fuel.replace(crate::core::DEFAULT_FUEL);
        let fields = self.dict_ty_fields_within(id);
        self.g.fuel.set(saved);
        fields
    }

    fn dict_ty_fields_within(&self, id: TyId) -> Option<(DictVars, Vec<Tm>)> {
        let DictTy { inst, read, .. } = self.dict_ty(id)?;
        let class = self.dict_class(*inst)?;
        let &c = self.g.tys[class.0 as usize].ctors.first()?;
        let vars = self.dict_vars(self.def_params(*inst), 0);
        let mut dict = Tm::Def(*inst);
        let mut ty = &self.g.defs[inst.0 as usize].ty;
        let mut k = vars.np;
        while let Tm::Pi(_, m, i, _, b, _) = ty {
            k -= 1;
            dict = Tm::App(Rc::new(dict), Rc::new(Tm::Var(k)), *i, *m, crate::core::Pos::NONE);
            ty = b;
        }
        let env = self.g.id_env(vars.np);
        let value = crate::core::force(&self.g, eval(&self.g, &env, &dict));
        if matches!(value, Val::Neutral(..) | Val::Error) {
            return None;
        }
        let field = |i: usize| crate::core::elim(&self.g, value.clone(), crate::core::Elim::Field(c, i));
        let mut out = Vec::new();
        match read {
            Some(i) => out.push(vars.canon(self, &self.unfold_types(&quote(&self.g, vars.np, &field(*i)), vars.np, &mut Vec::new()), 0)),
            None => {
                out.extend(self.types_read(c).into_iter().filter_map(|i| vars.read_of(self, &dict, c, i, 0)));
                for f in self.clause_dicts(class) {
                    // Each is made when asked for (`() -> D Name`).
                    let held = crate::core::elim(&self.g, field(f), crate::core::Elim::App(crate::core::unit_val(&self.g), Icit::Expl));
                    out.push(vars.dict(self, &quote(&self.g, vars.np, &held), 0));
                }
            }
        }
        Some((vars, out))
    }

    /// The parameters dictionaries add to those of types `params`.
    pub(super) fn dict_vars<'t>(&self, params: impl IntoIterator<Item = &'t Tm>, nf: usize) -> DictVars {
        let mut np = 0;
        let mut reads = Vec::new();
        for p in params {
            if let Some(c) = self.dict_con(p) {
                reads.extend(self.types_read(c).into_iter().map(|i| (np, c, i)));
            }
            np += 1;
        }
        DictVars { np, nf, reads }
    }

    /// Those of a definition's parameters: only the written ones.
    pub(super) fn written_vars(&self, np: usize) -> DictVars {
        DictVars { np, nf: 0, reads: Vec::new() }
    }

    /// How many parameters `id` has, with those its dictionaries add.
    pub(super) fn dict_arity(&self, id: TyId) -> usize {
        match self.dict_ty(id) {
            Some(t) => self.dict_vars(self.def_params(t.inst), 0).arity(),
            None => {
                let ti = &self.g.tys[id.0 as usize];
                if ti.dicts == 0 { ti.params.len() } else { self.dict_vars(ti.params.iter().map(|p| &p.1), 0).arity() }
            }
        }
    }

    /// The dictionaries among type `id`'s parameters whose clause is about
    /// parameter `p`, by position: which one it is depends on `p`.
    pub(super) fn dicts_about(&self, id: TyId, p: usize) -> Vec<usize> {
        let ti = &self.g.tys[id.0 as usize];
        let about = |k: &usize| *k > p && self.dict_con(&ti.params[*k].1).is_some() && super::decls::occurs_var(&ti.params[*k].1, k - 1 - p);
        if ti.dicts == 0 { Vec::new() } else { (0..ti.params.len()).filter(about).collect() }
    }

    /// Does what a value of type `id` holds depend on a type that a
    /// dictionary about parameter `p` gives?
    pub(super) fn reads_dict_about(&self, id: TyId, p: usize) -> bool {
        let about = self.dicts_about(id, p);
        if about.is_empty() {
            return false;
        }
        let uses = self.uses(id);
        let vars = self.dict_vars(self.g.tys[id.0 as usize].params.iter().map(|p| &p.1), 0);
        vars.held_by(&about).into_iter().any(|k| uses.phantom.get(k) != Some(&true) || uses.fixed.get(k) == Some(&true))
    }

    /// `t`, over `depth` variables, with each class's type that an instance
    /// gives computed.
    pub(super) fn given_types(&self, t: &Tm, depth: usize) -> Tm {
        if let Some((dict, ..)) = self.class_type_read(t) {
            if matches!(self.dict_named(&dict, depth), Dict::Inst(..)) {
                let given = crate::core::force(&self.g, eval(&self.g, &self.g.id_env(depth), t));
                // It may give a variable, but not itself, still not known.
                let given = quote(&self.g, depth, &given);
                if !matches!(given, Tm::Error) && self.class_type_read(&given).is_none() {
                    return self.given_types(&given, depth);
                }
            }
        }
        t.map_sub(|x, k| self.given_types(x, depth + k))
    }

    /// The constructor of the class's record, if `ty`, a parameter's type,
    /// is a dictionary's.
    fn dict_con(&self, ty: &Tm) -> Option<ConId> {
        let (Tm::TyCon(id) | Tm::TyConApp(id, _)) = ty.spine().0 else { return None };
        self.class_defs.contains_key(id).then(|| self.g.tys[id.0 as usize].ctors.first().copied())?
    }

    /// Type `id`, declared or given by an instance (`Carrier.C (List a)`), as
    /// a message names it.
    pub(super) fn named_held(&self, id: TyId) -> Text {
        let Some(t) = self.dict_ty(id) else { return self.named_ty(id) };
        let con = self.dict_class(t.inst).and_then(|c| self.g.tys[c.0 as usize].ctors.first().copied());
        let Some((c, i)) = con.zip(t.read) else { return self.named_inst(id) };
        let types = self.inst_info(t.inst).and_then(|i| Some(self.head_shown(&i.module, i.text.split_once(' ')?.1)));
        text!("{} {}", self.named_class_type(c, i), types.unwrap_or_default())
    }

    /// The instance that gives type `id`: `Carrier (List a)`.
    pub(super) fn named_inst(&self, id: TyId) -> Text {
        let info = self.dict_ty(id).and_then(|t| self.inst_info(t.inst));
        info.map_or_else(Text::new, |i| self.head_shown(&i.module, &i.text))
    }

    /// The class's type that `id` is, where its instance takes the class's
    /// default for it.
    pub(super) fn default_given(&self, id: TyId) -> Option<Text> {
        let t = self.dict_ty(id)?;
        let con = *self.g.tys[self.dict_class(t.inst)?.0 as usize].ctors.first()?;
        let name = self.g.cons[con.0 as usize].fields[t.read?].0.trim_start_matches('$');
        let (_, given) = self.inst_type_spans.get(&self.g.defs[t.inst.0 as usize].name.to_string())?;
        given.iter().all(|(n, _)| n != name).then(|| local_named(name))
    }

    fn inst_info(&self, d: DefId) -> Option<&super::classes::InstInfo> {
        self.instances.values().flatten().find(|i| i.def == d)
    }

    /// Parameter `p` of declared type `id`, as a message names it: one that
    /// `vars` adds is the class's type at the type's parameters.
    pub(super) fn named_param(&self, id: TyId, p: usize) -> Text {
        let params = &self.g.tys[id.0 as usize].params;
        let Some((k, c, i)) = self.dict_vars(params.iter().map(|p| &p.1), 0).read(p) else { return local_named(&params[p].0) };
        let (_, at) = params[k].1.spine_cloned();
        let held: &[Tm] = if let Tm::TyConApp(_, xs) = &params[k].1 { xs } else { &at };
        let shown = held.iter().map(|t| match t {
            Tm::Var(v) => k.checked_sub(1 + v).map_or_else(Text::new, |l| local_named(&params[l].0)),
            _ => text!("…"),
        });
        std::iter::once(self.named_class_type(c, i)).chain(shown).collect::<Vec<_>>().joined(" ")
    }

    /// Does `c` build a class's record?
    fn is_class_con(&self, c: ConId) -> bool {
        self.class_defs.contains_key(&self.g.cons[c.0 as usize].ty)
    }

    /// The types of definition `d`'s parameters.
    fn def_params(&self, d: DefId) -> Vec<&Tm> {
        let mut out = Vec::new();
        let mut ty = &self.g.defs[d.0 as usize].ty;
        while let Tm::Pi(_, _, _, a, b, _) = ty {
            out.push(&**a);
            ty = b;
        }
        out
    }

    /// The class that `d` builds dictionaries of, if it is an instance's.
    pub(super) fn dict_class(&self, d: DefId) -> Option<TyId> {
        let mut ty = &self.g.defs[d.0 as usize].ty;
        while let Tm::Pi(_, _, _, _, b, _) = ty {
            ty = b;
        }
        match ty.spine().0 {
            Tm::TyCon(id) | Tm::TyConApp(id, _) if self.class_defs.contains_key(id) => Some(*id),
            _ => None,
        }
    }

    /// The fields of a class's record, built by `c`, that are its types.
    fn types_read(&self, c: ConId) -> Vec<usize> {
        (0..self.g.cons[c.0 as usize].fields.len()).filter(|i| self.g.is_type_field(c, *i)).collect()
    }

    /// The fields of `class`'s record that hold dictionaries: of the clauses
    /// on its types (#176) and on its parameters (#1272).
    fn clause_dicts(&self, class: TyId) -> Vec<usize> {
        let Some(cd) = self.class_defs.get(&class) else { return Vec::new() };
        cd.clauses.iter().map(|c| c.2).chain(cd.supers.iter().map(|s| s.2)).collect()
    }

    /// Can a type be read from a dictionary of `class`, or from one it holds?
    fn class_gives_types(&self, class: TyId) -> bool {
        let mut seen = std::collections::BTreeSet::from([class]);
        let mut todo = vec![class];
        while let Some(c) = todo.pop() {
            if self.g.tys[c.0 as usize].ctors.first().is_some_and(|k| !self.types_read(*k).is_empty()) {
                return true;
            }
            let Some(cd) = self.class_defs.get(&c) else { continue };
            todo.extend(cd.clauses.iter().map(|x| x.1).chain(cd.supers.iter().map(|x| x.0)).filter(|x| seen.insert(*x)));
        }
        false
    }

    /// A class's type, as a type: the dictionary it is read from, the
    /// constructor of its class's record, and its field.
    fn class_type_read(&self, t: &Tm) -> Option<(Tm, ConId, usize)> {
        let (h, args) = t.spine();
        match h {
            Tm::Def(d) => {
                let (c, i, n) = self.g.assoc_def(*d)?;
                Some((Tm::clone(args.get(n)?), c, i))
            }
            Tm::Field(x, c, i, _) if args.is_empty() && self.is_class_con(*c) && self.g.is_type_field(*c, *i) => Some((Tm::clone(x), *c, *i)),
            _ => None,
        }
    }

    /// The dictionary `t`, over `depth` variables, is.
    fn dict_named(&self, t: &Tm, depth: usize) -> Dict {
        let (h, args) = t.spine_cloned();
        match h {
            Tm::Var(i) if args.is_empty() => Dict::Var(*i),
            Tm::Meta(_) | Tm::Error => Dict::Missing,
            Tm::Def(d) if self.dict_class(*d).is_some() && args.len() == self.def_params(*d).len() => Dict::Inst(*d, args),
            // One held by another: made when asked for (`d.field ()`).
            Tm::Field(x, c, f, _) if self.is_class_con(*c) => match self.dict_named(x, depth) {
                Dict::Var(i) | Dict::Within(i) => Dict::Within(i),
                Dict::Inst(..) => {
                    let of = crate::core::force(&self.g, eval(&self.g, &self.g.id_env(depth), x));
                    if matches!(of, Val::Neutral(..) | Val::Error) {
                        return Dict::Unknown;
                    }
                    let held = crate::core::elim(&self.g, of, crate::core::Elim::Field(*c, *f));
                    let made = args.iter().fold(held, |v, _| crate::core::elim(&self.g, v, crate::core::Elim::App(crate::core::unit_val(&self.g), Icit::Expl)));
                    self.dict_named(&quote(&self.g, depth, &made), depth)
                }
                unknown => unknown,
            },
            _ => Dict::Unknown,
        }
    }
}
