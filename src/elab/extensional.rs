//! Extensional type parameters (SPEC §7.3, §9.8): where a proof's
//! conclusion about functions over a type parameter holds only if every
//! value of the type argument's representation is a value of the type.
//!
//! The prover writes a function as an array over its parameter's sort, so
//! two functions are equal when they agree at every value of the sort: a
//! `Nat -> Int` is an array over every `Int`. A proof in generic code is
//! about an uninterpreted sort, every value of which is a value of the type
//! parameter. Instantiated at a refined type, a premise quantified over the
//! parameter (a `forall` precondition, a refined function type's promise)
//! covers fewer values than the proof used, and a conclusion drawn from all
//! of them about a function (`funext`'s `k1 == k2`) may be false.
//!
//! - A type parameter is **negative** in a declaration where a `forall`
//!   precondition's variable has a type mentioning it, or where a
//!   parameter's type has a refined function type whose parameter mentions
//!   it (`negative`).
//! - It is **extensional** where the declaration's premises about it are
//!   used at every value of its representation: in a declaration not proved
//!   here (an axiom, `funext`, or a class's lemma, proved by each instance),
//!   at each negative parameter; and in one whose proof or body gives a type
//!   mentioning a negative parameter to another's extensional parameter
//!   (`bind_ext` from `funext`).
//! - At each use, the type given for an extensional parameter must have no
//!   refinement: every value of its representation one of its own (`exact`);
//!   E0458 otherwise. The user's own type parameters count as such, its
//!   proof being about their whole sorts, and make it extensional in them
//!   where they are negative.

use super::*;

/// A use of a declaration with negative type parameters, kept until the
/// module's proofs are all elaborated: which of them are extensional is
/// known only then (a `have` may use a lemma declared later).
pub struct ExtUse {
    pub owner: Option<DefId>,
    pub callee: DefId,
    /// The use's arguments, at the use's level.
    pub args: Vec<Val>,
    pub lvl: usize,
    pub names: Names,
    pub span: Span,
}

/// What makes a type not exact: its part that has values its
/// representation has more of, and how.
struct Inexact {
    part: String,
    why: &'static str,
}

/// Why a parameter is extensional, for the message: the declaration it was
/// given to, and that one's parameter.
#[derive(Clone)]
pub struct ExtWhy {
    pub callee: DefId,
    pub binder: usize,
}

impl Elab {
    /// The type parameters (by binder) declaration `d` has a premise
    /// quantified over: a `forall` precondition's variables' types, and the
    /// parameters of refined function types in its parameters' types.
    pub(super) fn negative_params(&mut self, d: DefId) -> Rc<BTreeSet<usize>> {
        if let Some(s) = self.neg_params.get(&d) {
            return s.clone();
        }
        let mut binders: Vec<Tm> = Vec::new();
        let mut t = crate::core::zonk_metas(&self.g, 0, &self.g.defs[d.0 as usize].ty);
        while let Tm::Pi(_, _, _, a, b, _) = t {
            binders.push((*a).clone());
            t = (*b).clone();
        }
        let types: BTreeSet<usize> = binders.iter().enumerate().filter(|(_, t)| is_kind(t)).map(|(k, _)| k).collect();
        let mut out = BTreeSet::new();
        if !types.is_empty() {
            for (k, t) in binders.iter().enumerate() {
                self.negative_in(t, k, &mut out);
            }
            if let Some(spec) = self.specs.get(&d) {
                let n = spec.n_binders + 1;
                let preds: Vec<Tm> = spec.preds.iter().filter(|p| !p.is_post).map(|p| p.tm.clone()).collect();
                for p in preds {
                    self.negative_in(&p, n, &mut out);
                }
            }
            out.retain(|k| types.contains(k));
        }
        let out = Rc::new(out);
        // Known once its signature is (another module's already is).
        if self.specs.contains_key(&d) || *self.g.defs[d.0 as usize].module != *self.cur {
            self.neg_params.insert(d, out.clone());
        }
        out
    }

    /// The levels below `depth` that `t` (under `depth` binders) has in a
    /// negative place: a `forall`'s variables' types, a refined function
    /// type's parameter.
    fn negative_in(&self, t: &Tm, depth: usize, out: &mut BTreeSet<usize>) {
        match t {
            Tm::PrimApp(Prim::Forall, xs) if xs.len() == 1 => {
                let mut b = &xs[0];
                let mut d = depth;
                while let Tm::Pi(_, _, _, a, rest, _) = b {
                    levels_in(a, d, out);
                    b = rest;
                    d += 1;
                }
                self.negative_in(b, d, out);
            }
            Tm::Pi(_, _, _, a, b, _) if self.has_refinement(b) => {
                levels_in(a, depth, out);
                self.negative_in(a, depth, out);
                self.negative_in(b, depth + 1, out);
            }
            _ => t.each_sub(|x, n| self.negative_in(x, depth + n, out)),
        }
    }

    /// Whether `t` has a refinement alias in it (a function type with
    /// postconditions has one at its result).
    fn has_refinement(&self, t: &Tm) -> bool {
        match t {
            Tm::Def(d) if self.alias_preds.contains_key(d) => true,
            _ => t.any_sub(|x, _| self.has_refinement(x)),
        }
    }

    /// In a standard-library proof, `__builtin` or `__class_lemma`: the
    /// lemma is assumed, not proved from its premises here.
    pub(super) fn note_assumed(&mut self) {
        if let Some(d) = self.cur_fn {
            self.ext_assumed.push(d);
        }
    }

    /// A use of `d` with these arguments (implicit ones first): kept if
    /// `d` has negative type parameters.
    pub(super) fn note_ext_use(&mut self, cx: &Cx, d: DefId, args: &[Rc<Tm>], span: Span) {
        if self.negative_params(d).is_empty() {
            return;
        }
        let args = args.iter().map(|a| self.eval(cx, a)).collect();
        self.ext_uses.push(ExtUse { owner: self.cur_fn, callee: d, args, lvl: cx.lvl(), names: cx.names(), span });
    }

    /// Once a module's bodies are elaborated: which of its declarations'
    /// type parameters are extensional, and E0458 at each use that gives
    /// one a type with a refinement.
    pub(super) fn settle_extensional(&mut self) {
        for d in std::mem::take(&mut self.ext_assumed) {
            let neg = self.negative_params(d);
            let set = self.extensional.entry(d).or_default();
            for k in neg.iter() {
                set.entry(*k).or_insert(None);
            }
        }
        let uses = std::mem::take(&mut self.ext_uses);
        // The owner's parameters each use's extensional types mention, and
        // what isn't exact in them.
        let mut errors: Vec<(usize, usize, Inexact)> = Vec::new();
        loop {
            let mut changed = false;
            errors.clear();
            for (u, x) in uses.iter().enumerate() {
                let Some(ext) = self.extensional.get(&x.callee).cloned() else { continue };
                let owner_n = x.owner.and_then(|o| self.specs.get(&o)).map_or(0, |s| s.n_binders);
                for (k, _) in ext {
                    let Some(v) = x.args.get(k) else { continue };
                    let mut params = BTreeSet::new();
                    let mut seen = Vec::new();
                    if let Some(bad) = self.inexact(v, x.lvl, owner_n, &x.names, &mut params, &mut seen) {
                        errors.push((u, k, bad));
                        continue;
                    }
                    let Some(o) = x.owner else { continue };
                    let neg = self.negative_params(o);
                    for p in params.into_iter().filter(|p| neg.contains(p)) {
                        let set = self.extensional.entry(o).or_default();
                        if !set.contains_key(&p) {
                            set.insert(p, Some(ExtWhy { callee: x.callee, binder: k }));
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for (u, k, bad) in errors {
            let x = &uses[u];
            let saved = self.cur_fn;
            self.cur_fn = x.owner;
            let d = self.extensional_error(x, k, bad);
            self.err(d);
            self.cur_fn = saved;
        }
    }

    fn extensional_error(&self, x: &ExtUse, k: usize, bad: Inexact) -> Diagnostic {
        let callee = self.g.defs[x.callee.0 as usize].name.to_string();
        let param = |d: DefId, k: usize| -> String {
            match self.specs.get(&d).and_then(|s| s.binder_names.get(k)) {
                Some(n) => n.to_string(),
                None => format!("type parameter {}", k + 1),
            }
        };
        let p = param(x.callee, k);
        let ty = {
            let t = crate::core::zonk_metas(&self.g, x.lvl, &quote(&self.g, x.lvl, &x.args[k]));
            crate::core::show_marked(&self.g, &x.names.to_vec(), &t)
        };
        let mut notes = Vec::new();
        // The chain of declarations the parameter is extensional through.
        let (mut d, mut b) = (x.callee, k);
        let mut steps = 0;
        while let Some(Some(why)) = self.extensional.get(&d).and_then(|s| s.get(&b)).cloned() {
            notes.push(format!(
                "`{}` gives its `{}` to `{}`'s `{}`",
                self.g.defs[d.0 as usize].name,
                param(d, b),
                self.g.defs[why.callee.0 as usize].name,
                param(why.callee, why.binder)
            ));
            (d, b) = (why.callee, why.binder);
            steps += 1;
            if steps > self.g.defs.len() {
                break;
            }
        }
        let base = self.g.defs[d.0 as usize].name.to_string();
        let bp = param(d, b);
        let premise = if self.ext_premise_is_forall(d, b) { format!("a `forall` over `{bp}`") } else { format!("a refined function type over `{bp}`") };
        notes.push(format!(
            "`{base}` concludes about functions over `{bp}` from {premise}, and the prover compares functions at every value of their parameter's representation, which has values `{ty}` leaves out"
        ));
        if bad.part != ty || bad.why != "is a refinement" {
            notes.push(format!("`{}` {}", bad.part, bad.why));
        }
        Diagnostic::error("E0458", format!("`{callee}` can't be used where `{p}` is `{ty}`"), x.span)
            .with_label(format!("`{p}` is `{ty}` here"))
            .with_notes(notes)
    }

    /// Whether `d`'s premise about binder `b` is a `forall` (else a
    /// refined function type's), for the message.
    fn ext_premise_is_forall(&self, d: DefId, b: usize) -> bool {
        let mut out = BTreeSet::new();
        let mut t = &self.g.defs[d.0 as usize].ty;
        let mut k = 0;
        while let Tm::Pi(_, _, _, a, rest, _) = t {
            forall_levels(a, k, &mut out);
            t = rest;
            k += 1;
        }
        if let Some(spec) = self.specs.get(&d) {
            for p in spec.preds.iter().filter(|p| !p.is_post) {
                forall_levels(&p.tm, spec.n_binders + 1, &mut out);
            }
        }
        out.contains(&b)
    }

    /// Whether every value of `v`'s representation is a value of `v`: no
    /// refinement alias, constructor invariant, condition on a type's
    /// parameters or value parameter anywhere in it. The owner's type
    /// parameters it mentions (levels below `owner_n`) go to `params`;
    /// another variable may be refined. `None` if exact.
    fn inexact(&self, v: &Val, lvl: usize, owner_n: usize, names: &Names, params: &mut BTreeSet<usize>, seen: &mut Vec<TyId>) -> Option<Inexact> {
        let show = |v: &Val| -> String {
            let t = crate::core::zonk_metas(&self.g, lvl, &quote(&self.g, lvl, v));
            let mut ns: Vec<Name> = names.to_vec();
            while ns.len() < lvl {
                ns.push(Rc::from("_"));
            }
            crate::core::show_marked(&self.g, &ns, &t)
        };
        let v = self.reduce_type(v);
        if self.refined_alias(&v).is_some() {
            return Some(Inexact { part: show(&v), why: "is a refinement" });
        }
        let v = force_meta(&self.g, v);
        match &v {
            Val::Neutral(Head::Var(l), sp) => {
                if *l >= owner_n {
                    return Some(Inexact { part: show(&v), why: "may be a refinement" });
                }
                params.insert(*l);
                for e in sp.iter() {
                    if let Elim::App(a, _) = e {
                        if let Some(b) = self.inexact(a, lvl, owner_n, names, params, seen) {
                            return Some(b);
                        }
                    }
                }
                None
            }
            // Unknown: reported as such where it is.
            Val::Neutral(Head::Meta(_), _) => None,
            Val::Neutral(..) => Some(Inexact { part: show(&v), why: "may be a refinement" }),
            Val::Pi(_, _, _, a, c, _) => {
                if let Some(b) = self.inexact(a, lvl, owner_n, names, params, seen) {
                    return Some(b);
                }
                let r = apply_closure(&self.g, c, Val::var(lvl));
                self.inexact(&r, lvl + 1, owner_n, names, params, seen)
            }
            Val::TupleTy(ts) => ts.iter().find_map(|t| self.inexact(t, lvl, owner_n, names, params, seen)),
            Val::TyCon(id, args) => {
                if self.ty_param_typings.contains_key(id) {
                    return Some(Inexact { part: show(&v), why: "has conditions on its parameters" });
                }
                let info = &self.g.tys[id.0 as usize];
                let n_params = info.params.len() - info.dicts;
                for (k, a) in args.iter().enumerate().take(n_params) {
                    if !is_kind(&info.params[k].1) {
                        return Some(Inexact { part: show(&v), why: "has a value parameter" });
                    }
                    if let Some(b) = self.inexact(a, lvl, owner_n, names, params, seen) {
                        return Some(b);
                    }
                }
                if info.ctors.iter().any(|c| self.con_invs.get(c).is_some_and(|ps| !ps.is_empty())) {
                    return Some(Inexact { part: show(&v), why: "has invariants" });
                }
                if seen.contains(id) {
                    return None;
                }
                seen.push(*id);
                // Its fields' types, at its arguments: a field of a refined
                // type makes it one too.
                for c in info.ctors.clone() {
                    let fields = self.g.cons[c.0 as usize].fields.clone();
                    let mut env: Vec<Val> = args.to_vec();
                    let mut l = lvl;
                    for (_, _, _, ft) in fields {
                        let fv = eval(&self.g, &crate::core::Env::from(env.clone()), &ft);
                        if let Some(b) = self.inexact(&fv, l, owner_n, names, params, seen) {
                            return Some(Inexact { part: show(&v), why: if b.why == "is a refinement" { "has a field of a refined type" } else { b.why } });
                        }
                        env.push(Val::var(l));
                        l += 1;
                    }
                }
                None
            }
            _ => None,
        }
    }
}

/// Whether `t` is a type of types: `Type`, or a function to one (a type
/// constructor parameter).
fn is_kind(t: &Tm) -> bool {
    match t {
        Tm::Univ(_) => true,
        Tm::Pi(_, _, _, _, b, _) => is_kind(b),
        _ => false,
    }
}

/// The levels below `depth` that `t` (under `depth` binders) mentions.
fn levels_in(t: &Tm, depth: usize, out: &mut BTreeSet<usize>) {
    match t {
        Tm::Var(i) if *i < depth => {
            out.insert(depth - 1 - i);
        }
        _ => t.each_sub(|x, n| levels_in(x, depth + n, out)),
    }
}

/// The levels the variables' types of the `forall`s inside `t` mention.
fn forall_levels(t: &Tm, depth: usize, out: &mut BTreeSet<usize>) {
    match t {
        Tm::PrimApp(Prim::Forall, xs) if xs.len() == 1 => {
            let mut b = &xs[0];
            let mut d = depth;
            while let Tm::Pi(_, _, _, a, rest, _) = b {
                levels_in(a, d, out);
                b = rest;
                d += 1;
            }
            forall_levels(b, d, out);
        }
        _ => t.each_sub(|x, n| forall_levels(x, depth + n, out)),
    }
}
