//! Calls with effects (§7.1, §8.3). A call given a capability or a
//! `Sched`, as an argument or inside one (a field, an element), or a call
//! of a function value that captured one (a local, a field, a part a
//! `match` or `try` took apart: what it was taken from), is not a function of its
//! arguments: two such calls may return different values (two lines read,
//! two new cowns). Each is wrapped in `Prim::Effect`, numbered: to the
//! prover a value of its own, known by what the callee promises of it; at
//! run time, the call.
//!
//! A function value passed to a call is looked into where it is known (a
//! lambda, a partial application, a local defined as one): what it
//! captured. A type variable, and a function parameter called, are taken
//! as having no effects: generic code is proved for every type, and the
//! call that instantiates it at a capability is a call with effects.

use super::*;

/// The types whose values carry an effect: the authority capabilities and
/// the scheduler (§8.2, §8.3), files and process handles.
const EFFECT_TYPES: &[(&str, &str)] = &[
    ("std.terminal", "Term"),
    ("std.files", "Fs"),
    ("std.files", "File"),
    ("std.system", "Env"),
    ("std.system", "Proc"),
    ("std.system", "Net"),
    ("std.system", "Clock"),
    ("std.cown", "Sched"),
    ("std.proc", "Child"),
    ("std.proc", "Killer"),
];

/// The builtins whose results are never known when compiling, though they
/// have no effects (§8.9): a test or benchmark's inputs go through them.
const NEVER_KNOWN: &[(&str, &str)] = &[("std.hint", "blackbox")];

/// A call with effects: the types of the values it is given, where its
/// function is named (`None` for a local function, which may hold anything).
pub(super) struct Effects {
    pub given: Option<Vec<Val>>,
}

impl Elab {
    /// Whether `id` is a type whose values carry an effect.
    fn is_effect_ty(&self, id: TyId) -> bool {
        let ti = &self.g.tys[id.0 as usize];
        EFFECT_TYPES.iter().any(|(m, n)| *ti.module == **m && *ti.name == **n)
    }

    /// Whether a value of type `ty` can hold a capability, a `Sched`, a file
    /// or a process handle: as itself, a part, a field or an element. Not
    /// through a function type or a type variable (see the module's
    /// comment).
    pub(super) fn holds_effect(&self, lvl: usize, ty: &Val) -> bool {
        self.can_hold(lvl, ty, &|e: &Elab, t: &Val| matches!(t, Val::TyCon(id, _) if e.is_effect_ty(*id)), false, true)
    }

    /// Whether function `d`'s signature gives it a value that holds an
    /// effect: an explicit run-time parameter of such a type (a function
    /// parameter is called by the code it runs, not given an effect). The
    /// rule of `call_effects`, for every call of `d`.
    pub(super) fn signature_effects(&self, d: DefId) -> bool {
        let mut fty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty);
        let mut lvl = 0;
        while let Val::Pi(_, m, icit, dom, clo, _) = self.force(&fty) {
            if icit == Icit::Expl && m != Mult::Zero && !matches!(self.force(&dom), Val::Pi(..)) && self.holds_effect(lvl, &dom) {
                return true;
            }
            fty = apply_closure(&self.g, &clo, Val::var(lvl));
            lvl += 1;
        }
        false
    }

    /// Whether builtin `d`'s result is never known when compiling.
    pub(super) fn never_known(&self, d: DefId) -> bool {
        let info = &self.g.defs[d.0 as usize];
        NEVER_KNOWN.iter().any(|(m, n)| *info.module == **m && *info.name == **n)
    }

    /// Whether the value of `t`, a term over `cx` (a function), captured a
    /// value that holds an effect: whether a bound local it refers to holds
    /// one. Only a bound local can be one: a value refers to no other local.
    fn captures_effect(&self, cx: &Cx, t: &Tm) -> bool {
        let (refers, _) = self.term_refers(cx.lvl(), t, &|l| self.local_refers(cx, l));
        self.any_holds_effect(cx, &refers)
    }

    /// Whether one of the bound locals `ls` holds an effect.
    fn any_holds_effect(&self, cx: &Cx, ls: &[usize]) -> bool {
        ls.iter().any(|&l| self.holds_effect(cx.lvl(), &cx.ty_of(l)))
    }

    /// The bound locals, by level, outermost first, that the value of `t`,
    /// a term over the first `depth` locals, refers to: those `t` mentions,
    /// and those each local it mentions refers to (`refers`). A solved
    /// unknown is replaced by its solution first; one not yet solved refers
    /// to every bound local it is given. With whether `t` has one.
    ///
    /// Not its value's free variables: the values of the locals it refers
    /// to are not written out (in a chain of `let`s of closures, they grow
    /// with the chain), and what evaluating `t` would leave out (a branch
    /// not taken) is counted.
    fn term_refers(&self, depth: usize, t: &Tm, refers: &dyn Fn(usize) -> Rc<[usize]>) -> (Rc<[usize]>, bool) {
        let t = crate::core::zonk_metas(&self.g, depth, t);
        let mut free = std::collections::BTreeSet::new();
        free_vars(&t, 0, &mut free);
        let mut sets = free.into_iter().filter_map(|i| depth.checked_sub(1 + i)).map(refers).filter(|r| !r.is_empty());
        let all = match (sets.next(), sets.next()) {
            (None, _) => Rc::from([]),
            (Some(r), None) => r,
            (Some(a), Some(b)) => {
                let mut all: std::collections::BTreeSet<usize> = a.iter().chain(b.iter()).copied().collect();
                for r in sets {
                    all.extend(r.iter());
                }
                all.into_iter().collect()
            }
        };
        (all, super::has_meta(&t))
    }

    /// The term local `l`'s value comes from, over the locals before it: the
    /// one that defined it, or for a bound local, the value it is a part of.
    fn local_origin(cx: &Cx, l: usize) -> Option<&Tm> {
        let local = &cx.locals[l];
        if local.bound { local.part_of.as_deref() } else { local.def.as_deref() }
    }

    /// The bound locals, by level, outermost first, that local `l`'s value
    /// refers to: `l`, if it is bound, and those the value it is a part of
    /// refers to (a field a `match` took apart); else those of the term that
    /// defined it (`term_refers`), decided once its unknowns are solved.
    fn local_refers(&self, cx: &Cx, l: usize) -> Rc<[usize]> {
        // Each local undecided that `l`'s term reaches, lowest first: one's
        // term mentions only locals before it, decided by then. A loop, not
        // recursion, however long the chain of locals.
        let mut todo = vec![l];
        let mut undecided = std::collections::BTreeSet::new();
        while let Some(m) = todo.pop() {
            let local = &cx.locals[m];
            if (local.bound && local.part_of.is_none()) || local.refers.get().is_some() || !undecided.insert(m) {
                continue;
            }
            if let Some(t) = Self::local_origin(cx, m) {
                let mut free = std::collections::BTreeSet::new();
                free_vars(t, 0, &mut free);
                todo.extend(free.into_iter().filter_map(|i| m.checked_sub(1 + i)));
            }
        }
        // Decided here, but with an unknown not yet solved: not kept.
        let mut fresh: HashMap<usize, Rc<[usize]>> = HashMap::new();
        let decided = |fresh: &HashMap<usize, Rc<[usize]>>, m: usize| -> Option<Rc<[usize]>> {
            let local = &cx.locals[m];
            if local.bound && local.part_of.is_none() {
                return Some(Rc::from([m]));
            }
            local.refers.get().or_else(|| fresh.get(&m)).cloned()
        };
        for m in undecided {
            let refers = |j: usize| decided(&fresh, j).unwrap_or_else(|| self.local_refers(cx, j));
            let (r, unsolved) = match Self::local_origin(cx, m) {
                Some(t) => self.term_refers(m, t, &refers),
                // Defined by a value alone.
                None => self.term_refers(m, &quote(&self.g, m, &cx.env[m]), &refers),
            };
            // A part of a value is bound itself: it refers to itself too.
            let r = if cx.locals[m].bound {
                let mut all: Vec<usize> = r.iter().copied().chain([m]).collect();
                all.sort_unstable();
                all.dedup();
                Rc::from(all)
            } else {
                r
            };
            if unsolved {
                fresh.insert(m, r);
            } else {
                let _ = cx.locals[m].refers.set(r);
            }
        }
        decided(&fresh, l).expect("decided above")
    }

    /// Whether `t`, a call with all its arguments, of type `ty`, has effects.
    /// `head` is the function called, as written (a term `t` applies), with
    /// its type.
    pub(super) fn call_effects(&self, cx: &Cx, t: &Tm, ty: &Val, head: (&Tm, &Val)) -> Option<Effects> {
        if self.in_spec > 0 || self.in_proof > 0 || matches!(self.force(ty), Val::Pi(..)) {
            return None;
        }
        let (h, args) = t.spine_cloned();
        if args.is_empty() {
            return None;
        }
        let lvl = cx.lvl();
        let (mut fty, args, named) = match h {
            Tm::Def(d) => (eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty), &args[..], true),
            // A constructor's value is its fields.
            Tm::Con(_) => return None,
            // Any other function value (a local, a field, a part a `match`
            // took): what the function written refers to, with the arguments
            // `t` gives it.
            _ => {
                let (_, own) = head.0.spine();
                (head.1.clone(), args.get(own.len()..)?, false)
            }
        };
        let mut effects = !named && self.captures_effect(cx, head.0);
        let mut given = Vec::new();
        for a in args {
            let Val::Pi(_, m, icit, dom, clo, _) = self.force(&fty) else { return None };
            let v = self.eval(cx, a);
            if icit == Icit::Expl && m != Mult::Zero {
                effects = effects
                    || match self.force(&dom) {
                        Val::Pi(..) => self.captures_effect(cx, a),
                        _ => self.holds_effect(lvl, &dom),
                    };
                given.push((*dom).clone());
            }
            fty = apply_closure(&self.g, &clo, v);
        }
        effects.then_some(Effects { given: named.then_some(given) })
    }

    /// A component of `par`, `t` over `cx`, written at `span`, once the
    /// module's bodies are checked: it must be pure (§8.6). It may mention no value that holds a capability, a
    /// `Sched`, a file or a process handle (E0409), and no `partial`
    /// function (E0302): itself, or through a local it mentions whose value
    /// may hold a function (a closure, which may have captured one), and
    /// theirs. Any other local is a value already computed, which holds
    /// neither. As for calls with effects (§7.1), a function parameter
    /// called is taken as pure.
    pub(super) fn check_par_component(&mut self, cx: &Cx, t: &Tm, span: Span) {
        let lvl = cx.lvl();
        let t = crate::core::zonk_metas(&self.g, lvl, t);
        let name = |l: usize| cx.locals[l].name.to_string();
        let free_locals = |depth: usize, t: &Tm| -> Vec<usize> {
            let mut free = std::collections::BTreeSet::new();
            free_vars(t, 0, &mut free);
            free.into_iter().rev().filter_map(|i| depth.checked_sub(1 + i)).collect()
        };
        let partial_in = |t: &Tm| {
            let mut defs = Vec::new();
            crate::core::defs_in(t, &mut defs);
            defs.into_iter().find_map(|d| self.fn_meta.get(&d).filter(|m| m.partial).map(|m| m.name.clone()))
        };
        // The first value with an effect and the first `partial` function
        // `t` reaches, each with the local it mentions that reaches it.
        let mut effect: Option<(usize, usize)> = None;
        let mut partial: Option<(String, Option<usize>)> = partial_in(&t).map(|f| (f, None));
        for l in free_locals(lvl, &t) {
            // The locals `l`'s value reaches: a loop, however long the chain.
            let mut todo = vec![l];
            let mut seen = std::collections::BTreeSet::new();
            while let Some(m) = todo.pop() {
                if !seen.insert(m) {
                    continue;
                }
                let ty = cx.ty_of(m);
                if self.holds_effect(lvl, &ty) {
                    effect = effect.or(Some((l, m)));
                    continue;
                }
                let local = &cx.locals[m];
                if (local.bound && local.part_of.is_none()) || !self.can_hold(lvl, &ty, &|_, _| false, true, false) {
                    continue;
                }
                let def = match Self::local_origin(cx, m) {
                    Some(d) => crate::core::zonk_metas(&self.g, m, d),
                    None => quote(&self.g, m, &cx.env[m]),
                };
                if partial.is_none() {
                    partial = partial_in(&def).map(|f| (f, Some(l)));
                }
                todo.extend(free_locals(m, &def));
            }
        }
        if let Some((l, held)) = effect {
            let label = if l == held { format!("uses `{}`", name(l)) } else { format!("uses `{}`, which uses `{}`", name(l), name(held)) };
            self.err(
                Diagnostic::error("E0409", format!("a `par` component must be pure, but this one uses `{}`, a capability", name(held)), span)
                    .with_label(label)
                    .with_help("the components of `par` run in parallel, in no fixed order; run work with effects in parallel with `future.fork` and `future.join`"),
            );
        }
        if let Some((f, through)) = partial {
            let mut d = Diagnostic::error("E0302", format!("`{f}` is `partial` (it may not terminate), so a `par` component cannot call it"), span);
            if let Some(l) = through {
                d = d.with_label(format!("through `{}`", name(l)));
            }
            self.err(d.with_help(format!("the components of `par` must be pure; call `{f}` outside `par`")));
        }
    }

    /// `t`, a call with all its arguments, of type `ty`: wrapped in
    /// `Prim::Effect` if it has effects, with what it says of new cowns.
    pub(super) fn mark_effects(&mut self, cx: &mut Cx, t: Tm, ty: &Val, head: (&Tm, &Val)) -> Tm {
        let Some(fx) = self.call_effects(cx, &t, ty, head) else { return t };
        self.effect_count += 1;
        let marked = Tm::PrimApp(Prim::Effect(self.effect_count), vec![t]);
        if let Some(given) = fx.given {
            let v = self.eval(cx, &marked);
            self.assume_new_cowns(cx, &v, ty, &given);
        }
        marked
    }
}
