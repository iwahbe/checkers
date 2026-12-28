//! What actions tell the prover (§8): nothing but what their types say,
//! and, where a `do` block binds what a call's action gives (`c <-
//! cown.new v sched`), that each cown it makes is new. Every function is a
//! function: a builtin with an effect returns an action, which only the
//! runtime runs, so no call needs telling apart from another.
//!
//! Also here: `par`'s components can't call `partial` functions (E0302),
//! and the builtins whose results are never known when compiling.

use super::*;

/// The builtins whose results are never known when compiling, though they
/// have no effects (§8.9): a test or benchmark's inputs go through them.
const NEVER_KNOWN: &[(&str, &str)] = &[("std.hint", "blackbox")];

impl Elab {
    /// Whether builtin `d`'s result is never known when compiling.
    pub(super) fn never_known(&self, d: DefId) -> bool {
        let info = &self.g.defs[d.0 as usize];
        NEVER_KNOWN.iter().any(|(m, n)| *info.module == **m && *info.name == **n)
    }

    /// The types of the values given to the call `t` of a named function,
    /// a `do` block's line: the cowns the action it makes can give it may
    /// reach (§8.5). `None` if `t` isn't such a call (a local function, an
    /// action given as a value), which may give any cown.
    pub(super) fn action_given(&self, cx: &Cx, t: &Tm) -> Option<Vec<Val>> {
        let (h, args) = t.spine_cloned();
        let Tm::Def(d) = h else { return None };
        let mut fty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty);
        let mut given = Vec::new();
        for a in &args {
            let Val::Pi(_, m, icit, dom, clo, _) = self.force(&fty) else { return None };
            if icit == Icit::Expl && m != Mult::Zero {
                given.push((*dom).clone());
            }
            fty = apply_closure(&self.g, &clo, self.eval(cx, a));
        }
        Some(given)
    }

    /// The term local `l`'s value comes from, over the locals before it: the
    /// one that defined it, or for a bound local, the value it is a part of.
    fn local_origin(cx: &Cx, l: usize) -> Option<&Tm> {
        let local = &cx.locals[l];
        if local.bound { local.part_of.as_deref() } else { local.def.as_deref() }
    }

    /// A component of `par`, `t` over `cx`, written at `span`, once the
    /// module's bodies are checked: it may mention no `partial` function
    /// (E0302), itself, or through a local it mentions whose value may hold
    /// a function (a closure, which may have captured one), and theirs. Any
    /// other local is a value already computed, which holds none.
    pub(super) fn check_par_component(&mut self, cx: &Cx, t: &Tm, span: Span) {
        let lvl = cx.lvl();
        let t = crate::core::zonk_metas(&self.g, lvl, t);
        let name = |l: usize| crate::core::marked_local(cx, l, &cx.locals[l].name);
        let free_locals = |depth: usize, t: &Tm| -> Vec<usize> {
            let mut free = std::collections::BTreeSet::new();
            free_vars(t, 0, &mut free);
            free.into_iter().rev().filter_map(|i| depth.checked_sub(1 + i)).collect()
        };
        let partial_in = |t: &Tm| {
            let mut defs = Vec::new();
            crate::core::defs_in(t, &mut defs);
            defs.into_iter().find(|d| self.fn_meta.get(d).is_some_and(|m| m.partial)).map(|d| self.named_def(d))
        };
        // The first `partial` function `t` reaches, with the local it
        // mentions that reaches it.
        let mut partial: Option<(Text, Option<usize>)> = partial_in(&t).map(|f| (f, None));
        for l in free_locals(lvl, &t) {
            if partial.is_some() {
                break;
            }
            // The locals `l`'s value reaches: a loop, however long the chain.
            let mut todo = vec![l];
            let mut seen = std::collections::BTreeSet::new();
            while let Some(m) = todo.pop() {
                if !seen.insert(m) {
                    continue;
                }
                let ty = cx.ty_of(m);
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
        if let Some((f, through)) = partial {
            let mut d = Diagnostic::error("E0302", text!("`{f}` is `partial` (it may not terminate), so a `par` component cannot call it"), span);
            if let Some(l) = through {
                d = d.with_label(text!("through `{}`", name(l)));
            }
            self.err(d.with_help(text!("the components of `par` must be pure; call `{f}` outside `par`")));
        }
    }
}
