//! A name of a declaration's header whose type isn't written: an implicit
//! parameter (§9.3 *Auto-binding*), or a parameter with no typing. Its type
//! is what its uses in the signature make it: the first gives it, and each
//! type it is used at is one of its typings, as several written ones are
//! (`Elab::combine_typings`). So which use comes first decides nothing, and
//! what each asks is a condition on it, which every call is asked.

use super::{Cx, Elab, ObKind, Pred};
use crate::core::{Name, Tm, Val, force_meta, quote, solve_again, text::Text, unify};
use crate::diag::Diagnostic;
use crate::source::Span;
use crate::syntax::ast::{Expr, ExprKind};
use std::rc::Rc;

#[derive(Clone, Default)]
pub struct Untyped {
    /// The names: each one's level, and the local's name itself, which tells
    /// it from another local at that level.
    pub names: Vec<(usize, Name)>,
    /// The refinements they are used at, other than their types' own.
    pub uses: Vec<NameUse>,
}

/// A name used where a refinement alias, `at`, is expected.
#[derive(Clone)]
pub struct NameUse {
    pub cx: Cx,
    pub level: usize,
    pub at: Val,
    pub span: Span,
    pub in_spec: usize,
}

impl Elab {
    /// The local at `l` of `cx` is one whose type isn't written.
    pub(super) fn name_untyped(&mut self, cx: &Cx, l: usize) {
        self.untyped.names.push((l, cx.locals[l].name.clone()));
    }

    /// The level of the untyped name `e` is, if it is one.
    pub(super) fn untyped_name(&self, cx: &Cx, e: &Expr) -> Option<usize> {
        if self.untyped.names.is_empty() {
            return None;
        }
        let ExprKind::Var(n) = &e.kind else { return None };
        let l = cx.lookup(n)?;
        self.untyped.names.iter().any(|(k, name)| *k == l && Rc::ptr_eq(name, &cx.locals[l].name)).then_some(l)
    }

    /// The untyped name at level `l`, used at type `at`, where the two have
    /// refinements inside them (`List Nat`): its type is the one whose
    /// values are all the other's, whichever came first. Neither, and it
    /// needs a type written (E0372): the type to check this use against then
    /// is the one it has.
    pub(super) fn settle_name(&mut self, cx: &Cx, l: usize, at: &Val, span: Span) -> Option<Val> {
        let has = cx.ty_of(l);
        if matches!(force_meta(&self.g, has.clone()), Val::Neutral(crate::core::Head::Meta(_), _)) || !self.refined_inside(at, cx.lvl()) {
            return None;
        }
        if unify(&self.g, cx.lvl(), at, &has).is_err() || self.plainly(cx, at, &has) {
            return None;
        }
        if self.plainly(cx, &has, at) && solve_again(&self.g, l, &has, &self.base_at_top(at)) {
            return None;
        }
        let n = crate::core::mark(crate::core::Marked::Local, &cx.locals[l].name);
        let (a, b) = (self.show_val(cx, &has), self.show_val(cx, at));
        let help = match cx.locals[l].param {
            Some(_) => text!("write `{n}`'s type, one whose values are both"),
            None => text!("make `{n}` a `ghost` parameter and write its type, one whose values are both"),
        };
        self.err(
            Diagnostic::error("E0372", text!("`{n}` is used at two types that don't agree: `{a}` and `{b}`"), span)
                .with_label(text!("used as {} `{b}` here", crate::core::article(&b)))
                .with_help(help),
        );
        Some(has)
    }

    /// `v`, without the refinements of the whole value.
    fn base_at_top(&self, v: &Val) -> Val {
        if self.refined_alias(&self.peel(v)).is_some() { self.base(v) } else { v.clone() }
    }

    /// Whether every `found` is an `expected`, below their tops, with
    /// nothing to prove.
    fn plainly(&mut self, cx: &Cx, expected: &Val, found: &Val) -> bool {
        self.trial(|e| {
            let (from, in_spec) = (e.obligations.len(), std::mem::take(&mut e.in_spec));
            let kind = ObKind::Pre { callee: Text::new() };
            let fits = e.refined_implies_inside(cx, expected, found, Span::default(), kind).is_none();
            e.in_spec = in_spec;
            fits && e.obligations.len() == from
        })
    }

    /// The untyped name at level `l` is used at type `at`: what a
    /// refinement there asks of it is noted, a condition of the
    /// declaration's (`name_conditions`), and true returned.
    pub(super) fn note_name_use(&mut self, cx: &Cx, l: usize, at: &Val, span: Span) -> bool {
        if self.refinement_at(cx, at).is_none() || self.gives_refinement(cx, &cx.ty_of(l), at) {
            return false;
        }
        self.untyped.uses.push(NameUse { cx: cx.clone(), level: l, at: at.clone(), span, in_spec: self.in_spec });
        true
    }

    /// The conditions the uses noted since the last call put on untyped
    /// names, over `cx`, each with its name's level. One that isn't among
    /// `known`, and that the name's type doesn't have. A use under a binder
    /// of its own whose type mentions it (`f~(k~Int -> Above k n)`) says
    /// nothing of the name alone: it is asked there.
    pub(super) fn name_conditions(&mut self, cx: &Cx, known: &[Pred]) -> Vec<Pred> {
        let mut out: Vec<Pred> = Vec::new();
        for u in std::mem::take(&mut self.untyped.uses) {
            if self.gives_refinement(&u.cx, &u.cx.ty_of(u.level), &u.at) {
                continue;
            }
            let ty = self.computed_at(&u.cx, &u.at);
            let shared = (0..u.cx.lvl().min(cx.lvl())).take_while(|&k| Rc::ptr_eq(&u.cx.locals[k].name, &cx.locals[k].name)).count();
            let mut used = Vec::new();
            super::free_levels(&quote(&self.g, u.cx.lvl(), &ty), u.cx.lvl(), 0, &mut used);
            if used.iter().any(|k| *k >= shared) {
                let saved = std::mem::replace(&mut self.in_spec, u.in_spec);
                if let Some((d, args)) = self.refined_alias(&ty) {
                    self.refined_obligation(&u.cx, d, args, Val::var(u.level), u.span);
                }
                self.in_spec = saved;
                continue;
            }
            let total = cx.lvl();
            for (fact, text, _, via) in self.alias_facts(cx, total, &quote(&self.g, total, &ty), Val::var(u.level)) {
                let tm = quote(&self.g, total, &fact);
                if !known.iter().chain(&out).any(|p| crate::core::tm_eq(&p.tm, &tm)) {
                    out.push(Pred { tm, text, span: u.span, is_post: false, alias: None, via });
                }
            }
        }
        out
    }

    /// Conditions `from_uses` (`name_conditions`) hold of the declaration's
    /// names wherever they are: an obligation made since `from`, which may
    /// have come before the use, relies on them. Not on one that calls a
    /// function that asks something itself.
    pub(super) fn rely_on_names(&mut self, from: usize, from_uses: &[Pred], cx: &Cx) {
        let total = cx.lvl();
        for p in from_uses {
            if self.calls_conditioned(&p.tm) {
                continue;
            }
            let mut used = Vec::new();
            super::free_levels(&p.tm, total, 0, &mut used);
            let fact = self.fact(cx, &p.tm);
            for i in from..self.obligations.len() {
                let o = &self.obligations[i];
                let here = o.module == self.cur && used.iter().all(|k| *k < o.cx.lvl() && Rc::ptr_eq(&o.cx.locals[*k].name, &cx.locals[*k].name));
                if here {
                    self.obligations[i].facts.push(fact.clone());
                }
            }
        }
    }

    /// Does `t` mention a function with a precondition?
    fn calls_conditioned(&self, t: &Tm) -> bool {
        matches!(t, Tm::Def(d) if self.specs.get(d).is_some_and(|s| s.preds.iter().any(|p| !p.is_post))) || t.any_sub(|x, _| self.calls_conditioned(x))
    }
}
