//! A `forall` a function promises (SPEC §9.9, #1107): a caller has it at the
//! values it reads the call's result at, so its statement must read the
//! result at its variables (E0289). `verify::smt` finds the same reads in
//! what it gives the prover (`reads`).

use super::test_build::mentions_error;
use super::*;
use crate::verify::smt;

impl Elab {
    /// Each `forall` the module's functions promise has a read of the result
    /// that a caller can use it at.
    pub fn check_promises(&mut self) {
        let cur = self.cur.clone();
        let mut fns: Vec<DefId> = self.specs.keys().copied().filter(|d| *self.g.defs[d.0 as usize].module == *cur).collect();
        fns.sort();
        let mut seen = HashSet::new();
        for d in fns {
            let n = self.specs[&d].n_binders;
            let posts: Vec<Pred> = self.specs[&d].preds.iter().filter(|p| p.is_post && p.alias.is_none() && !Self::forall_free(&p.tm)).cloned().collect();
            for p in posts {
                let tm = crate::core::zonk_metas(&self.g, n + 1, &p.tm);
                if mentions_error(&tm) {
                    continue;
                }
                let mut unread = Vec::new();
                self.unread(&tm, 0, &mut unread);
                // An instance's function has its class's, at one place.
                if let (Some(x), true) = (unread.first(), seen.insert(p.span)) {
                    let r = self.fn_meta.get(&d).and_then(|m| m.result.clone()).unwrap_or_else(|| "result".to_string());
                    let (r, x) = (crate::core::local_named(&r), crate::core::local_named(x));
                    self.err(
                        Diagnostic::error("E0289", text!("no caller could use this `forall`"), p.span)
                            .with_label(text!("nothing here reads `{r}` at `{x}`"))
                            .with_note(text!("a caller has it for each `{x}` it reads `{r}` at: with an index, a call or a field, and `{x}` itself in it, not in arithmetic there"))
                            .with_help(text!("say it with such a read; or make it a lemma, whose `forall` is used with `have`")),
                    );
                }
            }
        }
    }

    /// The variables of the `forall`s in `t` that no read of the result,
    /// variable `r`, has.
    fn unread(&self, t: &Tm, r: usize, out: &mut Vec<Name>) {
        let Tm::PrimApp(Prim::Forall(_), a, _) = t else {
            t.any_sub(|x, k| {
                self.unread(x, r + k, out);
                false
            });
            return;
        };
        // A `forall` that is its conclusion is one with it.
        let one = smt::merged(&self.g.well_known, &a[0]);
        let (mut names, mut body) = (Vec::new(), one.as_ref().unwrap_or(&a[0]));
        while let Tm::Pi(x, _, _, _, b, _) = body {
            names.push(x.clone());
            body = b;
        }
        let n = names.len();
        let mut read = vec![false; n];
        self.read_at(body, r + n, 0, n, &mut read);
        out.extend(names.iter().enumerate().filter(|(k, _)| !read[n - 1 - k]).map(|(_, x)| x.clone()));
        self.unread(body, r + n, out);
    }

    /// Mark in `read` the variables from `lo` to `lo + n` that a read of the
    /// result, variable `r`, is at: a call, an index or a field that has
    /// both, with nothing the prover computes around them.
    fn read_at(&self, t: &Tm, r: usize, lo: usize, n: usize, read: &mut [bool]) {
        let mut fv = BTreeSet::new();
        crate::core::free_vars(t, 0, &mut fv);
        if !fv.contains(&r) || !fv.range(lo..lo + n).any(|_| true) {
            return;
        }
        let applied = match t {
            Tm::App(..) => !matches!(t.head(), Tm::Def(d) if !smt::applied(self, *d)),
            Tm::PrimApp(p, _, _) => matches!(p, Prim::Index),
            Tm::Field(..) => true,
            _ => false,
        };
        if applied && self.only_applied(t, lo, n) {
            for i in fv.range(lo..lo + n) {
                read[i - lo] = true;
            }
        }
        // One in `t` that isn't its conclusion has reads of its own.
        t.any_sub(|x, k| {
            if matches!(x, Tm::PrimApp(Prim::Forall(_), ..)) {
                return false;
            }
            self.read_at(x, r + k, lo + k, n, read);
            false
        });
    }

    /// Whether the variables from `lo` to `lo + n` are in `t` only as
    /// arguments of calls, indexes, fields and constructors.
    fn only_applied(&self, t: &Tm, lo: usize, n: usize) -> bool {
        let mut fv = BTreeSet::new();
        crate::core::free_vars(t, 0, &mut fv);
        if !fv.range(lo..lo + n).any(|_| true) {
            return true;
        }
        let ok = match t {
            Tm::Var(_) | Tm::Field(..) | Tm::ConApp(..) => true,
            Tm::App(..) => !matches!(t.head(), Tm::Def(d) if !smt::applied(self, *d)),
            Tm::PrimApp(p, _, _) => matches!(p, Prim::Index | Prim::Len),
            _ => false,
        };
        ok && !t.any_sub(|x, k| k > 0 || !self.only_applied(x, lo, n))
    }
}
