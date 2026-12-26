//! Closed lemmas (§7.2, #1464): a lemma with no parameters whose statement
//! can run is decided by running it when compiling, never by the prover.
//! A statement that can't run (a `forall`, `==` at a type compiled code
//! can't compare, a `ghost` value read where it would run) is proved, and
//! so is one whose answer depends on a type nothing fixes (`Ran::Open`).

use super::decls::Sig;
use super::interval::{looked_at_open, reads_open};
use super::{ClosedLemma, Elab};
use crate::core::{eval, quote, DefId, Env, Mult, Prim, Tm, Val};
use std::rc::Rc;

/// What running a closed lemma's statement finds (`Elab::run_closed`).
pub enum Ran {
    /// It is true, whatever the types nothing fixes in it are.
    Holds,
    /// It is false, whatever they are.
    False,
    /// Its truth may depend on a type nothing fixes: it is to be proved.
    Open,
    /// A runtime error.
    Failed(String),
}

impl Elab {
    /// Lemma `did`'s statement, of signature `sig` (its `let`s are its
    /// context's locals) and `ensures` `ens` at `span`, to run, if it is a
    /// closed lemma whose statement can run.
    pub(super) fn closed_lemma(&mut self, did: DefId, sig: &Sig, ens: &Tm, span: crate::source::Span) -> Option<ClosedLemma> {
        if !sig.binders.is_empty() {
            return None;
        }
        // Its `let`s, around what it states: each local of a closed
        // lemma's context is one, defined by a term over those before it.
        let mut lets = Vec::new();
        for l in 0..sig.cx.lvl() {
            let local = &sig.cx.locals[l];
            let def = local.def.clone()?;
            lets.push((local.name.clone(), quote(&self.g, l, &local.ty), def));
        }
        let wrap = |t: &Tm| {
            lets.iter().rev().fold(t.clone(), |body, (x, ty, def)| Tm::Let(x.clone(), Mult::Many, Rc::new(ty.clone()), def.clone(), Rc::new(body)))
        };
        let pres: Vec<Tm> = sig.preds.iter().filter(|p| !p.is_post).map(|p| p.tm.clone()).collect();
        let tm = wrap(ens);
        for t in pres.iter().chain([&tm]) {
            if !self.runs(did, t) {
                return None;
            }
        }
        let sides = match ens {
            Tm::PrimApp(Prim::Eq, args, _) if args.len() == 3 => {
                let ty = self.eval(&sig.cx, &args[2]);
                Some((wrap(&args[0]), wrap(&args[1]), quote(&self.g, 0, &ty)))
            }
            _ => None,
        };
        Some(ClosedLemma { module: self.cur.clone(), span, def: did, pres, tm, sides, open: None })
    }

    /// Run closed lemma `l` (`may_run`): its preconditions first; where one
    /// is false, it holds.
    pub fn run_closed(&self, l: &ClosedLemma, ev: &mut crate::native::eval::Evaluator) -> Ran {
        let mut run = |t: &Tm| {
            let t = self.left_open(t);
            if reads_open(&self.g, &t) {
                return Ran::Open;
            }
            match ev.eval(&t) {
                Ok(v) => {
                    let b = ev.is_false(v);
                    ev.release(v);
                    if b {
                        Ran::False
                    } else {
                        Ran::Holds
                    }
                }
                Err(e) if looked_at_open(&e) => Ran::Open,
                Err(e) => Ran::Failed(e),
            }
        };
        let mut open = false;
        for p in &l.pres {
            match run(p) {
                Ran::Holds => {}
                Ran::False => return Ran::Holds,
                Ran::Open => open = true,
                e @ Ran::Failed(_) => return e,
            }
        }
        match run(&l.tm) {
            // False, unless the precondition not decided is too.
            Ran::False if open => Ran::Open,
            r => r,
        }
    }

    /// Can the closed term `t`, part of declaration `did`'s statement, run?
    /// Not with a `forall`, a comparison at a type compiled code can't
    /// compare (E0263), or a `ghost` value read where it would run.
    fn runs(&mut self, did: DefId, t: &Tm) -> bool {
        let mut todo: Vec<(Tm, usize)> = vec![(t.clone(), 0)];
        while let Some((t, depth)) = todo.pop() {
            match &t {
                Tm::PrimApp(Prim::Forall(_) | Prim::SameValues, ..) => return false,
                Tm::PrimApp(Prim::Eq | Prim::Ne, args, _) if args.len() == 3 => {
                    if !self.compiled_eq(&args[2], depth) {
                        return false;
                    }
                    todo.push((args[0].clone(), depth));
                    todo.push((args[1].clone(), depth));
                }
                _ => {
                    t.any_sub(|s, n| {
                        todo.push((s.clone(), depth + n));
                        false
                    });
                }
            }
        }
        !crate::usage::has_no_compiled_form(self, did, t)
    }

    /// Can compiled code compare values of type `ty`, a term under `depth`
    /// binders, with `==`? Not a function's, nor one holding a function or
    /// a `ghost` field, nor one decided by a type variable.
    fn compiled_eq(&self, ty: &Tm, depth: usize) -> bool {
        let env = Env::from((0..depth).map(Val::var).collect::<Vec<_>>());
        let ty = eval(&self.g, &env, ty);
        matches!(self.eq_leaves(&ty, depth), Ok(leaves) if leaves.is_empty())
    }
}
