//! A function called from one place only, put there (SPEC §14): an
//! optimization over a whole program's closure-converted code, before
//! tail recursion and reference counting. Each definition's function (or
//! copy of one, `spec`) that the program calls exactly once, with all its
//! arguments, and refers to in no other way (as a value, a closure's code,
//! `main`) gets its body put in place of that call, its parameters bound to
//! the arguments by `let`s, in order: each argument is computed once,
//! before the body, as the call computed them. No code is duplicated, so
//! this is done whatever the body's size: the specialized copies of `bind`
//! made for a chain's continuations, each called by the one before, become
//! one function, as the chain written directly is.
//!
//! The count is over the code that is compiled, after inlining and
//! folding, so it is exact: a definition inlined everywhere, or never
//! compiled, calls nothing. It needs the whole program, so code compiled
//! to run when compiling (closed lemmas, staging, known values), which is added
//! to as compilation goes on, is left as it is.
//!
//! The body put in keeps its own variables (renamed past the caller's) and
//! their bounds; its calls in tail position stay tail calls only where the
//! call it replaces was one; a function of a cycle calling the caller back
//! makes the caller call itself, a loop. Code put in from another
//! definition is marked with it (`E::At`), so a runtime error there names
//! that definition, as it did when it was called.

use super::lower::*;
use super::rc::{each_sub, map_sub};

/// Put each function of `p` called from one place only there.
pub fn program(p: &mut Program) {
    let n = p.funcs.len();
    let mut calls = vec![0usize; n];
    let mut other = vec![false; n];
    let mut values = Vec::new();
    for f in &p.funcs {
        refs(&f.body, &mut calls, &mut other, &mut values);
    }
    // A definition's function used as a value, the program's entry and the
    // table of `Debug` instances are reached from outside the calls.
    let func_of = |d: u32| match p.defs.get(&d) {
        Some(DefShape::Fn { func, .. } | DefShape::Caf { func }) => Some(*func),
        _ => None,
    };
    for f in values.into_iter().chain([p.main]).filter_map(func_of).chain(p.debug) {
        other[f as usize] = true;
    }
    let once: Vec<bool> = (0..n).map(|f| matches!(p.funcs[f].kind, FnKind::Global) && !p.funcs[f].params.is_empty() && calls[f] == 1 && !other[f]).collect();
    if !once.contains(&true) {
        return;
    }
    let mut m = Merge { funcs: &mut p.funcs, once, into: 0 };
    // Those that stay functions first: each function called once is put
    // into its caller as the caller is rewritten, so each body is rewritten
    // once. Then any left, called only from a cycle of such functions.
    for pass in [false, true] {
        for i in 0..n {
            if m.once[i] != pass || matches!(m.funcs[i].kind, FnKind::Merged { .. }) {
                continue;
            }
            m.into = i;
            let body = std::mem::replace(&mut m.funcs[i].body, E::Erased);
            let owner = m.funcs[i].owner;
            m.funcs[i].body = m.go(body, owner);
        }
    }
}

/// The functions `e` calls (`calls`, how many times), those it refers to
/// otherwise (`other`: a closure's code), and the definitions it uses as
/// values (`values`, whose functions are then reached by other code).
fn refs(e: &E, calls: &mut [usize], other: &mut [bool], values: &mut Vec<u32>) {
    match e {
        E::Call { f, .. } => calls[*f as usize] += 1,
        E::MkClo { f, .. } => other[*f as usize] = true,
        E::Global(d) => values.push(*d),
        E::Static(v, id) => {
            for x in v.reachable(*id) {
                match v.node(x) {
                    SNode::Global(d) => values.push(*d),
                    SNode::Code(f) => other[*f as usize] = true,
                    _ => {}
                }
            }
        }
        _ => {}
    }
    each_sub(e, &mut |x| refs(x, calls, other, values));
}

struct Merge<'a> {
    funcs: &'a mut Vec<Func>,
    /// The functions called from one place only, not yet put there.
    once: Vec<bool>,
    /// The function whose body is being rewritten.
    into: usize,
}

impl Merge<'_> {
    /// `e`, in the body of `into`, code of `here`, with each call of a
    /// function called from there only replaced by its body.
    fn go(&mut self, e: E, here: u32) -> E {
        match e {
            E::Call { f, args, tail } if self.once[f as usize] && f as usize != self.into => {
                let args: Vec<E> = args.into_iter().map(|a| self.go(a, here)).collect();
                self.once[f as usize] = false;
                let callee = &mut self.funcs[f as usize];
                callee.kind = FnKind::Merged { into: self.into as u32 };
                let body = std::mem::replace(&mut callee.body, E::Erased);
                let (params, owner, nvars) = (callee.params.clone(), callee.owner, callee.nvars.max(callee.params.len() as u32));
                let bounds: Vec<(V, crate::range::Range)> = callee.bounds.iter().map(|(v, r)| (*v, *r)).collect();
                let caller = &mut self.funcs[self.into];
                let off = caller.nvars;
                caller.nvars += nvars;
                caller.bounds.extend(bounds.into_iter().map(|(v, r)| (v + off, r)));
                let mut body = renamed(body, off);
                if !tail {
                    body = not_tail(body);
                }
                // Its own calls of functions called once are put in too.
                let body = self.go(body, owner);
                let body = if owner == here { body } else { E::At(owner, Box::new(body)) };
                params.iter().zip(args).rev().fold(body, |b, (p, a)| E::Let(p + off, Box::new(a), Box::new(b)))
            }
            E::At(o, x) => E::At(o, Box::new(self.go(*x, o))),
            e => map_sub(e, &mut |x| self.go(x, here)),
        }
    }
}

/// `e` with its calls in tail position no longer in tail position.
fn not_tail(e: E) -> E {
    match e {
        E::Call { f, args, .. } => E::Call { f, args, tail: false },
        E::Apply { f, args, .. } => E::Apply { f, args, tail: false },
        E::Let(x, a, b) => E::Let(x, a, Box::new(not_tail(*b))),
        E::LetMulti(xs, a, b) => E::LetMulti(xs, a, Box::new(not_tail(*b))),
        E::Case { scrut, arms, lits, default } => E::Case {
            scrut,
            arms: arms.into_iter().map(|a| Arm { body: not_tail(a.body), ..a }).collect(),
            lits: lits.into_iter().map(|(l, b)| (l, not_tail(b))).collect(),
            default: default.map(|d| Box::new(not_tail(*d))),
        },
        E::At(o, b) => E::At(o, Box::new(not_tail(*b))),
        E::Dup(v, b) => E::Dup(v, Box::new(not_tail(*b))),
        E::Drop(v, b) => E::Drop(v, Box::new(not_tail(*b))),
        E::DropReuse(v, t, k, b) => E::DropReuse(v, t, k, Box::new(not_tail(*b))),
        e => e,
    }
}

/// `e` with each variable `v` renamed `v + off`.
fn renamed(e: E, off: V) -> E {
    let r = |v: V| v + off;
    match e {
        E::Var(v) => E::Var(r(v)),
        E::Let(x, a, b) => E::Let(r(x), Box::new(renamed(*a, off)), Box::new(renamed(*b, off))),
        E::LetMulti(xs, a, b) => E::LetMulti(xs.into_iter().map(r).collect(), Box::new(renamed(*a, off)), Box::new(renamed(*b, off))),
        E::MkClo { f, captured } => E::MkClo { f, captured: captured.into_iter().map(r).collect() },
        E::Case { scrut, arms, lits, default } => E::Case {
            scrut: r(scrut),
            arms: arms.into_iter().map(|a| Arm { con: a.con, fields: a.fields.into_iter().map(|x| x.map(r)).collect(), body: renamed(a.body, off) }).collect(),
            lits: lits.into_iter().map(|(l, b)| (renamed(l, off), renamed(b, off))).collect(),
            default: default.map(|d| Box::new(renamed(*d, off))),
        },
        E::Con { con, fields, reuse } => E::Con { con, fields: fields.into_iter().map(|x| renamed(x, off)).collect(), reuse: reuse.map(r) },
        E::Borrow { op, args, drops } => E::Borrow { op, args: args.into_iter().map(|x| renamed(x, off)).collect(), drops: drops.into_iter().map(r).collect() },
        E::Dup(v, b) => E::Dup(r(v), Box::new(renamed(*b, off))),
        E::Drop(v, b) => E::Drop(r(v), Box::new(renamed(*b, off))),
        E::DropReuse(v, t, k, b) => E::DropReuse(r(v), r(t), k, Box::new(renamed(*b, off))),
        e => map_sub(e, &mut |x| renamed(x, off)),
    }
}
