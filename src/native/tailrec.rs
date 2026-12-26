//! Recursion made tail recursion (SPEC §14): an optimization over
//! closure-converted code, before reference counting, so that a function
//! whose recursive call is followed by a little work runs in constant stack.
//! It runs after proofs and gives exactly the results the code it replaces
//! gives, failures and their order included.
//!
//! A definition's function `f` qualifies when every path that ends in a
//! call of `f` itself has one of two shapes, and at least one path does:
//!
//! - **A constructor around the call** (`n :: f (n - 1)`; "tail recursion
//!   modulo cons"). `f.dps xs dest i` computes `f xs` and stores it in field
//!   `i` of the cell `dest`. At such a path `f` builds the cell with the field
//!   empty and calls `f.dps` to fill it; `f.dps` does the same, storing each
//!   new cell into the previous one, and calls itself in tail position. The
//!   cell with the empty field is new and reaches no other code before it is
//!   complete. Its one reference is the field it is stored in (`SetField`
//!   takes it), and `f.dps` borrows `dest`, which that field holds: the
//!   cell's count stays one, never counted up and down at each step. It is
//!   never matched on, so nothing reuses its memory while it is filled.
//!   Fields after the call must be atoms (they run after the call today, and
//!   atoms do nothing).
//! - **An associative operator on the call and an atom** (`n + f (n - 1)`).
//!   Only built-in operators that are associative for every value, and only
//!   where accumulating costs no more than the recursion it replaces. The
//!   other operand must be an atom, already computed before the call, so
//!   nothing runs in a different order: code between the call and the
//!   operator computing it (`let c = digit (n % b)` before `f (n / b) ++
//!   c`) is moved before the call first (`hoist`), after the call's
//!   arguments, where it doesn't use the call's result and is `Quiet`:
//!   it can neither fail nor be seen, so moving it changes nothing.
//!   - `+` and `*` (on `Int` and `Nat`, which have no fixed size;
//!     commutative, so the call may be on either side): `f.acc xs acc`
//!     computes `acc ⊕ f xs`, passing `acc ⊕ n` on in tail position.
//!   - `++` with the call on the left (`f xs ++ s`): `f.acc xs acc`
//!     computes `f xs ++` what `acc` holds, passing `s` put in front of
//!     `acc` on (`BOp::ConcatPush`), and at the base case appends `acc` to
//!     its value (`BOp::ConcatAll`). How depends on what `++` copies, which
//!     the value's representation, and so its type, decides (code generic
//!     in the type has the same representations): a list's `++` copies at
//!     most its left side, so `acc` is the list, `s ++ acc` copying just
//!     `s`, and only where `s` is shared (taken at its last use, an `s` no
//!     one else holds gives its cells, and so does the base case's value); a
//!     string's, bytes' or array's copies both, so `s ++ acc` would copy the
//!     growing value at each step, and `acc` is the value so far reversed
//!     instead, an array no other code sees: each piece written after it
//!     last first, in place, and at the end the base case's value too and
//!     the whole reversed in place (`array::push_reversed`). `acc` is taken
//!     by each step, as `ConcatAfter`'s is.
//!   - `++` with the call on the right (`s ++ f xs`): `f.acc xs acc`
//!     computes what `acc` holds `++ f xs`, passing `s` put after `acc` on
//!     (`BOp::ConcatAfter`, which takes `acc`), and at the base case
//!     appends its value (`BOp::ConcatAfterAll`). For a string, bytes or
//!     array, `acc` is the value so far, which no other code holds: `acc ++
//!     s` appends in place, with room that doubles. For a list that would
//!     copy `acc` at each step, so `acc` is a list of the pieces, the last
//!     first, put in front of the value at the end, each copied at most
//!     once (a piece no one else holds by then gives its cells).

use super::lower::*;
use crate::native::ir::Op;

/// Rewrite the definitions' functions in `funcs[from..]`, adding helpers.
/// `nil` is the empty list's constructor, which `f.acc` for `++` starts
/// with; without it, `++` isn't rewritten. `proved`: the program's guarded
/// operations can't fail (no run-time checks are compiled, §13.3).
pub fn program(funcs: &mut Vec<Func>, from: usize, nil: Option<u32>, proved: bool) {
    let end = funcs.len();
    let mut quiet = Quiet { proved, funcs: vec![None; end] };
    for i in from..end {
        if !matches!(funcs[i].kind, FnKind::Global) || funcs[i].params.is_empty() || funcs[i].params.len() + 2 > MAX_ARITY {
            continue;
        }
        let me = i as u32;
        let body = std::mem::replace(&mut funcs[i].body, E::Erased);
        let mut fresh = Fresh(funcs[i].nvars);
        let body = hoist(body, me, &mut |e| quiet.code(funcs, e), &mut fresh);
        funcs[i].body = body;
        funcs[i].nvars = fresh.0;
        let mut s = Scan::default();
        scan(&funcs[i].body, me, &mut s);
        if s.cons == 0 && s.acc.is_empty() || s.cons > 0 && !s.acc.is_empty() {
            continue;
        }
        let helper = funcs.len() as u32;
        if s.cons > 0 {
            dps(funcs, i, helper);
        } else if let Some(mode) = acc_mode(&s.acc, nil) {
            acc(funcs, i, helper, mode);
        }
    }
}

/// What a function's tail positions hold.
#[derive(Default)]
struct Scan {
    /// Operator paths: the operation, and whether the call is its left operand.
    acc: Vec<(BOp, bool)>,
    /// Constructor paths.
    cons: usize,
}

/// An expression that does nothing when it runs: its value is ready.
fn atom(e: &E) -> bool {
    matches!(e, E::Var(_) | E::Int(_) | E::Str(_) | E::Bytes(_) | E::Static(..) | E::Erased | E::Unit | E::ConFn(_))
}

fn is_self(e: &E, me: u32) -> bool {
    matches!(e, E::Call { f, .. } if *f == me)
}

/// `let r = f args in x ⊕ r` (or `r ⊕ x`): the operation and whether the
/// call is on the left.
fn op_path(r: V, a: &E, b: &E, me: u32) -> Option<(BOp, bool)> {
    if !is_self(a, me) {
        return None;
    }
    let E::Borrow { op: op @ BOp::Prim(p, _), args, .. } = b else { return None };
    if !matches!(p, Op::Add | Op::Mul | Op::Concat) || args.len() != 2 {
        return None;
    }
    let is_r = |e: &E| matches!(e, E::Var(v) if *v == r);
    match (&args[0], &args[1]) {
        (x, y) if is_r(y) && atom(x) && !is_r(x) => Some((*op, false)),
        (x, y) if is_r(x) && atom(y) && !is_r(y) => Some((*op, true)),
        _ => None,
    }
}

/// A constructor with a call of `me` as a field and only atoms after it:
/// that field.
fn con_path(e: &E, me: u32) -> Option<usize> {
    let E::Con { fields, reuse: None, .. } = e else { return None };
    let k = fields.iter().rposition(|x| is_self(x, me))?;
    fields[k + 1..].iter().all(atom).then_some(k)
}

/// The tail positions of `e`: through `let` bodies and `match` arms.
fn scan(e: &E, me: u32, s: &mut Scan) {
    match e {
        E::Let(r, a, b) => match op_path(*r, a, b, me) {
            Some(p) => s.acc.push(p),
            None => scan(b, me, s),
        },
        E::At(_, b) => scan(b, me, s),
        E::Case { arms, lits, default, .. } => {
            arms.iter().for_each(|a| scan(&a.body, me, s));
            lits.iter().for_each(|(_, b)| scan(b, me, s));
            if let Some(d) = default {
                scan(d, me, s);
            }
        }
        _ if con_path(e, me).is_some() => s.cons += 1,
        // Tail calls of `me` stay tail calls; anything else is a value.
        _ => {}
    }
}

/// How `f.acc` accumulates.
#[derive(Clone, Copy)]
enum Mode {
    /// `acc ⊕ f xs`, for a commutative `⊕`.
    Op(BOp),
    /// `f xs ++` what the accumulator holds, starting from the empty list.
    Pieces { nil: u32 },
    /// What the accumulator holds `++ f xs`, starting from the empty list.
    After { nil: u32 },
}

fn acc_mode(paths: &[(BOp, bool)], nil: Option<u32>) -> Option<Mode> {
    let (op, _) = paths[0];
    let BOp::Prim(p, _) = op else { return None };
    if !paths.iter().all(|(o, _)| matches!(o, BOp::Prim(q, _) if *q == p)) {
        return None;
    }
    match p {
        // Commutative: `acc + f xs` whichever side the call is on.
        Op::Add | Op::Mul => Some(Mode::Op(op)),
        // `f xs ++ s`, or `s ++ f xs`, the same on every path.
        Op::Concat if paths.iter().all(|(_, call_left)| *call_left) => nil.map(|nil| Mode::Pieces { nil }),
        Op::Concat if paths.iter().all(|(_, call_left)| !*call_left) => nil.map(|nil| Mode::After { nil }),
        _ => None,
    }
}

/// Fresh variables for a function being rewritten.
struct Fresh(u32);

impl Fresh {
    fn var(&mut self) -> V {
        self.0 += 1;
        self.0 - 1
    }
}

/// `e` where it is no longer in tail position.
fn untail(e: E) -> E {
    match e {
        E::Call { f, args, .. } => E::Call { f, args, tail: false },
        E::Apply { f, args, .. } => E::Apply { f, args, tail: false },
        e => e,
    }
}

/// Rewrite the tail positions of `e` with `leaf`, which gets each one that
/// isn't a `let` or a `match`.
fn map_tail(e: E, leaf: &mut dyn FnMut(E) -> E) -> E {
    match e {
        E::Let(x, a, b) => E::Let(x, a, Box::new(map_tail(*b, leaf))),
        E::At(o, b) => E::At(o, Box::new(map_tail(*b, leaf))),
        E::Case { scrut, arms, lits, default } => E::Case {
            scrut,
            arms: arms.into_iter().map(|a| Arm { body: map_tail(a.body, leaf), ..a }).collect(),
            lits: lits.into_iter().map(|(l, b)| (l, map_tail(b, leaf))).collect(),
            default: default.map(|d| Box::new(map_tail(*d, leaf))),
        },
        e => leaf(e),
    }
}

fn new_helper(funcs: &mut Vec<Func>, i: usize, suffix: &str, extra: &[V], body: E, nvars: u32) {
    let f = &funcs[i];
    let mut params = f.params.clone();
    params.extend_from_slice(extra);
    let name = format!("{}.{suffix}", f.name);
    let owner = f.owner;
    // Its calls pass what calls of the function would.
    let bounds = f.bounds.clone();
    funcs.push(Func { name, owner, kind: FnKind::Global, params, body, nvars, rets: 1, bounds });
}

// ── code after the call moved before it ─────────────────────────────────────

/// Which code computes a value and nothing else, and can't fail: moving it
/// before or after other code changes no result, failure or effect.
struct Quiet {
    proved: bool,
    /// Each function's body's answer, once known (`Some(true)` while it is
    /// being found: a function of a cycle ends, as every function does, so
    /// a call back into one being looked at adds nothing).
    funcs: Vec<Option<bool>>,
}

impl Quiet {
    fn code(&mut self, funcs: &[Func], e: &E) -> bool {
        match e {
            E::Var(_) | E::Int(_) | E::Str(_) | E::Bytes(_) | E::Static(..) | E::Erased | E::Unit | E::ConFn(_) | E::MkClo { .. } => true,
            E::Let(_, a, b) => self.code(funcs, a) && self.code(funcs, b),
            // Counting changes nothing a program sees.
            E::At(_, b) | E::Dup(_, b) | E::Drop(_, b) => self.code(funcs, b),
            E::Con { fields: xs, reuse: None, .. } | E::Tuple(xs) => xs.iter().all(|x| self.code(funcs, x)),
            E::Borrow { op, args, .. } => {
                let op = match op {
                    BOp::Prim(p, nat) => match p {
                        Op::Add | Op::Mul | Op::Neg | Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Len | Op::Concat | Op::TypeApply | Op::ArrayOf | Op::StringOf => true,
                        // Guarded: they fail only where a check is compiled.
                        Op::Sub => !nat || self.proved,
                        Op::Div | Op::Rem | Op::Index => self.proved,
                        Op::Par | Op::When => false,
                    },
                    BOp::Builtin(sym) => checkers_rt::builtins::PURE.contains(sym),
                    BOp::Field(_) | BOp::Proj(_) | BOp::ProjRest(_) => true,
                    BOp::SetField | BOp::ConcatPush | BOp::ConcatAll | BOp::ConcatAfter | BOp::ConcatAfterAll => false,
                };
                op && args.iter().all(|x| self.code(funcs, x))
            }
            E::Case { arms, lits, default, .. } => {
                arms.iter().all(|a| self.code(funcs, &a.body))
                    && lits.iter().all(|(l, b)| self.code(funcs, l) && self.code(funcs, b))
                    && default.as_deref().is_none_or(|d| self.code(funcs, d))
            }
            E::Call { f, args, .. } => args.iter().all(|x| self.code(funcs, x)) && self.func(funcs, *f as usize),
            _ => false,
        }
    }

    fn func(&mut self, funcs: &[Func], f: usize) -> bool {
        if let Some(known) = self.funcs.get(f).copied().flatten() {
            return known;
        }
        // A function added after this pass began (a helper) or not a
        // definition's: no answer.
        if f >= self.funcs.len() || !matches!(funcs[f].kind, FnKind::Global) {
            return false;
        }
        self.funcs[f] = Some(true);
        let r = self.code(funcs, &funcs[f].body);
        self.funcs[f] = Some(r);
        r
    }
}

/// `e` with each tail position `let r = f args in let x = c in … r ⊕ x`
/// (or `x ⊕ r`), `f` being `me`, the code `c` between the call and the
/// operator computing the other operand before the call instead, where
/// none of it uses `r` and all of it is `quiet`: `f (n / b) ++ digit (n %
/// b)` is then `++` on the call and a variable, which `f.acc` accumulates.
fn hoist(e: E, me: u32, quiet: &mut dyn FnMut(&E) -> bool, fresh: &mut Fresh) -> E {
    match e {
        E::Let(r, a, b) => {
            // The call's own `let`s (its arguments computed) come first.
            let mut before = Vec::new();
            let mut call = *a;
            while let E::Let(y, v, next) = call {
                before.push((y, v));
                call = *next;
            }
            let mut lets = Vec::new();
            let mut rest = *b;
            if is_self(&call, me) {
                while let E::Let(x, c, next) = rest {
                    lets.push((x, c));
                    rest = *next;
                }
                let moved = !lets.is_empty() && op_path(r, &call, &rest, me).is_some() && lets.iter().all(|(_, c)| !free_vars(c).contains(&r) && quiet(c));
                if moved {
                    // The call's arguments are computed first, as they were,
                    // then the code moved, then the call: a `/` the arguments
                    // compute still comes before a `%` of the same operands
                    // moved after it, so one division gives both.
                    let E::Call { f, args, tail } = call else { unreachable!() };
                    let mut binds = Vec::new();
                    let args = args
                        .into_iter()
                        .map(|a| {
                            if atom(&a) {
                                return a;
                            }
                            let v = fresh.var();
                            binds.push((v, Box::new(a)));
                            E::Var(v)
                        })
                        .collect();
                    let e = E::Let(r, Box::new(E::Call { f, args, tail }), Box::new(rest));
                    let e = lets.into_iter().rev().fold(e, |b, (x, c)| E::Let(x, c, Box::new(b)));
                    let e = binds.into_iter().rev().fold(e, |b, (y, v)| E::Let(y, v, Box::new(b)));
                    return before.into_iter().rev().fold(e, |b, (y, v)| E::Let(y, v, Box::new(b)));
                }
            }
            let a = before.into_iter().rev().fold(call, |b, (y, v)| E::Let(y, v, Box::new(b)));
            let b = lets.into_iter().rev().fold(rest, |b, (x, c)| E::Let(x, c, Box::new(b)));
            E::Let(r, Box::new(a), Box::new(hoist(b, me, quiet, fresh)))
        }
        E::At(o, b) => E::At(o, Box::new(hoist(*b, me, quiet, fresh))),
        E::Case { scrut, arms, lits, default } => E::Case {
            scrut,
            arms: arms.into_iter().map(|a| Arm { body: hoist(a.body, me, quiet, fresh), ..a }).collect(),
            lits: lits.into_iter().map(|(l, b)| (l, hoist(b, me, quiet, fresh))).collect(),
            default: default.map(|d| Box::new(hoist(*d, me, quiet, fresh))),
        },
        e => e,
    }
}

// ── an operator after the call ──────────────────────────────────────────────

fn acc(funcs: &mut Vec<Func>, i: usize, helper: u32, mode: Mode) {
    let me = i as u32;
    let body = funcs[i].body.clone();
    let mut fresh = Fresh(funcs[i].nvars);
    let acc = fresh.var();
    // `x` added to the accumulator: `acc ⊕ x`, or the piece `x` in front.
    let add = |x: E| match mode {
        Mode::Op(op) => E::Borrow { op, args: vec![E::Var(acc), x], drops: Vec::new() },
        Mode::Pieces { .. } => E::Borrow { op: BOp::ConcatPush, args: vec![x, E::Var(acc)], drops: Vec::new() },
        Mode::After { .. } => E::Borrow { op: BOp::ConcatAfter, args: vec![E::Var(acc), x], drops: Vec::new() },
    };
    // `f.acc xs acc`: each value `v` becomes `acc ⊕ v`, `v ++` what `acc`
    // holds, or what `acc` holds `++ v`.
    let finish = |v: E| match mode {
        Mode::Op(op) => E::Borrow { op, args: vec![E::Var(acc), v], drops: Vec::new() },
        Mode::Pieces { .. } => E::Borrow { op: BOp::ConcatAll, args: vec![v, E::Var(acc)], drops: Vec::new() },
        Mode::After { .. } => E::Borrow { op: BOp::ConcatAfterAll, args: vec![E::Var(acc), v], drops: Vec::new() },
    };
    let helper_body = map_acc(body, me, &mut |e, fresh: &mut Fresh| match e {
        // `x ⊕ f args` (or `f args ++ x`): `f.acc args (acc ⊕ x)` (or with
        // `x` in front of `acc`), the arguments first.
        Site::Op(args, x) => {
            let mut binds = Vec::new();
            let mut vs = Vec::new();
            for a in args {
                let v = fresh.var();
                binds.push((v, a));
                vs.push(E::Var(v));
            }
            let t = fresh.var();
            vs.push(E::Var(t));
            let call = E::Call { f: helper, args: vs, tail: true };
            let next = E::Let(t, Box::new(add(x)), Box::new(call));
            binds.into_iter().rev().fold(next, |b, (v, a)| E::Let(v, Box::new(a), Box::new(b)))
        }
        // `f args`: `f.acc args acc`.
        Site::Call(mut args) => {
            args.push(E::Var(acc));
            E::Call { f: helper, args, tail: true }
        }
        Site::Value(e @ E::Fail(_)) => e,
        // `acc * 1`, `acc + 0`: `acc`.
        Site::Value(e) if identity(mode, &e) => E::Var(acc),
        Site::Value(e) => {
            let r = fresh.var();
            E::Let(r, Box::new(untail(e)), Box::new(finish(E::Var(r))))
        }
    }, &mut fresh);
    new_helper(funcs, i, "acc", &[acc], helper_body, fresh.0);
    // `f` itself: `x ⊕ f args` is `f.acc args x`; `f args ++ x` is `f.acc`
    // with `x` in front of an empty accumulator.
    let body = std::mem::replace(&mut funcs[i].body, E::Erased);
    let mut fresh = Fresh(funcs[i].nvars);
    funcs[i].body = map_acc(body, me, &mut |e, fresh: &mut Fresh| match e {
        Site::Op(mut args, x) => match mode {
            Mode::Op(_) => {
                args.push(x);
                E::Call { f: helper, args, tail: true }
            }
            Mode::Pieces { nil } | Mode::After { nil } => {
                let (empty, ps) = (fresh.var(), fresh.var());
                args.push(E::Var(ps));
                let call = E::Call { f: helper, args, tail: true };
                let one = match mode {
                    Mode::After { .. } => E::Borrow { op: BOp::ConcatAfter, args: vec![E::Var(empty), x], drops: Vec::new() },
                    _ => E::Borrow { op: BOp::ConcatPush, args: vec![x, E::Var(empty)], drops: Vec::new() },
                };
                E::Let(empty, Box::new(E::Con { con: nil, fields: Vec::new(), reuse: None }), Box::new(E::Let(ps, Box::new(one), Box::new(call))))
            }
        },
        Site::Call(args) => E::Call { f: me, args, tail: true },
        Site::Value(e) => e,
    }, &mut fresh);
    funcs[i].nvars = fresh.0;
}

/// Is `e` the identity of `mode`'s operator, so that `acc ⊕ e` is `acc`?
/// (For `++`, `e` comes first: it is the result's start.)
fn identity(mode: Mode, e: &E) -> bool {
    matches!((mode, e), (Mode::Op(BOp::Prim(Op::Add, _)), E::Int(0)) | (Mode::Op(BOp::Prim(Op::Mul, _)), E::Int(1)))
}

/// A tail position, for the operator rewrite.
enum Site {
    /// `x ⊕ f args` or `f args ⊕ x`: the arguments and `x`.
    Op(Vec<E>, E),
    /// `f args`.
    Call(Vec<E>),
    /// Anything else.
    Value(E),
}

fn map_acc(e: E, me: u32, leaf: &mut dyn FnMut(Site, &mut Fresh) -> E, fresh: &mut Fresh) -> E {
    match e {
        E::Let(r, a, b) => {
            if op_path(r, &a, &b, me).is_some() {
                let (E::Call { args, .. }, E::Borrow { args: ops, .. }) = (*a, *b) else { unreachable!() };
                let x = ops.into_iter().find(|o| !matches!(o, E::Var(v) if *v == r)).expect("the other operand");
                return leaf(Site::Op(args, x), fresh);
            }
            E::Let(r, a, Box::new(map_acc(*b, me, leaf, fresh)))
        }
        E::At(o, b) => E::At(o, Box::new(map_acc(*b, me, leaf, fresh))),
        E::Case { scrut, arms, lits, default } => E::Case {
            scrut,
            arms: arms.into_iter().map(|a| Arm { body: map_acc(a.body, me, leaf, fresh), ..a }).collect(),
            lits: lits.into_iter().map(|(l, b)| (l, map_acc(b, me, leaf, fresh))).collect(),
            default: default.map(|d| Box::new(map_acc(*d, me, leaf, fresh))),
        },
        E::Call { f, args, .. } if f == me => leaf(Site::Call(args), fresh),
        e => leaf(Site::Value(e), fresh),
    }
}

// ── a constructor around the call ───────────────────────────────────────────

fn dps(funcs: &mut Vec<Func>, i: usize, helper: u32) {
    let me = i as u32;
    let body = funcs[i].body.clone();
    let mut fresh = Fresh(funcs[i].nvars);
    let dest = fresh.var();
    let idx = fresh.var();
    let set = |x: E| E::Borrow { op: BOp::SetField, args: vec![E::Var(dest), E::Var(idx), x], drops: Vec::new() };
    // `f.dps xs dest idx`: store `f xs` in field `idx` of `dest`.
    let helper_body = {
        let mut leaf = |e: E| -> E {
            if let Some(k) = con_path(&e, me) {
                // A new cell with the field empty, stored; then fill that field.
                let (con, args, hole) = open(e, k);
                let c = fresh.var();
                let u = fresh.var();
                let mut args = args;
                // The cell is stored, its one reference the field's; the
                // call fills it through `u`, which the field holds.
                args.extend([E::Var(u), E::Int(k as i64)]);
                let call = E::Call { f: helper, args, tail: true };
                return E::Let(c, Box::new(E::Con { con, fields: hole, reuse: None }), Box::new(E::Let(u, Box::new(set(E::Var(c))), Box::new(call))));
            }
            match e {
                E::Call { f, mut args, .. } if f == me => {
                    args.extend([E::Var(dest), E::Var(idx)]);
                    E::Call { f: helper, args, tail: true }
                }
                e @ E::Fail(_) => e,
                e => {
                    let r = fresh.var();
                    let u = fresh.var();
                    E::Let(r, Box::new(untail(e)), Box::new(E::Let(u, Box::new(set(E::Var(r))), Box::new(E::Unit))))
                }
            }
        };
        map_tail(body, &mut leaf)
    };
    new_helper(funcs, i, "dps", &[dest, idx], helper_body, fresh.0);
    // `f` itself: build the cell, have `f.dps` fill it, return it.
    let body = std::mem::replace(&mut funcs[i].body, E::Erased);
    let mut fresh = Fresh(funcs[i].nvars);
    funcs[i].body = map_tail(body, &mut |e| {
        let Some(k) = con_path(&e, me) else { return e };
        let (con, mut args, hole) = open(e, k);
        let c = fresh.var();
        let u = fresh.var();
        args.extend([E::Var(c), E::Int(k as i64)]);
        let fill = E::Call { f: helper, args, tail: false };
        E::Let(c, Box::new(E::Con { con, fields: hole, reuse: None }), Box::new(E::Let(u, Box::new(fill), Box::new(E::Var(c)))))
    });
    funcs[i].nvars = fresh.0;
}

/// A constructor path: the constructor, the call's arguments, and the
/// fields with field `k` empty.
fn open(e: E, k: usize) -> (u32, Vec<E>, Vec<E>) {
    let E::Con { con, mut fields, .. } = e else { unreachable!() };
    let E::Call { args, .. } = std::mem::replace(&mut fields[k], E::Erased) else { unreachable!() };
    (con, args, fields)
}
