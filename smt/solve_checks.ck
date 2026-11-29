# solve_checks.ck — `check`s of `smt.solve`'s search (`smt.cdcl`): goals
# whose refutation needs decisions and learned clauses, one that needs
# several, a satisfiable structure, and the work running out; and of the
# equality check around it (`smt.euf`): transitivity, congruence after a
# decision, a predicate, `=` between `Bool`s, and what equality alone
# doesn't refute; and of arithmetic beside it (`smt.lia`): comparisons,
# integer equalities true and false, equalities the e-graph gives, what it
# doesn't refute, and the work running out. Every `ckc check` of this file runs them.

module solve_checks

import std.list
import smtlib (Query)
import term (Term, Context, App, Boolean)
import solve (Limits, Proved, GaveUp, Incomplete, OutOfWork)

fn query src -> q : src~Bytes, q~Option Query
    match smtlib.parse src
        Ok x  -> Some x
        Err _ -> None

fn context src -> c : src~Bytes, c~Context
    match query src
        Some q -> q.context
        None   -> term.empty

fn goal src -> t : src~Bytes, t~Term
    match query src
        Some q -> q.goal
        None   -> App (Boolean False) []

fn solved src work -> v : src~Bytes, work~Nat, v~solve.Verdict
    solve.verdict (solve.solve (solve.prepare (context src)) (goal src) (Limits work)).answer

# How many clauses the search learned from conflicts.
fn learned src work -> n : src~Bytes, work~Nat, n~Nat
    (solve.solve (solve.prepare (context src)) (goal src) (Limits work)).learned

# Every clause of two variables but `(or (not p) (not q))`, and the goal
# `(and p q)`: unit propagation alone assigns nothing, so the refutation
# needs a decision and a learned clause.
let TWO = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(assert (or p (not q)))(assert (or (not p) q))(assert (not (and p q)))(check-sat)"

check solved TWO 1000 == Proved
check learned TWO 1000 >= 1

# Every clause of three variables, the last as the goal: several learned
# clauses.
let THREE = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(assert (or p q (not r)))(assert (or p (not q) r))(assert (or p (not q) (not r)))(assert (or (not p) q r))(assert (or (not p) q (not r)))(assert (or (not p) (not q) r))(assert (not (and p q r)))(check-sat)"

check solved THREE 1000 == Proved
check learned THREE 1000 >= 2

# A satisfying assignment of the Boolean structure: `p` false, `q` true.
check solved b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(assert (not p))(check-sat)" 1000
      == GaveUp Incomplete

# Out of work before the search ends.
check solved THREE 40 == GaveUp OutOfWork

# Refuted by unit propagation alone: no decision, nothing learned.
let UNIT = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (and p q))(assert (not q))(check-sat)"

check solved UNIT 1000 == Proved
check learned UNIT 1000 == 0

# ── Equality ─────────────────────────────────────────────────────────────────

let U = b"(set-logic ALL)(declare-sort U 0)(declare-fun f (U) U)(declare-fun p (U) Bool)(declare-const a U)(declare-const b U)(declare-const c U)"

fn euf facts goal -> src : facts~Bytes, goal~Bytes, src~Bytes
    U ++ facts ++ b"(assert (not " ++ goal ++ b"))(check-sat)"

# Transitivity: the first assignment has `a = b`, `b = c` and `a != c`;
# equality rules it out, and the second search refutes.
check solved (euf b"(assert (= a b))(assert (= b c))" b"(= a c)") 10000 == Proved
# Congruence, after a decision: either disjunct gives `f a = f c`.
check solved (euf b"(assert (or (= a b) (= a c)))(assert (= b c))" b"(= (f a) (f c))") 10000 == Proved
# A predicate true at `a` and false at `b`, with `a = b`.
check solved (euf b"(assert (= a b))(assert (p a))" b"(p b)") 10000 == Proved
# Satisfiable: `f a = f b` with `a != b`.
check solved (euf b"(assert (= (f a) (f b)))" b"(= a b)") 10000 == GaveUp Incomplete
# `=` between `Bool`s stays a connective: `(= (p a) (p b))` and `(p a)`
# give `(p b)` by the Boolean structure alone.
check solved (euf b"(assert (= (p a) (p b)))(assert (p a))" b"(p b)") 10000 == Proved
check learned (euf b"(assert (= (p a) (p b)))(assert (p a))" b"(p b)") 10000 == 0
# A gap of keeping it a connective: congruence over `Bool` arguments.
# `p = q` and `f p != f q` contradict, but `(= p q)` is not an equality
# the e-graph merges, so the search finds no conflict.
check solved b"(set-logic ALL)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(declare-const q Bool)(assert (= p q))(assert (not (= (f p) (f q))))(check-sat)" 10000
      == GaveUp Incomplete
# Two constructors in one class: not a conflict here (datatypes are
# their own theory). Two numerals are one for arithmetic (below).
check solved b"(set-logic ALL)(declare-datatypes ((C 0)) (((red) (blue))))(declare-const x C)(assert (= x red))(assert (= x blue))(assert (not false))(check-sat)" 10000
      == GaveUp Incomplete
# Explanations spend work: `c1 = g c0 c0`, `c2 = g c1 c1`, ..., the same for
# `d`, with `c0 = d0`, and the goal `c5 = d5`. Each pair is explained once,
# so the refutation grows with the depth, not twice at each level; with one
# unit less than it used, the same query runs out.
let DOUBLED = b"(set-logic ALL)(declare-sort U 0)(declare-fun g (U U) U)(declare-const c0 U)(declare-const d0 U)(declare-const c1 U)(declare-const d1 U)(declare-const c2 U)(declare-const d2 U)(declare-const c3 U)(declare-const d3 U)(declare-const c4 U)(declare-const d4 U)(declare-const c5 U)(declare-const d5 U)(assert (= c0 d0))(assert (= c1 (g c0 c0)))(assert (= d1 (g d0 d0)))(assert (= c2 (g c1 c1)))(assert (= d2 (g d1 d1)))(assert (= c3 (g c2 c2)))(assert (= d3 (g d2 d2)))(assert (= c4 (g c3 c3)))(assert (= d4 (g d3 d3)))(assert (= c5 (g c4 c4)))(assert (= d5 (g d4 d4)))(assert (not (= c5 d5)))(check-sat)"

fn worked src work -> n : src~Bytes, work~Nat, n~Nat
    (solve.solve (solve.prepare (context src)) (goal src) (Limits work)).work

check solved DOUBLED 100000 == Proved
check solved DOUBLED (worked DOUBLED 100000 - 1) == GaveUp OutOfWork
# The rounds spend work: the transitivity case runs out with too little.
check solved (euf b"(assert (= a b))(assert (= b c))" b"(= a c)") 30 == GaveUp OutOfWork

# ── Arithmetic ───────────────────────────────────────────────────────────────

fn ints facts goal -> src : facts~Bytes, goal~Bytes, src~Bytes
    b"(set-logic ALL)(declare-const x Int)(declare-const y Int)(declare-fun f (Int) Int)" ++ facts ++ b"(assert (not "
        ++ goal ++ b"))(check-sat)"

# Comparisons alone: `x >= 0` and `x < 256` give `x < 2^32`.
check solved (ints b"(assert (>= x 0))(assert (< x 256))" b"(< x 4294967296)") 10000 == Proved
# Two numerals in one class: `x = 1` and `x = 2`, by `EqLe` and `EqGe`.
check solved (ints b"(assert (= x 1))(assert (= x 2))" b"false") 10000 == Proved
# An equality assigned false: `Split` gives `x < y` or `y < x`, each
# refuted.
check solved (ints b"(assert (<= x y))(assert (<= y x))" b"(= x y)") 10000 == Proved
# An equality the e-graph gives: `x = y` makes `f x` and `f y` one class.
check solved (ints b"(assert (= x y))(assert (<= (f x) 0))" b"(< (f y) 1)") 10000 == Proved
# Without `x = y`, `f x` and `f y` are different terms to arithmetic.
check solved (ints b"(assert (<= (f x) 0))" b"(< (f y) 1)") 10000 == GaveUp Incomplete
# A rational solution, no integer one (`x` is 1/2): no integer reasoning
# beyond `<`.
check solved (ints b"(assert (<= (* 2 x) 1))" b"(< (* 2 x) 1)") 10000 == GaveUp Incomplete
# Satisfiable: `x = y`.
check solved (ints b"(assert (<= x y))" b"(< x y)") 10000 == GaveUp Incomplete

# Rows that grow (`lia_checks`' web): `x1 + ... + x4 > 20` against
# `0 <= xi <= 5`, among comparisons that tie each to its neighbours. With
# one unit less than it used, the same query runs out.
let WEB = b"(set-logic ALL)(declare-const x1 Int)(declare-const x2 Int)(declare-const x3 Int)(declare-const x4 Int)(declare-const x5 Int)(declare-const x6 Int)(assert (<= (+ x1 x2) 10))(assert (>= (+ x1 x3) 0))(assert (and (<= x1 5) (>= x1 0)))(assert (<= (+ x2 x3) 10))(assert (>= (+ x2 x4) 0))(assert (and (<= x2 5) (>= x2 0)))(assert (<= (+ x3 x4) 10))(assert (>= (+ x3 x5) 0))(assert (and (<= x3 5) (>= x3 0)))(assert (<= (+ x4 x5) 10))(assert (>= (+ x4 x6) 0))(assert (and (<= x4 5) (>= x4 0)))(assert (not (<= (+ (+ (+ x1 x2) x3) x4) 20)))(check-sat)"

check solved WEB 100000 == Proved
check solved WEB (worked WEB 100000 - 1) == GaveUp OutOfWork
