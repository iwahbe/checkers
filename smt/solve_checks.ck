# solve_checks.ck — `check`s of `smt.solve`'s search (`smt.cdcl`): goals
# whose refutation needs decisions and learned clauses, one that needs
# several, a satisfiable structure, and the work running out; and of the
# equality check around it (`smt.euf`): transitivity, congruence after a
# decision, a predicate, `=` between `Bool`s, and what equality alone
# doesn't refute; and of the datatype steps (`Distinct`, and the work of a
# class with many constructor applications). Every `ckc check` of this file
# runs them.

module solve_checks

import std.bytes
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
# Not a conflict here (arithmetic is its own theory): two numerals in one
# class. Two constructors in one class are, through `Distinct`.
check solved b"(set-logic ALL)(declare-const x Int)(assert (= x 1))(assert (= x 2))(assert (not false))(check-sat)" 10000
      == GaveUp Incomplete
check solved b"(set-logic ALL)(declare-datatypes ((C 0)) (((red) (blue))))(declare-const x C)(assert (= x red))(assert (= x blue))(assert (not false))(check-sat)" 10000
      == Proved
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

# ── Datatypes ────────────────────────────────────────────────────────────────

# `x` equal to `(cons a_i y)` for each `i` below `n`: one class with `n`
# applications of one constructor, and the goal `(= a_0 a_{n-1})`, which
# `Inject` gives.
fn one_class n -> src : n~Nat, src~Bytes
    let ns = upto 0 n
    let decls = bytes.concat (list.map (\i -> b"(declare-const a" ++ smtlib.numeral i ++ b" Int)") ns)
    let eqs = bytes.concat (list.map (\i -> b"(assert (= x (cons a" ++ smtlib.numeral i ++ b" y)))") ns)
    let last = smtlib.numeral (if n == 0 then 0 else n - 1)
    b"(set-logic ALL)(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))(declare-const x (L Int))(declare-const y (L Int))"
        ++ decls ++ eqs ++ b"(assert (not (= a0 a" ++ last ++ b")))(check-sat)"

fn upto i n -> r : i~Nat, n~Nat, i <= n, r~List Nat
    decreasing n - i
    if i < n then i :: upto (i + 1) n else []

# 200 applications of one constructor in one class: 199 `Inject`s, made
# again each round and told from new ones by their hash (`fresh_of`), in 3
# rounds whatever the size. The work grows with the square of the size, as
# the search's does for as many clauses of two literals with no datatype
# at all: 6206, 19866, 69828, 259454 and 998777 at 25, 50, 100, 200 and
# 400 (`check [worked (one_class 25) 10000000, …] == []` shows them). It is
# charged, so a smaller budget runs out rather than running on: with one
# unit less than it used, the same query runs out.
let ONE_CLASS = one_class 200

check solved ONE_CLASS 1000000 == Proved
check worked ONE_CLASS 1000000 == 259454
check solved ONE_CLASS 259453 == GaveUp OutOfWork

# Running out of work at any point is `OutOfWork`, never `Incomplete`: a
# selector of a datatype of two constructors, with no tester, at every
# budget below the one that proves it.
let SELECTOR = b"(set-logic ALL)(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))(declare-const x (L Int))(declare-const y (L Int))(declare-const a Int)(assert (= x (cons a y)))(assert (not (= (hd x) a)))(check-sat)"
let SELECTOR_WORK = worked SELECTOR 1000000

# The budgets from `lim` below `top` at which `src` is anything but out of
# work.
fn not_out src lim top -> r : src~Bytes, lim~Nat, top~Nat, lim <= top, r~List Nat
    decreasing top - lim
    if lim < top
        let rest = not_out src (lim + 1) top
        if solved src lim == GaveUp OutOfWork then rest else lim :: rest
    else
        []

check solved SELECTOR 1000000 == Proved
check not_out SELECTOR 0 SELECTOR_WORK == []
