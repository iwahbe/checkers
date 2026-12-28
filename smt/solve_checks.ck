# solve_checks.ck — `check`s of `smt.solve`'s search (`smt.cdcl`): goals
# whose refutation needs decisions and learned clauses, one that needs
# several, a satisfiable structure, and the work running out; and of the
# equality check around it (`smt.euf`): transitivity, congruence after a
# decision, a predicate, `=` between `Bool`s, and what equality alone
# doesn't refute; of the datatype steps (`Distinct`, and the work of a
# class with many constructor applications); and of arithmetic beside
# them (`smt.lia`): comparisons, integer equalities true and false,
# equalities the e-graph gives, what it doesn't refute, and the work
# running out. Every `ckc check` of this file runs them.

module solve_checks

import std.bytes
import std.collection.list
import smtlib (Query)
import smtlib
import term (Term, Context, App, Boolean, Let, Var, Fun)
import term
import cert (Step, Linear, Cong, LenConcat, Inject)
import solve (Limits, Proved, GaveUp, Incomplete, OutOfWork, Valid, Quantified)
import solve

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

lemma two_vars_proved
    ensures solved TWO 1000 == Proved
lemma two_vars_learns_clause
    ensures learned TWO 1000 >= 1

# Every clause of three variables, the last as the goal: several learned
# clauses.
let THREE = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(assert (or p q (not r)))(assert (or p (not q) r))(assert (or p (not q) (not r)))(assert (or (not p) q r))(assert (or (not p) q (not r)))(assert (or (not p) (not q) r))(assert (not (and p q r)))(check-sat)"

lemma three_vars_proved
    ensures solved THREE 1000 == Proved
lemma three_vars_learns_clauses
    ensures learned THREE 1000 >= 2

# A satisfying assignment of the Boolean structure: `p` false, `q` true.
lemma satisfiable_structure_incomplete
    ensures solved b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(assert (not p))(check-sat)" 1000
            == GaveUp Incomplete

# Out of work before the search ends.
lemma three_vars_out_of_work
    ensures solved THREE 40 == GaveUp OutOfWork

# Refuted by unit propagation alone: no decision, nothing learned.
let UNIT = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (and p q))(assert (not q))(check-sat)"

lemma unit_proved
    ensures solved UNIT 1000 == Proved
lemma unit_learns_nothing
    ensures learned UNIT 1000 == 0

# ── Equality ─────────────────────────────────────────────────────────────────

let U = b"(set-logic ALL)(declare-sort U 0)(declare-fun f (U) U)(declare-fun p (U) Bool)(declare-const a U)(declare-const b U)(declare-const c U)"

fn euf facts goal -> src : facts~Bytes, goal~Bytes, src~Bytes
    U ++ facts ++ b"(assert (not " ++ goal ++ b"))(check-sat)"

# Transitivity: the first assignment has `a = b`, `b = c` and `a != c`;
# equality rules it out, and the second search refutes.
lemma euf_transitivity
    ensures solved (euf b"(assert (= a b))(assert (= b c))" b"(= a c)") 10000 == Proved
# Congruence, after a decision: either disjunct gives `f a = f c`.
lemma euf_congruence_after_decision
    ensures solved (euf b"(assert (or (= a b) (= a c)))(assert (= b c))" b"(= (f a) (f c))") 10000 == Proved
# A predicate true at `a` and false at `b`, with `a = b`.
lemma euf_predicate_conflict
    ensures solved (euf b"(assert (= a b))(assert (p a))" b"(p b)") 10000 == Proved
# Two `select` atoms in one class, one true and one false.
lemma euf_select_atoms_one_class
    ensures solved b"(set-logic ALL)(declare-const a (Array Int Bool))(declare-const i Int)(declare-const j Int)(assert (= i j))(assert (select a i))(assert (not (select a j)))(check-sat)" 10000
            == Proved
# Satisfiable: `f a = f b` with `a != b`.
lemma euf_satisfiable_incomplete
    ensures solved (euf b"(assert (= (f a) (f b)))" b"(= a b)") 10000 == GaveUp Incomplete
# `=` between `Bool`s stays a connective: `(= (p a) (p b))` and `(p a)`
# give `(p b)` by the Boolean structure alone.
lemma bool_equality_connective
    ensures solved (euf b"(assert (= (p a) (p b)))(assert (p a))" b"(p b)") 10000 == Proved

# The rounds the search took.
fn rounds_in src work -> n : src~Bytes, work~Nat, n~Nat
    (solve.solve (solve.prepare (context src)) (goal src) (Limits work)).rounds

# An equality true in one round and false in the next: the first round's
# assignment makes `a = b` (or `a = c`) true, equality rules it out, and
# the next round's has it false. The e-graph each round starts from has
# none of the round before's merges.
let FLIPS = euf b"(assert (or (= a b) (= a c)))(assert (not (= (f a) (f b))))" b"(= (f a) (f c))"
lemma flips_proved_in_three_rounds
    ensures solved FLIPS 10000 == Proved and rounds_in FLIPS 10000 == 3
lemma bool_equality_learns_nothing
    ensures learned (euf b"(assert (= (p a) (p b)))(assert (p a))" b"(p b)") 10000 == 0
# Congruence over a `Bool` argument: `p = q` and `f p != f q`
# contradict, as the e-graph is given `(= p q)`. Not an atom's value:
# where `p` holds, `f p` isn't `f true`.
lemma congruence_over_bool_argument
    ensures solved b"(set-logic ALL)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(declare-const q Bool)(assert (= p q))(assert (not (= (f p) (f q))))(check-sat)" 10000
            == Proved
lemma atom_value_not_congruence
    ensures solved b"(set-logic ALL)(declare-fun f (Bool) Int)(declare-const p Bool)(assert p)(assert (not (= (f p) (f true))))(check-sat)" 10000
            == GaveUp Incomplete
# Two constructors in one class are a conflict, through `Distinct`. Two
# numerals are one for arithmetic (below).
lemma two_constructors_distinct
    ensures solved b"(set-logic ALL)(declare-datatypes ((C 0)) (((red) (blue))))(declare-const x C)(assert (= x red))(assert (= x blue))(assert (not false))(check-sat)" 10000
            == Proved
# Explanations spend work: `c1 = g c0 c0`, `c2 = g c1 c1`, ..., the same for
# `d`, with `c0 = d0`, and the goal `c5 = d5`. Each pair is explained once,
# so the refutation grows with the depth, not twice at each level; with one
# unit less than it used, the same query runs out.
let DOUBLED = b"(set-logic ALL)(declare-sort U 0)(declare-fun g (U U) U)(declare-const c0 U)(declare-const d0 U)(declare-const c1 U)(declare-const d1 U)(declare-const c2 U)(declare-const d2 U)(declare-const c3 U)(declare-const d3 U)(declare-const c4 U)(declare-const d4 U)(declare-const c5 U)(declare-const d5 U)(assert (= c0 d0))(assert (= c1 (g c0 c0)))(assert (= d1 (g d0 d0)))(assert (= c2 (g c1 c1)))(assert (= d2 (g d1 d1)))(assert (= c3 (g c2 c2)))(assert (= d3 (g d2 d2)))(assert (= c4 (g c3 c3)))(assert (= d4 (g d3 d3)))(assert (= c5 (g c4 c4)))(assert (= d5 (g d4 d4)))(assert (not (= c5 d5)))(check-sat)"

fn worked src work -> n : src~Bytes, work~Nat, n~Nat
    (solve.solve (solve.prepare (context src)) (goal src) (Limits work)).work

lemma doubled_proved
    ensures solved DOUBLED 100000 == Proved
# A `forall` inside a formula in the goal, a fact or a definition's body:
# `Unknown Quantified`, whatever else would prove the goal.
let NESTED_ALL = b"(forall ((x Int)) (= x x))"
let ALL_IN_GOAL = b"(set-logic ALL)(declare-const q Bool)(assert q)(assert (not (or q " ++ NESTED_ALL ++ b")))(check-sat)"
let ALL_IN_FACT = b"(set-logic ALL)(declare-const q Bool)(assert q)(assert (or q " ++ NESTED_ALL ++ b"))(assert (not q))(check-sat)"
let ALL_IN_DEF = b"(set-logic ALL)(declare-const q Bool)(define-fun d () Bool " ++ NESTED_ALL ++ b")(assert q)(assert (not q))(check-sat)"
lemma forall_in_goal_quantified
    ensures solved ALL_IN_GOAL 100000 == GaveUp Quantified
lemma forall_in_fact_quantified
    ensures solved ALL_IN_FACT 100000 == GaveUp Quantified
lemma forall_in_definition_quantified
    ensures solved ALL_IN_DEF 100000 == GaveUp Quantified
lemma doubled_out_of_work_one_less
    ensures solved DOUBLED (worked DOUBLED 100000 - 1) == GaveUp OutOfWork
# The rounds spend work: the transitivity case runs out with too little.
lemma transitivity_out_of_work
    ensures solved (euf b"(assert (= a b))(assert (= b c))" b"(= a c)") 30 == GaveUp OutOfWork

# ── Arithmetic ───────────────────────────────────────────────────────────────

fn ints facts goal -> src : facts~Bytes, goal~Bytes, src~Bytes
    b"(set-logic ALL)(declare-const x Int)(declare-const y Int)(declare-const z Int)(declare-fun f (Int) Int)" ++ facts
        ++ b"(assert (not " ++ goal ++ b"))(check-sat)"

# How many `Linear` steps the refutation found has (0 if none is found).
fn linear_steps src work -> n : src~Bytes, work~Nat, n~Nat
    match (solve.solve (solve.prepare (context src)) (goal src) (Limits work)).answer
        Valid r -> linears r.steps
        _       -> 0

fn linears steps -> n : steps~List Step, n~Nat
    match steps
        []        -> 0
        s :: rest ->
            match s
                Linear _ _ -> 1 + linears rest
                _          -> linears rest

# Comparisons alone: `x >= 0` and `x < 256` give `x < 2^32`.
lemma comparisons_alone
    ensures solved (ints b"(assert (>= x 0))(assert (< x 256))" b"(< x 4294967296)") 10000 == Proved
# Two numerals in one class: `x = 1` and `x = 2`, by `EqLe` and `EqGe`.
lemma two_numerals_one_class
    ensures solved (ints b"(assert (= x 1))(assert (= x 2))" b"false") 10000 == Proved
# An equality assigned false: `Split` gives `x < y` or `y < x`, each
# refuted.
lemma equality_false_split
    ensures solved (ints b"(assert (<= x y))(assert (<= y x))" b"(= x y)") 10000 == Proved
# An equality the e-graph gives: `x = y` makes `f x` and `f y` one class.
lemma egraph_equality_proved
    ensures solved (ints b"(assert (= x y))(assert (<= (f x) 0))" b"(< (f y) 1)") 10000 == Proved
lemma egraph_equality_one_linear
    ensures linear_steps (ints b"(assert (= x y))(assert (<= (f x) 0))" b"(< (f y) 1)") 10000 == 1
# A class of three: `f x`, `f y` and `f z`, with `x = y = z`.
lemma class_of_three
    ensures solved (ints b"(assert (= x y))(assert (= y z))(assert (<= (f x) 0))(assert (<= (f y) 5))" b"(< (f z) 1)") 10000
            == Proved
# A conflict with a literal and its negation: `x = y`, `f x` the first
# of its class (by `f x <= 5`), and not `f x <= f y`; arithmetic is given
# `f x <= f y` by the class. The explanation and `EqLe` rule it out alone:
# no `Linear` (its clause would hold anyway). Without `f x <= 5`, `f y` is
# the first, arithmetic is given `f y >= f x`, another atom, and the
# `Linear` step is needed.
let TAUTOLOGY = ints b"(assert (= x y))(assert (<= (f x) 5))" b"(<= (f x) (f y))"

lemma tautology_proved
    ensures solved TAUTOLOGY 10000 == Proved
lemma tautology_no_linear
    ensures linear_steps TAUTOLOGY 10000 == 0
lemma literal_negation_needs_linear
    ensures linear_steps (ints b"(assert (= x y))" b"(<= (f x) (f y))") 10000 == 1
# An equality between opaque terms assigned false: `Split`.
lemma opaque_equality_split
    ensures solved (ints b"(assert (<= (f x) (f y)))(assert (<= (f y) (f x)))" b"(= (f x) (f y))") 10000 == Proved
# An equality arithmetic implies, given to the e-graph: `IMPLIED`, below.
# Of a product of two terms, the steps before giving up give that it
# isn't negative or isn't positive, by its factors' signs, and that it is
# at least a factor where the other is at least 1 (a square isn't
# negative: `x` is at least 0 or at most 0), but not its strict sign nor
# its value. A `div` by a term is an opaque term; of `mod` by a term,
# the steps give its bounds where the divisor isn't 0, and by a nonzero
# numeral its range and the quotient's equation.
lemma square_not_negative
    ensures solved (ints b"" b"(>= (* x x) 0)") 10000 == Proved
lemma product_sign_nonpositive
    ensures solved (ints b"(assert (<= x 0))(assert (>= y 0))" b"(<= (* x y) 0)") 10000 == Proved
lemma product_at_least_factor
    ensures solved (ints b"(assert (>= x 2))(assert (>= y 0))" b"(>= (* x y) y)") 10000 == Proved
lemma product_factor_below_one_incomplete
    ensures solved (ints b"(assert (>= x 1))(assert (>= y (- 1)))" b"(>= (* x y) y)") 10000 == GaveUp Incomplete
lemma product_strict_sign_incomplete
    ensures solved (ints b"(assert (< x 0))(assert (< y 0))" b"(> (* x y) 0)") 10000 == GaveUp Incomplete
lemma product_value_incomplete
    ensures solved (ints b"(assert (= x 2))(assert (= y 3))" b"(= (* x y) 6)") 10000 == GaveUp Incomplete
# Two products make twelve steps: this gives up, `Incomplete`, after
# 32738 units of work.
lemma product_commutes_incomplete
    ensures solved (ints b"" b"(= (* x y) (* y x))") 100000 == GaveUp Incomplete
lemma mod_by_term_unbounded_incomplete
    ensures solved (ints b"" b"(< (mod x y) 2)") 10000 == GaveUp Incomplete
lemma mod_below_positive_divisor
    ensures solved (ints b"(assert (> y 0))" b"(<= (mod x y) (- y 1))") 10000 == Proved
lemma mod_nonnegative_nonzero_divisor
    ensures solved (ints b"(assert (not (= y 0)))" b"(>= (mod x y) 0)") 10000 == Proved
lemma mod_negative_divisor_incomplete
    ensures solved (ints b"(assert (< y 0))" b"(< (mod x y) y)") 10000 == GaveUp Incomplete
# The product `(* y (div x y))` adds its steps to `mod`'s: this gives up,
# `Incomplete`, after 11663 units of work.
lemma div_mod_equation_incomplete
    ensures solved (ints b"(assert (> y 0))" b"(= x (+ (* y (div x y)) (mod x y)))") 100000 == GaveUp Incomplete
lemma div_by_one
    ensures solved (ints b"" b"(= (div x 1) x)") 10000 == Proved
lemma mod_by_two_range
    ensures solved (ints b"" b"(< (mod x 2) 2)") 10000 == Proved
lemma mod_by_minus_two_range
    ensures solved (ints b"" b"(< (mod x (- 2)) 2)") 10000 == Proved
lemma mod_by_two_value_incomplete
    ensures solved (ints b"" b"(< (mod x 2) 1)") 10000 == GaveUp Incomplete
# By 0, written `0` or `(- 0)`, no step is made (a step by 0 has no
# clause, which would be `Unsupported`): `div` and `mod` stay opaque.
lemma mod_by_zero_opaque
    ensures solved (ints b"" b"(< (mod x 0) 2)") 10000 == GaveUp Incomplete
lemma div_by_zero_opaque
    ensures solved (ints b"" b"(= (div x 0) 0)") 10000 == GaveUp Incomplete
lemma mod_by_minus_zero_opaque
    ensures solved (ints b"" b"(< (mod x (- 0)) 2)") 10000 == GaveUp Incomplete

# Running out of work at any point, inside the division steps' walk and
# their `fresh_of` among them, is `OutOfWork`: a remainder by 2 is 0 or 1
# (`div_mod_parity`), proved in rounds after the steps are made.
let PARITY = ints b"" b"(or (= (mod x 2) 0) (= (mod x 2) 1))"

lemma parity_proved
    ensures solved PARITY 100000 == Proved
lemma parity_out_of_work_below
    ensures not_out PARITY 0 (worked PARITY 100000) == []
lemma parity_work
    ensures worked PARITY 100000 == 3914
# `+` of three arguments, taken apart as two are: `x + y + z = 3`, `x = 1`
# and `y = 1` give `z = 1`.
let ADD_THREE = ints b"(assert (= (+ x y z) 3))(assert (= x 1))(assert (= y 1))" b"(= z 1)"

lemma add_three_proved
    ensures solved ADD_THREE 100000 == Proved
lemma add_three_linear
    ensures linear_steps ADD_THREE 100000 > 0
# Without `x = y`, `f x` and `f y` are different terms to arithmetic.
lemma different_opaque_terms
    ensures solved (ints b"(assert (<= (f x) 0))" b"(< (f y) 1)") 10000 == GaveUp Incomplete
# A rational solution, no integer one (`x` is 1/2): no integer reasoning
# beyond `<`.
lemma rational_solution_incomplete
    ensures solved (ints b"(assert (<= (* 2 x) 1))" b"(< (* 2 x) 1)") 10000 == GaveUp Incomplete
# Satisfiable: `x = y`.
lemma lia_satisfiable_incomplete
    ensures solved (ints b"(assert (<= x y))" b"(< x y)") 10000 == GaveUp Incomplete

# Rows that grow (`lia_checks`' web): `x1 + ... + x4 > 20` against
# `0 <= xi <= 5`, among comparisons that tie each to its neighbours. With
# one unit less than it used, the same query runs out.
let WEB = b"(set-logic ALL)(declare-const x1 Int)(declare-const x2 Int)(declare-const x3 Int)(declare-const x4 Int)(declare-const x5 Int)(declare-const x6 Int)(assert (<= (+ x1 x2) 10))(assert (>= (+ x1 x3) 0))(assert (and (<= x1 5) (>= x1 0)))(assert (<= (+ x2 x3) 10))(assert (>= (+ x2 x4) 0))(assert (and (<= x2 5) (>= x2 0)))(assert (<= (+ x3 x4) 10))(assert (>= (+ x3 x5) 0))(assert (and (<= x3 5) (>= x3 0)))(assert (<= (+ x4 x5) 10))(assert (>= (+ x4 x6) 0))(assert (and (<= x4 5) (>= x4 0)))(assert (not (<= (+ (+ (+ x1 x2) x3) x4) 20)))(check-sat)"

lemma web_proved
    ensures solved WEB 100000 == Proved
lemma web_out_of_work_one_less
    ensures solved WEB (worked WEB 100000 - 1) == GaveUp OutOfWork

# The work grows with the depth of an opaque term: `x <= 0`-like bounds on
# `f` applied 4 and 16 times, each proved, the deeper at more work (adding
# it to the e-graph walks it, `term.size`).
fn nested n -> b : n~Nat, b~Bytes
    decreasing n
    if n == 0 then b"x" else b"(f " ++ nested (n - 1) ++ b")"

fn bounded n -> src : n~Nat, src~Bytes
    ints (b"(assert (<= " ++ nested n ++ b" 0))") (b"(< " ++ nested n ++ b" 1)")

lemma bounded_depths_proved
    ensures solved (bounded 4) 100000 == Proved and solved (bounded 16) 100000 == Proved
lemma work_grows_with_depth
    ensures worked (bounded 4) 100000 < worked (bounded 16) 100000

# A `let`'s size counts what is under it: `(let ((a (g c))) a)` is the
# `let`, its name, `(g c)` and `a`.
lemma let_size
    ensures term.size (Let [(b"a", App (Fun 0) [App (Fun 1) []])] (Var 0)) == 1 + 1 + 2 + 1

# Running out of work at any point of arithmetic (reading the atoms,
# `lia`, an explanation, `Split`s) is `OutOfWork`, never `Incomplete`: at
# every budget below the one each needs, a conflict through the e-graph,
# an equality assigned false, and a satisfiable query.
let EXCHANGE = ints b"(assert (= x y))(assert (<= (f x) 0))" b"(< (f y) 1)"
let SPLIT = ints b"(assert (<= x y))(assert (<= y x))" b"(= x y)"
let FEASIBLE = ints b"(assert (<= x y))(assert (= (f x) z))" b"(< x y)"

lemma exchange_proved
    ensures solved EXCHANGE 100000 == Proved
lemma exchange_out_of_work_below
    ensures not_out EXCHANGE 0 (worked EXCHANGE 100000) == []
lemma split_proved
    ensures solved SPLIT 100000 == Proved
lemma split_out_of_work_below
    ensures not_out SPLIT 0 (worked SPLIT 100000) == []
lemma feasible_incomplete
    ensures solved FEASIBLE 100000 == GaveUp Incomplete
lemma feasible_out_of_work_below
    ensures not_out FEASIBLE 0 (worked FEASIBLE 100000) == []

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
# at all: 11269, 29905, 91149, 299777 and 1079619 at 25, 50, 100, 200 and
# 400 (`check [worked (one_class 25) 10000000, …] == []` shows them). It is
# charged, so a smaller budget runs out rather than running on: with one
# unit less than it used, the same query runs out.
let ONE_CLASS = one_class 200

lemma one_class_proved
    ensures solved ONE_CLASS 1000000 == Proved
lemma one_class_work
    ensures worked ONE_CLASS 1000000 == 299777
lemma one_class_out_of_work_one_less
    ensures solved ONE_CLASS 299776 == GaveUp OutOfWork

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

lemma selector_proved
    ensures solved SELECTOR 1000000 == Proved
lemma selector_out_of_work_below
    ensures not_out SELECTOR 0 SELECTOR_WORK == []

# ── What each charge costs, end to end ───────────────────────────────────────
# The work `solve` reports on queries chosen so that the charge named takes
# part: each is pinned, so taking the charge out changes it.

# `f` applied 16 times, in a comparison: adding it to the e-graph walks it
# (`adding_cost`, its size).
lemma bounded_sixteen_work
    ensures worked (bounded 16) 100000 == 876

# `(f (let ((a x)) a))`-like terms: `let`s are leaves of the e-graph, each
# compared with every leaf there is (`adding_cost`).
fn let_leaf i -> b : i~Nat, b~Bytes
    b"(f (let ((a" ++ smtlib.numeral i ++ b" x)) a" ++ smtlib.numeral i ++ b"))"

fn summed_leaves n -> b : n~Nat, b~Bytes
    decreasing n
    if n <= 1 then let_leaf 1 else b"(+ " ++ let_leaf n ++ b" " ++ summed_leaves (n - 1) ++ b")"

let FIVE_LEAVES = ints (b"(assert (<= " ++ summed_leaves 5 ++ b" 0))") (b"(< " ++ summed_leaves 5 ++ b" 1)")

lemma five_leaves_proved
    ensures solved FIVE_LEAVES 100000 == Proved
lemma five_leaves_work
    ensures worked FIVE_LEAVES 100000 == 2768

# An equality assigned false between a `let` leaf's application and `y`:
# `Split` looks its terms up (`lookup_cost`), and per term the classes
# before it (`by_class`).
let SPLIT_LEAF = ints (b"(assert (<= " ++ let_leaf 1 ++ b" y))(assert (<= y " ++ let_leaf 1 ++ b"))") (b"(= " ++ let_leaf 1 ++ b" y)")

lemma split_leaf_proved
    ensures solved SPLIT_LEAF 100000 == Proved
lemma split_leaf_work
    ensures worked SPLIT_LEAF 100000 == 1868

# A datatype of six constructors: `Shape x 0`, triggered by its tester,
# counts them (`step_cost`).
let SIX = b"(set-logic ALL)(declare-datatypes ((C 0)) (((c0 (v Int)) (c1) (c2) (c3) (c4) (c5))))(declare-const x C)(assert (is-c0 x))(assert (not (= x (c0 (v x)))))(check-sat)"

lemma six_constructors_proved
    ensures solved SIX 100000 == Proved
lemma six_constructors_work
    ensures worked SIX 100000 == 162

# The same with a `let` as the subject: looking it up for `Shape`
# compares it with every leaf (`lookup_cost`).
let SIX_LEAF = b"(set-logic ALL)(declare-datatypes ((C 0)) (((c0 (v Int)) (c1) (c2) (c3) (c4) (c5))))(declare-const x C)(assert (is-c0 (let ((b x)) b)))(assert (not (= (let ((b x)) b) (c0 (v (let ((b x)) b))))))(check-sat)"

lemma six_leaf_proved
    ensures solved SIX_LEAF 100000 == Proved
lemma six_leaf_work
    ensures worked SIX_LEAF 100000 == 241

# A field of sort `Bool`: the equality `SelCon` names is a connective, so
# its structure is added, its sort found first (`bool_structure`). Once it
# is merged, `p`, `(flag x)` and `(flag (mk p))` are one class, and each
# pair of them with different values is a conflict. The field `p` is
# expanded too (`bool_structure`), an atom, so it adds no clause: 12 units
# of `expand`'s walk.
let FLAG = b"(set-logic ALL)(declare-datatypes ((B 0)) (((mk (flag Bool)))))(declare-const x B)(declare-const p Bool)(assert (= x (mk p)))(assert (not (= (flag x) p)))(check-sat)"

lemma bool_field_proved
    ensures solved FLAG 100000 == Proved
lemma bool_field_work
    ensures worked FLAG 100000 == 1225

# A `Bool` element that is a connective or a constant: its structure is
# added too (`bool_structure` expands it), so the search splits on the
# element's parts and a constant holds. Without it, each is `Incomplete`.
let NTH_AND = b"(set-logic ALL)(declare-const u Bool)(declare-const v Bool)(assert (seq.nth (seq.unit (and u v)) 0))(assert (not u))(check-sat)"
let NTH_TRUE = b"(set-logic ALL)(assert (not (seq.nth (seq.unit true) 0)))(check-sat)"
let FLAG_AND = b"(set-logic ALL)(declare-datatypes ((B 0)) (((mk (flag Bool)))))(declare-const u Bool)(declare-const v Bool)(assert (flag (mk (and u v))))(assert (not u))(check-sat)"

lemma nth_connective_element_proved
    ensures solved NTH_AND 100000 == Proved
lemma nth_constant_element_proved
    ensures solved NTH_TRUE 100000 == Proved
lemma field_connective_element_proved
    ensures solved FLAG_AND 100000 == Proved

# More of the same: equal constructions whose fields are a connective and
# `p` (an `Inject` step, whose certificate has it); `true` and `false` as a
# field and `false` as a unit's element; a connective inside a connective,
# each of whose structures is added. A connective under a `let` is split
# too, but its parts are `let` terms, atoms that nothing ties to what
# they bind (`u`).
let DT_HEAD = b"(set-logic ALL)(declare-datatypes ((B 0)) (((mk (flag Bool)))))(declare-const u Bool)(declare-const v Bool)(declare-const w Bool)(declare-const p Bool)"
let FLAG_INJECT = DT_HEAD ++ b"(assert (= (mk (and u v)) (mk p)))(assert p)(assert (not u))(check-sat)"
let FLAG_TRUE = DT_HEAD ++ b"(assert (not (flag (mk true))))(check-sat)"
let FLAG_FALSE = DT_HEAD ++ b"(assert (not (not (flag (mk false)))))(check-sat)"
let NTH_FALSE = DT_HEAD ++ b"(assert (not (not (seq.nth (seq.unit false) 0))))(check-sat)"
let NTH_NESTED = DT_HEAD ++ b"(assert (seq.nth (seq.unit (and u (or v w))) 0))(assert (not v))(assert (not w))(check-sat)"
let NTH_LET = DT_HEAD ++ b"(assert (seq.nth (seq.unit (let ((a u)) (and a v))) 0))(assert (not u))(check-sat)"

fn is_inject s -> r : s~Step, r~Bool
    match s
        Inject _ _ _ -> True
        _            -> False

lemma field_inject_proved
    ensures solved FLAG_INJECT 100000 == Proved
lemma field_inject_uses_inject_step
    ensures first_where is_inject (steps_of FLAG_INJECT) 0 < len (steps_of FLAG_INJECT)
lemma field_true_proved
    ensures solved FLAG_TRUE 100000 == Proved
lemma field_false_proved
    ensures solved FLAG_FALSE 100000 == Proved
lemma nth_false_element_proved
    ensures solved NTH_FALSE 100000 == Proved
lemma nth_nested_connective_proved
    ensures solved NTH_NESTED 100000 == Proved
lemma nth_let_connective_incomplete
    ensures solved NTH_LET 100000 == GaveUp Incomplete

# Equalities between selections from terms of a deep sort: finding their
# sort (`term.sort_cost`: the selector's field instantiated) costs more as
# the sort grows.
fn boxes n -> b : n~Nat, b~Bytes
    decreasing n
    if n == 0 then b"Int" else b"(Box " ++ boxes (n - 1) ++ b")"

fn boxed n -> src : n~Nat, src~Bytes
    b"(set-logic ALL)(declare-datatypes ((Box 1)) ((par (A) ((box (unbox A))))))(declare-const p " ++ boxes n ++ b")(declare-const q "
        ++ boxes n ++ b")(declare-const r " ++ boxes n ++ b")(assert (= (unbox p) (unbox q)))(assert (= (unbox q) (unbox r)))(assert (not (= (unbox p) (unbox r))))(check-sat)"

lemma boxed_proved
    ensures solved (boxed 1) 100000 == Proved and solved (boxed 8) 100000 == Proved
lemma boxed_work_grows
    ensures worked (boxed 1) 100000 == 381 and worked (boxed 8) 100000 == 549

# A predicate true of one application and false of another whose arguments
# are equal: one class by congruence, their equality explained.
lemma predicate_congruence_work
    ensures worked (euf b"(assert (= a b))(assert (p (f (f (f (f a))))))" b"(p (f (f (f (f b)))))") 100000 == 945

# A long multiplier: `10^30 x <= 5` and `x >= 1`.
let LONG_MULTIPLIER = ints b"(assert (<= (* 1000000000000000000000000000000 x) 5))" b"(< x 1)"

lemma long_multiplier_proved
    ensures solved LONG_MULTIPLIER 100000 == Proved
lemma long_multiplier_work
    ensures worked LONG_MULTIPLIER 100000 == 492

# ── Small inputs stay cheap ──────────────────────────────────────────────────
# Each proved within a bound that the size of what is written gives: no
# charge grows with a power of its numbers' count or squares a number's
# cost.

# Eight factors 2 of `x`, and Horner's form seven deep: each a word, a few
# dozen nodes, two rounds (806 and 1202). Horner's form, pinned: 919 at
# 2c977867, 21 more for telling the input rows apart (`lia.distinct`,
# #1021), 62 more for #1026's scan of `seq.len` terms, 6 more for telling
# the literals new since the last arithmetic pass (#996), 186 more for
# charging `expand`'s walks of the sorts and its clauses (#1119), 8 more
# for the root literals (#1024): 4 for finding them (the atoms and the
# clauses, once) and 4 for counting them and the constraints, though the
# root pass then doesn't run, as the root literals are all of them.
fn times_two n -> b : n~Nat, b~Bytes
    decreasing n
    if n == 0 then b"x" else b"(* 2 " ++ times_two (n - 1) ++ b")"

fn horner n -> b : n~Nat, b~Bytes
    decreasing n
    if n == 0 then b"x" else b"(+ (* 10 " ++ horner (n - 1) ++ b") 7)"

fn below b -> src : b~Bytes, src~Bytes
    ints (b"(assert (<= " ++ b ++ b" 0))") (b"(< " ++ b ++ b" 1)")

lemma times_two_cheap
    ensures solved (below (times_two 8)) 1000000 == Proved and worked (below (times_two 8)) 1000000 < 1000
lemma horner_work
    ensures solved (below (horner 7)) 1000000 == Proved and worked (below (horner 7)) 1000000 == 1264

# A sum of 30 constants, bounded twice (10991): `cert.collect` compares each
# of the conflict's 60 terms with those collected before it, which is
# quadratic, and `cert.farkas` runs it twice, when arithmetic checks its
# conflict and when the step's clause is made (`lia.farkas_cost`, about
# 4000 each).
fn sum30 n -> b : n~Nat, b~Bytes
    decreasing n
    if n <= 1 then b"x1" else b"(+ x" ++ smtlib.numeral n ++ b" " ++ sum30 (n - 1) ++ b")"

let THIRTY = b"(set-logic ALL)" ++ bytes.concat (list.map (\i -> b"(declare-const x" ++ smtlib.numeral i ++ b" Int)") (upto 1 31))
             ++ b"(assert (<= " ++ sum30 30 ++ b" 0))(assert (not (< " ++ sum30 30 ++ b" 1)))(check-sat)"

lemma sum_of_thirty_cheap
    ensures solved THIRTY 1000000 == Proved and worked THIRTY 1000000 < 12000

# Five `let` leaves (2716), above; and a numeral of 100 digits, six words,
# so 36 an operation (3108). Of that, 91 is the input rows told apart
# (`lia.distinct`): two rows weighed by the numeral. The point stands: a
# row's numbers cost linearly in their words, not squared again.
let HUNDRED_DIGITS = b"1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
let LONG_BOUND = ints (b"(assert (<= x " ++ HUNDRED_DIGITS ++ b"))") (b"(< x (+ " ++ HUNDRED_DIGITS ++ b" 1))")

lemma five_leaves_cheap
    ensures worked FIVE_LEAVES 1000000 < 3000
lemma long_bound_work
    ensures solved LONG_BOUND 1000000 == Proved and worked LONG_BOUND 1000000 == 3116

# A chain of integer equalities (#998): `x0 >= 0`; for `k` in `1..d`,
# `y_k = 1` and `x_k = x_(k-1) + y_k`, with `x_k >= 0` and `y_k >= 0` if
# `bounded`; and the goal `x_d >= d`. Eliminating a link's term pairs the rows of two
# links; a row made twice is kept once (`lia.distinct`), so the rows, and
# the work, grow with the length, not exponentially. Every assertion is a
# one-literal clause, so these pin the root pass (`root_first`, #1024):
# it finds the conflict among the facts and the goal, and the full pass,
# with the class literals, never runs. With no root literals they would
# be 8899, 52140, 120882 and 109385, 657930, the full pass's: as before
# the root pass, plus finding the roots.
fn chain d bounded -> src : d~Nat, bounded~Bool, src~Bytes
    b"(set-logic ALL)(declare-const x0 Int)" ++ chain_decls 1 d ++ b"(assert (>= x0 0))" ++ chain_links 1 d bounded
        ++ b"(assert (not (>= x" ++ smtlib.numeral d ++ b" " ++ smtlib.numeral d ++ b")))(check-sat)"

fn chain_decls k d -> src : k~Nat, d~Nat, k <= d + 1, src~Bytes
    decreasing d + 1 - k
    if k <= d
        let n = smtlib.numeral k
        b"(declare-const x" ++ n ++ b" Int)(declare-const y" ++ n ++ b" Int)" ++ chain_decls (k + 1) d
    else
        b""

fn chain_links k d bounded -> src : k~Nat, d~Nat, k >= 1, k <= d + 1, bounded~Bool, src~Bytes
    decreasing d + 1 - k
    if k <= d
        let n = smtlib.numeral k
        let m = smtlib.numeral (k - 1)
        let nonneg = if bounded then b"(assert (>= x" ++ n ++ b" 0))(assert (>= y" ++ n ++ b" 0))" else b""
        nonneg ++ b"(assert (= y" ++ n ++ b" 1))(assert (= x" ++ n ++ b" (+ x" ++ m ++ b" y" ++ n ++ b")))" ++ chain_links (k + 1) d bounded
    else
        b""

lemma bounded_chain_work
    ensures [worked (chain 3 True) 1000000, worked (chain 7 True) 1000000, worked (chain 10 True) 1000000] == [4663, 14431, 24663]
lemma unbounded_chain_work
    ensures [worked (chain 10 False) 1000000, worked (chain 20 False) 1000000] == [20574, 65783]
lemma chains_proved
    ensures solved (chain 7 True) 1000000 == Proved and solved (chain 10 True) 1000000 == Proved and solved (chain 20 False) 1000000 == Proved

# ── Sequence lengths ─────────────────────────────────────────────────────────

# Running out of work at any point is `OutOfWork`, never `Incomplete`, at
# every budget below the one each needs: a length through a nested
# concatenation and an equality, and one the lengths allow.
let NESTED = b"(set-logic ALL)(declare-const s (Seq Int))(declare-const a (Seq Int))(declare-const b (Seq Int))(assert (= s (seq.++ (seq.++ a b) (seq.unit 1))))(assert (< (seq.len s) (+ (seq.len a) 1)))(assert (not false))(check-sat)"
let LONGER = b"(set-logic ALL)(declare-const a (Seq Int))(declare-const b (Seq Int))(assert (> (seq.len (seq.++ a b)) (seq.len a)))(assert (not false))(check-sat)"

lemma nested_concat_proved
    ensures solved NESTED 100000 == Proved
lemma nested_concat_out_of_work_below
    ensures not_out NESTED 0 (worked NESTED 100000) == []
lemma longer_incomplete
    ensures solved LONGER 100000 == GaveUp Incomplete
lemma longer_out_of_work_below
    ensures not_out LONGER 0 (worked LONGER 100000) == []

# Their work, pinned: dropping any charge of the length pass (those of
# the class lookups made before giving up among them), or the walk of
# the division steps made then, changes it. `LONGER`'s last round also
# looks for equalities arithmetic implies (`probed`), and finds no pair.
lemma nested_concat_work
    ensures worked NESTED 100000 == 8843
lemma longer_work
    ensures worked LONGER 100000 == 1959

# The element pass, at a `seq.nth` only inside a comparison (the length
# pass's walk finds it): `(seq.++ a b)`'s element `i`, inside `a`, is
# `a`'s, so it isn't less. Running out of work at any point is
# `OutOfWork`; its work pinned, the element pass's charges with the rest.
let NTH_BELOW = b"(set-logic ALL)(declare-const a (Seq Int))(declare-const b (Seq Int))(declare-const i Int)(assert (<= 0 i))(assert (< i (seq.len a)))(assert (< (seq.nth (seq.++ a b) i) (seq.nth a i)))(assert (not false))(check-sat)"

lemma nth_below_proved
    ensures solved NTH_BELOW 100000 == Proved
lemma nth_below_out_of_work_below
    ensures not_out NTH_BELOW 0 (worked NTH_BELOW 100000) == []
lemma nth_below_work
    ensures worked NTH_BELOW 100000 == 2094

# The equalities arithmetic implies, last in a round (`probed`): `x <= y`
# and `y <= x` make `x` and `y` equal, so `(f x)` and `(f y)` are. Running
# out of work at any point is `OutOfWork`; its work pinned, the probing's
# charges with the rest.
let IMPLIED = ints b"(assert (<= x y))(assert (<= y x))" b"(= (f x) (f y))"

lemma implied_proved
    ensures solved IMPLIED 100000 == Proved
lemma implied_out_of_work_below
    ensures not_out IMPLIED 0 (worked IMPLIED 100000) == []
lemma implied_work
    ensures worked IMPLIED 100000 == 1250

# The gate after a round equality ruled out (`seq_len_class_after_conflict`):
# the refutation's steps are in the order the rounds added them, and the
# congruence of `f`, that round's, comes before the gate's `LenConcat`.
let AFTER_CONFLICT = b"(set-logic ALL)(declare-fun f ((Seq Int)) Int)(declare-const s (Seq Int))(declare-const a (Seq Int))(declare-const b (Seq Int))(assert (= a b))(assert (= s (seq.++ a b)))(assert (or (< (seq.len s) (seq.len a)) (not (= (f a) (f b)))))(assert (not false))(check-sat)"

fn steps_of src -> r : src~Bytes, r~List Step
    match (solve.solve (solve.prepare (context src)) (goal src) (Limits 100000)).answer
        Valid refutation -> refutation.steps
        _                -> []

# Where the first step `p` holds is among `steps`, counted from `i`.
fn first_where p steps i -> r : p~(Step -> Bool), steps~List Step, i~Nat, r~Nat
    match steps
        []        -> i
        s :: rest -> if p s then i else first_where p rest (i + 1)

fn is_congruence_of_f s -> r : s~Step, r~Bool
    match s
        Cong (Fun 0) _ _ -> True
        _                -> False

fn is_concat_length s -> r : s~Step, r~Bool
    match s
        LenConcat _ -> True
        _           -> False

lemma after_conflict_proved
    ensures solved AFTER_CONFLICT 100000 == Proved
lemma congruence_before_concat_length
    ensures first_where is_congruence_of_f (steps_of AFTER_CONFLICT) 0 < first_where is_concat_length (steps_of AFTER_CONFLICT) 0
            and first_where is_concat_length (steps_of AFTER_CONFLICT) 0 < len (steps_of AFTER_CONFLICT)

# ── Root literals first (#1024) ──────────────────────────────────────────────
# `b = a - w` through the goal and `c = a - w - 1` through `c <= t`, which
# the search assigns false: eliminating `b` and `c` makes `-w >= 1` and the
# tighter `-w >= 2` of one direction, and `lia.distinct` keeps the second,
# so the full pass's only conflict goes through the search's literal. Its
# clause leaves the query open for a third round. The root literals alone
# (the facts and the goal) have the goal's conflict, and round 2 ends it.
let THROUGH_GOAL = b"(set-logic ALL)(declare-const w Int)(declare-const t Int)(declare-const a Int)(declare-const b Int)(declare-const c Int)(declare-const p Bool)(assert (>= w 0))(assert (>= t 0))(assert (<= a t))(assert (= b (- a w)))(assert (= c (- a (+ w 1))))(assert (or p (not (<= c t))))(assert (not (<= b t)))(check-sat)"

fn rounds_of src work -> n : src~Bytes, work~Nat, n~Nat
    (solve.solve (solve.prepare (context src)) (goal src) (Limits work)).rounds

lemma through_goal_two_rounds
    ensures solved THROUGH_GOAL 100000 == Proved and rounds_of THROUGH_GOAL 100000 == 2
lemma through_goal_work
    ensures worked THROUGH_GOAL 100000 == 2087
# A root conflict that is a literal and its negation (`contradictory`):
# the fact `not (x + 1 >= y)` and the `EqGe` of the fact `x + 1 = y`. The
# search must also pick `x + y < 0` or `x + y < -5`, neither a root, so
# the root literals are fewer than all and the root pass runs; it finds
# that conflict (a build where a root pass's conflict ends the round out
# of work answers this out of work). The conflict's steps are the `EqGe`
# alone, with no `Linear` step, and round 2 ends it. Without the root
# pass (`smt` d3424fcc) the full pass reaches the same refutation, in the
# same rounds and steps, for 1315 units: the work is what fails without it.
let ROOT_NEGATION = b"(set-logic ALL)(declare-const x Int)(declare-const y Int)(assert (>= x 0))(assert (>= y 0))(assert (or (< (+ x y) 0) (< (+ x y) (- 5))))(assert (= (+ x 1) y))(assert (not (>= (+ x 1) y)))(check-sat)"

lemma root_negation_two_rounds
    ensures solved ROOT_NEGATION 100000 == Proved and rounds_of ROOT_NEGATION 100000 == 2 and linear_steps ROOT_NEGATION 100000 == 0
lemma root_negation_work
    ensures worked ROOT_NEGATION 100000 == 938
