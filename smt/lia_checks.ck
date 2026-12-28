# lia_checks.ck — `check`s of `smt.lia`: conflicts it finds (and
# `cert.farkas` accepts), constraints with a rational solution, literals it
# leaves out, and work running out. Every `ckc check` of this file runs
# them.

module lia_checks

import std.collection.list
import term (Term, App, Prim, Num, Fun, Le, Lt, Ge, Gt, Add, Sub, Mul, Neg)
import term
import cert (Lit)
import lia (Conflict, Feasible, NoWork, Numbered)
import lia

let X = App (Fun 0) []
let Y = App (Fun 1) []
let Z = App (Fun 2) []

fn int n -> t : n~Nat, t~Term
    App (Num n) []

fn op o a b -> t : o~term.Op, a~Term, b~Term, t~Term
    App (Prim o) [a, b]

fn yes t -> l : t~Term, l~Lit
    Lit True t

fn no t -> l : t~Term, l~Lit
    Lit False t

fn found ls work -> r : ls~List Lit, work~Nat, r~lia.Found
    (lia.refute ls work).found

# Whether the search finds a conflict among `ls` (`cert.farkas` accepts it,
# which `Conflict` carries).
fn conflicts ls -> r : ls~List Lit, r~Bool
    match found ls 10000
        Conflict _ _ -> True
        _            -> False

# Every conflict the pass found: each one's literals and coefficients, in
# order.
fn conflicts_of ls work -> r : ls~List Lit, work~Nat, r~List (List Lit, List Nat)
    match found ls work
        Conflict first more -> list.map (\c -> (c.lits, c.ks)) (first :: more)
        _                   -> []

# The literals and coefficients of the conflict found, if one is.
fn conflict_of ls -> r : ls~List Lit, r~Option (List Lit, List Nat)
    match found ls 10000
        Conflict first _ -> Some (first.lits, first.ks)
        _                -> None

# `x <= 0` and `x >= 1`.
let BOTH_SIDES = [yes (op Le X (int 0)), yes (op Ge X (int 1))]

lemma refute_both_sides
    ensures conflict_of BOTH_SIDES == Some (BOTH_SIDES, [1, 1])
# A cycle of `<`: `x < y`, `y < z`, `z < x`.
lemma refute_cycle_of_less
    ensures conflicts [yes (op Lt X Y), yes (op Lt Y Z), yes (op Lt Z X)]
# False literals: not `x <= 0` and not `x >= 1`.
lemma refute_false_literals
    ensures conflicts [no (op Le X (int 0)), no (op Ge X (int 1))]
# Only the literals the conflict needs: `y >= 5` is left out.
lemma refute_leaves_out_unneeded
    ensures conflict_of [yes (op Le X (int 0)), yes (op Ge Y (int 5)), yes (op Ge X (int 1))]
            == Some ([yes (op Le X (int 0)), yes (op Ge X (int 1))], [1, 1])
# Coefficients other than 1: `x + x <= 1` and `x >= 1`.
lemma refute_coefficient_two
    ensures conflict_of [yes (op Le (op Add X X) (int 1)), yes (op Ge X (int 1))]
            == Some ([yes (op Le (op Add X X) (int 1)), yes (op Ge X (int 1))], [1, 2])
# Two variables: `x + y <= 1`, `x >= 1`, `y >= 1`.
lemma refute_two_variables
    ensures conflicts [yes (op Le (op Add X Y) (int 1)), yes (op Ge X (int 1)), yes (op Ge Y (int 1))]

# Satisfiable: `0 <= x <= 1`.
lemma found_feasible_interval
    ensures found [yes (op Ge X (int 0)), yes (op Le X (int 1))] 10000 == Feasible
# A rational solution but no integer one: `2x <= 1` and `2x >= 1` (`x` is
# 1/2). No integer reasoning beyond `<`: `Feasible`.
lemma found_rational_solution_feasible
    ensures found [yes (op Le (op Mul (int 2) X) (int 1)), yes (op Ge (op Mul (int 2) X) (int 1))] 10000 == Feasible
# Literals that aren't comparisons are left out: `p` alone says nothing.
lemma found_skips_non_comparison
    ensures found [yes (App (Fun 3) []), yes (op Ge X (int 0))] 10000 == Feasible
lemma found_empty_feasible
    ensures found [] 10000 == Feasible

# Out of work: a cycle of `<` needs more than 3 units.
lemma found_cycle_out_of_work
    ensures found [yes (op Lt X Y), yes (op Lt Y Z), yes (op Lt Z X)] 3 == NoWork
# The search never spends more than it is given.
lemma refute_spends_within_work
    ensures (lia.refute [yes (op Lt X Y), yes (op Lt Y Z), yes (op Lt Z X)] 10000).left <= 10000

# Rows that grow: `n` variables, each between two others by `<` in both
# directions and bounded on each side. Eliminating one multiplies the rows
# of its neighbours; with little work, the search stops.
fn var i -> t : i~Nat, t~Term
    App (Fun i) []

fn web n -> ls : n~Nat, ls~List Lit
    decreasing n
    if n == 0
        []
    else
        [yes (op Le (op Add (var n) (var (n + 1))) (int 10)), yes (op Ge (op Add (var n) (var (n + 2))) (int 0)),
         yes (op Le (var n) (int 5)), yes (op Ge (var n) (int 0))] ++ web (n - 1)

lemma web_out_of_work
    ensures found (web 8) 40 == NoWork
lemma web_feasible_with_work
    ensures found (web 8) 1000000 == Feasible

# Numbers longer than a word cost more. `x * k <= 1` and `x >= 1` for a
# coefficient `k`, and `-k x <= -1` and `x <= 0`: each run once, within
# 100000 units; each is a conflict with the multipliers `[1, k]`, and the
# work left after it is the same within 2^63 (2 and 2^63 - 1) and less
# beyond (2^63, 10^20), for the negative coefficient as for the positive.
fn scaled k -> ls : k~Nat, ls~List Lit
    [yes (op Le (op Mul (int k) X) (int 1)), yes (op Ge X (int 1))]

fn negated k -> ls : k~Nat, ls~List Lit
    [yes (op Le (op Mul (App (Prim Neg) [int k]) X) (App (Prim Neg) [int 1])), yes (op Le X (int 0))]

# The run's work left, if it found the conflict with the multipliers
# `[1, k]`.
fn left_if_found ls k -> r : ls~List Lit, k~Nat, r~Option Nat
    let run = lia.refute ls 100000
    match run.found
        Conflict first _ -> if first.lits == ls and first.ks == [1, k] then Some run.left else None
        _                -> None

let SMALL = 2
let WORD_LAST = 9223372036854775807
let WORD_PAST = 9223372036854775808
let LONG = 100000000000000000000

let POSITIVE = list.map (\k -> left_if_found (scaled k) k) [SMALL, WORD_LAST, WORD_PAST, LONG]
let NEGATIVE = list.map (\k -> left_if_found (negated k) k) [SMALL, WORD_LAST, WORD_PAST, LONG]

fn less a b -> r : a~Option Nat, b~Option Nat, r~Bool
    match (a, b)
        (Some x, Some y) -> x < y
        _                -> False

fn all_found xs -> r : xs~List (Option Nat), r~Bool
    list.all (\x -> x != None) xs

fn at xs i -> r : xs~List (Option Nat), i~Nat, r~Option Nat
    match term.element i xs
        Some x -> x
        None   -> None

lemma long_coefficients_found
    ensures all_found POSITIVE and all_found NEGATIVE
lemma word_coefficients_cost_same
    ensures at POSITIVE 1 == at POSITIVE 0 and at NEGATIVE 1 == at NEGATIVE 0
lemma past_word_costs_more
    ensures less (at POSITIVE 2) (at POSITIVE 1) and less (at NEGATIVE 2) (at NEGATIVE 1)
lemma long_costs_more_than_small
    ensures less (at POSITIVE 3) (at POSITIVE 0) and less (at NEGATIVE 3) (at NEGATIVE 0)

# `refute_numbered` as `smt.solve` calls it: the constraints given with
# their terms numbered (`x` is 0). `x <= 0` and `x >= 1`.
let NUMBERED = [Numbered (yes (op Le X (int 0))) [(0, 1)] 0, Numbered (yes (op Ge X (int 1))) [(0, -1)] (-1)]

lemma refute_numbered_conflict
    ensures match (lia.refute_numbered NUMBERED 1 10000).found
        Conflict first more -> first.lits == [yes (op Le X (int 0)), yes (op Ge X (int 1))] and first.ks == [1, 1] and more == []
        _                   -> False
lemma refute_numbered_out_of_work
    ensures (lia.refute_numbered NUMBERED 1 3).found == NoWork

# ── What walking a term costs ────────────────────────────────────────────────

# A product of `n` factors `k` of `x`: `(* k (* k … (* k x)))`.
fn product k n -> t : k~Nat, n~Nat, t~Term
    decreasing n
    if n == 0 then X else op Mul (int k) (product k (n - 1))

# Horner's form of depth `n`: `(+ (* 10 (+ (* 10 … x) 7)) 7)`.
fn horner n -> t : n~Nat, t~Term
    decreasing n
    if n == 0 then X else op Add (op Mul (int 10) (horner (n - 1))) (int 7)

# A product is as long as its factors together, in bits: eight factors 2
# (2 bits each) of `x` (none: its coefficient is 1) take 16 bits, one word.
# `walk` counts the nodes, 8 products, 8 numerals, `x`, the `0` and the
# comparison: 19 at a word's cost, 1. (Counting each factor as a word gave
# 8 words, 19 * 64.)
lemma walk_product_one_word
    ensures lia.walk (op Le (product 2 8) (int 0)) == 19
# Seven levels of Horner's form: 7 * 4 bits (each level multiplies by 10,
# 4 bits), one word; 29 nodes, the `0` and the comparison.
lemma walk_horner_one_word
    ensures lia.walk (op Le (horner 7) (int 0)) == 31
# A long product is long: four factors 2^62 (63 bits each) of `x` take 252
# bits, four words: its 9 nodes, the `0` and the comparison cost 16 each.
# (The longest factor's words alone gave 1.)
lemma walk_long_product_four_words
    ensures lia.walk (op Le (product 4611686018427387904 4) (int 0)) == 11 * 16

# Making the constraint appends at each `+` (`cert.sum_of`: `xs ++ ys`
# walks `xs`) and scales the right side of the comparison: a sum of 30
# terms nested to the right (each `+` appends one term) compared with `0`
# (its 30 terms appended): 61 nodes and 59 terms appended, at a word's
# cost.
fn sum_of n -> t : n~Nat, t~Term
    decreasing n
    if n <= 1 then var 1 else op Add (var n) (sum_of (n - 1))

lemma made_sum_appends
    ensures lia.made (op Le (sum_of 30) (int 0)) == 61 + 59
lemma walk_sum_nodes
    ensures lia.walk (op Le (sum_of 30) (int 0)) == 61

# One model for numbers (`term.number_cost`): a unit within 2^63, four for
# two words, and so on; no step but the words'.
lemma number_cost_word
    ensures term.number_cost 9223372036854775807 == 1
lemma number_cost_past_word
    ensures term.number_cost 9223372036854775808 == 4
lemma number_cost_two_words
    ensures term.number_cost LONG == 4
# `cert.farkas`'s check: `x <= 0` and `x >= 1` have a term each, which it
# multiplies and adds; with the multipliers `[1, 2^63]` the products take
# two words (4) rather than one.
lemma farkas_cost_two_word_multiplier
    ensures lia.farkas_cost BOTH_SIDES [1, WORD_PAST] == lia.farkas_cost BOTH_SIDES [1, 1] + 2 * 2 * (4 - 1)

# All of `refute`'s charges on one input, pinned: making the constraints
# (`made`), numbering their terms, making the rows (sorting each one's 30
# terms), the elimination with the rows it makes told apart
# (`distinct`), and `cert.farkas`'s check of the conflict.
lemma refute_charges_pinned
    ensures (lia.refute [yes (op Le (sum_of 30) (int 0)), yes (op Ge (sum_of 30) (int 1))] 1000000).left == 1000000 - 10693

# A product of two sums is a term `cert.sum_of` keeps whole, which
# `cert.collect` compares at its size: `S <= 0` and `S >= 1`, `S` four such
# products `(* A x_j)` with `A` a sum of 10 terms (19 nodes; a product of
# 21), have 8 terms of 21 nodes each, 8 * 21 in all (the sums of the
# terms' sizes, `s`), each operation a word's (`c`, 1). (Counting a
# product as one node, as an opaque term is, gave `s` 8.)
fn products n -> t : n~Nat, t~Term
    decreasing n
    if n <= 1 then op Mul (sum_of 10) (var 1) else op Add (op Mul (sum_of 10) (var n)) (products (n - 1))

let NONLINEAR = [yes (op Le (products 4) (int 0)), yes (op Ge (products 4) (int 1))]
lemma size_product_of_sum
    ensures term.size (op Mul (sum_of 10) (var 1)) == 21
lemma farkas_cost_nonlinear
    ensures lia.farkas_cost NONLINEAR [1, 1]
            == lia.made (op Le (products 4) (int 0)) + lia.made (op Ge (products 4) (int 1)) + 2 + 8 * (1 + 8 * 21 + 2 * 1)

# Every conflict of the pass that finds one (#998): `y <= 0`, `x - y <= 0`,
# `x <= 0` and `x >= 1`. Eliminating `y` makes `x <= 0` again (kept apart
# from the input's, which the round keeps from before); eliminating `x`
# then gives two rows `0 <= -1`, handed on in the order of the rows: the
# input's `x <= 0` with `x >= 1`, then the one made through `y`.
let TWO_WAYS = [yes (op Le Y (int 0)), yes (op Le (op Sub X Y) (int 0)), yes (op Le X (int 0)), yes (op Ge X (int 1))]
let FIRST_WAY = ([yes (op Le X (int 0)), yes (op Ge X (int 1))], [1, 1])
let SECOND_LITS = [yes (op Le Y (int 0)), yes (op Le (op Sub X Y) (int 0)), yes (op Ge X (int 1))]
let SECOND_WAY = (SECOND_LITS, [1, 1, 1])
lemma conflicts_two_ways
    ensures conflicts_of TWO_WAYS 10000 == [FIRST_WAY, SECOND_WAY]
# Each is charged as the first: picking its literals (the 4 given and its
# 3 multipliers walked) and `cert.farkas`'s check. Work running out among
# the others keeps those found so far.
let TWO_WAYS_WORK = 405
let SECOND_WORK = 4 + 3 + lia.farkas_cost SECOND_LITS [1, 1, 1]
lemma refute_two_ways_work
    ensures (lia.refute TWO_WAYS 10000).left == 10000 - TWO_WAYS_WORK
lemma conflicts_two_ways_exact_work
    ensures conflicts_of TWO_WAYS TWO_WAYS_WORK == [FIRST_WAY, SECOND_WAY]
lemma conflicts_two_ways_short_keeps_first
    ensures conflicts_of TWO_WAYS (TWO_WAYS_WORK - 1) == [FIRST_WAY]
lemma conflicts_two_ways_less_keeps_first
    ensures conflicts_of TWO_WAYS (TWO_WAYS_WORK - SECOND_WORK) == [FIRST_WAY]

# Input rows told apart (`distinct`, once): `x <= 0` and `2 x <= 0` are one
# direction, as tight, so the first stays and the pass has one conflict
# with `x >= 1`, citing it. Without telling them apart there would be two,
# one for each.
lemma distinct_keeps_first_as_tight
    ensures conflicts_of [yes (op Le X (int 0)), yes (op Le (op Mul (int 2) X) (int 0)), yes (op Ge X (int 1))] 10000
            == [([yes (op Le X (int 0)), yes (op Ge X (int 1))], [1, 1])]
lemma distinct_keeps_first_scaled
    ensures conflicts_of [yes (op Le (op Mul (int 2) X) (int 0)), yes (op Le X (int 0)), yes (op Ge X (int 1))] 10000
            == [([yes (op Le (op Mul (int 2) X) (int 0)), yes (op Ge X (int 1))], [1, 2])]
