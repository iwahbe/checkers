# lia_checks.ck — `check`s of `smt.lia`: conflicts it finds (and
# `cert.farkas` accepts), constraints with a rational solution, literals it
# leaves out, and work running out. Every `ckc check` of this file runs
# them.

module lia_checks

import std.list
import term (Term, App, Prim, Num, Fun, Le, Lt, Ge, Gt, Add, Mul, Neg)
import cert (Lit)
import lia (Conflict, Feasible, NoWork, Numbered)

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

# The literals and coefficients of the conflict found, if one is.
fn conflict_of ls -> r : ls~List Lit, r~Option (List Lit, List Nat)
    match found ls 10000
        Conflict picked ks -> Some (picked, ks)
        _                  -> None

# `x <= 0` and `x >= 1`.
let BOTH_SIDES = [yes (op Le X (int 0)), yes (op Ge X (int 1))]

check conflict_of BOTH_SIDES == Some (BOTH_SIDES, [1, 1])
# A cycle of `<`: `x < y`, `y < z`, `z < x`.
check conflicts [yes (op Lt X Y), yes (op Lt Y Z), yes (op Lt Z X)]
# False literals: not `x <= 0` and not `x >= 1`.
check conflicts [no (op Le X (int 0)), no (op Ge X (int 1))]
# Only the literals the conflict needs: `y >= 5` is left out.
check conflict_of [yes (op Le X (int 0)), yes (op Ge Y (int 5)), yes (op Ge X (int 1))]
      == Some ([yes (op Le X (int 0)), yes (op Ge X (int 1))], [1, 1])
# Coefficients other than 1: `x + x <= 1` and `x >= 1`.
check conflict_of [yes (op Le (op Add X X) (int 1)), yes (op Ge X (int 1))]
      == Some ([yes (op Le (op Add X X) (int 1)), yes (op Ge X (int 1))], [1, 2])
# Two variables: `x + y <= 1`, `x >= 1`, `y >= 1`.
check conflicts [yes (op Le (op Add X Y) (int 1)), yes (op Ge X (int 1)), yes (op Ge Y (int 1))]

# Satisfiable: `0 <= x <= 1`.
check found [yes (op Ge X (int 0)), yes (op Le X (int 1))] 10000 == Feasible
# A rational solution but no integer one: `2x <= 1` and `2x >= 1` (`x` is
# 1/2). No integer reasoning beyond `<`: `Feasible`.
check found [yes (op Le (op Mul (int 2) X) (int 1)), yes (op Ge (op Mul (int 2) X) (int 1))] 10000 == Feasible
# Literals that aren't comparisons are left out: `p` alone says nothing.
check found [yes (App (Fun 3) []), yes (op Ge X (int 0))] 10000 == Feasible
check found [] 10000 == Feasible

# Out of work: a cycle of `<` needs more than 3 units.
check found [yes (op Lt X Y), yes (op Lt Y Z), yes (op Lt Z X)] 3 == NoWork
# The search never spends more than it is given.
check (lia.refute [yes (op Lt X Y), yes (op Lt Y Z), yes (op Lt Z X)] 10000).left <= 10000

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

check found (web 8) 40 == NoWork
check found (web 8) 1000000 == Feasible

# Numbers longer than a word cost more. `x * k <= 1` and `x >= 1` for a
# coefficient `k`: each is a conflict, and the work left after it is the
# same within a word (2 and 2^63 - 1) and less beyond (2^63, 10^20), and
# for a negative coefficient as for a positive one (`-k x <= -1` and
# `x <= 0`).
fn scaled k -> ls : k~Term, ls~List Lit
    [yes (op Le (op Mul k X) (int 1)), yes (op Ge X (int 1))]

fn negated k -> ls : k~Term, ls~List Lit
    [yes (op Le (op Mul (App (Prim Neg) [k]) X) (App (Prim Neg) [int 1])), yes (op Le X (int 0))]

fn left_after ls -> n : ls~List Lit, n~Nat
    (lia.refute ls 100000).left

let SMALL = int 2
let WORD_LAST = int 9223372036854775807
let WORD_PAST = int 9223372036854775808
let LONG = int 100000000000000000000

check list.all (\k -> conflicts (scaled k) and conflicts (negated k)) [SMALL, WORD_LAST, WORD_PAST, LONG]
check left_after (scaled WORD_LAST) == left_after (scaled SMALL)
check left_after (scaled WORD_PAST) < left_after (scaled WORD_LAST)
check left_after (scaled LONG) < left_after (scaled SMALL)
check left_after (negated LONG) < left_after (negated SMALL)

# `refute_numbered` as `smt.solve` calls it: the constraints given with
# their terms numbered (`x` is 0). `x <= 0` and `x >= 1`.
let NUMBERED = [Numbered (yes (op Le X (int 0))) [(0, 1)] 0, Numbered (yes (op Ge X (int 1))) [(0, -1)] (-1)]

check (lia.refute_numbered NUMBERED 1 10000).found == Conflict [yes (op Le X (int 0)), yes (op Ge X (int 1))] [1, 1]
check (lia.refute_numbered NUMBERED 1 3).found == NoWork
