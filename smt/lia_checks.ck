# lia_checks.ck — `check`s of `smt.lia`: conflicts it finds (and
# `cert.farkas` accepts), constraints with a rational solution, literals it
# leaves out, and work running out. Every `ckc check` of this file runs
# them.

module lia_checks

import std.list
import term (Term, App, Prim, Num, Fun, Le, Lt, Ge, Gt, Add, Mul)
import cert (Lit)
import lia (Conflict, Feasible, NoWork)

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

# Numbers longer than a word cost more: the same conflict costs more with a
# coefficient of 67 bits than with one of 2.
check (lia.refute [yes (op Le (op Mul (int 100000000000000000000) X) (int 1)), yes (op Ge X (int 1))] 100000).left
      < (lia.refute [yes (op Le (op Mul (int 2) X) (int 1)), yes (op Ge X (int 1))] 100000).left
