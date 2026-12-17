# term_checks.ck — `check`s of `term.fits`, the statement a datatype's
# acceptance rests on: witnesses that are values of their sort fit it, and
# witnesses that aren't (a later or the same datatype's kept witness, a
# different datatype's, a wrong number of fields or arguments, a field of
# the wrong sort, a constructor that isn't there, a parameter out of range)
# don't. Every `ckc check` of this file runs them.

module term_checks

import smtlib (Query)
import term (Sort, Int, Bool, Arr, Data, Param, Sig, Context, App, Num, Lam, Var, Con, Sel, Fun)
import term (Witness, WTrue, WZero, WEmpty, WElement, WConst, WParam, WCon, WOf)

fn context src -> c : src~Bytes, c~Context
    match smtlib.parse src
        Ok q  -> q.context
        Err _ -> term.empty

# Datatypes `P` (0), `Box` (1) and `L` (2), each declared by its own command.
let P_DECL = b"(declare-datatypes ((P 0)) (((p (x Int) (y Bool)))))"
let BOX_DECL = b"(declare-datatypes ((Box 1)) ((par (A) ((box (unbox A))))))"
let L_DECL = b"(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))"
let DATA = b"(set-logic ALL)" ++ P_DECL ++ BOX_DECL ++ L_DECL ++ b"(assert (not false))(check-sat)"

let SIG = term.signature (context DATA)

fn fits first np w s -> r : first~Nat, np~Nat, w~Witness, s~Sort, r~Bool
    term.fits SIG first np w s

let P = Data 0 []
let L = Data 2 []

# The kept witnesses: `p 0 true`, `box A`, `nil`.
check len SIG.values == 3
fn kept e -> w : e~Nat, w~Option Witness
    if e < len SIG.values then Some SIG.values[e] else None

check kept 0 == Some (WCon 0 [WZero, WTrue])
check kept 1 == Some (WCon 0 [WParam 0])
check kept 2 == Some (WCon 0 [])

# ── Values of their sort fit ─────────────────────────────────────────────────

check fits 3 0 WTrue Bool
check fits 3 0 WZero Int
check fits 3 0 (WConst WZero) (Arr Int Int)
check fits 3 0 (WConst WZero) (Arr Bool Int)
check fits 3 0 (WCon 0 [WZero, WTrue]) P
check fits 3 0 (WCon 0 []) L
check fits 3 0 (WCon 1 [WZero, WCon 0 []]) L
check fits 3 0 (WCon 0 [WZero]) (Data 1 [Int])
check fits 3 1 (WCon 0 [WParam 0]) (Data 1 [Param 0])
check fits 3 0 (WCon 0 [WCon 0 [WZero, WTrue]]) (Data 1 [P])
check fits 3 0 (WOf 0 []) P
check fits 3 0 (WOf 1 [WZero]) (Data 1 [Int])
check fits 3 0 (WCon 1 [WZero, WOf 2 []]) L

# ── Witnesses that aren't values don't ───────────────────────────────────────

# Of another sort.
check not (fits 3 0 WTrue Int)
check not (fits 3 0 WZero Bool)
check not (fits 3 0 WEmpty Int)
check not (fits 3 0 WElement Int)
check not (fits 3 0 (WConst WTrue) (Arr Int Int))
check not (fits 3 0 (WCon 0 []) Int)

# A field of the wrong sort; the wrong number of fields.
check not (fits 3 0 (WCon 0 [WTrue, WTrue]) P)
check not (fits 3 0 (WCon 0 [WZero]) P)
check not (fits 3 0 (WCon 0 [WZero, WTrue, WTrue]) P)
check not (fits 3 0 (WCon 1 [WZero, WTrue]) L)
check not (fits 3 0 (WCon 0 [WTrue]) (Data 1 [Int]))

# A constructor that isn't there; a datatype that isn't there.
check not (fits 3 0 (WCon 1 [WZero, WTrue]) P)
check not (fits 3 0 (WCon 2 []) L)
check not (fits 3 0 (WCon 0 []) (Data 9 []))
check not (fits 3 0 (WOf 9 []) (Data 9 []))

# The wrong number of arguments to the datatype.
check not (fits 3 0 (WCon 0 [WZero]) (Data 1 []))
check not (fits 3 0 (WCon 0 [WZero, WTrue]) (Data 0 [Int]))
check not (fits 3 0 (WOf 1 []) (Data 1 [Int]))
check not (fits 3 0 (WOf 1 [WZero, WZero]) (Data 1 [Int]))

# A parameter out of range, or another parameter.
check not (fits 3 0 (WParam 0) (Param 0))
check not (fits 3 1 (WParam 1) (Param 1))
check fits 3 2 (WParam 1) (Param 1)
check not (fits 3 2 (WParam 0) (Param 1))
check not (fits 3 0 (WCon 0 [WParam 0]) (Data 1 [Param 0]))

# Another datatype's kept witness, the same one's (not yet accepted), a
# later one's, and an accepted one's at an argument of the wrong sort.
check not (fits 3 0 (WOf 0 []) L)
check not (fits 2 0 (WOf 2 []) L)
check not (fits 1 0 (WOf 2 []) L)
check not (fits 0 0 (WOf 0 []) P)
check not (fits 2 0 (WCon 1 [WZero, WOf 2 []]) L)
check not (fits 3 0 (WOf 1 [WTrue]) (Data 1 [Int]))

# ── What walking a term costs (`term.size`, `term.sort_cost`) ────────────────

# A numeral costs what an operation on it costs (`term.number_cost`): 10^99
# takes 329 bits, six words of 63, so 36.
check term.size (App (Num 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) []) == 36
# A `lambda`'s name and sort count: `(lambda ((v Int)) v)` as an array
# from `Int` to `Int` is the node, its name, its sort (3) and `v`.
check term.size (Lam b"v" (Arr Int Int) (Var 0)) == 1 + 1 + 3 + 1
# A constructor's sorts count: `(box nil)`, `box` of `Box L`, is the node,
# its sort argument `L` (1) and `nil` (1, with no sorts).
check term.size (App (Con 1 0 [Data 2 []]) [App (Con 2 0 []) []]) == 1 + 1 + 1

# Finding a sort costs more as the sorts grow: `(unbox y)` with `y` a `Box`
# of `Box`es four deep. `y`: a unit and its head (1). `unbox`: a unit, the
# argument's sort (5) compared, and the field's sort (1) instantiated with
# it (`1 * (1 + 5)`). With `z` a `Box Int`, the argument's sort is 2.
let DEEP = term.signature (context (b"(set-logic ALL)" ++ BOX_DECL ++ b"(declare-const y (Box (Box (Box (Box Int)))))(declare-const z (Box Int))(assert (not false))(check-sat)"))

check term.sort_cost DEEP [] (App (Sel 0 0 0) [App (Fun 0) []]) == 1 + 2 + (1 + 5 + 1 * (1 + 5))
check term.sort_cost DEEP [] (App (Sel 0 0 0) [App (Fun 1) []]) == 1 + 2 + (1 + 2 + 1 * (1 + 2))
