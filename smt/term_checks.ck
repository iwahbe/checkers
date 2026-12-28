# term_checks.ck — `check`s of `term.fits`, the statement a datatype's
# acceptance rests on: witnesses that are values of their sort fit it, and
# witnesses that aren't (a later or the same datatype's kept witness, a
# different datatype's, a wrong number of fields or arguments, a field of
# the wrong sort, a constructor that isn't there, a parameter out of range)
# don't. Every `ckc check` of this file runs them.

module term_checks

import smtlib (Query)
import smtlib
import term (Sort, Int, Bool, Arr, Data, Param, Sig, Context, App, Num, Lam, Var, Con, Sel, Fun)
import term (Witness, WTrue, WZero, WEmpty, WElement, WConst, WParam, WCon, WOf)
import term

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
lemma kept_witness_count
    ensures len SIG.values == 3
fn kept e -> w : e~Nat, w~Option Witness
    if e < len SIG.values then Some SIG.values[e] else None

lemma kept_p_witness
    ensures kept 0 == Some (WCon 0 [WZero, WTrue])
lemma kept_box_witness
    ensures kept 1 == Some (WCon 0 [WParam 0])
lemma kept_nil_witness
    ensures kept 2 == Some (WCon 0 [])

# ── Values of their sort fit ─────────────────────────────────────────────────

lemma fits_true_bool
    ensures fits 3 0 WTrue Bool
lemma fits_zero_int
    ensures fits 3 0 WZero Int
lemma fits_const_array
    ensures fits 3 0 (WConst WZero) (Arr Int Int)
lemma fits_const_array_bool_index
    ensures fits 3 0 (WConst WZero) (Arr Bool Int)
lemma fits_p_value
    ensures fits 3 0 (WCon 0 [WZero, WTrue]) P
lemma fits_nil
    ensures fits 3 0 (WCon 0 []) L
lemma fits_cons
    ensures fits 3 0 (WCon 1 [WZero, WCon 0 []]) L
lemma fits_box_int
    ensures fits 3 0 (WCon 0 [WZero]) (Data 1 [Int])
lemma fits_box_param
    ensures fits 3 1 (WCon 0 [WParam 0]) (Data 1 [Param 0])
lemma fits_box_of_p
    ensures fits 3 0 (WCon 0 [WCon 0 [WZero, WTrue]]) (Data 1 [P])
lemma fits_kept_p
    ensures fits 3 0 (WOf 0 []) P
lemma fits_kept_box
    ensures fits 3 0 (WOf 1 [WZero]) (Data 1 [Int])
lemma fits_cons_of_kept_nil
    ensures fits 3 0 (WCon 1 [WZero, WOf 2 []]) L

# ── Witnesses that aren't values don't ───────────────────────────────────────

# Of another sort.
lemma true_not_int
    ensures not (fits 3 0 WTrue Int)
lemma zero_not_bool
    ensures not (fits 3 0 WZero Bool)
lemma empty_not_int
    ensures not (fits 3 0 WEmpty Int)
lemma element_not_int
    ensures not (fits 3 0 WElement Int)
lemma const_true_not_int_array
    ensures not (fits 3 0 (WConst WTrue) (Arr Int Int))
lemma constructor_not_int
    ensures not (fits 3 0 (WCon 0 []) Int)

# A field of the wrong sort; the wrong number of fields.
lemma field_wrong_sort
    ensures not (fits 3 0 (WCon 0 [WTrue, WTrue]) P)
lemma too_few_fields
    ensures not (fits 3 0 (WCon 0 [WZero]) P)
lemma too_many_fields
    ensures not (fits 3 0 (WCon 0 [WZero, WTrue, WTrue]) P)
lemma cons_field_wrong_sort
    ensures not (fits 3 0 (WCon 1 [WZero, WTrue]) L)
lemma box_field_wrong_sort
    ensures not (fits 3 0 (WCon 0 [WTrue]) (Data 1 [Int]))

# A constructor that isn't there; a datatype that isn't there.
lemma missing_constructor_p
    ensures not (fits 3 0 (WCon 1 [WZero, WTrue]) P)
lemma missing_constructor_l
    ensures not (fits 3 0 (WCon 2 []) L)
lemma missing_datatype
    ensures not (fits 3 0 (WCon 0 []) (Data 9 []))
lemma missing_kept_datatype
    ensures not (fits 3 0 (WOf 9 []) (Data 9 []))

# The wrong number of arguments to the datatype.
lemma box_too_few_arguments
    ensures not (fits 3 0 (WCon 0 [WZero]) (Data 1 []))
lemma p_too_many_arguments
    ensures not (fits 3 0 (WCon 0 [WZero, WTrue]) (Data 0 [Int]))
lemma kept_box_too_few_arguments
    ensures not (fits 3 0 (WOf 1 []) (Data 1 [Int]))
lemma kept_box_too_many_arguments
    ensures not (fits 3 0 (WOf 1 [WZero, WZero]) (Data 1 [Int]))

# A parameter out of range, or another parameter.
lemma param_without_params
    ensures not (fits 3 0 (WParam 0) (Param 0))
lemma param_out_of_range
    ensures not (fits 3 1 (WParam 1) (Param 1))
lemma fits_param_in_range
    ensures fits 3 2 (WParam 1) (Param 1)
lemma other_param
    ensures not (fits 3 2 (WParam 0) (Param 1))
lemma box_param_out_of_range
    ensures not (fits 3 0 (WCon 0 [WParam 0]) (Data 1 [Param 0]))

# Another datatype's kept witness, the same one's (not yet accepted), a
# later one's, and an accepted one's at an argument of the wrong sort.
lemma other_datatype_kept
    ensures not (fits 3 0 (WOf 0 []) L)
lemma same_datatype_kept
    ensures not (fits 2 0 (WOf 2 []) L)
lemma later_datatype_kept
    ensures not (fits 1 0 (WOf 2 []) L)
lemma first_datatype_kept_unaccepted
    ensures not (fits 0 0 (WOf 0 []) P)
lemma same_datatype_kept_in_field
    ensures not (fits 2 0 (WCon 1 [WZero, WOf 2 []]) L)
lemma kept_box_wrong_argument_sort
    ensures not (fits 3 0 (WOf 1 [WTrue]) (Data 1 [Int]))

# ── What walking a term costs (`term.size`, `term.sort_cost`) ────────────────

# A numeral costs what an operation on it costs (`term.number_cost`): 10^99
# takes 329 bits, six words of 63, so 36.
lemma size_numeral_words
    ensures term.size (App (Num 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) []) == 36
# A `lambda`'s name and sort count: `(lambda ((v Int)) v)` as an array
# from `Int` to `Int` is the node, its name, its sort (3) and `v`.
lemma size_lambda_name_sort
    ensures term.size (Lam b"v" (Arr Int Int) (Var 0)) == 1 + 1 + 3 + 1
# A constructor's sorts count: `(box nil)`, `box` of `Box L`, is the node,
# its sort argument `L` (1) and `nil` (1, with no sorts).
lemma size_constructor_sorts
    ensures term.size (App (Con 1 0 [Data 2 []]) [App (Con 2 0 []) []]) == 1 + 1 + 1

# Finding a sort costs more as the sorts grow: `(unbox y)` with `y` a `Box`
# of `Box`es four deep. `y`: a unit and its head (1). `unbox`: a unit, the
# argument's sort (5) compared, and the field's sort (1) instantiated with
# it (`1 * (1 + 5)`). With `z` a `Box Int`, the argument's sort is 2.
let DEEP = term.signature (context (b"(set-logic ALL)" ++ BOX_DECL ++ b"(declare-const y (Box (Box (Box (Box Int)))))(declare-const z (Box Int))(assert (not false))(check-sat)"))

lemma sort_cost_deep_box
    ensures term.sort_cost DEEP [] (App (Sel 0 0 0) [App (Fun 0) []]) == 1 + 2 + (1 + 5 + 1 * (1 + 5))
lemma sort_cost_shallow_box
    ensures term.sort_cost DEEP [] (App (Sel 0 0 0) [App (Fun 1) []]) == 1 + 2 + (1 + 2 + 1 * (1 + 2))
