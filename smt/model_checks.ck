# model_checks.ck — `check`s of `smt.model`, which `main model` and `main
# models` don't run: the meaning (`holds`, `fails`, `holds_all`, `holds_at`
# with the model's arrays per sort and the domain of an uninterpreted sort,
# `definition_axiom`, a `lambda` named by the model, functions of arrays);
# `refutes` with models no reader built; fuel; normal forms and their
# numbers; the `arrays_ok` laws at points; and terms that aren't the
# context's. Every `ckc check` of this file runs them.

module model_checks

import std.collection.list
import smtlib (Query)
import smtlib
import term (Sort, Int, Bool, Seq, Arr, Unin, Data, Param, Context, Term, Var, App, Prim, Con, Num, Boolean, And, Axiom, Def, Recursive, ConstArr, Select, Div, SeqNth, Sel)
import term
import model (Value, Truth, Integer, Sequence, Constructed, Element, ArrayElem, Model, Domain, UpTo, Countable, Unsized, Form)
import model (Unknown, NotGiven, LambdaNotGiven, OutOfFuel, NotTerminating, WrongSort, IllSorted)
import model
import models
import answer

# The query `src` reads to, or the empty one.
fn query src -> q : src~Bytes, q~Option Query
    match smtlib.parse src
        Ok x  -> Some x
        Err _ -> None

fn context src -> c : src~Bytes, c~Context
    match query src
        Some q -> q.context
        None   -> term.empty

fn facts src -> ts : src~Bytes, ts~List Term
    term.facts (context src)

# The goal of `src` (`false` if it doesn't read).
fn goal src -> t : src~Bytes, t~Term
    match query src
        Some q -> q.goal
        None   -> App (Boolean False) []

fn fact src k -> t : src~Bytes, k~Nat, t~Term
    match term.element k (facts src)
        Some x -> x
        None   -> App (Boolean False) []

fn axiom src k -> a : src~Bytes, k~Nat, a~Axiom
    match term.element k (term.axioms (context src))
        Some x -> x
        None   -> Axiom [] (App (Boolean False) []) [] 0

# A model: the functions `funs`, the arrays' `select` (every number is an
# array of every array sort), the domains `domain`, with `fuel`; it says
# nothing else.
fn model_with funs select domain fuel -> m : funs~(Nat -> List Value -> Option Value),
                                             select~(Sort -> Nat -> Value -> Option Value),
                                             domain~(Nat -> List Sort -> Domain), fuel~Nat, m~Model
    let b = model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) domain fuel
    Model b.funs select b.const b.store b.sum b.lambda (\_ _ -> True) b.differ b.div_zero b.mod_zero b.nth_out b.wrong_sel b.domain b.fuel

fn constant v -> f : v~Value, f~(Nat -> List Value -> Option Value)
    \_ _ -> Some v

let NO_ARRAYS = \_ _ _ -> None

# ── holds, fails, holds_all ──────────────────────────────────────────────────

let X = b"(set-logic ALL)(declare-const x Int)(assert (> x 0))(assert (< x 5))(assert (not false))(check-sat)"

fn with_x v -> m : v~Value, m~Model
    model_with (constant v) NO_ARRAYS (\_ _ -> Countable) 10

let NOTHING = model_with (\_ _ -> None) NO_ARRAYS (\_ _ -> Countable) 10

lemma holds_at_x_one
    ensures model.holds (context X) (with_x (Integer 1)) (fact X 0)
lemma fails_at_x_zero
    ensures model.fails (context X) (with_x (Integer 0)) (fact X 0)
lemma holds_all_at_x_one
    ensures model.holds_all (context X) (with_x (Integer 1)) (facts X)
lemma holds_all_not_at_x_seven
    ensures not (model.holds_all (context X) (with_x (Integer 7)) (facts X))
# The model doesn't give `x`: neither true nor false.
lemma neither_holds_nor_fails_not_given
    ensures not (model.holds (context X) NOTHING (fact X 0)) and not (model.fails (context X) NOTHING (fact X 0))
# A value of the wrong sort from the model is not taken.
lemma holds_not_wrong_sort_value
    ensures not (model.holds (context X) (with_x (Truth True)) (fact X 0))

# ── Integer operations: `int_meaning`, `neg_meaning`, `num_meaning` ─────────

# Where `(+ a b)` is 4 and `a` is 3, `b` is 1.
lemma add_known c m a b : c~Context, m~Model, a~Term, b~Term,
                          model.eval c m (App (Prim term.Add) [a, b]) == Ok (Integer 4),
                          model.eval c m a == Ok (Integer 3)
    ensures model.eval c m b == Ok (Integer 1)
    proof
        have model.int_meaning c m term.Add a b (Integer 4)

# Where `(< a b)` is true, `a`'s value is less than `b`'s.
lemma less_known c m a b : c~Context, m~Model, a~Term, b~Term,
                           model.eval c m (App (Prim term.Lt) [a, b]) == Ok (Truth True)
    ensures match (model.eval c m a, model.eval c m b)
        (Ok (Integer x), Ok (Integer y)) -> x < y
        _                                -> False
    proof
        have model.int_meaning c m term.Lt a b (Truth True)

# Where `(- a)` is 2, `a` is -2.
lemma neg_known c m a : c~Context, m~Model, a~Term, model.eval c m (App (Prim term.Neg) [a]) == Ok (Integer 2)
    ensures model.eval c m a == Ok (Integer (-2))
    proof
        have model.neg_meaning c m a (Integer 2)

# A numeral with a value is its number.
lemma num_known c m v : c~Context, m~Model, v~Value, model.eval c m (App (Num 7) []) == Ok v
    ensures v == Integer 7
    proof
        have model.num_meaning c m 7 v

# Their premises hold in a model: `x` is 3 there (`X` declares `x` first).
let X_IS_3 = with_x (Integer 3)

lemma eval_add_at_three
    ensures model.eval (context X) X_IS_3 (App (Prim term.Add) [XT, App (Num 1) []]) == Ok (Integer 4)
lemma eval_var_at_three
    ensures model.eval (context X) X_IS_3 XT == Ok (Integer 3)
lemma eval_less_at_three
    ensures model.eval (context X) X_IS_3 (App (Prim term.Lt) [XT, App (Num 5) []]) == Ok (Truth True)
lemma eval_neg_at_three
    ensures model.eval (context X) X_IS_3 (App (Prim term.Neg) [XT]) == Ok (Integer (-3))
lemma eval_numeral
    ensures model.eval (context X) NOTHING (App (Num 7) []) == Ok (Integer 7)
# The other operations `int_meaning` covers, at `x = 3`.
lemma eval_sub_at_three
    ensures model.eval (context X) X_IS_3 (App (Prim term.Sub) [XT, App (Num 5) []]) == Ok (Integer (-2))
lemma eval_mul_at_three
    ensures model.eval (context X) X_IS_3 (App (Prim term.Mul) [XT, XT]) == Ok (Integer 9)
lemma eval_le_at_three
    ensures model.eval (context X) X_IS_3 (App (Prim term.Le) [XT, App (Num 3) []]) == Ok (Truth True)
lemma eval_gt_at_three
    ensures model.eval (context X) X_IS_3 (App (Prim term.Gt) [XT, App (Num 3) []]) == Ok (Truth False)
lemma eval_ge_at_three
    ensures model.eval (context X) X_IS_3 (App (Prim term.Ge) [XT, App (Num 4) []]) == Ok (Truth False)
# `abs` at a negative, zero and a positive integer.
lemma abs_of_negative
    ensures model.eval (context X) X_IS_3 (App (Prim term.Abs) [App (Prim term.Neg) [XT]]) == Ok (Integer 3)
lemma abs_of_zero
    ensures model.eval (context X) X_IS_3 (App (Prim term.Abs) [App (Num 0) []]) == Ok (Integer 0)
lemma abs_of_positive
    ensures model.eval (context X) X_IS_3 (App (Prim term.Abs) [XT]) == Ok (Integer 3)

# `+` of three and of four arguments: their sum; with an argument that
# isn't an integer, no value.
lemma add_three_arguments
    ensures model.eval (context X) X_IS_3 (App (Prim term.Add) [XT, App (Num 4) [], XT]) == Ok (Integer 10)
lemma add_four_arguments
    ensures model.eval (context X) X_IS_3 (App (Prim term.Add) [XT, App (Prim term.Neg) [App (Num 1) []], XT, App (Num 2) []]) == Ok (Integer 7)
lemma add_boolean_argument_ill_sorted
    ensures model.eval (context X) X_IS_3 (App (Prim term.Add) [XT, XT, App (Boolean True) []]) == Err IllSorted

# A `forall` inside a formula has no value; `or` with a true part holds
# without it, as Kleene's connectives do.
let ALL_Y = term.All [(b"y", term.Int)] (App (Prim term.Ge) [Var 0, XT]) []
lemma forall_has_no_value
    ensures model.eval (context X) X_IS_3 ALL_Y == Err model.Quantified
lemma or_true_ignores_forall
    ensures model.eval (context X) X_IS_3 (App (Prim term.Or) [App (Boolean True) [], ALL_Y]) == Ok (Truth True)
lemma and_true_with_forall_no_value
    ensures model.eval (context X) X_IS_3 (App (Prim term.And) [App (Boolean True) [], ALL_Y]) == Err model.Quantified
# `(+ true 1)` isn't a term of any sort: it has no value, so `int_meaning`
# says nothing of it.
lemma add_true_ill_sorted
    ensures model.eval (context X) X_IS_3 (App (Prim term.Add) [App (Boolean True) [], App (Num 1) []]) == Err IllSorted
lemma int_op_mul
    ensures model.int_op term.Mul 2 3 == Some (Integer 6)
lemma int_op_ge
    ensures model.int_op term.Ge 2 3 == Some (Truth False)
lemma int_op_div_none
    ensures model.int_op term.Div 2 3 == None

# ── Terms that aren't the context's ──────────────────────────────────────────

# `(and false 5)` isn't well-sorted, so it has no value, though `false`
# alone would decide it.
let ILL = App (Prim And) [App (Boolean False) [], App (Num 5) []]

lemma ill_sorted_and_no_value
    ensures model.eval (context X) NOTHING ILL == Err IllSorted
lemma ill_sorted_not_refuted
    ensures not (model.refutes (context X) ILL NOTHING)

# ── Definitions: the model's, or their own bodies ────────────────────────────

let F = b"(set-logic ALL)(define-fun-rec f ((n Int)) Int (+ n 1))(assert (= (f 1) 2))(assert (not false))(check-sat)"

fn marked_f -> c : c~Context
    match models.marked (context F)
        Ok c  -> c
        Err _ -> term.empty

# In the meaning, `f` is what the model says: here 7 everywhere.
lemma meaning_uses_model_definition
    ensures model.fails (context F) (with_x (Integer 7)) (fact F 0)
# Run as its own body, once marked terminating.
lemma unfolding_runs_marked_body
    ensures model.eval_unfolding marked_f (with_x (Integer 7)) (fact F 0) == Ok (Truth True)
# Not marked: not run.
lemma unfolding_unmarked_not_terminating
    ensures model.eval_unfolding (context F) (with_x (Integer 7)) (fact F 0) == Err NotTerminating

# A `define-fun` is run as its own body with no mark: its body applies only
# functions declared before it. Unmarked, `refutes` takes a model for it,
# and not for the same function written `define-fun-rec`.
let PLAIN = b"(set-logic ALL)(define-fun p ((n Int)) Int (+ n 1))(assert (= (p 1) 2))(assert (not false))(check-sat)"
let REC = b"(set-logic ALL)(define-fun-rec p ((n Int)) Int (+ n 1))(assert (= (p 1) 2))(assert (not false))(check-sat)"

lemma unfolding_runs_define_fun
    ensures model.eval_unfolding (context PLAIN) NOTHING (fact PLAIN 0) == Ok (Truth True)
lemma refutes_with_define_fun
    ensures model.refutes (context PLAIN) (goal PLAIN) NOTHING
lemma refutes_not_define_fun_rec
    ensures not (model.refutes (context REC) (goal REC) NOTHING)

fn def_f -> d : d~(Nat, Def)
    match term.defs (context F)
        d :: _ -> d
        []     -> (0, Def b"" [] Int (App (Num 0) []) False Recursive)

fn f_axiom -> a : a~Axiom
    let (n, d) = def_f
    model.definition_axiom n d

# A model whose `f` is `n + 1` satisfies the definition; one whose `f` is 7
# doesn't.
fn plus_one -> f : f~(Nat -> List Value -> Option Value)
    \_ vs ->
        match vs
            [Integer n] -> Some (Integer (n + 1))
            _           -> None

lemma definition_axiom_holds_plus_one
    ensures model.holds_at (context F) (model_with plus_one NO_ARRAYS (\_ _ -> Countable) 10) f_axiom [Integer 3]
lemma definition_axiom_fails_constant
    ensures not (model.holds_at (context F) (with_x (Integer 7)) f_axiom [Integer 3])

# ── The model's arrays, one family per sort ──────────────────────────────────

let A = b"(set-logic ALL)(assert (forall ((a (Array Int Int))) (= (select a 0) 0)))(assert (forall ((b (Array Int Bool))) (select b 0)))(assert (not false))(check-sat)"

# Array 0 is the integer one, all 0, and array 1 the Boolean one, all true:
# both axioms hold at the model's arrays of their sort, and an array of
# another sort isn't one they speak of.
fn by_sort -> f : f~(Sort -> Nat -> Value -> Option Value)
    \s _ _ ->
        match s
            Arr _ Int  -> Some (Integer 0)
            Arr _ Bool -> Some (Truth True)
            _          -> None

fn arrays_by_sort -> m : m~Model
    let b = model_with (\_ _ -> None) by_sort (\_ _ -> Countable) 10
    let array_in = \s k -> (s == Arr Int Int and k == 0) or (s == Arr Int Bool and k == 1)
    Model b.funs b.select b.const b.store b.sum b.lambda array_in b.differ b.div_zero b.mod_zero b.nth_out b.wrong_sel b.domain b.fuel

let ARRAYS = arrays_by_sort

lemma int_axiom_at_int_array
    ensures model.holds_at (context A) ARRAYS (axiom A 0) [ArrayElem 0]
lemma bool_axiom_at_bool_array
    ensures model.holds_at (context A) ARRAYS (axiom A 1) [ArrayElem 1]
lemma int_axiom_ignores_bool_array
    ensures model.holds_at (context A) ARRAYS (axiom A 0) [ArrayElem 1]

# ── Domains of uninterpreted sorts ───────────────────────────────────────────

let U = b"(set-logic ALL)(declare-sort U 0)(declare-const a U)(assert (forall ((u U)) (= u a)))(assert (not false))(check-sat)"

fn domain_of d -> m : d~Domain, m~Model
    model_with (constant (Element 0)) NO_ARRAYS (\_ _ -> d) 10

# With one element, every `u` is `a`; `Element 1` isn't in the domain.
lemma one_element_domain_holds
    ensures model.holds_at (context U) (domain_of (UpTo 0)) (axiom U 0) [Element 0]
lemma one_element_domain_ignores_outside
    ensures model.holds_at (context U) (domain_of (UpTo 0)) (axiom U 0) [Element 1]
# With countably many, `Element 1` is one, and isn't `a`.
lemma countable_domain_fails
    ensures not (model.holds_at (context U) (domain_of Countable) (axiom U 0) [Element 1])

# ── A `lambda` is the array the model names ──────────────────────────────────

let L = b"(set-logic ALL)(assert (= (select (lambda ((i Int)) i) 1) 1))(assert (not false))(check-sat)"

fn fuel n -> m : n~Nat, m~Model
    model_with (\_ _ -> None) NO_ARRAYS (\_ _ -> Countable) n

# A model that names every `lambda` array 0, whose `select` is `id`: the
# identity array, or another.
fn lambda_model id -> m : id~(Value -> Value), m~Model
    let b = fuel 0
    let select = \_ _ i -> Some (id i)
    let lambda = \_ _ _ _ _ -> Some 0
    Model b.funs select b.const b.store b.sum lambda b.array_in b.differ b.div_zero b.mod_zero b.nth_out b.wrong_sel b.domain b.fuel

lemma lambda_not_given
    ensures model.eval (context L) (fuel 0) (fact L 0) == Err LambdaNotGiven
# The meaning evaluates no body, so it needs no fuel.
lemma lambda_identity_needs_no_fuel
    ensures model.eval (context L) (lambda_model (\i -> i)) (fact L 0) == Ok (Truth True)
# A model may name it an array that isn't its body: `lambda_law` is what
# rules that out.
lemma lambda_named_other_array
    ensures model.eval (context L) (lambda_model (\_ -> Integer 0)) (fact L 0) == Ok (Truth False)
lemma lambda_law_identity
    ensures model.lambda_law (context L) (lambda_model (\i -> i)) (Arr Int Int) [] [] Int (Var 0) (Integer 1)
lemma lambda_law_refuses_other_array
    ensures not (model.lambda_law (context L) (lambda_model (\_ -> Integer 0)) (Arr Int Int) [] [] Int (Var 0) (Integer 1))
# The law asks nothing of a `lambda` that isn't a term of the sort: here
# its body is a `Bool` where the array's values are `Int`s.
lemma lambda_law_ill_sorted_body
    ensures model.lambda_law (context L) (lambda_model (\_ -> Integer 0)) (Arr Int Int) [] [] Int (App (Boolean True) []) (Integer 1)

# Comparing values uses no fuel.
let ONE = b"(set-logic ALL)(assert (= 1 1))(assert (not false))(check-sat)"

lemma comparison_needs_no_fuel
    ensures model.eval (context ONE) (fuel 0) (fact ONE 0) == Ok (Truth True)

# ── Unfolding: fuel, and parameters in order ─────────────────────────────────

let G = b"(set-logic ALL)(define-fun-rec down ((n Int)) Int (ite (<= n 0) 0 (down (- n 1))))(define-fun-rec sub ((a Int) (b Int)) Int (- a b))(assert (= (down 10) 0))(assert (= (sub 5 3) 2))(assert (not false))(check-sat)"

fn marked src -> c : src~Bytes, c~Context
    match models.marked (context src)
        Ok c  -> c
        Err _ -> term.empty

# `down 10` unfolds eleven times: not within 3 levels, within 20.
lemma unfolding_out_of_fuel
    ensures model.eval_unfolding (marked G) (fuel 3) (fact G 0) == Err OutOfFuel
lemma unfolding_within_fuel
    ensures model.eval_unfolding (marked G) (fuel 20) (fact G 0) == Ok (Truth True)
# Two parameters, in order: `sub 5 3` is 2, not -2.
lemma unfolding_parameters_in_order
    ensures model.eval_unfolding (marked G) (fuel 2) (fact G 1) == Ok (Truth True)

fn def_at src k -> d : src~Bytes, k~Nat, d~(Nat, Def)
    match term.element k (term.defs (context src))
        Some x -> x
        None   -> (0, Def b"" [] Int (App (Num 0) []) False Recursive)

fn axiom_of src k -> a : src~Bytes, k~Nat, a~Axiom
    let (n, d) = def_at src k
    model.definition_axiom n d

# A model whose `sub` is `a - b` satisfies its definition at (5, 3); one
# whose `sub` is `b - a` doesn't.
fn sub_by f -> m : f~(Int -> Int -> Int), m~Model
    let funs = \_ vs ->
        match vs
            [Integer a, Integer b] -> Some (Integer (f a b))
            _                      -> None
    model_with funs NO_ARRAYS (\_ _ -> Countable) 10

lemma sub_axiom_holds_in_order
    ensures model.holds_at (context G) (sub_by (\a b -> a - b)) (axiom_of G 1) [Integer 5, Integer 3]
lemma sub_axiom_fails_swapped
    ensures not (model.holds_at (context G) (sub_by (\a b -> b - a)) (axiom_of G 1) [Integer 5, Integer 3])

# An axiom over two variables, in order.
let TWO = b"(set-logic ALL)(assert (forall ((a Int) (b Int)) (> a b)))(assert (not false))(check-sat)"

lemma axiom_two_variables_in_order
    ensures model.holds_at (context TWO) NOTHING (axiom TWO 0) [Integer 2, Integer 1]
lemma axiom_two_variables_swapped
    ensures not (model.holds_at (context TWO) NOTHING (axiom TWO 0) [Integer 1, Integer 2])

# ── Arrays given to what the model defines ───────────────────────────────────

let FA = b"(set-logic ALL)(declare-fun f ((Array Int Int)) Int)(assert (= (f ((as const (Array Int Int)) 0)) 0))(assert (not false))(check-sat)"

# A model that doesn't name the constant array: not given.
lemma const_array_not_given
    ensures model.eval (context FA) (with_x (Integer 0)) (fact FA 0) == Err (NotGiven (ConstArr (Arr Int Int)))
# Named by its normal form, it is an argument like any other.
lemma const_array_named_normal_form
    ensures model.holds (context FA) (model.normal_arrays (term.signature (context FA)) (with_x (Integer 0))) (fact FA 0)

let MA = b"(set-logic ALL)(declare-const a (Array (Array Int Int) Int))(assert (= (select a ((as const (Array Int Int)) 0)) 0))(assert (not false))(check-sat)"

fn with_model_array -> m : m~Model
    let m = model_with (constant (konst (Arr (Arr Int Int) Int) (Integer 0))) NO_ARRAYS (\_ _ -> Countable) 10
    model.normal_arrays (term.signature (context MA)) m

lemma array_of_arrays_argument
    ensures model.holds (context MA) with_model_array (fact MA 0)

# ── What the model gives must be of the sort needed ──────────────────────────

let SA = b"(set-logic ALL)(declare-const a (Array Int Int))(assert (= (select a 0) 0))(assert (not false))(check-sat)"

fn array_giving v -> m : v~Value, m~Model
    model_with (constant (ArrayElem 0)) (\_ _ _ -> Some v) (\_ _ -> Countable) 10

lemma select_gives_int
    ensures model.holds (context SA) (array_giving (Integer 0)) (fact SA 0)
lemma select_wrong_sort
    ensures model.eval (context SA) (array_giving (Truth True)) (fact SA 0) == Err model.WrongSort

let NTH = b"(set-logic ALL)(assert (= (seq.nth (as seq.empty (Seq Int)) 0) 0))(assert (not false))(check-sat)"

fn nth_giving v -> m : v~Value, m~Model
    model.without_arrays (\_ _ -> None) (\_ -> None) (\_ -> None) (\_ _ _ -> Some v) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma nth_out_gives_int
    ensures model.holds (context NTH) (nth_giving (Integer 0)) (fact NTH 0)
lemma nth_out_wrong_sort
    ensures model.eval (context NTH) (nth_giving (Truth False)) (fact NTH 0) == Err model.WrongSort

let SEL = b"(set-logic ALL)(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))(assert (= (hd nil) 0))(assert (not false))(check-sat)"

fn sel_giving v -> m : v~Value, m~Model
    model.without_arrays (\_ _ -> None) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> Some v) (\_ _ -> Countable) 10

lemma wrong_sel_gives_int
    ensures model.holds (context SEL) (sel_giving (Integer 0)) (fact SEL 0)
lemma wrong_sel_wrong_sort
    ensures model.eval (context SEL) (sel_giving (Truth False)) (fact SEL 0) == Err model.WrongSort

# An element outside the sort's domain isn't one of its values.
let EL = b"(set-logic ALL)(declare-sort U 0)(declare-const a U)(assert (= a a))(assert (not false))(check-sat)"

fn element_in n d -> m : n~Nat, d~Domain, m~Model
    model_with (constant (Element n)) NO_ARRAYS (\_ _ -> d) 10

lemma element_in_domain
    ensures model.holds (context EL) (element_in 0 (UpTo 0)) (fact EL 0)
lemma element_outside_domain
    ensures model.eval (context EL) (element_in 5 (UpTo 0)) (fact EL 0) == Err model.WrongSort

# ── Every function of the model answers: `gives` ────────────────────────────

# `x`, the 0th function, answers with an `Int`; asked nothing at arguments
# that aren't its parameters' (it has none), nor past the functions.
lemma gives_fun_int
    ensures model.gives (context X) (with_x (Integer 3)) (model.FunAt 0 [])
lemma gives_not_fun_not_given
    ensures not (model.gives (context X) NOTHING (model.FunAt 0 []))
lemma gives_not_fun_wrong_sort
    ensures not (model.gives (context X) (with_x (Truth True)) (model.FunAt 0 []))
lemma gives_fun_extra_arguments
    ensures model.gives (context X) NOTHING (model.FunAt 0 [Integer 1])
lemma gives_fun_past_functions
    ensures model.gives (context X) NOTHING (model.FunAt 1 [])
# Division by zero: only whether the model says.
lemma gives_not_div_zero_not_given
    ensures not (model.gives (context X) NOTHING (model.DivZeroAt 4))
lemma gives_div_zero_given
    ensures model.gives (context X) (model.without_arrays (\_ _ -> None) (\n -> Some n) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10) (model.DivZeroAt 4)
# `seq.nth` outside the sequence, with an element of its sort; inside it,
# nothing is asked.
lemma gives_nth_out_of_sort
    ensures model.gives (context NTH) (nth_giving (Integer 0)) (model.NthOutAt Int [] 0)
lemma gives_not_nth_out_wrong_sort
    ensures not (model.gives (context NTH) (nth_giving (Truth False)) (model.NthOutAt Int [] 0))
lemma gives_not_nth_out_not_given
    ensures not (model.gives (context NTH) NOTHING (model.NthOutAt Int [Integer 5] 1))
lemma gives_nth_inside_asks_nothing
    ensures model.gives (context NTH) NOTHING (model.NthOutAt Int [Integer 5] 0)
# `hd` of `nil`, with an `Int`; of a `cons`, nothing is asked.
let NIL = Constructed 0 []

lemma gives_hd_nil_int
    ensures model.gives (context SEL) (sel_giving (Integer 0)) (model.WrongSelAt 0 1 0 [] NIL)
lemma gives_not_hd_nil_wrong_sort
    ensures not (model.gives (context SEL) (sel_giving (Truth False)) (model.WrongSelAt 0 1 0 [] NIL))
lemma gives_not_hd_nil_not_given
    ensures not (model.gives (context SEL) NOTHING (model.WrongSelAt 0 1 0 [] NIL))
lemma gives_hd_cons_asks_nothing
    ensures model.gives (context SEL) NOTHING (model.WrongSelAt 0 1 0 [] (Constructed 1 [Integer 1, NIL]))

lemma gives_not_mod_zero_not_given
    ensures not (model.gives (context X) NOTHING (model.ModZeroAt 4))
lemma gives_mod_zero_given
    ensures model.gives (context X) (model.without_arrays (\_ _ -> None) (\_ -> None) (\n -> Some n) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10) (model.ModZeroAt 4)
# A selector out of range, or of a constructor the datatype hasn't, isn't
# a read: nothing is asked.
lemma gives_selector_out_of_range
    ensures model.gives (context SEL) NOTHING (model.WrongSelAt 0 1 5 [] NIL)
lemma gives_unknown_constructor
    ensures model.gives (context SEL) NOTHING (model.WrongSelAt 0 7 0 [] NIL)
# `seq.nth` at an element sort that isn't one of the context's: nothing is
# asked.
lemma gives_nth_foreign_sort
    ensures model.gives (context NTH) NOTHING (model.NthOutAt (term.Data 5 []) [] 0)
# A parametric datatype: the field's sort is the parameter's argument.
let PAR = b"(set-logic ALL)(declare-datatypes ((P 1)) ((par (T) ((mk (fst T)) (none)))))(declare-const p (P Int))(assert (= (fst p) 0))(assert (not false))(check-sat)"
let NONE = Constructed 1 []

lemma gives_param_field_int
    ensures model.gives (context PAR) (sel_giving (Integer 0)) (model.WrongSelAt 0 0 0 [Int] NONE)
lemma gives_not_param_field_wrong_sort
    ensures not (model.gives (context PAR) (sel_giving (Truth False)) (model.WrongSelAt 0 0 0 [Int] NONE))
lemma gives_param_field_bool
    ensures model.gives (context PAR) (sel_giving (Truth False)) (model.WrongSelAt 0 0 0 [Bool] NONE)
lemma gives_not_param_field_int_for_bool
    ensures not (model.gives (context PAR) (sel_giving (Integer 0)) (model.WrongSelAt 0 0 0 [Bool] NONE))

# `has_value`: a term with a value of its sort; not one the model doesn't
# give, nor a term that isn't the context's.
let XT = App (term.Fun 0) []

lemma has_value_given
    ensures model.has_value (context X) (with_x (Integer 3)) XT
lemma has_value_not_given
    ensures not (model.has_value (context X) NOTHING XT)
lemma has_value_wrong_sort
    ensures not (model.has_value (context X) (with_x (Truth True)) XT)
lemma has_value_ill_sorted
    ensures not (model.has_value (context X) (with_x (Integer 3)) ILL)

# ── The meaning doesn't use fuel, from another module ────────────────────────
# A consumer's model written out field by field, with another fuel, is
# `with_fuel` of it (`with_fuel` is transparent), so the lemmas apply.

fn refuel m n -> r : m~Model, n~Nat, r~Model
    Model m.funs m.select m.const m.store m.sum m.lambda m.array_in m.differ m.div_zero m.mod_zero m.nth_out m.wrong_sel m.domain n

lemma eval_refuel c m n t : c~Context, m~Model, n~Nat, t~Term
    ensures model.eval c m t == model.eval c (refuel m n) t
    proof
        have model.eval_fuel c m n t

lemma premises_refuel c m n r s a b i j x env senv xs body : c~Context, m~Model, n~Nat, r~model.Read, s~Sort, a~Nat, b~Nat,
                                                             i~Value, j~Value, x~Value, env~List Value, senv~List Sort,
                                                             xs~Sort, body~Term
    ensures model.gives c m r == model.gives c (refuel m n) r
        and model.arrays_ok_at c m s a b i j x env senv xs body == model.arrays_ok_at c (refuel m n) s a b i j x env senv xs body
        and model.arrays_total_at c m s a b i j x env senv xs body
            == model.arrays_total_at c (refuel m n) s a b i j x env senv xs body
        and model.has_value c m body == model.has_value c (refuel m n) body
    proof
        have model.gives_fuel c m n r
        have model.arrays_ok_at_fuel c m n s a b i j x env senv xs body
        have model.arrays_total_at_fuel c m n s a b i j x env senv xs body
        have model.has_value_fuel c m n body

# ── In a total model every term has a value, from another module ───────────
# As a theorem would use it: a closed term without a `forall` inside has a
# value; a `Bool` one holds or fails; its sort is one of the context's.

lemma defined c m t s : c~Context, m~Model, t~Term, s~Sort, term.sort_of (term.signature c) [] t == Ok s, term.quantifier_free t,
                        total: forall r : r~model.Read, model.gives c m r,
                        arrays_total: forall s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, j2~Value,
                        x2~Value, vs2~List Value, ss2~List Sort,
                        xs2~Sort, body2~Term,
                        model.arrays_total_at c m s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2
    ensures model.has_value c m t
    proof
        have model.total_has_value c m t s

lemma decided c m t : c~Context, m~Model, t~Term, term.sort_of (term.signature c) [] t == Ok Bool, term.quantifier_free t,
                      total: forall r : r~model.Read, model.gives c m r,
                      arrays_total: forall s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, j2~Value,
                      x2~Value, vs2~List Value, ss2~List Sort,
                      xs2~Sort, body2~Term,
                      model.arrays_total_at c m s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2
    ensures model.holds c m t or model.fails c m t
    proof
        have model.total_has_value c m t Bool
        have model.two_valued c m t

# Both ways between `boolean` and the sort: a `Bool` sort gives `boolean`,
# and a `boolean` term meets `total_has_value`'s premise.
lemma boolean_of_sort c t : c~Context, t~Term, term.sort_of (term.signature c) [] t == Ok Bool
    ensures model.boolean c t

lemma sort_of_boolean c t : c~Context, t~Term, model.boolean c t
    ensures term.sort_of (term.signature c) [] t == Ok Bool

lemma boolean_defined c m t : c~Context, m~Model, t~Term, model.boolean c t, term.quantifier_free t,
                              total: forall r : r~model.Read, model.gives c m r,
                              arrays_total: forall s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2 : s2~Sort, a2~Nat, b2~Nat, i2~Value,
                              j2~Value, x2~Value, vs2~List Value,
                              ss2~List Sort, xs2~Sort, body2~Term,
                              model.arrays_total_at c m s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2
    ensures model.holds c m t or model.fails c m t
    proof
        have model.total_has_value c m t Bool
        have model.two_valued c m t

lemma well_sorted c t s : c~Context, t~Term, s~Sort, term.sort_of (term.signature c) [] t == Ok s
    ensures term.sort_ok (term.signature c) 0 s
    proof
        have term.sort_of_ok c [] t s

# ── Every definition's equation is an axiom of the context ───────────────────

# `f`'s equation is well-sorted in its context.
lemma f_equation_sorted
    ensures term.axiom_ok (context F) f_axiom

# From another module, as a theorem asks it of every definition.
lemma equations_sorted c n d : c~Context, n~Nat, d~Def, contains (term.defs c) (n, d)
    ensures term.axiom_ok c (model.definition_axiom n d)
    proof
        have model.definitions_ok c n d

# ── `refutes` with an axiom ──────────────────────────────────────────────────

# `x = 1` satisfies the axiom and the fact, and the goal `false` fails;
# still no `refutes`, since the axiom is a `forall` it can't evaluate.
let AX = b"(set-logic ALL)(declare-const x Int)(assert (forall ((n Int)) (=> (= n x) (> n 0))))(assert (= x 1))(assert (not false))(check-sat)"

fn ax_refuted -> r : r~Bool
    match query AX
        Some q -> model.refutes q.context q.goal (with_x (Integer 1))
        None   -> True

lemma ax_fact_holds
    ensures model.holds (context AX) (with_x (Integer 1)) (fact AX 0)
lemma axiom_blocks_refutes
    ensures not ax_refuted

# Without the axiom, the same model refutes.
let NOAX = b"(set-logic ALL)(declare-const x Int)(assert (= x 1))(assert (not false))(check-sat)"

fn noax_refuted -> r : r~Bool
    match query NOAX
        Some q -> model.refutes q.context q.goal (with_x (Integer 1))
        None   -> False

lemma refutes_without_axiom
    ensures noax_refuted

# ── `refutes` with a `lambda` ────────────────────────────────────────────────

# A `lambda` evaluation never reaches, in the goal, in a fact, in a
# definition (marked terminating) never called: `refutes` refuses each, as
# it names no `lambda`'s array. Without the `lambda`, the same query is
# refuted.
let LAM_GOAL = b"(set-logic ALL)(assert (not (ite true false (= (select (lambda ((x Int)) x) 0) 0))))(check-sat)"
let LAM_FACT = b"(set-logic ALL)(assert (ite true true (= (select (lambda ((x Int)) x) 0) 0)))(assert (not false))(check-sat)"
let LAM_DEF = b"(set-logic ALL)(define-fun-rec g ((y Int)) Int (select (lambda ((x Int)) x) y))(assert (not false))(check-sat)"
let NO_LAM = b"(set-logic ALL)(assert (not (ite true false (= 0 0))))(check-sat)"

fn refuted_marked src -> r : src~Bytes, r~Bool
    match query src
        Some q ->
            match models.marked q.context
                Ok c  -> model.refutes c q.goal NOTHING
                Err _ -> False
        None   -> False

lemma lambda_goal_unreached
    ensures model.eval_unfolding (context LAM_GOAL) NOTHING (goal LAM_GOAL) == Ok (Truth False)
lemma lambda_fact_unreached
    ensures model.holds (context LAM_FACT) NOTHING (fact LAM_FACT 0)
lemma refutes_not_lambda_goal
    ensures not (refuted_marked LAM_GOAL)
lemma refutes_not_lambda_fact
    ensures not (refuted_marked LAM_FACT)
lemma refutes_not_lambda_def
    ensures not (refuted_marked LAM_DEF)
lemma refutes_without_lambda
    ensures refuted_marked NO_LAM

# ── `refutes` with a definition's store ─────────────────────────────────────

# A definition storing into an array indexed by an uninterpreted sort, never
# called: `defs_store_normal` refuses it where that sort's domain is
# `Unsized` (the normal forms have no store there), and takes it where it
# is `Countable`. One storing at a `Bool` index, a listed sort, it takes.
# `refutes` refuses all three, since each computes with an array
# (`defs_array_free`, below).
let STORE_U = b"(set-logic ALL)(declare-sort U 0)(define-fun put ((a (Array U Int)) (u U)) (Array U Int) (store a u 1))(assert (not false))(check-sat)"
let STORE_BOOL = b"(set-logic ALL)(define-fun put ((a (Array Bool Int))) (Array Bool Int) (store a true 1))(assert (not false))(check-sat)"

let UNSIZED = model_with (\_ _ -> None) NO_ARRAYS (\_ _ -> Unsized) 10

lemma store_normal_not_unsized
    ensures not (model.defs_store_normal (context STORE_U) UNSIZED)
lemma refutes_not_store_unsized
    ensures not (model.refutes (context STORE_U) (goal STORE_U) UNSIZED)
lemma store_normal_countable
    ensures model.defs_store_normal (context STORE_U) NOTHING
lemma store_u_not_array_free
    ensures not (model.defs_array_free (context STORE_U))
lemma refutes_not_store_countable
    ensures not (model.refutes (context STORE_U) (goal STORE_U) NOTHING)
lemma store_normal_bool_index
    ensures model.defs_store_normal (context STORE_BOOL) UNSIZED
lemma store_bool_not_array_free
    ensures not (model.defs_array_free (context STORE_BOOL))
lemma refutes_not_store_bool
    ensures not (model.refutes (context STORE_BOOL) (goal STORE_BOOL) UNSIZED)

# Constant arrays over an uninterpreted index: named by their constants,
# as at every index sort, so different constants are different arrays (no
# sort is empty). A model may name them otherwise: one that names each
# constant by its value makes them different elements too.
let CU = b"(set-logic ALL)(declare-sort U 0)(assert (not (= ((as const (Array U Int)) 0) ((as const (Array U Int)) 1))))(assert (not false))(check-sat)"

fn number_of_value v -> r : v~Value, r~Option Nat
    match v
        Integer n -> if n < 0 then Some 0 else Some n
        _         -> None

fn by_value -> m : m~Model
    let b = NOTHING
    let const = \_ v -> number_of_value v
    Model b.funs b.select const b.store b.sum b.lambda b.array_in b.differ b.div_zero b.mod_zero b.nth_out b.wrong_sel b.domain b.fuel

lemma const_arrays_differ_normal
    ensures model.holds (context CU) (model.normal_arrays (term.signature (context CU)) NOTHING) (fact CU 0)
lemma const_arrays_differ_by_value
    ensures model.holds (context CU) by_value (fact CU 0)

# ── Normal forms ─────────────────────────────────────────────────────────────

let II = Arr Int Int
let BI = Arr Bool Int

fn konst s v -> a : s~Sort, v~Value, a~Value
    match model.const_array term.empty_sig (\_ _ -> Countable) s v
        Some x -> x
        None   -> Truth False

fn term_seq xs -> v : xs~List Value, v~Value
    model.Sequence xs

fn put s a j x -> r : s~Sort, a~Value, j~Value, x~Value, r~Value
    match model.store_array term.empty_sig (\_ _ -> Countable) s a j x
        Some y -> y
        None   -> Truth False

let ZERO = konst II (Integer 0)

# Stores at different indices, in either order, name one array.
lemma stores_commute
    ensures put II (put II ZERO (Integer 1) (Integer 5)) (Integer 2) (Integer 6) == put II (put II ZERO (Integer 2) (Integer 6)) (Integer 1) (Integer 5)
# A later store at an index hides the earlier one.
lemma later_store_hides_earlier
    ensures put II (put II ZERO (Integer 1) (Integer 5)) (Integer 1) (Integer 7) == put II ZERO (Integer 1) (Integer 7)
# Storing the constant changes nothing.
lemma store_constant_unchanged
    ensures put II ZERO (Integer 1) (Integer 0) == ZERO
lemma store_back_constant_unchanged
    ensures put II (put II ZERO (Integer 1) (Integer 5)) (Integer 1) (Integer 0) == ZERO
# A `Bool` index with both indices stored: the constant doesn't matter.
lemma bool_index_both_stored_constant
    ensures put BI (put BI (konst BI (Integer 0)) (Truth False) (Integer 1)) (Truth True) (Integer 1) == konst BI (Integer 1)
lemma bool_index_constant_irrelevant
    ensures put BI (konst BI (Integer 0)) (Truth False) (Integer 3) == put BI (konst BI (Integer 3)) (Truth True) (Integer 0)
# At an uninterpreted index whose domain the model lists, stores are named
# as at `Bool`: the base is the value at the first element.
let UI = Arr (Unin 0 []) Int

lemma const_array_listed_domain
    ensures model.const_array (term.signature (context CU)) (\_ _ -> UpTo 1) UI (Integer 0) != None
lemma store_array_listed_domain
    ensures model.store_array (term.signature (context CU)) (\_ _ -> UpTo 1) UI (konst UI (Integer 0)) (Element 1) (Integer 1) != None
# A sequence index is infinite for any element sort with a value.
let SI = Arr (term.Seq (Unin 0 [])) Int

lemma sequence_index_storable
    ensures put SI (konst SI (Integer 0)) (term_seq [Element 0]) (Integer 1) != Truth False

# ── `refutes` sees only normal forms ─────────────────────────────────────────
# `refutes` evaluates in `normal_arrays`, whose arrays are the numbers of
# normal forms of their sort. An array a model gives that isn't one is of
# no sort there, wherever it goes: to a function, as an index, inside a
# sequence or a datatype's value. Each query below is `unsat` in Z3 5.3.3,
# and each model tells apart two arrays that are the same function, so
# `refutes` must not accept it.

fn refuted src m -> r : src~Bytes, m~Model, r~Bool
    match query src
        Some q -> model.refutes q.context q.goal m
        None   -> True

let BB = Arr Bool Int

# What a hand-built model's function says of its argument: which array.
fn which f vs -> r : f~Nat, vs~List Value, r~Option Value
    match vs
        [ArrayElem k] -> Some (Integer k)
        _             -> Some (Integer 99)

# Two arrays agreeing at both indices, told apart by a function.
let Q1 = b"(set-logic ALL)(declare-const a (Array Bool Int))(declare-const b (Array Bool Int))(declare-fun f ((Array Bool Int)) Int)(assert (= (select a true) (select b true)))(assert (= (select a false) (select b false)))(assert (not (= (f a) (f b))))(assert (not false))(check-sat)"

fn two_arrays -> m : m~Model
    let funs = \f vs -> if f == 0 then Some (ArrayElem 0) else if f == 1 then Some (ArrayElem 1) else which f vs
    model_with funs (\_ _ _ -> Some (Integer 0)) (\_ _ -> Countable) 100

lemma refutes_not_function_tells_arrays
    ensures not (refuted Q1 two_arrays)
# In the meaning the model is one: its arrays 0 and 1 are different
# elements (that they read alike is what `ext_law` rules out).
lemma two_arrays_model_holds
    ensures model.holds_all (context Q1) two_arrays (facts Q1)
lemma ext_law_refuses_two_arrays
    ensures not (model.ext_law (context Q1) two_arrays BB 0 1)

# An array equal to a constant one, told apart from it.
let Q2 = b"(set-logic ALL)(declare-const a (Array Bool Int))(declare-fun f ((Array Bool Int)) Int)(assert (= (select a true) 0))(assert (= (select a false) 0))(assert (not (= (f a) (f ((as const (Array Bool Int)) 0)))))(assert (not false))(check-sat)"

fn one_array -> m : m~Model
    let funs = \f vs -> if f == 0 then Some (ArrayElem 0) else which f vs
    model_with funs (\_ _ _ -> Some (Integer 0)) (\_ _ -> Countable) 100

lemma refutes_not_function_tells_constant
    ensures not (refuted Q2 one_array)

# A `lambda` and the constant array it equals, told apart; two `lambda`s
# that are the same function, told apart.
let Q3 = b"(set-logic ALL)(declare-fun f ((Array Bool Int)) Int)(assert (not (= (f (lambda ((x Bool)) 0)) (f ((as const (Array Bool Int)) 0)))))(assert (not false))(check-sat)"
let Q4 = b"(set-logic ALL)(declare-fun f ((Array Int Int)) Int)(assert (not (= (f (lambda ((x Int)) x)) (f (lambda ((x Int)) (+ x 0))))))(assert (not false))(check-sat)"

fn by_which -> m : m~Model
    model_with which NO_ARRAYS (\_ _ -> Countable) 100

lemma refutes_not_lambda_vs_constant
    ensures not (refuted Q3 by_which)
lemma refutes_not_equal_lambdas
    ensures not (refuted Q4 by_which)

# An array of arrays whose `select` tells equal indices apart.
let Q5 = b"(set-logic ALL)(declare-const a (Array Bool Int))(declare-const c (Array (Array Bool Int) Int))(assert (= (select a true) 0))(assert (= (select a false) 0))(assert (not (= (select c a) (select c ((as const (Array Bool Int)) 0)))))(assert (not false))(check-sat)"

fn index_telling -> m : m~Model
    let funs = \f _ -> Some (ArrayElem f)
    let select = \_ k i ->
        match (k, i)
            (1, ArrayElem j) -> Some (Integer j)
            _                -> Some (Integer 0)
    model_with funs select (\_ _ -> Countable) 100

lemma refutes_not_select_tells_indices
    ensures not (refuted Q5 index_telling)

# Inside a sequence given to `nth_out`, and inside a datatype's value given
# to a selector of another constructor.
let Q6 = b"(set-logic ALL)(declare-const a (Array Bool Int))(assert (= (select a true) 0))(assert (= (select a false) 0))(assert (not (= (seq.nth (seq.unit a) 1) (seq.nth (seq.unit ((as const (Array Bool Int)) 0)) 1))))(assert (not false))(check-sat)"
let Q7 = b"(set-logic ALL)(declare-datatypes ((D 0)) (((one (arr (Array Bool Int))) (two (n Int)))))(declare-const a (Array Bool Int))(assert (= (select a true) 0))(assert (= (select a false) 0))(assert (not (= (n (one a)) (n (one ((as const (Array Bool Int)) 0))))))(assert (not false))(check-sat)"

fn telling_inside -> m : m~Model
    let b = model_with (\_ _ -> Some (ArrayElem 0)) (\_ _ _ -> Some (Integer 0)) (\_ _ -> Countable) 100
    let nth = \_ xs _ ->
        match xs
            [ArrayElem k] -> Some (ArrayElem k)
            _             -> Some (ArrayElem 7)
    let sel = \_ _ _ _ v ->
        match v
            Constructed _ [ArrayElem k] -> Some (Integer k)
            _                           -> Some (Integer 99)
    Model b.funs b.select b.const b.store b.sum b.lambda b.array_in b.differ b.div_zero b.mod_zero nth sel b.domain b.fuel

lemma refutes_not_inside_sequence
    ensures not (refuted Q6 telling_inside)
lemma refutes_not_inside_datatype
    ensures not (refuted Q7 telling_inside)

# A number the model gives as an array that only looks like a normal form:
# its stored index is an array that isn't one.
fn odd_form -> m : m~Model
    let bad = model.code (Form (Integer 0) [(ArrayElem 7, Integer 5)])
    model_with (\_ _ -> Some (ArrayElem bad)) NO_ARRAYS (\_ _ -> Countable) 100

lemma odd_form_wrong_sort
    ensures model.eval_unfolding (context SA) (model.normal_arrays (term.signature (context SA)) odd_form) (fact SA 0) == Err WrongSort

# Normal forms compare in `refutes`, and `refutes` takes a model only a
# test built when it is one.
let AB = b"(set-logic ALL)(declare-const a (Array Int Int))(declare-const b (Array Int Int))(assert (not (= a b)))(assert (not false))(check-sat)"

fn normal_ab -> m : m~Model
    let funs = \f _ -> Some (if f == 0 then ZERO else put II ZERO (Integer 3) (Integer 1))
    model_with funs NO_ARRAYS (\_ _ -> Countable) 10

lemma normal_forms_differ
    ensures model.eval_unfolding (context AB) (model.normal_arrays (term.signature (context AB)) normal_ab) (fact AB 0) == Ok (Truth True)
lemma refutes_normal_forms
    ensures refuted AB normal_ab

# ── Numbers of normal forms ──────────────────────────────────────────────────

fn round_trip f -> r : f~Form, r~Bool
    model.decode (model.code f) == Some f

lemma round_trip_constant_zero
    ensures round_trip (Form (Integer 0) [])
lemma round_trip_large_numbers
    ensures round_trip (Form (Integer (0 - 300)) [(Integer 128, Integer 255), (Integer 70000, Truth False)])
lemma round_trip_nested_values
    ensures round_trip (Form (Sequence [Element 3, Constructed 2 [Integer 1, Sequence []]]) [(ArrayElem 4096, Truth True)])
lemma decode_zero_none
    ensures model.decode 0 == None
lemma decode_invalid_none
    ensures model.decode 300 == None

# ── The laws, at points ──────────────────────────────────────────────────────

let N = model.normal_arrays (term.signature (context AB)) NOTHING

fn id_of a -> r : a~Value, r~Nat
    match a
        ArrayElem k -> k
        _           -> 0

let FIVE = put II ZERO (Integer 1) (Integer 5)

# `normal_arrays` keeps the laws: read over write, at the index and away
# from it; constant arrays; sums; extensionality, with bases that agree and
# that differ.
lemma store_law_at_index
    ensures model.store_law (context AB) N II (id_of ZERO) (Integer 1) (Integer 5) (Integer 1)
lemma store_law_away_from_index
    ensures model.store_law (context AB) N II (id_of FIVE) (Integer 2) (Integer 6) (Integer 1)
lemma const_law_holds
    ensures model.const_law (context AB) N II (Integer 4) (Integer 9)
lemma sum_law_holds
    ensures model.sum_law (context AB) N II (id_of FIVE) (id_of FIVE) (Integer 1)
lemma ext_law_differing_store
    ensures model.ext_law (context AB) N II (id_of ZERO) (id_of FIVE)
lemma ext_law_differing_constants
    ensures model.ext_law (context AB) N II (id_of ZERO) (id_of (konst II (Integer 1)))
lemma arrays_ok_at_normal
    ensures model.arrays_ok_at (context AB) N II (id_of ZERO) (id_of FIVE) (Integer 1) (Integer 2) (Integer 6) [] [] Int (Var 0)

# `(Array Bool Bool)` has four functions, and exactly four arrays there:
# the canonical forms; any other number is no array of it.
let BOOLS = Arr Bool Bool

fn bools -> r : r~List Nat
    let f = konst BOOLS (Truth False)
    let t = konst BOOLS (Truth True)
    [id_of f, id_of t, id_of (put BOOLS f (Truth True) (Truth True)), id_of (put BOOLS t (Truth True) (Truth False))]

fn all_in ks -> r : ks~List Nat, r~Bool
    list.all (\k -> N.array_in BOOLS k) ks

fn pairs_differ ks -> r : ks~List Nat, r~Bool
    match ks
        []        -> True
        k :: rest -> list.all (\l -> model.ext_law (context AB) N BOOLS k l) rest and pairs_differ rest

lemma bool_arrays_all_in
    ensures all_in bools
lemma bool_arrays_unique
    ensures list.unique bools
lemma bool_arrays_pairwise_differ
    ensures pairs_differ bools
lemma bool_array_redundant_store_not_in
    ensures not (N.array_in BOOLS (model.code (Form (Truth True) [(Truth True, Truth True)])))
lemma bool_array_store_constant_not_in
    ensures not (N.array_in BOOLS (model.code (Form (Truth True) [(Truth False, Truth False)])))
lemma bool_array_zero_not_in
    ensures not (N.array_in BOOLS 0)

# At a datatype index only constant arrays are named, so the model is
# partial there: a store is not given, which `arrays_total` reports.
let DI = b"(set-logic ALL)(declare-datatypes ((E 0)) (((p) (q))))(declare-const a (Array E Int))(assert (= (select a p) 0))(assert (not false))(check-sat)"

let ND = model.normal_arrays (term.signature (context DI)) NOTHING
let EI = Arr (term.Data 0 []) Int

lemma datatype_index_gives_const
    ensures model.gives_const (context DI) ND EI (Integer 0)
lemma datatype_index_no_store
    ensures not (model.gives_store (context DI) ND EI (id_of (konst EI (Integer 0))) (Constructed 1 []) (Integer 1))

# A model whose `store` forgets the store breaks read over write.
fn forgetful -> m : m~Model
    let store = \_ k _ _ -> Some k
    Model N.funs N.select N.const store N.sum N.lambda N.array_in N.differ N.div_zero N.mod_zero N.nth_out N.wrong_sel N.domain N.fuel

lemma forgetful_store_breaks_law
    ensures not (model.store_law (context AB) forgetful II (id_of ZERO) (Integer 1) (Integer 5) (Integer 1))

# ── Extensionality asks for an index ─────────────────────────────────────────

# Two arrays of `(Array Int U)`, `U` with one element, that read alike
# everywhere, yet are different elements: a model whose `differ` gives a
# value that isn't an `Int` (here `false`, `without_arrays`' default).
let EXT = b"(set-logic ALL)(declare-sort U 0)(declare-const a (Array Int U))(declare-const b (Array Int U))(assert (not (= a b)))(assert (= (select a 7) (select b 7)))(assert (not false))(check-sat)"
let IU = Arr Int (Unin 0 [])

fn alike -> m : m~Model
    let funs = \f _ -> if f == 0 then Some (ArrayElem 0) else if f == 1 then Some (ArrayElem 1) else None
    let select = \_ _ i ->
        match i
            Integer _ -> Some (Element 0)
            _         -> None
    model_with funs select (\_ _ -> UpTo 0) 10

lemma ext_alike_holds_all
    ensures model.holds_all (context EXT) alike (facts EXT)
lemma ext_alike_gives_select
    ensures model.gives_select (context EXT) alike IU 0 (Integer 3)
# `ext_law` refuses it, and so does `arrays_ok_at`.
lemma ext_law_refuses_alike
    ensures not (model.ext_law (context EXT) alike IU 0 1)
lemma arrays_ok_refuses_alike
    ensures not (model.arrays_ok_at (context EXT) alike IU 0 1 (Integer 7) (Integer 7) (Element 0) [] [] Int (Var 0))

# ── One number per array ─────────────────────────────────────────────────────
# Numbers whose bytes read back as the constant 0 array but aren't its
# number: the base written as "-0", and 0 written with a padded seven-bit
# group (128 then 0). Neither is an array, or one function would have
# several numbers, which `==` tells apart.
fn number_of_bytes bs acc -> n : bs~List Nat, acc~Nat, n~Nat
    match bs
        []        -> acc
        b :: rest -> number_of_bytes rest (acc * 256 + b)

let NEG_ZERO = number_of_bytes [1, 1, 1, 0, 0] 0
let PADDED = number_of_bytes [1, 1, 0, 128, 0, 0] 0

lemma decode_negative_zero
    ensures model.decode NEG_ZERO != None
lemma decode_padded
    ensures model.decode PADDED != None
lemma negative_zero_not_array
    ensures not (N.array_in II NEG_ZERO)
lemma padded_not_array
    ensures not (N.array_in II PADDED)

# `(not (= (store a 0 (select a 0)) a))` is unsat (Z3 5.3.3); with `a` such
# a number, `refutes` must not accept it.
let STORE_SELF = b"(set-logic ALL)(declare-const a (Array Int Int))(assert (not (= (store a 0 (select a 0)) a)))(assert (not false))(check-sat)"

fn a_is k -> m : k~Nat, m~Model
    model_with (\_ _ -> Some (ArrayElem k)) NO_ARRAYS (\_ _ -> Countable) 10

lemma refutes_not_negative_zero
    ensures not (refuted STORE_SELF (a_is NEG_ZERO))
lemma refutes_not_padded
    ensures not (refuted STORE_SELF (a_is PADDED))

# ── What the premises leave open (for the decision on `checks_sound`) ────────
# These pass, and each shows something the laws alone don't rule out.

# The laws without totality say nothing of a chain of stores: a model that
# names both stores but reads array 2 only at 0, as 5, keeps every law at
# these points, and the valid goal `(select (store (store a 0 1) 1 2) 0) = 1`
# is false there.
let CHAIN = b"(set-logic ALL)(declare-const a (Array Int Int))(assert (not (= (select (store (store a 0 1) 1 2) 0) 1)))(assert (not false))(check-sat)"

fn chain_model -> m : m~Model
    let b = model_with (\_ _ -> Some (ArrayElem 0)) NO_ARRAYS (\_ _ -> Countable) 10
    let store = \_ k _ _ -> Some (k + 1)
    let select = \_ k i -> if k == 2 and i == Integer 0 then Some (Integer 5) else None
    Model b.funs select b.const store b.sum b.lambda b.array_in b.differ b.div_zero b.mod_zero b.nth_out b.wrong_sel b.domain b.fuel

lemma chain_first_store_law
    ensures model.store_law (context CHAIN) chain_model II 0 (Integer 0) (Integer 1) (Integer 0)
lemma chain_second_store_law
    ensures model.store_law (context CHAIN) chain_model II 1 (Integer 1) (Integer 2) (Integer 0)
lemma chain_goal_false
    ensures model.holds (context CHAIN) chain_model (fact CHAIN 0)
lemma chain_select_not_given
    ensures not (model.gives_select (context CHAIN) chain_model II 0 (Integer 0))

# With a function the model doesn't give, `lambda_law` asks nothing of a
# body that uses it: `(lambda x. g x - g x)` named as the constant 3
# keeps the law, and the valid goal `(select … 5) = 0` is false there.
let LG = b"(set-logic ALL)(declare-fun g (Int) Int)(assert (not (= (select (lambda ((x Int)) (- (g x) (g x))) 5) 0)))(assert (not false))(check-sat)"

fn lambda_three -> m : m~Model
    let b = NOTHING
    let lambda = \_ _ _ _ _ -> Some 0
    let select = \_ _ _ -> Some (Integer 3)
    Model b.funs select b.const b.store b.sum lambda b.array_in b.differ b.div_zero b.mod_zero b.nth_out b.wrong_sel b.domain b.fuel

fn lg_body -> t : t~Term
    let gx = App (term.Fun 0) [Var 0]
    App (Prim term.Sub) [gx, gx]

lemma lambda_law_unknown_function
    ensures model.lambda_law (context LG) lambda_three II [] [] Int lg_body (Integer 5)
lemma lambda_unknown_function_goal_false
    ensures model.holds (context LG) lambda_three (fact LG 0)

# `refutes` rests on the termination marks: `g x = g x + 1` has no
# solution, so a context with it has no model (SMT-LIB 2.6, §4.2.3), but
# marked terminating and never called it is not looked at.
let NT = b"(set-logic ALL)(define-fun-rec g ((x Int)) Int (+ (g x) 1))(declare-const y Int)(assert (= y 1))(assert (not false))(check-sat)"

fn nt_refuted -> r : r~Bool
    match query NT
        Some q ->
            match models.marked q.context
                Ok c  -> model.refutes c q.goal (with_x (Integer 1))
                Err _ -> False
        None   -> False

lemma refutes_unread_nonterminating
    ensures nt_refuted

# ── An answer to a query that asks for a core ────────────────────────────────

# After `sat`, Z3 answers `(get-unsat-core)` with an error line saying
# where the command ends, and only that line is dropped before the values
# are read.
let CORE_QUERY = b"(set-option :produce-unsat-cores true)\n(check-sat)\n(get-unsat-core)\n(get-value (x))\n"

lemma core_error_line
    ensures answer.core_error CORE_QUERY == Some b"(error \"line 3 column 15: unsat core is not available\")"
lemma core_error_dropped
    ensures answer.without_core_error b"sat\n(error \"line 3 column 15: unsat core is not available\")\n((x 3))" CORE_QUERY
          == b"sat\n((x 3))"
lemma core_error_other_line_kept
    ensures answer.without_core_error b"sat\n(error \"line 9 column 15: unsat core is not available\")\n((x 3))" CORE_QUERY
          == b"sat\n(error \"line 9 column 15: unsat core is not available\")\n((x 3))"
lemma other_error_kept
    ensures answer.without_core_error b"sat\n(error \"line 3 column 15: unknown constant y\")\n((x 3))" CORE_QUERY
          == b"sat\n(error \"line 3 column 15: unknown constant y\")\n((x 3))"

# ── A value of every sort ────────────────────────────────────────────────────

# Every closed term of a context has a sort with a value, in every model
# whose arrays include the constant arrays `konst` names.
lemma term_sort_has_value c m konst t s : c~Context, m~Model, konst~(Sort -> Value -> Option Nat), t~Term, s~Sort,
                                          term.sort_of (term.signature c) [] t == Ok s,
                                          constants: forall i w v : i~Sort, w~Sort, v~Value,
                                          term.sort_ok (term.signature c) 0 (Arr i w) and model.of_sort c m w v
                                          implies model.konst_in m (Arr i w) (konst (Arr i w) v)
    ensures model.sort_value c m s (model.value_of (term.signature c) konst s)
    proof
        have term.sort_of_ok c [] t s
        have model.value_of_sort c m konst s

# Every constant array named `0`.
fn zero_konst s v -> r : s~Sort, v~Value, r~Option Nat
    Some 0

# Where `0` names an array at every array sort of the context, `zero_konst`
# names arrays of the model: `value_of_sort`'s premise.
lemma zero_constants c m : c~Context, m~Model,
                           zero: forall a : a~Sort, term.sort_ok (term.signature c) 0 a implies m.array_in a 0
    ensures forall i w v : i~Sort, w~Sort, v~Value,
                           term.sort_ok (term.signature c) 0 (Arr i w) and model.of_sort c m w v
                           implies model.konst_in m (Arr i w) (zero_konst (Arr i w) v)
    proof
        have zero (Arr i w)
        have model.konst_in_def m (Arr i w) (zero_konst (Arr i w) v)

# In such a model every sort with no parameter free has a value, which
# `value_of` gives: the premise discharged, the conclusion used.
lemma zero_array_value c m s : c~Context, m~Model, s~Sort, closed: term.sort_ok (term.signature c) 0 s,
                               zero: forall a : a~Sort, term.sort_ok (term.signature c) 0 a implies m.array_in a 0
    ensures model.value_of (term.signature c) zero_konst s != None
    proof
        have zero_constants c m
        have model.value_of_sort c m zero_konst s
        have model.sort_value_def c m s (model.value_of (term.signature c) zero_konst s)

# A datatype with a parameter, an array of it and an uninterpreted sort in
# its one constructor: its kept witness at `Int` is `box 0 ((as const …) 0)
# U!val!0`, a value of `(Box Int)` in the normal forms' model, whose `konst`
# is `model.const_array`.
let BOX = b"(set-logic ALL)\n(declare-sort U 0)\n(declare-datatypes ((Box 1)) ((par (T) ((box (item T) (cells (Array Int T)) (tag U))))))\n(declare-const b (Box Int))\n(assert (not false))\n(check-sat)\n"

fn box_konst s v -> r : s~Sort, v~Value, r~Option Nat
    match model.const_array (term.signature (context BOX)) (\_ _ -> Countable) s v
        Some (ArrayElem k) -> Some k
        _                  -> None

let BOX_MODEL = model.normal_arrays (term.signature (context BOX)) NOTHING

let BOX_SORT = term.Data 0 [Int]

# Whether `r` is `box 0 a (Element 0)` for an array `a`.
fn box_shaped r -> b : r~Option Value, b~Bool
    match r
        Some (Constructed 0 [Integer 0, ArrayElem _, Element 0]) -> True
        _                                                        -> False

lemma box_sort_ok
    ensures term.sort_ok (term.signature (context BOX)) 0 BOX_SORT
lemma box_witness_shape
    ensures box_shaped (model.value_of (term.signature (context BOX)) box_konst BOX_SORT)
lemma box_witness_of_sort
    ensures model.sort_value (context BOX) BOX_MODEL BOX_SORT (model.value_of (term.signature (context BOX)) box_konst BOX_SORT)

# ── The normal forms' laws, from another module ─────────────────────────────

# What `normal_arrays` keeps, and that every closed sort has a value in it,
# are usable here, where `normal_arrays` and `of_sort` are sealed.
lemma normal_keeps_domain sig m : sig~term.Sig, m~Model
    ensures (model.normal_arrays sig m).domain == m.domain
    proof
        have model.normal_arrays_is sig m Int 0 0 [] 0 0 0 [] (Truth True)

lemma normal_int_value c m : c~Context, m~Model
    ensures model.sort_value c (model.normal_arrays (term.signature c) m) Int (model.value_of (term.signature c) (model.normal_arrays (term.signature c) m).const Int)
    proof
        have model.normal_sort_value c m Int

# ── Where the normal forms can store ─────────────────────────────────────────

# `storable` is sealed: here it is tested, not proved. An index of `Int`
# or `Bool` is storable; a datatype index, or an array of `Bool`s, isn't.
let NO_SIG = term.signature (context X)

lemma storable_int_index
    ensures model.storable NO_SIG (\_ _ -> Countable) (Arr Int Int)
lemma storable_bool_index
    ensures model.storable NO_SIG (\_ _ -> Countable) (Arr Bool Int)
lemma not_storable_datatype_index
    ensures not (model.storable NO_SIG (\_ _ -> Countable) (Arr (Data 0 []) Int))
lemma not_storable_array_index
    ensures not (model.storable NO_SIG (\_ _ -> Countable) (Arr (Arr Int Bool) Int))

# A store is an array wherever `storable` says the normal forms can store:
# a module that can't prove `storable` branches on it.
lemma store_where_storable c m s k j x : c~Context, m~Model, s~Sort, k~Nat, j~Value, x~Value
    ensures model.storable (term.signature c) m.domain s implies model.gives_store c (model.normal_arrays (term.signature c) m) s k j x
    proof
        if model.storable (term.signature c) m.domain s then have model.normal_store_total c m s k j x else auto

# `eval_of_sort` and `eval_constructed`, used from outside `smt.model`: a
# term of a datatype with a value has one of its constructors' values,
# with that constructor's fields.
lemma of_its_sort c m t s v : c~Context, m~Model, t~Term, s~Sort, v~Value,
                              term.sort_of (term.signature c) [] t == Ok s, model.eval c m t == Ok v
    ensures model.of_sort c m s v
    proof
        have model.eval_of_sort c m t s v

lemma constructed c m t d args v : c~Context, m~Model, t~Term, d~Nat, args~List Sort, v~Value,
                                   term.sort_of (term.signature c) [] t == Ok (Data d args), model.eval c m t == Ok v
    ensures match v
        Constructed k fs ->
            match term.ctor (term.signature c) d k
                Some con -> len fs == len con.fields
                None     -> False
        _                -> False
    proof
        have model.eval_constructed c m t d args v

# A constructor application's value has each argument's value as its
# field: `con_meaning` and `evals_nth`, as `smt.cert`'s `SelCon` uses them.
lemma field_value c m d k args xs w j x : c~Context, m~Model, d~Nat, k~Nat, args~List Sort, xs~List Term, w~Value, j~Nat,
                                          x~Term, model.eval c m (App (Con d k args) xs) == Ok w,
                                          term.element j xs == Some x
    ensures match w
        Constructed _ vs ->
            match term.element j vs
                Some v -> model.eval c m x == Ok v
                None   -> False
        _                -> False
    proof
        have model.con_meaning c m d k args xs w
        match w
            Constructed _ vs -> have model.evals_nth c m xs vs j x

# A model whose answers the premise rests on: a function's value (`f 1`), a
# sequence's (`xs`), a selector at another constructor's value
# (`wrong_sel`) and `seq.nth` out of range (`nth_out`); and one answer of
# the wrong sort (`f 2`, an `Int` for an `(L Int)`), which `eval` rejects
# (`WrongSort`), so the lemmas say nothing of it.
let DT = b"(set-logic ALL)(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))(declare-fun f (Int) (L Int))(declare-const xs (Seq (L Int)))(assert (= (f 1) (f 2)))(assert (= (hd (as nil (L Int))) (hd (seq.nth xs 5))))(assert (not false))(check-sat)"

let DT_NIL = Constructed 0 []
let DT_ONE = Constructed 1 [Integer 1, DT_NIL]

fn answers f args -> r : f~Nat, args~List Value, r~Option Value
    match (f, args)
        (0, [Integer 1]) -> Some DT_ONE
        (0, [Integer 2]) -> Some (Integer 5)
        (1, [])          -> Some (Sequence [DT_NIL])
        _                -> None

let ANSWERS = model.without_arrays answers (\_ -> None) (\_ -> None) (\_ _ _ -> Some DT_NIL) (\_ _ _ _ _ -> Some (Integer 7)) (\_ _ -> Countable) 10

# The two sides of `src`'s `k`-th fact, an equality.
fn sides src k -> r : src~Bytes, k~Nat, r~(Term, Term)
    match fact src k
        App (Prim Eq) [a, b] -> (a, b)
        _                    -> (App (Boolean False) [], App (Boolean False) [])

fn first_arg t -> r : t~Term, r~Term
    match t
        App _ (a :: _) -> a
        _              -> t

# `t`'s value in `ANSWERS`, and whether it is of `t`'s sort.
fn sorted_value src t -> r : src~Bytes, t~Term, r~Option (Value, Bool)
    let c = context src
    match (term.sort_of (term.signature c) [] t, model.eval c ANSWERS t)
        (Ok s, Ok v) -> Some (v, model.of_sort c ANSWERS s v)
        _            -> None

let F1 = (\(a, _) -> a) (sides DT 0)
let F2 = (\(_, b) -> b) (sides DT 0)
let WRONG_SEL = (\(a, _) -> a) (sides DT 1)
let NTH_OUT = first_arg ((\(_, b) -> b) (sides DT 1))
lemma answer_function_of_sort
    ensures sorted_value DT F1 == Some (DT_ONE, True)
lemma answer_wrong_sel_of_sort
    ensures sorted_value DT WRONG_SEL == Some (Integer 7, True)
lemma answer_nth_out_of_sort
    ensures sorted_value DT NTH_OUT == Some (DT_NIL, True)
lemma answer_wrong_sort_rejected
    ensures model.eval (context DT) ANSWERS F2 == Err WrongSort

# ── The base completion, with a wrong-sorted answer ──────────────────────────

# `g` is declared `Int -> Int`; the model answers `true` for it everywhere,
# a value of the wrong sort. In `normal_arrays` that answer is no value
# (`WrongSort`), so `f`, which reads `g`, has none; in the base completion
# `g` answers `0` instead, so `f` unfolds, and termination isn't made
# vacuous by the wrong-sorted answer.
let WS = b"(set-logic ALL)(declare-fun g (Int) Int)(define-fun f ((x Int)) Int (+ (g x) 1))(assert (= (f 1) 1))(assert (not false))(check-sat)"

let WRONG = model_with (\_ _ -> Some (Truth True)) NO_ARRAYS (\_ _ -> Countable) 10

fn ws_f -> n : n~Nat
    let (f, _) = def_at WS 0
    f

lemma wrong_answer_no_value_normal
    ensures model.eval_unfolding (context WS) (model.normal_arrays (term.signature (context WS)) WRONG) (fact WS 0) == Err WrongSort
lemma wrong_answer_unfolds_within
    ensures model.unfolds_within (context WS) WRONG ws_f [Integer 1] 1
lemma wrong_answer_unfolded_as_zero
    ensures model.unfolded (context WS) WRONG ws_f [Integer 1] 1 == Ok (Integer 1)
lemma wrong_answer_base_completion
    ensures model.eval_unfolding (context WS) (model.completed_base (context WS) WRONG) (fact WS 0) == Ok (Truth True)
# Not at an argument of the wrong sort, and not for a declared function.
lemma unfolds_not_wrong_sort_argument
    ensures not (model.unfolds_within (context WS) WRONG ws_f [Truth True] 5)
lemma unfolds_not_declared_function
    ensures not (model.unfolds_within (context WS) WRONG 0 [Integer 1] 5)

# ── The base completion: kept and replaced answers, levels ──────────────────

# `g` answers `1` at `1`, of its sort, kept; and `true` at `2`, replaced by
# `0`. `div`, `seq.nth` out of range and a selector at another constructor
# get no answer from the model, and one from the completion. `inc` calls
# only `g`, `twice` calls `inc`, and `down` calls itself.
let K = b"(set-logic ALL)(declare-datatypes ((P 0)) (((pa (pa_x Int)) (pb))))(declare-fun g (Int) Int)(declare-const xs (Seq Int))(define-fun inc ((x Int)) Int (+ (g x) 1))(define-fun twice ((x Int)) Int (+ (inc x) (inc x)))(define-fun-rec down ((n Int)) Int (ite (<= n 0) 0 (down (- n 1))))(assert (= (g 1) 1))(assert (= (g 2) 0))(assert (= (div 5 0) 0))(assert (= (seq.nth xs 5) 0))(assert (= (pa_x pb) 0))(assert (= (twice 1) 4))(assert (= (down 3) 0))(assert (not false))(check-sat)"

fn k_answers f vs -> r : f~Nat, vs~List Value, r~Option Value
    match (f, vs)
        (0, [Integer 1]) -> Some (Integer 1)
        (0, [Integer 2]) -> Some (Truth True)
        (1, [])          -> Some (Sequence [Integer 1])
        _                -> None

let KM = model_with k_answers NO_ARRAYS (\_ _ -> Countable) 10

# `K` with `down` marked terminating.
fn k_marked -> c : c~Context
    marked K

fn k_normal -> m : m~Model
    model.normal_arrays (term.signature k_marked) KM

fn k_base -> m : m~Model
    model.completed_base k_marked KM

fn k_def i -> n : i~Nat, n~Nat
    let (n, _) = def_at K i
    n

# The kept answer: the same in `normal_arrays` and the completion.
lemma kept_answer_normal
    ensures model.eval_unfolding k_marked k_normal (fact K 0) == Ok (Truth True)
lemma kept_answer_base
    ensures model.eval_unfolding k_marked k_base (fact K 0) == Ok (Truth True)
# The replaced one: of the wrong sort in `normal_arrays`, `0` in the
# completion.
lemma replaced_answer_normal
    ensures model.eval_unfolding k_marked k_normal (fact K 1) == Err WrongSort
lemma replaced_answer_base
    ensures model.eval_unfolding k_marked k_base (fact K 1) == Ok (Truth True)
# `div`, `seq.nth` out of range and the selector: not given, then `0`.
lemma div_zero_normal_not_given
    ensures model.eval_unfolding k_marked k_normal (fact K 2) == Err (NotGiven (Prim Div))
lemma div_zero_base_completed
    ensures model.eval_unfolding k_marked k_base (fact K 2) == Ok (Truth True)
lemma nth_out_normal_not_given
    ensures model.eval_unfolding k_marked k_normal (fact K 3) == Err (NotGiven (Prim SeqNth))
lemma nth_out_base_completed
    ensures model.eval_unfolding k_marked k_base (fact K 3) == Ok (Truth True)
lemma wrong_sel_normal_not_given
    ensures model.eval_unfolding k_marked k_normal (fact K 4) == Err (NotGiven (Sel 0 0 0))
lemma wrong_sel_base_completed
    ensures model.eval_unfolding k_marked k_base (fact K 4) == Ok (Truth True)

# The refinement, used from here at the term that reads the kept answer,
# whose premise the first check above shows.
lemma kept_refines v : v~Value, model.eval_unfolding k_marked k_normal (fact K 0) == Ok v
    ensures model.eval_unfolding k_marked k_base (fact K 0) == Ok v
    proof
        have model.completed_base_refines k_marked KM (fact K 0) v

# What the completion keeps, used from here.
lemma k_base_keeps s a : s~Sort, a~Nat
    ensures k_base.fuel == KM.fuel and k_base.domain == KM.domain and k_base.array_in s a == k_normal.array_in s a
    proof
        have model.completed_base_is k_marked KM s a 0 (Integer 0) (Integer 0) (Integer 0) (Integer 0) [] [] Int (App (Num 0) [])

# Levels: `inc` calls no definition, so it unfolds at level 0; `twice`
# calls `inc`, so not at level 0 and at level 1; `down 3` calls itself
# three times, so not at level 2 and at level 3.
lemma inc_unfolds_level_zero
    ensures model.unfolded k_marked KM (k_def 0) [Integer 1] 0 == Ok (Integer 2)
lemma twice_not_level_zero
    ensures not (model.unfolds_within k_marked KM (k_def 1) [Integer 1] 0)
lemma twice_unfolds_level_one
    ensures model.unfolded k_marked KM (k_def 1) [Integer 1] 1 == Ok (Integer 4)
lemma down_not_level_two
    ensures not (model.unfolds_within k_marked KM (k_def 2) [Integer 3] 2)
lemma down_unfolds_level_three
    ensures model.unfolded k_marked KM (k_def 2) [Integer 3] 3 == Ok (Integer 0)
# Unmarked, `down` isn't run: the evaluator's reason.
lemma down_unmarked_not_terminating
    ensures model.unfolded (context K) KM (k_def 2) [Integer 3] 3 == Err NotTerminating
# The completion's answers at levels: `twice 2` reads the replaced one.
lemma twice_reads_replaced_answer
    ensures model.unfolded k_marked KM (k_def 1) [Integer 2] 1 == Ok (Integer 2)

# More levels keep the value, used from here: `unfolded`'s value gives
# `unfolds_within` (transparent), and back.
lemma twice_more l : l~Nat, 1 <= l, model.unfolded k_marked KM (k_def 1) [Integer 1] 1 == Ok (Integer 4)
    ensures model.unfolded k_marked KM (k_def 1) [Integer 1] l == Ok (Integer 4)
    proof
        have model.unfolds_within_more k_marked KM (k_def 1) [Integer 1] 1 l

lemma down_more l : l~Nat, 3 <= l, model.unfolded k_marked KM (k_def 2) [Integer 3] 3 == Ok (Integer 0)
    ensures model.unfolds_within k_marked KM (k_def 2) [Integer 3] l
    proof
        have model.unfolds_within_more k_marked KM (k_def 2) [Integer 3] 3 l

# ── `buildable`: a fact's store; the completed model ────────────────────────

# `f` never reads its argument, so unfolding gives the fact a value even
# where the store in it has none: with `U` `Unsized`, the normal forms
# have no store at `U`. In the meaning `f`'s argument, and so the fact,
# then has no value, so `refutes` refuses the fact (`buildable`). With `U`
# `Countable` the store has a normal form, and the query is refuted. The
# model gives `u`, and the array stored into is a constant one, so the
# store is all that has no value.
let IGNORED = b"(set-logic ALL)(declare-sort U 0)(declare-const u U)(define-fun f ((x (Array U Int))) Int 0)(assert (= (f (store ((as const (Array U Int)) 0) u 1)) 0))(assert (not false))(check-sat)"

fn u_given domain -> m : domain~(Nat -> List Sort -> Domain), m~Model
    model_with (constant (Element 0)) NO_ARRAYS domain 10

fn ig_normal m -> n : m~Model, n~Model
    model.normal_arrays (term.signature (context IGNORED)) m

lemma ignored_store_unfolds
    ensures model.eval_unfolding (context IGNORED) (ig_normal (u_given (\_ _ -> Unsized))) (fact IGNORED 0) == Ok (Truth True)
lemma ignored_store_unsized_not_buildable
    ensures not (model.buildable (context IGNORED) (u_given (\_ _ -> Unsized)) (fact IGNORED 0))
lemma ignored_store_unsized_not_refuted
    ensures not (model.refutes (context IGNORED) (goal IGNORED) (u_given (\_ _ -> Unsized)))
lemma ignored_store_unsized_completed_no_value
    ensures model.eval (context IGNORED) (model.completed (context IGNORED) (u_given (\_ _ -> Unsized)) (\_ _ -> 1)) (fact IGNORED 0) == Err (NotGiven (Prim term.Store))
lemma ignored_store_countable_buildable
    ensures model.buildable (context IGNORED) (u_given (\_ _ -> Countable)) (fact IGNORED 0)
lemma ignored_store_countable_refuted
    ensures model.refutes (context IGNORED) (goal IGNORED) (u_given (\_ _ -> Countable))
lemma ignored_store_countable_completed_holds
    ensures model.eval (context IGNORED) (model.completed (context IGNORED) (u_given (\_ _ -> Countable)) (\_ _ -> 1)) (fact IGNORED 0) == Ok (Truth True)

# The same store in the goal: refused where `U` is `Unsized`, refuted where
# it is `Countable`.
let GOAL_STORE = b"(set-logic ALL)(declare-sort U 0)(declare-const u U)(assert (not (= (select (store ((as const (Array U Int)) 0) u 1) u) 0)))(check-sat)"

lemma goal_store_unsized_not_buildable
    ensures not (model.buildable (context GOAL_STORE) (u_given (\_ _ -> Unsized)) (goal GOAL_STORE))
lemma goal_store_unsized_not_refuted
    ensures not (model.refutes (context GOAL_STORE) (goal GOAL_STORE) (u_given (\_ _ -> Unsized)))
lemma goal_store_countable_buildable
    ensures model.buildable (context GOAL_STORE) (u_given (\_ _ -> Countable)) (goal GOAL_STORE)
lemma goal_store_countable_refuted
    ensures model.refutes (context GOAL_STORE) (goal GOAL_STORE) (u_given (\_ _ -> Countable))

# A `lambda` is never buildable; a term without one or a store is.
lemma lambda_fact_not_buildable
    ensures not (model.buildable (context LAM_FACT) NOTHING (fact LAM_FACT 0))
lemma lambda_goal_not_buildable
    ensures not (model.buildable (context LAM_GOAL) NOTHING (goal LAM_GOAL))
lemma plain_goal_buildable
    ensures model.buildable (context NO_LAM) NOTHING (goal NO_LAM)
lemma plain_fact_buildable_unsized
    ensures model.buildable (context X) UNSIZED (fact X 0)

# ── `defs_array_free`: a definition that computes with an array ─────────────

# `refutes` refuses a definition with a subterm, a variable included, whose
# sort contains an array sort: at an array sort `completed_base` has fewer
# values than SMT-LIB. Each query gives `x`, says `x` is 1 and asks
# `false`, so with `X_IS_1` only the definition can make `refutes` false.
fn with_def def -> src : def~Bytes, src~Bytes
    b"(set-logic ALL)(declare-datatypes ((D 0)) (((da) (db))))(declare-const x Int)" ++ def ++ b"(assert (= x 1))(assert (not false))(check-sat)"

# Reads an array at an `Opaque` index sort: ends at every constant array.
let READS_OPAQUE = with_def b"(define-fun-rec g ((a (Array D Int))) Int (ite (= (select a da) (select a db)) 0 (+ 1 (g a))))"
# Reads an array at `Int`: ends at every array with finitely many stores.
let READS_INT = with_def b"(define-fun-rec g ((a (Array Int Int)) (i Int)) Int (ite (= (select a i) (select a (+ i 1))) 0 (let ((y (g a (+ i 1)))) (+ (* y y) 1))))"
let SELECT_DECLARED = with_def b"(declare-const k (Array D Int))(define-fun h ((y Int)) Int (select k da))"
let THROUGH_FIELD = with_def b"(declare-datatypes ((R 0)) (((mk (arr (Array D Int))))))(define-fun h ((r R)) Int (ite (is-mk r) 0 1))"
let ARRAYS_EQUAL = with_def b"(declare-const k1 (Array D Int))(declare-const k2 (Array D Int))(define-fun h ((y Int)) Bool (= k1 k2))"
let SELECT_INT = with_def b"(define-fun h ((a (Array Int Int))) Int (select a 0))"
# An array parameter the body never mentions can't change what it gives.
let UNUSED = with_def b"(define-fun h ((b Bool) (a (Array D Int))) Int (ite b 0 1))"
let NO_ARRAY = with_def b"(define-fun h ((y Int)) Int (+ y 1))"
# An array met only in a `let`'s binding, and as a `let`-bound variable.
let LET_BINDING = with_def b"(define-fun h ((y Int)) Int (let ((a ((as const (Array Int Int)) y))) y))"
let LET_VARIABLE = with_def b"(define-fun h ((y Int)) Int (let ((a ((as const (Array Int Int)) y))) (select a 0)))"
# A recursive definition without arrays, marked terminating: refuted.
let RECURSIVE = with_def b"(define-fun-rec r ((y Int)) Int (ite (<= y 0) 0 (r (- y 1))))"

lemma reads_opaque_not_array_free
    ensures not (model.defs_array_free (context READS_OPAQUE))
lemma reads_int_not_array_free
    ensures not (model.defs_array_free (context READS_INT))
lemma select_declared_not_array_free
    ensures not (model.defs_array_free (context SELECT_DECLARED))
lemma through_field_not_array_free
    ensures not (model.defs_array_free (context THROUGH_FIELD))
lemma arrays_equal_not_array_free
    ensures not (model.defs_array_free (context ARRAYS_EQUAL))
lemma select_int_not_array_free
    ensures not (model.defs_array_free (context SELECT_INT))
lemma let_binding_not_array_free
    ensures not (model.defs_array_free (context LET_BINDING))
lemma let_variable_not_array_free
    ensures not (model.defs_array_free (context LET_VARIABLE))
lemma refutes_not_select_int
    ensures not (model.refutes (context SELECT_INT) (goal SELECT_INT) X_IS_1)
# Marked terminating, so that only the arrays make `refutes` false.
lemma refutes_not_reads_opaque
    ensures not (model.refutes (marked READS_OPAQUE) (goal READS_OPAQUE) X_IS_1)
lemma refutes_not_reads_int
    ensures not (model.refutes (marked READS_INT) (goal READS_INT) X_IS_1)
lemma refutes_recursive_without_arrays
    ensures model.refutes (marked RECURSIVE) (goal RECURSIVE) X_IS_1
lemma unused_array_param_array_free
    ensures term.defs (context UNUSED) != [] and model.defs_array_free (context UNUSED)
lemma refutes_unused_array_param
    ensures model.refutes (context UNUSED) (goal UNUSED) X_IS_1
lemma no_array_def_array_free
    ensures term.defs (context NO_ARRAY) != [] and model.defs_array_free (context NO_ARRAY)
lemma refutes_no_array_def
    ensures model.refutes (context NO_ARRAY) (goal NO_ARRAY) X_IS_1

# `array_free` looks through sequences and datatypes' fields, at their
# arguments; an uninterpreted sort, and a datatype at an argument no field
# uses, are array-free whatever their arguments; a `Param` is refused.
let LIST = b"(set-logic ALL)(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))(assert (not false))(check-sat)"
let OPT = b"(set-logic ALL)(declare-datatypes ((Opt 1)) ((par (T) ((none) (some (val T))))))(assert (not false))(check-sat)"
let PHANTOM = b"(set-logic ALL)(declare-datatypes ((Ph 1)) ((par (T) ((ph (n Int))))))(assert (not false))(check-sat)"
let APPLIED = b"(set-logic ALL)(declare-sort P 1)(assert (not false))(check-sat)"
# A mutually recursive pair, the array in the second.
let PAIR = b"(set-logic ALL)(declare-datatypes ((A 0) (B 0)) (((a0) (a1 (ab B))) ((b0) (b1 (barr (Array Int Int))))))(assert (not false))(check-sat)"
# `T1 = m1 T2 T2`, …, `T20 = m20 Int Int`: each walked once, not once per
# route (2^20 routes).
let DIAMOND = b"(set-logic ALL)(declare-datatypes ((T20 0)) (((m20 (a20 Int) (b20 Int)))))(declare-datatypes ((T19 0)) (((m19 (a19 T20) (b19 T20)))))(declare-datatypes ((T18 0)) (((m18 (a18 T19) (b18 T19)))))(declare-datatypes ((T17 0)) (((m17 (a17 T18) (b17 T18)))))(declare-datatypes ((T16 0)) (((m16 (a16 T17) (b16 T17)))))(declare-datatypes ((T15 0)) (((m15 (a15 T16) (b15 T16)))))(declare-datatypes ((T14 0)) (((m14 (a14 T15) (b14 T15)))))(declare-datatypes ((T13 0)) (((m13 (a13 T14) (b13 T14)))))(declare-datatypes ((T12 0)) (((m12 (a12 T13) (b12 T13)))))(declare-datatypes ((T11 0)) (((m11 (a11 T12) (b11 T12)))))(declare-datatypes ((T10 0)) (((m10 (a10 T11) (b10 T11)))))(declare-datatypes ((T9 0)) (((m9 (a9 T10) (b9 T10)))))(declare-datatypes ((T8 0)) (((m8 (a8 T9) (b8 T9)))))(declare-datatypes ((T7 0)) (((m7 (a7 T8) (b7 T8)))))(declare-datatypes ((T6 0)) (((m6 (a6 T7) (b6 T7)))))(declare-datatypes ((T5 0)) (((m5 (a5 T6) (b5 T6)))))(declare-datatypes ((T4 0)) (((m4 (a4 T5) (b4 T5)))))(declare-datatypes ((T3 0)) (((m3 (a3 T4) (b3 T4)))))(declare-datatypes ((T2 0)) (((m2 (a2 T3) (b2 T3)))))(declare-datatypes ((T1 0)) (((m1 (a1 T2) (b1 T2)))))(assert (not false))(check-sat)"
# `N A` has a field `N (N A)`: infinitely many sorts, so the walk runs out
# of steps and refuses, though no value holds an array.
let NONREGULAR = b"(set-logic ALL)(declare-datatypes ((N 1)) ((par (A) ((nnil) (ncons (h A) (t (N (N A))))))))(assert (not false))(check-sat)"

fn sig_of src -> sig : src~Bytes, sig~term.Sig
    term.signature (context src)

fn seqs n s -> r : n~Nat, s~Sort, r~Sort
    if n == 0 then s else Seq (seqs (n - 1) s)

lemma array_free_int
    ensures model.array_free (sig_of NO_ARRAY) Int
lemma array_free_not_array
    ensures not (model.array_free (sig_of NO_ARRAY) (Arr Int Int))
lemma array_free_not_seq_of_array
    ensures not (model.array_free (sig_of NO_ARRAY) (Seq (Arr (Data 0 []) Int)))
lemma array_free_not_through_field
    ensures not (model.array_free (sig_of THROUGH_FIELD) (Data 1 []))
lemma array_free_list
    ensures len (sig_of LIST).datatypes == 1 and model.array_free (sig_of LIST) (Data 0 [])
lemma array_free_opt_int
    ensures len (sig_of OPT).datatypes == 1 and model.array_free (sig_of OPT) (Data 0 [Int])
lemma array_free_not_opt_array
    ensures not (model.array_free (sig_of OPT) (Data 0 [Arr Int Int]))
lemma array_free_phantom_argument
    ensures len (sig_of PHANTOM).datatypes == 1 and model.array_free (sig_of PHANTOM) (Data 0 [Arr Int Int])
lemma array_free_uninterpreted_argument
    ensures len (sig_of APPLIED).sorts == 1 and model.array_free (sig_of APPLIED) (Unin 0 [Arr Int Int])
lemma array_free_not_mutual_pair
    ensures len (sig_of PAIR).datatypes == 2 and not (model.array_free (sig_of PAIR) (Data 0 []))
lemma array_free_diamond_once
    ensures len (sig_of DIAMOND).datatypes == 20 and model.array_free (sig_of DIAMOND) (Data 19 [])
lemma array_free_not_nonregular
    ensures len (sig_of NONREGULAR).datatypes == 1 and not (model.array_free (sig_of NONREGULAR) (Data 0 [Int]))
lemma array_free_not_param
    ensures not (model.array_free (sig_of NO_ARRAY) (Param 0))
# Each `Seq` and the `Int` is a step: 1024 steps for 1023 `Seq`s, the
# bound, and one more for 1024.
lemma array_free_seqs_at_bound
    ensures model.array_free (sig_of NO_ARRAY) (seqs 1023 Int)
lemma array_free_not_seqs_past_bound
    ensures not (model.array_free (sig_of NO_ARRAY) (seqs 1024 Int))

# The completed model of `K`: each definition answers its body's value
# within `fuel_of`'s levels, here 3 at every call, and the rest of the
# base completion's answers are kept. (3 levels don't meet `terminates`:
# `down` at a large argument needs more. The checks below don't ask it.)
fn def_axiom src i -> a : src~Bytes, i~Nat, a~Axiom
    let (n, d) = def_at src i
    model.definition_axiom n d

fn k_completed -> m : m~Model
    model.completed k_marked KM (\_ _ -> 3)

lemma completed_inc
    ensures k_completed.funs (k_def 0) [Integer 1] == Some (Integer 2)
lemma completed_twice
    ensures k_completed.funs (k_def 1) [Integer 1] == Some (Integer 4)
lemma completed_down
    ensures k_completed.funs (k_def 2) [Integer 3] == Some (Integer 0)
lemma completed_keeps_base
    ensures k_completed.funs 0 [Integer 2] == k_base.funs 0 [Integer 2]
# Every fact holds in it, read as the model gives it (`AsGiven`).
lemma completed_holds_all_facts
    ensures model.holds_all k_marked k_completed (facts K)
# Each definition's equation, at a value of its parameter.
lemma completed_twice_equation
    ensures model.holds_at k_marked k_completed (def_axiom K 1) [Integer 1]
lemma completed_down_equation
    ensures model.holds_at k_marked k_completed (def_axiom K 2) [Integer 3]

# The four lemmas about `completed`, used from here, where `completed` is
# sealed. In a proof the prover doesn't run `refutes`, `buildable`,
# `sort_of`, `eval_unfolding` or `term.defs` at a closed term, so each
# lemma takes what it needs of those as premises, which `check`s show.
#
# A context without definitions: `terminates` asks nothing, and is proved
# (`completed_defines` says nothing there).
let NO_DEF = b"(set-logic ALL)(declare-const x Int)(assert (= x 1))(assert (not false))(check-sat)"

let X_IS_1 = with_x (Integer 1)

fn no_def_c -> c : c~Context
    context NO_DEF

fn fuel_one n vs -> k : n~Nat, vs~List Value, k~Nat
    1

lemma no_def_has_no_defs
    ensures term.defs no_def_c == []
lemma no_def_refuted
    ensures model.refutes no_def_c (goal NO_DEF) X_IS_1
lemma no_def_fact_buildable
    ensures model.buildable no_def_c X_IS_1 (fact NO_DEF 0)
lemma no_def_fact_bool
    ensures term.sort_of (term.signature no_def_c) [] (fact NO_DEF 0) == Ok Bool
lemma no_def_fact_true
    ensures model.eval_unfolding no_def_c (model.normal_arrays (term.signature no_def_c) X_IS_1) (fact NO_DEF 0) == Ok (Truth True)

lemma no_def_completed n d vs r : n~Nat, d~Def, vs~List Value, r~model.Read, term.defs no_def_c == [],
                                  model.refutes no_def_c (goal NO_DEF) X_IS_1, model.buildable no_def_c X_IS_1 (fact NO_DEF 0),
                                  term.sort_of (term.signature no_def_c) [] (fact NO_DEF 0) == Ok Bool,
                                  model.eval_unfolding no_def_c (model.normal_arrays (term.signature no_def_c) X_IS_1) (fact NO_DEF 0) == Ok (Truth True)
    ensures model.gives no_def_c (model.completed no_def_c X_IS_1 fuel_one) r
            and model.has_value no_def_c (model.completed no_def_c X_IS_1 fuel_one) (fact NO_DEF 0)
            and model.holds no_def_c (model.completed no_def_c X_IS_1 fuel_one) (fact NO_DEF 0)
            and (contains (term.defs no_def_c) (n, d)
                 implies model.holds_at no_def_c (model.completed no_def_c X_IS_1 fuel_one) (model.definition_axiom n d) vs)
    proof
        have model.completed_total no_def_c X_IS_1 fuel_one r
        have model.completed_has_value no_def_c X_IS_1 fuel_one (fact NO_DEF 0) Bool
        have model.completed_refines no_def_c X_IS_1 fuel_one (fact NO_DEF 0) (Truth True)
        have model.holds_is no_def_c (model.completed no_def_c X_IS_1 fuel_one) (fact NO_DEF 0)

# A context with a definition, `one`, whose body is a constant. Here
# `terminates` is the lemma's premise, not proved: it is about
# `unfolds_within`, so about `unfolded`, which is sealed outside
# `smt.model`. The `check`s show `unfolds_within` at sample values.
let ONE_DEF = b"(set-logic ALL)(define-fun one ((x Int)) Int 1)(assert (= (one 5) 1))(assert (not false))(check-sat)"

fn one_c -> c : c~Context
    context ONE_DEF

fn one_n -> n : n~Nat
    let (n, _) = def_at ONE_DEF 0
    n

lemma one_unfolds_at_five
    ensures model.unfolds_within one_c NOTHING one_n [Integer 5] 1
lemma one_unfolds_at_zero
    ensures model.unfolds_within one_c NOTHING one_n [Integer 0] 1
lemma one_unfolds_at_negative
    ensures model.unfolds_within one_c NOTHING one_n [Integer (0 - 7)] 1
lemma one_def_refuted
    ensures model.refutes one_c (goal ONE_DEF) NOTHING
lemma one_def_fact_buildable
    ensures model.buildable one_c NOTHING (fact ONE_DEF 0)
lemma one_def_fact_bool
    ensures term.sort_of (term.signature one_c) [] (fact ONE_DEF 0) == Ok Bool
lemma one_def_fact_true
    ensures model.eval_unfolding one_c (model.normal_arrays (term.signature one_c) NOTHING) (fact ONE_DEF 0) == Ok (Truth True)

lemma one_completed n d vs r : n~Nat, d~Def, vs~List Value, r~model.Read, contains (term.defs one_c) (n, d),
                               terminates: (forall n2 d2 vs2 : n2~Nat, d2~Def, vs2~List Value, contains (term.defs one_c) (n2, d2),
                                            model.values_of_sorts one_c (model.completed_base one_c NOTHING) (term.var_sorts d2.params) vs2,
                                            model.unfolds_within one_c NOTHING n2 vs2 (fuel_one n2 vs2)),
                               model.refutes one_c (goal ONE_DEF) NOTHING, model.buildable one_c NOTHING (fact ONE_DEF 0),
                               term.sort_of (term.signature one_c) [] (fact ONE_DEF 0) == Ok Bool,
                               model.eval_unfolding one_c (model.normal_arrays (term.signature one_c) NOTHING) (fact ONE_DEF 0) == Ok (Truth True)
    ensures model.holds_at one_c (model.completed one_c NOTHING fuel_one) (model.definition_axiom n d) vs
            and model.gives one_c (model.completed one_c NOTHING fuel_one) r
            and model.has_value one_c (model.completed one_c NOTHING fuel_one) (fact ONE_DEF 0)
            and model.holds one_c (model.completed one_c NOTHING fuel_one) (fact ONE_DEF 0)
    proof
        have model.completed_defines one_c NOTHING fuel_one (goal ONE_DEF) n d vs
        have model.completed_total one_c NOTHING fuel_one r
        have model.completed_has_value one_c NOTHING fuel_one (fact ONE_DEF 0) Bool
        have model.completed_refines one_c NOTHING fuel_one (fact ONE_DEF 0) (Truth True)
        have model.holds_is one_c (model.completed one_c NOTHING fuel_one) (fact ONE_DEF 0)
