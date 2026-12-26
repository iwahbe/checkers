# cert_checks.ck — `check`s of `smt.cert`: refutations `checks` accepts,
# each changed in one way it must reject (a hint that leaves two literals
# open, a clause number past those added, a last clause that isn't empty,
# an atom that isn't a closed `Bool`, a structure clause that isn't one, a
# chain of equalities that doesn't connect, a linear combination that
# doesn't cancel, a datatype step at the wrong constructor or sort), the
# arithmetic and datatype steps at models, and what `smt.solve` finds (more
# in `solve_checks.ck`). Every `ckc check` of this file runs them.

module cert_checks

import std.collection.list
import smtlib (Query)
import smtlib
import term (Sort, Term, Context, Var, App, Prim, Num, Boolean, Fun, Con, Is, Sel, Eq)
import term
import cert (Refutation, Lit, Fact, NotGoal, Structure, Resolve, Refl, Symm, Trans, Cong, Linear, EqLe, EqGe, Split)
import cert (SelCon, IsCon, Distinct, Inject, Shape, LenNonneg, LenUnit, LenConcat, NthUnit, NthLeft, DivMod, ModNonneg, ModBelow, ModNonnegBy, ModBelowPos, ModBelowNeg,
             MulNonneg, MulNonpos, MulMixed, MulMixedRev, MulAtLeastRight, MulAtLeastLeft,
             IteThen, IteElse, Define)
import cert
import model (Model, Value, Truth, Element, ArrayElem, Countable, Constructed)
import model
import solve (Limits, Proved, GaveUp, Incomplete)
import solve

fn query src -> q : src~Bytes, q~Option Query
    match smtlib.parse src
        Ok x  -> Some x
        Err _ -> None

# Whether `src` reads as a query.
fn parses src -> r : src~Bytes, r~Bool
    match query src
        Some _ -> True
        None   -> False

fn context src -> c : src~Bytes, c~Context
    match query src
        Some q -> q.context
        None   -> term.empty

fn goal src -> t : src~Bytes, t~Term
    match query src
        Some q -> q.goal
        None   -> App (Boolean False) []

fn checks src steps -> r : src~Bytes, steps~List cert.Step, r~Bool
    cert.checks (context src) (goal src) (Refutation steps)

# `p` is the 0th function, `q` the 1st. Facts: `(and p q)`. Goal: `q`.
let AND = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (and p q))(assert (not q))(check-sat)"
let P = App (Fun 0) []
let Q = App (Fun 1) []
let PQ = App (Prim term.And) [P, Q]

# `[p ∧ q]`, `[¬q]`, `[¬(p ∧ q), q]` (clause 2 of the conjunction), then the
# empty clause from 0, 2, 1.
let GOOD = [Fact 0, NotGoal, Structure PQ 2, Resolve [] [0, 2, 1]]

lemma checks_conjunction
    ensures checks AND GOOD
# `checks` accepts nothing for a context with a `forall` inside a formula,
# though the steps are right (`accepted`) and use no such term: in a fact
# they don't cite, an axiom, a definition's body, under a `let` or a
# `lambda`, or the goal.
let ALL_X = b"(forall ((x Int)) (= x x))"
fn with_fact t -> src : t~Bytes, src~Bytes
    b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (and p q))(assert " ++ t ++ b")(assert (not q))(check-sat)"
let UNCITED = with_fact (b"(or p " ++ ALL_X ++ b")")
let UNDER_LET = with_fact (b"(let ((z q)) (or z " ++ ALL_X ++ b"))")
let UNDER_LAMBDA = with_fact (b"(= (select (lambda ((y Int)) " ++ ALL_X ++ b") 0) p)")
let IN_AXIOM = with_fact (b"(forall ((y Int)) (or p " ++ ALL_X ++ b"))")
let IN_DEFINITION = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(define-fun d () Bool " ++ ALL_X
    ++ b")(assert (and p q))(assert (not q))(check-sat)"
lemma checks_rejects_forall_in_uncited_fact
    ensures accepted UNCITED GOOD and not (checks UNCITED GOOD)
lemma checks_rejects_forall_under_let
    ensures accepted UNDER_LET GOOD and not (checks UNDER_LET GOOD)
lemma checks_rejects_forall_under_lambda
    ensures accepted UNDER_LAMBDA GOOD and not (checks UNDER_LAMBDA GOOD)
lemma checks_rejects_forall_in_axiom
    ensures accepted IN_AXIOM GOOD and not (checks IN_AXIOM GOOD)
lemma checks_rejects_forall_in_definition
    ensures accepted IN_DEFINITION GOOD and not (checks IN_DEFINITION GOOD)
# In the goal `(or q (forall …))`: `(and p q)` gives `q`, so the goal.
let IN_GOAL = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (and p q))(assert (not (or q " ++ ALL_X
    ++ b")))(check-sat)"
let IN_GOAL_STEPS = [Fact 0, NotGoal, Structure PQ 2, Structure (goal IN_GOAL) 1, Resolve [] [0, 2, 3, 1]]
lemma checks_rejects_forall_in_goal
    ensures accepted IN_GOAL IN_GOAL_STEPS and not (checks IN_GOAL IN_GOAL_STEPS)
# The hints out of order: clause 2 has two literals open first.
lemma checks_rejects_hints_out_of_order
    ensures not (checks AND [Fact 0, NotGoal, Structure PQ 2, Resolve [] [2, 0, 1]])
# A clause number past those added.
lemma checks_rejects_clause_number_past_end
    ensures not (checks AND [Fact 0, NotGoal, Structure PQ 2, Resolve [] [0, 2, 7]])
# The last clause isn't empty.
lemma checks_rejects_nonempty_last_clause
    ensures not (checks AND [Fact 0, NotGoal, Structure PQ 2])
# No step at all.
lemma checks_rejects_no_steps
    ensures not (checks AND [])
# A clause derived first, then used: `[q]` from 0 and 2, then the empty one.
lemma checks_derived_clause_then_used
    ensures checks AND [Fact 0, NotGoal, Structure PQ 2, Resolve [Lit True Q] [0, 2], Resolve [] [3, 1]]
# A derived clause that doesn't follow: `[p]` from `[¬q]` alone.
lemma checks_rejects_unfounded_derived_clause
    ensures not (checks AND [Fact 0, NotGoal, Structure PQ 2, Resolve [Lit True P] [1], Resolve [] [3, 1]])
# A structure clause that isn't one of the term's: the conjunction has
# clauses 0 to 2.
lemma checks_rejects_structure_clause_past_end
    ensures not (checks AND [Fact 0, NotGoal, Structure PQ 3, Resolve [] [0, 2, 1]])
# An atom that isn't a closed `Bool`: `(= 1 1 1)` has no sort, `1` isn't a
# `Bool`, and `Var 0` isn't closed.
lemma checks_rejects_atom_without_sort
    ensures not (checks AND [Resolve [Lit True (App (Prim Eq) [App (Num 1) [], App (Num 1) [], App (Num 1) []])] []])
lemma checks_rejects_atom_not_bool
    ensures not (checks AND [Resolve [Lit True (App (Num 1) [])] []])
lemma checks_rejects_open_atom
    ensures not (checks AND [Structure (App (Prim term.Not) [Var 0]) 0, Resolve [] [0]])
# A fact that isn't there.
lemma checks_rejects_missing_fact
    ensures not (checks AND [Fact 1, NotGoal, Structure PQ 2, Resolve [] [0, 2, 1]])

# ── Equality ─────────────────────────────────────────────────────────────────

# `f` is the 0th function, `a`, `b`, `c` the 1st to 3rd, all of sort `U`.
let EUF = b"(set-logic ALL)(declare-sort U 0)(declare-fun f (U U) U)(declare-const a U)(declare-const b U)(declare-const c U)"
let A = App (Fun 1) []
let B = App (Fun 2) []
let C = App (Fun 3) []

fn euf facts goal -> src : facts~Bytes, goal~Bytes, src~Bytes
    EUF ++ facts ++ b"(assert (not " ++ goal ++ b"))(check-sat)"

# Transitivity. Facts: `(= a b)`, `(= b c)`. Goal: `(= a c)`.
let CHAIN = euf b"(assert (= a b))(assert (= b c))" b"(= a c)"
let CHAINED = [Fact 0, Fact 1, NotGoal, Trans A B C, Resolve [] [0, 1, 3, 2]]

lemma checks_chain
    ensures checks CHAIN CHAINED
# A wrong chain: `a = c`, `c = b` gives `a = b`, which isn't the goal.
lemma checks_rejects_wrong_chain
    ensures not (checks CHAIN [Fact 0, Fact 1, NotGoal, Trans A C B, Resolve [] [0, 1, 3, 2]])
# Transitivity's middle term must be the one the facts share.
lemma checks_rejects_wrong_middle_term
    ensures not (checks CHAIN [Fact 0, Fact 1, NotGoal, Trans A C C, Resolve [] [0, 1, 3, 2]])
# The same chain with the first fact the other way round: symmetry first.
let FLIPPED = euf b"(assert (= b a))(assert (= b c))" b"(= a c)"
lemma checks_chain_with_symmetry
    ensures checks FLIPPED [Fact 0, Fact 1, NotGoal, Symm B A, Trans A B C, Resolve [] [0, 3, 1, 4, 2]]
lemma checks_rejects_flipped_without_symmetry
    ensures not (checks FLIPPED CHAINED)
# Reflexivity: `(= a a)` follows from nothing.
lemma checks_reflexivity
    ensures checks (euf b"" b"(= a a)") [NotGoal, Refl A, Resolve [] [1, 0]]
# An atom that isn't a closed `Bool`: `a` and `1` have different sorts.
lemma checks_rejects_symmetry_across_sorts
    ensures not (checks CHAIN [Symm A (App (Num 1) []), Resolve [] [0]])

# Congruence under a function of two arguments: `(= a b)` gives
# `(= (f a c) (f b c))`; the shared argument `c` needs no literal.
let FAC = App (Fun 0) [A, C]
let FBC = App (Fun 0) [B, C]
let UNDER_F = euf b"(assert (= a b))" b"(= (f a c) (f b c))"
let UNDER_F_STEPS = [Fact 0, NotGoal, Cong (Fun 0) [A, C] [B, C], Resolve [] [0, 2, 1]]

lemma checks_congruence_under_function
    ensures checks UNDER_F UNDER_F_STEPS
lemma congruence_clause_skips_shared_argument
    ensures cert.step_clause (context UNDER_F) (goal UNDER_F) (Cong (Fun 0) [A, C] [B, C])
          == Some [Lit False (cert.eq A B), Lit True (cert.eq FAC FBC)]
# Arguments of different numbers: no clause.
lemma checks_rejects_congruence_arity_mismatch
    ensures not (checks UNDER_F [Fact 0, NotGoal, Cong (Fun 0) [A, C] [B], Resolve [] [0, 2, 1]])
lemma congruence_arity_mismatch_no_clause
    ensures cert.step_clause (context UNDER_F) (goal UNDER_F) (Cong (Fun 0) [A, C] [B]) == None
# Congruence needs the arguments equal: `(= a b)` says nothing of `(f a a)`
# and `(f b c)`.
lemma checks_rejects_congruence_unequal_args
    ensures not (checks (euf b"(assert (= a b))" b"(= (f a a) (f b c))")
                 [Fact 0, NotGoal, Cong (Fun 0) [A, A] [B, C], Resolve [] [0, 2, 1]])

# Congruence through a constructor: `(= a b)` gives `(= (mk a c) (mk b c))`.
let PAIR = b"(set-logic ALL)(declare-sort U 0)(declare-datatypes ((P 0)) (((mk (fst U) (snd U)))))(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (not (= (mk a c) (mk b c))))(check-sat)"
let MK = Con 0 0 []
let PA = App (Fun 0) []
let PB = App (Fun 1) []
let PC = App (Fun 2) []

lemma checks_congruence_through_constructor
    ensures checks PAIR [Fact 0, NotGoal, Cong MK [PA, PC] [PB, PC], Resolve [] [0, 2, 1]]

# The premises of `checks_sound` can be met for the chain: with `a`, `b`
# and `c` the same element, the facts hold and every term used has a value.
fn all_one -> m : m~Model
    let funs = \f vs -> if f == 0 then None else if vs == [] then Some (Element 0) else None
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma chain_facts_hold_in_one_element
    ensures model.holds_all (context CHAIN) all_one (term.facts (context CHAIN))
lemma chain_terms_valued_in_one_element
    ensures list.all (\t -> model.has_value (context CHAIN) all_one t) (cert.terms (context CHAIN) (goal CHAIN) (Refutation CHAINED))
lemma chain_goal_holds_in_one_element
    ensures model.holds (context CHAIN) all_one (goal CHAIN)

# With every function `Element 0` (`f` included), the premises are met for
# the congruence too: the facts hold, every term used has a value, and so
# the goal holds.
fn all_zero -> m : m~Model
    let funs = \_ _ -> Some (Element 0)
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma congruence_facts_hold_all_zero
    ensures model.holds_all (context UNDER_F) all_zero (term.facts (context UNDER_F))
let UNDER_F_TERMS = cert.terms (context UNDER_F) (goal UNDER_F) (Refutation UNDER_F_STEPS)
lemma congruence_terms_valued_all_zero
    ensures list.all (\t -> model.has_value (context UNDER_F) all_zero t) UNDER_F_TERMS
lemma congruence_goal_holds_all_zero
    ensures model.holds (context UNDER_F) all_zero (goal UNDER_F)

# Congruence under a built-in operation, `ite`: `(= a b)` gives
# `(= (ite p a c) (ite p b c))`; `p` is the 4th function. In a model with
# `p` true and the rest `Element 0`, the premises are met and the goal
# holds.
let UNDER_ITE = b"(set-logic ALL)(declare-sort U 0)(declare-fun f (U U) U)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(assert (= a b))(assert (not (= (ite p a c) (ite p b c))))(check-sat)"
let P_ITE = App (Fun 4) []
let UNDER_ITE_STEPS = [Fact 0, NotGoal, Cong (Prim term.Ite) [P_ITE, A, C] [P_ITE, B, C], Resolve [] [0, 2, 1]]

fn p_true -> m : m~Model
    let funs = \f _ -> if f == 4 then Some (Truth True) else Some (Element 0)
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma checks_congruence_under_ite
    ensures checks UNDER_ITE UNDER_ITE_STEPS
lemma ite_congruence_facts_hold
    ensures model.holds_all (context UNDER_ITE) p_true (term.facts (context UNDER_ITE))
let UNDER_ITE_TERMS = cert.terms (context UNDER_ITE) (goal UNDER_ITE) (Refutation UNDER_ITE_STEPS)
lemma ite_congruence_terms_valued
    ensures list.all (\t -> model.has_value (context UNDER_ITE) p_true t) UNDER_ITE_TERMS
lemma ite_congruence_goal_holds
    ensures model.holds (context UNDER_ITE) p_true (goal UNDER_ITE)
# Conditions that differ need their own literal: `(= a b)` says nothing
# of `(ite p a c)` against `(ite (not p) b c)`.
lemma checks_rejects_ite_differing_conditions
    ensures not (checks UNDER_ITE [Fact 0, NotGoal, Cong (Prim term.Ite) [P_ITE, A, C] [App (Prim term.Not) [P_ITE], B, C],
                                   Resolve [] [0, 2, 1]])

# A model where `f` answers nothing: the congruence's conclusion has no
# value, so `defined` fails there and `checks_sound` says nothing of it;
# nor is the goal false in it.
lemma silent_f_facts_hold
    ensures model.holds_all (context UNDER_F) all_one (term.facts (context UNDER_F))
lemma silent_f_conclusion_has_no_value
    ensures not (model.has_value (context UNDER_F) all_one (cert.eq FAC FBC))
lemma congruence_conclusion_among_terms
    ensures contains (cert.terms (context UNDER_F) (goal UNDER_F) (Refutation UNDER_F_STEPS)) (cert.eq FAC FBC)
lemma silent_f_goal_not_false
    ensures not (model.fails (context UNDER_F) all_one (goal UNDER_F))

# A model where the shared argument `c` has no value: the conclusion has
# none either (`congruent` is over results, errors included), and `defined`
# fails again.
fn no_c -> m : m~Model
    let funs = \f vs -> if f == 3 then None else if vs == [] then Some (Element 0) else Some (Element 1)
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma no_c_shared_argument_has_no_value
    ensures not (model.has_value (context UNDER_F) no_c C)
lemma no_c_conclusion_has_no_value
    ensures not (model.has_value (context UNDER_F) no_c (cert.eq FAC FBC))
lemma no_c_goal_not_false
    ensures not (model.fails (context UNDER_F) no_c (goal UNDER_F))

fn solved src -> v : src~Bytes, v~solve.Verdict
    let out = solve.solve (solve.prepare (context src)) (goal src) (Limits 1000)
    solve.verdict out.answer

lemma solve_proves_conjunction
    ensures solved AND == Proved
# Satisfiable: no refutation.
lemma solve_gives_up_on_satisfiable
    ensures solved b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(assert (not p))(check-sat)" == GaveUp Incomplete
# Through `let`, `ite`, `=>` and `=` between `Bool`s.
lemma solve_proves_through_let
    ensures solved b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (let ((a p)) (and a q)))(assert (not (let ((a p)) q)))(check-sat)" == Proved
lemma solve_proves_through_ite_implies_iff
    ensures solved b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (=> p q))(assert (= q r))(assert (ite p (not r) false))(assert (not false))(check-sat)" == Proved
# Out of work.
lemma solve_runs_out_of_work
    ensures solve.verdict (solve.solve (solve.prepare (context AND)) (goal AND) (Limits 2)).answer == GaveUp solve.OutOfWork
# The goal and the cited fact are among the terms used.
lemma terms_include_goal_and_cited_fact
    ensures cert.terms (context AND) (goal AND) (Refutation GOOD) == [Q, PQ, Q, PQ, Q]

# The premises of `checks_sound` can be met for an accepted refutation: in
# the model with `p` and `q` true, the facts hold and every term used has a
# value of its sort. (The context has no axioms or definitions, so `axioms`
# and `definitions` ask nothing; the terms used are closed `Bool` terms,
# whose values are truth values, so no array element is among them and
# `arrays` asks nothing either.)
fn everything_true -> m : m~Model
    let funs = \_ _ -> Some (Truth True)
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

let BOTH = everything_true

lemma conjunction_facts_hold_all_true
    ensures model.holds_all (context AND) BOTH (term.facts (context AND))
lemma conjunction_terms_valued_all_true
    ensures list.all (\t -> model.has_value (context AND) BOTH t) (cert.terms (context AND) (goal AND) (Refutation GOOD))
lemma conjunction_has_no_axioms_or_defs
    ensures term.axioms (context AND) == [] and term.defs (context AND) == []
lemma conjunction_goal_holds_all_true
    ensures model.holds (context AND) BOTH (goal AND)
# A goal that isn't a closed `Bool` term is never refuted.
lemma checks_rejects_goal_not_bool
    ensures not (cert.checks (context AND) (App (Num 1) []) (Refutation GOOD))

# `checks_sound`'s `arrays` premise as it was before `lambda`'s law left
# it (every law, at values among the terms used, with an environment
# `env`) gives it as it is, at every point: the theorem is no weaker for
# the change.
lemma old_arrays_give_arrays c goal refutation m s a b i j x : c~Context, goal~Term, refutation~Refutation, m~Model, s~Sort,
                                                               a~Nat, b~Nat, i~Value, j~Value, x~Value,
                                                               old: (forall t p q i2 j2 x2 env senv xs body : t~Sort, p~Nat, q~Nat,
                                                                     i2~Value, j2~Value, x2~Value, env~List Value,
                                                                     senv~List Sort, xs~Sort, body~Term,
                                                                     cert.values_among c m (cert.terms c goal refutation)
                                                                     (ArrayElem p :: ArrayElem q :: i2 :: j2 :: x2 :: env),
                                                                     model.arrays_ok_at c m t p q i2 j2 x2 env senv xs body
                                                                     and model.arrays_total_at c m t p q i2 j2 x2 env senv xs body),
                                                               cert.values_among c m (cert.terms c goal refutation) [ArrayElem a, ArrayElem b, i, j, x]
    ensures model.arrays_ok_but_lambda c m s a b i j x and model.arrays_total_but_lambda c m s a b i j x
    proof
        have old s a b i j x [] [] s (Var 0)
        have model.arrays_split c m s a b i j x [] [] s (Var 0)

# ── Linear arithmetic ────────────────────────────────────────────────────────

# `x` is the 0th function, `y` the 1st.
let LIA = b"(set-logic ALL)(declare-const x Int)(declare-const y Int)"
let LIA_ONLY = LIA ++ b"(assert (not false))(check-sat)"
let X = App (Fun 0) []
let Y = App (Fun 1) []

fn int n -> t : n~Nat, t~Term
    App (Num n) []

fn op o a b -> t : o~term.Op, a~Term, b~Term, t~Term
    App (Prim o) [a, b]

fn yes t -> l : t~Term, l~Lit
    Lit True t

# A model with `x` and `y` given.
fn xy vx vy -> m : vx~Int, vy~Int, m~Model
    let funs = \f _ -> if f == 0 then Some (model.Integer vx) else Some (model.Integer vy)
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

# A term twice in one constraint: `x + x <= 1` and `x >= 1` are `x + x - 1
# <= 0` and `-x <= -1`; 1 and 2 of them cancel `x` (1 + 1 - 2) and give
# `0 <= -1`.
let TWICE = [yes (op term.Le (op term.Add X X) (int 1)), yes (op term.Ge X (int 1))]

lemma farkas_term_twice_cancels
    ensures cert.farkas TWICE [1, 2]
# With 1 and 3, `x` doesn't cancel (1 + 1 - 3), though the bound is
# negative (1 - 3).
lemma farkas_rejects_uncancelled_term
    ensures not (cert.farkas TWICE [1, 3])
let TWICE_SRC = LIA ++ b"(assert (<= (+ x x) 1))(assert (>= x 1))(assert (not false))(check-sat)"
lemma checks_linear_term_twice
    ensures checks TWICE_SRC [Fact 0, Fact 1, Linear TWICE [1, 2], Resolve [] [0, 1, 2]]
lemma checks_rejects_linear_uncancelled
    ensures not (checks TWICE_SRC [Fact 0, Fact 1, Linear TWICE [1, 3], Resolve [] [0, 1, 2]])

# Two terms with one value in the model but different as terms: `(f a)`
# and `(f b)` with `a = b`. `farkas` keeps them apart, so they don't cancel.
let FAB = b"(set-logic ALL)(declare-fun f (Int) Int)(declare-const a Int)(declare-const b Int)(assert (= a b))(assert (<= (f a) 0))(assert (>= (f b) 1))(assert (not false))(check-sat)"
let FA = App (Fun 0) [App (Fun 1) []]
let FB = App (Fun 0) [App (Fun 2) []]
let APART = [yes (op term.Le FA (int 0)), yes (op term.Ge FB (int 1))]

lemma farkas_keeps_distinct_terms_apart
    ensures not (cert.farkas APART [1, 1])
lemma checks_rejects_distinct_terms_cancelled
    ensures not (checks FAB [Fact 1, Fact 2, Linear APART [1, 1], Resolve [] [0, 1, 2]])

# Refused: a combination whose bound isn't negative (`x <= 1`, `x >= 1`
# give `0 <= 0`); a missing or an extra coefficient; an equality, true or
# false; a literal that isn't a comparison.
let EQUAL = [yes (op term.Le X (int 1)), yes (op term.Ge X (int 1))]

lemma farkas_rejects_nonnegative_bound
    ensures not (cert.farkas EQUAL [1, 1])
lemma farkas_rejects_missing_coefficient
    ensures not (cert.farkas TWICE [1])
lemma farkas_rejects_extra_coefficient
    ensures not (cert.farkas TWICE [1, 2, 3])
lemma farkas_rejects_true_equality
    ensures not (cert.farkas [yes (op Eq X (int 1)), yes (op term.Ge X (int 2))] [1, 1])
lemma farkas_rejects_false_equality
    ensures not (cert.farkas [Lit False (op Eq X (int 1)), yes (op term.Ge X (int 2))] [1, 1])
lemma farkas_rejects_non_comparison
    ensures not (cert.farkas [yes (App (Boolean False) []), yes (op term.Ge X (int 2))] [1, 1])
# `<` is `<= -1` on integers: `x < 1` and `x > 0` can't both hold.
lemma farkas_strict_on_integers
    ensures cert.farkas [yes (op term.Lt X (int 1)), yes (op term.Gt X (int 0))] [1, 1]
# A false literal states the opposite comparison, for each of the four:
# not `x <= 0` and not `x >= 1` can't both hold, nor not `x > 0` and not
# `x < 1`.
lemma farkas_false_le_ge
    ensures cert.farkas [Lit False (op term.Le X (int 0)), Lit False (op term.Ge X (int 1))] [1, 1]
lemma farkas_false_gt_lt
    ensures cert.farkas [Lit False (op term.Gt X (int 0)), Lit False (op term.Lt X (int 1))] [1, 1]
# A false literal in a refutation `checks` accepts: `(not (> x 0))` and
# `(>= x 1)`.
let NOT_GT = App (Prim term.Not) [op term.Gt X (int 0)]
let NOT_GT_SRC = LIA ++ b"(assert (not (> x 0)))(assert (>= x 1))(assert (not false))(check-sat)"
lemma checks_linear_false_literal
    ensures checks NOT_GT_SRC [Fact 0, Fact 1, Structure NOT_GT 0,
                               Linear [Lit False (op term.Gt X (int 0)), yes (op term.Ge X (int 1))] [1, 1], Resolve [] [0, 2, 1, 3]]
# Unary `-`: `-x >= 0` and `x >= 1`.
lemma farkas_unary_minus
    ensures cert.farkas [yes (op term.Ge (App (Prim term.Neg) [X]) (int 0)), yes (op term.Ge X (int 1))] [1, 1]
# A constant on the right of `*`: `x * 2 <= 1` and `x >= 1`.
lemma farkas_constant_times_term
    ensures cert.farkas [yes (op term.Le (op term.Mul X (int 2)) (int 1)), yes (op term.Ge X (int 1))] [1, 2]
# A product of two terms is one opaque term: the same product cancels, and
# `x * y` against `y * x` doesn't.
lemma farkas_same_product_cancels
    ensures cert.farkas [yes (op term.Le (op term.Mul X Y) (int 0)), yes (op term.Ge (op term.Mul X Y) (int 1))] [1, 1]
lemma farkas_commuted_product_apart
    ensures not (cert.farkas [yes (op term.Le (op term.Mul X Y) (int 0)), yes (op term.Ge (op term.Mul Y X) (int 1))] [1, 1])
# A literal with coefficient 0 is left out of the sum.
lemma farkas_zero_coefficient_left_out
    ensures cert.farkas [yes (op term.Le X (int 0)), yes (op term.Ge Y (int 5)), yes (op term.Ge X (int 1))] [1, 0, 1]
# No literals: `0 <= 0`, refused.
lemma farkas_rejects_no_literals
    ensures not (cert.farkas [] [])

# `sum_meaning` at a model: `(+ (* 2 x) (- x 1))` is 8 where `x` is 3, and
# so is its sum.
let SUM = op term.Add (op term.Mul (int 2) X) (op term.Sub X (int 1))

lemma eval_sum_at_model
    ensures model.eval (context LIA_ONLY) (xy 3 0) SUM == Ok (model.Integer 8)
lemma sum_value_matches_eval
    ensures cert.sum_value (context LIA_ONLY) (xy 3 0) (cert.sum_of SUM) == Some 8

# `constraints_hold` and `combine_sound` at a model where the literals hold:
# `x + x <= 2` and `x >= 1` at `x = 1`; each constraint, and their
# combination, are satisfied.
let HOLD = [yes (op term.Le (op term.Add X X) (int 2)), yes (op term.Ge X (int 1))]

lemma hold_literals_hold
    ensures list.all (\l -> cert.lit_holds (context LIA_ONLY) (xy 1 0) l) HOLD
fn held ls ks -> r : ls~List Lit, ks~List Nat, r~Bool
    match cert.all_constraints ls
        Some cs ->
            let combined = match cert.combine cs ks
                Some s -> cert.satisfied (context LIA_ONLY) (xy 1 0) s
                None   -> False
            cert.all_satisfied (context LIA_ONLY) (xy 1 0) cs and combined
        None    -> False

lemma hold_constraints_and_combination_satisfied
    ensures held HOLD [1, 2]

# `linear_sound`: the clause of an accepted `Linear` is true at a model; at
# `x = 1` `x + x <= 1` is false.
lemma linear_clause_holds_at_model
    ensures cert.clause_holds (context LIA_ONLY) (xy 1 0) (cert.negate_all TWICE)
lemma twice_literal_false_at_model
    ensures model.fails (context LIA_ONLY) (xy 1 0) (op term.Le (op term.Add X X) (int 1))

# `EqLe` and `EqGe`: their clauses, and true at a model where `x = y`.
lemma eqle_step_clause
    ensures cert.step_clause (context LIA_ONLY) (App (Boolean False) []) (EqLe X Y) == Some [Lit False (op Eq X Y), yes (op term.Le X Y)]
lemma eqge_step_clause
    ensures cert.step_clause (context LIA_ONLY) (App (Boolean False) []) (EqGe X Y) == Some [Lit False (op Eq X Y), yes (op term.Ge X Y)]
lemma x_equals_y_at_model
    ensures model.holds (context LIA_ONLY) (xy 2 2) (op Eq X Y)
lemma eqle_clause_holds
    ensures cert.clause_holds (context LIA_ONLY) (xy 2 2) (cert.eqle_clause X Y)
lemma eqge_clause_holds
    ensures cert.clause_holds (context LIA_ONLY) (xy 2 2) (cert.eqge_clause X Y)
# `x = y`, so `x <= y`: a refutation of `x = y` with `x > y`.
let EQ_GT = LIA ++ b"(assert (= x y))(assert (> x y))(assert (not false))(check-sat)"
lemma checks_eqle_against_gt
    ensures checks EQ_GT [Fact 0, Fact 1, EqLe X Y, Linear [yes (op term.Le X Y), yes (op term.Gt X Y)] [1, 1], Resolve [] [0, 2, 1, 3]]
# On a declared sort or on `Bool`s, a comparison isn't a closed term, so
# `EqLe`, `EqGe` and `Split` are refused there: each added to a refutation
# `checks` accepts (`CHAINED`, `GOOD`) makes it refused.
lemma checks_rejects_eqle_on_declared_sort
    ensures not (checks CHAIN [Fact 0, Fact 1, NotGoal, Trans A B C, EqLe A B, Resolve [] [0, 1, 3, 2]])
lemma checks_rejects_eqge_on_declared_sort
    ensures not (checks CHAIN [Fact 0, Fact 1, NotGoal, Trans A B C, EqGe A B, Resolve [] [0, 1, 3, 2]])
lemma checks_rejects_split_on_declared_sort
    ensures not (checks CHAIN [Fact 0, Fact 1, NotGoal, Trans A B C, Split A B, Resolve [] [0, 1, 3, 2]])
lemma checks_rejects_eqle_on_bool
    ensures not (checks AND [Fact 0, NotGoal, Structure PQ 2, EqLe P Q, Resolve [] [0, 2, 1]])
lemma checks_rejects_eqge_on_bool
    ensures not (checks AND [Fact 0, NotGoal, Structure PQ 2, EqGe P Q, Resolve [] [0, 2, 1]])
lemma checks_rejects_split_on_bool
    ensures not (checks AND [Fact 0, NotGoal, Structure PQ 2, Split P Q, Resolve [] [0, 2, 1]])
# On `Int`s, the same step in the same place is accepted.
lemma checks_eqle_extra_step_on_int
    ensures checks NE [Fact 0, Fact 1, Fact 2, Structure NOT_EQ 0, Split X Y, EqLe X Y,
                       Linear [yes (op term.Lt X Y), yes (op term.Le Y X)] [1, 1],
                       Linear [yes (op term.Lt Y X), yes (op term.Le X Y)] [1, 1], Resolve [] [0, 3, 1, 2, 6, 7, 4]]

# `Split`: its clause, true at each of three models, by a different
# disjunct at each.
let SPLIT = cert.split_clause X Y

lemma split_step_clause
    ensures cert.step_clause (context LIA_ONLY) (App (Boolean False) []) (Split X Y) == Some SPLIT
lemma split_holds_by_equality
    ensures cert.clause_holds (context LIA_ONLY) (xy 2 2) SPLIT and model.holds (context LIA_ONLY) (xy 2 2) (op Eq X Y)
lemma split_holds_by_less
    ensures cert.clause_holds (context LIA_ONLY) (xy 1 2) SPLIT and model.holds (context LIA_ONLY) (xy 1 2) (op term.Lt X Y)
lemma split_holds_by_greater
    ensures cert.clause_holds (context LIA_ONLY) (xy 3 2) SPLIT and model.holds (context LIA_ONLY) (xy 3 2) (op term.Lt Y X)
# `x != y`, `x <= y` and `y <= x` can't all hold: `Split`, then `Linear`
# twice (the fact `(not (= x y))` gives `(= x y)` false by its structure).
let NE = LIA ++ b"(assert (not (= x y)))(assert (<= x y))(assert (<= y x))(assert (not false))(check-sat)"
let NOT_EQ = App (Prim term.Not) [op Eq X Y]

lemma checks_split_disequality
    ensures checks NE [Fact 0, Fact 1, Fact 2, Structure NOT_EQ 0, Split X Y,
                       Linear [yes (op term.Lt X Y), yes (op term.Le Y X)] [1, 1],
                       Linear [yes (op term.Lt Y X), yes (op term.Le X Y)] [1, 1], Resolve [] [0, 3, 1, 2, 5, 6, 4]]

# ── Datatypes ────────────────────────────────────────────────────────────────

# `L` is datatype 0, with a parameter: `nil` is its constructor 0 and `cons`
# (`hd`, `tl`) its constructor 1. `xs`, `y`, `z` are the 0th to 2nd
# functions.
let LIST = b"(set-logic ALL)(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))(declare-const xs (L Int))(declare-const y Int)(declare-const z Int)"
let XS = App (Fun 0) []
let Z = App (Fun 2) []
let NIL = App (Con 0 0 [term.Int]) []
let Y_NIL = App (Con 0 1 [term.Int]) [Y, NIL]
let Z_NIL = App (Con 0 1 [term.Int]) [Z, NIL]

fn list_query facts goal -> src : facts~Bytes, goal~Bytes, src~Bytes
    LIST ++ facts ++ b"(assert (not " ++ goal ++ b"))(check-sat)"

# A selector at its own constructor's application: `(hd (cons y nil))` is
# `y`.
let HD = list_query b"" b"(= (hd (cons y (as nil (L Int)))) y)"

lemma checks_selector_at_constructor
    ensures checks HD [NotGoal, SelCon Y_NIL 0, Resolve [] [1, 0]]
lemma selcon_clause_second_field
    ensures cert.step_clause (context HD) (goal HD) (SelCon Y_NIL 1)
          == Some [Lit True (cert.eq (App (Sel 0 1 1) [Y_NIL]) NIL)]
# A field past the constructor's, and a constructor with no fields.
lemma selcon_field_past_end_no_clause
    ensures cert.step_clause (context HD) (goal HD) (SelCon Y_NIL 2) == None
lemma selcon_fieldless_constructor_no_clause
    ensures cert.step_clause (context HD) (goal HD) (SelCon NIL 0) == None
# A term that isn't a constructor's application.
lemma selcon_not_constructor_no_clause
    ensures cert.step_clause (context HD) (goal HD) (SelCon XS 0) == None

# A tester at a constructor's application: true at its own, false at
# another.
let IS_CONS = list_query b"" b"(is-cons (cons y (as nil (L Int))))"
let IS_NIL = list_query b"(assert (is-nil (cons y (as nil (L Int)))))" b"false"

lemma checks_tester_at_own_constructor
    ensures checks IS_CONS [NotGoal, IsCon Y_NIL 1, Resolve [] [1, 0]]
lemma checks_tester_at_other_constructor
    ensures checks IS_NIL [Fact 0, IsCon Y_NIL 0, Resolve [] [0, 1]]
lemma iscon_clause_other_constructor
    ensures cert.step_clause (context IS_NIL) (goal IS_NIL) (IsCon Y_NIL 0) == Some [Lit False (App (Is 0 0) [Y_NIL])]
# The tester's polarity comes from the constructors, not the step: `cons`
# isn't refuted by its own tester.
lemma checks_rejects_wrong_tester_polarity
    ensures not (checks IS_CONS [NotGoal, IsCon Y_NIL 0, Resolve [] [1, 0]])
lemma iscon_not_constructor_no_clause
    ensures cert.step_clause (context IS_CONS) (goal IS_CONS) (IsCon XS 1) == None
# A tester for a constructor the datatype hasn't: `step_clause` gives a
# clause and `step_ok` passes it, but its atom isn't a closed `Bool` term,
# so `run` (its `model.booleans`) refuses the step.
lemma iscon_unknown_constructor_clause
    ensures cert.step_clause (context IS_CONS) (goal IS_CONS) (IsCon Y_NIL 2) == Some [Lit False (App (Is 0 2) [Y_NIL])]
lemma iscon_unknown_constructor_step_ok
    ensures cert.step_ok (context IS_CONS) [] (IsCon Y_NIL 2) [Lit False (App (Is 0 2) [Y_NIL])]
lemma unknown_tester_not_boolean
    ensures not (model.boolean (context IS_CONS) (App (Is 0 2) [Y_NIL]))
lemma run_rejects_unknown_tester
    ensures cert.run (context IS_CONS) (goal IS_CONS) [] [IsCon Y_NIL 2] == None
lemma run_accepts_known_tester
    ensures cert.run (context IS_CONS) (goal IS_CONS) [] [IsCon Y_NIL 1] != None

# Different constructors: `nil` isn't `(cons y nil)`.
let NIL_CONS = list_query b"(assert (= (as nil (L Int)) (cons y (as nil (L Int)))))" b"false"

lemma checks_distinct_constructors
    ensures checks NIL_CONS [Fact 0, Distinct NIL Y_NIL, Resolve [] [0, 1]]
# One constructor: no clause.
lemma distinct_same_constructor_no_clause
    ensures cert.step_clause (context NIL_CONS) (goal NIL_CONS) (Distinct Y_NIL Z_NIL) == None
lemma distinct_not_constructor_no_clause
    ensures cert.step_clause (context NIL_CONS) (goal NIL_CONS) (Distinct XS NIL) == None

# Applications of one datatype at different sorts, `L Int` and `L Bool`:
# `step_clause` gives `Distinct`'s and `Inject`'s clauses (it looks only at
# the datatype's number), and `run` refuses them, their equalities being
# ill-sorted. Of two datatypes, `L` and `P`: no clause. `y` is the 0th
# function, `p` the 1st.
let TWO_SORTS = b"(set-logic ALL)(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))(declare-datatypes ((P 0)) (((mk (fst Int)))))(declare-const y Int)(declare-const p Bool)(assert (not false))(check-sat)"
let INT_NIL = App (Con 0 1 [term.Int]) [App (Fun 0) [], NIL]
let NIL_BOOL = App (Con 0 0 [term.Bool]) []
let P_NIL = App (Con 0 1 [term.Bool]) [App (Fun 1) [], NIL_BOOL]
let MK_Y = App (Con 1 0 []) [App (Fun 0) []]

lemma two_sorts_parses
    ensures parses TWO_SORTS
lemma distinct_across_sorts_clause
    ensures cert.step_clause (context TWO_SORTS) (goal TWO_SORTS) (Distinct NIL INT_NIL) == Some [Lit False (cert.eq NIL INT_NIL)]
lemma run_accepts_distinct_same_sort
    ensures cert.run (context TWO_SORTS) (goal TWO_SORTS) [] [Distinct NIL INT_NIL] != None
lemma distinct_int_bool_clause
    ensures cert.step_clause (context TWO_SORTS) (goal TWO_SORTS) (Distinct NIL P_NIL) == Some [Lit False (cert.eq NIL P_NIL)]
lemma run_rejects_distinct_int_bool
    ensures cert.run (context TWO_SORTS) (goal TWO_SORTS) [] [Distinct NIL P_NIL] == None
lemma inject_int_bool_clause
    ensures cert.step_clause (context TWO_SORTS) (goal TWO_SORTS) (Inject INT_NIL P_NIL 1)
          == Some [Lit False (cert.eq INT_NIL P_NIL), Lit True (cert.eq NIL NIL_BOOL)]
lemma run_rejects_inject_int_bool
    ensures cert.run (context TWO_SORTS) (goal TWO_SORTS) [] [Inject INT_NIL P_NIL 1] == None
lemma distinct_two_datatypes_no_clause
    ensures cert.step_clause (context TWO_SORTS) (goal TWO_SORTS) (Distinct NIL MK_Y) == None
lemma inject_two_datatypes_no_clause
    ensures cert.step_clause (context TWO_SORTS) (goal TWO_SORTS) (Inject MK_Y INT_NIL 0) == None

# One constructor, so the same fields: `(cons y nil) = (cons z nil)` gives
# `y = z`.
let SAME = list_query b"(assert (= (cons y (as nil (L Int))) (cons z (as nil (L Int)))))" b"(= y z)"

lemma checks_injectivity
    ensures checks SAME [Fact 0, NotGoal, Inject Y_NIL Z_NIL 0, Resolve [] [0, 2, 1]]
lemma inject_clause_second_field
    ensures cert.step_clause (context SAME) (goal SAME) (Inject Y_NIL Z_NIL 1)
          == Some [Lit False (cert.eq Y_NIL Z_NIL), Lit True (cert.eq NIL NIL)]
# Two constructors, or a field past the constructor's: no clause.
lemma inject_two_constructors_no_clause
    ensures cert.step_clause (context SAME) (goal SAME) (Inject NIL Y_NIL 0) == None
lemma inject_field_past_end_no_clause
    ensures cert.step_clause (context SAME) (goal SAME) (Inject Y_NIL Z_NIL 2) == None

# A tester true gives the shape: `(is-cons xs)` gives
# `(= xs (cons (hd xs) (tl xs)))`.
let CONS_SHAPE = App (Con 0 1 [term.Int]) [App (Sel 0 1 0) [XS], App (Sel 0 1 1) [XS]]
let SHAPED = list_query b"(assert (is-cons xs))" b"(= xs (cons (hd xs) (tl xs)))"
let SHAPED_STEPS = [Fact 0, NotGoal, Shape XS 1, Resolve [] [0, 2, 1]]

lemma checks_shape_from_tester
    ensures checks SHAPED SHAPED_STEPS
lemma shape_clause_cons
    ensures cert.step_clause (context SHAPED) (goal SHAPED) (Shape XS 1)
          == Some [Lit False (App (Is 0 1) [XS]), Lit True (cert.eq XS CONS_SHAPE)]
lemma shape_clause_nil
    ensures cert.step_clause (context SHAPED) (goal SHAPED) (Shape XS 0)
          == Some [Lit False (App (Is 0 0) [XS]), Lit True (cert.eq XS NIL)]
# Not a datatype, and a constructor the datatype hasn't.
lemma shape_not_datatype_no_clause
    ensures cert.step_clause (context SHAPED) (goal SHAPED) (Shape Y 0) == None
lemma shape_unknown_constructor_no_clause
    ensures cert.step_clause (context SHAPED) (goal SHAPED) (Shape XS 2) == None

# With one constructor, no tester: `p` is `(mk (fst p) (snd p))`. `P` is
# datatype 0, `a` the 0th function.
let ONE = b"(set-logic ALL)(declare-sort U 0)(declare-datatypes ((P 0)) (((mk (fst U) (snd U)))))(declare-const a P)(assert (not (= a (mk (fst a) (snd a)))))(check-sat)"
let A_P = App (Fun 0) []
let A_SHAPE = App (Con 0 0 []) [App (Sel 0 0 0) [A_P], App (Sel 0 0 1) [A_P]]

lemma checks_shape_one_constructor
    ensures checks ONE [NotGoal, Shape A_P 0, Resolve [] [1, 0]]
lemma shape_clause_one_constructor
    ensures cert.step_clause (context ONE) (goal ONE) (Shape A_P 0) == Some [Lit True (cert.eq A_P A_SHAPE)]

# One constructor with a parameter: `b` is `(box (unbox b))`, at `B Int`.
let BOX = b"(set-logic ALL)(declare-datatypes ((B 1)) ((par (T) ((box (unbox T))))))(declare-const b (B Int))(assert (not (= b (box (unbox b)))))(check-sat)"
let B_B = App (Fun 0) []
let B_SHAPE = App (Con 0 0 [term.Int]) [App (Sel 0 0 0) [B_B]]

lemma checks_shape_with_parameter
    ensures checks BOX [NotGoal, Shape B_B 0, Resolve [] [1, 0]]
lemma shape_clause_with_parameter
    ensures cert.step_clause (context BOX) (goal BOX) (Shape B_B 0) == Some [Lit True (cert.eq B_B B_SHAPE)]

# Each clause is true in a model where its atoms have values. `xs` is
# `(cons 3 nil)`, or `nil`; `y` is 3 and `z` is `z_value`; a selector at
# another constructor's value gives 0 (`hd`) or `(cons 0 nil)` (`tl`).
fn list_model_z xs z_value -> m : xs~Value, z_value~Value, m~Model
    let funs = \f _ -> if f == 0 then Some xs else if f == 2 then Some z_value else Some (model.Integer 3)
    let wrong = \_ _ j _ _ -> if j == 0 then Some (model.Integer 0) else Some (Constructed 1 [model.Integer 0, Constructed 0 []])
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) wrong (\_ _ -> Countable) 10

fn list_model xs -> m : xs~Value, m~Model
    list_model_z xs (model.Integer 3)

let CONS_3 = list_model (Constructed 1 [model.Integer 3, Constructed 0 []])
let NIL_M = list_model (Constructed 0 [])

fn holds_with src m s -> r : src~Bytes, m~Model, s~cert.Step, r~Bool
    match cert.step_clause (context src) (goal src) s
        Some cl -> cert.valued (context src) m (cert.atoms cl) and cert.clause_holds (context src) m cl
        None    -> False

lemma selcon_clauses_hold
    ensures holds_with HD CONS_3 (SelCon Y_NIL 0) and holds_with HD CONS_3 (SelCon Y_NIL 1)
# `IsCon`, true and false.
lemma iscon_clauses_hold
    ensures holds_with IS_CONS CONS_3 (IsCon Y_NIL 1) and holds_with IS_CONS CONS_3 (IsCon Y_NIL 0)
lemma distinct_clause_holds
    ensures holds_with NIL_CONS CONS_3 (Distinct NIL Y_NIL)
lemma inject_clauses_hold
    ensures holds_with SAME CONS_3 (Inject Y_NIL Z_NIL 0) and holds_with SAME CONS_3 (Inject Y_NIL Z_NIL 1)
# `Inject` where the applications differ (`z` is 4): true by its first
# literal, the second false.
let Z_4 = list_model_z (Constructed 0 []) (model.Integer 4)

lemma inject_holds_when_applications_differ
    ensures holds_with SAME Z_4 (Inject Y_NIL Z_NIL 0)
lemma inject_both_equalities_false
    ensures model.fails (context SAME) Z_4 (cert.eq Y_NIL Z_NIL) and model.fails (context SAME) Z_4 (cert.eq Y Z)
# `Shape` at two constructors: at `xs`' own (the equation true), and at the
# other (the tester false, the equation false too).
lemma shape_cons_holds_at_both
    ensures holds_with SHAPED CONS_3 (Shape XS 1) and holds_with SHAPED NIL_M (Shape XS 1)
lemma shape_cons_equation_false_at_nil
    ensures not (model.holds (context SHAPED) NIL_M (cert.eq XS CONS_SHAPE))
lemma shape_nil_holds_at_both
    ensures holds_with SHAPED CONS_3 (Shape XS 0) and holds_with SHAPED NIL_M (Shape XS 0)
# `Shape` at one constructor: `a` is `(mk e0 e1)`.
let PAIR_M = model.without_arrays (\_ _ -> Some (Constructed 0 [Element 0, Element 1])) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma shape_pair_holds
    ensures holds_with ONE PAIR_M (Shape A_P 0)
lemma shape_box_holds
    ensures holds_with BOX (model.without_arrays (\_ _ -> Some (Constructed 0 [model.Integer 7])) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10) (Shape B_B 0)
# `Shape` of a subject the model supplies: at `nil`, `(tl xs)` is the
# model's answer for a selector at another constructor, `(cons 0 nil)`.
let TL_XS = App (Sel 0 1 1) [XS]

lemma eval_tl_at_nil_from_model
    ensures model.eval (context SHAPED) NIL_M TL_XS == Ok (Constructed 1 [model.Integer 0, Constructed 0 []])
lemma shape_of_model_supplied_subject
    ensures holds_with SHAPED NIL_M (Shape TL_XS 1) and holds_with SHAPED NIL_M (Shape TL_XS 0)
lemma tester_holds_at_model_supplied
    ensures model.holds (context SHAPED) NIL_M (App (Is 0 1) [TL_XS])

# The premises of `checks_sound` can be met for a refutation with a datatype
# step: with `xs` `(cons 3 nil)`, the fact holds and every term used has a
# value, and so the goal holds.
lemma shaped_facts_hold
    ensures model.holds_all (context SHAPED) CONS_3 (term.facts (context SHAPED))
lemma shaped_terms_valued
    ensures list.all (\t -> model.has_value (context SHAPED) CONS_3 t) (cert.terms (context SHAPED) (goal SHAPED) (Refutation SHAPED_STEPS))
lemma shaped_goal_holds
    ensures model.holds (context SHAPED) CONS_3 (goal SHAPED)

# ── Sequence lengths ─────────────────────────────────────────────────────────

# `a` is the 0th function, `b` the 1st, both sequences of `Int`. The fact
# says `a ++ b` is shorter than `a`, which no lengths allow.
let SEQ = b"(set-logic ALL)(declare-const a (Seq Int))(declare-const b (Seq Int))(assert (< (seq.len (seq.++ a b)) (seq.len a)))(assert (not false))(check-sat)"
let SA = App (Fun 0) []
let SB = App (Fun 1) []
let AB = App (Prim term.SeqConcat) [SA, SB]
let LEN_AB = model.len_of AB
let AB_IS = cert.eq LEN_AB (model.lengths [SA, SB])

# `LenConcat` gives `len (a ++ b) = len a + len b`, and `LenNonneg` that
# `len b >= 0`; so `len (a ++ b) >= len a`, against the fact.
lemma checks_len_concat_and_nonneg
    ensures checks SEQ [Fact 0, LenConcat [SA, SB], EqGe LEN_AB (model.lengths [SA, SB]), LenNonneg SB,
                        Linear [yes (op term.Lt LEN_AB (model.len_of SA)), yes (op term.Ge LEN_AB (model.lengths [SA, SB])),
                                yes (op term.Ge (model.len_of SB) (int 0))] [1, 1, 1],
                        Resolve [] [0, 1, 2, 3, 4]]
# Without `LenNonneg`'s `len b >= 0`, the linear combination of the other
# two literals doesn't cancel: `Linear` is refused, and so the refutation.
lemma checks_rejects_without_len_nonneg
    ensures not (checks SEQ [Fact 0, LenConcat [SA, SB], EqGe LEN_AB (model.lengths [SA, SB]),
                             Linear [yes (op term.Lt LEN_AB (model.len_of SA)), yes (op term.Ge LEN_AB (model.lengths [SA, SB]))] [1, 1],
                             Resolve [] [0, 1, 2, 3]])

# `LenUnit` in a refutation: the fact says a unit's length isn't 1.
let UNIT_SRC = b"(set-logic ALL)(declare-const x Int)(assert (not (= (seq.len (seq.unit x)) 1)))(assert (not false))(check-sat)"
let UNIT_EQ = cert.eq (model.len_of (App (Prim term.SeqUnit) [App (Fun 0) []])) (int 1)

lemma checks_len_unit
    ensures checks UNIT_SRC [Fact 0, Structure (App (Prim term.Not) [UNIT_EQ]) 0, LenUnit (App (Fun 0) []), Resolve [] [0, 1, 2]]
lemma checks_rejects_without_len_unit
    ensures not (checks UNIT_SRC [Fact 0, Structure (App (Prim term.Not) [UNIT_EQ]) 0, Resolve [] [0, 1]])

# Each step is accepted at well-sorted terms…
fn accepted src steps -> r : src~Bytes, steps~List cert.Step, r~Bool
    cert.run (context src) (goal src) [] steps != None

lemma run_accepts_len_nonneg
    ensures accepted SEQ [LenNonneg SA, LenNonneg AB]
lemma run_accepts_len_unit_and_concat
    ensures accepted SEQ [LenUnit (int 3), LenUnit SA, LenConcat [SA, SB], LenConcat [SA, SB, SA], LenConcat [AB, SB]]
# … and refused where its atom has no sort: a length of an `Int`, an
# open term, a concatenation of fewer than two sequences (so
# `model.lengths` of one term or none is never in an accepted clause), or of
# sequences of different sorts, or whose first part isn't a sequence.
lemma run_rejects_len_of_int
    ensures not (accepted SEQ [LenNonneg (int 3)])
lemma run_rejects_len_of_open_term
    ensures not (accepted SEQ [LenNonneg (Var 0)])
lemma run_rejects_len_unit_open_term
    ensures not (accepted SEQ [LenUnit (Var 0)])
lemma run_rejects_concat_first_not_sequence
    ensures not (accepted SEQ [LenConcat [int 3, SA]])
lemma run_rejects_concat_one_part
    ensures not (accepted SEQ [LenConcat [SA]])
lemma run_rejects_concat_no_parts
    ensures not (accepted SEQ [LenConcat []])
lemma run_rejects_concat_mixed_sorts
    ensures not (accepted SEQ [LenConcat [SA, App (Prim term.SeqUnit) [SA]]])

# In a model with `a` = `[1, 2]` and `b` = `[3]`, each step's clause holds,
# its atom with a value…
let SEQ_M = model.without_arrays (\f _ -> if f == 0 then Some (model.Sequence [model.Integer 1, model.Integer 2]) else Some (model.Sequence [model.Integer 3])) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma len_nonneg_holds
    ensures holds_with SEQ SEQ_M (LenNonneg SA) and holds_with SEQ SEQ_M (LenNonneg AB)
lemma len_unit_holds
    ensures holds_with SEQ SEQ_M (LenUnit (int 3)) and holds_with SEQ SEQ_M (LenUnit SA)
lemma len_concat_holds
    ensures holds_with SEQ SEQ_M (LenConcat [SA, SB]) and holds_with SEQ SEQ_M (LenConcat [SA, SB, SA])
lemma len_concat_nested_holds
    ensures holds_with SEQ SEQ_M (LenConcat [AB, SB])
lemma eval_concat_length
    ensures model.eval (context SEQ) SEQ_M LEN_AB == Ok (model.Integer 3)
# … and a clause built wrongly, a concatenation's length off by one, is
# false there.
lemma len_off_by_one_false
    ensures model.fails (context SEQ) SEQ_M (cert.eq LEN_AB (op term.Add (model.lengths [SA, SB]) (int 1)))

# ── Elements of sequences ───────────────────────────────────────────────────

# `NthUnit` in a refutation: the fact says a unit's element 0 isn't its
# argument.
let NTH_UNIT_SRC = b"(set-logic ALL)(declare-const x Int)(assert (not (= (seq.nth (seq.unit x) 0) x)))(assert (not false))(check-sat)"
let NTH_UNIT_EQ = model.nth_unit_atom (App (Fun 0) [])

lemma checks_nth_unit
    ensures checks NTH_UNIT_SRC [Fact 0, Structure (App (Prim term.Not) [NTH_UNIT_EQ]) 0, NthUnit (App (Fun 0) []), Resolve [] [0, 1, 2]]
lemma checks_rejects_without_nth_unit
    ensures not (checks NTH_UNIT_SRC [Fact 0, Structure (App (Prim term.Not) [NTH_UNIT_EQ]) 0, Resolve [] [0, 1]])

# `NthLeft` in a refutation: `a` the 0th function and `b` the 1st, sequences
# of `Int`, `i` the 2nd. The facts put `i` inside `a` and say `(a ++ b)`'s
# element `i` isn't `a`'s.
let NTH_SRC = b"(set-logic ALL)(declare-const a (Seq Int))(declare-const b (Seq Int))(declare-const i Int)(assert (<= 0 i))(assert (< i (seq.len a)))(assert (not (= (seq.nth (seq.++ a b) i) (seq.nth a i))))(assert (not false))(check-sat)"
let NA = App (Fun 0) []
let NB = App (Fun 1) []
let NI = App (Fun 2) []
let NTH_EQ = model.nth_left_atom [NA, NB] NA NI

lemma checks_nth_left
    ensures checks NTH_SRC [Fact 0, Fact 1, Fact 2, Structure (App (Prim term.Not) [NTH_EQ]) 0, NthLeft [NA, NB] NI, Resolve [] [0, 1, 2, 3, 4]]
# Without it, nothing gives the equality.
lemma checks_rejects_without_nth_left
    ensures not (checks NTH_SRC [Fact 0, Fact 1, Fact 2, Structure (App (Prim term.Not) [NTH_EQ]) 0, Resolve [] [0, 1, 2, 3]])
# At a mismatched term, its clause is about another index, or another
# first part, and doesn't resolve with the facts.
lemma checks_rejects_nth_left_other_index
    ensures not (checks NTH_SRC [Fact 0, Fact 1, Fact 2, Structure (App (Prim term.Not) [NTH_EQ]) 0, NthLeft [NA, NB] (int 0),
                                 Resolve [] [0, 1, 2, 3, 4]])
lemma checks_rejects_nth_left_other_first_part
    ensures not (checks NTH_SRC [Fact 0, Fact 1, Fact 2, Structure (App (Prim term.Not) [NTH_EQ]) 0, NthLeft [NB, NA] NI,
                                 Resolve [] [0, 1, 2, 3, 4]])

# With a weaker bound, `i` at most `a`'s length, the clause's own bound
# `(< i (seq.len a))` is left: the refutation is refused.
let NTH_PAST_SRC = b"(set-logic ALL)(declare-const a (Seq Int))(declare-const b (Seq Int))(declare-const i Int)(assert (<= 0 i))(assert (<= i (seq.len a)))(assert (not (= (seq.nth (seq.++ a b) i) (seq.nth a i))))(assert (not false))(check-sat)"

lemma checks_rejects_nth_left_weak_bound
    ensures not (checks NTH_PAST_SRC [Fact 0, Fact 1, Fact 2, Structure (App (Prim term.Not) [NTH_EQ]) 0, NthLeft [NA, NB] NI,
                                      Resolve [] [0, 1, 2, 3, 4]])

# Each step is accepted at well-sorted terms…
lemma run_accepts_nth_steps
    ensures accepted NTH_SRC [NthUnit (int 3), NthUnit NI, NthLeft [NA, NB] NI, NthLeft [NA, NB, NA] NI, NthLeft [NA, NB] (int 1)]
# … and refused where it has no clause (a concatenation of fewer than two
# parts) or its atoms no sort: an open term, an index that isn't an
# integer, a first part that isn't a sequence.
lemma run_rejects_nth_left_one_part
    ensures not (accepted NTH_SRC [NthLeft [NA] NI])
lemma run_rejects_nth_left_no_parts
    ensures not (accepted NTH_SRC [NthLeft [] NI])
lemma run_rejects_nth_unit_open_term
    ensures not (accepted NTH_SRC [NthUnit (Var 0)])
lemma run_rejects_nth_left_sequence_index
    ensures not (accepted NTH_SRC [NthLeft [NA, NB] NA])
lemma run_rejects_nth_left_first_not_sequence
    ensures not (accepted NTH_SRC [NthLeft [int 3, NA] NI])
# … or parts of different sorts: `a` a sequence of `Int`, `(seq.unit a)`
# one of sequences.
lemma run_rejects_nth_left_mixed_sorts
    ensures not (accepted NTH_SRC [NthLeft [NA, App (Prim term.SeqUnit) [NA]] NI])
# An empty part is a part like any other, first or not.
let EMPTY = App (term.EmptySeq (term.Seq term.Int)) []

lemma run_accepts_nth_left_empty_part
    ensures accepted NTH_SRC [NthLeft [EMPTY, NA] NI, NthLeft [NA, EMPTY, NB] NI]

# Elements of other sorts: `p` a `Bool`, `s` and `t` sequences of `Bool`.
let NTH_BOOL = b"(set-logic ALL)(declare-const p Bool)(declare-const s (Seq Bool))(declare-const t (Seq Bool))(declare-const i Int)(assert (not false))(check-sat)"

lemma run_accepts_nth_of_bools
    ensures accepted NTH_BOOL [NthUnit (App (Fun 0) []), NthLeft [App (Fun 1) [], App (Fun 2) []] (App (Fun 3) [])]

# In `SEQ_M` (`a` = `[1, 2]`, `b` = `[3]`), each clause holds where its
# atoms have values…
lemma nth_unit_holds
    ensures holds_with SEQ SEQ_M (NthUnit (int 3)) and holds_with SEQ SEQ_M (NthUnit SA)
lemma nth_left_holds
    ensures holds_with SEQ SEQ_M (NthLeft [SA, SB] (int 0)) and holds_with SEQ SEQ_M (NthLeft [SA, SB] (int 1))
lemma nth_left_three_parts_holds
    ensures holds_with SEQ SEQ_M (NthLeft [SA, SB, SA] (int 0)) and holds_with SEQ SEQ_M (NthLeft [SA, SB, SA] (int 1))
lemma nth_left_empty_middle_holds
    ensures holds_with SEQ SEQ_M (NthLeft [SA, EMPTY, SB] (int 1))
# … past `a`, `(seq.nth a 2)` has none (the model doesn't say), so nothing is
# claimed there…
lemma nth_past_end_has_no_value
    ensures not (model.has_value (context SEQ) SEQ_M (model.nth_of SA (int 2)))
lemma eval_nth_of_concat
    ensures model.eval (context SEQ) SEQ_M (model.nth_of AB (int 1)) == Ok (model.Integer 2)
# … unless the model says: in `SEQ_OUT`, every element outside a sequence is
# 0, so the clause has a value at `i` = `len a`, at a negative `i`, and
# where the first part is empty, and holds there because a bound is false.
let SEQ_OUT = model.without_arrays (\f _ -> if f == 0 then Some (model.Sequence [model.Integer 1, model.Integer 2]) else Some (model.Sequence [model.Integer 3])) (\_ -> None) (\_ -> None) (\_ _ _ -> Some (model.Integer 0)) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma eval_nth_outside_from_model
    ensures model.eval (context SEQ) SEQ_OUT (model.nth_of SA (int 2)) == Ok (model.Integer 0)
lemma nth_left_atom_false_outside
    ensures model.fails (context SEQ) SEQ_OUT (model.nth_left_atom [SA, SB] SA (int 2))
lemma nth_left_holds_outside_bounds
    ensures holds_with SEQ SEQ_OUT (NthLeft [SA, SB] (int 2)) and holds_with SEQ SEQ_OUT (NthLeft [SA, SB] (model.numeral (-1)))
lemma nth_left_holds_empty_first_part
    ensures holds_with SEQ SEQ_OUT (NthLeft [EMPTY, SB] (int 0))
# … and a clause built wrongly, `(a ++ b)`'s element taken as `b`'s, is
# false there.
lemma nth_from_wrong_part_false
    ensures model.fails (context SEQ) SEQ_M (cert.eq (model.nth_of AB (int 0)) (model.nth_of SB (int 0)))

# ── Division by a numeral ────────────────────────────────────────────────────

# `x` is the 0th function, an `Int`; `s` the 1st, a sequence. The fact
# says `(mod x 3)` is 3 or more, which no remainder by 3 is.
let DIV = b"(set-logic ALL)(declare-const x Int)(declare-const s (Seq Int))(assert (>= (mod x 3) 3))(assert (not false))(check-sat)"
let DX = App (Fun 0) []
let DS = App (Fun 1) []

# `ModBelow` gives `(<= (mod x 3) 2)`; with the fact, `3 <= 2`.
lemma checks_mod_below
    ensures checks DIV [Fact 0, ModBelow DX 3, Linear [yes (op term.Ge (model.mod_of DX 3) (int 3)), yes (model.mod_below_atom DX 3)] [1, 1],
                        Resolve [] [0, 1, 2]]
# Without it, the fact alone has no linear contradiction: refused.
lemma checks_rejects_without_mod_below
    ensures not (checks DIV [Fact 0, Linear [yes (op term.Ge (model.mod_of DX 3) (int 3))] [1], Resolve [] [0, 1]])

# Each step is accepted at an `Int` term and a nonzero `k`, negative too…
lemma run_accepts_division_steps
    ensures accepted DIV [DivMod DX 3, ModNonneg DX 3, ModBelow DX 3]
lemma run_accepts_division_negative_k
    ensures accepted DIV [DivMod DX (-3), ModNonneg DX (-3), ModBelow DX (-3), DivMod (op term.Add DX (int 1)) 7]
# … and refused at `k` 0 (no clause) and at a term that isn't an `Int`.
lemma run_rejects_division_by_zero
    ensures not (accepted DIV [DivMod DX 0]) and not (accepted DIV [ModNonneg DX 0]) and not (accepted DIV [ModBelow DX 0])
lemma run_rejects_division_of_sequence
    ensures not (accepted DIV [DivMod DS 3]) and not (accepted DIV [ModNonneg DS 3]) and not (accepted DIV [ModBelow DS 3])
# … and at an open term: `Var 0` is no closed `Int`.
lemma run_rejects_division_of_open_term
    ensures not (accepted DIV [DivMod (Var 0) 3]) and not (accepted DIV [ModNonneg (Var 0) 3]) and not (accepted DIV [ModBelow (Var 0) 3])

# `k` is written as `(- 3)` where it is negative, as the query writes it,
# and the bound is `|k| - 1`.
lemma numeral_negative_written_neg
    ensures model.numeral (-3) == App (Prim term.Neg) [int 3] and model.numeral 3 == int 3
lemma mod_below_atom_absolute_bound
    ensures model.mod_below_atom DX (-3) == op term.Le (model.mod_of DX (-3)) (int 2)

# In a model with `x` = -7, each step's clause holds, by 3 and by -3
# (Euclidean: -7 = 3 * -3 + 2 = -3 * 3 + 2)…
let DIV_M = model.without_arrays (\f _ -> if f == 0 then Some (model.Integer (-7)) else Some (model.Sequence [])) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma division_clauses_hold_by_three
    ensures holds_with DIV DIV_M (DivMod DX 3) and holds_with DIV DIV_M (ModNonneg DX 3) and holds_with DIV DIV_M (ModBelow DX 3)
lemma division_clauses_hold_by_minus_three
    ensures holds_with DIV DIV_M (DivMod DX (-3)) and holds_with DIV DIV_M (ModNonneg DX (-3)) and holds_with DIV DIV_M (ModBelow DX (-3))
lemma eval_div_euclidean
    ensures model.eval (context DIV) DIV_M (model.div_of DX 3) == Ok (model.Integer (-3))
lemma eval_mod_negative_divisor
    ensures model.eval (context DIV) DIV_M (model.mod_of DX (-3)) == Ok (model.Integer 2)
# … and a clause built wrongly, the bound one too small, is false there.
lemma mod_bound_too_small_false
    ensures model.fails (context DIV) DIV_M (op term.Le (model.mod_of DX 3) (int 1))

# ── Division by a term ───────────────────────────────────────────────────────

# `x` and `y` are the 0th and 1st functions, `Int`s; `s` the 2nd, a
# sequence. The facts say `y` is positive and `(mod x y)` at least `y`,
# which no remainder by a positive `y` is.
let BY = b"(set-logic ALL)(declare-const x Int)(declare-const y Int)(declare-const s (Seq Int))(assert (> y 0))(assert (>= (mod x y) y))(assert (not false))(check-sat)"
let BX = App (Fun 0) []
let BY_Y = App (Fun 1) []
let BS = App (Fun 2) []
let BMOD = model.mod_by BX BY_Y

lemma mod_nonneg_by_clause
    ensures cert.step_clause (context BY) (goal BY) (ModNonnegBy BX BY_Y)
            == Some [yes (cert.eq BY_Y (int 0)), yes (op term.Ge BMOD (int 0))]
lemma mod_below_pos_clause
    ensures cert.step_clause (context BY) (goal BY) (ModBelowPos BX BY_Y) == Some [yes (op term.Le BY_Y (int 0)), yes (op term.Lt BMOD BY_Y)]
lemma mod_below_neg_clause
    ensures cert.step_clause (context BY) (goal BY) (ModBelowNeg BX BY_Y)
            == Some [yes (op term.Ge BY_Y (int 0)), yes (op term.Lt BMOD (App (Prim term.Neg) [BY_Y]))]

# Each step is accepted at `Int` terms, `k` a numeral too (its clause is
# true, if of no use)…
lemma run_accepts_mod_by_steps
    ensures accepted BY [ModNonnegBy BX BY_Y, ModBelowPos BX BY_Y, ModBelowNeg BX BY_Y]
lemma run_accepts_mod_by_numerals
    ensures accepted BY [ModNonnegBy (op term.Add BX (int 1)) (op term.Sub BY_Y BX), ModBelowPos BX (int 0), ModBelowNeg BX (int 3)]
# … and refused at a term that isn't an `Int`, and at an open one.
lemma run_rejects_mod_by_sequence
    ensures not (accepted BY [ModNonnegBy BS BY_Y]) and not (accepted BY [ModBelowPos BX BS]) and not (accepted BY [ModBelowNeg BS BS])
lemma run_rejects_mod_by_open_term
    ensures not (accepted BY [ModNonnegBy (Var 0) BY_Y]) and not (accepted BY [ModBelowPos BX (Var 0)])

# In a model with `x` = -7, each step's clause holds at `y` = 3, -3 and
# 0, where the model gives `(mod -7 0)` as -5 (a remainder by 0 is any
# integer): there the first atom of each clause is the one that holds…
fn by_model y -> m : y~Int, m~Model
    let funs = \f _ -> if f == 0 then Some (model.Integer (-7)) else if f == 1 then Some (model.Integer y) else Some (model.Sequence [])
    model.without_arrays funs (\_ -> None) (\_ -> Some (-5)) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma mod_by_clauses_hold_at_three
    ensures holds_with BY (by_model 3) (ModNonnegBy BX BY_Y) and holds_with BY (by_model 3) (ModBelowPos BX BY_Y)
            and holds_with BY (by_model 3) (ModBelowNeg BX BY_Y)
lemma mod_by_clauses_hold_at_minus_three
    ensures holds_with BY (by_model (-3)) (ModNonnegBy BX BY_Y) and holds_with BY (by_model (-3)) (ModBelowPos BX BY_Y)
            and holds_with BY (by_model (-3)) (ModBelowNeg BX BY_Y)
lemma mod_by_clauses_hold_at_zero
    ensures holds_with BY (by_model 0) (ModNonnegBy BX BY_Y) and holds_with BY (by_model 0) (ModBelowPos BX BY_Y)
            and holds_with BY (by_model 0) (ModBelowNeg BX BY_Y)
lemma eval_mod_by_zero_from_model
    ensures model.eval (context BY) (by_model 0) BMOD == Ok (model.Integer (-5))
lemma eval_mod_by_minus_three
    ensures model.eval (context BY) (by_model (-3)) BMOD == Ok (model.Integer 2)
# … and a clause without its first atom, the bound alone, is false at 0.
lemma mod_by_bound_alone_false_at_zero
    ensures model.fails (context BY) (by_model 0) (op term.Ge BMOD (int 0))

# `ModBelowPos` and the facts refute the query: `y > 0`, so `(mod x y) < y`,
# against `(mod x y) >= y`.
let Y_POS = op term.Gt BY_Y (int 0)
let NOT_BELOW = op term.Ge BMOD BY_Y

lemma checks_mod_below_pos
    ensures checks BY [Fact 0, Fact 1, ModBelowPos BX BY_Y, Linear [yes NOT_BELOW, yes (op term.Lt BMOD BY_Y)] [1, 1],
                       Linear [yes Y_POS, yes (op term.Le BY_Y (int 0))] [1, 1], Resolve [] [0, 1, 4, 2, 3]]
# Without it, the facts have no linear contradiction: refused.
lemma checks_rejects_without_mod_below_pos
    ensures not (checks BY [Fact 0, Fact 1, Linear [yes Y_POS, yes NOT_BELOW] [1, 1], Resolve [] [0, 1, 2]])

# ── Products of two terms ────────────────────────────────────────────────────

# `x` and `y` are the 0th and 1st functions, `Int`s; `s` the 2nd, a
# sequence. The facts say `x` is at least 1, `y` positive, and `(* x y)`
# below `y`, which no such product is.
let MUL = b"(set-logic ALL)(declare-const x Int)(declare-const y Int)(declare-const s (Seq Int))(assert (>= x 1))(assert (> y 0))(assert (< (* x y) y))(assert (not false))(check-sat)"
let MX = App (Fun 0) []
let MY = App (Fun 1) []
let MS = App (Fun 2) []
let MP = model.mul_of MX MY
let ALL_MUL = [MulNonneg MX MY, MulNonpos MX MY, MulMixed MX MY, MulMixedRev MX MY, MulAtLeastRight MX MY, MulAtLeastLeft MX MY]

lemma mul_nonneg_clause
    ensures cert.step_clause (context MUL) (goal MUL) (MulNonneg MX MY)
            == Some [yes (op term.Lt MX (int 0)), yes (op term.Lt MY (int 0)), yes (op term.Ge MP (int 0))]
lemma mul_at_least_right_clause
    ensures cert.step_clause (context MUL) (goal MUL) (MulAtLeastRight MX MY)
            == Some [yes (op term.Lt MX (int 1)), yes (op term.Lt MY (int 0)), yes (op term.Ge MP MY)]
lemma mul_at_least_left_clause
    ensures cert.step_clause (context MUL) (goal MUL) (MulAtLeastLeft MX MY)
            == Some [yes (op term.Lt MY (int 1)), yes (op term.Lt MX (int 0)), yes (op term.Ge MP MX)]

# Each step is accepted at `Int` terms, numerals too…
lemma run_accepts_product_steps
    ensures accepted MUL ALL_MUL
lemma run_accepts_product_numerals
    ensures accepted MUL [MulNonneg (op term.Add MX (int 1)) MY, MulMixed (int 3) MY, MulAtLeastLeft MX MX]
# … and refused at a term that isn't an `Int`, and at an open one.
lemma run_rejects_product_of_sequence
    ensures not (accepted MUL [MulNonneg MS MY]) and not (accepted MUL [MulAtLeastRight MX MS])
lemma run_rejects_product_of_open_term
    ensures not (accepted MUL [MulMixed (Var 0) MY]) and not (accepted MUL [MulAtLeastLeft MX (Var 0)])

# In models with `x` and `y` of each sign, every step's clause holds…
fn mul_model vx vy -> m : vx~Int, vy~Int, m~Model
    let funs = \f _ -> if f == 0 then Some (model.Integer vx) else if f == 1 then Some (model.Integer vy) else Some (model.Sequence [])
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

fn all_hold vx vy steps -> r : vx~Int, vy~Int, steps~List cert.Step, r~Bool
    match steps
        []        -> True
        s :: rest -> holds_with MUL (mul_model vx vy) s and all_hold vx vy rest

lemma product_clauses_hold_nonzero_signs
    ensures all_hold 3 4 ALL_MUL and all_hold (-3) 4 ALL_MUL and all_hold 3 (-4) ALL_MUL and all_hold (-3) (-4) ALL_MUL
lemma product_clauses_hold_with_zero_one
    ensures all_hold 0 (-4) ALL_MUL and all_hold 1 0 ALL_MUL and all_hold 1 5 ALL_MUL and all_hold 0 0 ALL_MUL
lemma eval_product
    ensures model.eval (context MUL) (mul_model (-3) 4) MP == Ok (model.Integer (-12))
# … and a clause without its first two atoms is false where they hold:
# at `x` = -3, `y` = 4 the product isn't at least 0.
lemma product_bound_alone_false
    ensures model.fails (context MUL) (mul_model (-3) 4) (op term.Ge MP (int 0))

# `MulAtLeastRight` and the facts refute the query: `x >= 1` and `y > 0`,
# so `(* x y) >= y`, against `(* x y) < y`.
let X_AT_LEAST = op term.Ge MX (int 1)
let Y_POS_M = op term.Gt MY (int 0)
let BELOW_Y = op term.Lt MP MY

lemma checks_mul_at_least_right
    ensures checks MUL [Fact 0, Fact 1, Fact 2, MulAtLeastRight MX MY, Linear [yes X_AT_LEAST, yes (op term.Lt MX (int 1))] [1, 1],
                        Linear [yes Y_POS_M, yes (op term.Lt MY (int 0))] [1, 1], Linear [yes BELOW_Y, yes (op term.Ge MP MY)] [1, 1],
                        Resolve [] [0, 1, 2, 4, 5, 3, 6]]
# Without it, the facts have no linear contradiction: refused.
lemma checks_rejects_without_mul_at_least
    ensures not (checks MUL [Fact 0, Fact 1, Fact 2, Linear [yes X_AT_LEAST, yes Y_POS_M, yes BELOW_Y] [1, 1, 1], Resolve [] [0, 1, 2, 3]])

# ── Constants' definitions ───────────────────────────────────────────────────

# `n` is the 0th function; `d`, defined as `(+ n 1)`, the 1st, as `ckc`
# names a `let`'s value; `s`, defined with a parameter, the 2nd; `r`,
# defined recursively, the 3rd. The goal is `(> d n)`.
let DEF = b"(set-logic ALL)(declare-const n Int)(define-fun d () Int (+ n 1))(define-fun s ((x Int)) Int (+ x 1))(define-fun-rec r () Int (+ r 1))(assert (not (> d n)))(check-sat)"
let DN = App (Fun 0) []
let DD = App (Fun 1) []
let D_IS = cert.eq DD (op term.Add DN (int 1))

lemma def_parses
    ensures parses DEF
# `Define`'s clause is the equation, from the definition alone…
lemma define_clause_is_equation
    ensures cert.step_clause (context DEF) (goal DEF) (Define 1) == Some [yes D_IS]
lemma run_accepts_define
    ensures accepted DEF [Define 1]
# … and there is none for a function that is declared, defined with
# parameters, defined recursively, or past the last.
lemma define_declared_or_parameters_no_clause
    ensures cert.step_clause (context DEF) (goal DEF) (Define 0) == None and cert.step_clause (context DEF) (goal DEF) (Define 2) == None
lemma define_recursive_or_past_end_no_clause
    ensures cert.step_clause (context DEF) (goal DEF) (Define 3) == None and cert.step_clause (context DEF) (goal DEF) (Define 4) == None

# The clause holds in a model where `d` is `n + 1`, as in every model of
# the definition, and not in one where `d` is something else: the step
# rests on `checks_sound`'s `definitions`.
fn def_model d -> m : d~Int, m~Model
    model.without_arrays (\f _ -> if f == 0 then Some (model.Integer 4) else Some (model.Integer d)) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma define_holds_where_defined
    ensures holds_with DEF (def_model 5) (Define 1)
lemma define_fails_elsewhere
    ensures not (holds_with DEF (def_model 7) (Define 1))

# The search refutes the query with it.
lemma solve_proves_with_definition
    ensures solve.verdict (solve.solve (solve.prepare (context DEF)) (goal DEF) (Limits 100000)).answer == Proved

# ── `ite` terms ──────────────────────────────────────────────────────────────

# `x` is the 0th function, an `Int`; `s` the 1st, a sequence. The fact
# says `(ite (<= x 0) 0 x)` is negative, which it is at no `x`.
let ITE = b"(set-logic ALL)(declare-const x Int)(declare-const s (Seq Int))(assert (< (ite (<= x 0) 0 x) 0))(assert (not false))(check-sat)"
let IX = App (Fun 0) []
let IS = App (Fun 1) []
let NONPOS = op term.Le IX (int 0)
let CLAMP = model.ite_of NONPOS (int 0) IX

# The steps' clauses, from the term alone.
lemma ite_then_clause
    ensures cert.step_clause (context ITE) (goal ITE) (IteThen CLAMP) == Some [Lit False NONPOS, yes (cert.eq CLAMP (int 0))]
lemma ite_else_clause
    ensures cert.step_clause (context ITE) (goal ITE) (IteElse CLAMP) == Some [yes NONPOS, yes (cert.eq CLAMP IX)]

# Accepted at an `Int` `ite` and at one of sequences…
lemma run_accepts_ite_of_int
    ensures accepted ITE [IteThen CLAMP, IteElse CLAMP]
lemma run_accepts_ite_of_sequences
    ensures accepted ITE [IteThen (model.ite_of NONPOS IS (App (Prim term.SeqUnit) [IX])), IteElse (model.ite_of NONPOS IS IS)]
# … and refused at a term that isn't an `ite` (no clause), at an open
# one, at one whose condition isn't a `Bool`, and at one whose branches
# differ in sort.
lemma run_rejects_ite_step_not_ite
    ensures not (accepted ITE [IteThen IX]) and not (accepted ITE [IteElse IX])
lemma run_rejects_ite_wrong_arity
    ensures not (accepted ITE [IteThen (App (Prim term.Ite) [NONPOS, IX])]) and not (accepted ITE [IteElse (App (Prim term.Ite) [NONPOS, IX, IX, IX])])
lemma run_rejects_ite_open_term
    ensures not (accepted ITE [IteThen (model.ite_of (Var 0) (int 0) IX)]) and not (accepted ITE [IteElse (model.ite_of NONPOS (Var 0) IX)])
lemma run_rejects_ite_condition_not_bool
    ensures not (accepted ITE [IteThen (model.ite_of IX (int 0) IX)]) and not (accepted ITE [IteElse (model.ite_of IX (int 0) IX)])
lemma run_rejects_ite_branches_differ
    ensures not (accepted ITE [IteThen (model.ite_of NONPOS IS IX)]) and not (accepted ITE [IteElse (model.ite_of NONPOS IS IX)])
# A `Bool` `ite` is accepted: the clause is sound at any sort (the search
# makes none there; `term.structure` has it).
lemma run_accepts_ite_of_bools
    ensures accepted ITE [IteThen (model.ite_of NONPOS NONPOS (op term.Ge IX (int 0))), IteElse (model.ite_of NONPOS NONPOS NONPOS)]

# In a model with `x` = -7, each clause holds and the term is 0…
let ITE_M = model.without_arrays (\f _ -> if f == 0 then Some (model.Integer (-7)) else Some (model.Sequence [])) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma ite_clauses_hold
    ensures holds_with ITE ITE_M (IteThen CLAMP) and holds_with ITE ITE_M (IteElse CLAMP)
lemma eval_ite_clamps
    ensures model.eval (context ITE) ITE_M CLAMP == Ok (model.Integer 0)
# … and a clause built wrongly, the condition with the other branch, is
# false there. (`cert` can't be handed such a clause: it makes the clause
# from `t` itself, so there is no refusal of one to test.)
lemma ite_wrong_branch_clause_false
    ensures not (cert.clause_holds (context ITE) ITE_M [Lit False NONPOS, yes (cert.eq CLAMP IX)])

# The search refutes the fact with them: no `x` makes the term negative.
lemma solve_proves_ite_nonnegative
    ensures solve.verdict (solve.solve (solve.prepare (context ITE)) (goal ITE) (Limits 100000)).answer == Proved

# ── The `Invalid` theorem, from outside ─────────────────────────────────────
# `smt.cert`'s theorems about a refuted query, used as a module that imports
# them would: through exported statements only. A proof isn't given the
# value of a closed computation such as `cert.checks (context AND) …` (a
# value known at compile time reaches only a place that expects a
# constant), so each lemma takes those facts as premises, and a `check`
# beside it shows they hold.

# `p` is `(+ n 1)`; the fact `(= (p 1) 2)` holds, and the goal is `false`.
# Refuted in a model that says nothing, since unfolding needs no answer.
let PLAIN = b"(set-logic ALL)(define-fun p ((n Int)) Int (+ n 1))(assert (= (p 1) 2))(assert (not false))(check-sat)"
let SILENT = model.without_arrays (\_ _ -> None) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

lemma plain_refuted_by_silent_model
    ensures model.refutes (context PLAIN) (goal PLAIN) SILENT

# The `Invalid` theorem at it: given that `p` terminates, the fact holds and
# the goal is false in the completed model.
lemma plain_invalid fuel_of : fuel_of~(Nat -> List Value -> Nat),
                              refuted: model.refutes (context PLAIN) (goal PLAIN) SILENT,
                              terminates: (forall n d vs : n~Nat, d~term.Def, vs~List Value, contains (term.defs (context PLAIN)) (n, d),
                                           model.values_of_sorts (context PLAIN) (model.completed_base (context PLAIN) SILENT) (term.var_sorts d.params) vs,
                                           model.unfolds_within (context PLAIN) SILENT n vs (fuel_of n vs))
    ensures model.holds_all (context PLAIN) (model.completed (context PLAIN) SILENT fuel_of) (term.facts (context PLAIN))
        and model.fails (context PLAIN) (model.completed (context PLAIN) SILENT fuel_of) (goal PLAIN)
    proof
        have cert.invalid_sound (context PLAIN) (goal PLAIN) SILENT fuel_of

# `checks_sound`'s premises, met in the completed model of any model that
# refutes `AND`, at `GOOD`'s terms: `AND` has no definitions, so
# `terminates` asks nothing (`checks AND GOOD` and `term.defs (context AND)
# == []` are `check`ed above).
lemma and_premises m fuel_of : m~Model, fuel_of~(Nat -> List Value -> Nat),
                               checked: cert.checks (context AND) (goal AND) (Refutation GOOD),
                               no_defs: term.defs (context AND) == [],
                               model.refutes (context AND) (goal AND) m,
                               buildable: (forall t : t~Term, contains (cert.terms (context AND) (goal AND) (Refutation GOOD)) t,
                                           model.buildable (context AND) m t)
    ensures model.holds (context AND) (model.completed (context AND) m fuel_of) (goal AND)
    proof
        let c = context AND
        let g = goal AND
        let cm = model.completed c m fuel_of
        have model.refutes_is c g m
        have cert.invalid_sound c g m fuel_of
        have cert.steps_booleans c g (Refutation GOOD)
        have cert.completed_frame c g m fuel_of (cert.terms_of c g GOOD)
        have cert.checks_sound c g (Refutation GOOD) cm

# So no model refutes `AND` at which `GOOD`'s terms are buildable.
lemma and_never_refuted m : m~Model,
                            checked: cert.checks (context AND) (goal AND) (Refutation GOOD),
                            no_defs: term.defs (context AND) == [],
                            buildable: (forall t : t~Term, contains (cert.terms (context AND) (goal AND) (Refutation GOOD)) t,
                                        model.buildable (context AND) m t)
    ensures not (model.refutes (context AND) (goal AND) m)
    proof
        if model.refutes (context AND) (goal AND) m
            have cert.never_both (context AND) (goal AND) (Refutation GOOD) m (\_ _ -> 0)
        else
            auto

# The `buildable` premise is met, at a model that says nothing.
lemma and_terms_buildable_in_silent_model
    ensures list.all (\t -> model.buildable (context AND) SILENT t) (cert.terms (context AND) (goal AND) (Refutation GOOD))
