# cert_checks.ck — `check`s of `smt.cert`: refutations `checks` accepts,
# each changed in one way it must reject (a hint that leaves two literals
# open, a clause number past those added, a last clause that isn't empty,
# an atom that isn't a closed `Bool`, a structure clause that isn't one, a
# chain of equalities that doesn't connect, a linear combination that
# doesn't cancel, a datatype step at the wrong constructor or sort, an
# unfolding of a function with no definition or at the wrong arguments, an
# `ite` step at a term that isn't one), the arithmetic, datatype and
# definition steps (`Unfold`, `IteThen`, `IteElse`) at models, and what
# `smt.solve` finds (more in `solve_checks.ck`). Every `ckc check` of this
# file runs them.

module cert_checks

import std.collection.list
import smtlib (Query)
import term (Sort, Term, Context, Var, App, Prim, Num, Boolean, Fun, Con, Is, Sel, Eq, Lam)
import cert (Refutation, Lit, Fact, NotGoal, Structure, Resolve, Refl, Symm, Trans, Cong, Linear, EqLe, EqGe, Split)
import cert (SelCon, IsCon, Distinct, Inject, Shape, LenNonneg, LenUnit, LenConcat, NthUnit, NthLeft, DivMod, ModNonneg, ModBelow, ModNonnegBy, ModBelowPos, ModBelowNeg,
             MulNonneg, MulNonpos, MulMixed, MulMixedRev, MulAtLeastRight, MulAtLeastLeft,
             IteThen, IteElse, Define, Unfold)
import model (Model, Value, Truth, Element, ArrayElem, Countable, Constructed, Integer)
import solve (Limits, Proved, GaveUp, Incomplete)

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

check checks AND GOOD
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
check accepted UNCITED GOOD and not (checks UNCITED GOOD)
check accepted UNDER_LET GOOD and not (checks UNDER_LET GOOD)
check accepted UNDER_LAMBDA GOOD and not (checks UNDER_LAMBDA GOOD)
check accepted IN_AXIOM GOOD and not (checks IN_AXIOM GOOD)
check accepted IN_DEFINITION GOOD and not (checks IN_DEFINITION GOOD)
# In the goal `(or q (forall …))`: `(and p q)` gives `q`, so the goal.
let IN_GOAL = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (and p q))(assert (not (or q " ++ ALL_X
    ++ b")))(check-sat)"
let IN_GOAL_STEPS = [Fact 0, NotGoal, Structure PQ 2, Structure (goal IN_GOAL) 1, Resolve [] [0, 2, 3, 1]]
check accepted IN_GOAL IN_GOAL_STEPS and not (checks IN_GOAL IN_GOAL_STEPS)
# The hints out of order: clause 2 has two literals open first.
check not (checks AND [Fact 0, NotGoal, Structure PQ 2, Resolve [] [2, 0, 1]])
# A clause number past those added.
check not (checks AND [Fact 0, NotGoal, Structure PQ 2, Resolve [] [0, 2, 7]])
# The last clause isn't empty.
check not (checks AND [Fact 0, NotGoal, Structure PQ 2])
# No step at all.
check not (checks AND [])
# A clause derived first, then used: `[q]` from 0 and 2, then the empty one.
check checks AND [Fact 0, NotGoal, Structure PQ 2, Resolve [Lit True Q] [0, 2], Resolve [] [3, 1]]
# A derived clause that doesn't follow: `[p]` from `[¬q]` alone.
check not (checks AND [Fact 0, NotGoal, Structure PQ 2, Resolve [Lit True P] [1], Resolve [] [3, 1]])
# A structure clause that isn't one of the term's: the conjunction has
# clauses 0 to 2.
check not (checks AND [Fact 0, NotGoal, Structure PQ 3, Resolve [] [0, 2, 1]])
# An atom that isn't a closed `Bool`: `(= 1 1 1)` has no sort, `1` isn't a
# `Bool`, and `Var 0` isn't closed.
check not (checks AND [Resolve [Lit True (App (Prim Eq) [App (Num 1) [], App (Num 1) [], App (Num 1) []])] []])
check not (checks AND [Resolve [Lit True (App (Num 1) [])] []])
check not (checks AND [Structure (App (Prim term.Not) [Var 0]) 0, Resolve [] [0]])
# A fact that isn't there.
check not (checks AND [Fact 1, NotGoal, Structure PQ 2, Resolve [] [0, 2, 1]])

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

check checks CHAIN CHAINED
# A wrong chain: `a = c`, `c = b` gives `a = b`, which isn't the goal.
check not (checks CHAIN [Fact 0, Fact 1, NotGoal, Trans A C B, Resolve [] [0, 1, 3, 2]])
# Transitivity's middle term must be the one the facts share.
check not (checks CHAIN [Fact 0, Fact 1, NotGoal, Trans A C C, Resolve [] [0, 1, 3, 2]])
# The same chain with the first fact the other way round: symmetry first.
let FLIPPED = euf b"(assert (= b a))(assert (= b c))" b"(= a c)"
check checks FLIPPED [Fact 0, Fact 1, NotGoal, Symm B A, Trans A B C, Resolve [] [0, 3, 1, 4, 2]]
check not (checks FLIPPED CHAINED)
# Reflexivity: `(= a a)` follows from nothing.
check checks (euf b"" b"(= a a)") [NotGoal, Refl A, Resolve [] [1, 0]]
# An atom that isn't a closed `Bool`: `a` and `1` have different sorts.
check not (checks CHAIN [Symm A (App (Num 1) []), Resolve [] [0]])

# Congruence under a function of two arguments: `(= a b)` gives
# `(= (f a c) (f b c))`; the shared argument `c` needs no literal.
let FAC = App (Fun 0) [A, C]
let FBC = App (Fun 0) [B, C]
let UNDER_F = euf b"(assert (= a b))" b"(= (f a c) (f b c))"
let UNDER_F_STEPS = [Fact 0, NotGoal, Cong (Fun 0) [A, C] [B, C], Resolve [] [0, 2, 1]]

check checks UNDER_F UNDER_F_STEPS
check cert.step_clause (context UNDER_F) (goal UNDER_F) (Cong (Fun 0) [A, C] [B, C])
    == Some [Lit False (cert.eq A B), Lit True (cert.eq FAC FBC)]
# Arguments of different numbers: no clause.
check not (checks UNDER_F [Fact 0, NotGoal, Cong (Fun 0) [A, C] [B], Resolve [] [0, 2, 1]])
check cert.step_clause (context UNDER_F) (goal UNDER_F) (Cong (Fun 0) [A, C] [B]) == None
# Congruence needs the arguments equal: `(= a b)` says nothing of `(f a a)`
# and `(f b c)`.
check not (checks (euf b"(assert (= a b))" b"(= (f a a) (f b c))")
           [Fact 0, NotGoal, Cong (Fun 0) [A, A] [B, C], Resolve [] [0, 2, 1]])

# Congruence through a constructor: `(= a b)` gives `(= (mk a c) (mk b c))`.
let PAIR = b"(set-logic ALL)(declare-sort U 0)(declare-datatypes ((P 0)) (((mk (fst U) (snd U)))))(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (not (= (mk a c) (mk b c))))(check-sat)"
let MK = Con 0 0 []
let PA = App (Fun 0) []
let PB = App (Fun 1) []
let PC = App (Fun 2) []

check checks PAIR [Fact 0, NotGoal, Cong MK [PA, PC] [PB, PC], Resolve [] [0, 2, 1]]

# The premises of `checks_sound` can be met for the chain: with `a`, `b`
# and `c` the same element, the facts hold and every term used has a value.
fn all_one -> m : m~Model
    let funs = \f vs -> if f == 0 then None else if vs == [] then Some (Element 0) else None
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check model.holds_all (context CHAIN) all_one (term.facts (context CHAIN))
check list.all (\t -> model.has_value (context CHAIN) all_one t) (cert.terms (context CHAIN) (goal CHAIN) (Refutation CHAINED))
check model.holds (context CHAIN) all_one (goal CHAIN)

# With every function `Element 0` (`f` included), the premises are met for
# the congruence too: the facts hold, every term used has a value, and so
# the goal holds.
fn all_zero -> m : m~Model
    let funs = \_ _ -> Some (Element 0)
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check model.holds_all (context UNDER_F) all_zero (term.facts (context UNDER_F))
let UNDER_F_TERMS = cert.terms (context UNDER_F) (goal UNDER_F) (Refutation UNDER_F_STEPS)
check list.all (\t -> model.has_value (context UNDER_F) all_zero t) UNDER_F_TERMS
check model.holds (context UNDER_F) all_zero (goal UNDER_F)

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

check checks UNDER_ITE UNDER_ITE_STEPS
check model.holds_all (context UNDER_ITE) p_true (term.facts (context UNDER_ITE))
let UNDER_ITE_TERMS = cert.terms (context UNDER_ITE) (goal UNDER_ITE) (Refutation UNDER_ITE_STEPS)
check list.all (\t -> model.has_value (context UNDER_ITE) p_true t) UNDER_ITE_TERMS
check model.holds (context UNDER_ITE) p_true (goal UNDER_ITE)
# Conditions that differ need their own literal: `(= a b)` says nothing
# of `(ite p a c)` against `(ite (not p) b c)`.
check not (checks UNDER_ITE [Fact 0, NotGoal, Cong (Prim term.Ite) [P_ITE, A, C] [App (Prim term.Not) [P_ITE], B, C],
                             Resolve [] [0, 2, 1]])

# A model where `f` answers nothing: the congruence's conclusion has no
# value, so `defined` fails there and `checks_sound` says nothing of it;
# nor is the goal false in it.
check model.holds_all (context UNDER_F) all_one (term.facts (context UNDER_F))
check not (model.has_value (context UNDER_F) all_one (cert.eq FAC FBC))
check contains (cert.terms (context UNDER_F) (goal UNDER_F) (Refutation UNDER_F_STEPS)) (cert.eq FAC FBC)
check not (model.fails (context UNDER_F) all_one (goal UNDER_F))

# A model where the shared argument `c` has no value: the conclusion has
# none either (`congruent` is over results, errors included), and `defined`
# fails again.
fn no_c -> m : m~Model
    let funs = \f vs -> if f == 3 then None else if vs == [] then Some (Element 0) else Some (Element 1)
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check not (model.has_value (context UNDER_F) no_c C)
check not (model.has_value (context UNDER_F) no_c (cert.eq FAC FBC))
check not (model.fails (context UNDER_F) no_c (goal UNDER_F))

fn solved src -> v : src~Bytes, v~solve.Verdict
    let out = solve.solve (solve.prepare (context src)) (goal src) (Limits 1000)
    solve.verdict out.answer

check solved AND == Proved
# Satisfiable: no refutation.
check solved b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(assert (not p))(check-sat)" == GaveUp Incomplete
# Through `let`, `ite`, `=>` and `=` between `Bool`s.
check solved b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (let ((a p)) (and a q)))(assert (not (let ((a p)) q)))(check-sat)" == Proved
check solved b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (=> p q))(assert (= q r))(assert (ite p (not r) false))(assert (not false))(check-sat)" == Proved
# Out of work.
check solve.verdict (solve.solve (solve.prepare (context AND)) (goal AND) (Limits 2)).answer == GaveUp solve.OutOfWork
# The goal and the cited fact are among the terms used.
check cert.terms (context AND) (goal AND) (Refutation GOOD) == [Q, PQ, Q, PQ, Q]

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

check model.holds_all (context AND) BOTH (term.facts (context AND))
check list.all (\t -> model.has_value (context AND) BOTH t) (cert.terms (context AND) (goal AND) (Refutation GOOD))
check term.axioms (context AND) == [] and term.defs (context AND) == []
check model.holds (context AND) BOTH (goal AND)
# A goal that isn't a closed `Bool` term is never refuted.
check not (cert.checks (context AND) (App (Num 1) []) (Refutation GOOD))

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

check cert.farkas TWICE [1, 2]
# With 1 and 3, `x` doesn't cancel (1 + 1 - 3), though the bound is
# negative (1 - 3).
check not (cert.farkas TWICE [1, 3])
let TWICE_SRC = LIA ++ b"(assert (<= (+ x x) 1))(assert (>= x 1))(assert (not false))(check-sat)"
check checks TWICE_SRC [Fact 0, Fact 1, Linear TWICE [1, 2], Resolve [] [0, 1, 2]]
check not (checks TWICE_SRC [Fact 0, Fact 1, Linear TWICE [1, 3], Resolve [] [0, 1, 2]])

# Two terms with one value in the model but different as terms: `(f a)`
# and `(f b)` with `a = b`. `farkas` keeps them apart, so they don't cancel.
let FAB = b"(set-logic ALL)(declare-fun f (Int) Int)(declare-const a Int)(declare-const b Int)(assert (= a b))(assert (<= (f a) 0))(assert (>= (f b) 1))(assert (not false))(check-sat)"
let FA = App (Fun 0) [App (Fun 1) []]
let FB = App (Fun 0) [App (Fun 2) []]
let APART = [yes (op term.Le FA (int 0)), yes (op term.Ge FB (int 1))]

check not (cert.farkas APART [1, 1])
check not (checks FAB [Fact 1, Fact 2, Linear APART [1, 1], Resolve [] [0, 1, 2]])

# Refused: a combination whose bound isn't negative (`x <= 1`, `x >= 1`
# give `0 <= 0`); a missing or an extra coefficient; an equality, true or
# false; a literal that isn't a comparison.
let EQUAL = [yes (op term.Le X (int 1)), yes (op term.Ge X (int 1))]

check not (cert.farkas EQUAL [1, 1])
check not (cert.farkas TWICE [1])
check not (cert.farkas TWICE [1, 2, 3])
check not (cert.farkas [yes (op Eq X (int 1)), yes (op term.Ge X (int 2))] [1, 1])
check not (cert.farkas [Lit False (op Eq X (int 1)), yes (op term.Ge X (int 2))] [1, 1])
check not (cert.farkas [yes (App (Boolean False) []), yes (op term.Ge X (int 2))] [1, 1])
# `<` is `<= -1` on integers: `x < 1` and `x > 0` can't both hold.
check cert.farkas [yes (op term.Lt X (int 1)), yes (op term.Gt X (int 0))] [1, 1]
# A false literal states the opposite comparison, for each of the four:
# not `x <= 0` and not `x >= 1` can't both hold, nor not `x > 0` and not
# `x < 1`.
check cert.farkas [Lit False (op term.Le X (int 0)), Lit False (op term.Ge X (int 1))] [1, 1]
check cert.farkas [Lit False (op term.Gt X (int 0)), Lit False (op term.Lt X (int 1))] [1, 1]
# A false literal in a refutation `checks` accepts: `(not (> x 0))` and
# `(>= x 1)`.
let NOT_GT = App (Prim term.Not) [op term.Gt X (int 0)]
let NOT_GT_SRC = LIA ++ b"(assert (not (> x 0)))(assert (>= x 1))(assert (not false))(check-sat)"
check checks NOT_GT_SRC [Fact 0, Fact 1, Structure NOT_GT 0,
                         Linear [Lit False (op term.Gt X (int 0)), yes (op term.Ge X (int 1))] [1, 1], Resolve [] [0, 2, 1, 3]]
# Unary `-`: `-x >= 0` and `x >= 1`.
check cert.farkas [yes (op term.Ge (App (Prim term.Neg) [X]) (int 0)), yes (op term.Ge X (int 1))] [1, 1]
# A constant on the right of `*`: `x * 2 <= 1` and `x >= 1`.
check cert.farkas [yes (op term.Le (op term.Mul X (int 2)) (int 1)), yes (op term.Ge X (int 1))] [1, 2]
# A product of two terms is one opaque term: the same product cancels, and
# `x * y` against `y * x` doesn't.
check cert.farkas [yes (op term.Le (op term.Mul X Y) (int 0)), yes (op term.Ge (op term.Mul X Y) (int 1))] [1, 1]
check not (cert.farkas [yes (op term.Le (op term.Mul X Y) (int 0)), yes (op term.Ge (op term.Mul Y X) (int 1))] [1, 1])
# A literal with coefficient 0 is left out of the sum.
check cert.farkas [yes (op term.Le X (int 0)), yes (op term.Ge Y (int 5)), yes (op term.Ge X (int 1))] [1, 0, 1]
# No literals: `0 <= 0`, refused.
check not (cert.farkas [] [])

# `sum_meaning` at a model: `(+ (* 2 x) (- x 1))` is 8 where `x` is 3, and
# so is its sum.
let SUM = op term.Add (op term.Mul (int 2) X) (op term.Sub X (int 1))

check model.eval (context LIA_ONLY) (xy 3 0) SUM == Ok (model.Integer 8)
check cert.sum_value (context LIA_ONLY) (xy 3 0) (cert.sum_of SUM) == Some 8

# `constraints_hold` and `combine_sound` at a model where the literals hold:
# `x + x <= 2` and `x >= 1` at `x = 1`; each constraint, and their
# combination, are satisfied.
let HOLD = [yes (op term.Le (op term.Add X X) (int 2)), yes (op term.Ge X (int 1))]

check list.all (\l -> cert.lit_holds (context LIA_ONLY) (xy 1 0) l) HOLD
fn held ls ks -> r : ls~List Lit, ks~List Nat, r~Bool
    match cert.all_constraints ls
        Some cs ->
            let combined = match cert.combine cs ks
                Some s -> cert.satisfied (context LIA_ONLY) (xy 1 0) s
                None   -> False
            cert.all_satisfied (context LIA_ONLY) (xy 1 0) cs and combined
        None    -> False

check held HOLD [1, 2]

# `linear_sound`: the clause of an accepted `Linear` is true at a model; at
# `x = 1` `x + x <= 1` is false.
check cert.clause_holds (context LIA_ONLY) (xy 1 0) (cert.negate_all TWICE)
check model.fails (context LIA_ONLY) (xy 1 0) (op term.Le (op term.Add X X) (int 1))

# `EqLe` and `EqGe`: their clauses, and true at a model where `x = y`.
check cert.step_clause (context LIA_ONLY) (App (Boolean False) []) (EqLe X Y) == Some [Lit False (op Eq X Y), yes (op term.Le X Y)]
check cert.step_clause (context LIA_ONLY) (App (Boolean False) []) (EqGe X Y) == Some [Lit False (op Eq X Y), yes (op term.Ge X Y)]
check model.holds (context LIA_ONLY) (xy 2 2) (op Eq X Y)
check cert.clause_holds (context LIA_ONLY) (xy 2 2) (cert.eqle_clause X Y)
check cert.clause_holds (context LIA_ONLY) (xy 2 2) (cert.eqge_clause X Y)
# `x = y`, so `x <= y`: a refutation of `x = y` with `x > y`.
let EQ_GT = LIA ++ b"(assert (= x y))(assert (> x y))(assert (not false))(check-sat)"
check checks EQ_GT [Fact 0, Fact 1, EqLe X Y, Linear [yes (op term.Le X Y), yes (op term.Gt X Y)] [1, 1], Resolve [] [0, 2, 1, 3]]
# On a declared sort or on `Bool`s, a comparison isn't a closed term, so
# `EqLe`, `EqGe` and `Split` are refused there: each added to a refutation
# `checks` accepts (`CHAINED`, `GOOD`) makes it refused.
check not (checks CHAIN [Fact 0, Fact 1, NotGoal, Trans A B C, EqLe A B, Resolve [] [0, 1, 3, 2]])
check not (checks CHAIN [Fact 0, Fact 1, NotGoal, Trans A B C, EqGe A B, Resolve [] [0, 1, 3, 2]])
check not (checks CHAIN [Fact 0, Fact 1, NotGoal, Trans A B C, Split A B, Resolve [] [0, 1, 3, 2]])
check not (checks AND [Fact 0, NotGoal, Structure PQ 2, EqLe P Q, Resolve [] [0, 2, 1]])
check not (checks AND [Fact 0, NotGoal, Structure PQ 2, EqGe P Q, Resolve [] [0, 2, 1]])
check not (checks AND [Fact 0, NotGoal, Structure PQ 2, Split P Q, Resolve [] [0, 2, 1]])
# On `Int`s, the same step in the same place is accepted.
check checks NE [Fact 0, Fact 1, Fact 2, Structure NOT_EQ 0, Split X Y, EqLe X Y,
                 Linear [yes (op term.Lt X Y), yes (op term.Le Y X)] [1, 1],
                 Linear [yes (op term.Lt Y X), yes (op term.Le X Y)] [1, 1], Resolve [] [0, 3, 1, 2, 6, 7, 4]]

# `Split`: its clause, true at each of three models, by a different
# disjunct at each.
let SPLIT = cert.split_clause X Y

check cert.step_clause (context LIA_ONLY) (App (Boolean False) []) (Split X Y) == Some SPLIT
check cert.clause_holds (context LIA_ONLY) (xy 2 2) SPLIT and model.holds (context LIA_ONLY) (xy 2 2) (op Eq X Y)
check cert.clause_holds (context LIA_ONLY) (xy 1 2) SPLIT and model.holds (context LIA_ONLY) (xy 1 2) (op term.Lt X Y)
check cert.clause_holds (context LIA_ONLY) (xy 3 2) SPLIT and model.holds (context LIA_ONLY) (xy 3 2) (op term.Lt Y X)
# `x != y`, `x <= y` and `y <= x` can't all hold: `Split`, then `Linear`
# twice (the fact `(not (= x y))` gives `(= x y)` false by its structure).
let NE = LIA ++ b"(assert (not (= x y)))(assert (<= x y))(assert (<= y x))(assert (not false))(check-sat)"
let NOT_EQ = App (Prim term.Not) [op Eq X Y]

check checks NE [Fact 0, Fact 1, Fact 2, Structure NOT_EQ 0, Split X Y,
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

check checks HD [NotGoal, SelCon Y_NIL 0, Resolve [] [1, 0]]
check cert.step_clause (context HD) (goal HD) (SelCon Y_NIL 1)
    == Some [Lit True (cert.eq (App (Sel 0 1 1) [Y_NIL]) NIL)]
# A field past the constructor's, and a constructor with no fields.
check cert.step_clause (context HD) (goal HD) (SelCon Y_NIL 2) == None
check cert.step_clause (context HD) (goal HD) (SelCon NIL 0) == None
# A term that isn't a constructor's application.
check cert.step_clause (context HD) (goal HD) (SelCon XS 0) == None

# A tester at a constructor's application: true at its own, false at
# another.
let IS_CONS = list_query b"" b"(is-cons (cons y (as nil (L Int))))"
let IS_NIL = list_query b"(assert (is-nil (cons y (as nil (L Int)))))" b"false"

check checks IS_CONS [NotGoal, IsCon Y_NIL 1, Resolve [] [1, 0]]
check checks IS_NIL [Fact 0, IsCon Y_NIL 0, Resolve [] [0, 1]]
check cert.step_clause (context IS_NIL) (goal IS_NIL) (IsCon Y_NIL 0) == Some [Lit False (App (Is 0 0) [Y_NIL])]
# The tester's polarity comes from the constructors, not the step: `cons`
# isn't refuted by its own tester.
check not (checks IS_CONS [NotGoal, IsCon Y_NIL 0, Resolve [] [1, 0]])
check cert.step_clause (context IS_CONS) (goal IS_CONS) (IsCon XS 1) == None
# A tester for a constructor the datatype hasn't: `step_clause` gives a
# clause and `step_ok` passes it, but its atom isn't a closed `Bool` term,
# so `run` (its `model.booleans`) refuses the step.
check cert.step_clause (context IS_CONS) (goal IS_CONS) (IsCon Y_NIL 2) == Some [Lit False (App (Is 0 2) [Y_NIL])]
check cert.step_ok (context IS_CONS) [] (IsCon Y_NIL 2) [Lit False (App (Is 0 2) [Y_NIL])]
check not (model.boolean (context IS_CONS) (App (Is 0 2) [Y_NIL]))
check cert.run (context IS_CONS) (goal IS_CONS) [] [IsCon Y_NIL 2] == None
check cert.run (context IS_CONS) (goal IS_CONS) [] [IsCon Y_NIL 1] != None

# Different constructors: `nil` isn't `(cons y nil)`.
let NIL_CONS = list_query b"(assert (= (as nil (L Int)) (cons y (as nil (L Int)))))" b"false"

check checks NIL_CONS [Fact 0, Distinct NIL Y_NIL, Resolve [] [0, 1]]
# One constructor: no clause.
check cert.step_clause (context NIL_CONS) (goal NIL_CONS) (Distinct Y_NIL Z_NIL) == None
check cert.step_clause (context NIL_CONS) (goal NIL_CONS) (Distinct XS NIL) == None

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

check parses TWO_SORTS
check cert.step_clause (context TWO_SORTS) (goal TWO_SORTS) (Distinct NIL INT_NIL) == Some [Lit False (cert.eq NIL INT_NIL)]
check cert.run (context TWO_SORTS) (goal TWO_SORTS) [] [Distinct NIL INT_NIL] != None
check cert.step_clause (context TWO_SORTS) (goal TWO_SORTS) (Distinct NIL P_NIL) == Some [Lit False (cert.eq NIL P_NIL)]
check cert.run (context TWO_SORTS) (goal TWO_SORTS) [] [Distinct NIL P_NIL] == None
check cert.step_clause (context TWO_SORTS) (goal TWO_SORTS) (Inject INT_NIL P_NIL 1)
    == Some [Lit False (cert.eq INT_NIL P_NIL), Lit True (cert.eq NIL NIL_BOOL)]
check cert.run (context TWO_SORTS) (goal TWO_SORTS) [] [Inject INT_NIL P_NIL 1] == None
check cert.step_clause (context TWO_SORTS) (goal TWO_SORTS) (Distinct NIL MK_Y) == None
check cert.step_clause (context TWO_SORTS) (goal TWO_SORTS) (Inject MK_Y INT_NIL 0) == None

# One constructor, so the same fields: `(cons y nil) = (cons z nil)` gives
# `y = z`.
let SAME = list_query b"(assert (= (cons y (as nil (L Int))) (cons z (as nil (L Int)))))" b"(= y z)"

check checks SAME [Fact 0, NotGoal, Inject Y_NIL Z_NIL 0, Resolve [] [0, 2, 1]]
check cert.step_clause (context SAME) (goal SAME) (Inject Y_NIL Z_NIL 1)
    == Some [Lit False (cert.eq Y_NIL Z_NIL), Lit True (cert.eq NIL NIL)]
# Two constructors, or a field past the constructor's: no clause.
check cert.step_clause (context SAME) (goal SAME) (Inject NIL Y_NIL 0) == None
check cert.step_clause (context SAME) (goal SAME) (Inject Y_NIL Z_NIL 2) == None

# A tester true gives the shape: `(is-cons xs)` gives
# `(= xs (cons (hd xs) (tl xs)))`.
let CONS_SHAPE = App (Con 0 1 [term.Int]) [App (Sel 0 1 0) [XS], App (Sel 0 1 1) [XS]]
let SHAPED = list_query b"(assert (is-cons xs))" b"(= xs (cons (hd xs) (tl xs)))"
let SHAPED_STEPS = [Fact 0, NotGoal, Shape XS 1, Resolve [] [0, 2, 1]]

check checks SHAPED SHAPED_STEPS
check cert.step_clause (context SHAPED) (goal SHAPED) (Shape XS 1)
    == Some [Lit False (App (Is 0 1) [XS]), Lit True (cert.eq XS CONS_SHAPE)]
check cert.step_clause (context SHAPED) (goal SHAPED) (Shape XS 0)
    == Some [Lit False (App (Is 0 0) [XS]), Lit True (cert.eq XS NIL)]
# Not a datatype, and a constructor the datatype hasn't.
check cert.step_clause (context SHAPED) (goal SHAPED) (Shape Y 0) == None
check cert.step_clause (context SHAPED) (goal SHAPED) (Shape XS 2) == None

# With one constructor, no tester: `p` is `(mk (fst p) (snd p))`. `P` is
# datatype 0, `a` the 0th function.
let ONE = b"(set-logic ALL)(declare-sort U 0)(declare-datatypes ((P 0)) (((mk (fst U) (snd U)))))(declare-const a P)(assert (not (= a (mk (fst a) (snd a)))))(check-sat)"
let A_P = App (Fun 0) []
let A_SHAPE = App (Con 0 0 []) [App (Sel 0 0 0) [A_P], App (Sel 0 0 1) [A_P]]

check checks ONE [NotGoal, Shape A_P 0, Resolve [] [1, 0]]
check cert.step_clause (context ONE) (goal ONE) (Shape A_P 0) == Some [Lit True (cert.eq A_P A_SHAPE)]

# One constructor with a parameter: `b` is `(box (unbox b))`, at `B Int`.
let BOX = b"(set-logic ALL)(declare-datatypes ((B 1)) ((par (T) ((box (unbox T))))))(declare-const b (B Int))(assert (not (= b (box (unbox b)))))(check-sat)"
let B_B = App (Fun 0) []
let B_SHAPE = App (Con 0 0 [term.Int]) [App (Sel 0 0 0) [B_B]]

check checks BOX [NotGoal, Shape B_B 0, Resolve [] [1, 0]]
check cert.step_clause (context BOX) (goal BOX) (Shape B_B 0) == Some [Lit True (cert.eq B_B B_SHAPE)]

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

check holds_with HD CONS_3 (SelCon Y_NIL 0) and holds_with HD CONS_3 (SelCon Y_NIL 1)
# `IsCon`, true and false.
check holds_with IS_CONS CONS_3 (IsCon Y_NIL 1) and holds_with IS_CONS CONS_3 (IsCon Y_NIL 0)
check holds_with NIL_CONS CONS_3 (Distinct NIL Y_NIL)
check holds_with SAME CONS_3 (Inject Y_NIL Z_NIL 0) and holds_with SAME CONS_3 (Inject Y_NIL Z_NIL 1)
# `Inject` where the applications differ (`z` is 4): true by its first
# literal, the second false.
let Z_4 = list_model_z (Constructed 0 []) (model.Integer 4)

check holds_with SAME Z_4 (Inject Y_NIL Z_NIL 0)
check model.fails (context SAME) Z_4 (cert.eq Y_NIL Z_NIL) and model.fails (context SAME) Z_4 (cert.eq Y Z)
# `Shape` at two constructors: at `xs`' own (the equation true), and at the
# other (the tester false, the equation false too).
check holds_with SHAPED CONS_3 (Shape XS 1) and holds_with SHAPED NIL_M (Shape XS 1)
check not (model.holds (context SHAPED) NIL_M (cert.eq XS CONS_SHAPE))
check holds_with SHAPED CONS_3 (Shape XS 0) and holds_with SHAPED NIL_M (Shape XS 0)
# `Shape` at one constructor: `a` is `(mk e0 e1)`.
let PAIR_M = model.without_arrays (\_ _ -> Some (Constructed 0 [Element 0, Element 1])) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check holds_with ONE PAIR_M (Shape A_P 0)
check holds_with BOX (model.without_arrays (\_ _ -> Some (Constructed 0 [model.Integer 7])) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10) (Shape B_B 0)
# `Shape` of a subject the model supplies: at `nil`, `(tl xs)` is the
# model's answer for a selector at another constructor, `(cons 0 nil)`.
let TL_XS = App (Sel 0 1 1) [XS]

check model.eval (context SHAPED) NIL_M TL_XS == Ok (Constructed 1 [model.Integer 0, Constructed 0 []])
check holds_with SHAPED NIL_M (Shape TL_XS 1) and holds_with SHAPED NIL_M (Shape TL_XS 0)
check model.holds (context SHAPED) NIL_M (App (Is 0 1) [TL_XS])

# The premises of `checks_sound` can be met for a refutation with a datatype
# step: with `xs` `(cons 3 nil)`, the fact holds and every term used has a
# value, and so the goal holds.
check model.holds_all (context SHAPED) CONS_3 (term.facts (context SHAPED))
check list.all (\t -> model.has_value (context SHAPED) CONS_3 t) (cert.terms (context SHAPED) (goal SHAPED) (Refutation SHAPED_STEPS))
check model.holds (context SHAPED) CONS_3 (goal SHAPED)

# ── Definitions ──────────────────────────────────────────────────────────────

# `len` is the 0th function, defined over `L Int` (datatype 0). The goal:
# the length of `nil` is 0.
let LEN = b"(set-logic ALL)(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))(define-fun-rec len ((xs (L Int))) Int (ite (is-nil xs) 0 (+ 1 (len (tl xs)))))(assert (not (= (len (as nil (L Int))) 0)))(check-sat)"
let LEN_NIL = App (Fun 0) [NIL]
let ZERO = App (Num 0) []
let IS_NIL_NIL = App (Is 0 0) [NIL]
# `len`'s body with `nil` put in for `xs`.
let LEN_BODY_NIL = App (Prim term.Ite) [IS_NIL_NIL, ZERO, App (Prim term.Add) [App (Num 1) [], App (Fun 0) [App (Sel 0 1 1) [NIL]]]]
# `(= (len nil) body[nil])`, `[not (is-nil nil), (= body[nil] 0)]`,
# `[(is-nil nil)]`, then the two equalities chained.
let LEN_STEPS = [NotGoal, Unfold 0 [NIL], IteThen LEN_BODY_NIL, IsCon NIL 0, Trans LEN_NIL LEN_BODY_NIL ZERO,
                 Resolve [] [0, 1, 3, 2, 4]]

check parses LEN
check checks LEN LEN_STEPS
check cert.step_clause (context LEN) (goal LEN) (Unfold 0 [NIL]) == Some [Lit True (cert.eq LEN_NIL LEN_BODY_NIL)]
check cert.step_clause (context LEN) (goal LEN) (IteThen LEN_BODY_NIL)
    == Some [Lit False IS_NIL_NIL, Lit True (cert.eq LEN_BODY_NIL ZERO)]
check cert.step_clause (context LEN) (goal LEN) (IteElse LEN_BODY_NIL)
    == Some [Lit True IS_NIL_NIL, Lit True (cert.eq LEN_BODY_NIL (App (Prim term.Add) [App (Num 1) [], App (Fun 0) [App (Sel 0 1 1) [NIL]]]))]
# Without the unfolding, or with the other branch: not accepted.
check not (checks LEN [NotGoal, IteThen LEN_BODY_NIL, IsCon NIL 0, Trans LEN_NIL LEN_BODY_NIL ZERO, Resolve [] [0, 2, 1, 3]])
check not (checks LEN [NotGoal, Unfold 0 [NIL], IteElse LEN_BODY_NIL, IsCon NIL 0, Trans LEN_NIL LEN_BODY_NIL ZERO,
                       Resolve [] [0, 1, 3, 2, 4]])
# A function that isn't defined, or the wrong number of arguments: no
# clause.
check cert.step_clause (context LEN) (goal LEN) (Unfold 1 [NIL]) == None
check cert.step_clause (context LEN) (goal LEN) (Unfold 0 []) == None
check cert.step_clause (context LEN) (goal LEN) (Unfold 0 [NIL, NIL]) == None
# An argument of the wrong sort: a clause, but its atom isn't a closed
# `Bool` term, so `run` refuses the step.
check cert.step_clause (context LEN) (goal LEN) (Unfold 0 [ZERO]) != None
check cert.run (context LEN) (goal LEN) [] [Unfold 0 [ZERO]] == None
check cert.run (context LEN) (goal LEN) [] [Unfold 0 [NIL]] != None
# An argument that isn't closed: likewise.
check cert.step_clause (context LEN) (goal LEN) (Unfold 0 [Var 0]) != None
check cert.run (context LEN) (goal LEN) [] [Unfold 0 [Var 0]] == None
# An argument with a `let` in it: accepted, and its clause true in `LEN_M`
# (below).
let LET_NIL = term.Let [(b"x", NIL)] (Var 0)

check cert.run (context LEN) (goal LEN) [] [Unfold 0 [LET_NIL]] != None
# An `ite` step at a term that isn't an `ite`.
check cert.step_clause (context LEN) (goal LEN) (IteThen LEN_NIL) == None
check cert.step_clause (context LEN) (goal LEN) (IteElse ZERO) == None
# An `ite` whose branches differ in sort: a clause, which `run` refuses.
let ILL_ITE = App (Prim term.Ite) [IS_NIL_NIL, ZERO, NIL]

check cert.step_clause (context LEN) (goal LEN) (IteThen ILL_ITE) != None
check cert.run (context LEN) (goal LEN) [] [IteThen ILL_ITE] == None
check cert.run (context LEN) (goal LEN) [] [IteElse ILL_ITE] == None

# A model meeting `checks_sound`'s premises for `LEN_STEPS`: `len` is 0 at
# every list, and a selector at another constructor's value gives `nil`
# (`tl`) or 0 (`hd`). Every term used has a value, and `len`'s equation
# holds at the value of each closed subterm of the terms used; `len` has
# one parameter, so at any other number of values `holds_at` asks nothing
# (`values_of_sorts` is false). It has no facts, and the goal holds.
fn len_model n -> m : n~Int, m~Model
    let wrong = \_ _ j _ _ -> if j == 0 then Some (model.Integer 0) else Some (Constructed 0 [])
    model.without_arrays (\_ _ -> Some (model.Integer n)) (\_ -> None) (\_ -> None) (\_ _ _ -> None) wrong (\_ _ -> Countable) 10

let LEN_M = len_model 0
let LEN_TERMS = cert.terms (context LEN) (goal LEN) (Refutation LEN_STEPS)

fn len_holds_at t -> r : t~Term, r~Bool
    match (model.eval (context LEN) LEN_M t, term.definition (term.defs (context LEN)) 0)
        (Ok v, Some d) -> model.holds_at (context LEN) LEN_M (model.definition_axiom 0 d) [v]
        _              -> False

check term.facts (context LEN) == [] and term.axioms (context LEN) == []
check list.all (\t -> model.has_value (context LEN) LEN_M t) LEN_TERMS
check list.all len_holds_at (term.closed_subterms LEN_TERMS)
check contains (term.closed_subterms LEN_TERMS) NIL
check model.holds (context LEN) LEN_M (goal LEN)
check holds_with LEN LEN_M (Unfold 0 [LET_NIL]) and holds_with LEN LEN_M (IteElse LEN_BODY_NIL)
# A model where `len` doesn't meet its equation at `nil`: there `Unfold`'s
# clause is false, so the premise is needed.
check model.fails (context LEN) (len_model 1) (cert.eq LEN_NIL LEN_BODY_NIL)

# A definition with a `lambda` in its body, and one called with a `lambda`
# argument: no clause. `k` is the 0th function, `g` the 1st.
let LAMBDAS = b"(set-logic ALL)(define-fun k ((x Int)) (Array Int Int) (lambda ((y Int)) x))(define-fun g ((a (Array Int Int))) Int (select a 0))(assert (not (= (g (lambda ((y Int)) 1)) 1)))(check-sat)"

# The `lambda` argument of `g` in the goal, `None` if the goal isn't
# `(= (g a) 1)` with `a` a `lambda`.
fn lambda_arg t -> r : t~Term, r~Option Term
    match t
        App _ [App _ [a], _] ->
            match a
                Lam _ _ _ -> Some a
                _         -> None
        _                    -> None

fn lambda_refused -> r : r~Bool
    match lambda_arg (goal LAMBDAS)
        Some a -> cert.step_clause (context LAMBDAS) (goal LAMBDAS) (Unfold 1 [a]) == None
        None   -> False

check parses LAMBDAS
check cert.step_clause (context LAMBDAS) (goal LAMBDAS) (Unfold 0 [App (Num 1) []]) == None
check lambda_refused
check cert.step_clause (context LAMBDAS) (goal LAMBDAS) (Unfold 1 [App (Fun 0) [App (Num 1) []]]) != None

# `term.instance_of` puts each argument at its parameter's index under the
# body's binders: under a `let`, and under a `lambda`. `h`'s parameters are
# `a` and `b`; the instance at 5 and 7 is the same term written out. No
# lemma speaks of the `lambda` arm: `Unfold` refuses a body with a
# `lambda`, so `model.instance_meaning` is about `lambda`-free bodies only.
let INSTANCES = b"(set-logic ALL)(define-fun h ((a Int) (b Int)) Int (let ((c (+ a 1))) (select (lambda ((y Int)) (+ y (+ a c))) b)))(assert (not (= (let ((c (+ 5 1))) (select (lambda ((y Int)) (+ y (+ 5 c))) 7)) 0)))(check-sat)"

fn first_side t -> r : t~Term, r~Term
    match t
        App _ [a, _] -> a
        _            -> t

fn h_instance -> r : r~Option Term
    match term.definition (term.defs (context INSTANCES)) 0
        Some d -> Some (term.instance_of d.body [App (Num 5) [], App (Num 7) []])
        None   -> None

check parses INSTANCES
check h_instance == Some (first_side (goal INSTANCES))

# The first of two definitions of one function is the one `Unfold` uses. A
# context never has two (`term.defs` numbers its definitions in order), so
# this is `term.definition` itself.
fn def_of body -> d : body~Term, d~term.Def
    term.Def b"f" [] term.Int body False term.Plain

check term.definition [(0, def_of ZERO), (0, def_of (App (Num 1) []))] 0 == Some (def_of ZERO)
check term.definition [(1, def_of ZERO), (0, def_of (App (Num 1) []))] 0 == Some (def_of (App (Num 1) []))
check term.definition [(1, def_of ZERO)] 0 == None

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
check checks SEQ [Fact 0, LenConcat [SA, SB], EqGe LEN_AB (model.lengths [SA, SB]), LenNonneg SB,
                  Linear [yes (op term.Lt LEN_AB (model.len_of SA)), yes (op term.Ge LEN_AB (model.lengths [SA, SB])),
                          yes (op term.Ge (model.len_of SB) (int 0))] [1, 1, 1],
                  Resolve [] [0, 1, 2, 3, 4]]
# Without `LenNonneg`'s `len b >= 0`, the linear combination of the other
# two literals doesn't cancel: `Linear` is refused, and so the refutation.
check not (checks SEQ [Fact 0, LenConcat [SA, SB], EqGe LEN_AB (model.lengths [SA, SB]),
                       Linear [yes (op term.Lt LEN_AB (model.len_of SA)), yes (op term.Ge LEN_AB (model.lengths [SA, SB]))] [1, 1],
                       Resolve [] [0, 1, 2, 3]])

# `LenUnit` in a refutation: the fact says a unit's length isn't 1.
let UNIT_SRC = b"(set-logic ALL)(declare-const x Int)(assert (not (= (seq.len (seq.unit x)) 1)))(assert (not false))(check-sat)"
let UNIT_EQ = cert.eq (model.len_of (App (Prim term.SeqUnit) [App (Fun 0) []])) (int 1)

check checks UNIT_SRC [Fact 0, Structure (App (Prim term.Not) [UNIT_EQ]) 0, LenUnit (App (Fun 0) []), Resolve [] [0, 1, 2]]
check not (checks UNIT_SRC [Fact 0, Structure (App (Prim term.Not) [UNIT_EQ]) 0, Resolve [] [0, 1]])

# Each step is accepted at well-sorted terms…
fn accepted src steps -> r : src~Bytes, steps~List cert.Step, r~Bool
    cert.run (context src) (goal src) [] steps != None

check accepted SEQ [LenNonneg SA, LenNonneg AB]
check accepted SEQ [LenUnit (int 3), LenUnit SA, LenConcat [SA, SB], LenConcat [SA, SB, SA], LenConcat [AB, SB]]
# … and refused where its atom has no sort: a length of an `Int`, an
# open term, a concatenation of fewer than two sequences (so
# `model.lengths` of one term or none is never in an accepted clause), or of
# sequences of different sorts, or whose first part isn't a sequence.
check not (accepted SEQ [LenNonneg (int 3)])
check not (accepted SEQ [LenNonneg (Var 0)])
check not (accepted SEQ [LenUnit (Var 0)])
check not (accepted SEQ [LenConcat [int 3, SA]])
check not (accepted SEQ [LenConcat [SA]])
check not (accepted SEQ [LenConcat []])
check not (accepted SEQ [LenConcat [SA, App (Prim term.SeqUnit) [SA]]])

# In a model with `a` = `[1, 2]` and `b` = `[3]`, each step's clause holds,
# its atom with a value…
let SEQ_M = model.without_arrays (\f _ -> if f == 0 then Some (model.Sequence [model.Integer 1, model.Integer 2]) else Some (model.Sequence [model.Integer 3])) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check holds_with SEQ SEQ_M (LenNonneg SA) and holds_with SEQ SEQ_M (LenNonneg AB)
check holds_with SEQ SEQ_M (LenUnit (int 3)) and holds_with SEQ SEQ_M (LenUnit SA)
check holds_with SEQ SEQ_M (LenConcat [SA, SB]) and holds_with SEQ SEQ_M (LenConcat [SA, SB, SA])
check holds_with SEQ SEQ_M (LenConcat [AB, SB])
check model.eval (context SEQ) SEQ_M LEN_AB == Ok (model.Integer 3)
# … and a clause built wrongly, a concatenation's length off by one, is
# false there.
check model.fails (context SEQ) SEQ_M (cert.eq LEN_AB (op term.Add (model.lengths [SA, SB]) (int 1)))

# ── Elements of sequences ───────────────────────────────────────────────────

# `NthUnit` in a refutation: the fact says a unit's element 0 isn't its
# argument.
let NTH_UNIT_SRC = b"(set-logic ALL)(declare-const x Int)(assert (not (= (seq.nth (seq.unit x) 0) x)))(assert (not false))(check-sat)"
let NTH_UNIT_EQ = model.nth_unit_atom (App (Fun 0) [])

check checks NTH_UNIT_SRC [Fact 0, Structure (App (Prim term.Not) [NTH_UNIT_EQ]) 0, NthUnit (App (Fun 0) []), Resolve [] [0, 1, 2]]
check not (checks NTH_UNIT_SRC [Fact 0, Structure (App (Prim term.Not) [NTH_UNIT_EQ]) 0, Resolve [] [0, 1]])

# `NthLeft` in a refutation: `a` the 0th function and `b` the 1st, sequences
# of `Int`, `i` the 2nd. The facts put `i` inside `a` and say `(a ++ b)`'s
# element `i` isn't `a`'s.
let NTH_SRC = b"(set-logic ALL)(declare-const a (Seq Int))(declare-const b (Seq Int))(declare-const i Int)(assert (<= 0 i))(assert (< i (seq.len a)))(assert (not (= (seq.nth (seq.++ a b) i) (seq.nth a i))))(assert (not false))(check-sat)"
let NA = App (Fun 0) []
let NB = App (Fun 1) []
let NI = App (Fun 2) []
let NTH_EQ = model.nth_left_atom [NA, NB] NA NI

check checks NTH_SRC [Fact 0, Fact 1, Fact 2, Structure (App (Prim term.Not) [NTH_EQ]) 0, NthLeft [NA, NB] NI, Resolve [] [0, 1, 2, 3, 4]]
# Without it, nothing gives the equality.
check not (checks NTH_SRC [Fact 0, Fact 1, Fact 2, Structure (App (Prim term.Not) [NTH_EQ]) 0, Resolve [] [0, 1, 2, 3]])
# At a mismatched term, its clause is about another index, or another
# first part, and doesn't resolve with the facts.
check not (checks NTH_SRC [Fact 0, Fact 1, Fact 2, Structure (App (Prim term.Not) [NTH_EQ]) 0, NthLeft [NA, NB] (int 0),
                           Resolve [] [0, 1, 2, 3, 4]])
check not (checks NTH_SRC [Fact 0, Fact 1, Fact 2, Structure (App (Prim term.Not) [NTH_EQ]) 0, NthLeft [NB, NA] NI,
                           Resolve [] [0, 1, 2, 3, 4]])

# With a weaker bound, `i` at most `a`'s length, the clause's own bound
# `(< i (seq.len a))` is left: the refutation is refused.
let NTH_PAST_SRC = b"(set-logic ALL)(declare-const a (Seq Int))(declare-const b (Seq Int))(declare-const i Int)(assert (<= 0 i))(assert (<= i (seq.len a)))(assert (not (= (seq.nth (seq.++ a b) i) (seq.nth a i))))(assert (not false))(check-sat)"

check not (checks NTH_PAST_SRC [Fact 0, Fact 1, Fact 2, Structure (App (Prim term.Not) [NTH_EQ]) 0, NthLeft [NA, NB] NI,
                                Resolve [] [0, 1, 2, 3, 4]])

# Each step is accepted at well-sorted terms…
check accepted NTH_SRC [NthUnit (int 3), NthUnit NI, NthLeft [NA, NB] NI, NthLeft [NA, NB, NA] NI, NthLeft [NA, NB] (int 1)]
# … and refused where it has no clause (a concatenation of fewer than two
# parts) or its atoms no sort: an open term, an index that isn't an
# integer, a first part that isn't a sequence.
check not (accepted NTH_SRC [NthLeft [NA] NI])
check not (accepted NTH_SRC [NthLeft [] NI])
check not (accepted NTH_SRC [NthUnit (Var 0)])
check not (accepted NTH_SRC [NthLeft [NA, NB] NA])
check not (accepted NTH_SRC [NthLeft [int 3, NA] NI])
# … or parts of different sorts: `a` a sequence of `Int`, `(seq.unit a)`
# one of sequences.
check not (accepted NTH_SRC [NthLeft [NA, App (Prim term.SeqUnit) [NA]] NI])
# An empty part is a part like any other, first or not.
let EMPTY = App (term.EmptySeq (term.Seq term.Int)) []

check accepted NTH_SRC [NthLeft [EMPTY, NA] NI, NthLeft [NA, EMPTY, NB] NI]

# Elements of other sorts: `p` a `Bool`, `s` and `t` sequences of `Bool`.
let NTH_BOOL = b"(set-logic ALL)(declare-const p Bool)(declare-const s (Seq Bool))(declare-const t (Seq Bool))(declare-const i Int)(assert (not false))(check-sat)"

check accepted NTH_BOOL [NthUnit (App (Fun 0) []), NthLeft [App (Fun 1) [], App (Fun 2) []] (App (Fun 3) [])]

# In `SEQ_M` (`a` = `[1, 2]`, `b` = `[3]`), each clause holds where its
# atoms have values…
check holds_with SEQ SEQ_M (NthUnit (int 3)) and holds_with SEQ SEQ_M (NthUnit SA)
check holds_with SEQ SEQ_M (NthLeft [SA, SB] (int 0)) and holds_with SEQ SEQ_M (NthLeft [SA, SB] (int 1))
check holds_with SEQ SEQ_M (NthLeft [SA, SB, SA] (int 0)) and holds_with SEQ SEQ_M (NthLeft [SA, SB, SA] (int 1))
check holds_with SEQ SEQ_M (NthLeft [SA, EMPTY, SB] (int 1))
# … past `a`, `(seq.nth a 2)` has none (the model doesn't say), so nothing is
# claimed there…
check not (model.has_value (context SEQ) SEQ_M (model.nth_of SA (int 2)))
check model.eval (context SEQ) SEQ_M (model.nth_of AB (int 1)) == Ok (model.Integer 2)
# … unless the model says: in `SEQ_OUT`, every element outside a sequence is
# 0, so the clause has a value at `i` = `len a`, at a negative `i`, and
# where the first part is empty, and holds there because a bound is false.
let SEQ_OUT = model.without_arrays (\f _ -> if f == 0 then Some (model.Sequence [model.Integer 1, model.Integer 2]) else Some (model.Sequence [model.Integer 3])) (\_ -> None) (\_ -> None) (\_ _ _ -> Some (model.Integer 0)) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check model.eval (context SEQ) SEQ_OUT (model.nth_of SA (int 2)) == Ok (model.Integer 0)
check model.fails (context SEQ) SEQ_OUT (model.nth_left_atom [SA, SB] SA (int 2))
check holds_with SEQ SEQ_OUT (NthLeft [SA, SB] (int 2)) and holds_with SEQ SEQ_OUT (NthLeft [SA, SB] (model.numeral (-1)))
check holds_with SEQ SEQ_OUT (NthLeft [EMPTY, SB] (int 0))
# … and a clause built wrongly, `(a ++ b)`'s element taken as `b`'s, is
# false there.
check model.fails (context SEQ) SEQ_M (cert.eq (model.nth_of AB (int 0)) (model.nth_of SB (int 0)))

# ── Division by a numeral ────────────────────────────────────────────────────

# `x` is the 0th function, an `Int`; `s` the 1st, a sequence. The fact
# says `(mod x 3)` is 3 or more, which no remainder by 3 is.
let DIV = b"(set-logic ALL)(declare-const x Int)(declare-const s (Seq Int))(assert (>= (mod x 3) 3))(assert (not false))(check-sat)"
let DX = App (Fun 0) []
let DS = App (Fun 1) []

# `ModBelow` gives `(<= (mod x 3) 2)`; with the fact, `3 <= 2`.
check checks DIV [Fact 0, ModBelow DX 3, Linear [yes (op term.Ge (model.mod_of DX 3) (int 3)), yes (model.mod_below_atom DX 3)] [1, 1],
                  Resolve [] [0, 1, 2]]
# Without it, the fact alone has no linear contradiction: refused.
check not (checks DIV [Fact 0, Linear [yes (op term.Ge (model.mod_of DX 3) (int 3))] [1], Resolve [] [0, 1]])

# Each step is accepted at an `Int` term and a nonzero `k`, negative too…
check accepted DIV [DivMod DX 3, ModNonneg DX 3, ModBelow DX 3]
check accepted DIV [DivMod DX (-3), ModNonneg DX (-3), ModBelow DX (-3), DivMod (op term.Add DX (int 1)) 7]
# … and refused at `k` 0 (no clause) and at a term that isn't an `Int`.
check not (accepted DIV [DivMod DX 0]) and not (accepted DIV [ModNonneg DX 0]) and not (accepted DIV [ModBelow DX 0])
check not (accepted DIV [DivMod DS 3]) and not (accepted DIV [ModNonneg DS 3]) and not (accepted DIV [ModBelow DS 3])
# … and at an open term: `Var 0` is no closed `Int`.
check not (accepted DIV [DivMod (Var 0) 3]) and not (accepted DIV [ModNonneg (Var 0) 3]) and not (accepted DIV [ModBelow (Var 0) 3])

# `k` is written as `(- 3)` where it is negative, as the query writes it,
# and the bound is `|k| - 1`.
check model.numeral (-3) == App (Prim term.Neg) [int 3] and model.numeral 3 == int 3
check model.mod_below_atom DX (-3) == op term.Le (model.mod_of DX (-3)) (int 2)

# In a model with `x` = -7, each step's clause holds, by 3 and by -3
# (Euclidean: -7 = 3 * -3 + 2 = -3 * 3 + 2)…
let DIV_M = model.without_arrays (\f _ -> if f == 0 then Some (model.Integer (-7)) else Some (model.Sequence [])) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check holds_with DIV DIV_M (DivMod DX 3) and holds_with DIV DIV_M (ModNonneg DX 3) and holds_with DIV DIV_M (ModBelow DX 3)
check holds_with DIV DIV_M (DivMod DX (-3)) and holds_with DIV DIV_M (ModNonneg DX (-3)) and holds_with DIV DIV_M (ModBelow DX (-3))
check model.eval (context DIV) DIV_M (model.div_of DX 3) == Ok (model.Integer (-3))
check model.eval (context DIV) DIV_M (model.mod_of DX (-3)) == Ok (model.Integer 2)
# … and a clause built wrongly, the bound one too small, is false there.
check model.fails (context DIV) DIV_M (op term.Le (model.mod_of DX 3) (int 1))

# ── Division by a term ───────────────────────────────────────────────────────

# `x` and `y` are the 0th and 1st functions, `Int`s; `s` the 2nd, a
# sequence. The facts say `y` is positive and `(mod x y)` at least `y`,
# which no remainder by a positive `y` is.
let BY = b"(set-logic ALL)(declare-const x Int)(declare-const y Int)(declare-const s (Seq Int))(assert (> y 0))(assert (>= (mod x y) y))(assert (not false))(check-sat)"
let BX = App (Fun 0) []
let BY_Y = App (Fun 1) []
let BS = App (Fun 2) []
let BMOD = model.mod_by BX BY_Y

check cert.step_clause (context BY) (goal BY) (ModNonnegBy BX BY_Y)
      == Some [yes (cert.eq BY_Y (int 0)), yes (op term.Ge BMOD (int 0))]
check cert.step_clause (context BY) (goal BY) (ModBelowPos BX BY_Y) == Some [yes (op term.Le BY_Y (int 0)), yes (op term.Lt BMOD BY_Y)]
check cert.step_clause (context BY) (goal BY) (ModBelowNeg BX BY_Y)
      == Some [yes (op term.Ge BY_Y (int 0)), yes (op term.Lt BMOD (App (Prim term.Neg) [BY_Y]))]

# Each step is accepted at `Int` terms, `k` a numeral too (its clause is
# true, if of no use)…
check accepted BY [ModNonnegBy BX BY_Y, ModBelowPos BX BY_Y, ModBelowNeg BX BY_Y]
check accepted BY [ModNonnegBy (op term.Add BX (int 1)) (op term.Sub BY_Y BX), ModBelowPos BX (int 0), ModBelowNeg BX (int 3)]
# … and refused at a term that isn't an `Int`, and at an open one.
check not (accepted BY [ModNonnegBy BS BY_Y]) and not (accepted BY [ModBelowPos BX BS]) and not (accepted BY [ModBelowNeg BS BS])
check not (accepted BY [ModNonnegBy (Var 0) BY_Y]) and not (accepted BY [ModBelowPos BX (Var 0)])

# In a model with `x` = -7, each step's clause holds at `y` = 3, -3 and
# 0, where the model gives `(mod -7 0)` as -5 (a remainder by 0 is any
# integer): there the first atom of each clause is the one that holds…
fn by_model y -> m : y~Int, m~Model
    let funs = \f _ -> if f == 0 then Some (model.Integer (-7)) else if f == 1 then Some (model.Integer y) else Some (model.Sequence [])
    model.without_arrays funs (\_ -> None) (\_ -> Some (-5)) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check holds_with BY (by_model 3) (ModNonnegBy BX BY_Y) and holds_with BY (by_model 3) (ModBelowPos BX BY_Y)
      and holds_with BY (by_model 3) (ModBelowNeg BX BY_Y)
check holds_with BY (by_model (-3)) (ModNonnegBy BX BY_Y) and holds_with BY (by_model (-3)) (ModBelowPos BX BY_Y)
      and holds_with BY (by_model (-3)) (ModBelowNeg BX BY_Y)
check holds_with BY (by_model 0) (ModNonnegBy BX BY_Y) and holds_with BY (by_model 0) (ModBelowPos BX BY_Y)
      and holds_with BY (by_model 0) (ModBelowNeg BX BY_Y)
check model.eval (context BY) (by_model 0) BMOD == Ok (model.Integer (-5))
check model.eval (context BY) (by_model (-3)) BMOD == Ok (model.Integer 2)
# … and a clause without its first atom, the bound alone, is false at 0.
check model.fails (context BY) (by_model 0) (op term.Ge BMOD (int 0))

# `ModBelowPos` and the facts refute the query: `y > 0`, so `(mod x y) < y`,
# against `(mod x y) >= y`.
let Y_POS = op term.Gt BY_Y (int 0)
let NOT_BELOW = op term.Ge BMOD BY_Y

check checks BY [Fact 0, Fact 1, ModBelowPos BX BY_Y, Linear [yes NOT_BELOW, yes (op term.Lt BMOD BY_Y)] [1, 1],
                 Linear [yes Y_POS, yes (op term.Le BY_Y (int 0))] [1, 1], Resolve [] [0, 1, 4, 2, 3]]
# Without it, the facts have no linear contradiction: refused.
check not (checks BY [Fact 0, Fact 1, Linear [yes Y_POS, yes NOT_BELOW] [1, 1], Resolve [] [0, 1, 2]])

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

check cert.step_clause (context MUL) (goal MUL) (MulNonneg MX MY)
      == Some [yes (op term.Lt MX (int 0)), yes (op term.Lt MY (int 0)), yes (op term.Ge MP (int 0))]
check cert.step_clause (context MUL) (goal MUL) (MulAtLeastRight MX MY)
      == Some [yes (op term.Lt MX (int 1)), yes (op term.Lt MY (int 0)), yes (op term.Ge MP MY)]
check cert.step_clause (context MUL) (goal MUL) (MulAtLeastLeft MX MY)
      == Some [yes (op term.Lt MY (int 1)), yes (op term.Lt MX (int 0)), yes (op term.Ge MP MX)]

# Each step is accepted at `Int` terms, numerals too…
check accepted MUL ALL_MUL
check accepted MUL [MulNonneg (op term.Add MX (int 1)) MY, MulMixed (int 3) MY, MulAtLeastLeft MX MX]
# … and refused at a term that isn't an `Int`, and at an open one.
check not (accepted MUL [MulNonneg MS MY]) and not (accepted MUL [MulAtLeastRight MX MS])
check not (accepted MUL [MulMixed (Var 0) MY]) and not (accepted MUL [MulAtLeastLeft MX (Var 0)])

# In models with `x` and `y` of each sign, every step's clause holds…
fn mul_model vx vy -> m : vx~Int, vy~Int, m~Model
    let funs = \f _ -> if f == 0 then Some (model.Integer vx) else if f == 1 then Some (model.Integer vy) else Some (model.Sequence [])
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

fn all_hold vx vy steps -> r : vx~Int, vy~Int, steps~List cert.Step, r~Bool
    match steps
        []        -> True
        s :: rest -> holds_with MUL (mul_model vx vy) s and all_hold vx vy rest

check all_hold 3 4 ALL_MUL and all_hold (-3) 4 ALL_MUL and all_hold 3 (-4) ALL_MUL and all_hold (-3) (-4) ALL_MUL
check all_hold 0 (-4) ALL_MUL and all_hold 1 0 ALL_MUL and all_hold 1 5 ALL_MUL and all_hold 0 0 ALL_MUL
check model.eval (context MUL) (mul_model (-3) 4) MP == Ok (model.Integer (-12))
# … and a clause without its first two atoms is false where they hold:
# at `x` = -3, `y` = 4 the product isn't at least 0.
check model.fails (context MUL) (mul_model (-3) 4) (op term.Ge MP (int 0))

# `MulAtLeastRight` and the facts refute the query: `x >= 1` and `y > 0`,
# so `(* x y) >= y`, against `(* x y) < y`.
let X_AT_LEAST = op term.Ge MX (int 1)
let Y_POS_M = op term.Gt MY (int 0)
let BELOW_Y = op term.Lt MP MY

check checks MUL [Fact 0, Fact 1, Fact 2, MulAtLeastRight MX MY, Linear [yes X_AT_LEAST, yes (op term.Lt MX (int 1))] [1, 1],
                  Linear [yes Y_POS_M, yes (op term.Lt MY (int 0))] [1, 1], Linear [yes BELOW_Y, yes (op term.Ge MP MY)] [1, 1],
                  Resolve [] [0, 1, 2, 4, 5, 3, 6]]
# Without it, the facts have no linear contradiction: refused.
check not (checks MUL [Fact 0, Fact 1, Fact 2, Linear [yes X_AT_LEAST, yes Y_POS_M, yes BELOW_Y] [1, 1, 1], Resolve [] [0, 1, 2, 3]])

# ── Constants' definitions ───────────────────────────────────────────────────

# `n` is the 0th function; `d`, defined as `(+ n 1)`, the 1st, as `ckc`
# names a `let`'s value; `s`, defined with a parameter, the 2nd; `r`,
# defined recursively, the 3rd. The goal is `(> d n)`.
let DEF = b"(set-logic ALL)(declare-const n Int)(define-fun d () Int (+ n 1))(define-fun s ((x Int)) Int (+ x 1))(define-fun-rec r () Int (+ r 1))(assert (not (> d n)))(check-sat)"
let DN = App (Fun 0) []
let DD = App (Fun 1) []
let D_IS = cert.eq DD (op term.Add DN (int 1))

check parses DEF
# `Define`'s clause is the equation, from the definition alone…
check cert.step_clause (context DEF) (goal DEF) (Define 1) == Some [yes D_IS]
check accepted DEF [Define 1]
# … and there is none for a function that is declared, defined with
# parameters, defined recursively, or past the last.
check cert.step_clause (context DEF) (goal DEF) (Define 0) == None and cert.step_clause (context DEF) (goal DEF) (Define 2) == None
check cert.step_clause (context DEF) (goal DEF) (Define 3) == None and cert.step_clause (context DEF) (goal DEF) (Define 4) == None

# The clause holds in a model where `d` is `n + 1`, as in every model of
# the definition, and not in one where `d` is something else: the step
# rests on `checks_sound`'s `definitions`.
fn def_model d -> m : d~Int, m~Model
    model.without_arrays (\f _ -> if f == 0 then Some (model.Integer 4) else Some (model.Integer d)) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check holds_with DEF (def_model 5) (Define 1)
check not (holds_with DEF (def_model 7) (Define 1))

# The search refutes the query with it.
check solve.verdict (solve.solve (solve.prepare (context DEF)) (goal DEF) (Limits 100000)).answer == Proved

# `Unfold` at a function without parameters: at `d`, a `define-fun`, its
# clause is `Define`'s; at `r`, defined recursively, there is none, as for
# `Define`.
check cert.step_clause (context DEF) (goal DEF) (Unfold 1 []) == Some [yes D_IS]
check cert.step_clause (context DEF) (goal DEF) (Unfold 3 []) == None

# So a refutation by it is refused, where the same refutation by a
# `define-fun`'s is accepted.
let REC_CONST = b"(set-logic ALL)(define-fun-rec r () Int (+ r 1))(assert (not (= r (+ r 1))))(check-sat)"
let PLAIN_CONST = b"(set-logic ALL)(define-fun k () Int 1)(assert (not (= k 1)))(check-sat)"

check parses REC_CONST and parses PLAIN_CONST
check not (checks REC_CONST [NotGoal, Unfold 0 [], Resolve [] [0, 1]])
check checks PLAIN_CONST [NotGoal, Unfold 0 [], Resolve [] [0, 1]]
# The refusal is `Unfold`'s: it has no clause there, and the rest of the
# steps run.
check cert.step_clause (context REC_CONST) (goal REC_CONST) (Unfold 0 []) == None
check cert.run (context REC_CONST) (goal REC_CONST) [] [NotGoal] != None

# A recursive definition with a parameter that has no solution: `(f 0)`
# would be `(f 0)` plus 1. SMT-LIB reads the script as unsatisfiable, and
# `checks` accepts its refutation by `Unfold`; Z3 5.3.3 answers `sat` to it
# (`z3 -in`).
let LOOP = b"(set-logic ALL)(define-fun-rec f ((x Int)) Int (+ (f x) 1))(assert (not (= (f 0) (+ (f 0) 1))))(check-sat)"

check parses LOOP
check cert.step_clause (context LOOP) (goal LOOP) (Unfold 0 [int 0]) == Some [yes (goal LOOP)]
check checks LOOP [NotGoal, Unfold 0 [int 0], Resolve [] [0, 1]]

# Two parameters, in order: `x` is the 0th function, `y` the 1st, `sub`
# the 2nd. `Unfold` puts `x` for `a` and `y` for `b`.
let TWO = b"(set-logic ALL)(declare-const x Int)(declare-const y Int)(define-fun sub ((a Int) (b Int)) Int (- a b))(assert (not (= (sub x y) (- x y))))(check-sat)"
let TX = App (Fun 0) []
let TY = App (Fun 1) []
let SUB_XY = cert.eq (App (Fun 2) [TX, TY]) (op term.Sub TX TY)

check parses TWO
check cert.step_clause (context TWO) (goal TWO) (Unfold 2 [TX, TY]) == Some [yes SUB_XY]

# At a model where `x` is 5, `y` is 2 and `sub` meets its equation, the
# clause holds; where `sub` takes its arguments the other way round
# (`b - a`), it doesn't.
fn two_model swapped -> m : swapped~Bool, m~Model
    let funs = \f vs ->
        match (f, vs)
            (0, [])                     -> Some (model.Integer 5)
            (1, [])                     -> Some (model.Integer 2)
            (2, [Integer a, Integer b]) -> Some (model.Integer (if swapped then b - a else a - b))
            _                           -> None
    model.without_arrays funs (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check holds_with TWO (two_model False) (Unfold 2 [TX, TY])
check not (holds_with TWO (two_model True) (Unfold 2 [TX, TY]))

# ── `ite` terms ──────────────────────────────────────────────────────────────

# `x` is the 0th function, an `Int`; `s` the 1st, a sequence. The fact
# says `(ite (<= x 0) 0 x)` is negative, which it is at no `x`.
let ITE = b"(set-logic ALL)(declare-const x Int)(declare-const s (Seq Int))(assert (< (ite (<= x 0) 0 x) 0))(assert (not false))(check-sat)"
let IX = App (Fun 0) []
let IS = App (Fun 1) []
let NONPOS = op term.Le IX (int 0)
let CLAMP = model.ite_of NONPOS (int 0) IX

# The steps' clauses, from the term alone.
check cert.step_clause (context ITE) (goal ITE) (IteThen CLAMP) == Some [Lit False NONPOS, yes (cert.eq CLAMP (int 0))]
check cert.step_clause (context ITE) (goal ITE) (IteElse CLAMP) == Some [yes NONPOS, yes (cert.eq CLAMP IX)]

# Accepted at an `Int` `ite` and at one of sequences…
check accepted ITE [IteThen CLAMP, IteElse CLAMP]
check accepted ITE [IteThen (model.ite_of NONPOS IS (App (Prim term.SeqUnit) [IX])), IteElse (model.ite_of NONPOS IS IS)]
# … and refused at a term that isn't an `ite` (no clause), at an open
# one, at one whose condition isn't a `Bool`, and at one whose branches
# differ in sort.
check not (accepted ITE [IteThen IX]) and not (accepted ITE [IteElse IX])
check not (accepted ITE [IteThen (App (Prim term.Ite) [NONPOS, IX])]) and not (accepted ITE [IteElse (App (Prim term.Ite) [NONPOS, IX, IX, IX])])
check not (accepted ITE [IteThen (model.ite_of (Var 0) (int 0) IX)]) and not (accepted ITE [IteElse (model.ite_of NONPOS (Var 0) IX)])
check not (accepted ITE [IteThen (model.ite_of IX (int 0) IX)]) and not (accepted ITE [IteElse (model.ite_of IX (int 0) IX)])
check not (accepted ITE [IteThen (model.ite_of NONPOS IS IX)]) and not (accepted ITE [IteElse (model.ite_of NONPOS IS IX)])
# A `Bool` `ite` is accepted: the clause is sound at any sort (the search
# makes none there; `term.structure` has it).
check accepted ITE [IteThen (model.ite_of NONPOS NONPOS (op term.Ge IX (int 0))), IteElse (model.ite_of NONPOS NONPOS NONPOS)]

# In a model with `x` = -7, each clause holds and the term is 0…
let ITE_M = model.without_arrays (\f _ -> if f == 0 then Some (model.Integer (-7)) else Some (model.Sequence [])) (\_ -> None) (\_ -> None) (\_ _ _ -> None) (\_ _ _ _ _ -> None) (\_ _ -> Countable) 10

check holds_with ITE ITE_M (IteThen CLAMP) and holds_with ITE ITE_M (IteElse CLAMP)
check model.eval (context ITE) ITE_M CLAMP == Ok (model.Integer 0)
# … and a clause built wrongly, the condition with the other branch, is
# false there. (`cert` can't be handed such a clause: it makes the clause
# from `t` itself, so there is no refusal of one to test.)
check not (cert.clause_holds (context ITE) ITE_M [Lit False NONPOS, yes (cert.eq CLAMP IX)])

# The search refutes the fact with them: no `x` makes the term negative.
check solve.verdict (solve.solve (solve.prepare (context ITE)) (goal ITE) (Limits 100000)).answer == Proved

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

check model.refutes (context PLAIN) (goal PLAIN) SILENT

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
check list.all (\t -> model.buildable (context AND) SILENT t) (cert.terms (context AND) (goal AND) (Refutation GOOD))
