# cert_checks.ck — `check`s of `smt.cert`: refutations `checks` accepts,
# each changed in one way it must reject (a hint that leaves two literals
# open, a clause number past those added, a last clause that isn't empty,
# an atom that isn't a closed `Bool`, a structure clause that isn't one, a
# chain of equalities that doesn't connect, a linear combination that
# doesn't cancel), the arithmetic steps at models, and what `smt.solve`
# finds (more in `solve_checks.ck`). Every `ckc check` of this file runs
# them.

module cert_checks

import std.list
import smtlib (Query)
import term (Sort, Term, Context, Var, App, Prim, Num, Boolean, Fun, Con, Eq)
import cert (Refutation, Lit, Fact, NotGoal, Structure, Resolve, Refl, Symm, Trans, Cong, Linear, EqLe, EqGe, Split)
import model (Model, Value, Truth, Element, ArrayElem, Countable)
import solve (Limits, Proved, GaveUp, Incomplete)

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
check list.contains (cert.terms (context UNDER_F) (goal UNDER_F) (Refutation UNDER_F_STEPS)) (cert.eq FAC FBC)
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
