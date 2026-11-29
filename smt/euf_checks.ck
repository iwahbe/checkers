# euf_checks.ck — `check`s of `smt.euf`: congruence closure over equalities
# given as facts, and the refutations its explanations give, which
# `cert.checks` must accept: transitivity, symmetry, congruence under a
# function of two arguments and through a constructor, nested congruence,
# and a goal that doesn't follow, which gets none. Every `ckc check` of
# this file runs them.

module euf_checks

import std.list
import smtlib (Query)
import term (Term, Context, App, Prim, Eq)
import cert (Refutation, Step, Fact, NotGoal, Resolve)
import euf (Egraph, Given)

fn query src -> q : src~Bytes, q~Option Query
    match smtlib.parse src
        Ok x  -> Some x
        Err _ -> None

# The facts that are equalities, numbered as `term.facts` numbers them,
# merged.
fn given g fs k -> r : g~Egraph, fs~List Term, k~Nat, r~Egraph
    match fs
        []        -> g
        f :: rest ->
            match f
                App (Prim Eq) [x, y] ->
                    let (g1, a) = euf.add g x
                    let (g2, b) = euf.add g1 y
                    given (euf.merge g2 a b (Given f)) rest (k + 1)
                _                    -> given g rest (k + 1)

fn index_of fs t k -> r : fs~List Term, t~Term, k~Nat, r~Nat
    match fs
        []        -> k
        f :: rest -> if f == t then k else index_of rest t (k + 1)

fn fact_steps fs ts -> r : fs~List Term, ts~List Term, r~List Step
    match ts
        []        -> []
        t :: rest -> Fact (index_of fs t 0) :: fact_steps fs rest

fn upto n -> r : n~Nat, r~List Nat
    if n == 0 then [] else upto (n - 1) ++ [n - 1]

# A refutation of the facts and `not goal`, for a goal `(= a b)`, from
# congruence closure alone: the facts it rests on, the goal taken as
# false, the explanation's steps, then the empty clause by unit propagation
# along all of them.
fn refute c goal -> r : c~Context, goal~Term, r~Option Refutation
    match explanation c goal None
        Some e -> Some (refutation (term.facts c) e)
        None   -> None

# The explanation of the goal `(= a b)` from the facts, with `fuel` for it
# if given (else `explain`'s own), within `WORK`.
fn explanation c goal fuel -> r : c~Context, goal~Term, fuel~Option Nat, r~Option euf.Explanation
    explanation_within c goal fuel WORK

let WORK = 100000

fn explanation_within c goal fuel work -> r : c~Context, goal~Term, fuel~Option Nat, work~Nat, r~Option euf.Explanation
    match goal
        App (Prim Eq) [x, y] ->
            let g = given euf.empty (term.facts c) 0
            let (g1, a) = euf.add g x
            let (g2, b) = euf.add g1 y
            match fuel
                Some n -> euf.explain_within g2 a b n work
                None   -> euf.explain g2 a b work
        _                    -> None

fn refutation fs e -> r : fs~List Term, e~euf.Explanation, r~Refutation
    let steps = fact_steps fs e.given ++ [NotGoal] ++ e.steps
    Refutation (steps ++ [Resolve [] (upto (list.length steps))])

fn proved src -> r : src~Bytes, r~Bool
    match query src
        Some q ->
            match refute q.context q.goal
                Some rf -> cert.checks q.context q.goal rf
                None    -> False
        None   -> False

# Whether closure finished within its fuel for the facts of `src`.
fn closed src -> r : src~Bytes, r~Bool
    match query src
        Some q -> euf.complete (given euf.empty (term.facts q.context) 0)
        None   -> False

fn found src -> r : src~Bytes, r~Bool
    match query src
        Some q -> refute q.context q.goal != None
        None   -> False

let EUF = b"(set-logic ALL)(declare-sort U 0)(declare-fun f (U U) U)(declare-fun g (U) U)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)"

fn euf facts goal -> src : facts~Bytes, goal~Bytes, src~Bytes
    EUF ++ facts ++ b"(assert (not " ++ goal ++ b"))(check-sat)"

# Transitivity, and symmetry where a fact is the other way round.
check proved (euf b"(assert (= a b))(assert (= b c))" b"(= a c)")
check proved (euf b"(assert (= b a))(assert (= c b))" b"(= a c)")
check proved (euf b"(assert (= a b))(assert (= c d))(assert (= b c))" b"(= d a)")
# Reflexivity.
check proved (euf b"" b"(= a a)")
# The goal is a fact.
check proved (euf b"(assert (= a b))" b"(= a b)")
# Congruence under a function of two arguments.
check proved (euf b"(assert (= a b))" b"(= (f a c) (f b c))")
check proved (euf b"(assert (= a b))(assert (= c d))" b"(= (f a c) (f b d))")
# Nested: `a = b` gives `g a = g b`, then `f (g a) a = f (g b) b`.
check proved (euf b"(assert (= a b))" b"(= (f (g a) a) (f (g b) b))")
# Congruence found as classes merge: `g a = c`, `g b = d`, `a = b` give
# `c = d`.
check proved (euf b"(assert (= (g a) c))(assert (= (g b) d))(assert (= a b))" b"(= c d)")
# Through a constructor.
check proved b"(set-logic ALL)(declare-sort U 0)(declare-datatypes ((P 0)) (((mk (fst U) (snd U)))))(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (not (= (mk a c) (mk b c))))(check-sat)"
# Satisfiable: no explanation.
check not (found (euf b"(assert (= a b))" b"(= a c)"))
check not (found (euf b"(assert (= a b))" b"(= (f a c) (f c b))"))
# Closure finishes within its fuel.
check closed (euf b"(assert (= (g a) c))(assert (= (g b) d))(assert (= a b))(assert (= c (f c d)))" b"(= c d)")
# A longer chain, with a congruence inside each link: `g` applied five
# times on both sides.
check proved (euf b"(assert (= a b))" b"(= (g (g (g (g (g a))))) (g (g (g (g (g b))))))")
# Congruence on the facts' own terms makes `c = d`, and from it
# `(f c d) = (f d c)`.
check proved (euf b"(assert (= c (g a)))(assert (= d (g b)))(assert (= b a))" b"(= (f c d) (f d c))")

# Out of fuel: explaining a chain of three links with fuel 2 stops short.
# The explanation says so, and the refutation built from it is refused.
fn short_of src fuel -> r : src~Bytes, fuel~Nat, r~(Bool, Bool)
    match query src
        Some q ->
            match explanation q.context q.goal (Some fuel)
                Some e -> (e.ended == euf.Whole, cert.checks q.context q.goal (refutation (term.facts q.context) e))
                None   -> (True, True)
        None   -> (True, True)

let THREE = euf b"(assert (= a b))(assert (= b c))(assert (= c d))" b"(= a d)"
check short_of THREE 2 == (False, False)
# With enough fuel, the same goal: complete, and accepted.
check short_of THREE 100 == (True, True)
# Inside a congruence: fuel for the chain but not for the arguments.
check short_of (euf b"(assert (= a b))" b"(= (g (g a)) (g (g b)))") 3 == (False, False)
check short_of (euf b"(assert (= a b))" b"(= (g (g a)) (g (g b)))") 100 == (True, True)

# Within one explanation, a pair is explained once. `c1 = g c0 c0`,
# `c2 = g c1 c1`, ..., and the same for `d`, with `c0 = d0`: explaining
# `c4 = d4` explains `c3 = d3` once for both arguments of `g`, so its steps
# grow with the depth, not twice at each level.
let DOUBLED = b"(set-logic ALL)(declare-sort U 0)(declare-fun g (U U) U)(declare-const c0 U)(declare-const d0 U)(declare-const c1 U)(declare-const d1 U)(declare-const c2 U)(declare-const d2 U)(declare-const c3 U)(declare-const d3 U)(declare-const c4 U)(declare-const d4 U)(assert (= c0 d0))(assert (= c1 (g c0 c0)))(assert (= d1 (g d0 d0)))(assert (= c2 (g c1 c1)))(assert (= d2 (g d1 d1)))(assert (= c3 (g c2 c2)))(assert (= d3 (g d2 d2)))(assert (= c4 (g c3 c3)))(assert (= d4 (g d3 d3)))(assert (not (= c4 d4)))(check-sat)"

fn steps_of src work -> r : src~Bytes, work~Nat, r~Option (Nat, Bool)
    match query src
        Some q ->
            match explanation_within q.context q.goal None work
                Some e -> Some (list.length e.steps, e.ended == euf.NoWork)
                None   -> None
        None   -> None

fn accepted_within src work -> r : src~Bytes, work~Nat, r~Bool
    match query src
        Some q ->
            match explanation_within q.context q.goal None work
                Some e -> cert.checks q.context q.goal (refutation (term.facts q.context) e)
                None   -> False
        None   -> False

check proved DOUBLED
check steps_of DOUBLED WORK == Some (16, False)
# Twice as deep, twice the steps: linear in the depth.
let DOUBLED_8 = b"(set-logic ALL)(declare-sort U 0)(declare-fun g (U U) U)(declare-const c0 U)(declare-const d0 U)(declare-const c1 U)(declare-const d1 U)(declare-const c2 U)(declare-const d2 U)(declare-const c3 U)(declare-const d3 U)(declare-const c4 U)(declare-const d4 U)(declare-const c5 U)(declare-const d5 U)(declare-const c6 U)(declare-const d6 U)(declare-const c7 U)(declare-const d7 U)(declare-const c8 U)(declare-const d8 U)(assert (= c0 d0))(assert (= c1 (g c0 c0)))(assert (= d1 (g d0 d0)))(assert (= c2 (g c1 c1)))(assert (= d2 (g d1 d1)))(assert (= c3 (g c2 c2)))(assert (= d3 (g d2 d2)))(assert (= c4 (g c3 c3)))(assert (= d4 (g d3 d3)))(assert (= c5 (g c4 c4)))(assert (= d5 (g d4 d4)))(assert (= c6 (g c5 c5)))(assert (= d6 (g d5 d5)))(assert (= c7 (g c6 c6)))(assert (= d7 (g d6 d6)))(assert (= c8 (g c7 c7)))(assert (= d8 (g d7 d7)))(assert (not (= c8 d8)))(check-sat)"

check steps_of DOUBLED_8 WORK == Some (32, False)
# With too little work, it stops: `NoWork`, and the refutation is refused.
check steps_of DOUBLED 10 == Some (4, True)
check not (accepted_within DOUBLED 10)
check accepted_within DOUBLED WORK
