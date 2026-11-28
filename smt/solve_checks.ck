# solve_checks.ck — `check`s of `smt.solve`'s search (`smt.cdcl`): goals
# whose refutation needs decisions and learned clauses, one that needs
# several, a satisfiable structure, and the work running out. Every
# `ckc check` of this file runs them.

module solve_checks

import std.list
import smtlib (Query)
import term (Term, Context, App, Boolean)
import cert (Step, Resolve)
import solve (Limits, Valid, Proved, GaveUp, Satisfiable, OutOfWork)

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

fn solved src work -> v : src~Bytes, work~Nat, v~solve.Verdict
    solve.verdict (solve.solve (solve.prepare (context src)) (goal src) (Limits work)).answer

# How many of the refutation's steps add a clause that isn't empty: the
# clauses the search learned (each `Resolve`).
fn learned src work -> n : src~Bytes, work~Nat, n~Nat
    match (solve.solve (solve.prepare (context src)) (goal src) (Limits work)).answer
        Valid r -> nonempty r.steps
        _       -> 0

fn nonempty steps -> n : steps~List Step, n~Nat
    match steps
        []                         -> 0
        Resolve (_ :: _) _ :: rest -> 1 + nonempty rest
        _ :: rest                  -> nonempty rest

# Every clause of two variables but `(or (not p) (not q))`, and the goal
# `(and p q)`: unit propagation alone assigns nothing, so the refutation
# needs a decision and a learned clause.
let TWO = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(assert (or p (not q)))(assert (or (not p) q))(assert (not (and p q)))(check-sat)"

check solved TWO 1000 == Proved
check learned TWO 1000 >= 1

# Every clause of three variables, the last as the goal: several learned
# clauses.
let THREE = b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(assert (or p q (not r)))(assert (or p (not q) r))(assert (or p (not q) (not r)))(assert (or (not p) q r))(assert (or (not p) q (not r)))(assert (or (not p) (not q) r))(assert (not (and p q r)))(check-sat)"

check solved THREE 1000 == Proved
check learned THREE 1000 >= 2

# Satisfiable as Booleans: `p` false and `q` true.
check solved b"(set-logic ALL)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(assert (not p))(check-sat)" 1000
      == GaveUp Satisfiable

# Out of work before the search ends.
check solved THREE 40 == GaveUp OutOfWork
