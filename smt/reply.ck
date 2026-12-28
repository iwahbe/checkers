# reply.ck — our answer to a query, and how Z3 would write it.
#
# Our answer is `smt.solve`'s: `Valid` only with a refutation
# `cert.checks` accepted, otherwise `Unknown` with why. (`solve` never
# answers `Invalid` yet, #86; writing a model for `sat` comes with it.)
# `write` gives the answer in Z3's output format, so `main`
# can stand in for `z3 -in`: `unsat` or `unknown`, then what Z3 writes for
# each command after `(check-sat)`: for `(get-unsat-core)`, the core or the
# error Z3 gives when it has none; for `(get-value …)`, the error Z3 gives
# when it has no model.

module reply

import smtlib (Query, Opt, Atom, SExpr, Node, Leaf, Symbol)
import smtlib
import term
import std.string
import solve (Limits, OutOfWork, Unsupported, Quantified, Incomplete, Proved, Refuted, GaveUp)
import solve

# Why we give up on a query: `smt.solve`'s reason.
export type Reason = g~solve.GiveUp

# Our answer to a query: `Valid` if the goal follows from the context (Z3
# says `unsat`), `Unknown` if we can't tell.
export enum Answer
    Valid
    Unknown why : why~Reason

# What `why` is, in words.
export fn reason why -> r : why~Reason, r~Bytes
    match why
        OutOfWork        -> b"out of work"
        Unsupported what -> b"unsupported: " ++ string.bytes what
        Quantified       ->
            b"unsupported: a `forall` inside a formula, one not read as an axiom (an assertion's `forall` is one where it is the whole assertion or the conclusion of its `=>`s, and, in an unnamed assertion, also where it is reached through `and`s (`(ite (not A) false B)` among them) and the conclusions of `=>`s; any other is inside a formula: under `not`, in a premise of `=>`, inside `or`, `=` or another `forall`, in a part of a named assertion's `and`, in the goal or a definition): nothing here decides whether one holds"
        Incomplete       ->
            b"the Boolean structure has a satisfying assignment that no check rules out (not a model): each function `define-fun` defines without parameters equal to its body, but no function defined with parameters or recursively unfolded at its calls; the equalities the atoms have outside a `let` or a `lambda` (of `Bool`s too) and congruence, with that two predicates in one class (applications of a function, a selector or a tester, `select` or `seq.nth`) have one value, but not that an atom's value puts it in one class with `true` or `false` (where `p` is true, `(f p)` isn't `(f true)`); the datatype steps, without that some tester holds or acyclicity; sequences' lengths (none negative, a unit's 1, a concatenation's its parts' sum) of each sequence `s` whose `(seq.len s)` the atoms have outside a `let` or a `lambda`, of `s`'s parts, and of the units and concatenations the e-graph makes equal to `s` or to one of its parts, but not that the empty sequence's is 0, nor that sequences with the same contents are equal, nor anything of `seq.nth` but that two `Bool` ones in one class have one value, and, for each `(seq.nth s i)` the atoms have outside a `let` or a `lambda`, that it is `x` where `s`'s class has a unit `(seq.unit x)` and `i`'s class the numeral 0, and that it is `(seq.nth x_0 i)` where `s`'s class has a concatenation whose first part is `x_0` and `i` is from 0 to below `x_0`'s length, with, where an element is a `Bool` that is a connective or a constant (as a constructor's field may be too), its structure (`(seq.unit (and p q))` splits on `p` and `q`, `(seq.unit true)` is true; a connective under a `let` splits too, but into `let` terms, which nothing ties to what they bind), but nothing of `seq.extract`; `div` and `mod` by a nonzero numeral `k` (the remainder from 0 to `|k| - 1`, and `k` times the quotient plus it the dividend), and `mod` by any other term `k` (at least 0 and below `|k|` where `k` isn't 0, but nothing of `div` by it), where the atoms have them outside a `let` or a `lambda`; an `ite` term that isn't a `Bool`, the branch its condition picks, where the atoms have it outside a `let` or a `lambda`; and rational combinations of the comparisons, with `<` as `<= -1` and equalities given to arithmetic, and taken from it only between the arguments at one position of two applications of one function, constructor, selector, tester or constant array (or an operation other than `+`, `-`, a comparison, `=`, a connective, `ite` and a product arithmetic sees as a constant times a sum), in different classes, where at every position at which the two differ, the difference of the arguments, its terms summed by class, is the constant 0 or every class whose sum isn't 0 has a term of a comparison given to arithmetic, and a product of two terms, neither a constant, an opaque term but for that it isn't negative where both factors are at least 0 or both at most 0, that it isn't positive where one is at least 0 and the other at most 0, and that it is at least either factor where the other is at least 1 and that one isn't negative, where the atoms have it outside a `let` or a `lambda` (not that it is positive or negative where its factors' signs say so, nor that it isn't 0 where neither factor is, nor its value where the factors' are known, nor that `(* x y)` is `(* y x)`)"

# `why` as one word, for files that list rows.
export fn key why -> r : why~Reason, r~String
    match why
        OutOfWork     -> "out-of-work"
        Unsupported _ -> "unsupported"
        Quantified    -> "unsupported"
        Incomplete    -> "incomplete"

# The work `solve` may do on one query (`solve.Limits`' units).
export let LIMITS = Limits 1000000

# Our answer to `q`, and the work it took.
export fn solved q -> r : q~Query, r~(Answer, Nat)
    let out = solve.solve (solve.prepare q.context) q.goal LIMITS
    match solve.verdict out.answer
        Proved     -> (Valid, out.work)
        # Not yet: `solve` gives no counterexamples (#86). `sat` will need
        # the model written for `(get-value …)`.
        Refuted    -> (Unknown (Unsupported "writing a counterexample"), out.work)
        GaveUp why -> (Unknown why, out.work)

# Our answer to `q`.
export fn answer q -> a : q~Query, a~Answer
    let (a, _) = solved q
    a

# Our answer to the query `src` reads as, written as Z3 writes its own.
#
# `main` has no model to show after its `unsat` or `unknown`, so a
# `(get-value …)` gets Z3's error for that case, `(error "line L column C:
# model is not available")`, where L and C are as Z3 gives those of the
# command's closing `)` (`z3_column`). (Z3 itself may show a model after
# `unknown`; `main` has none.)
#
# A `(get-unsat-core)` gets, as from Z3, an error at its closing `)` unless
# the query sets `(set-option :produce-unsat-cores true)` and the answer is
# `Valid`; then it gets the names of the query's assertions, all of them in
# the order written. That is a core, if not the smallest: the assertions
# contradict each other. (The names of the facts a certificate uses will
# be a smaller one, #86.) It needn't be Z3's text once `Valid` is reached:
# the comparison must then compare a core as a core, not as text.
export fn write src q a -> r : src~Bytes, q~Query, a~Answer, r~Bytes
    let verdict = match a
        Valid     -> b"unsat\n"
        Unknown _ -> b"unknown\n"
    match smtlib.read src
        Err _ -> verdict
        Ok es -> verdict ++ asked src q a (after_check_sat es)

# Whether what `write` gives holds an error: Z3 then exits with status 1.
export fn has_error q a -> r : q~Query, a~Answer, r~Bool
    q.values != None or (q.core and not (a == Valid and cores_on q.options))

# Whether the options ask for unsat cores (`:produce-unsat-cores true`).
fn cores_on os -> r : os~List Opt, r~Bool
    match os
        []        -> False
        o :: rest -> (o.key == b"produce-unsat-cores" and is_true o.value) or cores_on rest

fn is_true v -> r : v~Atom, r~Bool
    match v
        Symbol t False -> t == b"true"
        _              -> False

# The commands after `(check-sat)`.
fn after_check_sat es -> r : es~List (SExpr src), r~List (SExpr src)
    match es
        []        -> []
        Node [Leaf (Symbol n False) _] _ :: rest if n == b"check-sat" -> rest
        _ :: rest -> after_check_sat rest

# What Z3 writes for each of `es`, commands after `(check-sat)`.
fn asked src q a es -> r : src~Bytes, q~Query, a~Answer, es~List (SExpr src), r~Bytes
    match es
        []        -> b""
        e :: rest -> one src q a e ++ asked src q a rest

fn one src q a e -> r : src~Bytes, q~Query, a~Answer, e~SExpr src, r~Bytes
    match e
        Node (Leaf (Symbol n False) _ :: _) at if n == b"get-unsat-core" ->
            if not (cores_on q.options)
                error_at src at b"unsat core construction is not enabled, use command (set-option :produce-unsat-cores true)"
            else if a == Valid
                b"(" ++ names (term.names q.context) ++ b")\n"
            else
                error_at src at b"unsat core is not available"
        Node (Leaf (Symbol n False) _ :: _) at if n == b"get-value" -> error_at src at b"model is not available"
        _ -> b""

# Names separated by spaces.
fn names ns -> r : ns~List term.Name, r~Bytes
    match ns
        []        -> b""
        [n]       -> smtlib.name_text n
        n :: rest -> smtlib.name_text n ++ b" " ++ names rest

# Z3's error for the command at `at`: at its closing `)`.
fn error_at src at message -> r : src~Bytes, at~Nat, at < len src, message~Bytes, r~Bytes
    match smtlib.end_of src at
        Err _ -> b""
        Ok j  ->
            let (line, _) = smtlib.position src (j - 1)
            let col = z3_column src (j - 1)
            b"(error \"line " ++ smtlib.numeral line ++ b" column " ++ smtlib.numeral col ++ b": " ++ message ++ b"\")\n"

# The column Z3 (5.3.3) gives byte `pos`: its offset in its line, counted
# from 0, and one more on the first line and on a line that starts inside a
# quoted symbol (measured; a line starting inside a comment doesn't).
fn z3_column src pos -> r : src~Bytes, pos~Nat, pos <= len src, r~Nat
    let (start, extra) = line_start src 0 pos False False 0 1
    pos - start + extra

# Where the line holding `pos` starts, and whether it is one more, reading
# from `i`: `bar` and `comment` say whether `i` is inside a quoted symbol or
# a comment, `start` and `extra` are so far.
fn line_start src i pos bar comment start extra -> r : src~Bytes, i~Nat, pos~Nat, i <= pos, pos <= len src, bar~Bool,
                                                       comment~Bool, start~Nat, start <= i, extra~Nat,
                                                       r~((s~Nat, s <= pos), Nat)
    decreasing pos - i
    if i >= pos
        (start, extra)
    else
        let b = src[i]
        if b == '\n'
            line_start src (i + 1) pos bar False (i + 1) (if bar then 1 else 0)
        else if comment
            line_start src (i + 1) pos bar True start extra
        else if b == '|'
            line_start src (i + 1) pos (not bar) False start extra
        else if b == ';' and not bar
            line_start src (i + 1) pos bar True start extra
        else
            line_start src (i + 1) pos bar False start extra
