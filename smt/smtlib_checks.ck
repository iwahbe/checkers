# smtlib_checks.ck — `check`s of how `smtlib.render` writes an assertion
# that the reader read as several commands (`split`, `Layout`): back as the
# one assertion it was; and, where a layout isn't one the reader makes of
# its commands (`grouped`: it doesn't fit them, has no axiom, or would
# straddle the goal), one assertion per command, which says the same.
# Every `ckc check` of this file runs them.

module smtlib_checks

import std.collection.list
import term
import smtlib (Query, Layout, One, Under, Both, Unless)
import smtlib

let HEAD = b"(set-logic ALL)\n(declare-const n Int)\n(declare-fun f (Int) Int)\n"
let TAIL = b"(assert (not (>= (f 1) 0)))\n(check-sat)\n"
let AXIOM = b"(forall ((a Int)) (! (>= (f a) n) :pattern ((f a))))"
let SPLIT = HEAD ++ b"(assert (and (>= n 0) " ++ AXIOM ++ b"))\n" ++ TAIL
let APART = HEAD ++ b"(assert (>= n 0))\n(assert " ++ AXIOM ++ b")\n" ++ TAIL

# The commands `src` reads as, if it reads.
fn commands src -> n : src~Bytes, n~Option Nat
    match smtlib.parse src
        Ok q  -> Some (len (term.commands q.context))
        Err _ -> None

# `src` read and written again, with its layout replaced by `ls` if given.
fn rendered src ls -> r : src~Bytes, ls~Option (List Layout), r~Option Bytes
    match smtlib.parse src
        Ok q  ->
            match ls
                None    -> Some (smtlib.render q)
                Some xs -> Some (smtlib.render (Query q.options q.logic q.context q.goal q.goal_at q.core q.values xs))
        Err _ -> None

# The `and` is two commands, a fact and an axiom, after the two
# declarations; the same as the text that writes them apart.
lemma commands_split_and
    ensures commands SPLIT == Some 4
lemma commands_apart
    ensures commands APART == Some 4
lemma rendered_split_as_read
    ensures rendered SPLIT None == Some SPLIT
lemma rendered_apart_as_read
    ensures rendered APART None == Some APART

# A layout that doesn't fit is written one assertion per command: a premise
# the fact doesn't have, an `and` of one part, a group longer than the
# commands, and no layout at all.
lemma rendered_missing_premise_apart
    ensures rendered SPLIT (Some [One, One, Under (Both [One, One])]) == Some APART
lemma rendered_and_of_one_part_apart
    ensures rendered SPLIT (Some [One, One, Both [Both [One, One]]]) == Some APART
lemma rendered_group_too_long_apart
    ensures rendered SPLIT (Some [One, One, Both [One, One, One]]) == Some APART
lemma rendered_no_layout_apart
    ensures rendered SPLIT (Some []) == Some APART

# A group that would straddle the goal: the fact before it, the axiom after.
let ACROSS = HEAD ++ b"(assert (>= n 0))\n" ++ TAIL_GOAL ++ b"(assert " ++ AXIOM ++ b")\n(check-sat)\n"
let TAIL_GOAL = b"(assert (not (>= (f 1) 0)))\n"
lemma rendered_straddling_group_apart
    ensures rendered ACROSS (Some [One, One, Both [One, One]]) == Some ACROSS

# Leaves whose first premises differ aren't under one `=>`.
let DIFFER = HEAD ++ b"(assert (=> (>= n 0) (>= n 1)))\n(assert (=> (>= n 2) " ++ AXIOM ++ b"))\n" ++ TAIL
lemma rendered_differing_premises_as_read
    ensures rendered DIFFER None == Some DIFFER
lemma rendered_differing_premises_layout
    ensures rendered DIFFER (Some [One, One, Under (Both [One, One])]) == Some DIFFER

# A group without an axiom isn't one the reader makes: its facts are written
# apart, though `(=> (>= n 0) (and (>= n 1) (>= n 2)))` would say the same.
let FACTS = HEAD ++ b"(assert (=> (>= n 0) (>= n 1)))\n(assert (=> (>= n 0) (>= n 2)))\n" ++ TAIL
lemma rendered_group_without_axiom_apart
    ensures rendered FACTS (Some [One, One, Under (Both [One, One])]) == Some FACTS

# `(ite (not A) false B)`, how `ckc` writes `A and B`, with an axiom in
# `B`: a fact and an axiom, as `SPLIT` is, written back as it was.
let UNLESS = HEAD ++ b"(assert (ite (not (>= n 0)) false " ++ AXIOM ++ b"))\n" ++ TAIL
lemma commands_unless
    ensures commands UNLESS == Some 4
lemma rendered_unless_as_read
    ensures rendered UNLESS None == Some UNLESS
lemma rendered_unless_as_and
    ensures rendered UNLESS (Some [One, One, Both [One, One]]) == Some SPLIT
lemma rendered_split_as_unless
    ensures rendered SPLIT (Some [One, One, Unless One One]) == Some UNLESS

# Under a premise: the premise stays where it was, outside the `ite`.
let UNLESS_UNDER = HEAD ++ b"(assert (=> (>= n 1) (ite (not (>= n 0)) false " ++ AXIOM ++ b")))\n" ++ TAIL
lemma commands_unless_under_premise
    ensures commands UNLESS_UNDER == Some 4
lemma rendered_unless_under_premise
    ensures rendered UNLESS_UNDER None == Some UNLESS_UNDER

# Nested, as `A and (B and forall …)` is written.
let UNLESS_TWICE = HEAD ++ b"(assert (ite (not (>= n 0)) false (ite (not (>= n 1)) false " ++ AXIOM ++ b")))\n" ++ TAIL
lemma commands_unless_twice
    ensures commands UNLESS_TWICE == Some 5
lemma rendered_unless_twice
    ensures rendered UNLESS_TWICE None == Some UNLESS_TWICE

# With no axiom in `B`, an ordinary fact: one command, as before.
let UNLESS_FACT = HEAD ++ b"(assert (ite (not (>= n 0)) false (>= n 1)))\n" ++ TAIL
lemma commands_unless_fact
    ensures commands UNLESS_FACT == Some 3
lemma rendered_unless_fact
    ensures rendered UNLESS_FACT None == Some UNLESS_FACT

# Near shapes aren't split: `or` and `implies` as `ckc` writes them,
# `(ite A false B)` and a `forall` in `A` are one fact each, its `forall` a
# `term.All` inside it, written back as read, also with a name.
let NEAR_OR = HEAD ++ b"(assert (ite (not (>= n 0)) " ++ AXIOM ++ b" true))\n" ++ TAIL
let NEAR_IMPLIES = HEAD ++ b"(assert (ite (not (>= n 0)) true " ++ AXIOM ++ b"))\n" ++ TAIL
let NEAR_POSITIVE = HEAD ++ b"(assert (ite (>= n 0) false " ++ AXIOM ++ b"))\n" ++ TAIL
let NEAR_FIRST = HEAD ++ b"(assert (ite (not " ++ AXIOM ++ b") false (>= n 0)))\n" ++ TAIL
lemma near_or_not_split
    ensures commands NEAR_OR == Some 3 and rendered NEAR_OR None == Some NEAR_OR
lemma near_implies_not_split
    ensures commands NEAR_IMPLIES == Some 3 and rendered NEAR_IMPLIES None == Some NEAR_IMPLIES
lemma near_positive_not_split
    ensures commands NEAR_POSITIVE == Some 3 and rendered NEAR_POSITIVE None == Some NEAR_POSITIVE
lemma near_forall_first_not_split
    ensures commands NEAR_FIRST == Some 3 and rendered NEAR_FIRST None == Some NEAR_FIRST
let NEAR_NAMED = HEAD ++ b"(assert (! (ite (not (>= n 0)) false " ++ AXIOM ++ b") :named a))\n" ++ TAIL
lemma near_named_not_split
    ensures commands NEAR_NAMED == Some 3 and rendered NEAR_NAMED None == Some NEAR_NAMED
