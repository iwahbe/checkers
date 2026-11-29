# smtlib_checks.ck — `check`s of how `smtlib.render` writes an assertion
# that the reader read as several commands (`split`, `Layout`): back as the
# one assertion it was; and, where a layout isn't one the reader makes of
# its commands (`grouped`: it doesn't fit them, has no axiom, or would
# straddle the goal), one assertion per command, which says the same.
# Every `ckc check` of this file runs them.

module smtlib_checks

import std.list
import term
import smtlib (Query, Layout, One, Under, Both)

let HEAD = b"(set-logic ALL)\n(declare-const n Int)\n(declare-fun f (Int) Int)\n"
let TAIL = b"(assert (not (>= (f 1) 0)))\n(check-sat)\n"
let AXIOM = b"(forall ((a Int)) (! (>= (f a) n) :pattern ((f a))))"
let SPLIT = HEAD ++ b"(assert (and (>= n 0) " ++ AXIOM ++ b"))\n" ++ TAIL
let APART = HEAD ++ b"(assert (>= n 0))\n(assert " ++ AXIOM ++ b")\n" ++ TAIL

# The commands `src` reads as, if it reads.
fn commands src -> n : src~Bytes, n~Option Nat
    match smtlib.parse src
        Ok q  -> Some (list.length (term.commands q.context))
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
check commands SPLIT == Some 4
check commands APART == Some 4
check rendered SPLIT None == Some SPLIT
check rendered APART None == Some APART

# A layout that doesn't fit is written one assertion per command: a premise
# the fact doesn't have, an `and` of one part, a group longer than the
# commands, and no layout at all.
check rendered SPLIT (Some [One, One, Under (Both [One, One])]) == Some APART
check rendered SPLIT (Some [One, One, Both [Both [One, One]]]) == Some APART
check rendered SPLIT (Some [One, One, Both [One, One, One]]) == Some APART
check rendered SPLIT (Some []) == Some APART

# A group that would straddle the goal: the fact before it, the axiom after.
let ACROSS = HEAD ++ b"(assert (>= n 0))\n" ++ TAIL_GOAL ++ b"(assert " ++ AXIOM ++ b")\n(check-sat)\n"
let TAIL_GOAL = b"(assert (not (>= (f 1) 0)))\n"
check rendered ACROSS (Some [One, One, Both [One, One]]) == Some ACROSS

# Leaves whose first premises differ aren't under one `=>`.
let DIFFER = HEAD ++ b"(assert (=> (>= n 0) (>= n 1)))\n(assert (=> (>= n 2) " ++ AXIOM ++ b"))\n" ++ TAIL
check rendered DIFFER None == Some DIFFER
check rendered DIFFER (Some [One, One, Under (Both [One, One])]) == Some DIFFER

# A group without an axiom isn't one the reader makes: its facts are written
# apart, though `(=> (>= n 0) (and (>= n 1) (>= n 2)))` would say the same.
let FACTS = HEAD ++ b"(assert (=> (>= n 0) (>= n 1)))\n(assert (=> (>= n 0) (>= n 2)))\n" ++ TAIL
check rendered FACTS (Some [One, One, Under (Both [One, One])]) == Some FACTS
