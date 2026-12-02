# parallel.ck — parallelism without blocking (SPEC §8.6).
#
#   parallel FILE1 FILE2   reads both files at the same time and reports
#                          whether their contents are identical.

module parallel

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.files (Fs, IoError)
import std.future (Future)
import std.string (debug, from_utf8)
import std.list (length, take, drop, sorted, perm)

# ── Pure parallelism ─────────────────────────────────────────────────────────
# `par` sorts both halves at once. To the prover `par t == t`, so `sort` is
# still an ordinary pure function and keeps its correctness proof: a verified
# merge sort (milestone M5). `decreasing` gives each recursion a measure that
# must get smaller at every recursive call; the `have` lines bring in the list
# lemmas the permutation proof needs.

export fn sort xs -> out : xs~List Int, out~List Int, sorted out, perm xs out
    decreasing length xs
    match xs
        []  -> []
        [x] -> [x]
        _   ->
            let half = length xs / 2
            let (l, r) = par (sort (take half xs), sort (drop half xs))
            have list.take_drop half xs
            have list.bag_append (take half xs) (drop half xs)
            have list.bag_append l r
            merge l r

fn merge l r -> out : l~List Int, r~List Int, sorted l, sorted r,
                      out~List Int, sorted out, perm (l ++ r) out
    decreasing length l + length r
    have list.bag_append l r
    match (l, r)
        ([], _)            -> r
        (_, [])            -> l
        (x :: xs, y :: ys) ->
            have list.bag_append l ys
            if x <= y then x :: merge xs r else y :: merge l ys

# ── Effectful parallelism ────────────────────────────────────────────────────
# Both reads are forked and run in parallel; `join` gives their results once
# both are done. Meanwhile `main` waits without holding a thread.

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { fs, term, sched } = sys
    match args
        [a1, a2] ->
            match (from_utf8 a1, from_utf8 a2)
                (Some p1, Some p2) ->
                    do
                        a <- future.fork sched (files.read p1 fs)
                        b <- future.fork sched (files.read p2 fs)
                        (x, y) <- future.join (a, b)
                        compare_files p1 x p2 y term
                (None, _)          -> not_text a1 term
                (_, None)          -> not_text a2 term
        _        ->
            do
                terminal.eprint_line "usage: parallel FILE1 FILE2" term
                pure (Failure 2)

fn not_text arg term -> code : arg~Bytes, term~Term, code~Io ExitCode
    do
        terminal.eprint_line ("parallel: the argument " ++ debug arg ++ " isn't UTF-8") term
        pure (Failure 2)

fn compare_files p1 r1 p2 r2 term -> code : p1~String, r1~Result IoError Bytes,
                                            p2~String, r2~Result IoError Bytes,
                                            term~Term, code~Io ExitCode
    match (r1, r2)
        (Ok x, Ok y) if x == y ->
            do
                terminal.print_line "same" term
                pure Success
        (Ok _, Ok _) ->
            do
                terminal.print_line "different" term
                pure (Failure 1)
        (Err e, _)   -> read_failed p1 e term
        (_, Err e)   -> read_failed p2 e term

fn read_failed path e term -> code : path~String, e~IoError, term~Term, code~Io ExitCode
    do
        terminal.eprint_line ("parallel: " ++ path ++ ": " ++ files.describe e) term
        pure (Failure 2)

check sort [3, 1, 2] == [1, 2, 3]
check sort [] == []
