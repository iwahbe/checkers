# main.ck — the solver package's command line.
#
# `main` (or `main -in`) reads a query on standard input and answers it as
# `z3 -in` would (`reply`). `main compare` compares our answers with Z3's
# on a corpus of queries (`compare`).
# `main parse` reads a query on standard input and writes it back.
# `main why` reads a query on standard input and writes our answer with
# its evidence's size or its reason: `valid: N steps, M learned, R rounds`
# (`M` clauses learned from conflicts in the last of `R` rounds of the
# search; `1 round` for one), or `unknown: REASON`.
# `main clauses` reads a query on standard input and writes, in DIMACS
# form, the clauses `solve` searches (`solve.clauses_of`), for checking the
# search against another SAT solver.
# `main reserved` lists the spellings Z3 gives a meaning of its own, which
# no query may introduce (`reserved`; smt/reserved.txt).
# `main roundtrip DIR…` reads each query (`*.smt2`) in each DIR, writes it
# back, and checks that what it wrote is the same query: the same text but
# for spacing and spelling, and read again, the same `Query`. A query that can't be read gives
# `(error "line L column C: message")`, as Z3 reports one, and exit status 1.
# `main models [--terminating] [--z3 PROGRAM] DIR…` checks Z3's models in the corpus with
# `smt.model` (recorded, or asked of PROGRAM now), and
# `main model [--terminating] QUERY ANSWER` one query's assertions in one answer's model
# (`models.ck` says how).

module main

import std.system (System, ExitCode, Success, Failure)
import std.terminal (Term)
import std.terminal
import std.files
import std.io (Io)
import std.files (Fs, Entry)
import std.string
import std.bytes
import std.collection.list
import smtlib (Shape, Group)
import smtlib
import term
import models
import reply
import compare
import reserved
import solve
import solve (Valid, Invalid, Unknown, Quantified)

let USAGE = "usage: main [-in] < QUERY\n       main parse < QUERY\n       main clauses < QUERY\n       main why < QUERY\n       main roundtrip DIR...\n       main reserved\n       main compare [--z3 PROGRAM] [--baseline FILE] [--changed FILE] [--save FILE] DIR\n       main models [--terminating] [--z3 PROGRAM] DIR...\n       main model [--terminating] QUERY ANSWER"

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    match traverse text args
        Ok texts -> command texts sys
        Err b    ->
            do
                terminal.eprint_line ("main: the argument " ++ string.debug b ++ " isn't UTF-8") sys.term
                pure (Failure 2)

# An argument as text, or `Err b` if it, `b`, isn't UTF-8.
fn text b -> r : b~Bytes, r~Result Bytes String
    match string.from_utf8 b
        None   -> Err b
        Some s -> Ok s

fn command args sys -> code : args~List String, sys~System, code~Io ExitCode
    match args
        []                               -> answer_stdin sys.term
        ["-in"]                          -> answer_stdin sys.term
        ["parse"]                        -> parse_stdin sys.term
        ["clauses"]                      -> clauses_stdin sys.term
        ["why"]                          -> why_stdin sys.term
        "compare" :: rest                -> compare.run rest sys.term sys.fs sys.proc sys.clock
        "roundtrip" :: dirs              -> roundtrip dirs sys.term sys.fs
        ["reserved"]                     ->
            do
                terminal.write_bytes reserved.listing sys.term
                pure Success
        "models" :: dirs                 ->
            do
                ok <- models.run dirs sys.term sys.fs sys.proc
                pure (if ok then Success else Failure 1)
        ["model", q, a]                  -> model_one q a False sys.term sys.fs
        ["model", "--terminating", q, a] -> model_one q a True sys.term sys.fs
        _                                ->
            do
                terminal.eprint_line USAGE sys.term
                pure (Failure 2)

fn model_one query ans terminating io fs -> code : query~String, ans~String, terminating~Bool, io~Term, fs~Fs,
                                                   code~Io ExitCode
    do
        q <- files.read (string.bytes query) fs
        a <- files.read (string.bytes ans) fs
        match (q, a)
            (Ok src, Ok z3) ->
                do
                    terminal.write_bytes (models.one src z3 terminating) io
                    pure Success
            (Err e, _)      ->
                do
                    terminal.eprint_line ("error: " ++ query ++ ": " ++ files.describe e) io
                    pure (Failure 2)
            (_, Err e)      ->
                do
                    terminal.eprint_line ("error: " ++ ans ++ ": " ++ files.describe e) io
                    pure (Failure 2)

fn error_line src e -> r : src~Bytes, e~smtlib.Error src, r~Bytes
    b"(error \"" ++ smtlib.describe src e ++ b"\")\n"

# Standard input's bytes, or, having said why it can't be read, none.
fn stdin io -> r : io~Term, r~Io (Option Bytes)
    do
        read <- terminal.read_all io
        match read
            Ok src -> pure (Some src)
            Err e  ->
                do
                    terminal.eprint_line ("error: standard input: " ++ files.describe e) io
                    pure None

fn parse_stdin io -> code : io~Term, code~Io ExitCode
    do
        input <- stdin io
        match input
            None     -> pure (Failure 2)
            Some src ->
                match smtlib.parse src
                    Ok q  ->
                        do
                            terminal.write_bytes (smtlib.render q) io
                            pure Success
                    Err e ->
                        do
                            terminal.write_bytes (error_line src e) io
                            pure (Failure 1)

# Our answer to the query on standard input, as Z3 writes its own; exit
# status 1 if the output ends with an error, as Z3's does.
fn answer_stdin io -> code : io~Term, code~Io ExitCode
    do
        input <- stdin io
        match input
            None     -> pure (Failure 2)
            Some src ->
                match smtlib.parse src
                    Ok q  ->
                        let a = reply.answer q
                        do
                            terminal.write_bytes (reply.write src q a) io
                            pure (if reply.has_error q a then Failure 1 else Success)
                    Err e ->
                        do
                            terminal.write_bytes (error_line src e) io
                            pure (Failure 1)

# Our answer to the query on standard input, with the size of its
# refutation or why we gave up. Exit status 1 if it doesn't read.
fn why_stdin io -> code : io~Term, code~Io ExitCode
    do
        input <- stdin io
        match input
            None     -> pure (Failure 2)
            Some src ->
                match smtlib.parse src
                    Ok q  ->
                        let out = solve.solve (solve.prepare q.context) q.goal reply.LIMITS
                        do
                            terminal.write_bytes (why out.answer out.learned out.rounds) io
                            pure Success
                    Err e ->
                        do
                            terminal.write_bytes (error_line src e) io
                            pure (Failure 1)

fn why a learned rounds -> r : a~solve.Answer c goal, learned~Nat, rounds~Nat, r~Bytes
    match a
        Valid refutation ->
            let steps = smtlib.numeral (len refutation.steps)
            b"valid: " ++ steps ++ b" steps, " ++ smtlib.numeral learned ++ b" learned, " ++ smtlib.numeral rounds ++ (if rounds == 1 then b" round\n" else b" rounds\n")
        Invalid _        -> b"invalid\n"
        Unknown g _      -> b"unknown: " ++ reply.reason g ++ b"\n"

# The clauses `solve` searches for the query on standard input, in DIMACS
# form: atom `v` is variable `v + 1`. Exit status 1 if the query doesn't
# read or the clauses take more work than `solve` may do.
fn clauses_stdin io -> code : io~Term, code~Io ExitCode
    do
        input <- stdin io
        match input
            None     -> pure (Failure 2)
            Some src ->
                match smtlib.parse src
                    Ok q  ->
                        match solve.clauses_of (solve.prepare q.context) q.goal reply.LIMITS
                            Ok cs          ->
                                do
                                    terminal.write_bytes (dimacs cs) io
                                    pure Success
                            Err Quantified ->
                                do
                                    terminal.eprint_line "error: the query has a `forall` inside a formula, so `solve` searches no clauses for it" io
                                    pure (Failure 1)
                            Err _          ->
                                do
                                    terminal.eprint_line "error: out of work making the clauses" io
                                    pure (Failure 1)
                    Err e ->
                        do
                            terminal.write_bytes (error_line src e) io
                            pure (Failure 1)

fn dimacs cs -> r : cs~solve.Clauses, r~Bytes
    let header = b"p cnf " ++ smtlib.numeral cs.atoms ++ b" " ++ smtlib.numeral (len cs.clauses) ++ b"\n"
    header ++ bytes.concat (list.map dimacs_clause cs.clauses)

fn dimacs_clause cl -> r : cl~List Nat, r~Bytes
    bytes.concat (list.map (\l -> (if l % 2 == 0 then b"" else b"-") ++ smtlib.numeral (l / 2 + 1) ++ b" ") cl) ++ b"0\n"

# How many queries were read, and how many came back the same.
record Tally
    read~Nat
    same~Nat

fn roundtrip dirs io fs -> code : dirs~List String, io~Term, fs~Fs, code~Io ExitCode
    do
        counted <- in_dirs dirs io fs (Tally 0 0)
        match counted
            None   -> pure (Failure 2)
            Some t ->
                let summary = string.concat [string.display t.read [], " queries read, ", string.display t.same [], " round-trip, ",
                                             string.display (t.read - t.same) [], " don't"]
                do
                    terminal.print_line summary io
                    pure (if t.same == t.read then Success else Failure 1)

# The queries of each of `dirs`, counted onto `t`; none if one can't be listed.
fn in_dirs dirs io fs t -> r : dirs~List String, io~Term, fs~Fs, t~Tally, t.same <= t.read,
                               r~Io (Option (u~Tally, u.same <= u.read))
    match dirs
        []          -> pure (Some t)
        dir :: rest ->
            do
                listed <- files.list (string.bytes dir) fs
                match listed
                    Err e ->
                        do
                            terminal.eprint_line ("error: " ++ dir ++ ": " ++ files.describe e) io
                            pure None
                    Ok es ->
                        do
                            u <- each dir es io fs t
                            in_dirs rest io fs u

# Whether `name` is a query's file.
fn is_query name -> r : name~Bytes, r~Bool
    len name > 5 and bytes.matches_at name (len name - 5) b".smt2"

fn each dir es io fs t -> r : dir~String, es~List Entry, io~Term, fs~Fs, t~Tally, t.same <= t.read,
                              r~Io (u~Tally, u.same <= u.read)
    match es
        []        -> pure t
        e :: rest ->
            if e.dir or not (is_query e.name)
                each dir rest io fs t
            else
                let path = string.bytes dir ++ b"/" ++ e.name
                do
                    ok <- one path io fs
                    each dir rest io fs (Tally (t.read + 1) (if ok then t.same + 1 else t.same))

# Whether the query at `path` reads, and writing it gives it back; if not,
# say why.
fn one path io fs -> ok : path~Bytes, io~Term, fs~Fs, ok~Io Bool
    do
        read <- files.read path fs
        match read
            Err e  -> report path (string.bytes (files.describe e)) io
            Ok src ->
                match smtlib.parse src
                    Err e -> report path (smtlib.describe src e) io
                    Ok q  ->
                        let out = smtlib.render q
                        match (smtlib.read src, smtlib.read out)
                            (Ok a, Ok b) ->
                                let sig = term.signature q.context
                                match first_difference sig (smtlib.shapes a) (smtlib.shapes b) 1
                                    None           ->
                                        # What was written must read back as the same query.
                                        match smtlib.parse out
                                            Err e -> report path (b"what was written doesn't read: " ++ smtlib.describe out e) io
                                            Ok q2 ->
                                                if same_query q q2
                                                    pure True
                                                else
                                                    report path b"what was written reads as a different query" io
                                    Some (n, x, y) ->
                                        let what = b"command " ++ smtlib.numeral n ++ b" differs\n  read:    " ++ shown x
                                                   ++ b"\n  written: " ++ shown y
                                        report path what io
                            (_, Err e)   -> report path (b"what was written doesn't read: " ++ smtlib.describe out e) io
                            (Err e, _)   -> report path (smtlib.describe src e) io

# Whether two queries are the same: options, logic, commands, goal and its
# place, and what follows `(check-sat)`.
fn same_query q r -> b : q~smtlib.Query, r~smtlib.Query, b~Bool
    q.options == r.options and q.logic == r.logic and term.commands q.context == term.commands r.context
        and q.goal == r.goal and q.goal_at == r.goal_at and q.core == r.core and q.values == r.values

fn shown s -> r : s~Option Shape, r~Bytes
    match s
        Some x -> smtlib.shape_text x
        None   -> b"(nothing)"

# The first command, counting from `n`, where `xs` and `ys` differ.
fn first_difference sig xs ys n -> r : sig~term.Sig, xs~List Shape, ys~List Shape, n~Nat,
                                       r~Option (Nat, Option Shape, Option Shape)
    match (xs, ys)
        ([], [])           -> None
        (x :: xr, y :: yr) -> if smtlib.same sig x y then first_difference sig xr yr (n + 1) else Some (n, Some x, Some y)
        (x :: _, [])       -> Some (n, Some x, None)
        ([], y :: _)       -> Some (n, None, Some y)

fn report path what io -> ok : path~Bytes, what~Bytes, io~Term, ok~Io Bool
    do
        terminal.write_bytes (path ++ b": " ++ what ++ b"\n") io
        pure False
