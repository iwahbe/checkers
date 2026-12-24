# testing.ck — running a package's `test`s (SPEC §17). `ckc build --tests`
# makes a program of a module's tests whose `main` is `run`: it makes each
# test's inputs from their types, with the generators below, runs the test
# on them, and when one fails, shrinks the input. `checkers test` runs that
# program, one test to a process.
module std.testing

import std.core (Bool, True, False, Char, Int, Nat, Option, Some, None, Result, U64, Unit)
import std.collection.list (List)
import std.collection.array (Bytes)
import std.string (String)
import std.monad (pure)
import std.system (System, ExitCode, Success, Failure, Env, Clock, Proc, Net)
import std.terminal (Term)
import std.files (Fs)
import std.cown (Sched)
import std.io (Io)
import std.terminal
import std.files
import std.string (debug)
import std.string
import std.bytes
import std.seq (len)
import std.collection.list
import std.collection.array (Array)
import std.collection.array

# ── Choices ──────────────────────────────────────────────────────────────────

# Where a test's choices come from: random from a seed, or the choices of a
# case made before, to run it again or to shrink it. Every value a test is
# given is made from its choices, each a number, below a bound its maker
# gives where there is one: a smaller choice makes a simpler value. Past the
# end of a case's choices, each is 0.
export enum Choices
    Random seed : seed~Int
    Replay tape : tape~Array Nat

# What a case is made from: its size, which says how large its numbers are
# (`scale`), and its choices.
export record Source
    scale~Nat
    choices~Choices

# The choice at `pos`, random: the same for the same seed and position.
fn random seed pos -> r : seed~Int, pos~Nat, r~U64
    __builtin

# What has been made of a case so far: how many numbers its source has given;
# its choices, the last first; and how many parts: elements of lists and arrays, characters of
# strings, and constructors that have fields.
export record Draws
    pos~Nat
    taken~List Nat
    used~Nat

# A choice below `n`, and the choices with it.
export fn draw n src d -> r : n~Nat, n > 0, src~Source, d~Draws, r~(Nat, Draws)
    let Draws { pos, taken, used } = d
    let raw = match src.choices
        Random seed -> random seed pos
        Replay tape -> replayed tape pos
    let c = raw % n
    (c, Draws (pos + 1) (c :: taken) used)

# The choice at `pos` of a case made before.
fn replayed tape pos -> r : tape~Array Nat, pos~Nat, r~Nat
    if pos < len tape then tape[pos] else 0

# The choices made, in order, without the zeros at the end, which a case
# replayed makes past the end of its choices: each no larger than the
# choice it was made from.
partial fn tape_of d -> r : d~Draws, r~Array Nat
    array.from (list.reverse (drop_zeros d.taken))

partial fn drop_zeros ns -> r : ns~List Nat, r~List Nat
    match ns
        0 :: rest -> drop_zeros rest
        _         -> ns

# ── Generators ───────────────────────────────────────────────────────────────

# A generator of values of type `a` is a function of the size (how many parts
# a value may have), the source, and what was made before: the value and what
# is made with it, or `None` when the value doesn't meet its type's
# predicates. What holds several values shares its size among them, so the
# size bounds how many parts a value has, however its types are nested. A
# type's smallest value may have more parts than the size: then it is what is
# made; or, where how many those are can't be known before making it, `None`.

# How values of a type are made: how many parts the smallest has, and a
# generator.
export record Maker a
    least~Nat
    gen~(Nat -> Source -> Draws -> Option (a, Draws))

# How many parts the smallest value `m` makes has.
export fn least_of m -> n : m~Maker a, n~Nat
    m.least

# The generator of `m`.
export partial fn made_with m size src d -> r : m~Maker a, size~Nat, src~Source, d~Draws, r~Option (a, Draws)
    m.gen size src d

# The sum of `ns`: how many parts the smallest values of several fields have.
export fn sum ns -> n : ns~List Nat, n~Nat
    match ns
        []        -> 0
        m :: rest -> m + sum rest

# The largest of `ns`.
export fn largest ns -> n : ns~List Nat, n~Nat
    match ns
        []        -> 0
        m :: rest ->
            let most = largest rest
            if m < most then most else m

# `x`, from no choice: generators' `pure`.
export partial fn just x size src d -> r : x~a, size~Nat, src~Source, d~Draws, r~Option (a, Draws)
    Some (x, d)

# The value `g` makes, a test's input, given to `k`, which makes the generator
# of the inputs after it: each is of the whole size.
export partial fn input g k size src d -> r : g~(Nat -> Source -> Draws -> Option (a, Draws)),
                                              k~(a -> Nat -> Source -> Draws -> Option (b, Draws)),
                                              size~Nat, src~Source, d~Draws, r~Option (b, Draws)
    match g size src d
        None        -> None
        Some (x, e) -> k x size src e

# The value `g` makes, a field, given to `k`, which makes the generator of what
# follows and needs `later` parts at least: `g` is given the rest.
export partial fn bind later g k size src d -> r : later~Nat, g~(Nat -> Source -> Draws -> Option (a, Draws)),
                                                   k~(a -> Nat -> Source -> Draws -> Option (b, Draws)),
                                                   size~Nat, src~Source, d~Draws, r~Option (b, Draws)
    match g (less size later) src d
        None        -> None
        Some (x, e) -> k x (unused size d e) src e

# `x` if `ok`; else no value.
export partial fn guard ok x size src d -> r : ok~Bool, x~a, size~Nat, src~Source, d~Draws, r~Option (a, Draws)
    if ok then Some (x, d) else None

# The values of `g` that meet `p`.
export partial fn such_that p g size src d -> r : p~(a -> Bool), g~(Nat -> Source -> Draws -> Option (a, Draws)),
                                                  size~Nat, src~Source, d~Draws, r~Option (a, Draws)
    match g size src d
        None        -> None
        Some (x, e) -> if p x then Some (x, e) else None

# As `bind`, for a field with others after it that may have more parts than
# they need too: `g`, which needs `least` parts, is given any number from
# those to all but what `k` needs.
export partial fn share least later g k size src d -> r : least~Nat, later~Nat,
                                                          g~(Nat -> Source -> Draws -> Option (a, Draws)),
                                                          k~(a -> Nat -> Source -> Draws -> Option (b, Draws)),
                                                          size~Nat, src~Source, d~Draws, r~Option (b, Draws)
    let more = less size (later + least)
    let (part, e) = if more == 0 then (0, d) else draw (more + 1) src d
    match g (least + part) src e
        None        -> None
        Some (x, f) -> k x (unused size e f) src f

# `a - b`, or 0.
fn less a b -> n : a~Nat, b~Nat, n~Nat, n <= a
    if a <= b then 0 else a - b

# What is left of `size` after what was made between `before` and `after`.
fn unused size before after -> n : size~Nat, before~Draws, after~Draws, n~Nat, n <= size
    if after.used <= before.used
        size
    else if after.used - before.used >= size
        0
    else
        size - (after.used - before.used)

# `d` with one more part.
fn one_part d -> r : d~Draws, r~Draws
    Draws d.pos d.taken (d.used + 1)

# `g`, which makes the fields of a constructor: the constructor is a part.
export partial fn part g size src d -> r : g~(Nat -> Source -> Draws -> Option (a, Draws)), size~Nat, src~Source,
                                           d~Draws, r~Option (a, Draws)
    g (less size 1) src (one_part d)

# `g`, of a type given by a function that may call itself before any part is
# made: each call takes one of the size, so that calls end.
export partial fn turn g size src d -> r : g~(Nat -> Source -> Draws -> Option (a, Draws)), size~Nat, src~Source,
                                           d~Draws, r~Option (a, Draws)
    if size == 0 then None else g (size - 1) src d

# A value by one of `makers`, of those whose smallest value is within the
# size. Where none is: by the first, which makes the smallest value, if
# `known` (how many parts that has); else none.
export partial fn one_of known makers size src d -> r : known~Bool, makers~List (Maker a), size~Nat, src~Source,
                                                        d~Draws, r~Option (a, Draws)
    match within makers size
        []            ->
            match makers
                m :: _ if known -> m.gen size src d
                _ -> None
        first :: rest ->
            let (k, e) = draw (1 + len rest) src d
            match at (first :: rest) k
                Some m -> m.gen size src e
                None   -> None

partial fn within makers size -> r : makers~List (Maker a), size~Nat, r~List (Maker a)
    match makers
        []        -> []
        m :: rest -> if m.least <= size then m :: within rest size else within rest size

# Element `k` of `xs`, if it has one.
partial fn at xs k -> r : xs~List a, k~Nat, r~Option a
    match xs
        []        -> None
        x :: rest -> if k == 0 then Some x else at rest (k - 1)

# Numbers worth trying at any size: around the limits of fixed-width numbers.
let EDGES = [0, 1, -1, 2, 127, 128, 255, 256, 65535, 65536, 2147483647, -2147483648, 4294967295, 4294967296,
             9223372036854775807, -9223372036854775808, 18446744073709551615, 18446744073709551616]

# An integer, between `lo` and `hi` where they are given. Its choices say
# which it is, not how it was made: whether it is below the simplest one,
# where there are some on both sides, and how far from it. So one made at
# random in any way shrinks toward the simplest as any other does.
export partial fn int lo hi size src d -> r : lo~Option Int, hi~Option Int, size~Nat, src~Source, d~Draws,
                                              r~Option (Int, Draws)
    let zero = simplest lo hi
    let below = apart_from zero lo
    let above = apart_from zero hi
    let both = below != Some 0 and above != Some 0
    if none_between lo hi
        None
    else
        match src.choices
            Random seed ->
                let v = random_int lo hi src.scale seed d.pos
                let e = Draws (d.pos + 3) d.taken d.used
                let f = if both then chosen (if v < zero then 1 else 0) e else e
                Some (v, chosen (apart v zero) f)
            Replay tape ->
                let (side, e) = if both then draw 2 src d else (if above == Some 0 then 1 else 0, d)
                let (far, f) = match if side == 1 then below else above
                    Some most -> draw (most + 1) src e
                    None      -> (replayed tape e.pos, chosen (replayed tape e.pos) (Draws (e.pos + 1) e.taken e.used))
                Some (if side == 1 then zero - far else zero + far, f)

# `d` with the choice `c` too.
fn chosen c d -> r : c~Nat, d~Draws, r~Draws
    Draws d.pos (c :: d.taken) d.used

# Whether no integer is between `lo` and `hi`.
fn none_between lo hi -> r : lo~Option Int, hi~Option Int, r~Bool
    match (lo, hi)
        (Some l, Some h) -> h < l
        _                -> False

# The simplest integer between `lo` and `hi`: 0, or the bound nearest it.
fn simplest lo hi -> r : lo~Option Int, hi~Option Int, r~Int
    match (lo, hi)
        (Some l, _) if l > 0 -> l
        (_, Some h) if h < 0 -> h
        _ -> 0

# An integer between `lo` and `hi`, from the numbers random at `pos` and the
# two places after it: mostly small (no further from 0 than one more than
# the case's size, wherever in the input it is), sometimes any 64-bit number,
# sometimes a limit of fixed-width numbers.
partial fn random_int lo hi scale seed pos -> v : lo~Option Int, hi~Option Int, scale~Nat, seed~Int, pos~Nat, v~Int
    let kind = random seed pos % 8
    let negative = random seed (pos + 1) % 2 == 1
    let n = random seed (pos + 2)
    let v = if kind < 6 then signed negative (n % (scale + 2)) else if kind == 6 then signed negative n else edge (n % len EDGES)
    match (lo, hi)
        (None, None)     -> v
        (Some l, None)   -> if v >= l then v else l + (l - v) % (scale + 1)
        (None, Some h)   -> if v <= h then v else h - (v - h) % (scale + 1)
        (Some l, Some h) -> if l <= v and v <= h then v else l + apart v 0 % (apart h l + 1)

fn signed negative n -> r : negative~Bool, n~Nat, r~Int
    if negative then 0 - n else n

partial fn edge k -> r : k~Nat, r~Int
    match at EDGES k
        Some x -> x
        None   -> 0

# How far `bound` is from `a`, if there is one.
fn apart_from a bound -> r : a~Int, bound~Option Int, r~Option Nat
    match bound
        Some b -> Some (apart a b)
        None   -> None

# How far apart `a` and `b` are.
fn apart a b -> n : a~Int, b~Int, n~Nat
    if a < b then b - a else a - b

# A Unicode scalar value: mostly a lower-case letter, sometimes any printable
# ASCII character, sometimes any.
export partial fn char size src d -> r : size~Nat, src~Source, d~Draws, r~Option (Char, Draws)
    let (kind, e) = draw 4 src d
    let (n, f) = if kind < 2
        let (c, f) = draw 26 src e
        ('a' + c, f)
    else if kind == 2
        let (c, f) = draw 95 src e
        (32 + c, f)
    else
        draw 0x110000 src e
    if n < 0xD800 or 0xE000 <= n and n < 0x110000 then Some (n, f) else None

# A list of values of `g`, which all have `least` parts.
export partial fn list least g size src d -> r : least~Nat, g~(Nat -> Source -> Draws -> Option (a, Draws)), size~Nat,
                                                 src~Source, d~Draws, r~Option (List a, Draws)
    elements g least least size src d []

# A list of values of `g`, which have `least` parts or more: each is given as
# much of the size as a choice made for the whole list says, from the least
# (a long list of small elements) to all (a short list of large ones).
export partial fn list_sharing least g size src d -> r : least~Nat, g~(Nat -> Source -> Draws -> Option (a, Draws)),
                                                         size~Nat, src~Source, d~Draws, r~Option (List a, Draws)
    if size <= least
        Some ([], d)
    else
        let more = size - 1 - least
        let (k, e) = draw (halvings more + 1) src d
        elements g least (least + share_of k more) size src e []

# How many times `n` is halved until it is 0.
partial fn halvings n -> r : n~Nat, r~Nat
    if n == 0 then 0 else 1 + halvings (n / 2)

# The `k`th of 0, 1, 3, 7, ..., `most`, each about twice the one before.
partial fn share_of k most -> r : k~Nat, most~Nat, r~Nat
    if k == 0
        0
    else
        let half = share_of (k - 1) most
        if half * 2 + 1 < most then half * 2 + 1 else most

# Elements of `g`, each of size `each` or what is left, until a choice of 0
# (one in eight) or no more fit, an element being a part itself: a choice
# before each says whether there is one, so leaving out a choice and an
# element's shrinks a list.
partial fn elements g least each size src d acc -> r : g~(Nat -> Source -> Draws -> Option (a, Draws)), least~Nat,
                                                       each~Nat, size~Nat, src~Source, d~Draws, acc~List a,
                                                       r~Option (List a, Draws)
    if size <= least
        Some (list.reverse acc, d)
    else
        let (more, e) = draw 8 src d
        if more == 0
            Some (list.reverse acc, e)
        else
            let f = one_part e
            match g (if each < size then each else size - 1) src f
                None         -> None
                Some (x, f2) -> elements g least each (unused size e f2) src f2 (x :: acc)

# An array of the elements the list `g` makes.
export partial fn array g size src d -> r : g~(Nat -> Source -> Draws -> Option (List a, Draws)), size~Nat,
                                            src~Source, d~Draws, r~Option (Array a, Draws)
    match g size src d
        None         -> None
        Some (xs, e) -> Some (array.from xs, e)

# A string of the characters `char` makes.
export partial fn string size src d -> r : size~Nat, src~Source, d~Draws, r~Option (String, Draws)
    match list 0 char size src d
        None         -> None
        Some (cs, e) -> Some (string.from_chars cs, e)

# Whether `p` holds of every element of `xs`: the check of a test's result
# whose type refines its elements' (`List Nat`).
export partial fn all_list p xs -> r : p~(a -> Bool), xs~List a, r~Bool
    match xs
        []        -> True
        x :: rest -> p x and all_list p rest

# Whether `p` holds of every element of `xs`.
export partial fn all_array p xs -> r : p~(a -> Bool), xs~Array a, r~Bool
    all_list p (list.from xs)

# ── Tests ────────────────────────────────────────────────────────────────────

# What one case of a test came to.
export enum Verdict
    # Its inputs don't meet its preconditions: it isn't a case.
    Skip
    Pass
    Fail

# The capabilities a test may take (SPEC §17): the file system within a
# directory of its own, made for each case and removed after; the terminal,
# whose output the test's process keeps for `checkers test`; an environment
# with no variables; the clock, the scheduler, processes and the network as
# they are; and the whole `System`, as `main` gets it.
export record Caps
    term~Term
    fs~Fs
    env~Env
    clock~Clock
    sched~Sched
    proc~Proc
    net~Net
    system~System

# A case of a test, made from a source: its inputs shown, and the action that
# runs it on them, given its capabilities; and the choices it was made from.
export record Case
    shown~String
    run~(Caps -> Io Verdict)
    tape~Array Nat

# A test of the module, as `ckc build --tests` makes it: its name, what it
# depends on (`checkers test` runs it again when that changes), whether it
# has no inputs (it runs once), whether it takes `Fs` (each case then has a
# directory of its own), and its cases.
export record Test
    name~String
    key~String
    once~Bool
    files~Bool
    case~(Nat -> Choices -> Option Case)

# A test whose inputs, of type `a`, are made by `inputs`, shown by `show`
# and run by `run`.
export partial fn make name key once files inputs show run -> t : name~String, key~String, once~Bool, files~Bool,
                                                                  inputs~(Nat -> Source -> Draws -> Option (a, Draws)),
                                                                  show~(a -> String), run~(a -> Caps -> Io Verdict), t~Test
    Test name key once files (\size choices -> case_of inputs show run size choices)

partial fn case_of inputs show run size choices -> r : inputs~(Nat -> Source -> Draws -> Option (a, Draws)),
                                                       show~(a -> String), run~(a -> Caps -> Io Verdict), size~Nat,
                                                       choices~Choices, r~Option Case
    match inputs size (Source size choices) (Draws 0 [] 0)
        None        -> None
        Some (x, d) -> Some (Case (show x) (run x) (tape_of d))

# Whether a test's result met its postcondition.
export fn verdict ok -> r : ok~Bool, r~Io Verdict
    pure (if ok then Pass else Fail)

# A test's action, run, and its postcondition `ok` checked of what it gives.
export fn verdict_of act ok -> r : act~Io a, ok~(a -> Bool), r~Io Verdict
    do
        x <- act
        verdict (ok x)

# The case its preconditions don't hold for.
export fn skip -> r : r~Io Verdict
    pure Skip

# ── Running ──────────────────────────────────────────────────────────────────

# A program of tests, run by `checkers test` (SPEC §17). With the argument
# `--list` it writes the tests' names, one to a line; with `--key NAME`, what
# test `NAME` depends on; with `NAME SEED ITERATIONS TIMEOUT REPORT`, and
# perhaps `CHOICES`, it runs test `NAME`: SEED is a number, or `-` for one of
# its own; TIMEOUT, in milliseconds (0: none), ends the process with exit
# code 124 if the run takes longer. A run writes to the file REPORT its seed,
# `seed N`, before its timeout starts; then adds a line before each case's
# inputs are made, `making SIZE:CHOICES` (no CHOICES if they are random), and
# one before it runs, `case CHOICES\tINPUT`, so that if either ends the
# process, the parent knows which (the last such line); one after a case that
# failed, `failing CHOICES\tINPUT`, so that if the timeout ends the process
# while it shrinks a failure, the parent knows the smallest found (the last
# such line); then at the end
# `pass N` (N cases passed), or `fail CHOICES\tINPUT` with the failing case
# shrunk (after a line `kept` if it is the case given), `none`: no inputs
# met the preconditions, or `unmade`: no inputs could be made. CHOICES are a case's size and choices, as
# `5:1,0,3`; given (a failing case's, kept from an earlier run), that case
# runs first, and with ITERATIONS 0 it is the only one, not shrunk, so its
# output is the process's. Exit code 0: passed; 1: failed.
export partial fn run tests args sys -> code : tests~List Test, args~List Bytes, sys~System, code~Io ExitCode
    let System { term, fs, env = e, clock, sched, proc = p, net } = sys
    let caps = Caps term fs (empty_env e) clock sched p net sys
    match args
        [b"--list"]                                             ->
            do
                terminal.write (string.concat (list.map (\t -> t.name ++ "\n") tests)) term
                pure Success
        [b"--key", name]                                        ->
            match find tests name
                Some t ->
                    do
                        terminal.write (t.key ++ "\n") term
                        pure Success
                None   -> unknown name term
        name :: seed :: iterations :: timeout :: report :: rest ->
            match (find tests name, natural iterations, natural timeout, choices rest)
                (Some t, Some n, Some ms, Some first) ->
                    do
                        s <- if seed == b"-" then fresh_seed clock else pure (number_or seed)
                        _ <- files.write report (string.bytes ("seed " ++ debug s ++ "\n")) fs
                        _ <- if ms > 0 then deadline ms else pure ()
                        run_test t s n (Report report) first caps fs
                (None, _, _, _)                       -> unknown name term
                _                                     -> usage term
        _                                                       -> usage term

fn usage term -> code : term~Term, code~Io ExitCode
    do
        terminal.eprint_line "usage: PROGRAM --list | --key NAME | NAME SEED ITERATIONS TIMEOUT REPORT [CHOICES]" term
        pure (Failure 2)

fn unknown name term -> code : name~Bytes, term~Term, code~Io ExitCode
    do
        terminal.eprint_line ("no test " ++ debug name) term
        pure (Failure 2)

partial fn find tests name -> r : tests~List Test, name~Bytes, r~Option Test
    match tests
        []        -> None
        t :: rest -> if string.bytes t.name == name then Some t else find rest name

partial fn number_or b -> r : b~Bytes, r~Int
    match number b
        Some n -> n
        None   -> 0

# A decimal number, with a `-` before it if it is negative.
partial fn number b -> r : b~Bytes, r~Option Int
    if len b > 0 and b[0] == '-'
        match natural (bytes.slice b 1 (len b))
            Some n -> Some (0 - n)
            None   -> None
    else
        match natural b
            Some n -> Some n
            None   -> None

partial fn natural b -> r : b~Bytes, r~Option Nat
    if len b == 0 then None else digits b 0 0

partial fn digits b i acc -> r : b~Bytes, i~Nat, acc~Nat, r~Option Nat
    if i >= len b
        Some acc
    else if '0' <= b[i] and b[i] <= '9'
        digits b (i + 1) (acc * 10 + (b[i] - '0'))
    else
        None

# The case to run first, if any: its size and choices, `5:1,0,3`.
partial fn choices rest -> r : rest~List Bytes, r~Option (Option (Nat, Array Nat))
    match rest
        []  -> Some None
        [c] ->
            match colon c 0
                Some k ->
                    match (natural (bytes.slice c 0 k), numbers c (k + 1) 0 False [])
                        (Some size, Some ns) -> Some (Some (size, array.from ns))
                        _                    -> None
                None   -> None
        _   -> None

partial fn colon b i -> r : b~Bytes, i~Nat, r~Option (k~Nat, k < len b)
    if i >= len b then None else if b[i] == ':' then Some i else colon b (i + 1)

partial fn numbers b i acc any out -> r : b~Bytes, i~Nat, acc~Nat, any~Bool, out~List Nat, r~Option (List Nat)
    if i >= len b
        if any then Some (list.reverse (acc :: out)) else if len out == 0 then Some [] else None
    else if b[i] == ','
        if any then numbers b (i + 1) 0 False (acc :: out) else None
    else if '0' <= b[i] and b[i] <= '9'
        numbers b (i + 1) (acc * 10 + (b[i] - '0')) True out
    else
        None

# A case's size and choices, as `choices` reads them.
partial fn shown_choices size tape -> s : size~Nat, tape~Array Nat, s~String
    string.concat (debug size :: ":" :: commas (list.from tape))

partial fn commas ns -> r : ns~List Nat, r~List String
    match ns
        []        -> []
        [n]       -> [debug n]
        n :: rest -> debug n :: "," :: commas rest

# An environment with no variables: a test's.
fn empty_env e -> r : e~Env, r~Env
    __builtin

# A directory of its own for a case, made in the system's temporary directory.
fn temp_dir fs -> r : fs~Fs, r~Io (Result files.IoError Bytes)
    __builtin

# A seed for a run given none: from the time and the process.
fn fresh_seed c -> r : c~Clock, r~Io Nat
    __builtin

# The process ending after `ms` milliseconds, whatever is running then: a
# test's timeout. Its exit code is then 124.
fn deadline ms -> r : ms~Nat, r~Io ()
    __builtin

# The directory `path` removed, with everything in it.
fn remove_dir path fs -> r : path~Bytes, fs~Fs, r~Io (Result files.IoError ())
    __builtin

# Where a run's report goes.
record Report
    path~Bytes

# `line` added to the report. Each line is added whole, so a run its
# deadline ends leaves a report of whole lines.
fn note r line fs -> u : r~Report, line~String, fs~Fs, u~Io (Result files.IoError ())
    append_file r.path (string.bytes line) fs

# `contents` added to the end of the file `path`, in one write; the file is
# made if missing.
fn append_file path contents fs -> r : path~Bytes, contents~Bytes, fs~Fs, r~Io (Result files.IoError ())
    __builtin

# How a case came out: passed, skipped (its inputs didn't meet the test's
# preconditions), had no inputs (none could be made from its choices), or
# failed, with its choices and its inputs shown.
enum Outcome
    Passed
    Skipped
    NotMade
    Failed tape shown : tape~Array Nat, shown~String

partial fn run_test t seed iterations report first caps fs -> code : t~Test, seed~Int, iterations~Nat, report~Report,
                                                                     first~Option (Nat, Array Nat), caps~Caps, fs~Fs,
                                                                     code~Io ExitCode
    do
        replayed <- match first
            None              -> pure Skipped
            Some (size, tape) -> attempt t size (Replay tape) report caps fs
        match replayed
            Failed tape shown ->
                if iterations == 0
                    do
                        _ <- note report ("kept\nfail " ++ shown_choices (first_size first) tape ++ "\t" ++ shown ++ "\n") fs
                        pure (Failure 1)
                else
                    failed t (first_size first) tape shown "kept\n" report caps fs
            _                 -> cases t seed (if t.once then 1 else iterations) 0 0 False report caps fs

fn first_size first -> n : first~Option (Nat, Array Nat), n~Nat
    match first
        Some (size, _) -> size
        None           -> 0

# Case `i`, of which `passed` passed: each at a size of its own, from 0 up,
# and random choices from a seed of its own. Cases whose inputs don't meet
# the preconditions are tried ten times as often as cases are wanted, at
# most. `made`: whether any case so far had inputs.
partial fn cases t seed iterations i passed made report caps fs -> code : t~Test, seed~Int, iterations~Nat, i~Nat,
                                                                          passed~Nat, made~Bool, report~Report,
                                                                          caps~Caps, fs~Fs, code~Io ExitCode
    if passed >= iterations or i >= 10 * iterations
        do
            let line = if passed > 0 or iterations == 0
                "pass " ++ debug passed ++ "\n"
            else if made
                "none\n"
            else
                "unmade\n"
            _ <- note report line fs
            pure Success
    else
        do
            r <- attempt t i (Random (seed * 1000003 + i)) report caps fs
            match r
                Failed tape shown -> failed t i tape shown "" report caps fs
                Passed            -> cases t seed iterations (i + 1) (passed + 1) True report caps fs
                Skipped           -> cases t seed iterations (i + 1) passed True report caps fs
                NotMade           -> cases t seed iterations (i + 1) passed made report caps fs

# A case of the test at a size, from `choices`.
partial fn attempt t size choices report caps fs -> r : t~Test, size~Nat, choices~Choices, report~Report, caps~Caps,
                                                        fs~Fs, r~Io Outcome
    do
        _ <- note report ("making " ++ making size choices ++ "\n") fs
        match t.case size choices
            None   -> pure NotMade
            Some c ->
                do
                    _ <- note report ("case " ++ shown_choices size c.tape ++ "\t" ++ c.shown ++ "\n") fs
                    v <- if t.files then in_temp_dir c.run caps fs else c.run caps
                    match v
                        Fail ->
                            do
                                _ <- note report ("failing " ++ shown_choices size c.tape ++ "\t" ++ c.shown ++ "\n") fs
                                pure (Failed c.tape c.shown)
                        Pass -> pure Passed
                        Skip -> pure Skipped

# The size and the choices a case is to be made from, if they are known.
partial fn making size choices -> s : size~Nat, choices~Choices, s~String
    match choices
        Random _    -> debug size ++ ":"
        Replay tape -> shown_choices size tape

# `run` given capabilities whose file system is a new directory, removed after.
partial fn in_temp_dir run caps fs -> r : run~(Caps -> Io Verdict), caps~Caps, fs~Fs, r~Io Verdict
    do
        made <- temp_dir fs
        match made
            Err _   -> run caps
            Ok path ->
                do
                    v <- run (Caps caps.term (files.within path fs) caps.env caps.clock caps.sched caps.proc caps.net caps.system)
                    _ <- remove_dir path fs
                    pure v

# A failing case, shrunk, written to the report, after `before`.
partial fn failed t size tape shown before report caps fs -> code : t~Test, size~Nat, tape~Array Nat, shown~String,
                                                                    before~String, report~Report, caps~Caps, fs~Fs,
                                                                    code~Io ExitCode
    do
        _ <- note report before fs
        small <- shrink (Failing tape shown) (\smaller -> attempt t size (Replay smaller) report caps fs)
        _ <- note report ("fail " ++ shown_choices size small.tape ++ "\t" ++ small.shown ++ "\n") fs
        pure (Failure 1)

# A case that fails: its choices, and its inputs shown.
record Failing
    tape~Array Nat
    shown~String

# A failing case made smaller until nothing smaller that is tried fails:
# pieces of its choices left out, then each choice made as small as it can
# be. A case's choices as it uses them are no larger than those it was made
# from, so each step makes them fewer, or an earlier one smaller, and
# shrinking ends.
partial fn shrink best try -> r : best~Failing, try~(Array Nat -> Io Outcome), r~Io Failing
    do
        shorter <- without_pieces best 8 0 try
        smaller <- lowered shorter 0 try
        if smaller.tape == best.tape then pure smaller else shrink smaller try

# `best` without each piece of its choices it fails without, from the place
# `i` on for pieces `k` long, then for shorter ones.
partial fn without_pieces best k i try -> r : best~Failing, k~Nat, i~Nat, try~(Array Nat -> Io Outcome), r~Io Failing
    if k == 0
        pure best
    else if i + k > len best.tape
        without_pieces best (k - 1) 0 try
    else
        do
            r <- try (array.concat [array.slice best.tape 0 i, array.slice best.tape (i + k) (len best.tape)])
            match r
                Failed tape shown -> without_pieces (Failing tape shown) k i try
                _                 -> without_pieces best k (i + 1) try

# `best` with each choice from the place `i` on made as small as `nearer`
# finds.
partial fn lowered best i try -> r : best~Failing, i~Nat, try~(Array Nat -> Io Outcome), r~Io Failing
    if i >= len best.tape
        pure best
    else
        do
            next <- nearer best i best.tape[i] try
            lowered next (i + 1) try

# `best` with the choice at `i` made smaller by `step`, or made 0 if it is
# less: where that fails, again by twice the step; where not, by half of it,
# until that is 0. So a step that was too small grows, and where every larger
# choice than a failing one fails too, this finds the smallest that does, in
# a few tries for each of its binary digits.
partial fn nearer best i step try -> r : best~Failing, i~Nat, step~Nat, try~(Array Nat -> Io Outcome), r~Io Failing
    let now = replayed best.tape i
    if i >= len best.tape or now == 0 or step == 0
        pure best
    else
        do
            r <- try (array.set best.tape i (less now step))
            match r
                Failed tape shown -> nearer (Failing tape shown) i (step * 2) try
                _                 -> nearer best i (step / 2) try
