# lia.ck — finding a refutation of integer comparisons (S6d, #798):
# Fourier–Motzkin elimination over the constraints the comparisons state
# (`cert.constraints`), each row carrying the coefficients that make it from
# those constraints.
#
# The search, not the checker: a conflict it finds leaves as the
# literals and coefficients of a `Linear` step, and `Conflict` carries
# `cert.farkas`'s acceptance of them. Nothing here is trusted beyond that.
#
# **Elimination.** Each round picks a term (the one whose elimination makes
# the fewest rows), keeps the rows without it, and adds each row where its
# coefficient is positive, times the other's negative coefficient's size,
# to each row where it is negative, times the first's: the term cancels.
# Every new row is divided by the greatest common divisor of its numbers,
# and of the input rows, and of each round's new rows, one direction keeps
# only its tightest (`distinct`).
# A row with no terms and a negative bound is a conflict, and every one a
# pass finds is handed on (`Conflict`); one with a bound that isn't
# negative says nothing and is dropped. When no row has a term
# left, the constraints have a rational solution (`Feasible`): no integer
# reasoning is done beyond `<` becoming `<= -1`.
#
# **Work**, each charged before it is done, but for the walk that finds the
# charge; what would pass the work left ends the search (`NoWork`, nothing
# left). A charge is found by walking what it pays for (a row's numbers, a
# term's arithmetic), which is no longer than the charge (a numeral's words
# are charged what an operation on it costs, which counting them does not
# pass); so a check that fails has done at most that walk unpaid. The
# charges are bounds up to a constant factor, not counts of machine steps.
# Numbers cost as `term.number_cost` says (`Int` is unbounded): a row's
# numbers are weighed by it (`weight`), and a term's arithmetic by the
# longest coefficient it can make (`walk`). Making the rows: per literal a
# unit, its terms times their count's bits (sorting them, a merge sort) and
# twice its numbers' costs; `refute` first makes the constraints (a unit per literal and
# `made`) and numbers their terms (each compared with each numbered, at its
# size). Each round: a unit and
# the rows' weight (finding a conflict), a unit per term numbered, and twice
# the weight of the rows with terms (counting each term's signs, choosing
# one, and sorting the rows by its coefficient); and what combining the rows
# with the term positive with those where it is negative costs (`making`),
# and telling the new rows apart (`distinct`). Each conflict found:
# picking its literals, and `cert.farkas`'s check of it (`farkas_cost`).

module lia

import std.collection.array
import std.collection.list
import term (Term, App, Prim, Num, Le, Lt, Ge, Gt, Add, Sub, Mul, Neg)
import term
import cert (Lit, Constraint)
import cert

# Literals that can't all be true, and how: `cert.farkas` accepts their constraints
# multiplied by `ks`.
export record Combination
    lits~List Lit
    ks~List Nat, cert.farkas lits ks

# What the search found.
export enum Found
    # Every conflict of the pass that found one (#998): each row without
    # terms and with a negative bound there, in the order of the rows, as
    # the literals it combines; `first` is the first of them, `more` the
    # others. Each is charged as the first is (picking its literals and
    # `cert.farkas`'s check); work running out among `more` keeps those
    # found so far.
    Conflict first more : first~Combination, more~List Combination
    # No combination gives `0 <= c` with `c < 0`: the constraints have a
    # rational solution.
    Feasible
    # The work ran out.
    NoWork
    # A combination was found that `cert.farkas` refuses: a bug here, never
    # an answer.
    Refused

export record Searched
    found~Found
    left~Nat

# A row: the sum of `k * x_i` for each `(i, k)` of `terms`, `x_i` the
# `i`th term of the search (`Names`), in increasing order of `i`, each
# once and no `k` 0, is at most `bound`; it is the input constraints
# multiplied by `how` and added: `(i, k)` is `k` times the `i`th, in
# increasing order of `i`, each `k` above 0 (the others are 0).
record Row
    terms~List (Nat, Int)
    bound~Int
    how~List (Nat, Nat)

# A literal with its constraint (`cert.constraints`), its terms numbered:
# `k * x_i` for each `(i, k)` of `terms` (a number may occur more than
# once), at most `bound`, `x_i` the `i`th term of the search. The numbers
# only tell terms apart: a conflict is checked on the literals themselves
# (`cert.farkas`).
export record Numbered
    lit~Lit
    terms~List (Nat, Int)
    bound~Int

# The terms of the constraints, numbered in the order met: the `i`th is
# `names[count - 1 - i]`.
record Names
    names~List Term
    count~Nat

# A conflict among the literals `ls` (those with constraints), or why there
# is none, within `work`: their constraints made (a unit per literal and
# `made`) and their terms numbered (each term
# compared with each numbered, at its size), then `refute_numbered`.
export fn refute ls work -> r : ls~List Lit, work~Nat, r~Searched, r.left <= work
    let cost = reading ls
    if cost > work
        Searched NoWork 0
    else
        let m = numbered_all ls (Names [] 0) [] (work - cost)
        if m.done then refute_numbered m.numbered m.names.count m.left else Searched NoWork 0

# A conflict among `ns`, or why there is none, within `work`. Every term
# of `ns` must be numbered below `n`: that is stated only here, not as a
# refinement, and a caller that breaks it may get a false `Feasible`.
# `smt.solve` numbers them so (`renumbered`).
export fn refute_numbered ns n work -> r : ns~List Numbered, n~Nat, work~Nat, r~Searched, r.left <= work
    let cost = rows_cost ns
    if cost > work
        Searched NoWork 0
    else
        let first = distinct (rows_of ns 0 []) (work - cost)
        if first.done then eliminate (list.map (\x -> x.lit) ns) n first.rows first.left else Searched NoWork 0

# What reading `ls` costs: a unit for each literal, and making its
# constraint (`made`).
fn reading ls -> r : ls~List Lit, r~Nat
    match ls
        []        -> 0
        l :: rest -> 1 + made l.atom + reading rest

# What `cert.sum_of` and `cert.constraints` do with a term, counted
# (`shape`): the nodes they visit (each other term than `+`, `-`, `*`, a
# negation or a numeral is one, an opaque term, not looked into); those
# not inside a term of the sum (`loose`: a product of two sums is a term,
# kept whole, whose nodes are visited but counted as one here); the
# terms of the sum they make; the terms they append or scale on the way
# (`xs ++ ys` at each `+` walks `xs`, `-` and a negation also scale, a
# product by a constant scales); `b` such that every coefficient and
# constant of the sum is at most `2^b` in size; and `top`, the same for
# every number they meet on the way. Each of these steps is an operation
# on numbers at most `2^top` in size, costing `term.words_cost` of their
# words (`cost`).
record Walked
    nodes~Nat
    loose~Nat
    terms~Nat
    appended~Nat
    bits~Nat
    top~Nat

fn larger a b -> r : a~Nat, b~Nat, r~Nat
    if a > b then a else b

# What an operation costs on the numbers a walk meets.
fn cost w -> r : w~Walked, r~Nat
    term.words_cost (term.bits_words w.top)

# A numeral is its bits (`term.numeral_bits`; counting them costs no more
# than an operation on it), an opaque term's coefficient is 1 (`2^0`), a
# sum is at most twice its larger side (a bit more, which the bound's
# constant factor covers), and `|a b| <= 2^(p + q)` when `|a| <= 2^p` and
# `|b| <= 2^q`.
fn shape t -> r : t~Term, r~Walked
    match t
        App (Prim Add) [a, b] -> joined (shape a) (shape b) False
        App (Prim Add) args if len args >= 3 -> sums_shape args
        App (Prim Sub) [a, b] -> joined (shape a) (shape b) True
        App (Prim Neg) [a]    ->
            let x = shape a
            Walked (1 + x.nodes) (1 + x.loose) x.terms (x.appended + x.terms) x.bits x.top
        App (Prim Mul) [a, b] ->
            let x = shape a
            let y = shape b
            let top = larger (larger x.top y.top) (x.bits + y.bits)
            if x.terms == 0
                Walked (1 + x.nodes + y.nodes) (1 + x.loose + y.loose) y.terms (x.appended + y.appended + y.terms) (x.bits + y.bits) top
            else if y.terms == 0
                Walked (1 + x.nodes + y.nodes) (1 + x.loose + y.loose) x.terms (x.appended + y.appended + x.terms) (x.bits + y.bits) top
            else
                # A term kept whole, as one that isn't arithmetic is: its
                # nodes are walked, and it is compared at its size.
                Walked (1 + x.nodes + y.nodes) 1 1 (x.appended + y.appended) 0 (larger x.top y.top)
        App (Num k) []        ->
            let b = term.numeral_bits k
            Walked 1 1 0 0 b b
        _                     -> Walked 1 1 1 0 0 0

# A `+` of more than two arguments, as `cert.sums_of` walks it: a node,
# then each argument's sum appended to the rest's (`xs ++ ys` walks `xs`,
# each argument's terms once), the last to `[]`.
fn sums_shape ts -> r : ts~List Term, r~Walked
    match ts
        []        -> Walked 1 1 0 0 0 0
        t :: rest ->
            let x = shape t
            let y = sums_shape rest
            let bits = larger x.bits y.bits
            let top = larger x.top y.top
            Walked (x.nodes + y.nodes) (x.loose + y.loose) (x.terms + y.terms) (x.appended + y.appended + x.terms) bits top

# Two sides added (`xs ++ ys`), or subtracted or compared (`xs ++ scale
# (-1) ys`).
fn joined x y minus -> r : x~Walked, y~Walked, minus~Bool, r~Walked
    let more = x.terms + (if minus then y.terms else 0)
    let appended = x.appended + y.appended + more
    Walked (1 + x.nodes + y.nodes) (1 + x.loose + y.loose) (x.terms + y.terms) appended (larger x.bits y.bits) (larger x.top y.top)

# A comparison's constraint (`cert.at_most` of its sides), the comparison a
# node; none for another term.
fn compared t -> r : t~Term, r~Walked
    match t
        App (Prim Le) [a, b] -> joined (shape a) (shape b) True
        App (Prim Lt) [a, b] -> joined (shape a) (shape b) True
        App (Prim Ge) [a, b] -> joined (shape a) (shape b) True
        App (Prim Gt) [a, b] -> joined (shape a) (shape b) True
        _                    -> Walked 0 0 0 0 0 0

# What walking `t` costs, as `cert.constraints` does: its nodes, each an
# operation on its numbers (`cost`). 1 for a term that isn't a comparison.
export fn walk t -> r : t~Term, r~Nat
    let w = compared t
    larger 1 w.nodes * cost w

# What making `t`'s constraint costs (`cert.constraints`): the walk, and
# each term appended or scaled.
export fn made t -> r : t~Term, r~Nat
    let w = compared t
    larger 1 (w.nodes + w.appended) * cost w

# `made` for a sum `t` (`cert.sum_of t`), and its terms.
export fn made_sum t -> r : t~Term, r~Nat
    let w = shape t
    (w.nodes + w.appended) * cost w

export fn terms_sum t -> r : t~Term, r~Nat
    (shape t).terms

# The literals with one constraint each, in order, numbered, and the
# work left after numbering them (`done` if it sufficed).
record Numbering
    names~Names
    numbered~List Numbered
    left~Nat
    done~Bool

fn numbered_all ls names acc left -> r : ls~List Lit, names~Names, acc~List Numbered, left~Nat, r~Numbering,
                                         r.left <= left
    match ls
        []        -> Numbering names (list.reverse acc) left True
        l :: rest ->
            match cert.constraints l
                Some [k] ->
                    let cost = numbering (names.count + len k.terms + 1) k.terms
                    if cost > left
                        Numbering names [] 0 False
                    else
                        let (more, ts) = numbered k.terms names []
                        numbered_all rest more (Numbered l ts k.bound :: acc) (left - cost)
                _        -> numbered_all rest names acc left

# What numbering `ts` costs, with fewer than `m` terms numbered: each term
# compared with each numbered, at its size.
fn numbering m ts -> r : m~Nat, ts~List (Term, Int), r~Nat
    match ts
        []             -> 0
        (t, _) :: rest -> m * (1 + term.size t) + numbering m rest

fn numbered ts names acc -> r : ts~List (Term, Int), names~Names, acc~List (Nat, Int), r~(Names, List (Nat, Int))
    match ts
        []             -> (names, acc)
        (t, k) :: rest ->
            match index_of names.names t names.count
                Some i -> numbered rest names ((i, k) :: acc)
                None   -> numbered rest (Names (t :: names.names) (names.count + 1)) ((names.count, k) :: acc)

# The number of `t` among `ts`, the terms numbered below `n`, last first.
fn index_of ts t n -> r : ts~List Term, t~Term, n~Nat, r~Option Nat
    match ts
        []        -> None
        u :: rest -> if n == 0 then None else if u == t then Some (n - 1) else index_of rest t (n - 1)

# What making the rows costs: per literal a unit, its `k` terms times the
# bits of `k` (sorting them: `std.collection.list.sort_as` is a merge sort, `k log k`
# comparisons), and twice its numbers' costs (`term.number_cost`:
# adding them, and dividing by their greatest common divisor).
fn rows_cost ns -> r : ns~List Numbered, r~Nat
    match ns
        []        -> 0
        x :: rest ->
            let k = len x.terms
            1 + k * term.numeral_bits k + 2 * (term_costs x.terms + term.number_cost (magnitude x.bound)) + rows_cost rest

# Each literal's row (the `i`th first): its constraint alone, in order.
fn rows_of ns i acc -> r : ns~List Numbered, i~Nat, acc~List Row, r~List Row
    match ns
        []        -> list.reverse acc
        x :: rest -> rows_of rest (i + 1) (normal (Row (collected x.terms) x.bound [(i, 1)]) :: acc)

# `ts` in increasing order of number, each number once, its coefficients
# added.
fn collected ts -> r : ts~List (Nat, Int), r~List (Nat, Int)
    merged (list.sort_as (\(i, _) -> i) ts)

fn merged ts -> r : ts~List (Nat, Int), r~List (Nat, Int)
    match ts
        (i, a) :: (j, b) :: rest -> if i == j then merged ((i, a + b) :: rest) else (i, a) :: merged ((j, b) :: rest)
        _                        -> ts

fn eliminate ls n rows left -> r : ls~List Lit, n~Nat, rows~List Row, left~Nat, r~Searched, r.left <= left
    decreasing left
    let scan = 1 + size rows
    if scan > left
        Searched NoWork 0
    else
        let contradictory = keep (\x -> x.terms == [] and x.bound < 0) rows
        match contradictory
            row :: others ->
                # Picking the literals: `ls` and `how` walked once.
                let picking = scan + len ls + len row.how
                if picking > left
                    Searched NoWork 0
                else
                    let (picked, ks) = chosen ls row.how 0
                    let testing = farkas_cost picked ks
                    if picking + testing > left
                        Searched NoWork 0
                    else if cert.farkas picked ks
                        let m = combinations ls others [] (left - picking - testing)
                        if m.refused
                            Searched Refused m.left
                        else
                            Searched (Conflict (Combination picked ks) m.found) m.left
                    else
                        Searched Refused (left - picking - testing)
            []            ->
                let live = keep (\x -> x.terms != []) rows
                # Counting each term's signs, choosing one, and sorting the
                # rows by its coefficient.
                let looked = scan + n + 2 * size live
                if looked > left
                    Searched NoWork 0
                else
                    let (pos, neg) = signs live (array.repeat n 0) (array.repeat n 0)
                    match best pos neg 0 None
                        None   -> Searched Feasible (left - looked)
                        Some t ->
                            let (up, down, rest) = sorted_by t live [] [] []
                            let cost = looked + making t up down
                            if cost > left
                                Searched NoWork 0
                            else
                                let kept = distinct (pairs t up down) (left - cost)
                                if kept.done
                                    eliminate ls n (rest ++ kept.rows) kept.left
                                else
                                    Searched NoWork 0

# ── Rows told apart ─────────────────────────────────────────────────────────
# The rows a round makes, with those another of them says as much as left
# out (#998): of the rows whose terms are the same up to a positive factor
# (`direction`), only the one with the tightest bound for that factor
# (`as_tight`), the first of those with the tightest. Without this, a row
# made in more than one way stays once for each, and is paired again at
# each elimination: along a chain of equalities the rows multiply. The
# rows found are kept in a table hashed on their direction, as `Atoms` and
# `Steps` keep theirs in `smt.solve`, and leave in the order they came: a
# row that replaces a looser one takes its place. Of the rows without
# terms, those whose bound isn't negative say nothing and are dropped;
# each with a negative bound is a conflict the next round's scan finds,
# which `Conflict` hands on, and stays unless one made by the same
# combination of the inputs (its `how`) is already there: they are hashed
# on that.
#
# The input rows are told apart once, before the first round
# (`refute_numbered`); `smt.solve` gives the literals it read from the
# assignment (an atom, or an `EqLe` or `EqGe` of an equality assigned
# true) before those from the e-graph's classes, so on a tie one read
# from the assignment is kept over a class's; among those read, the first
# given. What isn't dropped: a new row that repeats a row the round
# keeps from before (one without its term), and a row that repeats one of
# an earlier round that was since paired away. Entering the kept rows each
# round would cost their weights again, for the few a new row repeats.
# With no new row or one nothing is told apart, so a single row without
# terms and a bound that isn't negative stays; the next scan's `live`
# leaves it out.
#
# Charged, before each is done, but for the walk that finds the charge (a
# row's direction or `how`, its hash, and its bucket's weight, which is no
# longer than the charge): making the table (a unit per bucket); per row,
# a unit and its weight, and the weights of the rows of its bucket
# (comparing it with each); then putting the rows back in order (a merge
# sort: per row, the bits of their count). With no new row or one, nothing
# is charged. Running out ends it (`done` false, nothing left).
#
# `row_mix` and `gathered` repeat `smt.euf`'s `mix` and `smt.solve`'s
# `flatten`: sharing them would mean exporting them from a module both
# use, which this leaves alone.
record Kept
    rows~List Row
    left~Nat
    done~Bool

# The rows of a round by direction, and rows without terms by their
# `how`: entry `(p, x)` is the `p`th row met, or a tighter one of its
# direction met later that took its place.
record Table
    buckets~Array (List (Nat, Row)), len buckets >= 1

fn distinct rows budget -> r : rows~List Row, budget~Nat, r~Kept, r.left <= budget
    let n = len rows
    if n <= 1
        Kept rows budget True
    else
        let size = 2 * n + 1
        let making = size + n * (1 + term.numeral_bits n)
        if making > budget
            Kept [] 0 False
        else
            let t = entered rows 0 (Table (array.repeat size [])) (budget - making)
            if t.done
                let entries = list.sort_as (\(p, _) -> p) (gathered (list.from t.table.buckets))
                Kept (list.map (\(_, x) -> x) entries) t.left True
            else
                Kept [] 0 False

record Entered
    table~Table
    left~Nat
    done~Bool

# `rows` entered in `table`, the first the `p`th met.
fn entered rows p table budget -> r : rows~List Row, p~Nat, table~Table, budget~Nat, r~Entered, r.left <= budget
    match rows
        []        -> Entered table budget True
        x :: rest ->
            if x.terms == [] and x.bound >= 0
                let cost = 1 + weight x
                if cost > budget
                    Entered table 0 False
                else
                    entered rest (p + 1) table (budget - cost)
            else
                # Taken apart, so that `array.set` updates the buckets in
                # place.
                match table
                    Table bs ->
                        let d = direction x.terms
                        let b = (if d == [] then how_hash x.how else direction_hash d) % len bs
                        let bucket = bs[b]
                        let cost = 1 + weight x + entries_weight bucket
                        if cost > budget
                            Entered table 0 False
                        else
                            entered rest (p + 1) (Table (array.set bs b (placed p x d bucket))) (budget - cost)

# `bucket` with the `p`th row `x`, of direction `d`: in place of the row of
# that direction if `x` is tighter, left out if that row is as tight,
# added if there is none. A row without terms (a conflict) is left out if
# one of the same `how` is there, and added otherwise.
fn placed p x d bucket -> r : p~Nat, x~Row, d~List (Nat, Int), bucket~List (Nat, Row), r~List (Nat, Row)
    match bucket
        []             -> [(p, x)]
        (q, y) :: rest ->
            if d == []
                if y.terms == [] and y.how == x.how then bucket else (q, y) :: placed p x d rest
            else if direction y.terms == d
                if as_tight y x then bucket else (q, x) :: rest
            else
                (q, y) :: placed p x d rest

# A hash of a combination of the inputs (`how`), for a row without terms.
fn how_hash hs -> r : hs~List (Nat, Nat), r~Nat
    match hs
        []             -> 3
        (i, k) :: rest -> row_mix (row_mix (how_hash rest) i) k

fn entries_weight es -> r : es~List (Nat, Row), r~Nat
    match es
        []             -> 0
        (_, y) :: rest -> weight y + entries_weight rest

fn gathered bs -> r : bs~List (List (Nat, Row)), r~List (Nat, Row)
    match bs
        []        -> []
        b :: rest -> b ++ gathered rest

# A row's terms divided by the greatest common divisor of their
# coefficients: two rows have one direction when one's terms are the
# other's times a positive number.
fn direction ts -> r : ts~List (Nat, Int), r~List (Nat, Int)
    let g = factor ts
    list.map (\(t, k) -> (t, k / g)) ts

# The greatest common divisor of `ts`'s coefficients, 1 if there are none.
fn factor ts -> r : ts~List (Nat, Int), r~Nat, r >= 1
    let g = gcd_all (list.map (\(_, k) -> magnitude k) ts) 0
    if g == 0 then 1 else g

# Whether `x` says at least as much as `y`, two rows of one direction: its
# bound, for its terms' factor, is at most `y`'s.
fn as_tight x y -> r : x~Row, y~Row, r~Bool
    x.bound * factor y.terms <= y.bound * factor x.terms

fn direction_hash d -> r : d~List (Nat, Int), r~Nat
    match d
        []             -> 1
        (t, k) :: rest -> row_mix (row_mix (direction_hash rest) t) (2 * magnitude k + (if k < 0 then 1 else 0))

let ROW_BUCKETS = 1048573

fn row_mix h x -> r : h~Nat, x~Nat, r~Nat
    (h * 31 + x) % ROW_BUCKETS

# The combinations of the contradictory rows after the first, in order,
# each charged as the first: picking its literals (`ls` and its `how`
# walked once) and `cert.farkas`'s check. Work running out keeps those
# found so far; one `cert.farkas` refuses is a bug here (`refused`).
record More
    found~List Combination
    refused~Bool
    left~Nat

fn combinations ls rows acc left -> r : ls~List Lit, rows~List Row, acc~List Combination, left~Nat, r~More, r.left <= left
    match rows
        []        -> More (list.reverse acc) False left
        x :: rest ->
            let picking = len ls + len x.how
            if picking > left
                More (list.reverse acc) False left
            else
                let (picked, ks) = chosen ls x.how 0
                let testing = farkas_cost picked ks
                if picking + testing > left
                    More (list.reverse acc) False left
                else if cert.farkas picked ks
                    combinations ls rest (Combination picked ks :: acc) (left - picking - testing)
                else
                    More [] True (left - picking - testing)

# The rows by the sign of term `t`'s coefficient: positive, negative, and
# 0, each in order.
fn sorted_by t rows up down rest -> r : t~Nat, rows~List Row, up~List Row, down~List Row, rest~List Row,
                                        r~(List Row, List Row, List Row)
    match rows
        []        -> (list.reverse up, list.reverse down, list.reverse rest)
        x :: more ->
            let k = coefficient x.terms t
            if k > 0
                sorted_by t more (x :: up) down rest
            else if k < 0
                sorted_by t more up (x :: down) rest
            else
                sorted_by t more up down (x :: rest)

# The literals of `ls` that `how` names (`ls`'s first is the `i`th), and
# their coefficients, as a `Linear` step names them.
fn chosen ls how i -> r : ls~List Lit, how~List (Nat, Nat), i~Nat, r~(List Lit, List Nat)
    match (ls, how)
        (l :: lr, (j, k) :: hr) ->
            if i == j
                let (more, ks) = chosen lr hr (i + 1)
                (l :: more, k :: ks)
            else
                chosen lr how (i + 1)
        _                       -> ([], [])

# What `cert.farkas ls ks` costs: making the literals' constraints (`made`,
# and appending them); multiplying each constraint's terms by its
# multiplier and appending them (`combine`); collecting them (`collect`:
# each compared with those collected before it, at most their sizes, and
# its coefficient added); and looking at the sums. With `T` the terms and
# `s` their sizes (the literals' sizes `z` but for the nodes of their
# arithmetic outside the terms, `n` (`loose`): `z - n + T`; a product of
# two sums is a term and counts at its size), each operation on numbers costing at most
# `c`, `term.words_cost` of the longer of the literals' longest number and
# the longest multiplier (multiplying numbers of `w` and `v` words costs
# `w v`, adding the products `w + v`): `Σ made + |ls| + T (1 + s + 2 c)`.
export fn farkas_cost ls ks -> r : ls~List Lit, ks~List Nat, r~Nat
    let (making, terms, nodes, top) = constraints_cost ls 0 0 0 0
    let c = term.words_cost (larger (term.bits_words top) (term.bits_words (longest ks 0)))
    let z = sizes ls + terms
    let s = if z > nodes then z - nodes else 0
    making + len ls + terms * (1 + s + 2 * c)

# Making the constraints of `ls` (`made`), their terms, their nodes, and
# the bits of the largest number they meet, added to the others.
fn constraints_cost ls making terms nodes top -> r : ls~List Lit, making~Nat, terms~Nat, nodes~Nat, top~Nat,
                                                     r~(Nat, Nat, Nat, Nat)
    match ls
        []        -> (making, terms, nodes, top)
        l :: rest ->
            let w = compared l.atom
            constraints_cost rest (making + made l.atom) (terms + w.terms) (nodes + w.loose) (larger top w.top)

fn sizes ls -> r : ls~List Lit, r~Nat
    match ls
        []        -> 0
        l :: rest -> term.size l.atom + sizes rest

# The bits of the largest of `ks`, or `most` if more.
fn longest ks most -> r : ks~List Nat, most~Nat, r~Nat
    match ks
        []        -> most
        k :: rest -> longest rest (larger most (term.numeral_bits k))

# The rows' weights summed (`weight`).
fn size rows -> r : rows~List Row, r~Nat
    match rows
        []        -> 0
        x :: rest -> weight x + size rest

# A row's terms and coefficients, each weighed (`term.number_cost`): `Int`
# is unbounded, and an operation on a number longer than a word costs more.
fn weight x -> r : x~Row, r~Nat
    1 + term_costs x.terms + term.number_cost (magnitude x.bound) + how_costs x.how

fn term_costs ts -> r : ts~List (Nat, Int), r~Nat
    match ts
        []             -> 0
        (_, k) :: rest -> term.number_cost (magnitude k) + term_costs rest

fn how_costs hs -> r : hs~List (Nat, Nat), r~Nat
    match hs
        []             -> 0
        (_, k) :: rest -> term.number_cost k + how_costs rest

# A row's numbers are divided by their running gcd (`normal`), which, as an
# argument and not a measurement, collapses after one long division when the
# numbers share little; that is what keeps the products `combined` makes
# short.

# What combining each row of `up` with each of `down` so that term `t`
# cancels costs (`combined`): for each pair `x`, `y`, a unit and twice the
# rows' weights, each lengthened by its factor's words (`y`'s coefficient
# of `t` for `x`'s numbers, `x`'s for `y`'s): multiplying a number of `w`
# words by one of `v` costs `w v`, at most `term.words_cost` of the longer;
# then merging and dividing by the greatest common divisor. Summed over the pairs, it
# separates, so it is found in one pass over each list: `|up| |down| +
# 2 (Σ weight up) (Σ b) + 2 (Σ weight down) (Σ a)`.
fn making t up down -> r : t~Nat, up~List Row, down~List Row, r~Nat
    let (wu, au) = weights t up 0 0
    let (wd, bd) = weights t down 0 0
    len up * len down + 2 * (wu * bd + wd * au)

# The rows' weights summed, and the words of their coefficients of `t`.
fn weights t rows w a -> r : t~Nat, rows~List Row, w~Nat, a~Nat, r~(Nat, Nat)
    match rows
        []        -> (w, a)
        x :: rest -> weights t rest (w + weight x) (a + term.numeral_words (magnitude (coefficient x.terms t)))

# For each term, by number, how many rows have it with a positive
# coefficient and how many with a negative one.
fn signs rows pos neg -> r : rows~List Row, pos~Array Nat, neg~Array Nat, r~(Array Nat, Array Nat)
    match rows
        []        -> (pos, neg)
        x :: rest ->
            let (p, q) = counted x.terms pos neg
            signs rest p q

fn counted ts pos neg -> r : ts~List (Nat, Int), pos~Array Nat, neg~Array Nat, r~(Array Nat, Array Nat)
    match ts
        []             -> (pos, neg)
        (i, k) :: rest ->
            if k > 0 and i < len pos
                counted rest (array.set pos i (pos[i] + 1)) neg
            else if k < 0 and i < len neg
                counted rest pos (array.set neg i (neg[i] + 1))
            else
                counted rest pos neg

# The coefficient of term `t` in `ts`.
fn coefficient ts t -> r : ts~List (Nat, Int), t~Nat, r~Int
    match ts
        []             -> 0
        (u, k) :: rest -> if u == t then k else if u > t then 0 else coefficient rest t

# Of the terms some row has, from `i` on, the one whose elimination makes
# the fewest rows: for `p` rows where its coefficient is positive and `n`
# where it is negative, `p * n - p - n`; the first of those, if several.
fn best pos neg i found -> r : pos~Array Nat, neg~Array Nat, i~Nat, i <= len pos, found~Option (Nat, Int), r~Option Nat
    decreasing len pos - i
    if i < len pos and i < len neg
        let p = pos[i]
        let n = neg[i]
        let next = if p + n == 0
            found
        else
            let score = rows_made p n
            match found
                Some (u, s) -> if score < s then Some (i, score) else Some (u, s)
                None        -> Some (i, score)
        best pos neg (i + 1) next
    else
        match found
            Some (t, _) -> Some t
            None        -> None

# How many rows eliminating a term adds, against those it removes, with
# `p` rows where it is positive and `n` where it is negative.
fn rows_made p n -> r : p~Int, n~Int, r~Int
    p * n - p - n

# Each row of `up` combined with each of `down`, so that term `t` cancels.
fn pairs t up down -> r : t~Nat, up~List Row, down~List Row, r~List Row
    match up
        []        -> []
        x :: rest -> list.map (\y -> combined t x y) down ++ pairs t rest down

# `|b| * x + a * y`, `a` the coefficient of `t` in `x` (positive) and `b` in
# `y` (negative).
fn combined t x y -> r : t~Nat, x~Row, y~Row, r~Row
    let a = magnitude (coefficient x.terms t)
    let b = magnitude (coefficient y.terms t)
    normal (Row (summed (scaled b x.terms) (scaled a y.terms)) (b * x.bound + a * y.bound)
            (added (times b x.how) (times a y.how)))

fn scaled k ts -> r : k~Nat, ts~List (Nat, Int), r~List (Nat, Int)
    list.map (\(i, j) -> (i, k * j)) ts

# The sum of two rows' terms, each in increasing order of number.
fn summed xs ys -> r : xs~List (Nat, Int), ys~List (Nat, Int), r~List (Nat, Int)
    decreasing len xs + len ys
    match (xs, ys)
        ((i, x) :: xr, (j, y) :: yr) ->
            if i < j
                (i, x) :: summed xr ys
            else if j < i
                (j, y) :: summed xs yr
            else
                (i, x + y) :: summed xr yr
        ([], _)                      -> ys
        (_, [])                      -> xs

fn magnitude k -> r : k~Int, r~Nat
    if k < 0 then 0 - k else k

fn times k ns -> r : k~Nat, ns~List (Nat, Nat), r~List (Nat, Nat)
    list.map (\(i, x) -> (i, k * x)) ns

# The sum of two coefficient lists, each in increasing order of index.
fn added xs ys -> r : xs~List (Nat, Nat), ys~List (Nat, Nat), r~List (Nat, Nat)
    decreasing len xs + len ys
    match (xs, ys)
        ((i, x) :: xr, (j, y) :: yr) ->
            if i < j
                (i, x) :: added xr ys
            else if j < i
                (j, y) :: added xs yr
            else
                (i, x + y) :: added xr yr
        ([], _)                      -> ys
        (_, [])                      -> xs

# `row` without terms whose coefficient is 0, divided by the greatest
# common divisor of its coefficients, its bound and `how`'s coefficients.
fn normal row -> r : row~Row, r~Row
    let terms = keep (\(_, k) -> k != 0) row.terms
    let g = gcd_all (list.map (\(_, k) -> magnitude k) terms ++ [magnitude row.bound] ++ list.map (\(_, k) -> k) row.how) 0
    if g == 0
        Row terms row.bound row.how
    else
        Row (list.map (\(t, k) -> (t, k / g)) terms) (row.bound / g) (list.map (\(i, k) -> (i, k / g)) row.how)

fn gcd_all ns acc -> r : ns~List Nat, acc~Nat, r~Nat
    match ns
        []        -> acc
        n :: rest -> gcd_all rest (gcd acc n)

# Euclid's algorithm: written here until `std.math` has one (#804).
fn gcd a b -> r : a~Nat, b~Nat, r~Nat
    decreasing b
    if b == 0 then a else gcd b (a % b)

# The elements of `xs` `p` holds for, in order: written here until
# `std.collection.list` has a filter (#805).
fn keep p xs -> r : p~(a -> Bool), xs~List a, r~List a
    match xs
        []        -> []
        x :: rest -> if p x then x :: keep p rest else keep p rest

# Rows of one direction: `2 x - 4 y <= 6` is `x - 2 y <= 3` with the
# factor 2 divided out; `x - 2 y <= 2` is tighter; `-x + 2 y <= 3` is the
# other direction.
let R_DOUBLE = Row [(0, 2), (1, -4)] 6 [(0, 1)]
let R_SAME = Row [(0, 1), (1, -2)] 3 [(1, 1)]
let R_TIGHTER = Row [(0, 1), (1, -2)] 2 [(2, 1)]
let R_OTHER = Row [(0, -1), (1, 2)] 3 [(3, 1)]
lemma direction_divides_factor
    ensures direction R_DOUBLE.terms == [(0, 1), (1, -2)] and direction R_SAME.terms == [(0, 1), (1, -2)]
lemma direction_other_differs
    ensures direction R_OTHER.terms != direction R_SAME.terms
lemma as_tight_same_direction
    ensures as_tight R_DOUBLE R_SAME and as_tight R_SAME R_DOUBLE
lemma as_tight_tighter_row
    ensures as_tight R_TIGHTER R_DOUBLE and not (as_tight R_DOUBLE R_TIGHTER)
# A tie keeps the row already there; a tighter row takes the place of the
# looser one; another direction, and rows without terms, stay.
lemma distinct_tie_keeps_first
    ensures (distinct [R_DOUBLE, R_SAME, R_OTHER] 1000).rows == [R_DOUBLE, R_OTHER]
lemma distinct_tighter_replaces
    ensures (distinct [R_DOUBLE, R_OTHER, R_TIGHTER] 1000).rows == [R_TIGHTER, R_OTHER]
# Of rows without terms, a bound that isn't negative says nothing and is
# dropped; each negative one stays, in order (each a conflict), unless one
# made by the same combination of the inputs (`how`) came before it.
lemma distinct_drops_nonnegative_termless
    ensures (distinct [Row [] 1 [], Row [] (0 - 1) []] 1000).rows == [Row [] (0 - 1) []]
lemma distinct_keeps_negative_termless
    ensures (distinct [Row [] (0 - 2) [(0, 1)], Row [] (0 - 3) [(1, 1)], Row [] (0 - 3) [(2, 1)], Row [] 0 [(3, 1)]] 1000).rows
            == [Row [] (0 - 2) [(0, 1)], Row [] (0 - 3) [(1, 1)], Row [] (0 - 3) [(2, 1)]]
# The charge, pinned: making the table of 7 buckets and sorting 3 rows,
# 7 + 3 (1 + 2); each row's unit and weight, and its bucket's weights.
let DISTINCT_WORK = 39
lemma distinct_work_pinned
    ensures (distinct [R_DOUBLE, R_SAME, R_OTHER] 1000).left == 1000 - DISTINCT_WORK
lemma distinct_done_within_work
    ensures (distinct [R_DOUBLE, R_SAME, R_OTHER] DISTINCT_WORK).done and not (distinct [R_DOUBLE, R_SAME, R_OTHER] (DISTINCT_WORK - 1)).done
# Many rows without terms cost a unit and their weight each, not the
# others': 40 of them, beyond the table (81 buckets) and the sort.
fn termless n -> rs : n~Nat, rs~List Row
    decreasing n
    if n == 0 then [] else Row [] 1 [(n, 1)] :: termless (n - 1)

lemma distinct_termless_rows_cost
    ensures (distinct (termless 40) 100000).left == 100000 - (81 + 40 * (1 + term.numeral_bits 40)) - len (termless 40)
            - size (termless 40)
lemma distinct_drops_termless_rows
    ensures (distinct (termless 40) 100000).rows == []
# A conflict made in the same round as a duplicate: both found.
lemma distinct_conflict_beside_duplicate
    ensures (distinct [R_DOUBLE, Row [] (0 - 1) [(4, 1)], R_SAME] 1000).rows == [R_DOUBLE, Row [] (0 - 1) [(4, 1)]]
# Negative bounds and unequal factors: `2 x - 4 y <= -6` is `x - 2 y <= -3`,
# tighter than `x - 2 y <= -2`, as tight as `3 x - 6 y <= -9`.
let N_DOUBLE = Row [(0, 2), (1, -4)] (0 - 6) [(5, 1)]
let N_LOOSE = Row [(0, 1), (1, -2)] (0 - 2) [(6, 1)]
let N_TRIPLE = Row [(0, 3), (1, -6)] (0 - 9) [(7, 1)]
lemma as_tight_negative_bound
    ensures as_tight N_DOUBLE N_LOOSE and not (as_tight N_LOOSE N_DOUBLE)
lemma as_tight_unequal_factors
    ensures as_tight N_DOUBLE N_TRIPLE and as_tight N_TRIPLE N_DOUBLE
# A looser row with a larger factor after a tighter one: left out.
lemma distinct_drops_looser_larger_factor
    ensures (distinct [N_DOUBLE, Row [(0, 4), (1, -8)] (0 - 8) [(8, 1)]] 1000).rows == [N_DOUBLE]
# Two directions in one bucket (`x <= 1` and `x5 <= 2` hash alike modulo
# the 5 buckets of two rows): both stay.
lemma direction_hash_collides
    ensures direction_hash [(0, 1)] % 5 == direction_hash [(5, 1)] % 5
lemma distinct_keeps_colliding_directions
    ensures (distinct [Row [(0, 1)] 1 [(0, 1)], Row [(5, 1)] 2 [(1, 1)]] 1000).rows == [Row [(0, 1)] 1 [(0, 1)], Row [(5, 1)] 2 [(1, 1)]]
# No row or one: nothing to tell apart, nothing charged.
lemma distinct_few_rows_free
    ensures distinct [] 7 == Kept [] 7 True and distinct [R_SAME] 7 == Kept [R_SAME] 7 True
# The table alone costs more than the budget: nothing left.
lemma distinct_table_over_budget
    ensures not (distinct [R_DOUBLE, R_SAME] 5).done
# Two conflicts made by the same combination of the inputs (one `how`):
# the second is left out; another combination stays.
lemma distinct_drops_repeated_how
    ensures (distinct [Row [] (0 - 1) [(0, 1), (1, 1)], Row [] (0 - 1) [(0, 1), (1, 1)], Row [] (0 - 1) [(0, 1), (2, 1)]] 1000).rows
            == [Row [] (0 - 1) [(0, 1), (1, 1)], Row [] (0 - 1) [(0, 1), (2, 1)]]
# Two conflicts of different combinations in one bucket (their `how`s
# hash alike modulo the table's 5 buckets): both stay.
lemma how_hash_collides
    ensures how_hash [(0, 1)] % 5 == how_hash [(5, 1)] % 5
lemma distinct_keeps_colliding_hows
    ensures (distinct [Row [] (0 - 1) [(0, 1)], Row [] (0 - 1) [(5, 1)]] 1000).rows == [Row [] (0 - 1) [(0, 1)], Row [] (0 - 1) [(5, 1)]]
