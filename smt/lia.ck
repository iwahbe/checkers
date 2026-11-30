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
# Every new row is divided by the greatest common divisor of its numbers.
# A row with no terms and a negative bound is a conflict; one with a bound
# that isn't negative says nothing and is dropped. When no row has a term
# left, the constraints have a rational solution (`Feasible`): no integer
# reasoning is done beyond `<` becoming `<= -1`.
#
# **Work**, each charged before it is done, but for the walk that finds the
# charge; what would pass the work left ends the search (`NoWork`, nothing
# left). A charge is found by walking what it pays for (a row's numbers, a
# term's arithmetic), which is no longer than the charge (a numeral's words
# are charged their square, the cost of counting them); so a check that
# fails has done at most that walk unpaid. The charges are bounds up to a
# constant factor, not counts of machine steps. A row's numbers are weighed
# (`weight`): a unit each within a word, more beyond (`number_cost`), as
# `Int` is unbounded, and a term's walk counts its numerals' words (`walk`).
# Making the rows: per literal a unit, the square of its terms (sorting
# them) and twice its numbers' costs; `refute` first makes the constraints
# (a unit per literal and the square of its walk) and numbers their terms
# (each compared with each numbered, at its size). Each round: a unit and
# the rows' weight (finding a conflict), a unit per term numbered, and twice
# the weight of the rows with terms (counting each term's signs, choosing
# one, and sorting the rows by its coefficient); and what combining the rows
# with the term positive with those where it is negative costs (`making`). A
# conflict found: picking its literals, and `cert.farkas`'s check of it
# (`farkas_cost`).

module lia

import std.array
import std.list
import term (Term, App, Prim, Num, Le, Lt, Ge, Gt, Add, Sub, Mul, Neg)
import cert (Lit, Constraint)

# What the search found.
export enum Found
    # `ls` can't all be true: `cert.farkas` accepts their constraints
    # multiplied by `ks`.
    Conflict ls ks : ls~List Lit, ks~List Nat, cert.farkas ls ks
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
# the square of its walk, `walk`) and their terms numbered (each term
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
# refinement, and a caller that breaks it may get a false `Feasible`
# (#919). `smt.solve` numbers them so (`renumbered`).
export fn refute_numbered ns n work -> r : ns~List Numbered, n~Nat, work~Nat, r~Searched, r.left <= work
    let cost = rows_cost ns
    if cost > work
        Searched NoWork 0
    else
        eliminate (list.map (\x -> x.lit) ns) n (rows_of ns 0 []) (work - cost)

# What reading `ls` costs: a unit for each literal, and the square of its
# walk.
fn reading ls -> r : ls~List Lit, r~Nat
    match ls
        []        -> 0
        l :: rest ->
            let w = walk l.atom
            1 + w * w + reading rest

# What `cert.constraints` and `cert.sum_of` do with `t`, as a count: the
# applications they look at (the comparison, `+`, `-`, `*` and numerals,
# and each other term as one, an opaque term, not looked into), times the
# square of the longest coefficient they can make, in words (`shape`; at
# least 1): each operation on a number costs at most the square of its
# words. One model for a long numeral and a long product: a numeral of
# `w` words and a product of `w` one-word numerals count alike. 1 for a
# term that isn't a comparison.
export fn walk t -> r : t~Term, r~Nat
    let (n, l) = match t
        App (Prim Le) [a, b] -> both a b
        App (Prim Lt) [a, b] -> both a b
        App (Prim Ge) [a, b] -> both a b
        App (Prim Gt) [a, b] -> both a b
        _                    -> (0, 0)
    let w = if l == 0 then 1 else l
    (1 + n) * w * w

# The same for a sum, `t`.
export fn walk_sum t -> r : t~Term, r~Nat
    let (n, l) = shape t
    let w = if l == 0 then 1 else l
    n * w * w

fn one_more p -> r : p~(Nat, Nat), r~(Nat, Nat)
    let (n, l) = p
    (1 + n, l)

# Two sides added or compared: their applications, and the longer.
fn both a b -> r : a~Term, b~Term, r~(Nat, Nat)
    let (n, l) = shape a
    let (m, k) = shape b
    (n + m, if l > k then l else k)

# The applications `cert.sum_of` looks at in `t`, and how many words its
# longest coefficient or constant can take: a numeral its own (counting
# them is charged by its square, as `term.size` says), an opaque term none
# (its coefficient is 1), a sum the longer side's, a product the two
# sides' together.
fn shape t -> r : t~Term, r~(Nat, Nat)
    match t
        App (Prim Add) [a, b] -> one_more (both a b)
        App (Prim Sub) [a, b] -> one_more (both a b)
        App (Prim Mul) [a, b] ->
            let (n, l) = shape a
            let (m, k) = shape b
            (1 + n + m, l + k)
        App (Prim Neg) [a]    -> one_more (shape a)
        App (Num k) []        -> (1, term.numeral_words k)
        _                     -> (1, 0)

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
                    let cost = numbering (names.count + list.length k.terms + 1) k.terms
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

# What making the rows costs: per literal a unit, the square of its terms
# (sorting them), and twice its numbers' costs (`number_cost`: adding
# them, and dividing by their greatest common divisor).
fn rows_cost ns -> r : ns~List Numbered, r~Nat
    match ns
        []        -> 0
        x :: rest ->
            let k = list.length x.terms
            1 + k * k + 2 * (term_costs x.terms + number_cost (magnitude x.bound)) + rows_cost rest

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
        match list.head (keep (\x -> x.terms == [] and x.bound < 0) rows)
            Some row ->
                # Picking the literals: `ls` and `how` walked once.
                let picking = scan + list.length ls + list.length row.how
                if picking > left
                    Searched NoWork 0
                else
                    let (picked, ks) = chosen ls row.how 0
                    let testing = farkas_cost picked ks
                    if picking + testing > left
                        Searched NoWork 0
                    else if cert.farkas picked ks
                        Searched (Conflict picked ks) (left - picking - testing)
                    else
                        Searched Refused (left - picking - testing)
            None     ->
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
                                eliminate ls n (rest ++ pairs t up down) (left - cost)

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

fn walks ls -> r : ls~List Lit, r~Nat
    match ls
        []        -> 0
        l :: rest -> walk l.atom + walks rest

# What `cert.farkas ls ks` costs: with `s` one more than the literals'
# walks (making their constraints) and `z` their sizes, `s (s + z)`
# (collecting the terms, `cert.collect`: each compared with those before
# it, at its size), times the square of one more than the words of `ks`
# beyond the first of each (multiplying by them).
export fn farkas_cost ls ks -> r : ls~List Lit, ks~List Nat, r~Nat
    let s = 1 + walks ls
    let e = 1 + extra_words ks
    s * (s + sizes ls) * e * e

fn sizes ls -> r : ls~List Lit, r~Nat
    match ls
        []        -> 0
        l :: rest -> term.size l.atom + sizes rest

fn extra_words ks -> r : ks~List Nat, r~Nat
    match ks
        []        -> 0
        k :: rest -> words k - 1 + extra_words rest

# The rows' weights summed (`weight`).
fn size rows -> r : rows~List Row, r~Nat
    match rows
        []        -> 0
        x :: rest -> weight x + size rest

# A row's terms and coefficients, each weighed (`number_cost`): `Int` is
# unbounded, and an operation on a number longer than a word costs more.
fn weight x -> r : x~Row, r~Nat
    1 + term_costs x.terms + number_cost (magnitude x.bound) + how_costs x.how

fn term_costs ts -> r : ts~List (Nat, Int), r~Nat
    match ts
        []             -> 0
        (_, k) :: rest -> number_cost (magnitude k) + term_costs rest

fn how_costs hs -> r : hs~List (Nat, Nat), r~Nat
    match hs
        []             -> 0
        (_, k) :: rest -> number_cost k + how_costs rest

# What an operation on `k` costs, as a bound up to a constant factor: a unit
# below 2^63, where the runtime keeps a number as an immediate (63 bits,
# signed) and the machine's addition and multiplication take a bounded time;
# beyond, 64 times the square of its words (`words`). Euclid's algorithm
# takes at most about 1.44 steps a bit (about 91 a word), each a division as
# long as the numbers, so a gcd of `w`-word numbers costs about `w²` times a
# constant. A row's numbers are divided by their running gcd (`normal`),
# which, as an argument and not a measurement, collapses after one long
# division when the numbers share little; that is what keeps the products
# `combined` makes short.
fn number_cost k -> r : k~Nat, r~Nat
    if k < WORD
        1
    else
        let w = words k
        64 * w * w

let WORD = 9223372036854775808

# How many words of 63 bits `k` takes (1 for 0).
fn words k -> r : k~Nat, r~Nat, r >= 1
    decreasing k
    if k < WORD then 1 else 1 + words (k / WORD)

# What combining each row of `up` with each of `down` so that term `t`
# cancels costs (`combined`): for each pair `x`, `y`, a unit and twice the
# rows' weights, each lengthened by its factor's words (`y`'s coefficient
# of `t` for `x`'s numbers, `x`'s for `y`'s): multiplying, then merging
# and dividing by the greatest common divisor. Summed over the pairs, it
# separates, so it is found in one pass over each list: `|up| |down| +
# 2 (Σ weight up) (Σ b) + 2 (Σ weight down) (Σ a)`.
fn making t up down -> r : t~Nat, up~List Row, down~List Row, r~Nat
    let (wu, au) = weights t up 0 0
    let (wd, bd) = weights t down 0 0
    list.length up * list.length down + 2 * (wu * bd + wd * au)

# The rows' weights summed, and the words of their coefficients of `t`.
fn weights t rows w a -> r : t~Nat, rows~List Row, w~Nat, a~Nat, r~(Nat, Nat)
    match rows
        []        -> (w, a)
        x :: rest -> weights t rest (w + weight x) (a + words (magnitude (coefficient x.terms t)))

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
    decreasing list.length xs + list.length ys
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
    decreasing list.length xs + list.length ys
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
# `std.list` has a filter (#805).
fn keep p xs -> r : p~(a -> Bool), xs~List a, r~List a
    match xs
        []        -> []
        x :: rest -> if p x then x :: keep p rest else keep p rest
