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
# **Work.** Each round costs a unit, a unit for each term of the rows it
# looks at, and a unit for each row it makes and each term in it, charged
# before the round; a round that would pass the work left ends the search
# (`NoWork`). The work left is also why the search ends.

module lia

import std.list
import term (Term)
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

# A row: the sum of `k * t` for each `(t, k)` of `terms`, each term once
# and no coefficient 0, is at most `bound`; it is the input constraints
# multiplied by `how` (one for each) and added.
record Row
    terms~List (Term, Int)
    bound~Int
    how~List Nat

# A conflict among the literals `ls` (those with constraints), or why there
# is none, within `work`.
export fn refute ls work -> r : ls~List Lit, work~Nat, r~Searched, r.left <= work
    let used = comparisons ls
    let n = list.length used
    eliminate used (rows_of used 0 n) work

# The literals with one constraint each (`cert.constraints`), in order.
fn comparisons ls -> r : ls~List Lit, r~List Lit
    match ls
        []        -> []
        l :: rest ->
            match cert.constraints l
                Some [_] -> l :: comparisons rest
                _        -> comparisons rest

# Each literal's row: its constraint, made from it alone.
fn rows_of ls i n -> r : ls~List Lit, i~Nat, n~Nat, r~List Row
    match ls
        []        -> []
        l :: rest ->
            match cert.constraints l
                Some [k] -> normal (Row (cert.collect k.terms []) k.bound (unit i n)) :: rows_of rest (i + 1) n
                _        -> rows_of rest (i + 1) n

# `n` coefficients, 1 at `i`, 0 elsewhere.
fn unit i n -> r : i~Nat, n~Nat, r~List Nat
    decreasing n
    if n == 0 then [] else (if i == 0 then 1 else 0) :: unit (if i == 0 then n else i - 1) (n - 1)

fn eliminate ls rows left -> r : ls~List Lit, rows~List Row, left~Nat, r~Searched, r.left <= left
    decreasing left
    match list.head (keep (\x -> x.terms == [] and x.bound < 0) rows)
        Some row -> Searched (conflict ls row.how) left
        None     ->
            let live = keep (\x -> x.terms != []) rows
            match pick live
                None   -> Searched Feasible left
                Some t ->
                    let pos = keep (\x -> coefficient x.terms t > 0) live
                    let neg = keep (\x -> coefficient x.terms t < 0) live
                    let rest = keep (\x -> coefficient x.terms t == 0) live
                    let made = pairs t pos neg
                    let cost = 1 + size live + size made
                    if cost > left
                        Searched NoWork 0
                    else
                        eliminate ls (rest ++ made) (left - cost)

# The literals with a coefficient that isn't 0 in `how`, and those
# coefficients, as a `Linear` step names them.
fn conflict ls how -> r : ls~List Lit, how~List Nat, r~Found
    let (picked, ks) = chosen ls how
    if cert.farkas picked ks then Conflict picked ks else Refused

fn chosen ls how -> r : ls~List Lit, how~List Nat, r~(List Lit, List Nat)
    match (ls, how)
        (l :: lr, k :: kr) ->
            let (more, ks) = chosen lr kr
            if k == 0 then (more, ks) else (l :: more, k :: ks)
        _                  -> ([], [])

# The number of rows and terms in `rows`.
fn size rows -> r : rows~List Row, r~Nat
    match rows
        []        -> 0
        x :: rest -> 1 + list.length x.terms + size rest

# The coefficient of `t` in `ts` (each term once).
fn coefficient ts t -> r : ts~List (Term, Int), t~Term, r~Int
    match ts
        []             -> 0
        (u, k) :: rest -> if u == t then k else coefficient rest t

# The term whose elimination makes the fewest rows: for `p` rows where its
# coefficient is positive and `n` where it is negative, `p * n - p - n`.
fn pick rows -> r : rows~List Row, r~Option Term
    best rows (terms_of rows []) None

fn terms_of rows acc -> r : rows~List Row, acc~List Term, r~List Term
    match rows
        []        -> list.reverse acc
        x :: rest -> terms_of rest (new_terms x.terms acc)

fn new_terms ts acc -> r : ts~List (Term, Int), acc~List Term, r~List Term
    match ts
        []             -> acc
        (t, _) :: rest -> new_terms rest (if list.contains acc t then acc else t :: acc)

fn best rows ts found -> r : rows~List Row, ts~List Term, found~Option (Term, Int), r~Option Term
    match ts
        []        ->
            match found
                Some (t, _) -> Some t
                None        -> None
        t :: rest ->
            let p = count_where (\x -> coefficient x.terms t > 0) rows
            let n = count_where (\x -> coefficient x.terms t < 0) rows
            let score = rows_made p n
            let next = match found
                Some (u, s) -> if score < s then Some (t, score) else Some (u, s)
                None        -> Some (t, score)
            best rows rest next

# How many rows eliminating a term adds, against those it removes, with
# `p` rows where it is positive and `n` where it is negative.
fn rows_made p n -> r : p~Int, n~Int, r~Int
    p * n - p - n

# Each row of `pos` combined with each of `neg`, so that `t` cancels.
fn pairs t pos neg -> r : t~Term, pos~List Row, neg~List Row, r~List Row
    match pos
        []        -> []
        x :: rest -> list.map (\y -> combined t x y) neg ++ pairs t rest neg

# `|b| * x + a * y`, `a` the coefficient of `t` in `x` (positive) and `b` in
# `y` (negative).
fn combined t x y -> r : t~Term, x~Row, y~Row, r~Row
    let a = magnitude (coefficient x.terms t)
    let b = magnitude (coefficient y.terms t)
    normal (Row (cert.collect (cert.scale b x.terms ++ cert.scale a y.terms) [])
            (b * x.bound + a * y.bound) (added (times b x.how) (times a y.how)))

fn magnitude k -> r : k~Int, r~Nat
    if k < 0 then 0 - k else k

fn times k ns -> r : k~Nat, ns~List Nat, r~List Nat
    list.map (\x -> k * x) ns

fn added xs ys -> r : xs~List Nat, ys~List Nat, r~List Nat
    match (xs, ys)
        (x :: xr, y :: yr) -> (x + y) :: added xr yr
        _                  -> []

# `row` without terms whose coefficient is 0, divided by the greatest
# common divisor of its coefficients, its bound and `how`.
fn normal row -> r : row~Row, r~Row
    let terms = keep (\(_, k) -> k != 0) row.terms
    let g = gcd_all (list.map (\(_, k) -> magnitude k) terms ++ [magnitude row.bound] ++ row.how) 0
    if g == 0
        Row terms row.bound row.how
    else
        Row (list.map (\(t, k) -> (t, k / g)) terms) (row.bound / g) (list.map (\k -> k / g) row.how)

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

# How many elements of `xs` `p` holds for (#805).
fn count_where p xs -> r : p~(a -> Bool), xs~List a, r~Nat
    match xs
        []        -> 0
        x :: rest -> (if p x then 1 else 0) + count_where p rest
