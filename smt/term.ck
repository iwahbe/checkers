# term.ck — sorts, terms and contexts: what the solver reasons about.
#
# A problem is a `Context` (declarations, recursive definitions, axioms and
# ground facts) and a goal. A `Context` can only be built by the functions
# here, and each of them checks what it adds, so every `Context` is
# well-sorted: every sort it mentions is declared with the right number of
# arguments, every term has a sort, every fact and axiom is a `Bool`, and
# every definition's body has its result sort (`check_all`).
#
# Declarations are numbered in the order they are made, and terms refer to
# them by number. Names are kept only to write a problem back out.

module term

import std.collection.array
import std.collection.list

# ── Names ────────────────────────────────────────────────────────────────────

# A symbol's characters. Written between bars or not (`|x|` or `x`), it is
# the same symbol.
export type Name = n~Bytes

# ── Sorts ────────────────────────────────────────────────────────────────────

# A sort. `Data d args` is the `d`-th datatype declared, `Unin u args` the
# `u`-th sort declared with `declare-sort`; each is applied to as many
# sorts as it has parameters. `Param k` is a datatype's `k`-th parameter,
# and appears only in the datatype's own declaration.
export enum Sort
    Bool
    Int
    Seq elem        : elem~Sort
    Arr index value : index~Sort, value~Sort
    Data d args     : d~Nat, args~List Sort
    Unin u args     : u~Nat, args~List Sort
    Param k         : k~Nat

# A sort declared with `declare-sort`, and how many arguments it takes.
export record SortDecl
    name~Name
    arity~Nat

# A constructor's field: its selector's name and its sort.
export record Field
    name~Name
    sort~Sort

# A constructor of a datatype. Its tester is `is-` and its name.
export record Ctor
    name~Name
    fields~List Field

# A datatype: its parameters' names (`par (T0 T1)`) and constructors.
# Field sorts may use `Param k` for `k` below the number of parameters.
export record Datatype
    name~Name
    params~List Name
    ctors~List Ctor

# How a function was introduced: `declare-fun`, `declare-const` (no
# parameters; the problem's unknowns), or a recursive definition.
export enum FunKind
    Declared
    Constant
    Defined

# A function's signature.
export record FunDecl
    name~Name
    params~List Sort
    result~Sort
    kind~FunKind

# ── Terms ────────────────────────────────────────────────────────────────────

# The built-in operations of the fragment `ckc` uses (SPEC §7.3).
export enum Op
    Not
    And
    Or
    Implies
    Ite
    Eq
    Add
    Sub
    Neg
    Abs
    Mul
    Div
    Mod
    Lt
    Le
    Gt
    Ge
    Select
    Store
    MapAdd
    SeqLen
    SeqNth
    SeqUnit
    SeqConcat
    SeqExtract

# What a term applies. `Fun f` is the `f`-th function; `Con d k args` the
# `k`-th constructor of the `d`-th datatype, building a `Data d args`;
# `Is d k` its tester; `Sel d k j` the selector of its `j`-th field.
export enum Head
    Fun f        : f~Nat
    Con d k args : d~Nat, k~Nat, args~List Sort
    Is d k       : d~Nat, k~Nat
    Sel d k j    : d~Nat, k~Nat, j~Nat
    Num n        : n~Nat
    Boolean b    : b~Bool
    Prim op      : op~Op
    ConstArr s   : s~Sort
    EmptySeq s   : s~Sort

# A term. Variables are numbered from the innermost binder out (de Bruijn
# indices): binders bind left to right, so the last variable a `let`,
# `forall` or definition binds is `Var 0`. A `let` binds all its names at
# once; a `lambda` binds one variable and is an array from it.
#
# `All vars body patterns` is `forall vars, body` inside a formula, where a
# `forall` isn't an `Axiom` of its own: under `not`, as `=>`'s premise, a
# side of `=` or a part of a fact (`(=> (forall …) A)`, `(= A (forall
# …))`). It is a `Bool`, true where `body` is true at every value of the
# variables' sorts; `patterns` are only for E-matching, as an `Axiom`'s
# are. Nothing here decides one: a model gives it no value
# (`model.value`), and `solve` answers a problem holding one `Unknown`.
export enum Term
    Var i                  : i~Nat
    App head args          : head~Head, args~List Term
    Let binds body         : binds~List (Name, Term), body~Term
    Lam name s body        : name~Name, s~Sort, body~Term
    All vars body patterns : vars~List (Name, Sort), body~Term, patterns~List (List Term)

# What a walk of `t` costs (finding its sort, comparing it, hashing it,
# adding it to an e-graph), for the solver's work: a unit per node, and
# what a node holds besides: a `let`'s names and a `lambda`'s name and
# sort, a head's sorts (a constructor's, a constant array's, an empty
# sequence's), and a numeral what an operation on it costs
# (`number_cost`: counting its words divides once a word, each division as
# long as the numeral).
export fn size t -> n : t~Term, n~Nat
    match t
        App (Num k) []  -> number_cost k
        App h args      -> 1 + head_size h + sizes args
        Let binds body  -> 1 + bound_sizes binds + size body
        Lam name s body -> 1 + len name + sort_size s + size body
        All vs body ps  -> 1 + vars_size vs + size body + patterns_size ps
        Var _           -> 1

export fn sizes ts -> n : ts~List Term, n~Nat
    match ts
        []        -> 0
        t :: rest -> size t + sizes rest

fn patterns_size ps -> n : ps~List (List Term), n~Nat
    match ps
        []        -> 0
        p :: rest -> 1 + sizes p + patterns_size rest

# A binder list's names and sorts.
fn vars_size vs -> n : vs~List (Name, Sort), n~Nat
    match vs
        []             -> 0
        (x, s) :: rest -> len x + sort_size s + vars_size rest

fn head_size h -> n : h~Head, n~Nat
    match h
        Con _ _ args -> sort_sizes args
        ConstArr s   -> sort_size s
        EmptySeq s   -> sort_size s
        _            -> 0

# How many nodes sort `s` has.
fn sort_size s -> n : s~Sort, n~Nat
    match s
        Seq e       -> 1 + sort_size e
        Arr i v     -> 1 + sort_size i + sort_size v
        Data _ args -> 1 + sort_sizes args
        Unin _ args -> 1 + sort_sizes args
        _           -> 1

fn sort_sizes ss -> n : ss~List Sort, n~Nat
    match ss
        []        -> 0
        s :: rest -> sort_size s + sort_sizes rest

# The solver's one model of what numbers cost (`Int` is unbounded): an
# operation on a number of `w` words of 63 bits costs `w²` (`words_cost`),
# as a bound up to a constant factor. That bounds the word operations of
# multiplying or dividing two numbers of `w` words (schoolbook), and of their
# greatest common divisor (Euclid's algorithm on `w`-word numbers takes
# `O(w²)` word operations in all); adding and comparing take `w`. Below
# 2^63, where the runtime keeps a number as an immediate (63 bits, signed),
# a unit.
export fn words_cost w -> n : w~Nat, n~Nat
    w * w

# What an operation on `k` costs (`words_cost` of its words).
export fn number_cost k -> n : k~Nat, n~Nat
    words_cost (numeral_words k)

let WORD = 9223372036854775808

# How many words of 63 bits `k` takes (1 for 0). Counting them divides by
# 2^63 once a word, each division as long as `k`: `number_cost k`.
export fn numeral_words k -> n : k~Nat, n~Nat, n >= 1
    decreasing k
    if k < WORD then 1 else 1 + numeral_words (k / WORD)

# How many bits `k` takes (1 for 0): 63 a word but the last, and the last
# word's own. Counting them costs `number_cost k` and at most 63 halvings
# of a word.
export fn numeral_bits k -> n : k~Nat, n~Nat, n >= 1
    decreasing k
    if k < WORD then word_bits k else 63 + numeral_bits (k / WORD)

fn word_bits k -> n : k~Nat, n~Nat, n >= 1
    decreasing k
    if k < 2 then 1 else 1 + word_bits (k / 2)

# How many words of 63 bits `b` bits take (1 for none).
export fn bits_words b -> n : b~Nat, n~Nat, n >= 1
    decreasing b
    if b <= 63 then 1 else 1 + bits_words (b - 63)

fn bound_sizes bs -> n : bs~List (Name, Term), n~Nat
    match bs
        []                -> 0
        (name, t) :: rest -> len name + size t + bound_sizes rest

# ── Definitions and axioms ───────────────────────────────────────────────────

# A definition: `define-fun-rec`, a group of `define-funs-rec`, or
# `define-fun` (`kind`). `terminates` is the caller's promise that the body
# terminates at every argument of its parameters' sorts, in every
# interpretation of the declared functions, so that the definition has
# exactly one solution. It is trusted only for counterexamples
# (`model.refutes`), which asks it only of `Recursive` definitions;
# `parse` marks none.
export record Def
    name~Name
    params~List (Name, Sort)
    result~Sort
    body~Term
    terminates~Bool
    kind~DefKind

# Whether a definition's body may apply the functions its own command
# defines.
#
# A `Plain` definition (`define-fun`) can't: its body is checked in the
# signature before its command (`check_bodies`), so every function it
# applies is numbered below its own (`plain_bodies`), and `check_command`
# rejects one that isn't alone in its command (`PlainInGroup`). It needs no termination mark: evaluating it unfolds only earlier
# definitions, so it ends whenever they do.
export enum DefKind
    Recursive
    Plain

# A universal formula: `forall vars, body`. Each of `patterns` is a list of
# terms that must all match for E-matching to make an instance.
#
# A pattern's terms may hold a `lambda` (`ckc` writes a function argument
# so, in a pattern of a `forall` about it), never a `let` or a `forall`
# (`smtlib.pattern_term`). A pattern holding a `lambda` is never a trigger:
# nothing here instantiates an axiom by matching one, at any stage.
#
# With `patterns = []` the axiom is still a fact of the problem; it only
# gives E-matching nothing to match, so it is never instantiated that way.
# A later stage may instantiate it at ground terms of its variables' sorts:
# an instance is a consequence, so a proof that uses one is sound. It must
# not be dropped, and a problem holding one is never answered `Invalid`
# unless the model is shown to satisfy it.
#
# `outside` is only how the axiom is written: how many of `body`'s leading
# `=>` premises the text has outside the `forall`, `(=> g (forall xs b))`
# for `forall xs, (=> g b)`. Such a premise has no variable of `xs`, so the
# two say the same; only `smtlib`'s reader and writer read it (`axiom_of`,
# `split`, `w_axiom`, `leaf_fits`, `premise_of`, `w_leaf`).
export record Axiom
    vars~List (Name, Sort)
    body~Term
    patterns~List (List Term)
    outside~Nat

# One step of building a problem, as SMT-LIB writes it.
#
# An assertion may have a name (`(assert (! t :named n))`), for the unsat
# core: the names of assertions that contradict each other. A name is only a
# label: the assertion is a fact or axiom like any other, and no two
# assertions of a context have the same name (`names_fresh`).
export enum Command
    DeclareSort decl       : decl~SortDecl
    DeclareDatatypes ds    : ds~List Datatype
    DeclareFun f           : f~FunDecl
    # `define-fun-rec` or `define-fun` (`single`), or `define-funs-rec`:
    # definitions that may use each other, if they are `Recursive`.
    DefineFuns single defs : single~Bool, defs~List Def
    Assume a name          : a~Axiom, name~Option Name
    Assert t name          : t~Term, name~Option Name

# ── Signatures ───────────────────────────────────────────────────────────────

# Everything declared so far, numbered in order. `values` holds, for each
# datatype, a value of it found when it was declared (`Witness`; see
# "Datatypes with values"): kept so that later declarations need not look
# again.
export record Sig
    sorts~Array SortDecl
    datatypes~Array Datatype
    funs~Array FunDecl
    values~Array Witness

export fn empty_sig -> s : s~Sig
    Sig (array.from []) (array.from []) (array.from []) (array.from [])

# The function a definition declares.
export fn def_fun d -> f : d~Def, f~FunDecl
    FunDecl d.name (list.map (\(_, s) -> s) d.params) d.result Defined

fn def_funs ds -> fs : ds~List Def, fs~List FunDecl
    list.map def_fun ds

# The signature after `c`.
export fn extend sig c -> r : sig~Sig, c~Command, r~Sig
    match c
        DeclareSort d       -> Sig (sig.sorts ++ array.from [d]) sig.datatypes sig.funs sig.values
        DeclareDatatypes ds -> Sig sig.sorts (sig.datatypes ++ array.from ds) sig.funs (sig.values ++ array.from (group_values sig ds))
        DeclareFun f        -> Sig sig.sorts sig.datatypes (sig.funs ++ array.from [f]) sig.values
        DefineFuns _ ds     -> Sig sig.sorts sig.datatypes (sig.funs ++ array.from (def_funs ds)) sig.values
        Assume _ _          -> sig
        Assert _ _          -> sig

# The signature after all of `cs`.
export fn extend_all sig cs -> r : sig~Sig, cs~List Command, r~Sig
    match cs
        []        -> sig
        c :: rest -> extend_all (extend sig c) rest

# ── Problems ─────────────────────────────────────────────────────────────────

# Why a command can't be added: what is wrong, about which sort or head.
export enum Problem
    # A sort not declared, or applied to the wrong number of sorts.
    BadSort s           : s~Sort
    # A datatype without constructors.
    NoCtors d           : d~Datatype
    # A head that can't be applied to arguments of these sorts.
    BadApply head found : head~Head, found~List Sort
    # A variable no binder binds.
    Unbound i           : i~Nat
    # A `let` that binds nothing.
    EmptyLet
    # A constant with parameters.
    ConstantParams f    : f~FunDecl
    # Something of sort `found` where `want` is needed: a fact or axiom
    # that isn't a `Bool`, a definition's body that isn't its result sort.
    Expected want found : want~Sort, found~Sort
    # A pattern without terms.
    NoPattern
    # A datatype with no values: every constructor needs a value of a sort
    # that has none, such as the datatype itself.
    NotWellFounded d    : d~Datatype
    # A datatype Z3 refuses as not well-founded, though it may have values:
    # each constructor holds a datatype of its group not yet shown founded.
    NoBaseCase d        : d~Datatype
    # A datatype in the index of an array in its own fields: there is no
    # such set.
    NotCovariant d      : d~Datatype
    # A name that an assertion before already has.
    NamedTwice n        : n~Name
    # A `Plain` definition that isn't alone in its command.
    PlainInGroup d      : d~Def

# ── Well-formed sorts ────────────────────────────────────────────────────────

# Whether `s` is a sort of `sig`, where `np` parameters may be used.
export transparent fn sort_ok sig np s -> r : sig~Sig, np~Nat, s~Sort, r~Bool
    match s
        Bool        -> True
        Int         -> True
        Seq e       -> sort_ok sig np e
        Arr i v     -> sort_ok sig np i and sort_ok sig np v
        Data d args ->
            d < len sig.datatypes and len args == len sig.datatypes[d].params
                and sorts_ok sig np args
        Unin u args -> u < len sig.sorts and len args == sig.sorts[u].arity and sorts_ok sig np args
        Param k     -> k < np

export transparent fn sorts_ok sig np ss -> r : sig~Sig, np~Nat, ss~List Sort, r~Bool
    match ss
        []        -> True
        s :: rest -> sort_ok sig np s and sorts_ok sig np rest

fn check_sort sig np s -> r : sig~Sig, np~Nat, s~Sort, r~Result Problem Unit
    if sort_ok sig np s then Ok () else Err (BadSort s)

fn check_sorts sig np ss -> r : sig~Sig, np~Nat, ss~List Sort, r~Result Problem Unit
    match ss
        []        -> Ok ()
        s :: rest ->
            do
                check_sort sig np s
                check_sorts sig np rest

# The `k`-th element of `xs` (from 0), if it has one: what is left after
# the first `k`, if `k` is within the length, then its first. `std` has no
# such total access (`drop` requires `k <= len xs`): #1437.
export transparent fn element k xs -> r : k~Nat, xs~List a, r~Option a
    if k <= len xs then list.head (drop k xs) else None

# The element after a list's first is its rest's element one before.
export lemma element_cons x xs k : x~a, xs~List a, k~Nat
    ensures element (k + 1) (x :: xs) == element k xs
    proof
        auto

# `s` with each `Param k` replaced by the `k`-th of `args`.
export fn instantiate args s -> r : args~List Sort, s~Sort, r~Sort
    match s
        Bool      -> Bool
        Int       -> Int
        Seq e     -> Seq (instantiate args e)
        Arr i v   -> Arr (instantiate args i) (instantiate args v)
        Data d ss -> Data d (list.map (instantiate args) ss)
        Unin u ss -> Unin u (list.map (instantiate args) ss)
        Param k   ->
            match element k args
                Some a -> a
                None   -> Param k

# ── Sorts of terms ───────────────────────────────────────────────────────────

# The `k`-th constructor of the `d`-th datatype, if there is one.
export transparent fn ctor sig d k -> r : sig~Sig, d~Nat, k~Nat, r~Option Ctor
    if d < len sig.datatypes then element k sig.datatypes[d].ctors else None

export transparent fn field_sorts fs -> r : fs~List Field, r~List Sort
    match fs
        []        -> []
        f :: rest -> f.sort :: field_sorts rest

# The sort a head gives when applied to arguments of sorts `found`.
export fn apply_sort sig h found -> r : sig~Sig, h~Head, found~List Sort, r~Result Problem Sort
    let bad = Err (BadApply h found)
    match h
        Fun f        ->
            if f < len sig.funs and sig.funs[f].params == found then Ok sig.funs[f].result else bad
        Con d k args ->
            match ctor sig d k
                Some c if sort_ok sig 0 (Data d args)
                    and list.map (instantiate args) (field_sorts c.fields) == found -> Ok (Data d args)
                _ -> bad
        Is d k       ->
            match (ctor sig d k, found)
                (Some _, [Data e _]) if e == d -> Ok Bool
                _ -> bad
        Sel d k j    ->
            match (ctor sig d k, found)
                (Some c, [Data e args]) if e == d ->
                    match element j c.fields
                        Some f -> Ok (instantiate args f.sort)
                        None   -> bad
                _ -> bad
        Num _        -> if found == [] then Ok Int else bad
        Boolean _    -> if found == [] then Ok Bool else bad
        ConstArr s   ->
            match s
                Arr _ v if sort_ok sig 0 s and found == [v] -> Ok s
                _ -> bad
        EmptySeq s   ->
            match s
                Seq _ if sort_ok sig 0 s and found == [] -> Ok s
                _ -> bad
        Prim op      ->
            match prim_sort op found
                Some s -> Ok s
                None   -> bad

# The sort a built-in operation gives for arguments of sorts `found`.
export transparent fn prim_sort op found -> r : op~Op, found~List Sort, r~Option Sort
    match op
        Not        -> if found == [Bool] then Some Bool else None
        And        -> if len found >= 2 and list.all (\s -> s == Bool) found then Some Bool else None
        Or         -> if len found >= 2 and list.all (\s -> s == Bool) found then Some Bool else None
        Implies    -> if found == [Bool, Bool] then Some Bool else None
        Ite        ->
            match found
                [c, a, b] if c == Bool and a == b -> Some a
                _ -> None
        Eq         ->
            match found
                [a, b] if a == b -> Some Bool
                _ -> None
        Add        -> if len found >= 2 and list.all (\s -> s == Int) found then Some Int else None
        Sub        -> int2 found Int
        Mul        -> int2 found Int
        Div        -> int2 found Int
        Mod        -> int2 found Int
        Neg        -> if found == [Int] then Some Int else None
        Abs        -> if found == [Int] then Some Int else None
        Lt         -> int2 found Bool
        Le         -> int2 found Bool
        Gt         -> int2 found Bool
        Ge         -> int2 found Bool
        Select     ->
            match found
                [Arr i v, j] if i == j -> Some v
                _ -> None
        Store      ->
            match found
                [Arr i v, j, w] if i == j and v == w -> Some (Arr i v)
                _ -> None
        MapAdd     ->
            match found
                [Arr i v, Arr j w] if i == j and v == Int and w == Int -> Some (Arr i Int)
                _ -> None
        SeqLen     ->
            match found
                [Seq _] -> Some Int
                _       -> None
        SeqNth     ->
            match found
                [Seq e, i] if i == Int -> Some e
                _ -> None
        SeqUnit    ->
            match found
                [e] -> Some (Seq e)
                _   -> None
        SeqConcat  ->
            match found
                Seq e :: rest if rest != [] and list.all (\s -> s == Seq e) rest -> Some (Seq e)
                _ -> None
        SeqExtract ->
            match found
                [Seq e, i, n] if i == Int and n == Int -> Some (Seq e)
                _ -> None

export transparent fn int2 found r -> s : found~List Sort, r~Sort, s~Option Sort
    if found == [Int, Int] then Some r else None

# The sort of `t` in `sig`, where `env` gives the sorts of the bound
# variables (`Var 0` first).
export fn sort_of sig env t -> r : sig~Sig, env~List Sort, t~Term, r~Result Problem Sort
    match t
        Var i          ->
            match element i env
                Some s -> Ok s
                None   -> Err (Unbound i)
        App h args     ->
            do
                found <- sorts_of sig env args
                apply_sort sig h found
        Let binds body ->
            if binds == []
                Err EmptyLet
            else
                do
                    ss <- bound_sorts sig env binds
                    sort_of sig (list.reverse ss ++ env) body
        Lam _ s body   ->
            do
                check_sort sig 0 s
                b <- sort_of sig (s :: env) body
                Ok (Arr s b)
        All vs body ps ->
            do
                check_sorts sig 0 (var_sorts vs)
                let inner = binder_env vs ++ env
                b <- sort_of sig inner body
                if b != Bool
                    Err (Expected Bool b)
                else
                    do
                        check_patterns sig inner ps
                        Ok Bool

export fn sorts_of sig env ts -> r : sig~Sig, env~List Sort, ts~List Term, r~Result Problem (List Sort)
    match ts
        []        -> Ok []
        t :: rest ->
            do
                s <- sort_of sig env t
                ss <- sorts_of sig env rest
                Ok (s :: ss)

fn bound_sorts sig env bs -> r : sig~Sig, env~List Sort, bs~List (Name, Term), r~Result Problem (List Sort)
    match bs
        []             -> Ok []
        (_, t) :: rest ->
            do
                s <- sort_of sig env t
                ss <- bound_sorts sig env rest
                Ok (s :: ss)

# What `sort_of sig env t` costs, as a bound up to a constant factor: a
# unit per node, and per application what `apply_sort` looks at, compares
# and builds (`apply_cost`); a variable's index (finding it in `env`), a
# `let`'s bindings (extending `env`), a `lambda`'s sort (checking it). Found
# by finding the sorts as `sort_of` does, which costs no more than this.
export fn sort_cost sig env t -> n : sig~Sig, env~List Sort, t~Term, n~Nat
    (sorted sig env t).cost

# A term's sort (`sort_of`'s, `sorted` says) with what finding it cost
# (`sort_cost`'s, which is defined as this).
export record Sorted
    sort~Result Problem Sort
    cost~Nat

record SortedAll
    sorts~Result Problem (List Sort)
    cost~Nat

export fn sorted sig env t -> r : sig~Sig, env~List Sort, t~Term, r~Sorted, r.sort == sort_of sig env t
    match t
        Var i          ->
            match element i env
                Some s -> Sorted (Ok s) (1 + i)
                None   -> Sorted (Err (Unbound i)) (1 + i)
        App h args     ->
            let ss = sorted_all sig env args
            match ss.sorts
                Ok found -> Sorted (apply_sort sig h found) (1 + ss.cost + apply_cost sig h found)
                Err e    -> Sorted (Err e) (1 + ss.cost)
        Let binds body ->
            if binds == []
                Sorted (Err EmptyLet) 1
            else
                let bs = sorted_binds sig env binds
                match bs.sorts
                    Ok ss ->
                        let b = sorted sig (list.reverse ss ++ env) body
                        Sorted b.sort (1 + len binds + bs.cost + b.cost)
                    Err e -> Sorted (Err e) (1 + bs.cost)
        Lam _ s body   ->
            let checking = 1 + sort_size s
            match check_sort sig 0 s
                Ok _  ->
                    let b = sorted sig (s :: env) body
                    match b.sort
                        Ok bs -> Sorted (Ok (Arr s bs)) (checking + b.cost)
                        Err e -> Sorted (Err e) (checking + b.cost)
                Err e -> Sorted (Err e) checking
        All vs body ps ->
            let checking = 1 + vars_size vs
            match check_sorts sig 0 (var_sorts vs)
                Ok _  ->
                    let inner = binder_env vs ++ env
                    let b = sorted sig inner body
                    match b.sort
                        Ok bs ->
                            if bs != Bool
                                Sorted (Err (Expected Bool bs)) (checking + b.cost)
                            else
                                let p = sorted_patterns sig inner ps
                                match p.ok
                                    Ok _  -> Sorted (Ok Bool) (checking + b.cost + p.cost)
                                    Err e -> Sorted (Err e) (checking + b.cost + p.cost)
                        Err e -> Sorted (Err e) (checking + b.cost)
                Err e -> Sorted (Err e) checking

fn sorted_all sig env ts -> r : sig~Sig, env~List Sort, ts~List Term, r~SortedAll, r.sorts == sorts_of sig env ts
    match ts
        []        -> SortedAll (Ok []) 0
        t :: rest ->
            let a = sorted sig env t
            match a.sort
                Ok s  ->
                    let more = sorted_all sig env rest
                    match more.sorts
                        Ok ss -> SortedAll (Ok (s :: ss)) (a.cost + more.cost)
                        Err e -> SortedAll (Err e) (a.cost + more.cost)
                Err e -> SortedAll (Err e) a.cost

record Checked
    ok~Result Problem Unit
    cost~Nat

fn sorted_patterns sig env ps -> r : sig~Sig, env~List Sort, ps~List (List Term), r~Checked, r.ok == check_patterns sig env ps
    match ps
        []        -> Checked (Ok ()) 0
        p :: rest ->
            if p == []
                Checked (Err NoPattern) 1
            else
                let a = sorted_all sig env p
                match a.sorts
                    Ok _  ->
                        let more = sorted_patterns sig env rest
                        Checked more.ok (1 + a.cost + more.cost)
                    Err e -> Checked (Err e) (1 + a.cost)

fn sorted_binds sig env bs -> r : sig~Sig, env~List Sort, bs~List (Name, Term), r~SortedAll,
                                  r.sorts == bound_sorts sig env bs
    match bs
        []             -> SortedAll (Ok []) 0
        (_, t) :: rest ->
            let a = sorted sig env t
            match a.sort
                Ok s  ->
                    let more = sorted_binds sig env rest
                    match more.sorts
                        Ok ss -> SortedAll (Ok (s :: ss)) (a.cost + more.cost)
                        Err e -> SortedAll (Err e) (a.cost + more.cost)
                Err e -> SortedAll (Err e) a.cost

# What `apply_sort sig h found` costs: a unit; the sorts `found` (compared
# with those the head wants); for a constructor, finding it (`k`), checking
# its sort's arguments, and its fields' sorts instantiated with them (each
# field's size times the arguments'); for a selector, finding it and its
# field's sort instantiated; for a constant array or an empty sequence,
# checking its sort.
export fn apply_cost sig h found -> n : sig~Sig, h~Head, found~List Sort, n~Nat
    let compared = sort_sizes found
    match h
        Con d k args ->
            let fields = match ctor sig d k
                Some c -> field_sizes c.fields
                None   -> 0
            1 + k + compared + sort_sizes args + fields * (1 + sort_sizes args)
        Is _ k       -> 1 + k + compared
        Sel d k j    ->
            let field = match ctor sig d k
                Some c ->
                    match element j c.fields
                        Some f -> sort_size f.sort
                        None   -> 0
                None   -> 0
            1 + k + j + compared + field * (1 + compared)
        ConstArr s   -> 1 + 2 * sort_size s + compared
        EmptySeq s   -> 1 + sort_size s + compared
        _            -> 1 + compared

fn field_sizes fs -> n : fs~List Field, n~Nat
    match fs
        []        -> 0
        f :: rest -> 1 + sort_size f.sort + field_sizes rest

# Whether `t` has sort `want` in `sig` and `env`.
export fn check_term sig env t want -> r : sig~Sig, env~List Sort, t~Term, want~Sort, r~Result Problem Unit
    do
        s <- sort_of sig env t
        if s == want then Ok () else Err (Expected want s)

# ── Well-formed commands ─────────────────────────────────────────────────────

export transparent fn var_sorts vs -> r : vs~List (Name, Sort), r~List Sort
    match vs
        []             -> []
        (_, s) :: rest -> s :: var_sorts rest

# The environment of a binder list's body: the last variable is `Var 0`.
export fn binder_env vs -> r : vs~List (Name, Sort), r~List Sort
    list.reverse (var_sorts vs)

fn check_ctors sig np cs -> r : sig~Sig, np~Nat, cs~List Ctor, r~Result Problem Unit
    match cs
        []        -> Ok ()
        c :: rest ->
            do
                check_sorts sig np (field_sorts c.fields)
                check_ctors sig np rest

fn check_datatypes sig ds -> r : sig~Sig, ds~List Datatype, r~Result Problem Unit
    match ds
        []        -> Ok ()
        d :: rest ->
            if d.ctors == []
                Err (NoCtors d)
            else
                do
                    check_ctors sig (len d.params) d.ctors
                    check_datatypes sig rest

fn check_sigs sig ds -> r : sig~Sig, ds~List Def, r~Result Problem Unit
    match ds
        []        -> Ok ()
        d :: rest ->
            do
                check_sorts sig 0 (var_sorts d.params)
                check_sort sig 0 d.result
                check_sigs sig rest

# Each body checked where it may be: in `big`, which declares the
# definitions too, or in `sig`, which doesn't, for a `Plain` one.
fn check_bodies sig big ds -> r : sig~Sig, big~Sig, ds~List Def, r~Result Problem Unit
    match ds
        []        -> Ok ()
        d :: rest ->
            do
                check_term (body_sig sig big d) (binder_env d.params) d.body d.result
                check_bodies sig big rest

# Where `d`'s body is checked: `big`, or `sig` if it is `Plain`.
fn body_sig sig big d -> r : sig~Sig, big~Sig, d~Def, r~Sig
    match d.kind
        Recursive -> big
        Plain     -> sig

fn check_patterns sig env ps -> r : sig~Sig, env~List Sort, ps~List (List Term), r~Result Problem Unit
    match ps
        []        -> Ok ()
        p :: rest ->
            if p == []
                Err NoPattern
            else
                do
                    sorts_of sig env p
                    check_patterns sig env rest

# ── Datatypes with values ────────────────────────────────────────────────────
# Every sort must have a value (SMT-LIB 2.6, §5.3: a structure's domains are
# non-empty). `check_values` asks two things of the datatypes one
# `declare-datatypes` declares (the group).
#
# 1. **Each has a value, shown by one.** A datatype is accepted only with a
#    `Witness`: a value built from its constructors, in which its
#    parameters may stand for values of the sorts they will be. `fits`
#    checks a witness against the datatype's sort, by structure alone, and
#    that check is what acceptance rests on: whatever the search below
#    does, a datatype is accepted only if `fits` holds of the witness it
#    found, so a sort with no values can't be accepted.
#
#    The search: whether `(D a1 … an)` has a value depends only on which
#    of `a1 … an` do. So it looks for a witness for each pair (`Shape`) of
#    a datatype that can be reached from the group and a choice of which of
#    its parameters have values: rounds, each adding every shape with a
#    constructor whose fields all have witnesses from the shapes found so
#    far, until a round adds none. That is the least fixed point of "has a
#    value"; each round takes shapes out of the finite list of those not
#    yet found, so the rounds end (`decreasing` on that list).
#
# 2. **None is in an array's index in its own group**: a datatype of the
#    group may not occur in the index sort of an array in the group's
#    fields, written there or reached through a parameter of a datatype
#    that puts it there; this is refused whatever the array's values are.
#    With arrays as all functions (the standard interpretation), most such
#    types are no set at all: `T = mk (Array T Int)` would need as many
#    values as functions from `T` to `Int` (Cantor). A few have one, such as
#    `T = mk (Array T Unit)`, which Z3 refuses too; the rule doesn't look at
#    the array's values. In an array's values or in a sequence, a datatype
#    is a tree with many branches, which exists. A datatype counts only
#    where it is used: not as an argument of an uninterpreted sort
#    constructor (its interpretation may ignore it), nor at a parameter its
#    datatype never uses (`P A = p` holds no `A`), for the same reason.
#
#    Z3 (5.3.3) looks only at what is written in a group's own fields: it
#    refuses `T` written in an index even where it isn't used
#    (`Array (P T) Int`, `Array (U T) Int`), which the reader refuses too
#    (`smtlib`, co-variance), and accepts `T` reached through an earlier
#    datatype's parameter (`W Int T` where `W` puts its second parameter in
#    an index), which has no set of values and which this check refuses.
#
# The reader also refuses what Z3 refuses as not well-founded (`unfounded`,
# below), such as `T = mk (Seq T)`, which has `(mk [])`. Z3 accepts
# `D = K (B D)` for `B A = b A`, which has no values; this check refuses
# it.

# A value of a sort in which parameters may stand: `true`, `0`, the empty
# sequence, an uninterpreted sort's first element, the constant array of a
# value, parameter `k`'s value, constructor `k` applied to fields, or the
# witness kept for datatype `e` (declared in an earlier command) at the
# arguments' values.
export enum Witness
    WTrue
    WZero
    WEmpty
    WElement
    WConst v      : v~Witness
    WParam k      : k~Nat
    WCon k fields : k~Nat, fields~List Witness
    WOf e args    : e~Nat, args~List Witness

# Whether `w` is a value of sort `s` of `sig`, whatever values the
# parameters below `np` stand for, where the datatypes numbered below
# `first` were accepted before. This is the statement acceptance rests on:
# a datatype with a witness that fits its sort has a value for every choice
# of values for its parameters. `WOf e ws` fits `(e args)` when `e` was
# accepted before and each of `ws` fits its argument: `e`'s kept witness
# fitted `e`'s sort when it was accepted (`check_values`, for every
# `declare-datatypes` of a `Context`), so it fits at these arguments.
export fn fits sig first np w s -> r : sig~Sig, first~Nat, np~Nat, w~Witness, s~Sort, r~Bool
    match (w, s)
        (WTrue, Bool)            -> True
        (WZero, Int)             -> True
        (WEmpty, Seq _)          -> True
        (WElement, Unin _ _)     -> True
        (WConst v, Arr _ e)      -> fits sig first np v e
        (WParam k, Param j)      -> k == j and k < np
        (WCon k fs, Data d args) ->
            match ctor sig d k
                Some c ->
                    len args == len sig.datatypes[d].params
                        and fits_all sig first np fs (list.map (instantiate args) (field_sorts c.fields))
                None   -> False
        (WOf e ws, Data d args)  ->
            e == d and e < first and e < len sig.datatypes
                and len args == len sig.datatypes[e].params and fits_all sig first np ws args
        _                        -> False

export fn fits_all sig first np ws ss -> r : sig~Sig, first~Nat, np~Nat, ws~List Witness, ss~List Sort, r~Bool
    match (ws, ss)
        ([], [])           -> True
        (w :: wr, s :: sr) -> fits sig first np w s and fits_all sig first np wr sr
        _                  -> False

# ── Lists that shrink ────────────────────────────────────────────────────────

# `xs` sorted by `f`: those it gives something for, with what, and the
# rest.
record Picked a b : a~Type, b~Type
    got~List (a, b)
    left~List a

fn pick f xs -> r : f~(a -> Option b), xs~List a, r~Picked a b
    match xs
        []        -> Picked [] []
        x :: rest ->
            let p = pick f rest
            match f x
                Some y -> Picked ((x, y) :: p.got) p.left
                None   -> Picked p.got (x :: p.left)

# Every element goes one way or the other: when something is picked, fewer
# are left.
lemma pick_length f xs : f~(a -> Option b), xs~List a
    ensures len (pick f xs).got + len (pick f xs).left == len xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have pick_length f rest

# ── The search for witnesses ─────────────────────────────────────────────────

# A datatype, and whether each of its parameters has a value.
type Shape = sh~(Nat, List Bool)

# Whether `xs` is at most `ys`, place by place (`False` before `True`).
fn at_most xs ys -> r : xs~List Bool, ys~List Bool, r~Bool
    match (xs, ys)
        ([], [])           -> True
        (x :: xr, y :: yr) -> (not x or y) and at_most xr yr
        _                  -> False

# A witness found for `e` with parameters `bits` or fewer having values.
fn found_in found e bits -> r : found~List (Shape, Witness), e~Nat, bits~List Bool, r~Option Witness
    match found
        []                  -> None
        ((d, b), w) :: rest -> if d == e and at_most b bits then Some w else found_in rest e bits

# `w` with parameter `j` replaced by the `j`-th of `args`.
fn subst w args -> r : w~Witness, args~List Witness, r~Witness
    match w
        WConst v  -> WConst (subst v args)
        WParam j  ->
            match element j args
                Some a -> a
                None   -> WParam j
        WCon k fs -> WCon k (subst_all fs args)
        WOf e ws  -> WOf e (subst_all ws args)
        other     -> other

fn subst_all ws args -> r : ws~List Witness, args~List Witness, r~List Witness
    match ws
        []        -> []
        w :: rest -> subst w args :: subst_all rest args

# A witness for `s`, from the shapes found, where parameter `k` has one if
# `bits` says so.
fn witness stored first found bits s -> r : stored~Array Witness, first~Nat, found~List (Shape, Witness), bits~List Bool, s~Sort, r~Option Witness
    match s
        Bool        -> Some WTrue
        Int         -> Some WZero
        Seq _       -> Some WEmpty
        Unin _ _    -> Some WElement
        Arr _ v     ->
            match witness stored first found bits v
                Some w -> Some (WConst w)
                None   -> None
        Param k     ->
            match element k bits
                Some True -> Some (WParam k)
                _         -> None
        Data e args ->
            let ws = witnesses stored first found bits args
            match all_some ws
                Some vs if e < first and e < len stored -> Some (WOf e vs)
                _ ->
                    match found_in found e (have_all ws)
                        Some w -> Some (subst w (or_params ws))
                        None   -> None

fn witnesses stored first found bits ss -> r : stored~Array Witness, first~Nat, found~List (Shape, Witness), bits~List Bool, ss~List Sort, r~List (Option Witness)
    match ss
        []        -> []
        s :: rest -> witness stored first found bits s :: witnesses stored first found bits rest

fn have_all ws -> r : ws~List (Option Witness), r~List Bool
    match ws
        []             -> []
        Some _ :: rest -> True :: have_all rest
        None :: rest   -> False :: have_all rest

# The witnesses, with a parameter standing where there is none (only where
# `found_for` chose a witness that doesn't use it).
fn or_params ws -> r : ws~List (Option Witness), r~List Witness
    match ws
        []             -> []
        Some w :: rest -> w :: or_params rest
        None :: rest   -> WParam 0 :: or_params rest

fn all_some ws -> r : ws~List (Option Witness), r~Option (List Witness)
    match ws
        []             -> Some []
        Some w :: rest ->
            match all_some rest
                Some vs -> Some (w :: vs)
                None    -> None
        None :: _      -> None

# A witness for the shape: its first constructor whose fields all have one.
fn shape_witness sig first found sh -> r : sig~Sig, first~Nat, found~List (Shape, Witness), sh~Shape, r~Option Witness
    let (e, bits) = sh
    if e < len sig.datatypes then ctor_witness sig.values first found bits sig.datatypes[e].ctors 0 else None

fn ctor_witness stored first found bits cs k -> r : stored~Array Witness, first~Nat, found~List (Shape, Witness),
                                                    bits~List Bool, cs~List Ctor, k~Nat, r~Option Witness
    match cs
        []        -> None
        c :: rest ->
            match all_some (witnesses stored first found bits (field_sorts c.fields))
                Some ws -> Some (WCon k ws)
                None    -> ctor_witness stored first found bits rest (k + 1)

# One pass over `todo`, in order: each shape with a witness from those
# found so far (this pass's included) is found.
fn sweep sig first found todo -> r : sig~Sig, first~Nat, found~List (Shape, Witness), todo~List Shape,
                                     r~Picked Shape Witness
    match todo
        []        -> Picked [] []
        x :: rest ->
            match shape_witness sig first found x
                Some w ->
                    let p = sweep sig first (found ++ [(x, w)]) rest
                    Picked ((x, w) :: p.got) p.left
                None   ->
                    let p = sweep sig first found rest
                    Picked p.got (x :: p.left)

lemma sweep_length sig first found todo : sig~Sig, first~Nat, found~List (Shape, Witness), todo~List Shape
    ensures len (sweep sig first found todo).got + len (sweep sig first found todo).left
        == len todo
    proof
        match todo
            []        -> auto
            x :: rest ->
                match shape_witness sig first found x
                    Some w -> have sweep_length sig first (found ++ [(x, w)]) rest
                    None   -> have sweep_length sig first found rest

# The least fixed point: passes over the shapes not yet found, until a pass
# finds none. A pass that finds one leaves fewer (`sweep_length`).
fn fixed sig first found todo -> r : sig~Sig, first~Nat, found~List (Shape, Witness), todo~List Shape,
                                     r~List (Shape, Witness)
    decreasing len todo
    let next = sweep sig first found todo
    have sweep_length sig first found todo
    match next.got
        []        -> found
        x :: more ->
            have len next.got == 1 + len more
            fixed sig first (found ++ next.got) next.left

# ── The shapes to search ─────────────────────────────────────────────────────

fn ctors_fields cs -> r : cs~List Ctor, r~List Sort
    match cs
        []        -> []
        c :: rest -> field_sorts c.fields ++ ctors_fields rest

fn fields_of sig e -> r : sig~Sig, e~Nat, r~List Sort
    if e < len sig.datatypes then ctors_fields sig.datatypes[e].ctors else []

# `count` numbers from `i`.
fn upto count i -> r : count~Nat, i~Nat, r~List Nat
    if count == 0 then [] else i :: upto (count - 1) (i + 1)

# Every choice of `True` and `False` for places `k` to `k + n - 1`, with
# `False` only at the places in `opens`.
fn choices opens k n -> r : opens~List Nat, k~Nat, n~Nat, r~List (List Bool)
    if n == 0
        [[]]
    else
        let rest = choices opens (k + 1) (n - 1)
        let with_true = list.map (\c -> True :: c) rest
        if contains opens k then with_true ++ list.map (\c -> False :: c) rest else with_true

# Whether `s` might be without a value: it mentions a datatype of the group
# (numbered `first` or after), or a parameter at a place of `x` in `opens`.
fn may_lack first opens x s -> r : first~Nat, opens~(Nat -> Nat -> Bool), x~Nat, s~Sort, r~Bool
    match s
        Bool        -> False
        Int         -> False
        Seq e       -> may_lack first opens x e
        Arr i v     -> may_lack first opens x i or may_lack first opens x v
        Data e args -> e >= first or any_may_lack first opens x args
        Unin _ args -> any_may_lack first opens x args
        Param k     -> opens x k

fn any_may_lack first opens x ss -> r : first~Nat, opens~(Nat -> Nat -> Bool), x~Nat, ss~List Sort, r~Bool
    match ss
        []        -> False
        s :: rest -> may_lack first opens x s or any_may_lack first opens x rest

# The places in `s` (a field of `x`) where a datatype is applied to an
# argument that might be without a value.
fn opened_in first opens x s -> r : first~Nat, opens~(Nat -> Nat -> Bool), x~Nat, s~Sort, r~List Place
    match s
        Bool        -> []
        Int         -> []
        Seq y       -> opened_in first opens x y
        Arr i v     -> opened_in first opens x i ++ opened_in first opens x v
        Data d args -> lacking first opens x d args 0 ++ all_opened_in first opens x args
        Unin _ args -> all_opened_in first opens x args
        Param _     -> []

fn all_opened_in first opens x ss -> r : first~Nat, opens~(Nat -> Nat -> Bool), x~Nat, ss~List Sort, r~List Place
    match ss
        []        -> []
        s :: rest -> opened_in first opens x s ++ all_opened_in first opens x rest

fn lacking first opens x d args k -> r : first~Nat, opens~(Nat -> Nat -> Bool), x~Nat, d~Nat, args~List Sort, k~Nat,
                                         r~List Place
    match args
        []        -> []
        a :: rest -> (if may_lack first opens x a then [(d, k)] else []) ++ lacking first opens x d rest (k + 1)

fn opened_by sig first opens xs -> r : sig~Sig, first~Nat, opens~(Nat -> Nat -> Bool), xs~List Nat, r~List Place
    match xs
        []        -> []
        x :: rest -> all_opened_in first opens x (fields_of sig x) ++ opened_by sig first opens rest

fn place_in ps pl -> r : ps~List Place, pl~Place, r~Option Unit
    if contains ps pl then Some () else None

# The places where an argument might be without a value: the least fixed
# point, starting from none (every parameter of the group's datatypes has
# a value), by rounds that scan the fields of the group and of the
# datatypes with such a place, and take what they open from `rest` (the
# places not yet found). Only through these can a datatype be needed with
# fewer than all its parameters having values.
fn opens_fixed sig first group known owners rest -> r : sig~Sig, first~Nat, group~List Nat, known~Known,
                                                        owners~List Nat, rest~List Place, r~Known
    decreasing len rest
    let opened = opened_by sig first (place_set known) (group ++ owners)
    let next = pick (place_in opened) rest
    have pick_length (place_in opened) rest
    match next.got
        []        -> known
        x :: more ->
            have len next.got == 1 + len more
            let found = list.keys next.got
            opens_fixed sig first group (add_places known found) (owners ++ list.keys found) next.left

fn open_places sig first group -> r : sig~Sig, first~Nat, group~List Nat, r~Known
    opens_fixed sig first group (no_places sig) [] (all_places sig (upto (len sig.datatypes) 0))

# The datatypes before `first` among `es` with a place found.
fn owners opens first es -> r : opens~Known, first~Nat, es~List Nat, r~List Nat
    match es
        []        -> []
        e :: rest -> if e < first and opens_of opens e != [] then e :: owners opens first rest else owners opens first rest

fn opens_of opens e -> r : opens~Known, e~Nat, r~List Nat
    if e < len opens then opens[e] else []

# The shapes to search for `es`: each with every parameter having a value,
# and with fewer only at the places where an argument might have none.
fn shapes_of sig opens es -> r : sig~Sig, opens~Known, es~List Nat, r~List Shape
    match es
        []        -> []
        e :: rest ->
            let n = if e < len sig.datatypes then len sig.datatypes[e].params else 0
            list.map (\b -> (e, b)) (choices (opens_of opens e) 0 n) ++ shapes_of sig opens rest

# ── Arrays' indices ──────────────────────────────────────────────────────────
# Computed over every datatype of the signature, with nothing left out.

# A place: datatype `e`'s `k`-th parameter.
type Place = pl~(Nat, Nat)

# Places found, kept by datatype: `known[e]` holds the parameters of `e`
# found (a datatype outside the array has none).
type Known = k~Array (List Nat)

fn known_has known e k -> r : known~Known, e~Nat, k~Nat, r~Bool
    e < len known and contains known[e] k

fn known_add known pl -> r : known~Known, pl~Place, r~Known
    let (e, k) = pl
    if e < len known then array.set known e (k :: known[e]) else known

# One pass over `todo`, in order: each place that `test` accepts, given the
# places found so far (this pass's included), is found.
fn sweep_places test known todo -> r : test~(Known -> Place -> Bool), known~Known, todo~List Place, r~Picked Place Unit
    match todo
        []        -> Picked [] []
        x :: rest ->
            if test known x
                let p = sweep_places test (known_add known x) rest
                Picked ((x, ()) :: p.got) p.left
            else
                let p = sweep_places test known rest
                Picked p.got (x :: p.left)

lemma sweep_places_length test known todo : test~(Known -> Place -> Bool), known~Known, todo~List Place
    ensures len (sweep_places test known todo).got + len (sweep_places test known todo).left
        == len todo
    proof
        match todo
            []        -> auto
            x :: rest ->
                if test known x
                    have sweep_places_length test (known_add known x) rest
                else
                    have sweep_places_length test known rest

fn add_places known ps -> r : known~Known, ps~List Place, r~Known
    match ps
        []        -> known
        p :: rest -> add_places (known_add known p) rest

# The least fixed point of `test` over `rest`: passes until one finds none.
fn places_fixed test known rest -> r : test~(Known -> Place -> Bool), known~Known, rest~List Place, r~Known
    decreasing len rest
    let next = sweep_places test known rest
    have sweep_places_length test known rest
    match next.got
        []        -> known
        x :: more ->
            have len next.got == 1 + len more
            places_fixed test (add_places known (list.keys next.got)) next.left

fn no_places sig -> r : sig~Sig, r~Known
    array.repeat (len sig.datatypes) []

# Whether parameter `j` occurs in `s`, where `used` says which places of
# datatypes use their parameter (occur in its fields). An uninterpreted
# sort's arguments don't count: its interpretation may ignore them.
fn param_occurs used s j -> r : used~(Nat -> Nat -> Bool), s~Sort, j~Nat, r~Bool
    match s
        Bool        -> False
        Int         -> False
        Seq e       -> param_occurs used e j
        Arr i v     -> param_occurs used i j or param_occurs used v j
        Data e args -> args_occur used e args j 0
        Unin _ _    -> False
        Param k     -> k == j

fn args_occur used e args j k -> r : used~(Nat -> Nat -> Bool), e~Nat, args~List Sort, j~Nat, k~Nat, r~Bool
    match args
        []        -> False
        a :: rest -> (used e k and param_occurs used a j) or args_occur used e rest j (k + 1)

# Whether parameter `j` is in an array's index in `s` (`inside`: `s` itself
# is), where `index` says which places put their parameter in one.
fn param_in_index used index s j inside -> r : used~(Nat -> Nat -> Bool), index~(Nat -> Nat -> Bool), s~Sort, j~Nat,
                                               inside~Bool, r~Bool
    match s
        Bool        -> False
        Int         -> False
        Seq e       -> param_in_index used index e j inside
        Arr i v     -> param_in_index used index i j True or param_in_index used index v j inside
        Data e args -> args_in_index used index e args j 0 inside
        Unin _ _    -> False
        Param k     -> inside and k == j

fn args_in_index used index e args j k inside -> r : used~(Nat -> Nat -> Bool), index~(Nat -> Nat -> Bool), e~Nat,
                                                     args~List Sort, j~Nat, k~Nat, inside~Bool, r~Bool
    match args
        []        -> False
        a :: rest ->
            (used e k and param_in_index used index a j (inside or index e k))
                or args_in_index used index e rest j (k + 1) inside

# Whether a datatype of `group` is in an array's index in `s`.
fn group_in_index used index group s inside -> r : used~(Nat -> Nat -> Bool), index~(Nat -> Nat -> Bool),
                                                   group~List Nat, s~Sort, inside~Bool, r~Bool
    match s
        Bool        -> False
        Int         -> False
        Seq e       -> group_in_index used index group e inside
        Arr i v     -> group_in_index used index group i True or group_in_index used index group v inside
        Data e args -> (inside and contains group e) or group_args used index group e args 0 inside
        Unin _ _    -> False
        Param _     -> False

fn group_args used index group e args k inside -> r : used~(Nat -> Nat -> Bool), index~(Nat -> Nat -> Bool),
                                                      group~List Nat, e~Nat, args~List Sort, k~Nat, inside~Bool, r~Bool
    match args
        []        -> False
        a :: rest ->
            (used e k and group_in_index used index group a (inside or index e k))
                or group_args used index group e rest (k + 1) inside

fn all_places sig es -> r : sig~Sig, es~List Nat, r~List Place
    match es
        []        -> []
        e :: rest ->
            let n = if e < len sig.datatypes then len sig.datatypes[e].params else 0
            list.map (\k -> (e, k)) (upto n 0) ++ all_places sig rest

fn place_set known -> f : known~Known, f~(Nat -> Nat -> Bool)
    \e k -> known_has known e k

fn occurs_somewhere used ss j -> r : used~(Nat -> Nat -> Bool), ss~List Sort, j~Nat, r~Bool
    match ss
        []        -> False
        s :: rest -> param_occurs used s j or occurs_somewhere used rest j

fn is_used sig found pl -> r : sig~Sig, found~Known, pl~Place, r~Bool
    let (e, k) = pl
    occurs_somewhere (place_set found) (fields_of sig e) k

# The places whose datatype uses its parameter: the least fixed point.
fn used_places sig places -> r : sig~Sig, places~List Place, r~Known
    places_fixed (is_used sig) (no_places sig) places

fn in_index_somewhere used index ss j -> r : used~(Nat -> Nat -> Bool), index~(Nat -> Nat -> Bool), ss~List Sort,
                                             j~Nat, r~Bool
    match ss
        []        -> False
        s :: rest -> param_in_index used index s j False or in_index_somewhere used index rest j

fn is_in sig used found pl -> r : sig~Sig, used~Known, found~Known, pl~Place, r~Bool
    let (e, k) = pl
    in_index_somewhere (place_set used) (place_set found) (fields_of sig e) k

# The places whose parameter is in an array's index: the least fixed point.
fn index_places sig used places -> r : sig~Sig, used~Known, places~List Place, r~Known
    places_fixed (is_in sig used) (no_places sig) places

# The first of `ds` (numbered from `first`) with a datatype of its group in
# an array's index in a field, over every datatype of `sig`.
fn in_index_check sig first ds -> r : sig~Sig, first~Nat, ds~List Datatype, r~Option Datatype
    let group = upto (len ds) first
    let places = all_places sig (upto (len sig.datatypes) 0)
    let used = used_places sig places
    let index = index_places sig used places
    first_in_index (place_set used) (place_set index) group ds

fn first_in_index used index group ds -> r : used~(Nat -> Nat -> Bool), index~(Nat -> Nat -> Bool), group~List Nat,
                                             ds~List Datatype, r~Option Datatype
    match ds
        []        -> None
        d :: rest ->
            if any_group_in_index used index group (ctors_fields d.ctors)
                Some d
            else
                first_in_index used index group rest

fn any_group_in_index used index group ss -> r : used~(Nat -> Nat -> Bool), index~(Nat -> Nat -> Bool),
                                                 group~List Nat, ss~List Sort, r~Bool
    match ss
        []        -> False
        s :: rest -> group_in_index used index group s False or any_group_in_index used index group rest

# ── The check ────────────────────────────────────────────────────────────────

fn trues n -> r : n~Nat, r~List Bool
    if n == 0 then [] else True :: trues (n - 1)

export fn params_of count i -> r : count~Nat, i~Nat, r~List Sort
    if count == 0 then [] else Param i :: params_of (count - 1) (i + 1)

# having values; `WTrue` (which fits no datatype) where none was found.
export fn group_values sig ds -> r : sig~Sig, ds~List Datatype, r~List Witness
    let first = len sig.datatypes
    let big = Sig sig.sorts (sig.datatypes ++ array.from ds) sig.funs sig.values
    let group = upto (len ds) first
    let opens = open_places big first group
    let reach = group ++ owners opens first (upto first 0)
    let found = fixed big first [] (shapes_of big opens (list.reverse reach))
    each_value big.values first found ds 0

fn each_value stored first found ds i -> r : stored~Array Witness, first~Nat, found~List (Shape, Witness),
                                             ds~List Datatype, i~Nat, r~List Witness
    match ds
        []        -> []
        d :: rest ->
            let w =
                match found_in found (first + i) (trues (len d.params))
                    Some x -> x
                    None   -> WTrue
            w :: each_value stored first found rest (i + 1)

# Whether `ds`, the datatypes of `sig` numbered from `first` (`sig` is the
# signature after them), each have a value and are in no array's index in
# their group's fields. Acceptance rests on `fits` of the kept witness.
fn check_values sig first ds -> r : sig~Sig, first~Nat, ds~List Datatype, r~Result Problem Unit
    match in_index_check sig first ds
        Some d -> Err (NotCovariant d)
        None   ->
            match first_unfit sig first ds 0
                Some d -> Err (NotWellFounded d)
                None   ->
                    match unfounded first ds
                        Some d -> Err (NoBaseCase d)
                        None   -> Ok ()

fn first_unfit sig first ds i -> r : sig~Sig, first~Nat, ds~List Datatype, i~Nat, r~Option Datatype
    match ds
        []        -> None
        d :: rest ->
            let n = len d.params
            let e = first + i
            let ok = e < len sig.values and fits sig first n sig.values[e] (Data e (params_of n 0))
            if ok then first_unfit sig first rest (i + 1) else Some d

# ── Well-founded as Z3 reads it ──────────────────────────────────────────────
# Z3 5.3.3 also refuses a group with a datatype it can't show founded, by a
# rule on what is written, measured with `z3 -in`: a datatype is founded
# when one of its constructors has fields that mention only the group's
# datatypes already founded, where a field mentions a datatype of the group
# applied to the group's own parameters wherever it is written in the
# field's sort, inside arrays, sequences and declared sorts too, but not
# inside another datatype's application (`(B D)` for an earlier `B`, or
# `(D Int)`). So `D = K (Seq D)` is refused, though `(K [])` is a value,
# and `D = K (B D)` with `B A = b A` is accepted, though it has none (which
# `first_unfit` refuses).

# The group's datatypes (numbered from `first`, each with `np`
# parameters) that `s` mentions, as Z3 counts them.
fn mentions first count np s -> r : first~Nat, count~Nat, np~Nat, s~Sort, r~List Nat
    match s
        Seq e       -> mentions first count np e
        Arr i v     -> mentions first count np i ++ mentions first count np v
        Unin _ args -> mentions_all first count np args
        Data d args ->
            if first <= d and d < first + count and args == params_of np 0 then [d - first] else []
        _           -> []

fn mentions_all first count np ss -> r : first~Nat, count~Nat, np~Nat, ss~List Sort, r~List Nat
    match ss
        []        -> []
        s :: rest -> mentions first count np s ++ mentions_all first count np rest

# Whether each of `ks` is founded in `known` (an array, so that a round
# takes time linear in the group's fields).
fn all_known ks known -> r : ks~List Nat, known~Array Bool, r~Bool
    match ks
        []        -> True
        k :: rest -> k < len known and known[k] and all_known rest known

fn ctor_founded first count np known c -> r : first~Nat, count~Nat, np~Nat, known~Array Bool, c~Ctor, r~Bool
    all_known (mentions_all first count np (field_sorts c.fields)) known

fn some_founded first count np known cs -> r : first~Nat, count~Nat, np~Nat, known~Array Bool, cs~List Ctor, r~Bool
    match cs
        []        -> False
        c :: rest -> ctor_founded first count np known c or some_founded first count np known rest

# One round: each datatype of `ds` founded if it now is.
fn found_round first count known ds -> r : first~Nat, count~Nat, known~Array Bool, ds~List Datatype, r~List Bool
    match ds
        []        -> []
        d :: rest ->
            let np = len d.params
            some_founded first count np known d.ctors :: found_round first count known rest

# Rounds until nothing changes; at most one per datatype, as each round
# that changes something founds one more.
fn found_rounds first count known ds left -> r : first~Nat, count~Nat, known~List Bool, ds~List Datatype, left~Nat,
                                                 r~List Bool
    decreasing left
    let next = found_round first count (array.from known) ds
    if left == 0 or next == known then next else found_rounds first count next ds (left - 1)

fn first_false ds known -> r : ds~List Datatype, known~List Bool, r~Option Datatype
    match (ds, known)
        (d :: rest, b :: more) -> if b then first_false rest more else Some d
        _                      -> None

# The first datatype of `ds`, numbered from `first`, that Z3 refuses as not
# well-founded.
fn unfounded first ds -> r : first~Nat, ds~List Datatype, r~Option Datatype
    let count = len ds
    let none = list.map (\_ -> False) ds
    first_false ds (found_rounds first count none ds count)

# An error unless every `Plain` definition of `ds` is alone, in a command
# written `define-fun`.
fn check_alone single ds -> r : single~Bool, ds~List Def, r~Result Problem Unit
    match ds
        [_] if single -> Ok ()
        _ -> no_plain ds

fn no_plain ds -> r : ds~List Def, r~Result Problem Unit
    match ds
        []        -> Ok ()
        d :: rest ->
            match d.kind
                Plain     -> Err (PlainInGroup d)
                Recursive -> no_plain rest

# Whether `c` is well-formed after the commands that gave `sig`.
export fn check_command sig c -> r : sig~Sig, c~Command, r~Result Problem Unit
    match c
        DeclareSort _        -> Ok ()
        DeclareDatatypes ds  ->
            do
                check_datatypes (extend sig c) ds
                check_values (extend sig c) (len sig.datatypes) ds
        DeclareFun f         ->
            match f.kind
                Constant if f.params != [] -> Err (ConstantParams f)
                _ ->
                    do
                        check_sorts sig 0 f.params
                        check_sort sig 0 f.result
        DefineFuns single ds ->
            do
                check_alone single ds
                check_sigs sig ds
                check_bodies sig (extend sig c) ds
        Assume a _           ->
            do
                check_sorts sig 0 (var_sorts a.vars)
                let env = binder_env a.vars
                check_term sig env a.body Bool
                check_patterns sig env a.patterns
        Assert t _           -> check_term sig [] t Bool

# Whether each of `cs` is well-formed after `sig` and the commands before it.
export fn check_all sig cs -> r : sig~Sig, cs~List Command, r~Result Problem Unit
    match cs
        []        -> Ok ()
        c :: rest ->
            do
                check_command sig c
                check_all (extend sig c) rest

# ── Names of assertions ──────────────────────────────────────────────────────

# The name `cmd` gives an assertion, if it is an assertion with a name.
export transparent fn command_name cmd -> r : cmd~Command, r~Option Name
    match cmd
        Assume _ n -> n
        Assert _ n -> n
        _          -> None

# Whether `cmd`'s name, if it has one, isn't one of `seen`.
export transparent fn name_fresh seen cmd -> r : seen~List Name, cmd~Command, r~Bool
    match command_name cmd
        Some n -> not (contains seen n)
        None   -> True

# `seen` with `cmd`'s name, if it has one, in front.
export transparent fn with_name seen cmd -> r : seen~List Name, cmd~Command, r~List Name
    match command_name cmd
        Some n -> n :: seen
        None   -> seen

# Whether each name `cs` gives is new: not one of `seen`, nor given before
# it in `cs`.
export transparent fn names_fresh seen cs -> r : seen~List Name, cs~List Command, r~Bool
    match cs
        []        -> True
        c :: rest -> name_fresh seen c and names_fresh (with_name seen c) rest

# `seen` with the names `cs` gives in front, the last first.
export transparent fn names_after seen cs -> r : seen~List Name, cs~List Command, r~List Name
    match cs
        []        -> seen
        c :: rest -> names_after (with_name seen c) rest

# Whether `cmd`'s name is new after the names `seen`, and if not, why.
fn check_name seen cmd -> r : seen~List Name, cmd~Command, r~Result Problem Unit, (r == Ok ()) == name_fresh seen cmd
    match command_name cmd
        Some n -> if contains seen n then Err (NamedTwice n) else Ok ()
        None   -> Ok ()

# Names given one command after another are new if they are new in the
# first ones, then in the rest after them.
lemma fresh_append seen xs ys : seen~List Name, xs~List Command, ys~List Command
    ensures names_fresh seen (xs ++ ys) == (names_fresh seen xs and names_fresh (names_after seen xs) ys)
    proof
        match xs
            []        -> auto
            x :: rest -> have fresh_append (with_name seen x) rest ys

# ── Contexts ─────────────────────────────────────────────────────────────────

# A well-formed problem without its goal: its commands in order, and the
# signature they declare. No two of its assertions have the same name.
export abstract record Context
    commands~List Command
    sig~Sig, check_all empty_sig commands == Ok (), sig == extend_all empty_sig commands, names_fresh [] commands

# The context with nothing in it.
export fn empty -> c : c~Context
    Context [] empty_sig

# The commands, in order.
export fn commands c -> cs : c~Context, cs~List Command
    c.commands

# The names of the context's assertions, in order. No two are the same.
export fn names c -> ns : c~Context, ns~List Name, list.unique ns
    have unique_after [] c.commands
    have list.unique_reverse (names_after [] c.commands)
    list.reverse (names_after [] c.commands)

lemma unique_after seen cs : seen~List Name, cs~List Command, list.unique seen, names_fresh seen cs
    ensures list.unique (names_after seen cs)
    proof
        match cs
            []        -> auto
            c :: rest ->
                match command_name c
                    Some n ->
                        have list.unique_cons n seen
                        have unique_after (n :: seen) rest
                    None   -> have unique_after seen rest

# What the commands declare.
export fn signature c -> s : c~Context, s~Sig
    c.sig

# Checking commands one after another is checking the first ones, then the
# rest after them.
lemma check_append sig xs ys : sig~Sig, xs~List Command, ys~List Command, check_all sig xs == Ok ()
    ensures check_all sig (xs ++ ys) == check_all (extend_all sig xs) ys
    proof
        match xs
            []        -> auto
            x :: rest ->
                have check_command sig x == Ok ()
                have check_append (extend sig x) rest ys

lemma extend_append sig xs ys : sig~Sig, xs~List Command, ys~List Command
    ensures extend_all sig (xs ++ ys) == extend_all (extend_all sig xs) ys
    proof
        match xs
            []        -> auto
            x :: rest -> have extend_append (extend sig x) rest ys

# `c` with `cmd` after its commands, if `cmd` is well-formed there and
# its name, if it has one, is new.
# Appending copies the commands, so `context` of n commands takes time
# quadratic in n; `prepare` (#86) will want better.
export fn add c cmd -> r : c~Context, cmd~Command, r~Result Problem Context, added c cmd r
    do
        check_command c.sig cmd
        check_name (names_after [] c.commands) cmd
        have check_append empty_sig c.commands [cmd]
        have extend_append empty_sig c.commands [cmd]
        have fresh_append [] c.commands [cmd]
        Ok (Context (c.commands ++ [cmd]) (extend c.sig cmd))

# Whether `r` is `c` with `cmd` after its commands, if it is a context.
export transparent fn added c cmd r -> b : c~Context, cmd~Command, r~Result Problem Context, b~Bool
    match r
        Ok d  -> commands d == commands c ++ [cmd]
        Err _ -> True

# The context of `cmds`, if each is well-formed after those before it.
export fn context cmds -> r : cmds~List Command, r~Result Problem Context
    add_all empty cmds

fn add_all c cmds -> r : c~Context, cmds~List Command, r~Result Problem Context
    match cmds
        []          -> Ok c
        cmd :: rest ->
            do
                d <- add c cmd
                add_all d rest

# ── Facts ────────────────────────────────────────────────────────────────────

# Whether `t` can be a fact of `c`: a `Bool` without free variables.
export fn fact_ok c t -> r : c~Context, t~Term, r~Bool
    check_term c.sig [] t Bool == Ok ()

# Whether `t` can be a fact of `c`, and if not, why.
export fn check_fact c t -> r : c~Context, t~Term, r~Result Problem Unit, (r == Ok ()) == fact_ok c t
    check_term c.sig [] t Bool

# Whether each of `ts` can be a fact of `c`.
export fn facts_ok c ts -> r : c~Context, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> fact_ok c t and facts_ok c rest

# Whether each of `ts` is a term of `c` without free variables.
export fn terms_ok c ts -> r : c~Context, ts~List Term, r~Bool
    match sorts_of c.sig [] ts
        Ok _  -> True
        Err _ -> False

# Whether each of `ts` is a term of `c` without free variables, and if
# not, why.
export fn check_terms c ts -> r : c~Context, ts~List Term, r~Result Problem Unit, (r == Ok ()) == terms_ok c ts
    match sorts_of c.sig [] ts
        Ok _  -> Ok ()
        Err p -> Err p

fn asserts ts -> cs : ts~List Term, cs~List Command
    match ts
        []        -> []
        t :: rest -> Assert t None :: asserts rest

lemma asserts_ok c ts : c~Context, ts~List Term, facts_ok c ts
    ensures check_all c.sig (asserts ts) == Ok () and extend_all c.sig (asserts ts) == c.sig
    proof
        match ts
            []        -> auto
            _ :: rest -> have asserts_ok c rest

lemma asserts_fresh seen ts : seen~List Name, ts~List Term
    ensures names_fresh seen (asserts ts)
    proof
        match ts
            []        -> auto
            _ :: rest -> have asserts_fresh seen rest

# `c` with the facts `ts` added after its commands, without names.
export fn with_facts c ts -> r : c~Context, ts~List Term, facts_ok c ts, r~Context
    have asserts_ok c ts
    have check_append empty_sig c.commands (asserts ts)
    have extend_append empty_sig c.commands (asserts ts)
    have fresh_append [] c.commands (asserts ts)
    have asserts_fresh (names_after [] c.commands) ts
    Context (c.commands ++ asserts ts) c.sig

# The ground facts, in order.
export fn facts c -> ts : c~Context, ts~List Term
    facts_in c.commands

fn facts_in cs -> ts : cs~List Command, ts~List Term
    match cs
        []                 -> []
        Assert t _ :: rest -> t :: facts_in rest
        _ :: rest          -> facts_in rest

# The axioms, in order.
export fn axioms c -> r : c~Context, r~List Axiom
    axioms_in c.commands

fn axioms_in cs -> r : cs~List Command, r~List Axiom
    match cs
        []                 -> []
        Assume a _ :: rest -> a :: axioms_in rest
        _ :: rest          -> axioms_in rest

# The definitions (`define-fun-rec`, `define-funs-rec` and `define-fun`),
# in order, each with its function's number: its place in
# `(signature c).funs` (`defs_in_signature`).
export fn defs c -> r : c~Context, r~List (Nat, Def)
    defs_in 0 c.commands

fn defs_in n cs -> r : n~Nat, cs~List Command, r~List (Nat, Def)
    match cs
        []                      -> []
        DeclareFun _ :: rest    -> defs_in (n + 1) rest
        DefineFuns _ ds :: rest -> numbered n ds ++ defs_in (n + len ds) rest
        _ :: rest               -> defs_in n rest

fn numbered n ds -> r : n~Nat, ds~List Def, r~List (Nat, Def)
    match ds
        []        -> []
        d :: rest -> (n, d) :: numbered (n + 1) rest

# Each function is defined at most once: the numbers in `defs c` are
# distinct.
export lemma defs_unique c : c~Context
    ensures list.unique (list.keys (defs c))
    proof
        have defs_in_rising 0 c.commands
        have rising_unique 0 (list.keys (defs c))

# Whether `ks` increase strictly, from `n` or above.
fn rising n ks -> r : n~Nat, ks~List Nat, r~Bool
    match ks
        []        -> True
        k :: rest -> n <= k and rising (k + 1) rest

lemma rising_lower m n ks : m~Nat, n~Nat, ks~List Nat, m <= n, rising n ks
    ensures rising m ks

lemma rising_above n ks x : n~Nat, ks~List Nat, x~Nat, rising n ks, x < n
    ensures not (contains ks x)
    proof
        match ks
            []        -> auto
            k :: rest -> have rising_above (k + 1) rest x

lemma rising_unique n ks : n~Nat, ks~List Nat, rising n ks
    ensures list.unique ks
    proof
        match ks
            []        -> auto
            k :: rest ->
                have rising_above (k + 1) rest k
                have rising_unique (k + 1) rest

lemma numbered_rising n ds rest : n~Nat, ds~List Def, rest~List (Nat, Def), rising (n + len ds) (list.keys rest)
    ensures rising n (list.keys (numbered n ds ++ rest))
    proof
        match ds
            []        -> auto
            _ :: more -> have numbered_rising (n + 1) more rest

lemma defs_in_rising n cs : n~Nat, cs~List Command
    ensures rising n (list.keys (defs_in n cs))
    proof
        match cs
            []                      -> auto
            DeclareFun _ :: rest    ->
                have defs_in_rising (n + 1) rest
                have rising_lower n (n + 1) (list.keys (defs_in (n + 1) rest))
            DefineFuns _ ds :: rest ->
                have defs_in_rising (n + len ds) rest
                have numbered_rising n ds (defs_in (n + len ds) rest)
            _ :: rest               -> have defs_in_rising n rest

# ── Weakening ────────────────────────────────────────────────────────────────

# `sig` with more declarations after its own.
fn grow sig a b c w -> r : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, r~Sig
    Sig (sig.sorts ++ a) (sig.datatypes ++ b) (sig.funs ++ c) (sig.values ++ w)

lemma sort_ok_grow sig a b c w np s : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, np~Nat, s~Sort,
                                      sort_ok sig np s
    ensures sort_ok (grow sig a b c w) np s
    proof
        match s
            Seq e       -> have sort_ok_grow sig a b c w np e
            Arr i v     ->
                have sort_ok_grow sig a b c w np i
                have sort_ok_grow sig a b c w np v
            Data _ args -> have sorts_ok_grow sig a b c w np args
            Unin _ args -> have sorts_ok_grow sig a b c w np args
            _           -> auto

lemma sorts_ok_grow sig a b c w np ss : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, np~Nat,
                                        ss~List Sort, sorts_ok sig np ss
    ensures sorts_ok (grow sig a b c w) np ss
    proof
        match ss
            []        -> auto
            s :: rest ->
                have sort_ok_grow sig a b c w np s
                have sorts_ok_grow sig a b c w np rest

lemma ctor_grow sig a b c w d k : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, d~Nat, k~Nat,
                                  ctor sig d k != None
    ensures ctor (grow sig a b c w) d k == ctor sig d k
    proof
        auto

lemma apply_grow sig a b c w h found s : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, h~Head,
                                         found~List Sort, s~Sort, apply_sort sig h found == Ok s
    ensures apply_sort (grow sig a b c w) h found == Ok s
    proof
        match h
            Con d k args ->
                have ctor_grow sig a b c w d k
                have sort_ok_grow sig a b c w 0 (Data d args)
            Is d k       -> have ctor_grow sig a b c w d k
            Sel d k _    -> have ctor_grow sig a b c w d k
            ConstArr t   -> have sort_ok_grow sig a b c w 0 t
            EmptySeq t   -> have sort_ok_grow sig a b c w 0 t
            _            -> auto

lemma sort_of_grow sig a b c w env t s : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness,
                                         env~List Sort, t~Term, s~Sort, sort_of sig env t == Ok s
    ensures sort_of (grow sig a b c w) env t == Ok s
    proof
        match t
            Var _          -> auto
            App h args     ->
                match sorts_of sig env args
                    Ok found ->
                        have sorts_of_grow sig a b c w env args found
                        have apply_grow sig a b c w h found s
                    Err _    -> auto
            Let binds body ->
                match bound_sorts sig env binds
                    Ok ss ->
                        have bound_grow sig a b c w env binds ss
                        have sort_of_grow sig a b c w (list.reverse ss ++ env) body s
                    Err _ -> auto
            Lam _ v body   ->
                have sort_ok_grow sig a b c w 0 v
                match sort_of sig (v :: env) body
                    Ok bs -> have sort_of_grow sig a b c w (v :: env) body bs
                    Err _ -> auto
            All vs body ps ->
                let inner = binder_env vs ++ env
                match (check_sorts sig 0 (var_sorts vs), sort_of sig inner body)
                    (Ok _, Ok bs) ->
                        have check_sorts_ok sig 0 (var_sorts vs)
                        have sorts_ok_grow sig a b c w 0 (var_sorts vs)
                        have sorts_ok_checked (grow sig a b c w) 0 (var_sorts vs)
                        have sort_of_grow sig a b c w inner body bs
                        have check_patterns_grow sig a b c w inner ps
                    _             -> auto

lemma sorts_of_grow sig a b c w env ts ss : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness,
                                            env~List Sort, ts~List Term, ss~List Sort, sorts_of sig env ts == Ok ss
    ensures sorts_of (grow sig a b c w) env ts == Ok ss
    proof
        match ts
            []        -> auto
            t :: rest ->
                match (sort_of sig env t, sorts_of sig env rest)
                    (Ok s, Ok more) ->
                        have sort_of_grow sig a b c w env t s
                        have sorts_of_grow sig a b c w env rest more
                    _               -> auto

lemma check_patterns_grow sig a b c w env ps : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl,
                                               w~Array Witness, env~List Sort, ps~List (List Term),
                                               check_patterns sig env ps == Ok ()
    ensures check_patterns (grow sig a b c w) env ps == Ok ()
    proof
        match ps
            []        -> auto
            p :: rest ->
                match sorts_of sig env p
                    Ok ss ->
                        have sorts_of_grow sig a b c w env p ss
                        have check_patterns_grow sig a b c w env rest
                    Err _ -> auto

# `check_sorts` accepts the sorts `sorts_ok` says are sorts.
lemma sorts_ok_checked sig np ss : sig~Sig, np~Nat, ss~List Sort, sorts_ok sig np ss
    ensures check_sorts sig np ss == Ok ()
    proof
        match ss
            []        -> auto
            _ :: rest -> have sorts_ok_checked sig np rest

lemma bound_grow sig a b c w env bs ss : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness,
                                         env~List Sort, bs~List (Name, Term), ss~List Sort, bound_sorts sig env bs == Ok ss
    ensures bound_sorts (grow sig a b c w) env bs == Ok ss
    proof
        match bs
            []             -> auto
            (_, t) :: rest ->
                match (sort_of sig env t, bound_sorts sig env rest)
                    (Ok s, Ok more) ->
                        have sort_of_grow sig a b c w env t s
                        have bound_grow sig a b c w env rest more
                    _               -> auto

# A term keeps its sort when a command declares more.
lemma sort_of_extend sig cmd env t s : sig~Sig, cmd~Command, env~List Sort, t~Term, s~Sort, sort_of sig env t == Ok s
    ensures sort_of (extend sig cmd) env t == Ok s
    proof
        let no_sorts = array.from []
        let no_dts = array.from []
        let no_funs = array.from []
        let no_vals = array.from []
        have sig.sorts ++ no_sorts == sig.sorts
        have sig.datatypes ++ no_dts == sig.datatypes
        have sig.funs ++ no_funs == sig.funs
        have sig.values ++ no_vals == sig.values
        match cmd
            DeclareSort d       ->
                have extend sig cmd == grow sig (array.from [d]) no_dts no_funs no_vals
                have sort_of_grow sig (array.from [d]) no_dts no_funs no_vals env t s
            DeclareDatatypes ds ->
                have extend sig cmd == grow sig no_sorts (array.from ds) no_funs (array.from (group_values sig ds))
                have sort_of_grow sig no_sorts (array.from ds) no_funs (array.from (group_values sig ds)) env t s
            DeclareFun f        ->
                have extend sig cmd == grow sig no_sorts no_dts (array.from [f]) no_vals
                have sort_of_grow sig no_sorts no_dts (array.from [f]) no_vals env t s
            DefineFuns _ ds     ->
                have extend sig cmd == grow sig no_sorts no_dts (array.from (def_funs ds)) no_vals
                have sort_of_grow sig no_sorts no_dts (array.from (def_funs ds)) no_vals env t s
            _                   -> auto

# A term keeps its sort when commands declare more.
lemma sort_of_extend_all sig cmds env t s : sig~Sig, cmds~List Command, env~List Sort, t~Term, s~Sort,
                                            sort_of sig env t == Ok s
    ensures sort_of (extend_all sig cmds) env t == Ok s
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have sort_of_extend sig cmd env t s
                have sort_of_extend_all (extend sig cmd) rest env t s

# Whether each of `ts` is a fact in `sig`.
fn facts_in_sig sig ts -> r : sig~Sig, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> check_term sig [] t Bool == Ok () and facts_in_sig sig rest

lemma facts_checked sig cmds : sig~Sig, cmds~List Command, check_all sig cmds == Ok ()
    ensures facts_in_sig (extend_all sig cmds) (facts_in cmds)
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have check_command sig cmd == Ok ()
                have facts_checked (extend sig cmd) rest
                match cmd
                    Assert t _ -> have sort_of_extend_all sig rest [] t Bool
                    _          -> auto

lemma facts_ok_sig c ts : c~Context, ts~List Term, facts_in_sig c.sig ts
    ensures facts_ok c ts
    proof
        match ts
            []        -> auto
            _ :: rest -> have facts_ok_sig c rest

# Every fact of a context is a `Bool` without free variables in it.
export lemma facts_well_sorted c : c~Context
    ensures facts_ok c (facts c)
    proof
        have facts_checked empty_sig c.commands
        have facts_ok_sig c (facts c)

# Whether `a`'s body is a `Bool` in `c`, its variables bound.
export fn axiom_ok c a -> r : c~Context, a~Axiom, r~Bool
    check_term c.sig (binder_env a.vars) a.body Bool == Ok ()

# Whether each of `as` is an axiom of `c` in that sense.
export fn axioms_ok c xs -> r : c~Context, xs~List Axiom, r~Bool
    match xs
        []        -> True
        a :: rest -> axiom_ok c a and axioms_ok c rest

fn axioms_in_sig sig xs -> r : sig~Sig, xs~List Axiom, r~Bool
    match xs
        []        -> True
        a :: rest -> check_term sig (binder_env a.vars) a.body Bool == Ok () and axioms_in_sig sig rest

lemma axioms_checked sig cmds : sig~Sig, cmds~List Command, check_all sig cmds == Ok ()
    ensures axioms_in_sig (extend_all sig cmds) (axioms_in cmds)
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have check_command sig cmd == Ok ()
                have axioms_checked (extend sig cmd) rest
                match cmd
                    Assume a _ ->
                        have check_sorts sig 0 (var_sorts a.vars) == Ok ()
                        have check_term sig (binder_env a.vars) a.body Bool == Ok ()
                        have sort_of_extend_all sig rest (binder_env a.vars) a.body Bool
                    _          -> auto

lemma axioms_ok_sig c xs : c~Context, xs~List Axiom, axioms_in_sig c.sig xs
    ensures axioms_ok c xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have axioms_ok_sig c rest

# Each axiom of a list of well-sorted ones is well-sorted.
export lemma axiom_listed c xs a : c~Context, xs~List Axiom, a~Axiom, axioms_ok c xs, contains xs a
    ensures axiom_ok c a
    proof
        match xs
            []        -> auto
            x :: rest -> if x == a then auto else have axiom_listed c rest a

# Every axiom of a context has a `Bool` body in it.
export lemma axioms_well_sorted c : c~Context
    ensures axioms_ok c (axioms c)
    proof
        have axioms_checked empty_sig c.commands
        have axioms_ok_sig c (axioms c)

# ── Definitions ──────────────────────────────────────────────────────────────

# Whether `d` is the `n`-th function of `c`, and its body has its result
# sort in `c` with its parameters bound.
export fn def_ok c n d -> r : c~Context, n~Nat, d~Def, r~Bool
    def_in_sig c.sig n d

# Whether each of `ds` is a definition of `c` in that sense.
export fn defs_ok_in c ds -> r : c~Context, ds~List (Nat, Def), r~Bool
    match ds
        []             -> True
        (n, d) :: rest -> def_ok c n d and defs_ok_in c rest

fn def_in_sig sig n d -> r : sig~Sig, n~Nat, d~Def, r~Bool
    n < len sig.funs and sig.funs[n] == def_fun d and check_term sig (binder_env d.params) d.body d.result == Ok ()

fn defs_in_sig sig ds -> r : sig~Sig, ds~List (Nat, Def), r~Bool
    match ds
        []             -> True
        (n, d) :: rest -> def_in_sig sig n d and defs_in_sig sig rest

lemma defs_in_sig_append sig xs ys : sig~Sig, xs~List (Nat, Def), ys~List (Nat, Def), defs_in_sig sig xs,
                                     defs_in_sig sig ys
    ensures defs_in_sig sig (xs ++ ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have defs_in_sig_append sig rest ys

# A definition of `sig` stays one when a command declares more.
lemma def_in_sig_extend sig cmd n d : sig~Sig, cmd~Command, n~Nat, d~Def, def_in_sig sig n d
    ensures def_in_sig (extend sig cmd) n d
    proof
        have sort_of_extend sig cmd (binder_env d.params) d.body d.result

lemma defs_in_sig_extend sig cmd ds : sig~Sig, cmd~Command, ds~List (Nat, Def), defs_in_sig sig ds
    ensures defs_in_sig (extend sig cmd) ds
    proof
        match ds
            []             -> auto
            (n, d) :: rest ->
                have def_in_sig_extend sig cmd n d
                have defs_in_sig_extend sig cmd rest

lemma defs_in_sig_extend_all sig cmds ds : sig~Sig, cmds~List Command, ds~List (Nat, Def), defs_in_sig sig ds
    ensures defs_in_sig (extend_all sig cmds) ds
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have defs_in_sig_extend sig cmd ds
                have defs_in_sig_extend_all (extend sig cmd) rest ds

# Whether the elements of `fs` from `n` on begin with `xs`.
fn starts_at fs n xs -> r : fs~Array FunDecl, n~Nat, xs~List FunDecl, r~Bool
    match xs
        []        -> True
        x :: rest -> n < len fs and fs[n] == x and starts_at fs (n + 1) rest

# Putting `x` in front moves every element up by one.
lemma starts_at_cons x xs k ys : x~FunDecl, xs~List FunDecl, k~Nat, ys~List FunDecl, starts_at (array.from xs) k ys
    ensures starts_at (array.from (x :: xs)) (k + 1) ys
    proof
        match ys
            []        -> auto
            _ :: rest ->
                have array.len_from xs
                have array.from_cons x xs (k + 1)
                have starts_at_cons x xs (k + 1) rest

lemma starts_at_from_list xs : xs~List FunDecl
    ensures starts_at (array.from xs) 0 xs
    proof
        match xs
            []        -> auto
            x :: rest ->
                have array.from_cons x rest 0
                have starts_at_from_list rest
                have starts_at_cons x rest 0 rest

# Elements after a prefix are those of the second array, moved up by its
# length.
lemma starts_at_append a b k ys : a~Array FunDecl, b~Array FunDecl, k~Nat, ys~List FunDecl, starts_at b k ys
    ensures starts_at (a ++ b) (len a + k) ys
    proof
        match ys
            []        -> auto
            _ :: rest -> have starts_at_append a b (k + 1) rest

# The definitions `ds`, numbered from `n`, of command `cmd` after `small`,
# whose bodies were checked as `check_command` checks them (a `Plain` one in
# `small`, before its command), where the functions from `n` on are theirs.
lemma numbered_in_sig small cmd n ds : small~Sig, cmd~Command, n~Nat, ds~List Def,
                                       check_bodies small (extend small cmd) ds == Ok (),
                                       starts_at (extend small cmd).funs n (def_funs ds)
    ensures defs_in_sig (extend small cmd) (numbered n ds)
    proof
        match ds
            []        -> auto
            d :: rest ->
                have numbered_in_sig small cmd (n + 1) rest
                match d.kind
                    Recursive -> have check_term (extend small cmd) (binder_env d.params) d.body d.result == Ok ()
                    Plain     ->
                        have check_term small (binder_env d.params) d.body d.result == Ok ()
                        have sort_of_extend small cmd (binder_env d.params) d.body d.result

# How many functions a definition or a declaration adds.
lemma funs_define sig single ds : sig~Sig, single~Bool, ds~List Def
    ensures len (extend sig (DefineFuns single ds)).funs == len sig.funs + len ds
    proof
        have list.len_map def_fun ds
        have array.len_from (def_funs ds)

lemma funs_declare sig f : sig~Sig, f~FunDecl
    ensures len (extend sig (DeclareFun f)).funs == len sig.funs + 1
    proof
        auto

lemma defs_checked sig cmds : sig~Sig, cmds~List Command, check_all sig cmds == Ok ()
    ensures defs_in_sig (extend_all sig cmds) (defs_in (len sig.funs) cmds)
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have check_command sig cmd == Ok ()
                have defs_checked (extend sig cmd) rest
                match cmd
                    DefineFuns single ds ->
                        let big = extend sig cmd
                        have funs_define sig single ds
                        have check_bodies sig big ds == Ok ()
                        have starts_at_from_list (def_funs ds)
                        have starts_at_append sig.funs (array.from (def_funs ds)) 0 (def_funs ds)
                        have numbered_in_sig sig cmd (len sig.funs) ds
                        have defs_in_sig_extend_all big rest (numbered (len sig.funs) ds)
                        let later = defs_in (len sig.funs + len ds) rest
                        have defs_in_sig_append (extend_all big rest) (numbered (len sig.funs) ds) later
                    DeclareFun f         -> have funs_declare sig f
                    _                    -> have len (extend sig cmd).funs == len sig.funs

lemma defs_ok_sig c ds : c~Context, ds~List (Nat, Def), defs_in_sig c.sig ds
    ensures defs_ok_in c ds
    proof
        match ds
            []        -> auto
            _ :: rest -> have defs_ok_sig c rest

# Every definition of a context is its function's, by number, and its body
# has its result sort in it.
export lemma defs_well_sorted c : c~Context
    ensures defs_ok_in c (defs c)
    proof
        have defs_checked empty_sig c.commands
        have defs_ok_sig c (defs c)

# ── Substitution ─────────────────────────────────────────────────────────────
# What `instantiate` does, for the lemma that a kept witness gives a value
# of its sort (`smt.model`): the `k`-th element of a list, an `instantiate`
# of an `instantiate`, a datatype's parameters instantiated.

# What `instantiate`, `fits`, `fits_all` and `datatype_ok` are, for other
# modules (their bodies are sealed there): `smt.model`'s lemma that every
# sort has a value unfolds them.
export lemma instantiate_def args s : args~List Sort, s~Sort
    ensures instantiate args s
        == match s
            Bool      -> Bool
            Int       -> Int
            Seq e     -> Seq (instantiate args e)
            Arr i v   -> Arr (instantiate args i) (instantiate args v)
            Data d ss -> Data d (list.map (instantiate args) ss)
            Unin u ss -> Unin u (list.map (instantiate args) ss)
            Param k   ->
                match element k args
                    Some a -> a
                    None   -> Param k

export lemma fits_def sig first np w s : sig~Sig, first~Nat, np~Nat, w~Witness, s~Sort
    ensures fits sig first np w s
        == match (w, s)
            (WTrue, Bool)            -> True
            (WZero, Int)             -> True
            (WEmpty, Seq _)          -> True
            (WElement, Unin _ _)     -> True
            (WConst v, Arr _ e)      -> fits sig first np v e
            (WParam k, Param j)      -> k == j and k < np
            (WCon k fs, Data d args) ->
                match ctor sig d k
                    Some c ->
                        len args == len sig.datatypes[d].params
                            and fits_all sig first np fs (list.map (instantiate args) (field_sorts c.fields))
                    None   -> False
            (WOf e ws, Data d args)  ->
                e == d and e < first and e < len sig.datatypes
                    and len args == len sig.datatypes[e].params and fits_all sig first np ws args
            _                        -> False

export lemma fits_all_def sig first np ws ss : sig~Sig, first~Nat, np~Nat, ws~List Witness, ss~List Sort
    ensures fits_all sig first np ws ss
        == match (ws, ss)
            ([], [])           -> True
            (w :: wr, s :: sr) -> fits sig first np w s and fits_all sig first np wr sr
            _                  -> False

# (`datatype_ok`'s body, with its `if` and `let` unfolded.)
export lemma datatype_ok_def sig e : sig~Sig, e~Nat
    ensures datatype_ok sig e
        == (e < len sig.datatypes and e < len sig.values
            and ctors_ok sig (len sig.datatypes[e].params) sig.datatypes[e].ctors
            and fits sig e (len sig.datatypes[e].params) sig.values[e]
            (Data e (params_of (len sig.datatypes[e].params) 0)))

# The `k`-th element of `xs` mapped is the `k`-th element of `xs`, mapped.
export lemma nth_map f xs k a : f~(b -> c), xs~List b, k~Nat, a~b, element k xs == Some a
    ensures element k (list.map f xs) == Some (f a)
    proof
        match xs
            []        -> auto
            _ :: rest -> if k == 0 then auto else have nth_map f rest (k - 1) a

# Dropping `i` from a list whose `i`-th element is `a` leaves `a`, then
# the rest.
export lemma drop_nth xs i a : xs~List b, i~Nat, a~b, element i xs == Some a
    ensures drop i xs == a :: drop (i + 1) xs
    proof
        match xs
            []        -> auto
            _ :: rest -> if i == 0 then auto else have drop_nth rest (i - 1) a

# A datatype's parameters from `i` on, instantiated with `args`, are
# `args` from `i` on.
export lemma instantiate_params args count i : args~List Sort, count~Nat, i~Nat, i + count == len args
    ensures list.map (instantiate args) (params_of count i) == drop i args
    proof
        decreasing count
        if count == 0
            auto
        else
            match element i args
                Some a ->
                    have drop_nth args i a
                    have instantiate_params args (count - 1) (i + 1)

# Instantiating twice is instantiating once with the instantiated
# arguments, for a sort whose parameters are below `targs`' length.
export lemma instantiate_twice sig targs args s : sig~Sig, targs~List Sort, args~List Sort, s~Sort,
                                                  sort_ok sig (len targs) s
    ensures instantiate args (instantiate targs s) == instantiate (list.map (instantiate args) targs) s
    proof
        match s
            Seq e     -> have instantiate_twice sig targs args e
            Arr i v   ->
                have instantiate_twice sig targs args i
                have instantiate_twice sig targs args v
            Data _ ss -> have instantiate_twice_all sig targs args ss
            Unin _ ss -> have instantiate_twice_all sig targs args ss
            Param k   ->
                match element k targs
                    Some a -> have nth_map (instantiate args) targs k a
            _         -> auto

export lemma instantiate_twice_all sig targs args ss : sig~Sig, targs~List Sort, args~List Sort, ss~List Sort,
                                                       sorts_ok sig (len targs) ss
    ensures list.map (instantiate args) (list.map (instantiate targs) ss)
        == list.map (instantiate (list.map (instantiate args) targs)) ss
    proof
        match ss
            []        -> auto
            s :: rest ->
                have instantiate_twice sig targs args s
                have instantiate_twice_all sig targs args rest

# A constructor of a list that `ctors_ok` accepts has fields of sorts
# with parameters below `np`.
export lemma ctor_fields_ok sig np cs k c : sig~Sig, np~Nat, cs~List Ctor, k~Nat, c~Ctor, ctors_ok sig np cs,
                                            element k cs == Some c
    ensures sorts_ok sig np (field_sorts c.fields)
    proof
        match cs
            []        -> auto
            _ :: rest -> if k == 0 then auto else have ctor_fields_ok sig np rest (k - 1) c

# ── Datatypes ────────────────────────────────────────────────────────────────

# Whether datatype `e` of `sig` is as accepting it made it: its
# constructors' field sorts use only its own parameters, and its kept
# witness fits its sort with every datatype before it accepted.
export fn datatype_ok sig e -> r : sig~Sig, e~Nat, r~Bool
    if e < len sig.datatypes and e < len sig.values
        let n = len sig.datatypes[e].params
        ctors_ok sig n sig.datatypes[e].ctors and fits sig e n sig.values[e] (Data e (params_of n 0))
    else
        False

# A witness that fits stays one when the signature grows.
lemma fits_grow sig a b c w first np x s : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness,
                                           first~Nat, np~Nat, x~Witness, s~Sort, fits sig first np x s
    ensures fits (grow sig a b c w) first np x s
    proof
        match (x, s)
            (WConst v, Arr _ e)      -> have fits_grow sig a b c w first np v e
            (WCon k fs, Data d args) ->
                have ctor_grow sig a b c w d k
                match ctor sig d k
                    Some k_ctor ->
                        have fits_all_grow sig a b c w first np fs (list.map (instantiate args) (field_sorts k_ctor.fields))
                    None        -> auto
            (WOf _ ws, Data _ args)  -> have fits_all_grow sig a b c w first np ws args
            _                        -> auto

lemma fits_all_grow sig a b c w first np xs ss : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl,
                                                 w~Array Witness, first~Nat, np~Nat, xs~List Witness, ss~List Sort,
                                                 fits_all sig first np xs ss
    ensures fits_all (grow sig a b c w) first np xs ss
    proof
        match (xs, ss)
            (x :: xr, s :: sr) ->
                have fits_grow sig a b c w first np x s
                have fits_all_grow sig a b c w first np xr sr
            _                  -> auto

# More datatypes accepted before: a witness that fits still does.
lemma fits_later sig first later np x s : sig~Sig, first~Nat, later~Nat, first <= later, np~Nat, x~Witness, s~Sort,
                                          fits sig first np x s
    ensures fits sig later np x s
    proof
        match (x, s)
            (WConst v, Arr _ e)      -> have fits_later sig first later np v e
            (WCon k fs, Data d args) ->
                match ctor sig d k
                    Some k_ctor -> have fits_all_later sig first later np fs (list.map (instantiate args) (field_sorts k_ctor.fields))
                    None        -> auto
            (WOf _ ws, Data _ args)  -> have fits_all_later sig first later np ws args
            _                        -> auto

lemma fits_all_later sig first later np xs ss : sig~Sig, first~Nat, later~Nat, first <= later, np~Nat, xs~List Witness,
                                                ss~List Sort, fits_all sig first np xs ss
    ensures fits_all sig later np xs ss
    proof
        match (xs, ss)
            (x :: xr, s :: sr) ->
                have fits_later sig first later np x s
                have fits_all_later sig first later np xr sr
            _                  -> auto

# A datatype as accepted stays so when the signature grows.
lemma datatype_ok_grow sig a b c w e : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, e~Nat,
                                       datatype_ok sig e
    ensures datatype_ok (grow sig a b c w) e
    proof
        let n = len sig.datatypes[e].params
        have ctors_grow sig a b c w n sig.datatypes[e].ctors
        have fits_grow sig a b c w e n sig.values[e] (Data e (params_of n 0))

# The `i`-th of datatypes that `datatypes_ok` holds of has well-formed
# constructors.
lemma datatypes_ok_at sig ds i : sig~Sig, ds~List Datatype, datatypes_ok sig ds, i~Nat, i < len ds
    ensures ctors_ok sig (len (array.from ds)[i].params) (array.from ds)[i].ctors
    proof
        match ds
            d :: rest ->
                have array.from_cons d rest i
                if i > 0 then have datatypes_ok_at sig rest (i - 1) else auto
            []        -> auto

# Whether datatype `e`'s kept witness fits its sort, with `n` parameters,
# where the datatypes before `first` are accepted.
fn kept_fits sig first n e -> r : sig~Sig, first~Nat, n~Nat, e~Nat, r~Bool
    e < len sig.values and fits sig first n sig.values[e] (Data e (params_of n 0))

# What `first_unfit` finding none says of the `k`-th datatype after `j`.
lemma first_unfit_at sig first ds j k : sig~Sig, first~Nat, ds~List Datatype, j~Nat, first_unfit sig first ds j == None,
                                        k~Nat, k < len ds
    ensures kept_fits sig first (len (array.from ds)[k].params) (first + j + k)
    proof
        match ds
            d :: rest ->
                have array.from_cons d rest k
                if k > 0 then have first_unfit_at sig first rest (j + 1) (k - 1) else auto
            []        -> auto

# Each datatype a checked `declare-datatypes` adds is as accepting it made
# it.
lemma declared_ok sig ds k : sig~Sig, ds~List Datatype, check_command sig (DeclareDatatypes ds) == Ok (), k~Nat,
                             k < len ds
    ensures datatype_ok (extend sig (DeclareDatatypes ds)) (len sig.datatypes + k)
    proof
        let big = extend sig (DeclareDatatypes ds)
        let first = len sig.datatypes
        have check_datatypes big ds == Ok ()
        have check_values big first ds == Ok ()
        have first_unfit big first ds 0 == None
        have check_datatypes_ok big ds
        have datatypes_ok_at big ds k
        have first_unfit_at big first ds 0 k
        have big.datatypes == sig.datatypes ++ array.from ds
        have first + k < len big.datatypes
        have big.datatypes[first + k] == (array.from ds)[k]
        let n = len (array.from ds)[k].params
        have fits_later big first (first + k) n big.values[first + k] (Data (first + k) (params_of n 0))
        have kept_fits big (first + k) n (first + k)
        have len big.datatypes[first + k].params == n
        have ctors_ok big n big.datatypes[first + k].ctors
        have first + k < len big.values
        have fits big (first + k) n big.values[first + k] (Data (first + k) (params_of n 0))

# A checked command keeps every datatype as accepting it made it.
lemma extend_ok sig cmd : sig~Sig, cmd~Command, check_command sig cmd == Ok (),
                          before: forall x : x~Nat, x < len sig.datatypes implies datatype_ok sig x
    ensures forall y : y~Nat, y < len (extend sig cmd).datatypes implies datatype_ok (extend sig cmd) y
    proof
        let no_sorts = array.concat []
        let no_dts = array.concat []
        let no_funs = array.concat []
        let no_vals = array.concat []
        have array.concat_nil sig.sorts
        have array.concat_nil sig.datatypes
        have array.concat_nil sig.funs
        have array.concat_nil sig.values
        match cmd
            DeclareDatatypes ds ->
                let dts = array.from ds
                let vals = array.from (group_values sig ds)
                have extend sig cmd == grow sig no_sorts dts no_funs vals
                have array.len_from ds
                have len dts == len ds
                if y < len sig.datatypes
                    have before y
                    have datatype_ok_grow sig no_sorts dts no_funs vals y
                else
                    have declared_ok sig ds (y - len sig.datatypes)
            DeclareSort d       ->
                have before y
                have extend sig cmd == grow sig (array.from [d]) no_dts no_funs no_vals
                have datatype_ok_grow sig (array.from [d]) no_dts no_funs no_vals y
            DeclareFun f        ->
                have before y
                have extend sig cmd == grow sig no_sorts no_dts (array.from [f]) no_vals
                have datatype_ok_grow sig no_sorts no_dts (array.from [f]) no_vals y
            DefineFuns _ ds     ->
                have before y
                have extend sig cmd == grow sig no_sorts no_dts (array.from (def_funs ds)) no_vals
                have datatype_ok_grow sig no_sorts no_dts (array.from (def_funs ds)) no_vals y
            _                   -> have before y

lemma kept_all sig cmds e : sig~Sig, cmds~List Command, check_all sig cmds == Ok (),
                            before: forall x : x~Nat, x < len sig.datatypes implies datatype_ok sig x, e~Nat,
                            e < len (extend_all sig cmds).datatypes
    ensures datatype_ok (extend_all sig cmds) e
    proof
        match cmds
            []          -> have before e
            cmd :: rest ->
                have check_command sig cmd == Ok ()
                have extend_ok sig cmd
                have kept_all (extend sig cmd) rest e

# Every datatype of a context is as accepting it made it: its
# constructors' fields use only its parameters, and its kept witness fits
# its sort (`term.fits`), with the datatypes before it accepted.
export lemma datatypes_hold c : c~Context
    ensures forall e : e~Nat, e < len (signature c).datatypes implies datatype_ok (signature c) e
    proof
        have kept_all empty_sig c.commands e

# Whether each `declare-datatypes` of `cmds`, after `sig`, keeps its group
# out of arrays' indices in its fields (`in_index_check`), in the
# signature it was checked in. The rule is about a declaration's group,
# which the signature doesn't keep, so it is stated per command.
export fn index_free sig cmds -> r : sig~Sig, cmds~List Command, r~Bool
    match cmds
        []          -> True
        cmd :: rest -> group_index_free sig cmd and index_free (extend sig cmd) rest

fn group_index_free sig cmd -> r : sig~Sig, cmd~Command, r~Bool
    match cmd
        DeclareDatatypes ds -> in_index_check (extend sig cmd) (len sig.datatypes) ds == None
        _                   -> True

lemma checked_index_free sig cmds : sig~Sig, cmds~List Command, check_all sig cmds == Ok ()
    ensures index_free sig cmds
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have check_command sig cmd == Ok ()
                have checked_index_free (extend sig cmd) rest
                match cmd
                    DeclareDatatypes ds ->
                        have check_values (extend sig cmd) (len sig.datatypes) ds == Ok ()
                        have in_index_check (extend sig cmd) (len sig.datatypes) ds == None
                        have group_index_free sig cmd
                    _                   -> have group_index_free sig cmd

# Every group of datatypes a context declares is in no array's index in
# its own fields: what makes a `lambda` over such an index satisfiable
# with extensionality (`T = mk (Array T Bool)` has no model).
export lemma index_rule_holds c : c~Context
    ensures index_free empty_sig (commands c)
    proof
        have checked_index_free empty_sig c.commands

# ── What writing a context needs ─────────────────────────────────────────────
# Every number in a well-formed context names a declaration, and every
# variable a binder around it, so its name can be written. These say so
# without sorts: `heads_ok` checks the heads and sorts of a term, `scoped`
# its variables.

# Whether every variable of `t` is bound, with `n` variables bound around it.
export transparent fn scoped n t -> r : n~Nat, t~Term, r~Bool
    match t
        Var i          -> i < n
        App _ args     -> all_scoped n args
        Let binds body -> binds_scoped n binds and scoped (n + len binds) body
        Lam _ _ body   -> scoped (n + 1) body
        All vs body ps -> scoped (n + len vs) body and patterns_scoped (n + len vs) ps

export transparent fn all_scoped n ts -> r : n~Nat, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> scoped n t and all_scoped n rest

export transparent fn binds_scoped n bs -> r : n~Nat, bs~List (Name, Term), r~Bool
    match bs
        []             -> True
        (_, t) :: rest -> scoped n t and binds_scoped n rest

export transparent fn patterns_scoped n ps -> r : n~Nat, ps~List (List Term), r~Bool
    match ps
        []        -> True
        p :: rest -> all_scoped n p and patterns_scoped n rest

# Whether `h`'s numbers name declarations of `sig`, and its sorts are sorts.
export transparent fn head_ok sig h -> r : sig~Sig, h~Head, r~Bool
    match h
        Fun f        -> f < len sig.funs
        Con d k args -> ctor sig d k != None and sort_ok sig 0 (Data d args)
        Is d k       -> ctor sig d k != None
        Sel d k j    ->
            match ctor sig d k
                Some c -> element j c.fields != None
                None   -> False
        ConstArr s   -> sort_ok sig 0 s
        EmptySeq s   -> sort_ok sig 0 s
        _            -> True

# Whether every head of `t` is `head_ok`, and every `lambda`'s sort a sort.
export transparent fn heads_ok sig t -> r : sig~Sig, t~Term, r~Bool
    match t
        Var _          -> True
        App h args     -> head_ok sig h and all_heads_ok sig args
        Let binds body -> binds_heads_ok sig binds and heads_ok sig body
        Lam _ s body   -> sort_ok sig 0 s and heads_ok sig body
        All vs body ps -> sorts_ok sig 0 (var_sorts vs) and heads_ok sig body and patterns_heads_ok sig ps

export transparent fn all_heads_ok sig ts -> r : sig~Sig, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> heads_ok sig t and all_heads_ok sig rest

export transparent fn binds_heads_ok sig bs -> r : sig~Sig, bs~List (Name, Term), r~Bool
    match bs
        []             -> True
        (_, t) :: rest -> heads_ok sig t and binds_heads_ok sig rest

export transparent fn patterns_heads_ok sig ps -> r : sig~Sig, ps~List (List Term), r~Bool
    match ps
        []        -> True
        p :: rest -> all_heads_ok sig p and patterns_heads_ok sig rest

export transparent fn ctors_ok sig np cs -> r : sig~Sig, np~Nat, cs~List Ctor, r~Bool
    match cs
        []        -> True
        c :: rest -> sorts_ok sig np (field_sorts c.fields) and ctors_ok sig np rest

export transparent fn datatypes_ok sig ds -> r : sig~Sig, ds~List Datatype, r~Bool
    match ds
        []        -> True
        d :: rest -> ctors_ok sig (len d.params) d.ctors and datatypes_ok sig rest

export transparent fn defs_ok sig ds -> r : sig~Sig, ds~List Def, r~Bool
    match ds
        []        -> True
        d :: rest ->
            sorts_ok sig 0 (var_sorts d.params) and sort_ok sig 0 d.result and heads_ok sig d.body
                and scoped (len d.params) d.body and defs_ok sig rest

# Whether everything `cmd` names is declared in `sig`.
export transparent fn command_ok sig cmd -> r : sig~Sig, cmd~Command, r~Bool
    match cmd
        DeclareSort _       -> True
        DeclareDatatypes ds -> datatypes_ok sig ds
        DeclareFun f        -> sorts_ok sig 0 f.params and sort_ok sig 0 f.result
        DefineFuns _ ds     -> defs_ok sig ds
        Assume a _          ->
            sorts_ok sig 0 (var_sorts a.vars) and heads_ok sig a.body and patterns_heads_ok sig a.patterns
                and scoped (len a.vars) a.body and patterns_scoped (len a.vars) a.patterns
        Assert t _          -> heads_ok sig t and scoped 0 t

export transparent fn commands_ok sig cmds -> r : sig~Sig, cmds~List Command, r~Bool
    match cmds
        []        -> True
        c :: rest -> command_ok sig c and commands_ok sig rest

lemma apply_heads sig h found s : sig~Sig, h~Head, found~List Sort, s~Sort, apply_sort sig h found == Ok s
    ensures head_ok sig h
    proof
        auto

lemma sort_of_heads sig env t s : sig~Sig, env~List Sort, t~Term, s~Sort, sort_of sig env t == Ok s
    ensures heads_ok sig t
    proof
        match t
            Var _          -> auto
            App h args     ->
                match sorts_of sig env args
                    Ok found ->
                        have sorts_of_heads sig env args found
                        have apply_heads sig h found s
                    Err _    -> auto
            Let binds body ->
                match bound_sorts sig env binds
                    Ok ss ->
                        have bound_heads sig env binds ss
                        have sort_of_heads sig (list.reverse ss ++ env) body s
                    Err _ -> auto
            Lam _ v body   ->
                match sort_of sig (v :: env) body
                    Ok b  -> have sort_of_heads sig (v :: env) body b
                    Err _ -> auto
            All vs body ps ->
                let inner = binder_env vs ++ env
                match (check_sorts sig 0 (var_sorts vs), sort_of sig inner body)
                    (Ok _, Ok bs) ->
                        have check_sorts_ok sig 0 (var_sorts vs)
                        have sort_of_heads sig inner body bs
                        have check_patterns_ok sig inner ps
                    _             -> auto

lemma sorts_of_heads sig env ts ss : sig~Sig, env~List Sort, ts~List Term, ss~List Sort, sorts_of sig env ts == Ok ss
    ensures all_heads_ok sig ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                match (sort_of sig env t, sorts_of sig env rest)
                    (Ok s, Ok more) ->
                        have sort_of_heads sig env t s
                        have sorts_of_heads sig env rest more
                    _               -> auto

lemma bound_heads sig env bs ss : sig~Sig, env~List Sort, bs~List (Name, Term), ss~List Sort,
                                  bound_sorts sig env bs == Ok ss
    ensures binds_heads_ok sig bs
    proof
        match bs
            []             -> auto
            (_, t) :: rest ->
                match (sort_of sig env t, bound_sorts sig env rest)
                    (Ok s, Ok more) ->
                        have sort_of_heads sig env t s
                        have bound_heads sig env rest more
                    _               -> auto

lemma sort_of_scoped sig env t s : sig~Sig, env~List Sort, t~Term, s~Sort, sort_of sig env t == Ok s
    ensures scoped (len env) t
    proof
        match t
            Var i          -> have list.head_drop i env
            App _ args     ->
                match sorts_of sig env args
                    Ok found -> have sorts_of_scoped sig env args found
                    Err _    -> auto
            Let binds body ->
                match bound_sorts sig env binds
                    Ok ss ->
                        have bound_scoped sig env binds ss
                        have len (list.reverse ss) == len ss
                        have list.len_append (list.reverse ss) env
                        have sort_of_scoped sig (list.reverse ss ++ env) body s
                    Err _ -> auto
            Lam _ v body   ->
                match sort_of sig (v :: env) body
                    Ok b  -> have sort_of_scoped sig (v :: env) body b
                    Err _ -> auto
            All vs body ps ->
                let inner = binder_env vs ++ env
                match (check_sorts sig 0 (var_sorts vs), sort_of sig inner body)
                    (Ok _, Ok bs) ->
                        have binder_env_length vs
                        have list.len_append (binder_env vs) env
                        have sort_of_scoped sig inner body bs
                        have check_patterns_scoped sig inner ps
                    _             -> auto

lemma sorts_of_scoped sig env ts ss : sig~Sig, env~List Sort, ts~List Term, ss~List Sort, sorts_of sig env ts == Ok ss
    ensures all_scoped (len env) ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                match (sort_of sig env t, sorts_of sig env rest)
                    (Ok s, Ok more) ->
                        have sort_of_scoped sig env t s
                        have sorts_of_scoped sig env rest more
                    _               -> auto

lemma bound_scoped sig env bs ss : sig~Sig, env~List Sort, bs~List (Name, Term), ss~List Sort,
                                   bound_sorts sig env bs == Ok ss
    ensures binds_scoped (len env) bs and len ss == len bs
    proof
        match bs
            []             -> auto
            (_, t) :: rest ->
                match (sort_of sig env t, bound_sorts sig env rest)
                    (Ok s, Ok more) ->
                        have sort_of_scoped sig env t s
                        have bound_scoped sig env rest more
                    _               -> auto

lemma check_term_scoped sig env t want : sig~Sig, env~List Sort, t~Term, want~Sort, check_term sig env t want == Ok ()
    ensures scoped (len env) t
    proof
        match sort_of sig env t
            Ok s  -> have sort_of_scoped sig env t s
            Err _ -> auto

lemma check_patterns_scoped sig env ps : sig~Sig, env~List Sort, ps~List (List Term),
                                         check_patterns sig env ps == Ok ()
    ensures patterns_scoped (len env) ps
    proof
        match ps
            []        -> auto
            p :: rest ->
                match sorts_of sig env p
                    Ok ss ->
                        have sorts_of_scoped sig env p ss
                        have check_patterns_scoped sig env rest
                    Err _ -> auto

# A binder list's body has a variable for each binder.
lemma binder_env_length vs : vs~List (Name, Sort)
    ensures len (binder_env vs) == len vs
    proof
        have var_sorts_length vs
        have len (list.reverse (var_sorts vs)) == len (var_sorts vs)

export lemma var_sorts_length vs : vs~List (Name, Sort)
    ensures len (var_sorts vs) == len vs
    proof
        match vs
            []        -> auto
            _ :: rest -> have var_sorts_length rest

lemma head_grow sig a b c w h : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, h~Head, head_ok sig h
    ensures head_ok (grow sig a b c w) h
    proof
        match h
            Con d k args ->
                have ctor_grow sig a b c w d k
                have sort_ok_grow sig a b c w 0 (Data d args)
            Is d k       -> have ctor_grow sig a b c w d k
            Sel d k _    -> have ctor_grow sig a b c w d k
            ConstArr t   -> have sort_ok_grow sig a b c w 0 t
            EmptySeq t   -> have sort_ok_grow sig a b c w 0 t
            _            -> auto

lemma heads_grow sig a b c w t : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, t~Term, heads_ok sig t
    ensures heads_ok (grow sig a b c w) t
    proof
        match t
            Var _          -> auto
            App h args     ->
                have head_grow sig a b c w h
                have all_heads_grow sig a b c w args
            Let binds body ->
                have binds_heads_grow sig a b c w binds
                have heads_grow sig a b c w body
            Lam _ v body   ->
                have sort_ok_grow sig a b c w 0 v
                have heads_grow sig a b c w body
            All vs body ps ->
                have sorts_ok_grow sig a b c w 0 (var_sorts vs)
                have heads_grow sig a b c w body
                have patterns_heads_grow sig a b c w ps

lemma all_heads_grow sig a b c w ts : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, ts~List Term,
                                      all_heads_ok sig ts
    ensures all_heads_ok (grow sig a b c w) ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                have heads_grow sig a b c w t
                have all_heads_grow sig a b c w rest

lemma binds_heads_grow sig a b c w bs : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness,
                                        bs~List (Name, Term), binds_heads_ok sig bs
    ensures binds_heads_ok (grow sig a b c w) bs
    proof
        match bs
            []             -> auto
            (_, t) :: rest ->
                have heads_grow sig a b c w t
                have binds_heads_grow sig a b c w rest

lemma patterns_heads_grow sig a b c w ps : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness,
                                           ps~List (List Term), patterns_heads_ok sig ps
    ensures patterns_heads_ok (grow sig a b c w) ps
    proof
        match ps
            []        -> auto
            p :: rest ->
                have all_heads_grow sig a b c w p
                have patterns_heads_grow sig a b c w rest

lemma ctors_grow sig a b c w np cs : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, np~Nat,
                                     cs~List Ctor, ctors_ok sig np cs
    ensures ctors_ok (grow sig a b c w) np cs
    proof
        match cs
            []        -> auto
            k :: rest ->
                have sorts_ok_grow sig a b c w np (field_sorts k.fields)
                have ctors_grow sig a b c w np rest

lemma datatypes_grow sig a b c w ds : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness,
                                      ds~List Datatype, datatypes_ok sig ds
    ensures datatypes_ok (grow sig a b c w) ds
    proof
        match ds
            []        -> auto
            d :: rest ->
                have ctors_grow sig a b c w (len d.params) d.ctors
                have datatypes_grow sig a b c w rest

lemma defs_grow sig a b c w ds : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, ds~List Def,
                                 defs_ok sig ds
    ensures defs_ok (grow sig a b c w) ds
    proof
        match ds
            []        -> auto
            d :: rest ->
                have sorts_ok_grow sig a b c w 0 (var_sorts d.params)
                have sort_ok_grow sig a b c w 0 d.result
                have heads_grow sig a b c w d.body
                have defs_grow sig a b c w rest

lemma command_grow sig a b c w cmd : sig~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness, cmd~Command,
                                     command_ok sig cmd
    ensures command_ok (grow sig a b c w) cmd
    proof
        match cmd
            DeclareSort _       -> auto
            DeclareDatatypes ds -> have datatypes_grow sig a b c w ds
            DeclareFun f        ->
                have sorts_ok_grow sig a b c w 0 f.params
                have sort_ok_grow sig a b c w 0 f.result
            DefineFuns _ ds     -> have defs_grow sig a b c w ds
            Assume x _          ->
                have sorts_ok_grow sig a b c w 0 (var_sorts x.vars)
                have heads_grow sig a b c w x.body
                have patterns_heads_grow sig a b c w x.patterns
            Assert t _          -> have heads_grow sig a b c w t

lemma command_extend sig cmd x : sig~Sig, cmd~Command, x~Command, command_ok sig x
    ensures command_ok (extend sig cmd) x
    proof
        let no_sorts = array.from []
        let no_dts = array.from []
        let no_funs = array.from []
        let no_vals = array.from []
        have sig.sorts ++ no_sorts == sig.sorts
        have sig.datatypes ++ no_dts == sig.datatypes
        have sig.funs ++ no_funs == sig.funs
        have sig.values ++ no_vals == sig.values
        match cmd
            DeclareSort d       ->
                have extend sig cmd == grow sig (array.from [d]) no_dts no_funs no_vals
                have command_grow sig (array.from [d]) no_dts no_funs no_vals x
            DeclareDatatypes ds ->
                have extend sig cmd == grow sig no_sorts (array.from ds) no_funs (array.from (group_values sig ds))
                have command_grow sig no_sorts (array.from ds) no_funs (array.from (group_values sig ds)) x
            DeclareFun f        ->
                have extend sig cmd == grow sig no_sorts no_dts (array.from [f]) no_vals
                have command_grow sig no_sorts no_dts (array.from [f]) no_vals x
            DefineFuns _ ds     ->
                have extend sig cmd == grow sig no_sorts no_dts (array.from (def_funs ds)) no_vals
                have command_grow sig no_sorts no_dts (array.from (def_funs ds)) no_vals x
            _                   -> auto

lemma command_extend_all sig cmds x : sig~Sig, cmds~List Command, x~Command, command_ok sig x
    ensures command_ok (extend_all sig cmds) x
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have command_extend sig cmd x
                have command_extend_all (extend sig cmd) rest x

lemma check_sorts_ok sig np ss : sig~Sig, np~Nat, ss~List Sort, check_sorts sig np ss == Ok ()
    ensures sorts_ok sig np ss
    proof
        match ss
            []        -> auto
            _ :: rest -> have check_sorts_ok sig np rest

lemma check_term_heads sig env t want : sig~Sig, env~List Sort, t~Term, want~Sort, check_term sig env t want == Ok ()
    ensures heads_ok sig t
    proof
        match sort_of sig env t
            Ok s  -> have sort_of_heads sig env t s
            Err _ -> auto

lemma check_ctors_ok sig np cs : sig~Sig, np~Nat, cs~List Ctor, check_ctors sig np cs == Ok ()
    ensures ctors_ok sig np cs
    proof
        match cs
            []        -> auto
            k :: rest ->
                have check_sorts_ok sig np (field_sorts k.fields)
                have check_ctors_ok sig np rest

lemma check_datatypes_ok sig ds : sig~Sig, ds~List Datatype, check_datatypes sig ds == Ok ()
    ensures datatypes_ok sig ds
    proof
        match ds
            []        -> auto
            d :: rest ->
                have check_ctors_ok sig (len d.params) d.ctors
                have check_datatypes_ok sig rest

# `defs_ok` for definitions whose signatures were checked in `sig` and
# bodies in `big`, which `sig` grows into.
lemma check_defs_ok sig big a b c w ds : sig~Sig, big~Sig, a~Array SortDecl, b~Array Datatype, c~Array FunDecl, w~Array Witness,
                                         big == grow sig a b c w, ds~List Def,
                                         check_sigs sig ds == Ok (), check_bodies sig big ds == Ok ()
    ensures defs_ok big ds
    proof
        match ds
            []        -> auto
            d :: rest ->
                have check_sorts_ok sig 0 (var_sorts d.params)
                have sorts_ok_grow sig a b c w 0 (var_sorts d.params)
                have check_sort sig 0 d.result == Ok ()
                have sort_ok_grow sig a b c w 0 d.result
                let at = body_sig sig big d
                have check_term_heads at (binder_env d.params) d.body d.result
                have check_term_scoped at (binder_env d.params) d.body d.result
                have binder_env_length d.params
                have check_defs_ok sig big a b c w rest
                match d.kind
                    Recursive -> auto
                    Plain     -> have heads_grow sig a b c w d.body

lemma check_patterns_ok sig env ps : sig~Sig, env~List Sort, ps~List (List Term), check_patterns sig env ps == Ok ()
    ensures patterns_heads_ok sig ps
    proof
        match ps
            []        -> auto
            p :: rest ->
                match sorts_of sig env p
                    Ok ss ->
                        have sorts_of_heads sig env p ss
                        have check_patterns_ok sig env rest
                    Err _ -> auto

lemma checked_command_ok sig cmd : sig~Sig, cmd~Command, check_command sig cmd == Ok ()
    ensures command_ok (extend sig cmd) cmd
    proof
        let no_sorts = array.from []
        let no_dts = array.from []
        let no_funs = array.from []
        let no_vals = array.from []
        have sig.sorts ++ no_sorts == sig.sorts
        have sig.datatypes ++ no_dts == sig.datatypes
        match cmd
            DeclareSort _       -> auto
            DeclareDatatypes ds ->
                have check_datatypes_ok (extend sig cmd) ds
            DeclareFun f        ->
                have check_sorts_ok sig 0 f.params
                have check_sort sig 0 f.result == Ok ()
                have command_extend sig cmd cmd
                have sorts_ok sig 0 f.params
                have extend sig cmd == grow sig no_sorts no_dts (array.from [f]) no_vals
                have sorts_ok_grow sig no_sorts no_dts (array.from [f]) no_vals 0 f.params
                have sort_ok_grow sig no_sorts no_dts (array.from [f]) no_vals 0 f.result
            DefineFuns _ ds     ->
                have extend sig cmd == grow sig no_sorts no_dts (array.from (def_funs ds)) no_vals
                have check_defs_ok sig (extend sig cmd) no_sorts no_dts (array.from (def_funs ds)) no_vals ds
            Assume x _          ->
                have check_sorts_ok sig 0 (var_sorts x.vars)
                have check_term_heads sig (binder_env x.vars) x.body Bool
                have check_patterns_ok sig (binder_env x.vars) x.patterns
                have check_term_scoped sig (binder_env x.vars) x.body Bool
                have check_patterns_scoped sig (binder_env x.vars) x.patterns
                have binder_env_length x.vars
            Assert t _          ->
                have check_term_heads sig [] t Bool
                have check_term_scoped sig [] t Bool

lemma checked_commands_ok sig cmds : sig~Sig, cmds~List Command, check_all sig cmds == Ok ()
    ensures commands_ok (extend_all sig cmds) cmds
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have check_command sig cmd == Ok ()
                have checked_command_ok sig cmd
                have command_extend_all (extend sig cmd) rest cmd
                have checked_commands_ok (extend sig cmd) rest

# Everything a context's commands name is declared in it.
export lemma commands_well_formed c : c~Context
    ensures commands_ok (signature c) (commands c)
    proof
        have checked_commands_ok empty_sig c.commands

# Every head of a fact is declared in the context, and it has no free
# variables.
export lemma fact_heads c t : c~Context, t~Term, fact_ok c t
    ensures heads_ok (signature c) t and scoped 0 t
    proof
        have check_term_heads c.sig [] t Bool
        have check_term_scoped c.sig [] t Bool

# Every head of terms of the context is declared in it.
export lemma terms_heads c ts : c~Context, ts~List Term, terms_ok c ts
    ensures all_heads_ok (signature c) ts and all_scoped 0 ts
    proof
        match sorts_of c.sig [] ts
            Ok ss ->
                have sorts_of_heads c.sig [] ts ss
                have sorts_of_scoped c.sig [] ts ss
            Err _ -> auto

# ── What a `Plain` body applies ──────────────────────────────────────────────

# Whether every function `t` applies is numbered below `n`.
export transparent fn funs_below n t -> r : n~Nat, t~Term, r~Bool
    match t
        Var _          -> True
        App h args     -> head_below n h and all_funs_below n args
        Let binds body -> binds_funs_below n binds and funs_below n body
        Lam _ _ body   -> funs_below n body
        All _ body ps  -> funs_below n body and patterns_funs_below n ps

# Whether `t` has no `forall` (`All`) in it: such a term has a value in a
# model that answers every read (`model.total_has_value`). A `lambda`'s
# body is looked into, as every other part is.
export transparent fn quantifier_free t -> r : t~Term, r~Bool
    match t
        Var _          -> True
        App _ args     -> all_quantifier_free args
        Let binds body -> binds_quantifier_free binds and quantifier_free body
        Lam _ _ body   -> quantifier_free body
        All _ _ _      -> False

export transparent fn all_quantifier_free ts -> r : ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> quantifier_free t and all_quantifier_free rest

export transparent fn binds_quantifier_free bs -> r : bs~List (Name, Term), r~Bool
    match bs
        []             -> True
        (_, t) :: rest -> quantifier_free t and binds_quantifier_free rest

export transparent fn patterns_quantifier_free ps -> r : ps~List (List Term), r~Bool
    match ps
        []        -> True
        p :: rest -> all_quantifier_free p and patterns_quantifier_free rest

# Whether no command of `c` has a `forall` inside a formula (`All`): not a
# fact, an axiom's body or patterns (a `lambda` in a pattern looked into,
# as in a body), nor a definition's body.
export transparent fn context_quantifier_free c -> r : c~Context, r~Bool
    commands_quantifier_free c.commands

export transparent fn commands_quantifier_free cs -> r : cs~List Command, r~Bool
    match cs
        []                      -> True
        Assert t _ :: rest      -> quantifier_free t and commands_quantifier_free rest
        Assume a _ :: rest      ->
            quantifier_free a.body and patterns_quantifier_free a.patterns and commands_quantifier_free rest
        DefineFuns _ ds :: rest -> defs_quantifier_free ds and commands_quantifier_free rest
        _ :: rest               -> commands_quantifier_free rest

export transparent fn defs_quantifier_free ds -> r : ds~List Def, r~Bool
    match ds
        []        -> True
        d :: rest -> quantifier_free d.body and defs_quantifier_free rest

export transparent fn head_below n h -> r : n~Nat, h~Head, r~Bool
    match h
        Fun f -> f < n
        _     -> True

export transparent fn all_funs_below n ts -> r : n~Nat, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> funs_below n t and all_funs_below n rest

export transparent fn patterns_funs_below n ps -> r : n~Nat, ps~List (List Term), r~Bool
    match ps
        []        -> True
        p :: rest -> all_funs_below n p and patterns_funs_below n rest

export transparent fn binds_funs_below n bs -> r : n~Nat, bs~List (Name, Term), r~Bool
    match bs
        []             -> True
        (_, t) :: rest -> funs_below n t and binds_funs_below n rest

# Whether each `Plain` definition of `ds`, with its function's number,
# applies only functions numbered below its own.
export transparent fn plains_below ds -> r : ds~List (Nat, Def), r~Bool
    match ds
        []             -> True
        (n, d) :: rest -> (d.kind == Recursive or funs_below n d.body) and plains_below rest

lemma heads_below sig n t : sig~Sig, n~Nat, len sig.funs <= n, t~Term, heads_ok sig t
    ensures funs_below n t
    proof
        match t
            Var _          -> auto
            App _ args     -> have all_heads_below sig n args
            Let binds body ->
                have binds_heads_below sig n binds
                have heads_below sig n body
            Lam _ _ body   -> have heads_below sig n body
            All _ body ps  ->
                have heads_below sig n body
                have patterns_heads_below sig n ps

lemma patterns_heads_below sig n ps : sig~Sig, n~Nat, len sig.funs <= n, ps~List (List Term), patterns_heads_ok sig ps
    ensures patterns_funs_below n ps
    proof
        match ps
            []        -> auto
            p :: rest ->
                have all_heads_below sig n p
                have patterns_heads_below sig n rest

lemma all_heads_below sig n ts : sig~Sig, n~Nat, len sig.funs <= n, ts~List Term, all_heads_ok sig ts
    ensures all_funs_below n ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                have heads_below sig n t
                have all_heads_below sig n rest

lemma binds_heads_below sig n bs : sig~Sig, n~Nat, len sig.funs <= n, bs~List (Name, Term), binds_heads_ok sig bs
    ensures binds_funs_below n bs
    proof
        match bs
            []             -> auto
            (_, t) :: rest ->
                have heads_below sig n t
                have binds_heads_below sig n rest

lemma plains_append xs ys : xs~List (Nat, Def), ys~List (Nat, Def), plains_below xs, plains_below ys
    ensures plains_below (xs ++ ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have plains_append rest ys

# Definitions numbered from `n`, at or after the functions of `sig`, whose
# bodies were checked with `sig` for the `Plain` ones.
lemma numbered_plains sig big n ds : sig~Sig, big~Sig, n~Nat, len sig.funs <= n, ds~List Def,
                                     check_bodies sig big ds == Ok ()
    ensures plains_below (numbered n ds)
    proof
        match ds
            []        -> auto
            d :: rest ->
                have numbered_plains sig big (n + 1) rest
                match d.kind
                    Recursive -> auto
                    Plain     ->
                        have check_term_heads sig (binder_env d.params) d.body d.result
                        have heads_below sig n d.body

lemma checked_plains sig cmds : sig~Sig, cmds~List Command, check_all sig cmds == Ok ()
    ensures plains_below (defs_in (len sig.funs) cmds)
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have check_command sig cmd == Ok ()
                have checked_plains (extend sig cmd) rest
                match cmd
                    DefineFuns _ ds ->
                        have list.len_map def_fun ds
                        have array.len_from (def_funs ds)
                        have len (extend sig cmd).funs == len sig.funs + len ds
                        have numbered_plains sig (extend sig cmd) (len sig.funs) ds
                        have plains_append (numbered (len sig.funs) ds) (defs_in (len sig.funs + len ds) rest)
                    DeclareFun _    -> have len (extend sig cmd).funs == len sig.funs + 1
                    _               -> have (extend sig cmd).funs == sig.funs

# Every function a `Plain` definition's body applies is numbered below the
# definition's own: it was declared before the definition's command.
export lemma plain_bodies c : c~Context
    ensures plains_below (defs c)
    proof
        have checked_plains empty_sig c.commands

# ── Where a definition is in the signature ───────────────────────────────────

# Whether each definition of `ds`, with its number, is declared as that
# function of `funs`.
export transparent fn defs_declared funs ds -> r : funs~Array FunDecl, ds~List (Nat, Def), r~Bool
    match ds
        []             -> True
        (n, d) :: rest -> n < len funs and funs[n] == def_fun d and defs_declared funs rest

# Whether `funs` from `base` holds `xs` from `i` on.
fn agrees funs base xs i -> r : funs~Array FunDecl, base~Nat, xs~Array FunDecl, i~Nat, i <= len xs, r~Bool
    decreasing len xs - i
    if i >= len xs then True else base + i < len funs and funs[base + i] == xs[i] and agrees funs base xs (i + 1)

lemma agrees_append pre xs i : pre~Array FunDecl, xs~Array FunDecl, i~Nat, i <= len xs
    ensures agrees (pre ++ xs) (len pre) xs i
    proof
        decreasing len xs - i
        if i < len xs
            have (pre ++ xs)[len pre + i] == xs[i]
            have agrees_append pre xs (i + 1)
        else
            auto

lemma agrees_tail funs base x xs i : funs~Array FunDecl, base~Nat, x~FunDecl, xs~List FunDecl, i~Nat,
                                     i <= len xs, agrees funs base (array.from (x :: xs)) (i + 1)
    ensures agrees funs (base + 1) (array.from xs) i
    proof
        decreasing len xs - i
        have array.len_from xs
        if i < len xs
            have array.from_cons x xs (i + 1)
            have agrees funs base (array.from (x :: xs)) (i + 2)
            have agrees_tail funs base x xs (i + 1)
        else
            auto

lemma numbered_declared funs base ds : funs~Array FunDecl, base~Nat, ds~List Def,
                                       agrees funs base (array.from (def_funs ds)) 0
    ensures defs_declared funs (numbered base ds)
    proof
        match ds
            []        -> auto
            d :: rest ->
                have def_funs ds == def_fun d :: def_funs rest
                have array.from_cons (def_fun d) (def_funs rest) 0
                have agrees_tail funs base (def_fun d) (def_funs rest) 0
                have numbered_declared funs (base + 1) rest

lemma declared_append funs xs ys : funs~Array FunDecl, xs~List (Nat, Def), ys~List (Nat, Def), defs_declared funs xs,
                                   defs_declared funs ys
    ensures defs_declared funs (xs ++ ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have declared_append funs rest ys

lemma declared_grow funs more ds : funs~Array FunDecl, more~Array FunDecl, ds~List (Nat, Def), defs_declared funs ds
    ensures defs_declared (funs ++ more) ds
    proof
        match ds
            []             -> auto
            (n, _) :: rest ->
                have (funs ++ more)[n] == funs[n]
                have declared_grow funs more rest

lemma declared_extend sig cmd ds : sig~Sig, cmd~Command, ds~List (Nat, Def), defs_declared sig.funs ds
    ensures defs_declared (extend sig cmd).funs ds
    proof
        match cmd
            DeclareFun f    -> have declared_grow sig.funs (array.from [f]) ds
            DefineFuns _ fs -> have declared_grow sig.funs (array.from (def_funs fs)) ds
            _               -> have (extend sig cmd).funs == sig.funs

lemma declared_extend_all sig cmds ds : sig~Sig, cmds~List Command, ds~List (Nat, Def), defs_declared sig.funs ds
    ensures defs_declared (extend_all sig cmds).funs ds
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have declared_extend sig cmd ds
                have declared_extend_all (extend sig cmd) rest ds

lemma defs_in_declared sig cmds : sig~Sig, cmds~List Command
    ensures defs_declared (extend_all sig cmds).funs (defs_in (len sig.funs) cmds)
    proof
        match cmds
            []          -> auto
            cmd :: rest ->
                have defs_in_declared (extend sig cmd) rest
                match cmd
                    DefineFuns _ ds ->
                        let more = array.from (def_funs ds)
                        have (extend sig cmd).funs == sig.funs ++ more
                        have list.len_map def_fun ds
                        have array.len_from (def_funs ds)
                        have len (extend sig cmd).funs == len sig.funs + len ds
                        have agrees_append sig.funs more 0
                        have numbered_declared (extend sig cmd).funs (len sig.funs) ds
                        have declared_extend_all (extend sig cmd) rest (numbered (len sig.funs) ds)
                        let all = (extend_all (extend sig cmd) rest).funs
                        have declared_append all (numbered (len sig.funs) ds) (defs_in (len sig.funs + len ds) rest)
                    DeclareFun _    -> have len (extend sig cmd).funs == len sig.funs + 1
                    _               -> have (extend sig cmd).funs == sig.funs

# The definitions' numbers are their functions' in the signature: the
# `n`-th function of `signature c` is the one `(n, d)` of `defs c` defines.
export lemma defs_in_signature c : c~Context
    ensures defs_declared (signature c).funs (defs c)
    proof
        have defs_in_declared empty_sig c.commands

# ── Boolean structure ────────────────────────────────────────────────────────
# How a term is built from Boolean connectives, seen through `let`: a
# connective under a `let` is the connective of its parts, each under the
# same `let` (`under`). The certificate checker (`smt.cert`) reads clauses
# off it; `smt.model` says what it means (`model.and_meaning` and the rest).

# The outermost connective of a term, and its parts.
export enum Connective
    # Not a connective (or one this doesn't look into).
    Atom
    # `true` or `false`.
    ConstOf b     : b~Bool
    # `(not a)`.
    NotOf a       : a~Term
    # `(and p …)`, at least one part.
    AndOf ps      : ps~List Term
    # `(or p …)`, at least one part.
    OrOf ps       : ps~List Term
    # `(=> a b)`.
    ImpliesOf a b : a~Term, b~Term
    # `(ite p a b)`.
    IteOf p a b   : p~Term, a~Term, b~Term
    # `(= a b)`; a connective only where `a` and `b` are `Bool`s.
    IffOf a b     : a~Term, b~Term

export transparent fn structure t -> s : t~Term, s~Connective
    match t
        App (Boolean b) []        -> ConstOf b
        App (Prim Not) [a]        -> NotOf a
        App (Prim And) (p :: ps)  -> AndOf (p :: ps)
        App (Prim Or) (p :: ps)   -> OrOf (p :: ps)
        App (Prim Implies) [a, b] -> ImpliesOf a b
        App (Prim Ite) [p, a, b]  -> IteOf p a b
        App (Prim Eq) [a, b]      -> IffOf a b
        Let binds body            -> under binds (structure body)
        _                         -> Atom

# A shape's parts, each under the `let` binding `binds`. A constant under a
# `let` is left an atom.
export transparent fn under binds s -> r : binds~List (Name, Term), s~Connective, r~Connective
    match s
        Atom          -> Atom
        ConstOf _     -> Atom
        NotOf a       -> NotOf (Let binds a)
        AndOf ps      -> AndOf (list.map (\p -> Let binds p) ps)
        OrOf ps       -> OrOf (list.map (\p -> Let binds p) ps)
        ImpliesOf a b -> ImpliesOf (Let binds a) (Let binds b)
        IteOf p a b   -> IteOf (Let binds p) (Let binds a) (Let binds b)
        IffOf a b     -> IffOf (Let binds a) (Let binds b)

# ── What `sort_of` and `apply_sort` give, by form ────────────────────────────
# Their bodies are sealed outside this module, so each case is stated here
# as an equation: exactly what the function gives for a term of that form,
# or a head of that kind. Proved from the definitions.

# The terms a `let` binds, in order.
export transparent fn bind_terms binds -> ts : binds~List (Name, Term), ts~List Term
    match binds
        []             -> []
        (_, t) :: rest -> t :: bind_terms rest

lemma bound_sorts_terms sig env binds : sig~Sig, env~List Sort, binds~List (Name, Term)
    ensures bound_sorts sig env binds == sorts_of sig env (bind_terms binds)
    proof
        match binds
            []             -> auto
            (_, _) :: rest -> have bound_sorts_terms sig env rest

export lemma sort_of_var sig env i : sig~Sig, env~List Sort, i~Nat
    ensures sort_of sig env (Var i)
        == match element i env
            Some s -> Ok s
            None   -> Err (Unbound i)

export lemma sort_of_app sig env h args : sig~Sig, env~List Sort, h~Head, args~List Term
    ensures sort_of sig env (App h args)
        == match sorts_of sig env args
            Ok found -> apply_sort sig h found
            Err e    -> Err e

export lemma sort_of_let sig env binds body : sig~Sig, env~List Sort, binds~List (Name, Term), body~Term
    ensures sort_of sig env (Let binds body)
        == match binds
            [] -> Err EmptyLet
            _  ->
                match sorts_of sig env (bind_terms binds)
                    Ok ss -> sort_of sig (list.reverse ss ++ env) body
                    Err e -> Err e
    proof
        have bound_sorts_terms sig env binds

export lemma sort_of_lam sig env x s body : sig~Sig, env~List Sort, x~Name, s~Sort, body~Term
    ensures sort_of sig env (Lam x s body)
        == match sort_ok sig 0 s
            False -> Err (BadSort s)
            True  ->
                match sort_of sig (s :: env) body
                    Ok b  -> Ok (Arr s b)
                    Err e -> Err e

export lemma sorts_of_nil sig env : sig~Sig, env~List Sort
    ensures sorts_of sig env [] == Ok []

export lemma sorts_of_cons sig env t ts : sig~Sig, env~List Sort, t~Term, ts~List Term
    ensures sorts_of sig env (t :: ts)
        == match sort_of sig env t
            Ok s  ->
                match sorts_of sig env ts
                    Ok ss -> Ok (s :: ss)
                    Err e -> Err e
            Err e -> Err e

export lemma apply_fun sig f found : sig~Sig, f~Nat, found~List Sort
    ensures apply_sort sig (Fun f) found
        == if f < len sig.funs and sig.funs[f].params == found then Ok sig.funs[f].result else Err (BadApply (Fun f) found)

export lemma apply_con sig d k args found : sig~Sig, d~Nat, k~Nat, args~List Sort, found~List Sort
    ensures apply_sort sig (Con d k args) found
        == match ctor sig d k
            Some c ->
                if sort_ok sig 0 (Data d args) and list.map (instantiate args) (field_sorts c.fields) == found
                    Ok (Data d args)
                else
                    Err (BadApply (Con d k args) found)
            None   -> Err (BadApply (Con d k args) found)

export lemma apply_is sig d k found : sig~Sig, d~Nat, k~Nat, found~List Sort
    ensures apply_sort sig (Is d k) found
        == match (ctor sig d k, found)
            (Some _, [Data e _]) -> if e == d then Ok Bool else Err (BadApply (Is d k) found)
            _                    -> Err (BadApply (Is d k) found)

export lemma apply_sel sig d k j found : sig~Sig, d~Nat, k~Nat, j~Nat, found~List Sort
    ensures apply_sort sig (Sel d k j) found
        == match (ctor sig d k, found)
            (Some c, [Data e args]) ->
                if e == d
                    match element j c.fields
                        Some f -> Ok (instantiate args f.sort)
                        None   -> Err (BadApply (Sel d k j) found)
                else
                    Err (BadApply (Sel d k j) found)
            _                       -> Err (BadApply (Sel d k j) found)

export lemma apply_num sig n found : sig~Sig, n~Nat, found~List Sort
    ensures apply_sort sig (Num n) found == if found == [] then Ok Int else Err (BadApply (Num n) found)

export lemma apply_boolean sig b found : sig~Sig, b~Bool, found~List Sort
    ensures apply_sort sig (Boolean b) found == if found == [] then Ok Bool else Err (BadApply (Boolean b) found)

export lemma apply_const_arr sig s found : sig~Sig, s~Sort, found~List Sort
    ensures apply_sort sig (ConstArr s) found
        == match s
            Arr _ v -> if sort_ok sig 0 s and found == [v] then Ok s else Err (BadApply (ConstArr s) found)
            _       -> Err (BadApply (ConstArr s) found)

export lemma apply_empty_seq sig s found : sig~Sig, s~Sort, found~List Sort
    ensures apply_sort sig (EmptySeq s) found
        == match s
            Seq _ -> if sort_ok sig 0 s and found == [] then Ok s else Err (BadApply (EmptySeq s) found)
            _     -> Err (BadApply (EmptySeq s) found)

export lemma apply_prim sig op found : sig~Sig, op~Op, found~List Sort
    ensures apply_sort sig (Prim op) found
        == match prim_sort op found
            Some s -> Ok s
            None   -> Err (BadApply (Prim op) found)

# ── Every sort a term has is a sort of the context ───────────────────────────

# Whether the `f`-th function of `sig`, if there is one, has parameters and
# a result that are sorts of `sig`.
export transparent fn fun_ok sig f -> r : sig~Sig, f~Nat, r~Bool
    if f < len sig.funs then sorts_ok sig 0 sig.funs[f].params and sort_ok sig 0 sig.funs[f].result else True

lemma param_sorts ps : ps~List (Name, Sort)
    ensures list.map (\(_, s) -> s) ps == var_sorts ps
    proof
        match ps
            []        -> auto
            _ :: rest -> have param_sorts rest

# The functions `starts_at` places from `n` are those of definitions whose
# sorts are sorts of `sig`.
lemma defined_ok sig fs n ds f : sig~Sig, fs~Array FunDecl, n~Nat, ds~List Def, f~Nat, defs_ok sig ds,
                                 starts_at fs n (def_funs ds), n <= f, f < n + len ds
    ensures sorts_ok sig 0 fs[f].params and sort_ok sig 0 fs[f].result
    proof
        match ds
            []        -> auto
            d :: rest ->
                have param_sorts d.params
                if f == n then auto else have defined_ok sig fs (n + 1) rest f

lemma fun_ok_extend sig cmd f : sig~Sig, cmd~Command, f~Nat, check_command sig cmd == Ok (),
                                before: forall g : g~Nat, fun_ok sig g
    ensures fun_ok (extend sig cmd) f
    proof
        have before f
        let none_s = array.from []
        let none_d = array.from []
        let none_f = array.from []
        let none_w = array.from []
        if f < len sig.funs
            match cmd
                DeclareSort d       ->
                    # `grow` appends an empty array of functions, which `extend` leaves alone.
                    have extend sig cmd == grow sig (array.from [d]) none_d none_f none_w
                    have sorts_ok_grow sig (array.from [d]) none_d none_f none_w 0 sig.funs[f].params
                    have sort_ok_grow sig (array.from [d]) none_d none_f none_w 0 sig.funs[f].result
                DeclareDatatypes ds ->
                    let b = array.from ds
                    let w = array.from (group_values sig ds)
                    # `grow` appends an empty array of functions, which `extend` leaves alone.
                    have extend sig cmd == grow sig none_s b none_f w
                    have sorts_ok_grow sig none_s b none_f w 0 sig.funs[f].params
                    have sort_ok_grow sig none_s b none_f w 0 sig.funs[f].result
                DeclareFun d        ->
                    let fs = array.from [d]
                    have sorts_ok_grow sig none_s none_d fs none_w 0 sig.funs[f].params
                    have sort_ok_grow sig none_s none_d fs none_w 0 sig.funs[f].result
                DefineFuns _ ds     ->
                    let fs = array.from (def_funs ds)
                    have sorts_ok_grow sig none_s none_d fs none_w 0 sig.funs[f].params
                    have sort_ok_grow sig none_s none_d fs none_w 0 sig.funs[f].result
                _                   -> auto
        else
            have checked_command_ok sig cmd
            match cmd
                DeclareFun d    ->
                    have funs_declare sig d
                    have array.from_cons d [] 0
                DefineFuns s ds ->
                    let fs = array.from (def_funs ds)
                    have funs_define sig s ds
                    have list.len_map def_fun ds
                    have starts_at_from_list (def_funs ds)
                    have starts_at_append sig.funs fs 0 (def_funs ds)
                    if f < len (extend sig cmd).funs then have defined_ok (extend sig cmd) (extend sig cmd).funs (len sig.funs) ds f else auto
                _               -> auto

lemma funs_ok_extend sig cmd : sig~Sig, cmd~Command, check_command sig cmd == Ok (),
                               before: forall g : g~Nat, fun_ok sig g
    ensures forall f : f~Nat, fun_ok (extend sig cmd) f
    proof
        have fun_ok_extend sig cmd f

lemma funs_ok_after sig cmds f : sig~Sig, cmds~List Command, check_all sig cmds == Ok (),
                                 before: forall g : g~Nat, fun_ok sig g, f~Nat
    ensures fun_ok (extend_all sig cmds) f
    proof
        match cmds
            []          -> have before f
            cmd :: rest ->
                have funs_ok_extend sig cmd
                have funs_ok_after (extend sig cmd) rest f

# Every function of a context has parameters and a result that are sorts
# of it.
export lemma funs_well_sorted c : c~Context
    ensures forall f : f~Nat, fun_ok (signature c) f
    proof
        have funs_ok_after empty_sig c.commands f

lemma sorts_ok_nth sig np ss i : sig~Sig, np~Nat, ss~List Sort, i~Nat, sorts_ok sig np ss
    ensures match element i ss
        Some s -> sort_ok sig np s
        None   -> True
    proof
        match ss
            []        -> auto
            x :: rest ->
                match i
                    0 -> auto
                    _ ->
                        have element_cons x rest (i - 1)
                        have sorts_ok_nth sig np rest (i - 1)

# A sort whose parameters are below `np` is a sort without parameters once
# they are `np` sorts.
export lemma instantiate_ok sig np args s : sig~Sig, np~Nat, args~List Sort, s~Sort, sort_ok sig np s,
                                            len args == np, sorts_ok sig 0 args
    ensures sort_ok sig 0 (instantiate args s)
    proof
        match s
            Seq e     -> have instantiate_ok sig np args e
            Arr i v   ->
                have instantiate_ok sig np args i
                have instantiate_ok sig np args v
            Data _ ss ->
                have instantiates_ok sig np args ss
                have list.len_map (instantiate args) ss
            Unin _ ss ->
                have instantiates_ok sig np args ss
                have list.len_map (instantiate args) ss
            Param k   -> have sorts_ok_nth sig 0 args k
            _         -> auto

export lemma instantiates_ok sig np args ss : sig~Sig, np~Nat, args~List Sort, ss~List Sort, sorts_ok sig np ss,
                                              len args == np, sorts_ok sig 0 args
    ensures sorts_ok sig 0 (list.map (instantiate args) ss)
    proof
        match ss
            []        -> auto
            s :: rest ->
                have instantiate_ok sig np args s
                have instantiates_ok sig np args rest

lemma ctors_ok_nth sig np cs k : sig~Sig, np~Nat, cs~List Ctor, k~Nat, ctors_ok sig np cs
    ensures match element k cs
        Some c -> sorts_ok sig np (field_sorts c.fields)
        None   -> True
    proof
        match cs
            []        -> auto
            _ :: rest ->
                match k
                    0 -> auto
                    _ -> have ctors_ok_nth sig np rest (k - 1)

lemma fields_ok_nth sig np fs j : sig~Sig, np~Nat, fs~List Field, j~Nat, sorts_ok sig np (field_sorts fs)
    ensures match element j fs
        Some f -> sort_ok sig np f.sort
        None   -> True
    proof
        match fs
            []        -> auto
            _ :: rest ->
                match j
                    0 -> auto
                    _ -> have fields_ok_nth sig np rest (j - 1)

export lemma sorts_ok_reverse_append sig ss env : sig~Sig, ss~List Sort, env~List Sort, sorts_ok sig 0 ss, sorts_ok sig 0 env
    ensures sorts_ok sig 0 (list.reverse ss ++ env)
    proof
        match ss
            []        -> have len (list.reverse ss) == len ss
            s :: rest ->
                have list.reverse_cons_append rest s env
                have sorts_ok_reverse_append sig rest (s :: env)

# The sort `apply_sort` gives from argument sorts of the context is one of
# its sorts.
lemma apply_ok c h found s : c~Context, h~Head, found~List Sort, s~Sort, sorts_ok (signature c) 0 found,
                             apply_sort (signature c) h found == Ok s
    ensures sort_ok (signature c) 0 s
    proof
        let sig = signature c
        match h
            Fun f     -> have funs_well_sorted c f
            Sel d k j ->
                match (ctor sig d k, found)
                    (Some kc, [Data _ args]) ->
                        have datatypes_hold c d
                        have ctors_ok_nth sig (len sig.datatypes[d].params) sig.datatypes[d].ctors k
                        have fields_ok_nth sig (len sig.datatypes[d].params) kc.fields j
                        match element j kc.fields
                            Some fd -> have instantiate_ok sig (len sig.datatypes[d].params) args fd.sort
                            None    -> auto
                    _                        -> auto
            _         -> auto

# Every sort a term of the context has, where its variables' sorts are the
# context's, is a sort of the context.
export lemma sort_of_ok c env t s : c~Context, env~List Sort, t~Term, s~Sort, sorts_ok (signature c) 0 env,
                                    sort_of (signature c) env t == Ok s
    ensures sort_ok (signature c) 0 s
    proof
        let sig = signature c
        match t
            Var i          -> have sorts_ok_nth sig 0 env i
            App h args     ->
                match sorts_of sig env args
                    Ok found ->
                        have sorts_of_ok c env args found
                        have apply_ok c h found s
                    Err _    -> auto
            Let binds body ->
                match bound_sorts sig env binds
                    Ok ss ->
                        have bound_sorts_ok c env binds ss
                        have sorts_ok_reverse_append sig ss env
                        have sort_of_ok c (list.reverse ss ++ env) body s
                    Err _ -> auto
            Lam _ v body   ->
                match sort_of sig (v :: env) body
                    Ok b  -> have sort_of_ok c (v :: env) body b
                    Err _ -> auto
            All _ _ _      -> auto

export lemma sorts_of_ok c env ts ss : c~Context, env~List Sort, ts~List Term, ss~List Sort, sorts_ok (signature c) 0 env,
                                       sorts_of (signature c) env ts == Ok ss
    ensures sorts_ok (signature c) 0 ss
    proof
        match ts
            []        -> auto
            t :: rest ->
                match (sort_of (signature c) env t, sorts_of (signature c) env rest)
                    (Ok s, Ok more) ->
                        have sort_of_ok c env t s
                        have sorts_of_ok c env rest more
                    _               -> auto

lemma bound_sorts_ok c env bs ss : c~Context, env~List Sort, bs~List (Name, Term), ss~List Sort,
                                   sorts_ok (signature c) 0 env, bound_sorts (signature c) env bs == Ok ss
    ensures sorts_ok (signature c) 0 ss
    proof
        match bs
            []             -> auto
            (_, t) :: rest ->
                match (sort_of (signature c) env t, bound_sorts (signature c) env rest)
                    (Ok s, Ok more) ->
                        have sort_of_ok c env t s
                        have bound_sorts_ok c env rest more
                    _               -> auto

# ── What `check_term`, `axiom_ok` and `def_ok` give ──────────────────────────
# Sealed outside this module, so stated here as equations, as `sort_of`'s
# cases are above.

export lemma check_term_def sig env t want : sig~Sig, env~List Sort, t~Term, want~Sort
    ensures check_term sig env t want
        == match sort_of sig env t
            Ok s  -> if s == want then Ok () else Err (Expected want s)
            Err e -> Err e

export lemma axiom_ok_def c a : c~Context, a~Axiom
    ensures axiom_ok c a == (check_term (signature c) (binder_env a.vars) a.body Bool == Ok ())

export lemma fact_ok_def c t : c~Context, t~Term
    ensures fact_ok c t == (check_term (signature c) [] t Bool == Ok ())

export lemma binder_env_def vs : vs~List (Name, Sort)
    ensures binder_env vs == list.reverse (var_sorts vs)

# A definition of `c` is its function of the signature, with its body of
# its result sort where its parameters are bound.
export lemma def_ok_def c n d : c~Context, n~Nat, d~Def
    ensures def_ok c n d
        == (n < len (signature c).funs and (signature c).funs[n] == def_fun d
            and check_term (signature c) (binder_env d.params) d.body d.result == Ok ())

# The function a definition declares takes its parameters' sorts.
export lemma def_fun_params d : d~Def
    ensures (def_fun d).params == var_sorts d.params and (def_fun d).result == d.result
    proof
        have param_sorts d.params

lemma defs_ok_in_contains c ds n d : c~Context, ds~List (Nat, Def), n~Nat, d~Def, defs_ok_in c ds, contains ds (n, d)
    ensures def_ok c n d
    proof
        match ds
            []        -> auto
            _ :: rest -> if list.head ds == Some (n, d) then auto else have defs_ok_in_contains c rest n d

# Every definition of a context is one in that sense.
export lemma def_of_context c n d : c~Context, n~Nat, d~Def, contains (defs c) (n, d)
    ensures def_ok c n d
    proof
        have defs_well_sorted c
        have defs_ok_in_contains c (defs c) n d

# ── Subterms and instances of definitions ────────────────────────────────────
# What `smt.cert`'s `Unfold` step names (#893): the closed subterms of the
# terms a refutation uses, at whose values `cert.checks_sound` asks for the
# definitions' equations, and a definition's body with its arguments put
# in.

# Every subterm of `ts` reached through applications only, in order: each
# term, then, if it is an application, the same of its arguments. A
# variable, a `let` and a `lambda` are kept whole, and nothing under them is
# listed (nothing under a binder; a `let`'s bound terms, which aren't under
# it, aren't listed either).
export transparent fn closed_subterms ts -> r : ts~List Term, r~List Term
    match ts
        []        -> []
        t :: rest ->
            match t
                App _ args -> t :: closed_subterms args ++ closed_subterms rest
                _          -> t :: closed_subterms rest

# `body` with each of its parameters, bound outside it, replaced by its
# argument: `Var (j + i)` under `j` binders of the body is the argument
# that `Var i` names at the top (`Var 0` the last of `args`). The
# arguments are put in unshifted: meant for closed ones.
export transparent fn instance_of body args -> r : body~Term, args~List Term, r~Term
    instance_at 0 (list.reverse args) body

# `t`, under `j` binders of the body, with the arguments `rargs` (the last
# first) put in. The `None` arm isn't reached for a body of its
# definition's sort with as many arguments as parameters (`instance_sort`):
# every variable of such a body is bound in it or names a parameter.
export transparent fn instance_at j rargs t -> r : j~Nat, rargs~List Term, t~Term, r~Term
    match t
        Var i          ->
            if i < j
                t
            else
                match element (i - j) rargs
                    Some a -> a
                    None   -> Var (i - len rargs)
        App h args     -> App h (instances_at j rargs args)
        Let binds body -> Let (binds_at j rargs binds) (instance_at (j + len binds) rargs body)
        Lam x s body   -> Lam x s (instance_at (j + 1) rargs body)
        All vs body ps -> All vs (instance_at (j + len vs) rargs body) (patterns_at (j + len vs) rargs ps)

export transparent fn instances_at j rargs ts -> r : j~Nat, rargs~List Term, ts~List Term, r~List Term
    match ts
        []        -> []
        t :: rest -> instance_at j rargs t :: instances_at j rargs rest

export transparent fn binds_at j rargs bs -> r : j~Nat, rargs~List Term, bs~List (Name, Term), r~List (Name, Term)
    match bs
        []             -> []
        (n, t) :: rest -> (n, instance_at j rargs t) :: binds_at j rargs rest

export transparent fn patterns_at j rargs ps -> r : j~Nat, rargs~List Term, ps~List (List Term), r~List (List Term)
    match ps
        []        -> []
        p :: rest -> instances_at j rargs p :: patterns_at j rargs rest

# The definition of the `n`-th function: the first in `ds`.
# `std.collection.list.lookup n ds`, written out (to be replaced, #1412:
# `std` has no lemma that `lookup`'s answer is listed, which
# `definition_listed` gives).
export transparent fn definition ds n -> r : ds~List (Nat, Def), n~Nat, r~Option Def
    match ds
        []             -> None
        (g, d) :: rest -> if g == n then Some d else definition rest n

# The first definition is one of them: for `lookup`, the lemma #1412 asks
# `std` for (`lookup k ps == Some d` gives `contains ps (k, d)`); this goes
# when `definition` does.
export lemma definition_listed ds n d : ds~List (Nat, Def), n~Nat, d~Def, definition ds n == Some d
    ensures contains ds (n, d)
    proof
        match ds
            []             -> auto
            (g, e) :: rest -> if g == n then auto else have definition_listed rest n d

# How many variables, applications, `let`s, `lambda`s and `forall`s `t`
# has, not counting a `forall`'s patterns: a measure for inductions over
# terms through a `let`'s bound terms.
export transparent fn measure t -> n : t~Term, n~Nat
    match t
        Var _          -> 1
        App _ args     -> 1 + measures args
        Let binds body -> 1 + binds_measure binds + measure body
        Lam _ _ body   -> 1 + measure body
        All _ body _   -> 1 + measure body

export transparent fn measures ts -> n : ts~List Term, n~Nat
    match ts
        []        -> 0
        t :: rest -> measure t + measures rest

export transparent fn binds_measure bs -> n : bs~List (Name, Term), n~Nat
    match bs
        []             -> 0
        (_, t) :: rest -> measure t + binds_measure rest

export lemma bind_terms_measure bs : bs~List (Name, Term)
    ensures measures (bind_terms bs) == binds_measure bs
    proof
        match bs
            []        -> auto
            _ :: rest -> have bind_terms_measure rest

# A term's sort in an environment is its sort in a longer one: the
# variables it uses are the environment's first.
export lemma sort_weaken sig e1 e2 t s : sig~Sig, e1~List Sort, e2~List Sort, t~Term, s~Sort, quantifier_free t,
                                         sort_of sig e1 t == Ok s
    ensures sort_of sig (e1 ++ e2) t == Ok s
    proof
        decreasing (measure t, 0)
        match t
            Var i          ->
                have sort_of_var sig e1 i
                have sort_of_var sig (e1 ++ e2) i
                have list.head_drop i e1
                have list.drop_append_within i e1 e2
            App h args     ->
                have sort_of_app sig e1 h args
                have sort_of_app sig (e1 ++ e2) h args
                match sorts_of sig e1 args
                    Ok ss -> have sorts_weaken sig e1 e2 args ss
            Let binds body ->
                have sort_of_let sig e1 binds body
                have sort_of_let sig (e1 ++ e2) binds body
                have binds_quantifier_free_terms binds
                match sorts_of sig e1 (bind_terms binds)
                    Ok ss ->
                        have bind_terms_measure binds
                        have sorts_weaken sig e1 e2 (bind_terms binds) ss
                        have list.append_assoc (list.reverse ss) e1 e2
                        have sort_weaken sig (list.reverse ss ++ e1) e2 body s
            Lam x u body   ->
                have sort_of_lam sig e1 x u body
                have sort_of_lam sig (e1 ++ e2) x u body
                match sort_of sig (u :: e1) body
                    Ok b -> have sort_weaken sig (u :: e1) e2 body b
            All _ _ _      -> auto

export lemma sorts_weaken sig e1 e2 ts ss : sig~Sig, e1~List Sort, e2~List Sort, ts~List Term, ss~List Sort,
                                            all_quantifier_free ts, sorts_of sig e1 ts == Ok ss
    ensures sorts_of sig (e1 ++ e2) ts == Ok ss
    proof
        decreasing (measures ts, 1)
        match ts
            []        ->
                have sorts_of_nil sig e1
                have sorts_of_nil sig (e1 ++ e2)
            t :: rest ->
                have sorts_of_cons sig e1 t rest
                have sorts_of_cons sig (e1 ++ e2) t rest
                match (sort_of sig e1 t, sorts_of sig e1 rest)
                    (Ok s, Ok sr) ->
                        have sort_weaken sig e1 e2 t s
                        have sorts_weaken sig e1 e2 rest sr

# As many sorts as terms.
export lemma sorts_length sig env ts ss : sig~Sig, env~List Sort, ts~List Term, ss~List Sort, sorts_of sig env ts == Ok ss
    ensures len ss == len ts
    proof
        match ts
            []        -> have sorts_of_nil sig env
            t :: rest ->
                have sorts_of_cons sig env t rest
                match (sort_of sig env t, sorts_of sig env rest)
                    (Ok _, Ok sr) -> have sorts_length sig env rest sr

# The `i`-th term has the `i`-th sort.
export lemma sorts_nth sig env ts ss i : sig~Sig, env~List Sort, ts~List Term, ss~List Sort, i~Nat, sorts_of sig env ts == Ok ss
    ensures match (element i ts, element i ss)
        (Some t, Some s) -> sort_of sig env t == Ok s
        (None, None)     -> True
        _                -> False
    proof
        match ts
            []        -> have sorts_of_nil sig env
            t :: rest ->
                have sorts_of_cons sig env t rest
                match (sort_of sig env t, sorts_of sig env rest)
                    (Ok _, Ok sr) -> if i == 0 then auto else have sorts_nth sig env rest sr (i - 1)

# The terms of a `let` with arguments put in are its terms with them put in.
export lemma bind_terms_at j rargs bs : j~Nat, rargs~List Term, bs~List (Name, Term)
    ensures bind_terms (binds_at j rargs bs) == instances_at j rargs (bind_terms bs)
    proof
        match bs
            []        -> auto
            _ :: rest -> have bind_terms_at j rargs rest

# Putting closed arguments of sorts `ps` in for the variables past `e`
# keeps a term's sort.
export lemma instance_at_sort sig e ps rargs t s : sig~Sig, e~List Sort, ps~List Sort, rargs~List Term, t~Term, s~Sort,
                                                   quantifier_free t, all_quantifier_free rargs,
                                                   sorts_of sig [] rargs == Ok ps, sort_of sig (e ++ ps) t == Ok s
    ensures sort_of sig e (instance_at (len e) rargs t) == Ok s
    proof
        decreasing (measure t, 0)
        have sorts_length sig [] rargs ps
        match t
            Var i          ->
                have sort_of_var sig (e ++ ps) i
                have sort_of_var sig e i
                have list.len_append e ps
                if i < len e
                    have list.head_drop i e
                    have list.drop_append_within i e ps
                else
                    have list.drop_append_past i e ps
                    have sorts_nth sig [] rargs ps (i - len e)
                    match element (i - len e) rargs
                        Some a ->
                            have quantifier_free_element rargs (i - len e) a
                            have sort_weaken sig [] e a s
            App h args     ->
                have sort_of_app sig (e ++ ps) h args
                have sort_of_app sig e h (instances_at (len e) rargs args)
                match sorts_of sig (e ++ ps) args
                    Ok ss -> have instances_at_sorts sig e ps rargs args ss
            Let binds body ->
                have sort_of_let sig (e ++ ps) binds body
                have sort_of_let sig e (binds_at (len e) rargs binds) (instance_at (len e + len binds) rargs body)
                have bind_terms_at (len e) rargs binds
                have bind_terms_measure binds
                have binds_quantifier_free_terms binds
                match sorts_of sig (e ++ ps) (bind_terms binds)
                    Ok ss ->
                        have instances_at_sorts sig e ps rargs (bind_terms binds) ss
                        have sorts_length sig (e ++ ps) (bind_terms binds) ss
                        have bind_terms_length binds
                        have binds_at_length (len e) rargs binds
                        have list.append_assoc (list.reverse ss) e ps
                        have list.len_append (list.reverse ss) e
                        have instance_at_sort sig (list.reverse ss ++ e) ps rargs body s
            Lam x u body   ->
                have sort_of_lam sig (e ++ ps) x u body
                have sort_of_lam sig e x u (instance_at (len e + 1) rargs body)
                match sort_of sig (u :: (e ++ ps)) body
                    Ok b -> have instance_at_sort sig (u :: e) ps rargs body b
            All _ _ _      -> auto

export lemma instances_at_sorts sig e ps rargs ts ss : sig~Sig, e~List Sort, ps~List Sort, rargs~List Term, ts~List Term,
                                                       ss~List Sort, all_quantifier_free ts, all_quantifier_free rargs,
                                                       sorts_of sig [] rargs == Ok ps,
                                                       sorts_of sig (e ++ ps) ts == Ok ss
    ensures sorts_of sig e (instances_at (len e) rargs ts) == Ok ss
    proof
        decreasing (measures ts, 1)
        match ts
            []        ->
                have sorts_of_nil sig (e ++ ps)
                have sorts_of_nil sig e
            t :: rest ->
                have sorts_of_cons sig (e ++ ps) t rest
                have sorts_of_cons sig e (instance_at (len e) rargs t) (instances_at (len e) rargs rest)
                match (sort_of sig (e ++ ps) t, sorts_of sig (e ++ ps) rest)
                    (Ok s, Ok sr) ->
                        have instance_at_sort sig e ps rargs t s
                        have instances_at_sorts sig e ps rargs rest sr

export lemma bind_terms_length bs : bs~List (Name, Term)
    ensures len (bind_terms bs) == len bs
    proof
        match bs
            []        -> auto
            _ :: rest -> have bind_terms_length rest

export lemma binds_at_length j rargs bs : j~Nat, rargs~List Term, bs~List (Name, Term)
    ensures len (binds_at j rargs bs) == len bs and (binds_at j rargs bs == []) == (bs == [])
    proof
        match bs
            []        -> auto
            _ :: rest -> have binds_at_length j rargs rest

# The sorts of a list reversed are its sorts reversed.
export lemma sorts_reverse sig env ts ss : sig~Sig, env~List Sort, ts~List Term, ss~List Sort, sorts_of sig env ts == Ok ss
    ensures sorts_of sig env (list.reverse ts) == Ok (list.reverse ss)
    proof
        match ts
            []        -> have sorts_of_nil sig env
            t :: rest ->
                have sorts_of_cons sig env t rest
                match (sort_of sig env t, sorts_of sig env rest)
                    (Ok x, Ok sr) ->
                        have sorts_reverse sig env rest sr
                        have list.reverse_cons_append rest t []
                        have list.reverse_cons_append sr x []
                        have list.append_nil (list.reverse (t :: rest))
                        have list.append_nil (list.reverse (x :: sr))
                        have sorts_append sig env (list.reverse rest) [t] (list.reverse sr) [x]

# The sorts of an append are the sorts of its parts.
export lemma sorts_append sig env xs ys sx sy : sig~Sig, env~List Sort, xs~List Term, ys~List Term, sx~List Sort, sy~List Sort,
                                                sorts_of sig env xs == Ok sx, sorts_of sig env ys == Ok sy
    ensures sorts_of sig env (xs ++ ys) == Ok (sx ++ sy)
    proof
        match xs
            []        -> have sorts_of_nil sig env
            t :: rest ->
                have sorts_of_cons sig env t rest
                have sorts_of_cons sig env t (rest ++ ys)
                match (sort_of sig env t, sorts_of sig env rest)
                    (Ok _, Ok sr) -> have sorts_append sig env rest ys sr sy

# An instance at closed arguments of their parameters' sorts has the
# body's sort.
export lemma instance_sort sig params body args s : sig~Sig, params~List (Name, Sort), body~Term, args~List Term, s~Sort,
                                                    quantifier_free body, all_quantifier_free args,
                                                    sort_of sig (binder_env params) body == Ok s,
                                                    sorts_of sig [] args == Ok (var_sorts params)
    ensures sort_of sig [] (instance_of body args) == Ok s
    proof
        have binder_env_def params
        have sorts_reverse sig [] args (var_sorts params)
        have all_quantifier_free_reverse args
        have instance_at_sort sig [] (binder_env params) (list.reverse args) body s

# The element of a list without a `forall` has none.
export lemma quantifier_free_element ts k t : ts~List Term, k~Nat, t~Term, all_quantifier_free ts, element k ts == Some t
    ensures quantifier_free t
    proof
        match ts
            []        -> auto
            u :: rest ->
                if k == 0
                    auto
                else
                    have element_cons u rest (k - 1)
                    have quantifier_free_element rest (k - 1) t

# A `let` has a `forall` exactly where one of its terms has.
export lemma binds_quantifier_free_terms bs : bs~List (Name, Term)
    ensures binds_quantifier_free bs == all_quantifier_free (bind_terms bs)
    proof
        match bs
            []        -> auto
            _ :: rest -> have binds_quantifier_free_terms rest

export lemma all_quantifier_free_append xs ys : xs~List Term, ys~List Term
    ensures all_quantifier_free (xs ++ ys) == (all_quantifier_free xs and all_quantifier_free ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have all_quantifier_free_append rest ys

export lemma all_quantifier_free_reverse ts : ts~List Term
    ensures all_quantifier_free (list.reverse ts) == all_quantifier_free ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                have all_quantifier_free_reverse rest
                have list.reverse_cons_append rest t []
                have list.append_nil (list.reverse (t :: rest))
                have all_quantifier_free_append (list.reverse rest) [t]
