# model.ck — what a term means in a model: `eval`, `holds`, `fails`.
#
# This module is the definition every answer of the solver is checked
# against (#72, design 1). It is written to be read, not to be fast: each
# operation says what it computes, and where SMT-LIB leaves a result
# unspecified, the model says what it is.
#
# **A model is an SMT-LIB structure.** Every sort is a set of elements and
# every symbol a function of them. An uninterpreted sort's elements are
# `Element n`, and an array sort's are `ArrayElem k`, numbers the model
# names (`Model.array_in`), as in SMT-LIB's `ArraysEx`, whose array sorts
# are sets of elements of the structure (2.6, §5.3). The model says what
# every operation that makes an array gives (`const`, `store`, `map +` as
# `sum`, `lambda`) and what `select` reads. Two arrays are equal exactly
# when they are the same element, so equality is decided for every pair of
# values, and a model's function may take arrays. What makes these arrays
# (read over write, extensionality and the rest) is not computed here:
# `arrays_ok` below states it, for a theorem to take as its premise. They
# are `ArraysEx`'s arrays and more: `arrays_total` asks the model to name an
# array for every `lambda` of the context's signature, so every function a
# term defines is an array. `ArraysEx` doesn't ask that (its arrays are any
# set with the laws); `ckc`'s queries do, since a Checkers function value is
# a function and SPEC §7.3 writes it as an array (decided on #85).
#
# **Three answers.** Evaluating a term gives its value, or `Unknown` with a
# reason: the model doesn't say (a partial model, such as the values Z3
# printed), evaluation ran out of fuel (in `refutes`), or the model gave a
# value of the wrong sort. `holds c m t` is true only when `t` evaluates to
# true, and `fails c m t` only when it evaluates to false; when neither,
# nothing is claimed. A definite answer is meant to be the term's value in
# the structure the model describes; that is what S6 proves (`checks_sound`
# and monotonicity, below), and nothing here states it as a lemma.
#
# **Connectives are Kleene's.** `and` is false as soon as one argument is
# false, whatever the others are, and true only if all are true; `or`
# dually; `=>` is `(not a) or b`. This is exact: every term has a value in
# every structure, so a conjunction with a false argument is false whatever
# the unknown arguments' values are. A `forall` inside a formula
# (`term.All`) has a truth value in every structure too, but evaluation
# never decides one (`Quantified`), so it is always unknown here. `ite` evaluates its condition, then
# only the branch it chooses. So a definite answer depends only on the
# parts it evaluated: an argument it didn't need may be unknown, or even a
# value of the wrong sort from the model, and the answer stands, because
# it is the same for every value that argument could have. That is the
# monotonicity lemma S6 proves (below).
#
# **Terms of the context only.** `eval` and `eval_unfolding` evaluate a term
# only if it has a sort in the context with no variables free, `holds_at`
# an axiom only if it is well-sorted in the context (`term.axiom_ok`: its
# body a `Bool` with its variables bound; not that it is one of the
# context's axioms), and
# `refutes` a goal only if it is a closed `Bool` term of it
# (`term.fact_ok`); anything else is `IllSorted`, or not held.
#
# **Two modes.** `eval`, `holds`, `fails`, `holds_all` and `holds_at` are the
# meaning: every function, defined ones included, is what `Model.funs` says,
# a `lambda` is the array `Model.lambda` names, and a definition's equation
# is a fact like any other (SMT-LIB defines `define-fun-rec` as a declared
# function and its universally quantified equation). The meaning evaluates
# no body, so it needs no fuel: it goes by the structure of the term, and its
# answers are the same whatever `Model.fuel` is (`eval_fuel` and the lemmas
# beside it).
#
# `refutes`, which `Answer.Invalid` uses, evaluates instead with each
# definition run as its own body (design 3), within `Model.fuel` levels
# (past them, `OutOfFuel`): a `define-fun` (`Plain`) always, and a
# recursive one (`define-fun-rec`, `define-funs-rec`) when marked
# terminating (`Def.terminates`). Only the caller marks a definition:
# `smtlib.parse` marks none, and the package's commands mark every one only
# when given `--terminating`, and then say so. A definition run this way has
# exactly one solution, so its equation holds by construction wherever
# evaluation finishes: a `Plain` one's body applies only functions declared
# before it (`term.plain_bodies`), so it is a function of those; a recursive
# one's, by the mark. `refutes` requires every recursive definition of the
# context to be marked: one that isn't may have no solution at all
# (`g x = g x + 1`), and then no model satisfies the context, whether or not
# an assertion calls it (SMT-LIB 2.6, §4.2.3, note 4). Z3 5.3.3 answers
# `sat` to such a context; this module does not follow it there. Unfolding
# a recursive definition not marked terminating is `NotTerminating`. In the meaning, a model satisfies definition `d` when it
# satisfies `definition_axiom n d` at all values (`holds_at`).
#
# **`refutes` builds its arrays.** It can't take `arrays_ok` on trust, so it
# evaluates in `normal_arrays sig m`: the given model with its arrays
# replaced by normal forms (a constant and the stores that differ from it,
# in order), each array the number `code` gives its normal form. Only those
# numbers are arrays there, so every array `refutes` sees is one; two
# different arrays of a sort of the context differ at some index
# (`normal_extensional`), and the laws hold at every point
# (`arrays_ok_at`: `normal_arrays_ok`). Reads, constant arrays and `map +`
# answer at every sort (`normal_select_total`, `normal_const_total`,
# `normal_sum_total`), stores where it can store (`storable`:
# `normal_store_total`); a store at an `Opaque` index sort has no normal
# form (`normal_store_opaque`), and a `lambda` none. So `checks_sound`'s
# `arrays` premise is met at the points of storable sorts, not at every
# sort.
# Every constant array has a normal form; stores have one at `Bool`, at a
# domain the model lists, and at sorts this module can show unbounded
# (`Int`, sequences, a countable domain, arrays of those), not at a
# datatype, which may be finite. A `lambda` has none (`LambdaNotGiven`),
# and nor has an array Z3 prints as a function over a range. So `refutes`
# is false for a context or goal with a `lambda` anywhere in it, reached or
# not (`without_lambda`), for one with a `forall` inside a formula
# (`without_forall`: `term.All`, which evaluation never decides), and for
# one with a store at an `Opaque` index sort in a definition
# (`defs_store_normal`), a fact or the goal (`buildable`), reached or not.
# (`refutes` also refuses a definition that computes with an array,
# `defs_array_free`, whatever its index sort; the reason is not a normal
# form but `terminates`: see the `Invalid` theorem below.)
#
# **Quantified axioms.** `holds_at c m a vs` evaluates the body of axiom `a`
# at the values `vs`. A `forall` over an infinite sort can't be evaluated, so
# `refutes` is false for a context with any axiom, patterned or not (an
# `Axiom` with `patterns = []` is a fact like the others, #82): a model is
# never shown to satisfy one, so a query with one is never `Invalid`.
#
# **What S6 proves of this module** (#86; the statements are decided in
# #84, their exact text is S6's, with the certificate format):
#
# - `checks_sound`, in two statements. The first asks the premises (the
#   facts; the axioms and definitions' equations, `holds_at`; `arrays_ok`
#   with `arrays_total` but `lambda`'s; every function of the model total)
#   only at the values of the finite set of terms the certificate uses, the
#   axioms and definitions' equations at the values of those terms' closed
#   subterms (#893): every satisfiable context has such a model, so it is
#   never vacuous for a context `cert.checks` accepts, none of which has a
#   `forall` inside a formula (`term.All`, which no model gives a value). The
#   second, a corollary in one step, asks them at all values. Either way the
#   conclusion is that the goal `holds`.
# - Monotonicity: a definite answer in a model is the answer in every model
#   that agrees with it wherever it answers. For a partial model, `not
#   fails` of the goal follows from `holds` by it.
# - The `Invalid` theorem: if `refutes c goal m`, and every recursive
#   definition marked terminating terminates (a named hypothesis: the mark
#   is the caller's word), the interpretation `m` describes, with each
#   definition its unique solution and arrays as `normal_arrays` has them,
#   satisfies every assertion of `c` and `not goal`. The hypothesis,
#   `terminates` (below, beside `completed_total`), is asked of every
#   definition, a `define-fun` too. That a `define-fun` meets it is not
#   yet proved: by `term.plain_bodies` its body applies only functions
#   numbered below its own, so by induction on that number it would
#   (#984: `plain_fuel`, `plains_terminate`).
#   `terminates` is asked at the values of `completed_base`, which at an
#   array sort are fewer than SMT-LIB's arrays (see there). No lemma brings
#   it to SMT-LIB's values, since nothing in Checkers speaks of them;
#   `refutes`' conjunct `defs_array_free` is what lets the argument,
#   outside Checkers, go through: no definition computes with a value of
#   a sort that contains an array sort, and at every sort that contains
#   none, `completed_base`'s values are SMT-LIB's.
#
# Together: a query is never both `Valid` and `Invalid`
# (`cert.never_both`), under two hypotheses: `terminates`, and that every
# term of the certificate is `buildable` for the refuting model, which
# `cert.checks` doesn't ask (a certificate with another term needs arrays
# the normal forms don't name, #858). Not yet shown: that the certificates
# `smt.solve` gives have only buildable terms when the query's are, which
# `never_both` needs to speak of `solve`'s answers.
#
# Proved so far: both statements (`cert.checks_sound`, and
# `cert.checks_sound_everywhere` from it and `total_has_value`), resting on
# the lemmas below about what each connective means (`two_valued`,
# `and_meaning` and the rest); monotonicity (`monotone`), and `not fails`
# for partial models from it (`cert.not_refuted`); and that a value `eval`
# gives is of its term's sort in every model (`eval_of_sort`, and
# `eval_constructed` at a datatype), and what a constructor's
# application, a tester and a selector mean (`con_meaning`, `is_meaning`,
# `sel_meaning`); and three length facts of sequences (`len_nonneg`,
# `len_unit`, `len_concat`). The `Invalid` theorem (`cert.invalid_sound`,
# with `terminates` its hypothesis), what `refutes` asks (`refutes_is`),
# the frame at a certificate's terms (`cert.completed_frame`), and
# `cert.never_both`. On the way: a definite answer of unfolding is the
# answer at more fuel
# (`unfolding_more_fuel`); the base completion (`completed_base`) keeps
# every definite answer of unfolding in `normal_arrays`, where `refutes`
# evaluates (`completed_base_refines`); a definition's body that gives
# a value within some levels gives the same within more
# (`unfolds_within_more`); and the completed model (`completed`), where
# every definition answers its body's value at the fuel a `fuel_of` gives.
# Given `terminates` (each of the four asks it), the completed model
# answers every read (`completed_total`), gives every buildable closed
# term a value (`completed_has_value`), and keeps every definite answer of
# unfolding at a buildable term (`completed_refines`); given `terminates`
# and `refutes c goal m`, it satisfies every definition's equation
# (`completed_defines`). Its arrays satisfy the laws at every point
# (`completed_arrays_ok`), and it answers every read and build of an array
# but `lambda`'s at a storable sort (`completed_arrays_total`).
#
# `before` is a strict total order on values (`before_irreflexive`,
# `before_transitive`, `before_total`). Every sort of a context without
# parameters has a value (`value_of_sort`): `value_of` gives one, from the
# kept witnesses, in every model whose arrays include the constant arrays
# its `konst` names, and the normal forms' constants are arrays of
# `normal_arrays` (`normal_constants`), so every closed sort has a value
# there (`normal_sort_value`). Two different normal forms of a sort of the
# context differ at the index `differ` gives (`normal_extensional`), and
# `normal_arrays` satisfies the array laws at every point
# (`arrays_ok_at`: `normal_arrays_ok`). It answers every read, constant
# array and `map +` at every sort, and every store at a storable sort
# (`normal_select_total` and the rest): at an `Opaque` index sort there is
# no normal form of a store (`normal_store_opaque`), and it names no
# `lambda`. That meets `checks_sound`'s `arrays` premise pointwise, where
# the terms reach, not for all sorts: `storable` fails in every context at
# some sort, such as `(Array (Array Int Bool) Int)`.
#
# **Every interpretation is a `Model`** (#85). `checks_sound` says "for
# every `Model` …"; that means "in every interpretation of the context"
# because each interpretation 𝔄 that satisfies the context, among the
# structures whose arrays include every `lambda`'s (above), gives a `Model`
# that satisfies the premises and evaluates the goal as 𝔄 does. That is
# for a context without a `forall` inside a formula (`term.All`): as
# evaluation never decides one, an interpretation satisfying a context
# with one may have no `Model` whose facts hold (where the `forall` is
# reached), and `cert.checks` accepts nothing for such a context. 𝔄 is a
# mathematical object, not a Checkers value, so this is an argument, not a
# lemma; each step below is mathematics outside Checkers. What a `Model`
# holds, against SMT-LIB 2.6 (§5.3, Definitions 6 and 8, pp. 76–77):
#
# - `Bool`, `Int` and sequences are exact: `Truth`, `Integer` (any `Int`;
#   the theory `Ints` makes `Int` "the set of all integer numbers"),
#   `Sequence` (finite lists: SMT-LIB 2.6 has no sequences, and `ckc`
#   writes a Checkers array, finite, as one, SPEC §7.3).
# - A datatype's values are `Constructed` trees, finite, with fields of
#   their sorts (`of_sort`): the absolutely free algebra Definition 8 asks
#   for. A selector at another constructor's value is `wrong_sel`, of
#   which Definition 8 asks nothing but that it is of the field's sort
#   (Remark 11, p. 78).
# - An uninterpreted sort's elements are `Element 0 … Element n` (`UpTo n`)
#   or every `Element n` (`Countable`): any non-empty countable set, up to
#   numbering. An array sort's elements are the numbers `array_in` names:
#   any countable set.
# - A function, a definition and each unspecified result (`div_zero`,
#   `mod_zero`, `nth_out`, `wrong_sel`) is a function of exactly what SMT-LIB
#   or Z3 makes it a function of. A recursive definition is its declaration
#   and its equation (`definition_axiom`), as §4.2.3 (pp. 62–63) defines
#   `define-funs-rec`, so every solution is a `Model`'s.
#
# Toward the converse, a lemma: in a `Model` that answers every question
# (`gives`, `arrays_total_at`), every closed term of the context without a
# `forall` inside it (`term.quantifier_free`) has a value of its sort
# (`total_has_value`); a `forall` inside a formula never has one. That alone doesn't make the model an
# interpretation: the array laws (`arrays_ok_at`) and the definitions'
# equations (`definition_axiom`) are premises of their own.
#
# **At the certificate's terms** (the first statement of `checks_sound`),
# that is all: restrict 𝔄 to the values of the finitely many terms the
# certificate uses and their closed subterms, with the reads the premises
# ask there (`differ`'s index, `select` at it, and what each axiom's and
# definition's body reads when `holds_at` evaluates it at those values,
# taking each call's value from the model). That is finitely many
# elements, numbered `Element n` or `ArrayElem k`, and finitely many
# answers: a finite table, which is a `Model` value. It meets the premises
# there because 𝔄 meets them everywhere, and the goal, whose subterms are
# among those terms, has 𝔄's value because evaluation is compositional.
# Neither countability nor computability enters.
#
# **At all values** (the corollary), 𝔄 may be uncountable, and a `Model`'s
# domains are countable. Downward Löwenheim–Skolem gives a countable
# elementary substructure 𝔅 of 𝔄 for a countable signature
# (https://en.wikipedia.org/wiki/L%C3%B6wenheim%E2%80%93Skolem_theorem;
# many sorts reduce to one by relativization, Enderton, *A Mathematical
# Introduction to Logic*, §4.3). The signature is the context's symbols with
# a function symbol `F_t(ȳ)` for each `lambda` body `t` of the signature,
# whose `∀`-axiom is `select (F_t ȳ) i = t[i, ȳ]`: countably many. 𝔅 is still
# an SMT-LIB structure, by closure: `Int` holds every numeral and `-`, so it
# is ℤ; a sequence sort is closed under `seq.empty`, `seq.unit`, `seq.++`
# and `seq.nth`,
# so it is the finite sequences over 𝔅's element sort; a datatype sort is
# closed under constructors and selectors, so it is the free algebra over
# 𝔅's other sorts; the array laws are `∀` and `∀∃` sentences, which an
# elementary substructure keeps. Numbering 𝔅's elements makes it a `Model`.
# That `Model`'s functions need not be computable. A lemma proved "for every
# `m~Model`" covers it if a variable of function type ranges over every
# function, as §7.3's encoding into Z3's arrays reasons; SPEC does not say
# which reading it means: every function, or only those a program can
# write. #486 proposes every function.

module model

import std.collection.list
import term (Name, Sort, Bool, Int, Seq, Arr, Data, Unin, Param, Ctor, FunDecl, Def, Axiom, Context, Sig)
import term (Witness, WTrue, WZero, WEmpty, WElement, WConst, WParam, WCon, WOf)
import term (Op, Not, And, Or, Implies, Ite, Eq, Add, Sub, Neg, Abs, Mul, Div, Mod, Lt, Le, Gt, Ge, Select, Store, MapAdd)
import term (SeqLen, SeqNth, SeqUnit, SeqConcat, SeqExtract)
import term (Head, Fun, Con, Is, Sel, Num, Boolean, Prim, ConstArr, EmptySeq, Term, Var, App, Let, Lam, All)
import term (Connective, Atom, ConstOf, NotOf, AndOf, OrOf, ImpliesOf, IteOf, IffOf)

# ── Values ───────────────────────────────────────────────────────────────────

# A value of some sort. A value doesn't record its sort: the term it is the
# value of has one, and `of_sort` says whether a value given by a model
# belongs to a sort.
#
# - `Truth b`, `Integer n`: a `Bool`, an `Int`.
# - `Sequence xs`: a `Seq`, its elements in order.
# - `Constructed k fields`: a datatype's value built by its `k`-th
#   constructor.
# - `Element n`: the `n`-th element of an uninterpreted sort (`declare-sort`).
#   Elements with different numbers are different.
# - `ArrayElem k`: the `k`-th element of an array sort, if the model names
#   it (`Model.array_in`). Elements with different numbers are different.
export enum Value
    Truth b              : b~Bool
    Integer n            : n~Int
    Sequence xs          : xs~List Value
    Constructed k fields : k~Nat, fields~List Value
    Element n            : n~Nat
    ArrayElem k          : k~Nat

# Why a term has no value here.
export enum Unknown
    # The model doesn't say: what `h` gives at these arguments (`Fun f` for
    # a function; `Prim Div` or `Prim Mod` for a division by zero; `Prim
    # SeqNth` for an index out of range; `Sel d k j` for a selector applied
    # to another constructor's value; `Prim Select`, `Prim Store`, `Prim
    # MapAdd` or `ConstArr s` for an array).
    NotGiven h : h~Head
    # The model doesn't say which array a `lambda` is.
    LambdaNotGiven
    # A `forall` inside a formula (`term.All`): its truth would need its
    # body at every value of its variables' sorts, which evaluation
    # doesn't try.
    Quantified
    # Evaluation needed more than `Model.fuel` levels (in `refutes` only).
    OutOfFuel
    # A call of a definition not marked terminating, in `refutes`.
    NotTerminating
    # The model gave a value that isn't of the sort needed.
    WrongSort
    # The term isn't a term of the context. Never for one that is.
    IllSorted

# The elements of an uninterpreted sort: `UpTo n` is `Element 0` to
# `Element n` (never empty, as SMT-LIB requires); `Countable` is every
# `Element n`; `Unsized` is a sort whose size the model doesn't say (Z3's
# `(get-value …)` values give elements but no universe): every `Element n`
# may be one, and whatever depends on how many there are isn't
# determined (no array over it is made by a store). Countable domains are
# all that is needed (Löwenheim–Skolem, see the module's comment).
export enum Domain
    UpTo n : n~Nat
    Countable
    Unsized

# An interpretation of a context's symbols, and of what SMT-LIB leaves
# unspecified. Each function may answer `None`: then the model doesn't say,
# and a term that needs it is `NotGiven`. A model that answers `Some`
# everywhere is complete.
#
# - `funs f vs`: the `f`-th function at arguments `vs`; a constant at `[]`.
# - `select s k i`: array `k` of sort `s` at index `i`.
# - `const s v`: the array of sort `s` that is `v` everywhere.
# - `store s k i v`: the array that is `k` with index `i` mapped to `v`.
# - `sum s k l`: the array that is `(_ map (+ (Int Int) Int))` of `k` and
#   `l`.
# - `lambda s env senv x body`: the array that is a `lambda` over a
#   variable of sort `x`, with the variables bound around it having the
#   values `env` (`Var 0` first) and the sorts `senv`.
# - `array_in s k`: whether `k` is an array of sort `s`.
# - `differ s k l`: an index where arrays `k` and `l` of `s` differ (for
#   extensionality: `ext_law`).
# - `div_zero n`, `mod_zero n`: `(div n 0)` and `(mod n 0)`. SMT-LIB leaves
#   them unspecified; each is a function of `n`, and the two are unrelated.
# - `nth_out e xs i`: `(seq.nth xs i)` for `i` outside `xs`, where the
#   elements are of sort `e`: a function of `xs` and `i`.
# - `wrong_sel d k j args v`: selector `j` of constructor `k` of datatype
#   `d` (at sort arguments `args`) applied to `v`, built by another
#   constructor: a function of `v`.
# - `domain u args`: the elements of `Unin u args`.
# - `fuel`: how many levels `refutes` may unfold definitions (see the
#   module's comment).
#
# What a model gives is checked against the sort needed (`of_sort`), so a
# model can't make a term take a value outside its sort.
export record Model
    funs~(Nat -> List Value -> Option Value)
    select~(Sort -> Nat -> Value -> Option Value)
    const~(Sort -> Value -> Option Nat)
    store~(Sort -> Nat -> Value -> Value -> Option Nat)
    sum~(Sort -> Nat -> Nat -> Option Nat)
    lambda~(Sort -> List Value -> List Sort -> Sort -> Term -> Option Nat)
    array_in~(Sort -> Nat -> Bool)
    differ~(Sort -> Nat -> Nat -> Value)
    div_zero~(Int -> Option Int)
    mod_zero~(Int -> Option Int)
    nth_out~(Sort -> List Value -> Int -> Option Value)
    wrong_sel~(Nat -> Nat -> Nat -> List Sort -> Value -> Option Value)
    domain~(Nat -> List Sort -> Domain)
    fuel~Nat

# A model whose functions and unspecified results are those given, and
# which has no arrays: every array question is `NotGiven`.
export fn without_arrays funs div_zero mod_zero nth_out wrong_sel domain fuel -> m : funs~(Nat -> List Value -> Option Value),
                                                                                     div_zero~(Int -> Option Int),
                                                                                     mod_zero~(Int -> Option Int),
                                                                                     nth_out~(Sort -> List Value -> Int -> Option Value),
                                                                                     wrong_sel~(Nat -> Nat -> Nat -> List Sort -> Value -> Option Value),
                                                                                     domain~(Nat -> List Sort -> Domain), fuel~Nat,
                                                                                     m~Model
    let select = \_ _ _ -> None
    let const = \_ _ -> None
    let store = \_ _ _ _ -> None
    let sum = \_ _ _ -> None
    let lambda = \_ _ _ _ _ -> None
    let array_in = \_ _ -> False
    let differ = \_ _ _ -> Truth False
    Model funs select const store sum lambda array_in differ div_zero mod_zero nth_out wrong_sel domain fuel

# ── Sorts of values ──────────────────────────────────────────────────────────

fn in_domain d n -> r : d~Domain, n~Nat, r~Bool
    match d
        UpTo last -> n <= last
        Countable -> True
        Unsized   -> True

# Whether `v`, given by the model, is a value of sort `s`. An array is one
# the model names as an element of its sort.
export fn of_sort c m s v -> r : c~Context, m~Model, s~Sort, v~Value, r~Bool
    match (s, v)
        (Bool, Truth _)                 -> True
        (Int, Integer _)                -> True
        (Seq e, Sequence xs)            -> all_of_sort c m e xs
        (Arr _ _, ArrayElem k)          -> m.array_in s k
        (Data d args, Constructed k fs) ->
            match term.ctor (term.signature c) d k
                Some k_ctor -> fields_of_sort c m (list.map (term.instantiate args) (term.field_sorts k_ctor.fields)) fs
                None        -> False
        (Unin u args, Element n)        -> in_domain (m.domain u args) n
        _                               -> False

fn all_of_sort c m s vs -> r : c~Context, m~Model, s~Sort, vs~List Value, r~Bool
    match vs
        []        -> True
        v :: rest -> of_sort c m s v and all_of_sort c m s rest

fn fields_of_sort c m ss vs -> r : c~Context, m~Model, ss~List Sort, vs~List Value, r~Bool
    match (ss, vs)
        ([], [])           -> True
        (s :: sr, v :: vr) -> of_sort c m s v and fields_of_sort c m sr vr
        _                  -> False

# What the model said, `got`, for a term of sort `s` that needs `h`.
fn given c m s h got -> r : c~Context, m~Model, s~Sort, h~Head, got~Option Value, r~Result Unknown Value
    match got
        None   -> Err (NotGiven h)
        Some v -> if of_sort c m s v then Ok v else Err WrongSort

# The array of sort `s` the model named, `got`; `missing` if none.
fn given_array c m s missing got -> r : c~Context, m~Model, s~Sort, missing~Unknown, got~Option Nat,
                                        r~Result Unknown Value
    match got
        None   -> Err missing
        Some k -> if m.array_in s k then Ok (ArrayElem k) else Err WrongSort

# ── A value of every sort ────────────────────────────────────────────────────
# Every sort of a context has a value: that is what accepting a datatype
# rests on (`term.fits`). `value_of` writes one: for a datatype, its kept
# witness (`Sig.values`) at values of its arguments; for an uninterpreted
# sort, `Element 0`, which every domain has; for an array sort, the
# constant array `konst` names for a value of its element sort.

# A value of sort `s` (with no `Param` in it), if `sig` has one.
export fn value_of sig konst s -> r : sig~Sig, konst~(Sort -> Value -> Option Nat), s~Sort, r~Option Value
    match s
        Bool        -> Some (Truth True)
        Int         -> Some (Integer 0)
        Seq _       -> Some (Sequence [])
        Unin _ _    -> Some (Element 0)
        Arr _ w     ->
            match value_of sig konst w
                Some v ->
                    match konst s v
                        Some k -> Some (ArrayElem k)
                        None   -> None
                None   -> None
        Data d args ->
            match values_of sig konst args
                Some vs -> kept_at sig konst d args vs
                None    -> None
        Param _     -> None

fn values_of sig konst ss -> r : sig~Sig, konst~(Sort -> Value -> Option Nat), ss~List Sort, r~Option (List Value)
    match ss
        []        -> Some []
        s :: rest ->
            match (value_of sig konst s, values_of sig konst rest)
                (Some v, Some vs) -> Some (v :: vs)
                _                 -> None

# Witness `w` of a value of template sort `t` (whose `Param k` is `args`'
# `k`-th sort), where `WParam k` is `vs`' `k`-th value; it is part of
# datatype `d`'s kept witness, so a `WOf e` in it has `e < d`.
fn witness_value sig konst d args vs w t -> r : sig~Sig, konst~(Sort -> Value -> Option Nat), d~Nat, args~List Sort,
                                                vs~List Value, w~Witness, t~Sort, r~Option Value
    decreasing (d, witness_size w)
    match (w, t)
        (WTrue, Bool)             -> Some (Truth True)
        (WZero, Int)              -> Some (Integer 0)
        (WEmpty, Seq _)           -> Some (Sequence [])
        (WElement, Unin _ _)      -> Some (Element 0)
        (WConst v, Arr _ e)       ->
            match witness_value sig konst d args vs v e
                Some x ->
                    match konst (term.instantiate args t) x
                        Some k -> Some (ArrayElem k)
                        None   -> None
                None   -> None
        (WParam k, Param _)       -> term.element k vs
        (WCon k fs, Data e targs) ->
            match term.ctor sig e k
                Some c ->
                    match witness_values sig konst d args vs fs (list.map (term.instantiate targs) (term.field_sorts c.fields))
                        Some xs -> Some (Constructed k xs)
                        None    -> None
                None   -> None
        (WOf e ws, Data _ targs)  ->
            if e < d
                match witness_values sig konst d args vs ws targs
                    Some xs -> kept_at sig konst e (list.map (term.instantiate args) targs) xs
                    None    -> None
            else
                None
        _                         -> None

fn witness_values sig konst d args vs ws ts -> r : sig~Sig, konst~(Sort -> Value -> Option Nat), d~Nat, args~List Sort,
                                                   vs~List Value, ws~List Witness, ts~List Sort, r~Option (List Value)
    decreasing (d, witnesses_size ws)
    match (ws, ts)
        ([], [])           -> Some []
        (w :: wr, t :: tr) ->
            match (witness_value sig konst d args vs w t, witness_values sig konst d args vs wr tr)
                (Some x, Some xs) -> Some (x :: xs)
                _                 -> None
        _                  -> None

# Datatype `e`'s kept witness at arguments `args`, whose values are `vs`
# (from inside a witness, `e` is before the datatype the witness belongs
# to).
fn kept_at sig konst e args vs -> r : sig~Sig, konst~(Sort -> Value -> Option Nat), e~Nat, args~List Sort, vs~List Value,
                                      r~Option Value
    decreasing (e, witness_size (if e < len sig.values then sig.values[e] else WTrue) + 1)
    if e < len sig.values and e < len sig.datatypes
        witness_value sig konst e args vs sig.values[e] (Data e (term.params_of (len sig.datatypes[e].params) 0))
    else
        None

fn witness_size w -> n : w~Witness, n~Nat
    match w
        WConst v  -> 1 + witness_size v
        WCon _ fs -> 1 + witnesses_size fs
        WOf _ ws  -> 1 + witnesses_size ws
        _         -> 1

fn witnesses_size ws -> n : ws~List Witness, n~Nat
    match ws
        []        -> 1
        w :: rest -> 1 + witness_size w + witnesses_size rest

# What `value_of` gave for sort `s` is a value of it in `m`.
export fn sort_value c m s r -> b : c~Context, m~Model, s~Sort, r~Option Value, b~Bool
    match r
        Some v -> of_sort c m s v
        None   -> False

# What `konst` gave for the array sort `s` is an array of it in `m`.
export fn konst_in m s r -> b : m~Model, s~Sort, r~Option Nat, b~Bool
    match r
        Some k -> m.array_in s k
        None   -> False

# What `sort_value` and `konst_in` are, for other modules (their bodies are
# sealed there): to give `value_of_sort` its premise and use its
# conclusion.
export lemma sort_value_def c m s r : c~Context, m~Model, s~Sort, r~Option Value
    ensures sort_value c m s r
        == match r
            Some v -> of_sort c m s v
            None   -> False

export lemma konst_in_def m s r : m~Model, s~Sort, r~Option Nat
    ensures konst_in m s r
        == match r
            Some k -> m.array_in s k
            None   -> False

# Every sort of a context with no parameter free in it has a value:
# `value_of` gives one, in every model whose arrays include the constant
# arrays `konst` names at the context's array sorts. It rests on `term.datatypes_hold`: each datatype's kept witness
# fits its sort, with the datatypes before it accepted.
export lemma value_of_sort c m konst s : c~Context, m~Model, konst~(Sort -> Value -> Option Nat), s~Sort,
                                         closed: term.sort_ok (term.signature c) 0 s,
                                         constants: forall i w v : i~Sort, w~Sort, v~Value,
                                         term.sort_ok (term.signature c) 0 (Arr i w) and of_sort c m w v implies konst_in m (Arr i w) (konst (Arr i w) v)
    ensures sort_value c m s (value_of (term.signature c) konst s)
    proof
        let sig = term.signature c
        match s
            Arr i w     ->
                have value_of_sort c m konst w
                match value_of sig konst w
                    Some v -> have constants i w v
                    None   -> auto
            Data d args ->
                have values_sort c m konst args
                match values_of sig konst args
                    Some vs -> have kept_sort c m konst d args vs
            Unin u args -> have zero_in m.domain u args
            _           -> auto

# The values `values_of` gives for sorts with no parameter free are of
# those sorts.
lemma values_sort c m konst ss : c~Context, m~Model, konst~(Sort -> Value -> Option Nat), ss~List Sort,
                                 closed: term.sorts_ok (term.signature c) 0 ss,
                                 constants: forall i w v : i~Sort, w~Sort, v~Value,
                                 term.sort_ok (term.signature c) 0 (Arr i w) and of_sort c m w v implies konst_in m (Arr i w) (konst (Arr i w) v)
    ensures match values_of (term.signature c) konst ss
        Some vs -> fields_of_sort c m ss vs
        None    -> False
    proof
        match ss
            []        -> auto
            s :: rest ->
                have value_of_sort c m konst s
                have values_sort c m konst rest

# Datatype `e`'s kept witness, at arguments `args` whose values are `vs`,
# is a value of `(e args)`.
lemma kept_sort c m konst e args vs : c~Context, m~Model, konst~(Sort -> Value -> Option Nat), e~Nat, args~List Sort,
                                      vs~List Value, e < len (term.signature c).datatypes,
                                      len args == len (term.signature c).datatypes[e].params,
                                      closed: term.sorts_ok (term.signature c) 0 args, fields_of_sort c m args vs,
                                      constants: forall i w v : i~Sort, w~Sort, v~Value,
                                      term.sort_ok (term.signature c) 0 (Arr i w) and of_sort c m w v implies konst_in m (Arr i w) (konst (Arr i w) v)
    ensures sort_value c m (Data e args) (kept_at (term.signature c) konst e args vs)
    proof
        decreasing (e, witness_size (if e < len (term.signature c).values then (term.signature c).values[e] else WTrue) + 2)
        let sig = term.signature c
        let n = len sig.datatypes[e].params
        have term.datatypes_hold c e
        have term.datatype_ok_def sig e
        have term.instantiate_params args n 0
        have term.instantiate_def args (Data e (term.params_of n 0))
        have witness_sort c m konst e args vs sig.values[e] (Data e (term.params_of n 0))

# Witness `w`, part of datatype `d`'s kept witness and fitting template
# sort `t` (whose parameters are `args`, with values `vs`), gives a value
# of `t` at `args`.
lemma witness_sort c m konst d args vs w t : c~Context, m~Model, konst~(Sort -> Value -> Option Nat), d~Nat,
                                             args~List Sort, vs~List Value, w~Witness, t~Sort,
                                             term.fits (term.signature c) d (len args) w t,
                                             closed: term.sort_ok (term.signature c) 0 (term.instantiate args t),
                                             fields_of_sort c m args vs,
                                             constants: forall i w2 v : i~Sort, w2~Sort, v~Value,
                                             term.sort_ok (term.signature c) 0 (Arr i w2) and of_sort c m w2 v implies konst_in m (Arr i w2) (konst (Arr i w2) v)
    ensures sort_value c m (term.instantiate args t) (witness_value (term.signature c) konst d args vs w t)
    proof
        decreasing (d, witness_size w + 1)
        let sig = term.signature c
        have term.fits_def sig d (len args) w t
        have term.instantiate_def args t
        match (w, t)
            (WConst v, Arr i e)       ->
                have witness_sort c m konst d args vs v e
                match witness_value sig konst d args vs v e
                    Some x ->
                        let a = Arr (term.instantiate args i) (term.instantiate args e)
                        have constants (term.instantiate args i) (term.instantiate args e) x
                        match konst a x
                            Some k -> have of_sort c m a (ArrayElem k) == m.array_in a k
                    None   -> auto
            (WParam k, Param _)       -> have field_at c m args vs k
            (WCon k fs, Data e targs) ->
                match term.ctor sig e k
                    Some k_ctor ->
                        let fields = term.field_sorts k_ctor.fields
                        have term.datatypes_hold c e
                        have term.datatype_ok_def sig e
                        have term.ctor_fields_ok sig (len targs) sig.datatypes[e].ctors k k_ctor
                        have term.instantiate_twice_all sig targs args fields
                        have term.instantiates_ok sig (len targs) (list.map (term.instantiate args) targs) fields
                        have witness_sorts c m konst d args vs fs (list.map (term.instantiate targs) fields)
                        match witness_values sig konst d args vs fs (list.map (term.instantiate targs) fields)
                            Some xs ->
                                have of_sort c m (Data e (list.map (term.instantiate args) targs)) (Constructed k xs)
                                    == fields_of_sort c m (list.map (term.instantiate (list.map (term.instantiate args) targs)) fields) xs
            (WOf e ws, Data _ targs)  ->
                have list.len_map (term.instantiate args) targs
                have witness_sorts c m konst d args vs ws targs
                match witness_values sig konst d args vs ws targs
                    Some xs -> have kept_sort c m konst e (list.map (term.instantiate args) targs) xs
            (WElement, Unin u targs)  ->
                have zero_in m.domain u (list.map (term.instantiate args) targs)
            _                         -> auto

lemma witness_sorts c m konst d args vs ws ts : c~Context, m~Model, konst~(Sort -> Value -> Option Nat), d~Nat,
                                                args~List Sort, vs~List Value, ws~List Witness, ts~List Sort,
                                                term.fits_all (term.signature c) d (len args) ws ts,
                                                closed: term.sorts_ok (term.signature c) 0 (list.map (term.instantiate args) ts),
                                                fields_of_sort c m args vs,
                                                constants: forall i w2 v : i~Sort, w2~Sort, v~Value,
                                                term.sort_ok (term.signature c) 0 (Arr i w2) and of_sort c m w2 v implies konst_in m (Arr i w2) (konst (Arr i w2) v)
    ensures match witness_values (term.signature c) konst d args vs ws ts
        Some xs -> fields_of_sort c m (list.map (term.instantiate args) ts) xs
        None    -> False
    proof
        decreasing (d, witnesses_size ws + 1)
        have term.fits_all_def (term.signature c) d (len args) ws ts
        match (ws, ts)
            ([], [])           -> auto
            (w :: wr, t :: tr) ->
                have witness_sort c m konst d args vs w t
                have witness_sorts c m konst d args vs wr tr

# Every domain has `Element 0`.
lemma zero_in dom u args : dom~(Nat -> List Sort -> Domain), u~Nat, args~List Sort
    ensures in_domain (dom u args) 0
    proof
        match dom u args
            UpTo _    -> auto
            Countable -> auto
            Unsized   -> auto

# The `k`-th of values of sorts `ss` is of the `k`-th sort.
lemma field_at c m ss vs k : c~Context, m~Model, ss~List Sort, vs~List Value, k~Nat, fields_of_sort c m ss vs,
                             k < len ss
    ensures match (term.element k ss, term.element k vs)
        (Some s, Some v) -> of_sort c m s v
        _                -> False
    proof
        match (ss, vs)
            (_ :: sr, _ :: vr) -> if k == 0 then auto else have field_at c m sr vr (k - 1)
            _                  -> auto

# ── Numbering normal forms ───────────────────────────────────────────────────
# The model `refutes` builds names each array by a number: its normal form
# (`Form`) written as bytes (`form_bytes`) and read as a base-256 number
# after a leading 1, so that the number's size grows with the form's.
# `decode` reads it back. An array inside a form is written as its number,
# which is smaller than the number of the form holding it.

# A normal form: `base` everywhere except at the indices of `stores`.
export record Form
    base~Value
    stores~List (Value, Value)

export fn code f -> n : f~Form, n~Nat
    number_of (1 :: form_bytes f) 0

fn number_of ds acc -> n : ds~List Nat, acc~Nat, n~Nat
    match ds
        []        -> acc
        d :: rest -> number_of rest (acc * 256 + d)

fn form_bytes f -> bs : f~Form, bs~List Nat
    value_bytes f.base ++ nat_bytes (len f.stores) ++ stores_bytes f.stores

fn stores_bytes st -> bs : st~List (Value, Value), bs~List Nat
    match st
        []             -> []
        (j, x) :: rest -> value_bytes j ++ value_bytes x ++ stores_bytes rest

fn value_bytes v -> bs : v~Value, bs~List Nat
    match v
        Truth b          -> [0, if b then 1 else 0]
        Integer n        -> if n >= 0 then 1 :: 0 :: nat_bytes n else 1 :: 1 :: nat_bytes (0 - n)
        Sequence xs      -> 2 :: nat_bytes (len xs) ++ values_bytes xs
        Constructed k fs -> 3 :: nat_bytes k ++ nat_bytes (len fs) ++ values_bytes fs
        Element n        -> 4 :: nat_bytes n
        ArrayElem k      -> 5 :: nat_bytes k

fn values_bytes vs -> bs : vs~List Value, bs~List Nat
    match vs
        []        -> []
        v :: rest -> value_bytes v ++ values_bytes rest

# `n` in seven-bit groups, lowest first, each but the last with 128 added.
fn nat_bytes n -> bs : n~Nat, bs~List Nat
    decreasing n
    if n < 128 then [n] else (128 + n % 128) :: nat_bytes (n / 128)

# The form numbered `n`, if `n` numbers one.
export fn decode n -> r : n~Nat, r~Option Form
    match digits_of n []
        1 :: bs ->
            match read_form bs
                Some (f, []) -> Some f
                _            -> None
        _       -> None

fn digits_of n acc -> ds : n~Nat, acc~List Nat, ds~List Nat
    decreasing n
    if n == 0 then acc else digits_of (n / 256) (n % 256 :: acc)

# Whether reading left `rest` shorter than `bs`.
fn shorter r bs -> b : r~Option (a, List Nat), bs~List Nat, b~Bool
    match r
        Some (_, rest) -> len rest < len bs
        None           -> True

fn read_form bs -> r : bs~List Nat, r~Option (Form, List Nat)
    match read_value bs
        Some (base, rest) ->
            match read_nat rest
                Some (n, more) ->
                    match read_stores n more
                        Some (st, left) -> Some (Form base st, left)
                        None            -> None
                None           -> None
        None              -> None

fn read_nat bs -> r : bs~List Nat, r~Option (Nat, List Nat), shorter r bs
    match bs
        []        -> None
        d :: rest ->
            if d < 128
                Some (d, rest)
            else if d < 256
                match read_nat rest
                    Some (n, more) -> Some (d - 128 + 128 * n, more)
                    None           -> None
            else
                None

fn read_value bs -> r : bs~List Nat, r~Option (Value, List Nat), shorter r bs
    decreasing (len bs, 1)
    match bs
        0 :: b :: rest -> if b == 0 then Some (Truth False, rest) else if b == 1 then Some (Truth True, rest) else None
        1 :: s :: rest ->
            match read_nat rest
                Some (n, more) -> if s == 0 then Some (Integer n, more) else if s == 1 then Some (Integer (0 - n), more) else None
                None           -> None
        2 :: rest      ->
            match read_nat rest
                Some (n, more) ->
                    match read_values n more
                        Some (xs, left) -> Some (Sequence xs, left)
                        None            -> None
                None           -> None
        3 :: rest      ->
            match read_nat rest
                Some (k, more) ->
                    match read_nat more
                        Some (n, after) ->
                            match read_values n after
                                Some (fs, left) -> Some (Constructed k fs, left)
                                None            -> None
                        None            -> None
                None           -> None
        4 :: rest      ->
            match read_nat rest
                Some (n, more) -> Some (Element n, more)
                None           -> None
        5 :: rest      ->
            match read_nat rest
                Some (k, more) -> Some (ArrayElem k, more)
                None           -> None
        _              -> None

fn read_values n bs -> r : n~Nat, bs~List Nat, r~Option (List Value, List Nat), shorter r bs or n == 0
    decreasing (len bs, 2)
    if n == 0
        Some ([], bs)
    else
        match read_value bs
            Some (v, rest) ->
                match read_values (n - 1) rest
                    Some (vs, left) -> Some (v :: vs, left)
                    None            -> None
            None           -> None

fn read_stores n bs -> r : n~Nat, bs~List Nat, r~Option (List (Value, Value), List Nat)
    decreasing len bs
    if n == 0
        Some ([], bs)
    else
        match read_value bs
            Some (j, rest) ->
                match read_value rest
                    Some (x, more) ->
                        match read_stores (n - 1) more
                            Some (st, left) -> Some ((j, x) :: st, left)
                            None            -> None
                    None           -> None
            None           -> None

# ── Normal forms ─────────────────────────────────────────────────────────────
# An array is named by one normal form: its constant `base` and the stores
# that differ from it, each index once, in order (`before`). How depends on
# the index sort (`index_kind`), given the model's domains:
#
# - `Listed es`, a finite sort whose elements are `es` (`Bool`, an
#   uninterpreted sort with `UpTo n`): the base is the value at the first of
#   `es`, and stores are at the others;
# - `Unbounded`, a sort this module can write a value of outside any finite
#   set (`fresh`): `Int`, `(Seq e)` for any `e` with a value (`value_of`),
#   an uninterpreted sort with `Countable` elements, `(Array i w)` with `w`
#   unbounded; stores anywhere;
# - `Opaque`, a datatype or any other sort: only constant arrays are named.
#
# Two normal forms are equal exactly when the arrays are the same function
# (`normal_extensional`, for two different normal forms of one closed array
# sort of the context): if their bases differ, they differ at the first
# listed element, at an index stored in neither (`fresh`), or, at an
# `Opaque` sort where a normal form has no stores, anywhere (no sort is
# empty); if their bases agree, at a stored index.
#
# "No sort is empty" and "`(Seq e)` is unbounded" rest on every sort of a
# context having a value: `value_of_sort` proves that `value_of` gives one,
# in a model whose arrays include the constant arrays `konst` names; the
# normal forms' `konst` (below) names arrays of `normal_arrays`
# (`normal_constants`). `fresh` and `normal_differ` find their index by
# computing it. For two different normal forms it is of the index sort
# (`normal_extensional`); otherwise `normal_differ` is `Truth False` (equal
# or undecodable numbers), and `fresh` is `None` at a sort that isn't
# unbounded.

# How normal forms are made at an index sort.
enum Kind
    Listed es : es~List Value
    Unbounded
    Opaque

# A listed domain is enumerated; one with more than `LISTED` elements is
# treated as `Opaque` (only constant arrays named), so that a model with a
# huge domain makes `refutes` slower to say less, not hang.
let LISTED = 1024

fn index_kind sig dom i -> k : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, k~Kind
    match i
        Bool        -> Listed [Truth False, Truth True]
        Unin u args ->
            match dom u args
                UpTo n    -> if n < LISTED then Listed (elements_upto n) else Opaque
                Countable -> Unbounded
                Unsized   -> Opaque
        _           -> if unbounded sig dom i then Unbounded else Opaque

# `Element 0`, …, `Element n`.
fn elements_upto n -> es : n~Nat, es~List Value
    elements_from 0 (n + 1)

fn elements_from k count -> es : k~Nat, count~Nat, es~List Value
    if count == 0 then [] else Element k :: elements_from (k + 1) (count - 1)

# The number of the constant array of `v`, at any array sort: its normal
# form has no stores, whatever the index sort, so `s` isn't needed (it is
# there to fit `value_of`'s `konst`).
fn constant_number s v -> r : s~Sort, v~Value, r~Option Nat
    Some (code (Form v []))

# Whether this module can write a value of `s` outside any finite set.
fn unbounded sig dom s -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, r~Bool
    match s
        Int         -> True
        Seq e       -> value_of sig constant_number e != None
        Unin u args -> dom u args == Countable
        Arr _ w     -> unbounded sig dom w
        _           -> False

# A strict total order on values (by constructor, then by contents):
# `before_irreflexive`, `before_transitive`, `before_total` below.
fn before a b -> r : a~Value, b~Value, r~Bool
    match (a, b)
        (Truth x, Truth y)                   -> not x and y
        (Integer x, Integer y)               -> x < y
        (Sequence xs, Sequence ys)           -> all_before xs ys
        (Constructed k xs, Constructed l ys) -> k < l or (k == l and all_before xs ys)
        (Element x, Element y)               -> x < y
        (ArrayElem k, ArrayElem l)           -> k < l
        _                                    -> rank a < rank b

fn rank v -> r : v~Value, r~Nat
    match v
        Truth _         -> 0
        Integer _       -> 1
        Sequence _      -> 2
        Constructed _ _ -> 3
        Element _       -> 4
        ArrayElem _     -> 5

# Lists compared element by element, a shorter one first when it is a
# prefix of the other.
fn all_before xs ys -> r : xs~List Value, ys~List Value, r~Bool
    match (xs, ys)
        ([], [])           -> False
        ([], _)            -> True
        (_, [])            -> False
        (x :: xr, y :: yr) -> before x y or (x == y and all_before xr yr)

# A value of unbounded sort `s` that isn't one of `used`: an integer or an
# element above them all, a sequence longer than them all, a constant
# array whose constant is none of theirs.
fn fresh sig s used -> r : sig~Sig, s~Sort, used~List Value, r~Option Value
    match s
        Int      -> Some (Integer (1 + max_int used))
        Unin _ _ -> Some (Element (1 + max_element used))
        Seq e    ->
            match value_of sig constant_number e
                Some d -> Some (Sequence (repeat (1 + max_length used) d))
                None   -> None
        Arr _ w  ->
            match fresh sig w (bases used)
                Some b -> Some (ArrayElem (code (Form b [])))
                None   -> None
        _        -> None

fn max_element vs -> r : vs~List Value, r~Nat
    match vs
        []                -> 0
        Element n :: rest -> if n > max_element rest then n else max_element rest
        _ :: rest         -> max_element rest

fn max_int vs -> r : vs~List Value, r~Int
    match vs
        []                -> 0
        Integer n :: rest -> if n > max_int rest then n else max_int rest
        _ :: rest         -> max_int rest

fn max_length vs -> r : vs~List Value, r~Nat
    match vs
        []                  -> 0
        Sequence xs :: rest -> if len xs > max_length rest then len xs else max_length rest
        _ :: rest           -> max_length rest

fn repeat n x -> r : n~Nat, x~Value, r~List Value
    if n == 0 then [] else x :: repeat (n - 1) x

# The constants of the arrays numbered by `vs`.
fn bases vs -> r : vs~List Value, r~List Value
    match vs
        []                  -> []
        ArrayElem k :: rest ->
            match decode k
                Some f -> f.base :: bases rest
                None   -> bases rest
        _ :: rest           -> bases rest

# Whether `base` and `stores` are a normal form at index sort `i`.
fn canonical sig dom i base stores -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, base~Value,
                                          stores~List (Value, Value), r~Bool
    if stores == []
        True
    else
        match index_kind sig dom i
            Listed es -> sorted_stores stores and no_store_of base stores and all_listed (drop 1 es) stores
            Unbounded -> sorted_stores stores and no_store_of base stores
            Opaque    -> False

fn all_listed es st -> r : es~List Value, st~List (Value, Value), r~Bool
    match st
        []             -> True
        (j, _) :: rest -> contains es j and all_listed es rest

fn sorted_stores st -> r : st~List (Value, Value), r~Bool
    match st
        []                       -> True
        [_]                      -> True
        (j, _) :: (k, x) :: rest -> before j k and sorted_stores ((k, x) :: rest)

fn no_store_of base st -> r : base~Value, st~List (Value, Value), r~Bool
    match st
        []             -> True
        (_, x) :: rest -> x != base and no_store_of base rest

# What `stores` hold at `i`, the first store at `i` hiding later ones, or
# `base`.
fn read_stores_at stores base i -> r : stores~List (Value, Value), base~Value, i~Value, r~Value
    match stores
        []             -> base
        (j, x) :: rest -> if j == i then x else read_stores_at rest base i

# `(j, x)` put in `st`, which is sorted, in its place, replacing a store at
# `j`.
fn insert_store j x st -> r : j~Value, x~Value, st~List (Value, Value), r~List (Value, Value)
    match st
        []             -> [(j, x)]
        (k, y) :: rest ->
            if j == k then (j, x) :: rest else if before j k then (j, x) :: st else (k, y) :: insert_store j x rest

fn drop_base base st -> r : base~Value, st~List (Value, Value), r~List (Value, Value)
    match st
        []             -> []
        (j, x) :: rest -> if x == base then drop_base base rest else (j, x) :: drop_base base rest

# `stores` sorted by index, the first store at an index hiding later ones.
fn sort_stores stores -> r : stores~List (Value, Value), r~List (Value, Value)
    match stores
        []             -> []
        (j, x) :: rest -> insert_store j x (sort_stores rest)

# The normal form of `base` with `stores` (the first store at an index
# hiding later ones), for index sort `i`.
fn normalize sig dom i base stores -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, base~Value,
                                          stores~List (Value, Value), r~Option Form
    match index_kind sig dom i
        Listed es ->
            match es
                first :: others ->
                    let at_first = read_stores_at stores base first
                    Some (Form at_first (listed_stores others stores base at_first))
                []              -> None
        Unbounded -> Some (Form base (drop_base base (sort_stores stores)))
        Opaque    -> if stores == [] then Some (Form base []) else None

# The stores at `es` (in order) of `stores` over `base`, but those equal to
# `at_first`.
fn listed_stores es stores base at_first -> r : es~List Value, stores~List (Value, Value), base~Value, at_first~Value,
                                                r~List (Value, Value)
    match es
        []        -> []
        e :: rest ->
            let x = read_stores_at stores base e
            if x == at_first then listed_stores rest stores base at_first else (e, x) :: listed_stores rest stores base at_first

# The index sort of array sort `s`.
fn index_of s -> r : s~Sort, r~Option Sort
    match s
        Arr i _ -> Some i
        _       -> None

fn numbered r -> n : r~Option Form, n~Option Nat
    match r
        Some f -> Some (code f)
        None   -> None

fn normal_const sig dom s v -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, v~Value, r~Option Nat
    match index_of s
        Some i -> numbered (normalize sig dom i v [])
        None   -> None

fn normal_store sig dom s k j x -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, k~Nat, j~Value, x~Value,
                                       r~Option Nat
    match (index_of s, decode k)
        (Some i, Some f) -> numbered (normalize sig dom i f.base ((j, x) :: f.stores))
        _                -> None

fn normal_select k i -> r : k~Nat, i~Value, r~Option Value
    match decode k
        Some f -> Some (read_stores_at f.stores f.base i)
        None   -> None

# `a` plus `b` at every index, for arrays of `Int`s.
fn normal_sum sig dom s a b -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, a~Nat, b~Nat, r~Option Nat
    match (index_of s, decode a, decode b)
        (Some i, Some f, Some g) ->
            match (f.base, g.base)
                (Integer x, Integer y) ->
                    match sums_at f.stores g.stores f.base g.base (list.keys f.stores ++ list.keys g.stores)
                        Some st -> numbered (normalize sig dom i (Integer (x + y)) st)
                        None    -> None
                _                      -> None
        _                        -> None

fn sums_at sa sb ba bb is -> r : sa~List (Value, Value), sb~List (Value, Value), ba~Value, bb~Value, is~List Value,
                                 r~Option (List (Value, Value))
    match is
        []        -> Some []
        j :: rest ->
            match (read_stores_at sa ba j, read_stores_at sb bb j, sums_at sa sb ba bb rest)
                (Integer p, Integer q, Some st) -> Some ((j, Integer (p + q)) :: st)
                _                               -> None

# An index where the arrays numbered `a` and `b` of array sort `s` differ,
# if they are different normal forms: where their bases differ, the first
# listed element, an index stored in neither, or any index; else the first
# stored index where they differ.
fn normal_differ sig dom s a b -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, a~Nat, b~Nat, r~Value
    match (index_of s, decode a, decode b)
        (Some i, Some f, Some g) ->
            if f.base != g.base
                match index_kind sig dom i
                    Listed (e :: _) -> e
                    Unbounded       -> or_any (fresh sig i (list.keys f.stores ++ list.keys g.stores))
                    _               -> or_any (value_of sig constant_number i)
            else
                first_difference f.stores g.stores f.base (list.keys f.stores ++ list.keys g.stores)
        _                        -> Truth False

fn or_any r -> v : r~Option Value, v~Value
    match r
        Some x -> x
        None   -> Truth False

fn first_difference sa sb base is -> r : sa~List (Value, Value), sb~List (Value, Value), base~Value, is~List Value,
                                         r~Value
    match is
        []        -> Truth False
        j :: rest ->
            if read_stores_at sa base j != read_stores_at sb base j then j else first_difference sa sb base rest

# Whether `k` is the number of a normal form of array sort `s`: `code` of
# what it decodes to (one number per form: bytes that read back the same,
# such as a padded group or "-0", aren't its number), canonical, with a base
# and stores of the sorts `s` needs. An array inside it has a smaller
# number (it is written inside `k`'s bytes), which is what ends the check.
export fn normal_in sig dom s k -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, k~Nat, r~Bool
    decreasing (k + 1, 0)
    match (s, decode k)
        (Arr i w, Some f) ->
            code f == k and canonical sig dom i f.base f.stores and normal_value sig dom w f.base k
                and normal_stores sig dom i w f.stores k
        _                 -> False

# One number per array: two arrays of the normal forms' model that decode
# to the same normal form are the same number (each is `code` of it).
export lemma one_number sig dom s k l : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, k~Nat, l~Nat,
                                        normal_in sig dom s k, normal_in sig dom s l, decode k == decode l
    ensures k == l

# Whether `v` is a value of sort `s` in the built model, where the arrays
# in it number less than `bound`.
fn normal_value sig dom s v bound -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, v~Value, bound~Nat, r~Bool
    decreasing (bound, value_size v)
    match (s, v)
        (Bool, Truth _)                 -> True
        (Int, Integer _)                -> True
        (Seq e, Sequence xs)            -> normal_values sig dom e xs bound
        (Arr _ _, ArrayElem k)          -> k < bound and normal_in sig dom s k
        (Data d args, Constructed k fs) ->
            match term.ctor sig d k
                Some c -> normal_fields sig dom (list.map (term.instantiate args) (term.field_sorts c.fields)) fs bound
                None   -> False
        (Unin u args, Element n)        -> in_domain (dom u args) n
        _                               -> False

fn normal_values sig dom s vs bound -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, vs~List Value, bound~Nat,
                                           r~Bool
    decreasing (bound, values_size vs)
    match vs
        []        -> True
        v :: rest -> normal_value sig dom s v bound and normal_values sig dom s rest bound

fn normal_fields sig dom ss vs bound -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), ss~List Sort, vs~List Value,
                                            bound~Nat, r~Bool
    decreasing (bound, values_size vs)
    match (ss, vs)
        ([], [])           -> True
        (s :: sr, v :: vr) -> normal_value sig dom s v bound and normal_fields sig dom sr vr bound
        _                  -> False

fn normal_stores sig dom i w st bound -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, w~Sort,
                                             st~List (Value, Value), bound~Nat, r~Bool
    decreasing (bound, stores_size st)
    match st
        []             -> True
        (j, x) :: rest ->
            normal_value sig dom i j bound and normal_value sig dom w x bound and normal_stores sig dom i w rest bound

fn value_size v -> n : v~Value, n~Nat
    match v
        Sequence xs      -> 1 + values_size xs
        Constructed _ fs -> 1 + values_size fs
        _                -> 1

fn values_size vs -> n : vs~List Value, n~Nat
    match vs
        []        -> 1
        v :: rest -> 1 + value_size v + values_size rest

fn stores_size st -> n : st~List (Value, Value), n~Nat
    match st
        []             -> 1
        (j, x) :: rest -> 1 + value_size j + value_size x + stores_size rest

# `m` with its arrays replaced by the normal forms' model: an array is the
# number of a normal form of its sort (`normal_in`); constant arrays,
# stores and `map +` make normal forms; a normal form is read by its
# stores; a `lambda` is not given. This is the model `refutes` evaluates
# in; `m`'s own arrays are not used.
export fn normal_arrays sig m -> r : sig~Sig, m~Model, r~Model
    let dom = m.domain
    let select = \_ k i -> normal_select k i
    let const = \s v -> normal_const sig dom s v
    let store = \s k j x -> normal_store sig dom s k j x
    let sum = \s a b -> normal_sum sig dom s a b
    let lambda = \_ _ _ _ _ -> None
    let array_in = \s k -> normal_in sig dom s k
    let differ = \s a b -> normal_differ sig dom s a b
    Model m.funs select const store sum lambda array_in differ m.div_zero m.mod_zero m.nth_out m.wrong_sel dom m.fuel

# The array Z3's `((as const s) v)` is in the normal forms' model, with
# the domains `dom`: for the readers of Z3's output.
export fn const_array sig dom s v -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, v~Value, r~Option Value
    match normal_const sig dom s v
        Some k -> Some (ArrayElem k)
        None   -> None

# The array Z3's `(store a j x)` is there.
export fn store_array sig dom s a j x -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, a~Value, j~Value, x~Value,
                                             r~Option Value
    match a
        ArrayElem k ->
            match normal_store sig dom s k j x
                Some l -> Some (ArrayElem l)
                None   -> None
        _           -> None

# The array Z3's `((_ map (+ (Int Int) Int)) a b)` is there.
export fn sum_array sig dom s a b -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, a~Value, b~Value, r~Option Value
    match (a, b)
        (ArrayElem k, ArrayElem l) ->
            match normal_sum sig dom s k l
                Some n -> Some (ArrayElem n)
                None   -> None
        _                          -> None

# The element at `j` of the array `a` is there.
export fn select_array a j -> r : a~Value, j~Value, r~Option Value
    match a
        ArrayElem k -> normal_select k j
        _           -> None

# Kleene's `and` of two answers.
fn both p q -> r : p~Result Unknown Bool, q~Result Unknown Bool, r~Result Unknown Bool
    match (p, q)
        (Ok False, _)      -> Ok False
        (_, Ok False)      -> Ok False
        (Ok True, Ok True) -> Ok True
        (Err e, _)         -> Err e
        (_, Err e)         -> Err e

# ── Evaluation ───────────────────────────────────────────────────────────────

# How definitions are evaluated: `AsGiven`, by the model; `Unfolding`, each
# one marked terminating as its own body.
export enum Mode
    AsGiven
    Unfolding

# What evaluation at one level uses: `value`, evaluation one level down (a
# definition's body, in `Unfolding`).
record Lower
    value~(List (Result Unknown Value) -> List Sort -> Term -> Result Unknown Value)

# Evaluation `fuel` levels deep at most.
fn level mode c m fuel -> low : mode~Mode, c~Context, m~Model, fuel~Nat, low~Lower
    if fuel == 0
        Lower (\_ _ _ -> Err OutOfFuel)
    else
        Lower (\env senv t -> value (level mode c m (fuel - 1)) mode c m env senv t)

# The value of `t`, where `env` gives the values of its variables (`Var 0`
# first) and `senv` their sorts.
fn value low mode c m env senv t -> r : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                        senv~List Sort, t~Term, r~Result Unknown Value
    match t
        Var i          ->
            match term.element i env
                Some v -> v
                None   -> Err IllSorted
        App h args     -> apply low mode c m env senv t h args
        Let binds body ->
            # A `let` binds all its names at once, each in the outer
            # environment; it must bind at least one (`term.sort_of`).
            if binds == []
                Err IllSorted
            else
                match term.sorts_of (term.signature c) senv (term.bind_terms binds)
                    Ok ss -> value low mode c m (list.reverse (bound low mode c m env senv binds) ++ env) (list.reverse ss ++ senv) body
                    Err _ -> Err IllSorted
        # The array the model names for this `lambda` and the values of
        # the variables around it.
        Lam _ x body   ->
            do
                s <- sort_here c senv t
                vs <- all_known env
                given_array c m s LambdaNotGiven (m.lambda s vs senv x body)
        All _ _ _      -> Err Quantified

fn bound low mode c m env senv binds -> rs : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                             senv~List Sort, binds~List (Name, Term), rs~List (Result Unknown Value)
    match binds
        []             -> []
        (_, t) :: rest -> value low mode c m env senv t :: bound low mode c m env senv rest

fn values low mode c m env senv ts -> rs : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                           senv~List Sort, ts~List Term, rs~List (Result Unknown Value)
    match ts
        []        -> []
        t :: rest -> value low mode c m env senv t :: values low mode c m env senv rest

# Every result, if each is a value.
fn all_known rs -> r : rs~List (Result Unknown Value), r~Result Unknown (List Value)
    match rs
        []           -> Ok []
        Ok v :: rest ->
            do
                vs <- all_known rest
                Ok (v :: vs)
        Err e :: _   -> Err e

# The sort of `t` (whose head is applied here).
fn sort_here c senv t -> r : c~Context, senv~List Sort, t~Term, r~Result Unknown Sort
    match term.sort_of (term.signature c) senv t
        Ok s  -> Ok s
        Err _ -> Err IllSorted

# `h` applied to `args`; `t` is the whole application.
fn apply low mode c m env senv t h args -> r : low~Lower, mode~Mode, c~Context, m~Model,
                                               env~List (Result Unknown Value), senv~List Sort, t~Term, h~Head,
                                               args~List Term, r~Result Unknown Value
    match h
        Prim op    -> prim low mode c m env senv t op args
        Num n      -> Ok (Integer n)
        Boolean b  -> Ok (Truth b)
        EmptySeq _ -> Ok (Sequence [])
        ConstArr s ->
            match values low mode c m env senv args
                [v] ->
                    do
                        x <- v
                        given_array c m s (NotGiven h) (m.const s x)
                _   -> Err IllSorted
        # The datatype `d` is not needed: a well-sorted term applies a
        # tester or selector only to values of its own datatype.
        Con _ k _  ->
            do
                vs <- all_known (values low mode c m env senv args)
                Ok (Constructed k vs)
        Is _ k     ->
            match values low mode c m env senv args
                [v] ->
                    match v
                        Ok (Constructed l _) -> Ok (Truth (k == l))
                        Ok _                 -> Err IllSorted
                        Err e                -> Err e
                _   -> Err IllSorted
        Sel d k j  ->
            match (args, values low mode c m env senv args)
                ([a], [v]) ->
                    match v
                        Ok (Constructed l fs) ->
                            if k == l
                                match term.element j fs
                                    Some x -> Ok x
                                    None   -> Err IllSorted
                            else
                                do
                                    s <- sort_here c senv a
                                    fs_sort <- sort_here c senv t
                                    match s
                                        Data _ sargs -> given c m fs_sort h (m.wrong_sel d k j sargs (Constructed l fs))
                                        _            -> Err IllSorted
                        Ok _                  -> Err IllSorted
                        Err e                 -> Err e
                _          -> Err IllSorted
        Fun f      -> call low mode c m senv t f (values low mode c m env senv args)

# The `f`-th function at arguments `rs`.
fn call low mode c m senv t f rs -> r : low~Lower, mode~Mode, c~Context, m~Model, senv~List Sort, t~Term, f~Nat,
                                        rs~List (Result Unknown Value), r~Result Unknown Value
    match (mode, term.definition (term.defs c) f)
        (Unfolding, Some d) ->
            if unfolds d then low.value (list.reverse rs) (term.binder_env d.params) d.body else Err NotTerminating
        _                   ->
            do
                vs <- all_known rs
                s <- sort_here c senv t
                given c m s (Fun f) (m.funs f vs)

fn as_bool r -> b : r~Result Unknown Value, b~Result Unknown Bool
    match r
        Ok (Truth x) -> Ok x
        Ok _         -> Err IllSorted
        Err e        -> Err e

fn as_int r -> n : r~Result Unknown Value, n~Result Unknown Int
    match r
        Ok (Integer x) -> Ok x
        Ok _           -> Err IllSorted
        Err e          -> Err e

fn truth r -> v : r~Result Unknown Bool, v~Result Unknown Value
    match r
        Ok b  -> Ok (Truth b)
        Err e -> Err e

# Kleene's `and` of `ts`, left to right, stopping at a definite `False`.
fn conj low mode c m env senv ts -> r : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                        senv~List Sort, ts~List Term, r~Result Unknown Bool
    match ts
        []        -> Ok True
        t :: rest ->
            match as_bool (value low mode c m env senv t)
                Ok False -> Ok False
                first    -> both first (conj low mode c m env senv rest)

# The sum of `ts`, left to right: `Err` at the first that isn't an integer.
fn adds low mode c m env senv ts -> r : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                        senv~List Sort, ts~List Term, r~Result Unknown Value
    match ts
        []        -> Ok (Integer 0)
        t :: rest -> ints (value low mode c m env senv t) (adds low mode c m env senv rest) (\x y -> Ok (Integer (x + y)))

# Kleene's `or` of `ts`, left to right, stopping at a definite `True`.
fn disj low mode c m env senv ts -> r : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                        senv~List Sort, ts~List Term, r~Result Unknown Bool
    match ts
        []        -> Ok False
        t :: rest ->
            match as_bool (value low mode c m env senv t)
                Ok True -> Ok True
                first   -> either first (disj low mode c m env senv rest)

# Kleene's `or` of two answers.
fn either p q -> r : p~Result Unknown Bool, q~Result Unknown Bool, r~Result Unknown Bool
    match (p, q)
        (Ok True, _)         -> Ok True
        (_, Ok True)         -> Ok True
        (Ok False, Ok False) -> Ok False
        (Err e, _)           -> Err e
        (_, Err e)           -> Err e

fn negate r -> s : r~Result Unknown Bool, s~Result Unknown Bool
    match r
        Ok b  -> Ok (not b)
        Err e -> Err e

# Integers `x` and `y`, both known, combined by `f`.
fn ints rx ry f -> r : rx~Result Unknown Value, ry~Result Unknown Value, f~(Int -> Int -> Result Unknown Value),
                       r~Result Unknown Value
    do
        x <- as_int rx
        y <- as_int ry
        f x y

fn items r -> xs : r~Result Unknown Value, xs~Result Unknown (List Value)
    match r
        Ok (Sequence ys) -> Ok ys
        Ok _             -> Err IllSorted
        Err e            -> Err e

fn concat_all rs -> r : rs~List (Result Unknown Value), r~Result Unknown (List Value)
    match rs
        []        -> Ok []
        x :: rest ->
            do
                xs <- items x
                ys <- concat_all rest
                Ok (xs ++ ys)

# The built-in operation `op` applied to `args`; `t` is the whole term.
fn prim low mode c m env senv t op args -> r : low~Lower, mode~Mode, c~Context, m~Model,
                                               env~List (Result Unknown Value), senv~List Sort, t~Term, op~Op,
                                               args~List Term, r~Result Unknown Value
    match (op, args)
        (Not, [a])              -> truth (negate (as_bool (value low mode c m env senv a)))
        (And, _)                -> truth (conj low mode c m env senv args)
        (Or, _)                 -> truth (disj low mode c m env senv args)
        (Implies, [a, b])       ->
            match as_bool (value low mode c m env senv a)
                Ok False -> Ok (Truth True)
                first    -> truth (either (negate first) (as_bool (value low mode c m env senv b)))
        (Ite, [p, a, b])        ->
            match as_bool (value low mode c m env senv p)
                Ok True  -> value low mode c m env senv a
                Ok False -> value low mode c m env senv b
                Err e    -> Err e
        (Eq, [a, b])            ->
            do
                x <- value low mode c m env senv a
                y <- value low mode c m env senv b
                Ok (Truth (x == y))
        (Add, [a, b])           -> ints (value low mode c m env senv a) (value low mode c m env senv b) (\x y -> Ok (Integer (x + y)))
        (Add, _ :: _ :: _ :: _) -> adds low mode c m env senv args
        (Sub, [a, b])           -> ints (value low mode c m env senv a) (value low mode c m env senv b) (\x y -> Ok (Integer (x - y)))
        (Mul, [a, b])           -> ints (value low mode c m env senv a) (value low mode c m env senv b) (\x y -> Ok (Integer (x * y)))
        (Neg, [a])              ->
            do
                x <- as_int (value low mode c m env senv a)
                Ok (Integer (0 - x))
        (Abs, [a])              ->
            do
                x <- as_int (value low mode c m env senv a)
                Ok (Integer (if x >= 0 then x else 0 - x))
        # Euclidean, as SMT-LIB's `Ints` theory defines `div` and `mod` (the
        # remainder is never negative), and as Checkers' `/` and `%` are. By
        # zero, they are what the model says.
        (Div, [a, b])           ->
            ints (value low mode c m env senv a) (value low mode c m env senv b) (\x y -> if y != 0 then Ok (Integer (x / y)) else int_given (m.div_zero x) (Prim Div))
        (Mod, [a, b])           ->
            ints (value low mode c m env senv a) (value low mode c m env senv b) (\x y -> if y != 0 then Ok (Integer (x % y)) else int_given (m.mod_zero x) (Prim Mod))
        (Lt, [a, b])            -> ints (value low mode c m env senv a) (value low mode c m env senv b) (\x y -> Ok (Truth (x < y)))
        (Le, [a, b])            -> ints (value low mode c m env senv a) (value low mode c m env senv b) (\x y -> Ok (Truth (x <= y)))
        (Gt, [a, b])            -> ints (value low mode c m env senv a) (value low mode c m env senv b) (\x y -> Ok (Truth (x > y)))
        (Ge, [a, b])            -> ints (value low mode c m env senv a) (value low mode c m env senv b) (\x y -> Ok (Truth (x >= y)))
        (Select, [a, i])        ->
            do
                x <- value low mode c m env senv a
                j <- value low mode c m env senv i
                s <- sort_here c senv a
                w <- sort_here c senv t
                match x
                    ArrayElem k -> given c m w (Prim Select) (m.select s k j)
                    _           -> Err IllSorted
        (Store, [a, i, v])      ->
            do
                x <- value low mode c m env senv a
                j <- value low mode c m env senv i
                y <- value low mode c m env senv v
                s <- sort_here c senv t
                match x
                    ArrayElem k -> given_array c m s (NotGiven (Prim Store)) (m.store s k j y)
                    _           -> Err IllSorted
        (MapAdd, [a, b])        ->
            do
                x <- value low mode c m env senv a
                y <- value low mode c m env senv b
                s <- sort_here c senv t
                match (x, y)
                    (ArrayElem p, ArrayElem q) -> given_array c m s (NotGiven (Prim MapAdd)) (m.sum s p q)
                    _                          -> Err IllSorted
        (SeqLen, [a])           ->
            do
                xs <- items (value low mode c m env senv a)
                Ok (Integer (len xs))
        # Inside the sequence, its element; outside, what the model says
        # (Z3 leaves `seq.nth` out of range unspecified).
        (SeqNth, [a, i])        ->
            do
                xs <- items (value low mode c m env senv a)
                n <- as_int (value low mode c m env senv i)
                if 0 <= n and n < len xs
                    match term.element n xs
                        Some x -> Ok x
                        None   -> Err IllSorted
                else
                    do
                        s <- sort_here c senv t
                        given c m s (Prim SeqNth) (m.nth_out s xs n)
        (SeqUnit, [a])          ->
            do
                x <- value low mode c m env senv a
                Ok (Sequence [x])
        (SeqConcat, _)          ->
            do
                xs <- concat_all (values low mode c m env senv args)
                Ok (Sequence xs)
        # `n` elements from `i`, as many as there are; empty unless
        # `0 <= i < len` and `0 < n` (SMT-LIB's `str.substr`, and Z3's
        # `seq.extract`).
        (SeqExtract, [a, i, n]) ->
            do
                xs <- items (value low mode c m env senv a)
                from <- as_int (value low mode c m env senv i)
                count <- as_int (value low mode c m env senv n)
                if 0 <= from and from < len xs and 0 < count
                    let rest = drop from xs
                    Ok (Sequence (if count <= len rest then take count rest else rest))
                else
                    Ok (Sequence [])
        _                       -> Err IllSorted

fn int_given got h -> r : got~Option Int, h~Head, r~Result Unknown Value
    match got
        Some n -> Ok (Integer n)
        None   -> Err (NotGiven h)

# ── The meaning ──────────────────────────────────────────────────────────────

# The value of `t` in `m`, if `t` is a term of `c` without free variables
# (else `IllSorted`).
export fn eval c m t -> r : c~Context, m~Model, t~Term, r~Result Unknown Value
    if closed c t
        value (level AsGiven c m m.fuel) AsGiven c m [] [] t
    else
        Err IllSorted

# Whether `t` is a term of `c` without free variables: it has a sort there.
fn closed c t -> r : c~Context, t~Term, r~Bool
    match term.sort_of (term.signature c) [] t
        Ok _  -> True
        Err _ -> False

# Whether `t` is true in `m`.
export fn holds c m t -> r : c~Context, m~Model, t~Term, r~Bool
    eval c m t == Ok (Truth True)

# Whether `t` is false in `m`.
export fn fails c m t -> r : c~Context, m~Model, t~Term, r~Bool
    eval c m t == Ok (Truth False)

# Whether each of `ts` is true in `m`.
export fn holds_all c m ts -> r : c~Context, m~Model, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> holds c m t and holds_all c m rest

# Whether each of `vs` is a value of the sort in the same place of `ss`.
export fn values_of_sorts c m ss vs -> r : c~Context, m~Model, ss~List Sort, vs~List Value, r~Bool
    fields_of_sort c m ss vs

# Whether axiom `a` holds at the values `vs` of its variables, in order.
# Values that aren't of the variables' sorts in `m` are not among the ones
# `a` speaks of, so it holds at them: as a hypothesis ("`a` holds at all
# values") this asks nothing of them, and as a conclusion it says nothing
# about them. An axiom that isn't well-sorted in `c` (`term.axiom_ok`) holds
# nowhere.
export fn holds_at c m a vs -> r : c~Context, m~Model, a~Axiom, vs~List Value, r~Bool
    if not (term.axiom_ok c a)
        False
    else if values_of_sorts c m (term.var_sorts a.vars) vs
        value (level AsGiven c m m.fuel) AsGiven c m (list.reverse (list.map (\v -> Ok v) vs)) (term.binder_env a.vars) a.body
            == Ok (Truth True)
    else
        True

# The equation of definition `d`, the `n`-th function: for all values of
# its parameters, `(= (f x1 … xk) body)`. In the meaning a definition is
# this fact, so a model satisfies `d` when `holds_at` is true for it at all
# values.
export fn definition_axiom n d -> a : n~Nat, d~Def, a~Axiom
    let k = len d.params
    Axiom d.params (App (Prim Eq) [App (Fun n) (params_from k), d.body]) [] 0

# The body of the `n`-th function's definition, if it is a `define-fun`
# (`Plain`) without parameters, as `ckc` names a `let`'s value: the term
# the function is. (A recursive one without parameters may have no
# solution, `f = f + 1`; Z3 5.3.3 answers `sat` to it, so it is left out.)
export fn constant_body c n -> r : c~Context, n~Nat, r~Option Term
    match term.definition (term.defs c) n
        Some d ->
            match d.kind
                Plain     -> if d.params == [] then Some d.body else None
                Recursive -> None
        None   -> None

# Where the `n`-th function is defined without parameters as `b`, and its
# equation holds at no values (every definition's does, in a model that
# satisfies it: `holds_at` at all values), `(= f b)` is true, if it is a
# closed term (`boolean`). What `smt.cert`'s `Define` step relies on.
export lemma constant_holds c m n b : c~Context, m~Model, n~Nat, b~Term, constant_body c n == Some b,
                                      boolean c (App (Prim Eq) [App (Fun n) [], b]),
                                      definitions: (forall g d : g~Nat, d~Def, contains (term.defs c) (g, d),
                                                    holds_at c m (definition_axiom g d) [])
    ensures holds c m (App (Prim Eq) [App (Fun n) [], b])
    proof
        match term.definition (term.defs c) n
            Some d ->
                have term.definition_listed (term.defs c) n d
                have definitions n d
                have term.binder_env_def d.params
                have params_from 0 == []
            None   -> auto

# `Var (k - 1)`, …, `Var 0`: the parameters of a binder list of `k`, in
# order (the last one bound is `Var 0`).
fn params_from k -> ts : k~Nat, ts~List Term
    if k == 0 then [] else Var (k - 1) :: params_from (k - 1)

# The value of `t` with each definition `refutes` may run (`unfolds`) run
# as its own body, if `t` is a term of `c` without free variables (else `IllSorted`).
export fn eval_unfolding c m t -> r : c~Context, m~Model, t~Term, r~Result Unknown Value
    if closed c t
        value (level Unfolding c m m.fuel) Unfolding c m [] [] t
    else
        Err IllSorted

# Whether `refutes` runs `d` as its own body: a `define-fun` (`Plain`)
# always, since its body applies only functions declared before it
# (`term.plain_bodies`); a recursive one only when marked terminating.
fn unfolds d -> r : d~Def, r~Bool
    match d.kind
        Plain     -> True
        Recursive -> d.terminates

# Whether `refutes` may run every definition of `c` (`unfolds`): every
# recursive one is marked terminating.
export fn defs_run c -> r : c~Context, r~Bool
    all_marked (term.defs c)

# Whether every recursive definition of `ds` is marked terminating.
fn all_marked ds -> r : ds~List (Nat, Def), r~Bool
    match ds
        []             -> True
        (_, d) :: rest -> unfolds d and all_marked rest

# Whether `t` has no `lambda` in it (a `forall` inside a formula is a
# separate question: `term.quantifier_free`). An `All`'s patterns aren't
# looked at, nor are an axiom's: no pattern is ever evaluated, so a
# `lambda` in one (as `ckc` writes a function argument there) has no value
# to find.
export fn lambda_free t -> r : t~Term, r~Bool
    match t
        Var _          -> True
        App _ args     -> all_lambda_free args
        Let binds body -> binds_lambda_free binds and lambda_free body
        Lam _ _ _      -> False
        All _ body _   -> lambda_free body

export fn all_lambda_free ts -> r : ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> lambda_free t and all_lambda_free rest

fn binds_lambda_free bs -> r : bs~List (Name, Term), r~Bool
    match bs
        []             -> True
        (_, t) :: rest -> lambda_free t and binds_lambda_free rest

fn defs_lambda_free ds -> r : ds~List (Nat, Def), r~Bool
    match ds
        []             -> True
        (_, d) :: rest -> lambda_free d.body and defs_lambda_free rest

# Whether no fact or definition of `c`, nor `goal`, has a `lambda` in it.
export fn without_lambda c goal -> r : c~Context, goal~Term, r~Bool
    lambda_free goal and all_lambda_free (term.facts c) and defs_lambda_free (term.defs c)

# Whether no fact or definition of `c`, nor `goal`, has a `forall` inside a
# formula (`term.All`), which no model gives a value.
export fn without_forall c goal -> r : c~Context, goal~Term, r~Bool
    term.quantifier_free goal and term.all_quantifier_free (term.facts c) and defs_forall_free (term.defs c)

fn defs_forall_free ds -> r : ds~List (Nat, Def), r~Bool
    match ds
        []             -> True
        (_, d) :: rest -> term.quantifier_free d.body and defs_forall_free rest

lemma defs_forall_free_listed ds n d : ds~List (Nat, Def), n~Nat, d~Def, defs_forall_free ds, contains ds (n, d)
    ensures term.quantifier_free d.body
    proof
        match ds
            []        -> auto
            _ :: rest -> if list.head ds == Some (n, d) then auto else have defs_forall_free_listed rest n d

# Whether `m` is a counterexample to `goal` in `c`. It asks that:
#
# - `goal` is a closed `Bool` term of `c` (`term.fact_ok`), and `c` has no
#   axioms (`term.axioms c == []`);
# - every recursive definition is marked terminating (`Def.terminates`,
#   which only the caller sets: `models --terminating` does, on its user's
#   word); a `define-fun` needs no mark (`unfolds`);
# - no fact, definition or the goal has a `lambda` in it, nor a `forall`
#   inside a formula (`without_forall`: `term.All` has no value);
# - no definition stores into an array whose index sort the normal forms
#   can't store at (`defs_store_normal`), and every fact and the goal can be
#   evaluated in the normal forms (`buildable`: the same test);
# - no definition computes with an array: no subterm of a body, a
#   variable included, has a sort that contains an array sort
#   (`defs_array_free`);
# - each fact holds and the goal fails, in `normal_arrays m`, with each
#   definition run as its own body.
#
# What S6 proves of it (the `Invalid` theorem, in the header): when every
# recursive definition marked terminating does terminate, the
# interpretation `m` describes, with each definition its unique solution,
# satisfies every assertion of `c` and `not goal`. Its arrays are
# `normal_arrays`' normal forms, which satisfy the array laws at every
# point (`arrays_ok_at`: `normal_arrays_ok`; also `check`ed at points in
# `model_checks`), and answer every read, constant array and `map +`
# everywhere and every store at a storable sort (`normal_store_total`). A
# `lambda` is refused because
# `normal_arrays` does not name one's array. A definition's store at an
# `Opaque` index sort is refused because the normal forms have no store
# there: the definition would have no value at some arguments however much
# fuel it had, and the theorem's hypothesis, that every call finishes with
# some fuel, could not hold. A store there in a fact or the goal is refused
# too, though unfolding may give the fact a value: a call passes its
# arguments' results to the body, so a body that never reads an argument
# gives a value whether or not the argument has one. With `f x = 0`,
# `(= (f (store a i 1)) 0)` at such an index sort holds by unfolding, but
# in the meaning `f`'s argument, and so the fact, has no value in the
# normal forms, and the `Invalid` theorem's model would not satisfy it.
export fn refutes c goal m -> r : c~Context, goal~Term, m~Model, r~Bool
    let n = normal_arrays (term.signature c) m
    term.fact_ok c goal and term.axioms c == [] and defs_run c and without_lambda c goal and without_forall c goal
        and defs_store_normal c m and defs_array_free c
        and buildable c m goal and all_buildable c m (term.facts c) and facts_hold_unfolding c n (term.facts c)
        and eval_unfolding c n goal == Ok (Truth False)

# Some of what `refutes` asks, for the modules it is sealed from: the goal
# is a closed `Bool` term, `c` has no axioms, and the goal and every fact
# can be built (`buildable`) and, unfolding in `normal_arrays` of `m`,
# every fact is true and the goal false. It is one direction: these don't
# give `refutes`, which also asks `defs_run`, `without_lambda`, `without_forall`,
# `defs_store_normal` and `defs_array_free`, and this lemma doesn't state
# them.
export lemma refutes_is c goal m : c~Context, goal~Term, m~Model, refutes c goal m
    ensures term.sort_of (term.signature c) [] goal == Ok Bool and term.axioms c == [] and buildable c m goal
        and eval_unfolding c (normal_arrays (term.signature c) m) goal == Ok (Truth False)
        and (forall t : t~Term, contains (term.facts c) t
             implies buildable c m t and eval_unfolding c (normal_arrays (term.signature c) m) t == Ok (Truth True))
    proof
        have goal_bool c goal
        have facts_all c m (normal_arrays (term.signature c) m) (term.facts c)

lemma facts_all c m n ts : c~Context, m~Model, n~Model, ts~List Term, all_buildable c m ts, facts_hold_unfolding c n ts
    ensures forall t : t~Term, contains ts t implies buildable c m t and eval_unfolding c n t == Ok (Truth True)
    proof
        have facts_listed c m n ts t

lemma goal_bool c goal : c~Context, goal~Term, term.fact_ok c goal
    ensures term.sort_of (term.signature c) [] goal == Ok Bool
    proof
        have term.fact_ok_def c goal
        have term.check_term_def (term.signature c) [] goal Bool
        match term.sort_of (term.signature c) [] goal
            Ok s -> auto

lemma facts_listed c m n ts t : c~Context, m~Model, n~Model, ts~List Term, t~Term, all_buildable c m ts,
                                facts_hold_unfolding c n ts, contains ts t
    ensures buildable c m t and eval_unfolding c n t == Ok (Truth True)
    proof
        match ts
            []        -> auto
            u :: rest -> if u == t then auto else have facts_listed c m n rest t

# Whether no definition of `c` stores into an array whose index sort the
# normal forms can't store at: `Opaque` for `m`'s domains (a datatype, an
# uninterpreted sort with an `Unsized` domain or one of more than `LISTED`
# elements, …). The store is looked for in the body, at the sort of the
# array stored into, whether or not a call reaches it. Where that sort
# can't be computed (never, in a term of the context), it is refused.
export fn defs_store_normal c m -> r : c~Context, m~Model, r~Bool
    defs_stores_normal (term.signature c) m.domain (term.defs c)

# Whether no definition of `c` computes with an array: no subterm of its
# body, a variable, a `let`'s binding and a `lambda` included, has a sort
# that contains an array sort (`array_free`). The body is walked whether
# or not a call reaches the subterm. Where a subterm's sort can't be
# computed (never, in a term of the context), the definition is refused.
#
# `terminates` is asked at `completed_base`'s values, and at an array sort
# those are fewer than SMT-LIB's arrays, which are every function from the
# index sort: at an index sort the normal forms can store at, the arrays
# with finitely many stores; at an `Opaque` one, the constant arrays only.
# A definition can end at each of those and have no solution in SMT-LIB.
# With `D` a datatype of `da` and `db`,
#
# ```text
# (define-fun-rec g ((a (Array D Int))) Int
#   (ite (= (select a da) (select a db)) 0 (+ 1 (g a))))
# ```
#
# ends at every constant array, but at `(store ((as const (Array D Int))
# 0) da 1)` its equation says `g b = 1 + g b`. And
#
# ```text
# (define-fun-rec g ((a (Array Int Int)) (i Int)) Int
#   (ite (= (select a i) (select a (+ i 1))) 0
#        (let ((y (g a (+ i 1)))) (+ (* y y) 1))))
# ```
#
# ends at every array with finitely many stores, once `i` is past the
# last, but at the array 0 at even indexes and 1 at odd ones its equation
# says `x_i = x_{i+1}^2 + 1` for every `i >= 0` (`x_i` is `g b i`), and
# no integers `x_1 > x_2 > …`, all at least 1, satisfy that.
#
# No other sort needs refusing: `completed_base` has every integer, every
# finite sequence of its values and every value a datatype's constructors
# build from them, and an uninterpreted sort's elements can be taken to be
# exactly the model's. So a definition passing this computes only with
# values where `completed_base`'s are SMT-LIB's. That is what lets the
# `Invalid` theorem's argument, outside Checkers, bring `terminates` to
# every SMT-LIB value; nothing in Checkers speaks of those.
#
# The rule is by sort alone, as decided: an array at a finite listed index
# sort (`(Array Bool Int)`) is refused too, though there the normal forms
# are every function from the index, so `completed_base` has SMT-LIB's
# arrays. Nothing measured needs it taken.
#
# It implies `defs_store_normal` (a store has an array sort) and the
# definitions' half of `without_lambda` (a `lambda` has one). Both stay in
# `refutes`, for the lemmas that use them (`completed_defines` and those
# before it).
#
# `term.sort_of` is computed afresh at each subterm, so the walk takes time
# quadratic in the depth of a `let` or `ite` chain. `refutes` is on no hot
# path until a solver gives `Invalid` answers; it is revisited then.
#
# A parameter of an array sort is not refused when the body never mentions
# it. A parameter the body mentions is a `Var` subterm, so it is checked.
# One it never mentions can't change what the body evaluates to, at
# `completed`'s values or at any others, so whether a call finishes, and
# what its equation says, don't depend on that argument. (A class
# dictionary in `ckc`'s queries is such a parameter: a datatype with an
# array field, which a body that doesn't call the class's functions never
# mentions.)
export fn defs_array_free c -> r : c~Context, r~Bool
    defs_array_free_in (term.signature c) (term.defs c)

fn defs_array_free_in sig ds -> r : sig~Sig, ds~List (Nat, Def), r~Bool
    match ds
        []             -> True
        (_, d) :: rest -> term_array_free sig (term.binder_env d.params) d.body and defs_array_free_in sig rest

# Whether no subterm of `t`, whose variables have the sorts `senv`, `t`
# included, has a sort that contains an array sort.
fn term_array_free sig senv t -> r : sig~Sig, senv~List Sort, t~Term, r~Bool
    sorted_array_free sig senv t
        and match t
            Var _          -> True
            App _ args     -> all_array_free sig senv args
            Let binds body ->
                binds_array_free sig senv binds
                    and match term.sorts_of sig senv (term.bind_terms binds)
                        Ok ss -> term_array_free sig (list.reverse ss ++ senv) body
                        Err _ -> False
            Lam _ x body   -> term_array_free sig (x :: senv) body
            All _ _ _      -> False

fn sorted_array_free sig senv t -> r : sig~Sig, senv~List Sort, t~Term, r~Bool
    match term.sort_of sig senv t
        Ok s  -> array_free sig s
        Err _ -> False

fn all_array_free sig senv ts -> r : sig~Sig, senv~List Sort, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> term_array_free sig senv t and all_array_free sig senv rest

fn binds_array_free sig senv bs -> r : sig~Sig, senv~List Sort, bs~List (Name, Term), r~Bool
    match bs
        []             -> True
        (_, t) :: rest -> term_array_free sig senv t and binds_array_free sig senv rest

# Whether no value of sort `s` holds an array: `s` is no array sort, and
# contains none through sequence elements and the fields of datatypes
# (their sorts with the datatype's arguments put in).
#
# An uninterpreted sort is array-free whatever its arguments, and so is a
# datatype at an argument no field uses: no value of either holds an array
# (its elements, or its constructors' fields, are all there is to it). A
# `Param`, or a datatype number not declared, can't occur in a sort of the
# context, and is refused.
#
# The walk keeps one list of the sorts it has met, across the whole walk,
# not only the current path: a sort met again is not walked again, so a
# datatype reached by many routes (`T1 = mk T2 T2`, `T2 = mk T3 T3`, …) is
# walked once, not once per route. Each sort taken from the list of sorts
# to visit is one step; past `SORT_STEPS` steps the walk answers `False`, so
# `refutes` is false: always safe. A datatype whose arguments grow as it
# recurses (`N A` with a field `N (Seq A)`) has infinitely many sorts in
# it, and runs out. No definition among the 1440 corpus queries that hold
# reaches the bound.
export fn array_free sig s -> r : sig~Sig, s~Sort, r~Bool
    sorts_array_free sig [s] [] SORT_STEPS

let SORT_STEPS = 1024

# Whether no sort of `todo`, and none reached from them, holds an array,
# with `seen` already walked and `steps` steps left.
fn sorts_array_free sig todo seen steps -> r : sig~Sig, todo~List Sort, seen~List Sort, steps~Nat, r~Bool
    match todo
        []        -> True
        s :: rest ->
            if steps == 0
                False
            else if contains seen s
                sorts_array_free sig rest seen (steps - 1)
            else
                match s
                    Arr _ _     -> False
                    Seq e       -> sorts_array_free sig (e :: rest) (s :: seen) (steps - 1)
                    Data d args ->
                        d < len sig.datatypes
                            and sorts_array_free sig (ctors_field_sorts args sig.datatypes[d].ctors ++ rest) (s :: seen) (steps - 1)
                    Param _     -> False
                    _           -> sorts_array_free sig rest (s :: seen) (steps - 1)

# The sorts of every field of `cs`, with the datatype's arguments `args`
# put in.
fn ctors_field_sorts args cs -> r : args~List Sort, cs~List Ctor, r~List Sort
    match cs
        []        -> []
        c :: rest -> list.map (\f -> term.instantiate args f.sort) c.fields ++ ctors_field_sorts args rest

# Whether `t` can be evaluated in the normal forms for `m`'s domains: it
# has no `lambda` (`lambda_free`), no `forall` inside a formula
# (`term.quantifier_free`, which evaluation never decides), and every store
# in it is into an array of a storable sort. That is `defs_store_normal`'s
# test of a definition's body (`stores_normal`), here at a closed term.
# Other modules test it; they don't prove it, because it is sealed over
# private functions.
export fn buildable c m t -> r : c~Context, m~Model, t~Term, r~Bool
    lambda_free t and term.quantifier_free t and stores_normal (term.signature c) m.domain [] t

# Whether each of `ts` is `buildable`.
fn all_buildable c m ts -> r : c~Context, m~Model, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> buildable c m t and all_buildable c m rest

fn defs_stores_normal sig dom ds -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), ds~List (Nat, Def), r~Bool
    match ds
        []             -> True
        (_, d) :: rest ->
            stores_normal sig dom (term.binder_env d.params) d.body and defs_stores_normal sig dom rest

# Whether no store in `t`, whose variables have the sorts `senv`, is into
# an array whose index sort is `Opaque` for `dom`. False of any `forall`
# inside a formula (`term.All`), whose body it doesn't look into:
# `refutes` refuses one anyway (`without_forall`).
fn stores_normal sig dom senv t -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), senv~List Sort, t~Term, r~Bool
    match t
        Var _          -> True
        App h args     -> store_normal sig dom senv h args and all_stores_normal sig dom senv args
        Let binds body ->
            binds_stores_normal sig dom senv binds
                and match term.sorts_of sig senv (term.bind_terms binds)
                    Ok ss -> stores_normal sig dom (list.reverse ss ++ senv) body
                    Err _ -> False
        Lam _ x body   -> stores_normal sig dom (x :: senv) body
        All _ _ _      -> False

fn store_normal sig dom senv h args -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), senv~List Sort, h~Head,
                                           args~List Term, r~Bool
    match (h, args)
        (Prim Store, a :: _) ->
            match term.sort_of sig senv a
                Ok (Arr ix w) -> storable sig dom (Arr ix w)
                _             -> False
        _                    -> True

# Whether the normal forms can store into an array of sort `s`: `s` isn't
# an array sort, or its index sort isn't `Opaque` for `dom` (a datatype,
# an uninterpreted sort with an `Unsized` domain or one of more than
# `LISTED` elements, …). Other modules test it, they don't prove it: it is
# sealed, over the private `index_kind`.
export fn storable sig dom s -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, r~Bool
    match s
        Arr ix _ -> index_kind sig dom ix != Opaque
        _        -> True

fn all_stores_normal sig dom senv ts -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), senv~List Sort, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> stores_normal sig dom senv t and all_stores_normal sig dom senv rest

fn binds_stores_normal sig dom senv bs -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), senv~List Sort,
                                              bs~List (Name, Term), r~Bool
    match bs
        []             -> True
        (_, t) :: rest -> stores_normal sig dom senv t and binds_stores_normal sig dom senv rest

fn facts_hold_unfolding c m ts -> r : c~Context, m~Model, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> eval_unfolding c m t == Ok (Truth True) and facts_hold_unfolding c m rest

# ── What makes them SMT-LIB's arrays: `arrays_ok` ────────────────────────────
# At an array sort of the context (`array_sort`), a model's arrays are
# SMT-LIB's when, at all values of their arguments:
#
#     arrays_ok:    forall s a b i j x env senv xs body : …, model.arrays_ok_at c m s a b i j x env senv xs body
#     arrays_total: forall s a b i j x env senv xs body : …, model.arrays_total_at c m s a b i j x env senv xs body
#
# a theorem's named `forall` premises (SPEC §9.9), with the arguments'
# types: `s~Sort, a~Nat, b~Nat, i~Value, j~Value, x~Value, env~List Value,
# senv~List Sort, xs~Sort, body~Term`. `arrays_ok_at` is the laws:
# constant arrays, read over write, `map +`, `lambda`, extensionality;
# `arrays_total_at` says the model answers. Nothing in `eval` relies on
# them.
#
# **What a partial model owes.** A law asks nothing at a point where a read
# it needs isn't given (`None`), and nothing of arguments outside their
# sorts: there it is true. So a law is about what the model says, and
# `arrays_total` is the separate promise that it says everything.

# Whether `s` is an array sort of `c`.
export fn array_sort c s -> r : c~Context, s~Sort, r~Bool
    match s
        Arr _ _ -> term.sort_ok (term.signature c) 0 s
        _       -> False

# The laws at one point.
export fn arrays_ok_at c m s a b i j x env senv xs body -> r : c~Context, m~Model, s~Sort, a~Nat, b~Nat, i~Value,
                                                               j~Value, x~Value, env~List Value, senv~List Sort,
                                                               xs~Sort, body~Term, r~Bool
    const_law c m s x i and store_law c m s a j x i and sum_law c m s a b i and lambda_law c m s env senv xs body i
        and ext_law c m s a b

# What the model answers, at one point.
export fn arrays_total_at c m s a b i j x env senv xs body -> r : c~Context, m~Model, s~Sort, a~Nat, b~Nat, i~Value,
                                                                  j~Value, x~Value, env~List Value, senv~List Sort,
                                                                  xs~Sort, body~Term, r~Bool
    gives_select c m s a i and gives_const c m s x and gives_store c m s a j x and gives_sum c m s a b
        and gives_lambda c m s env senv xs body

# The laws at one point, but `lambda`'s.
export fn arrays_ok_but_lambda c m s a b i j x -> r : c~Context, m~Model, s~Sort, a~Nat, b~Nat, i~Value, j~Value,
                                                      x~Value, r~Bool
    const_law c m s x i and store_law c m s a j x i and sum_law c m s a b i and ext_law c m s a b

# What the model answers at one point, but `lambda`s.
export fn arrays_total_but_lambda c m s a b i j x -> r : c~Context, m~Model, s~Sort, a~Nat, b~Nat, i~Value, j~Value,
                                                         x~Value, r~Bool
    gives_select c m s a i and gives_const c m s x and gives_store c m s a j x and gives_sum c m s a b

# The laws and answers at one point are those but `lambda`'s, and
# `lambda`'s.
export lemma arrays_split c m s a b i j x env senv xs body : c~Context, m~Model, s~Sort, a~Nat, b~Nat, i~Value, j~Value,
                                                             x~Value, env~List Value, senv~List Sort, xs~Sort, body~Term
    ensures arrays_ok_at c m s a b i j x env senv xs body
            == (arrays_ok_but_lambda c m s a b i j x and lambda_law c m s env senv xs body i)
        and arrays_total_at c m s a b i j x env senv xs body
            == (arrays_total_but_lambda c m s a b i j x and gives_lambda c m s env senv xs body)

# Whether `k` is an array, `i` an index and `x` a value of array sort `s`
# of `c`.
fn sorted_at c m s k i x -> r : c~Context, m~Model, s~Sort, k~Nat, i~Value, x~Value, r~Bool
    match s
        Arr ix w -> array_sort c s and m.array_in s k and of_sort c m ix i and of_sort c m w x
        _        -> False

# Whether `i` is an index and `x` a value of array sort `s` of `c`.
fn index_and_value c m s i x -> r : c~Context, m~Model, s~Sort, i~Value, x~Value, r~Bool
    match s
        Arr ix w -> array_sort c s and of_sort c m ix i and of_sort c m w x
        _        -> False

# `select` answers at arrays and indices of their sorts, with a value of the
# element sort.
export fn gives_select c m s k i -> r : c~Context, m~Model, s~Sort, k~Nat, i~Value, r~Bool
    match s
        Arr ix w ->
            if array_sort c s and m.array_in s k and of_sort c m ix i
                match m.select s k i
                    Some v -> of_sort c m w v
                    None   -> False
            else
                True
        _        -> True

# The model names the constant array of `v`.
export fn gives_const c m s v -> r : c~Context, m~Model, s~Sort, v~Value, r~Bool
    match s
        Arr _ w -> if array_sort c s and of_sort c m w v then names_one m s (m.const s v) else True
        _       -> True

# The model names the store of `x` at `j` in `k`.
export fn gives_store c m s k j x -> r : c~Context, m~Model, s~Sort, k~Nat, j~Value, x~Value, r~Bool
    if sorted_at c m s k j x then names_one m s (m.store s k j x) else True

# The model names the sum of `a` and `b`, arrays of `Int`s.
export fn gives_sum c m s a b -> r : c~Context, m~Model, s~Sort, a~Nat, b~Nat, r~Bool
    match s
        Arr _ Int -> if array_sort c s and m.array_in s a and m.array_in s b then names_one m s (m.sum s a b) else True
        _         -> True

# Whether a `lambda` over a variable of sort `xs`, with body `body`, is a
# term of array sort `s` of `c` where the variables around it have sorts
# `senv` and values `env`.
fn lambda_sorted c m s env senv xs body -> r : c~Context, m~Model, s~Sort, env~List Value, senv~List Sort, xs~Sort,
                                               body~Term, r~Bool
    array_sort c s and term.sort_of (term.signature c) senv (Lam b"x" xs body) == Ok s
        and values_of_sorts c m (list.reverse senv) (list.reverse env)

# The model names the array of every `lambda` of sort `s`.
export fn gives_lambda c m s env senv xs body -> r : c~Context, m~Model, s~Sort, env~List Value, senv~List Sort, xs~Sort,
                                                     body~Term, r~Bool
    if lambda_sorted c m s env senv xs body then names_one m s (m.lambda s env senv xs body) else True

fn names_one m s got -> r : m~Model, s~Sort, got~Option Nat, r~Bool
    match got
        Some k -> m.array_in s k
        None   -> False

# A constant array is `x` at every index `i`.
export fn const_law c m s x i -> r : c~Context, m~Model, s~Sort, x~Value, i~Value, r~Bool
    if index_and_value c m s i x
        match m.const s x
            Some k ->
                m.array_in s k
                    and match m.select s k i
                        Some y -> y == x
                        None   -> True
            None   -> True
    else
        True

# Read over write: a store of `x` at `j` is `x` at `j`, and elsewhere what
# it was.
export fn store_law c m s k j x i -> r : c~Context, m~Model, s~Sort, k~Nat, j~Value, x~Value, i~Value, r~Bool
    if sorted_at c m s k j x and index_and_value c m s i x
        match m.store s k j x
            Some l -> m.array_in s l and same_where_given (m.select s l i) (if i == j then Some x else m.select s k i)
            None   -> True
    else
        True

# `map +` adds the two arrays at every index `i`.
export fn sum_law c m s a b i -> r : c~Context, m~Model, s~Sort, a~Nat, b~Nat, i~Value, r~Bool
    match s
        Arr _ Int ->
            if sorted_at c m s a i (Integer 0) and m.array_in s b
                match m.sum s a b
                    Some l ->
                        match (m.select s l i, m.select s a i, m.select s b i)
                            (Some (Integer p), Some (Integer q), Some (Integer r)) -> p == q + r
                            _                                                      -> True
                    None   -> True
            else
                True
        _         -> True

# A `lambda` is, at every index `i`, its body with the variable at `i`,
# wherever the body has a value there. A body with a `forall` inside a
# formula (`term.All`) has none where it is reached, so this asks nothing
# of such a `lambda`'s array: the model may name any array for it. No
# context `cert.checks` accepts has one (`term.context_quantifier_free`).
export fn lambda_law c m s env senv xs body i -> r : c~Context, m~Model, s~Sort, env~List Value, senv~List Sort,
                                                     xs~Sort, body~Term, i~Value, r~Bool
    if lambda_sorted c m s env senv xs body and of_sort c m xs i
        match m.lambda s env senv xs body
            Some k ->
                let at = Ok i :: list.map (\v -> Ok v) env
                match (value (level AsGiven c m m.fuel) AsGiven c m at (xs :: senv) body, m.select s k i)
                    (Ok v, Some y) -> y == v
                    _              -> True
            None   -> True
    else
        True

# Extensionality: two different arrays of `s` differ at the index `differ`
# gives. That index is of the index sort whatever `select` says there:
# `differ` always answers, so this asks no read the model may leave out,
# and were it allowed to give something else, no `select` would be asked
# and two arrays that read alike everywhere could be different.
export fn ext_law c m s a b -> r : c~Context, m~Model, s~Sort, a~Nat, b~Nat, r~Bool
    match s
        Arr ix _ ->
            if array_sort c s and a != b and m.array_in s a and m.array_in s b
                let i = m.differ s a b
                of_sort c m ix i
                    and match (m.select s a i, m.select s b i)
                        (Some p, Some q) -> p != q
                        _                -> True
            else
                True
        _        -> True

fn same_where_given p q -> r : p~Option Value, q~Option Value, r~Bool
    match (p, q)
        (Some x, Some y) -> x == y
        _                -> True

# ── The meaning of a connective ──────────────────────────────────────────────
# What the certificate checker (`smt.cert`) relies on: a term's value is
# that of the connective `term.structure` sees in it, through `let`.

# The connective `s` of `t`, as a term (`t` itself for an atom).
fn connective_term t s -> r : t~Term, s~Connective, r~Term
    match s
        Atom          -> t
        ConstOf b     -> App (Boolean b) []
        NotOf a       -> App (Prim Not) [a]
        AndOf ps      -> App (Prim And) ps
        OrOf ps       -> App (Prim Or) ps
        ImpliesOf a b -> App (Prim Implies) [a, b]
        IteOf p a b   -> App (Prim Ite) [p, a, b]
        IffOf a b     -> App (Prim Eq) [a, b]

# Whether `Let binds` evaluates its body here: it binds something, and
# what it binds has sorts.
fn binds_ok c senv binds -> r : c~Context, senv~List Sort, binds~List (Name, Term), r~Bool
    if binds == []
        False
    else
        match term.sorts_of (term.signature c) senv (term.bind_terms binds)
            Ok _  -> True
            Err _ -> False

# The environment the body of `Let binds` is evaluated in, and its sorts.
fn inner_env low mode c m env senv binds -> e : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                senv~List Sort, binds~List (Name, Term), e~List (Result Unknown Value)
    list.reverse (bound low mode c m env senv binds) ++ env

fn inner_sorts c senv binds -> e : c~Context, senv~List Sort, binds~List (Name, Term), e~List Sort
    match term.sorts_of (term.signature c) senv (term.bind_terms binds)
        Ok ss -> list.reverse ss ++ senv
        Err _ -> senv

lemma let_value low mode c m env senv binds t : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                senv~List Sort, binds~List (Name, Term), t~Term
    ensures value low mode c m env senv (Let binds t)
        == (if binds_ok c senv binds then value low mode c m (inner_env low mode c m env senv binds) (inner_sorts c senv binds) t else Err IllSorted)
    proof
        auto

lemma conj_under low mode c m env senv binds ps : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                  senv~List Sort, binds~List (Name, Term), ps~List Term, binds_ok c senv binds
    ensures conj low mode c m env senv (list.map (\p -> Let binds p) ps)
        == conj low mode c m (inner_env low mode c m env senv binds) (inner_sorts c senv binds) ps
    proof
        match ps
            []        -> auto
            p :: rest ->
                have let_value low mode c m env senv binds p
                have conj_under low mode c m env senv binds rest

lemma conj_not_ok low mode c m env senv binds ps : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                   senv~List Sort, binds~List (Name, Term), ps~List Term, ps != [],
                                                   not (binds_ok c senv binds)
    ensures conj low mode c m env senv (list.map (\p -> Let binds p) ps) == Err IllSorted
    proof
        match ps
            p :: rest ->
                have let_value low mode c m env senv binds p
                if rest != []
                    have conj_not_ok low mode c m env senv binds rest
                else
                    auto

lemma disj_under low mode c m env senv binds ps : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                  senv~List Sort, binds~List (Name, Term), ps~List Term, binds_ok c senv binds
    ensures disj low mode c m env senv (list.map (\p -> Let binds p) ps)
        == disj low mode c m (inner_env low mode c m env senv binds) (inner_sorts c senv binds) ps
    proof
        match ps
            []        -> auto
            p :: rest ->
                have let_value low mode c m env senv binds p
                have disj_under low mode c m env senv binds rest

lemma disj_not_ok low mode c m env senv binds ps : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                   senv~List Sort, binds~List (Name, Term), ps~List Term, ps != [],
                                                   not (binds_ok c senv binds)
    ensures disj low mode c m env senv (list.map (\p -> Let binds p) ps) == Err IllSorted
    proof
        match ps
            p :: rest ->
                have let_value low mode c m env senv binds p
                if rest != []
                    have disj_not_ok low mode c m env senv binds rest
                else
                    auto

# A conjunction or disjunction `term.structure` sees has parts.
lemma parts_nonempty t ps : t~Term, ps~List Term
    ensures (term.structure t == AndOf ps or term.structure t == OrOf ps) implies ps != []
    proof
        match t
            Let binds body ->
                match term.structure body
                    AndOf qs -> have parts_nonempty body qs
                    OrOf qs  -> have parts_nonempty body qs
                    _        -> auto
            _              -> auto

lemma structure_value low mode c m env senv t : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                senv~List Sort, t~Term
    ensures value low mode c m env senv t == value low mode c m env senv (connective_term t (term.structure t))
    proof
        match t
            Let binds body ->
                let inner = inner_env low mode c m env senv binds
                let sorts = inner_sorts c senv binds
                have let_value low mode c m env senv binds body
                have structure_value low mode c m inner sorts body
                match term.structure body
                    AndOf ps      ->
                        have parts_nonempty body ps
                        if binds_ok c senv binds
                            have conj_under low mode c m env senv binds ps
                        else
                            have conj_not_ok low mode c m env senv binds ps
                    OrOf ps       ->
                        have parts_nonempty body ps
                        if binds_ok c senv binds
                            have or_value low mode c m inner sorts ps
                            have or_value low mode c m env senv (list.map (\p -> Let binds p) ps)
                            have disj_under low mode c m env senv binds ps
                        else
                            have disj_not_ok low mode c m env senv binds ps
                    NotOf a       -> have let_value low mode c m env senv binds a
                    ImpliesOf a b ->
                        have implies_value low mode c m inner sorts a b
                        have implies_value low mode c m env senv (Let binds a) (Let binds b)
                        have let_value low mode c m env senv binds a
                        have let_value low mode c m env senv binds b
                    IteOf p a b   ->
                        have ite_value low mode c m inner sorts p a b
                        have ite_value low mode c m env senv (Let binds p) (Let binds a) (Let binds b)
                        have let_value low mode c m env senv binds p
                        have let_value low mode c m env senv binds a
                        have let_value low mode c m env senv binds b
                    IffOf a b     ->
                        have eq_value low mode c m inner sorts a b
                        have eq_value low mode c m env senv (Let binds a) (Let binds b)
                        have let_value low mode c m env senv binds a
                        have let_value low mode c m env senv binds b
                        if binds_ok c senv binds then auto else auto
                    _             -> auto
            _              -> auto

# ── What a connective means, for closed terms ────────────────────────────────

# Whether `t` is a closed `Bool` term of `c`.
export transparent fn boolean c t -> r : c~Context, t~Term, r~Bool
    term.sort_of (term.signature c) [] t == Ok Bool

# Whether each of `ts` is (`boolean`).
export transparent fn booleans c ts -> r : c~Context, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> boolean c t and booleans c rest

# ── Every function of the model answers: `total` ─────────────────────────────
# A model is total when it answers every question an interpretation answers:
# what its functions give, and what SMT-LIB leaves unspecified. A question
# is a `Read`, and `gives c m r` says that `m` answers `r` with a value of
# the sort needed. A theorem asks it as a named `forall` premise (SPEC
# §9.9), at every read:
#
#     total: forall r : r~Read, model.gives c m r
#
# A narrower shape asks it only at the reads of a finite set of terms
# (`rs`, a `List Read`):
#
#     total: forall r : r~Read, contains rs r, model.gives c m r
#
# No theorem uses that shape yet. `rs` would depend on the model as well
# as the terms: a `FunAt f vs` carries the values of `f`'s arguments in
# `m`, so for a theorem about every `m` it is a function of `m` and the
# terms, not a list fixed beforehand.
#
# The arrays' reads (`select`, `const`, `store`, `map +`, `lambda`) are not
# here: `arrays_total_at` says the model answers them, with the laws.
#
# Each is what an SMT-LIB structure gives (2.6, §5.3), or for `seq.nth`
# what Z3 gives, and asks nothing of arguments outside their sorts, where
# it is true:
#
# - `FunAt f vs`: the `f`-th function is total on its parameters' sorts,
#   with a value of its result sort (Definition 6);
# - `DivZeroAt n`, `ModZeroAt n`: `div` and `mod` are total on `Int`, and
#   at divisor 0 a function of `n` (the theory `Ints`);
# - `NthOutAt e xs i`: Z3's `seq.nth` is total, outside the sequence a
#   function of `xs` and `i` of sort `e`;
# - `WrongSelAt d k j args v`: a selector is a total function on its
#   datatype (Definition 6), at a value another constructor built
#   constrained only to be of the field's sort (Remark 11, p. 78).

# A question a model answers: see the section's comment.
export enum Read
    FunAt f vs              : f~Nat, vs~List Value
    DivZeroAt n             : n~Int
    ModZeroAt n             : n~Int
    NthOutAt e xs i         : e~Sort, xs~List Value, i~Int
    WrongSelAt d k j args v : d~Nat, k~Nat, j~Nat, args~List Sort, v~Value

# Whether `m` answers `r`, with a value of the sort needed, where its
# arguments are of their sorts in `c`.
export fn gives c m r -> b : c~Context, m~Model, r~Read, b~Bool
    match r
        FunAt f vs              -> gives_fun c m f vs
        DivZeroAt n             -> m.div_zero n != None
        ModZeroAt n             -> m.mod_zero n != None
        NthOutAt e xs i         -> gives_nth_out c m e xs i
        WrongSelAt d k j args v -> gives_wrong_sel c m d k j args v

# The `f`-th function answers at values `vs` of its parameters' sorts.
fn gives_fun c m f vs -> r : c~Context, m~Model, f~Nat, vs~List Value, r~Bool
    let sig = term.signature c
    if f < len sig.funs and values_of_sorts c m sig.funs[f].params vs
        answers_with c m sig.funs[f].result (m.funs f vs)
    else
        True

# `(seq.nth xs i)` for `xs` of elements of sort `e` and `i` outside it.
fn gives_nth_out c m e xs i -> r : c~Context, m~Model, e~Sort, xs~List Value, i~Int, r~Bool
    if term.sort_ok (term.signature c) 0 e and all_of_sort c m e xs and not (0 <= i and i < len xs)
        answers_with c m e (m.nth_out e xs i)
    else
        True

# Selector `j` of constructor `k` of `(d args)` at a value `v` of that
# sort built by another constructor.
fn gives_wrong_sel c m d k j args v -> r : c~Context, m~Model, d~Nat, k~Nat, j~Nat, args~List Sort, v~Value, r~Bool
    let sig = term.signature c
    if term.sort_ok sig 0 (Data d args) and of_sort c m (Data d args) v and not (built_by k v)
        match term.ctor sig d k
            Some kc ->
                match term.element j kc.fields
                    Some fd -> answers_with c m (term.instantiate args fd.sort) (m.wrong_sel d k j args v)
                    None    -> True
            None    -> True
    else
        True

fn built_by k v -> r : k~Nat, v~Value, r~Bool
    match v
        Constructed l _ -> l == k
        _               -> False

fn answers_with c m s got -> r : c~Context, m~Model, s~Sort, got~Option Value, r~Bool
    match got
        Some v -> of_sort c m s v
        None   -> False

# Whether `t` has a value of its sort in `m`.
export fn has_value c m t -> r : c~Context, m~Model, t~Term, r~Bool
    match (term.sort_of (term.signature c) [] t, eval c m t)
        (Ok s, Ok v) -> of_sort c m s v
        _            -> False

# Whether some of `ts` is true in `m`.
export transparent fn holds_one c m ts -> r : c~Context, m~Model, ts~List Term, r~Bool
    match ts
        []        -> False
        t :: rest -> holds c m t or holds_one c m rest

# Whether each of `ts` is false in `m`.
export transparent fn fails_all c m ts -> r : c~Context, m~Model, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> fails c m t and fails_all c m rest

# Whether some of `ts` is false in `m`.
export transparent fn fails_one c m ts -> r : c~Context, m~Model, ts~List Term, r~Bool
    match ts
        []        -> False
        t :: rest -> fails c m t or fails_one c m rest

export lemma holds_all_nil c m : c~Context, m~Model
    ensures holds_all c m []

export lemma holds_all_cons c m t ts : c~Context, m~Model, t~Term, ts~List Term
    ensures holds_all c m (t :: ts) == (holds c m t and holds_all c m ts)

# A term is never both true and false.
export lemma not_both c m t : c~Context, m~Model, t~Term
    ensures not (holds c m t and fails c m t)

# A closed `Bool` term with a value is true or false.
export lemma two_valued c m t : c~Context, m~Model, t~Term, boolean c t, has_value c m t
    ensures holds c m t or fails c m t
    proof
        have holds_is c m t
        match eval c m t
            Ok v  ->
                have of_sort c m Bool v
                match v
                    Truth _ -> auto
                    _       -> auto
            Err _ -> auto

# `ite`'s value: `x` if `r` is true, `y` if false.
fn choose r x y -> v : r~Result Unknown Bool, x~Result Unknown Value, y~Result Unknown Value, v~Result Unknown Value
    match r
        Ok True  -> x
        Ok False -> y
        Err e    -> Err e

# `=`'s value.
fn equal x y -> v : x~Result Unknown Value, y~Result Unknown Value, v~Result Unknown Value
    match (x, y)
        (Ok a, Ok b) -> Ok (Truth (a == b))
        (Err e, _)   -> Err e
        (_, Err e)   -> Err e

# One step of evaluation, for any `low`.
lemma app_value low mode c m env senv h args : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                               senv~List Sort, h~Head, args~List Term
    ensures value low mode c m env senv (App h args) == apply low mode c m env senv (App h args) h args

lemma not_value low mode c m env senv a : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                          senv~List Sort, a~Term
    ensures value low mode c m env senv (App (Prim Not) [a]) == truth (negate (as_bool (value low mode c m env senv a)))
    proof
        have app_value low mode c m env senv (Prim Not) [a]

lemma and_value low mode c m env senv ps : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                           senv~List Sort, ps~List Term
    ensures value low mode c m env senv (App (Prim And) ps) == truth (conj low mode c m env senv ps)
    proof
        have app_value low mode c m env senv (Prim And) ps

lemma or_value low mode c m env senv ps : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                          senv~List Sort, ps~List Term
    ensures value low mode c m env senv (App (Prim Or) ps) == truth (disj low mode c m env senv ps)
    proof
        have app_value low mode c m env senv (Prim Or) ps

lemma implies_value low mode c m env senv a b : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                senv~List Sort, a~Term, b~Term
    ensures value low mode c m env senv (App (Prim Implies) [a, b])
        == (if as_bool (value low mode c m env senv a) == Ok False then Ok (Truth True) else truth (either (negate (as_bool (value low mode c m env senv a))) (as_bool (value low mode c m env senv b))))
    proof
        have app_value low mode c m env senv (Prim Implies) [a, b]

lemma ite_value low mode c m env senv p a b : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                              senv~List Sort, p~Term, a~Term, b~Term
    ensures value low mode c m env senv (App (Prim Ite) [p, a, b])
        == choose (as_bool (value low mode c m env senv p)) (value low mode c m env senv a) (value low mode c m env senv b)
    proof
        have app_value low mode c m env senv (Prim Ite) [p, a, b]

lemma eq_value low mode c m env senv a b : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                           senv~List Sort, a~Term, b~Term
    ensures value low mode c m env senv (App (Prim Eq) [a, b])
        == equal (value low mode c m env senv a) (value low mode c m env senv b)
    proof
        have app_value low mode c m env senv (Prim Eq) [a, b]

lemma conj_cons low mode c m env senv p ps : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                             senv~List Sort, p~Term, ps~List Term
    ensures conj low mode c m env senv (p :: ps)
        == (if as_bool (value low mode c m env senv p) == Ok False then Ok False else both (as_bool (value low mode c m env senv p)) (conj low mode c m env senv ps))

lemma disj_cons low mode c m env senv p ps : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                             senv~List Sort, p~Term, ps~List Term
    ensures disj low mode c m env senv (p :: ps)
        == (if as_bool (value low mode c m env senv p) == Ok True then Ok True else either (as_bool (value low mode c m env senv p)) (disj low mode c m env senv ps))

# Each connective's value, for any `low`: what `structure_value` and one
# step of evaluation give.
lemma const_structure low mode c m env senv t b : low~Lower, mode~Mode, c~Context, m~Model,
                                                  env~List (Result Unknown Value), senv~List Sort, t~Term, b~Bool,
                                                  term.structure t == ConstOf b
    ensures value low mode c m env senv t == Ok (Truth b)
    proof
        have structure_value low mode c m env senv t
        have app_value low mode c m env senv (Boolean b) []

lemma not_structure low mode c m env senv t a : low~Lower, mode~Mode, c~Context, m~Model,
                                                env~List (Result Unknown Value), senv~List Sort, t~Term, a~Term,
                                                term.structure t == NotOf a
    ensures value low mode c m env senv t == truth (negate (as_bool (value low mode c m env senv a)))
    proof
        have structure_value low mode c m env senv t
        have not_value low mode c m env senv a

lemma and_structure low mode c m env senv t ps : low~Lower, mode~Mode, c~Context, m~Model,
                                                 env~List (Result Unknown Value), senv~List Sort, t~Term, ps~List Term,
                                                 term.structure t == AndOf ps
    ensures value low mode c m env senv t == truth (conj low mode c m env senv ps)
    proof
        have structure_value low mode c m env senv t
        have and_value low mode c m env senv ps

lemma or_structure low mode c m env senv t ps : low~Lower, mode~Mode, c~Context, m~Model,
                                                env~List (Result Unknown Value), senv~List Sort, t~Term, ps~List Term,
                                                term.structure t == OrOf ps
    ensures value low mode c m env senv t == truth (disj low mode c m env senv ps)
    proof
        have structure_value low mode c m env senv t
        have or_value low mode c m env senv ps

lemma implies_structure low mode c m env senv t a b : low~Lower, mode~Mode, c~Context, m~Model,
                                                      env~List (Result Unknown Value), senv~List Sort, t~Term, a~Term,
                                                      b~Term, term.structure t == ImpliesOf a b
    ensures value low mode c m env senv t
        == (if as_bool (value low mode c m env senv a) == Ok False then Ok (Truth True) else truth (either (negate (as_bool (value low mode c m env senv a))) (as_bool (value low mode c m env senv b))))
    proof
        have structure_value low mode c m env senv t
        have implies_value low mode c m env senv a b

lemma ite_structure low mode c m env senv t p a b : low~Lower, mode~Mode, c~Context, m~Model,
                                                    env~List (Result Unknown Value), senv~List Sort, t~Term, p~Term, a~Term,
                                                    b~Term, term.structure t == IteOf p a b
    ensures value low mode c m env senv t
        == choose (as_bool (value low mode c m env senv p)) (value low mode c m env senv a) (value low mode c m env senv b)
    proof
        have structure_value low mode c m env senv t
        have ite_value low mode c m env senv p a b

lemma iff_structure low mode c m env senv t a b : low~Lower, mode~Mode, c~Context, m~Model,
                                                  env~List (Result Unknown Value), senv~List Sort, t~Term, a~Term, b~Term,
                                                  term.structure t == IffOf a b
    ensures value low mode c m env senv t == equal (value low mode c m env senv a) (value low mode c m env senv b)
    proof
        have structure_value low mode c m env senv t
        have eq_value low mode c m env senv a b

# Kleene's `and` of a list, one part at a time, for any `low`.
lemma conj_step low mode c m env senv p ps : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                             senv~List Sort, p~Term, ps~List Term
    ensures (conj low mode c m env senv (p :: ps) == Ok True)
            == (value low mode c m env senv p == Ok (Truth True) and conj low mode c m env senv ps == Ok True)
        and (value low mode c m env senv p == Ok (Truth False) implies conj low mode c m env senv (p :: ps) == Ok False)
        and (conj low mode c m env senv ps == Ok False implies conj low mode c m env senv (p :: ps) == Ok False)
    proof
        have conj_cons low mode c m env senv p ps

lemma disj_step low mode c m env senv p ps : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                             senv~List Sort, p~Term, ps~List Term
    ensures (disj low mode c m env senv (p :: ps) == Ok False)
            == (value low mode c m env senv p == Ok (Truth False) and disj low mode c m env senv ps == Ok False)
        and (value low mode c m env senv p == Ok (Truth True) implies disj low mode c m env senv (p :: ps) == Ok True)
        and (disj low mode c m env senv ps == Ok True implies disj low mode c m env senv (p :: ps) == Ok True)
    proof
        have disj_cons low mode c m env senv p ps

lemma conj_nil low mode c m env senv : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                       senv~List Sort
    ensures conj low mode c m env senv [] == Ok True

lemma disj_nil low mode c m env senv : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                       senv~List Sort
    ensures disj low mode c m env senv [] == Ok False

# `eval` of a closed term: its value at the top level, with no variables.
lemma eval_closed c m t : c~Context, m~Model, t~Term, boolean c t
    ensures eval c m t == value (level AsGiven c m m.fuel) AsGiven c m [] [] t

export lemma holds_is c m t : c~Context, m~Model, t~Term
    ensures holds c m t == (eval c m t == Ok (Truth True)) and fails c m t == (eval c m t == Ok (Truth False))

# What `truth`, `negate`, `as_bool`, `either`, `choose` and `equal` give
# at Booleans.
lemma truth_of r : r~Result Unknown Bool
    ensures (truth r == Ok (Truth True)) == (r == Ok True) and (truth r == Ok (Truth False)) == (r == Ok False)

lemma bool_of r : r~Result Unknown Value
    ensures (as_bool r == Ok True) == (r == Ok (Truth True)) and (as_bool r == Ok False) == (r == Ok (Truth False))
        and (negate (as_bool r) == Ok True) == (r == Ok (Truth False))
        and (negate (as_bool r) == Ok False) == (r == Ok (Truth True))

lemma either_of p q : p~Result Unknown Bool, q~Result Unknown Bool
    ensures (p == Ok True implies either p q == Ok True) and (q == Ok True implies either p q == Ok True)
        and (p == Ok False and q == Ok False implies either p q == Ok False)

lemma choose_of r x y : r~Result Unknown Bool, x~Result Unknown Value, y~Result Unknown Value
    ensures (r == Ok True implies choose r x y == x) and (r == Ok False implies choose r x y == y)

lemma equal_of x y : x~Result Unknown Value, y~Result Unknown Value
    ensures (x == Ok (Truth True) and y == Ok (Truth True) implies equal x y == Ok (Truth True))
        and (x == Ok (Truth False) and y == Ok (Truth False) implies equal x y == Ok (Truth True))
        and (x == Ok (Truth True) and y == Ok (Truth False) implies equal x y == Ok (Truth False))
        and (x == Ok (Truth False) and y == Ok (Truth True) implies equal x y == Ok (Truth False))

export lemma const_meaning c m t b : c~Context, m~Model, t~Term, b~Bool, boolean c t, term.structure t == ConstOf b
    ensures eval c m t == Ok (Truth b)
    proof
        have eval_closed c m t
        have const_structure (level AsGiven c m m.fuel) AsGiven c m [] [] t b

export lemma not_meaning c m t a : c~Context, m~Model, t~Term, a~Term, boolean c t, boolean c a, term.structure t == NotOf a
    ensures holds c m t == fails c m a and fails c m t == holds c m a
    proof
        let low = level AsGiven c m m.fuel
        have eval_closed c m t
        have eval_closed c m a
        have holds_is c m t
        have holds_is c m a
        have not_structure low AsGiven c m [] [] t a
        have truth_of (negate (as_bool (value low AsGiven c m [] [] a)))
        have bool_of (value low AsGiven c m [] [] a)

lemma conj_closed c m ps : c~Context, m~Model, ps~List Term, booleans c ps
    ensures (conj (level AsGiven c m m.fuel) AsGiven c m [] [] ps == Ok True) == holds_all c m ps
        and (fails_one c m ps implies conj (level AsGiven c m m.fuel) AsGiven c m [] [] ps == Ok False)
    proof
        let low = level AsGiven c m m.fuel
        match ps
            []        ->
                have conj_nil low AsGiven c m [] []
                have holds_all_nil c m
            p :: rest ->
                have eval_closed c m p
                have holds_is c m p
                have holds_all_cons c m p rest
                have fails_one c m ps == (fails c m p or fails_one c m rest)
                have conj_step low AsGiven c m [] [] p rest
                have conj_closed c m rest

lemma disj_closed c m ps : c~Context, m~Model, ps~List Term, booleans c ps
    ensures (disj (level AsGiven c m m.fuel) AsGiven c m [] [] ps == Ok False) == fails_all c m ps
        and (holds_one c m ps implies disj (level AsGiven c m m.fuel) AsGiven c m [] [] ps == Ok True)
    proof
        let low = level AsGiven c m m.fuel
        match ps
            []        -> have disj_nil low AsGiven c m [] []
            p :: rest ->
                have eval_closed c m p
                have holds_is c m p
                have disj_step low AsGiven c m [] [] p rest
                have disj_closed c m rest

export lemma and_meaning c m t ps : c~Context, m~Model, t~Term, ps~List Term, boolean c t, booleans c ps,
                                    term.structure t == AndOf ps
    ensures holds c m t == holds_all c m ps and (fails_one c m ps implies fails c m t)
    proof
        let low = level AsGiven c m m.fuel
        have eval_closed c m t
        have holds_is c m t
        have and_structure low AsGiven c m [] [] t ps
        have truth_of (conj low AsGiven c m [] [] ps)
        have conj_closed c m ps

export lemma or_meaning c m t ps : c~Context, m~Model, t~Term, ps~List Term, boolean c t, booleans c ps,
                                   term.structure t == OrOf ps
    ensures fails c m t == fails_all c m ps and (holds_one c m ps implies holds c m t)
    proof
        let low = level AsGiven c m m.fuel
        have eval_closed c m t
        have holds_is c m t
        have or_structure low AsGiven c m [] [] t ps
        have truth_of (disj low AsGiven c m [] [] ps)
        have disj_closed c m ps

export lemma implies_meaning c m t a b : c~Context, m~Model, t~Term, a~Term, b~Term, boolean c t, boolean c a, boolean c b,
                                         term.structure t == ImpliesOf a b
    ensures (fails c m a implies holds c m t) and (holds c m b implies holds c m t)
        and (holds c m a and fails c m b implies fails c m t)
    proof
        let low = level AsGiven c m m.fuel
        let va = value low AsGiven c m [] [] a
        let vb = value low AsGiven c m [] [] b
        have eval_closed c m t
        have eval_closed c m a
        have eval_closed c m b
        have holds_is c m t
        have holds_is c m a
        have holds_is c m b
        have implies_structure low AsGiven c m [] [] t a b
        have bool_of va
        have bool_of vb
        have either_of (negate (as_bool va)) (as_bool vb)
        have truth_of (either (negate (as_bool va)) (as_bool vb))

export lemma ite_meaning c m t p a b : c~Context, m~Model, t~Term, p~Term, a~Term, b~Term, boolean c t, boolean c p,
                                       boolean c a, boolean c b, term.structure t == IteOf p a b
    ensures (holds c m p implies eval c m t == eval c m a) and (fails c m p implies eval c m t == eval c m b)
    proof
        let low = level AsGiven c m m.fuel
        let vp = value low AsGiven c m [] [] p
        have eval_closed c m t
        have eval_closed c m p
        have eval_closed c m a
        have eval_closed c m b
        have holds_is c m p
        have ite_structure low AsGiven c m [] [] t p a b
        have bool_of vp
        have choose_of (as_bool vp) (value low AsGiven c m [] [] a) (value low AsGiven c m [] [] b)

export lemma iff_meaning c m t a b : c~Context, m~Model, t~Term, a~Term, b~Term, boolean c t, boolean c a, boolean c b,
                                     term.structure t == IffOf a b
    ensures (holds c m a and holds c m b implies holds c m t) and (fails c m a and fails c m b implies holds c m t)
        and (holds c m a and fails c m b implies fails c m t) and (fails c m a and holds c m b implies fails c m t)
    proof
        let low = level AsGiven c m m.fuel
        have eval_closed c m t
        have eval_closed c m a
        have eval_closed c m b
        have holds_is c m t
        have holds_is c m a
        have holds_is c m b
        have iff_structure low AsGiven c m [] [] t a b
        have equal_of (value low AsGiven c m [] [] a) (value low AsGiven c m [] [] b)

# ── Equality and congruence ──────────────────────────────────────────────────
# What `(= a b)` means at any sort, and that an application's value
# depends only on its arguments' values and sorts. `smt.cert`'s equality
# steps rest on these.

# The value of each of `ts`, in order.
export transparent fn evals c m ts -> rs : c~Context, m~Model, ts~List Term, rs~List (Result Unknown Value)
    match ts
        []        -> []
        t :: rest -> eval c m t :: evals c m rest

# Where `xs`' values are `vs`: the `j`-th of `xs` has the `j`-th of `vs`.
# (With `con_meaning`: a constructor application's arguments are its
# fields, as `smt.cert`'s `SelCon` and `Inject` need.)
export lemma evals_nth c m xs vs j x : c~Context, m~Model, xs~List Term, vs~List Value, j~Nat, x~Term,
                                       evals c m xs == list.map (\v -> Ok v) vs, term.element j xs == Some x
    ensures match term.element j vs
        Some v -> eval c m x == Ok v
        None   -> False
    proof
        match (xs, vs)
            (y :: xr, v :: vr) ->
                have evals c m (y :: xr) == eval c m y :: evals c m xr
                if j == 0
                    have drop 0 xs == xs and drop 0 vs == vs
                    have eval c m y == Ok v
                else
                    have evals_nth c m xr vr (j - 1) x
            _                  -> auto

# What `(= a b)` means: both sides' values compared, else the first side's
# error, else the second's.
export lemma eq_meaning c m a b : c~Context, m~Model, a~Term, b~Term, boolean c (App (Prim Eq) [a, b])
    ensures eval c m (App (Prim Eq) [a, b])
        == match (eval c m a, eval c m b)
            (Ok x, Ok y) -> Ok (Truth (x == y))
            (Err e, _)   -> Err e
            (_, Err e)   -> Err e
    proof
        let sig = term.signature c
        have eval_closed c m (App (Prim Eq) [a, b])
        have eq_value (level AsGiven c m m.fuel) AsGiven c m [] [] a b
        have term.sort_of_app sig [] (Prim Eq) [a, b]
        have term.sorts_of_cons sig [] a [b]
        have term.sorts_of_cons sig [] b []
        have eval_is c m a
        have eval_is c m b
        match (term.sort_of sig [] a, term.sort_of sig [] b)
            (Ok _, Ok _) ->
                have closed c a and closed c b
                match (eval c m a, eval c m b)
                    (Ok x, Ok y)  -> have equal (Ok x) (Ok y) == Ok (Truth (x == y))
                    (Err _, _)    -> auto
                    (Ok x, Err e) -> have equal (Ok x) (Err e) == Err e
            _            -> auto

# The result of `op` at `x` and `y`, if `op` is `+`, `-`, `*`, `<`, `<=`,
# `>` or `>=`.
export transparent fn int_op op x y -> r : op~Op, x~Int, y~Int, r~Option Value
    match op
        Add -> Some (Integer (x + y))
        Sub -> Some (Integer (x - y))
        Mul -> Some (Integer (x * y))
        Lt  -> Some (Truth (x < y))
        Le  -> Some (Truth (x <= y))
        Gt  -> Some (Truth (x > y))
        Ge  -> Some (Truth (x >= y))
        _   -> None

# Where one of those operations applied to `a` and `b` has a value, `a` and
# `b` are integers and the value is the operation's result.
export lemma int_meaning c m op a b v : c~Context, m~Model, op~Op, a~Term, b~Term, v~Value, int_op op 0 0 != None,
                                        eval c m (App (Prim op) [a, b]) == Ok v
    ensures match (eval c m a, eval c m b)
        (Ok (Integer x), Ok (Integer y)) -> int_op op x y == Some v
        _                                -> False
    proof
        let sig = term.signature c
        have eval_is c m (App (Prim op) [a, b])
        have term.sort_of_app sig [] (Prim op) [a, b]
        have term.sorts_of_cons sig [] a [b]
        have term.sorts_of_cons sig [] b []
        have eval_is c m a
        have eval_is c m b
        match (term.sort_of sig [] a, term.sort_of sig [] b)
            (Ok _, Ok _) ->
                have closed c a and closed c b
                have int2_value (level AsGiven c m m.fuel) AsGiven c m [] [] op a b v
            _            -> auto

# The same at one level of evaluation.
lemma int2_value low mode c m env senv op a b v : low~Lower, mode~Mode, c~Context, m~Model,
                                                  env~List (Result Unknown Value), senv~List Sort, op~Op, a~Term, b~Term,
                                                  v~Value, int_op op 0 0 != None,
                                                  value low mode c m env senv (App (Prim op) [a, b]) == Ok v
    ensures match (value low mode c m env senv a, value low mode c m env senv b)
        (Ok (Integer x), Ok (Integer y)) -> int_op op x y == Some v
        _                                -> False
    proof
        have app_value low mode c m env senv (Prim op) [a, b]
        match op
            Add -> auto
            Sub -> auto
            Mul -> auto
            Lt  -> auto
            Le  -> auto
            Gt  -> auto
            Ge  -> auto
            _   -> auto

# The sum of the values of `ts` in `m`, if each is an integer.
export transparent fn eval_sum c m ts -> r : c~Context, m~Model, ts~List Term, r~Option Int
    match ts
        []        -> Some 0
        t :: rest ->
            match (eval c m t, eval_sum c m rest)
                (Ok (Integer x), Some y) -> Some (x + y)
                _                        -> None

# Where `+` of more than two arguments has a value, each argument is an
# integer and the value is their sum.
export lemma adds_meaning c m ts v : c~Context, m~Model, ts~List Term, v~Value, len ts >= 3,
                                     eval c m (App (Prim Add) ts) == Ok v
    ensures match v
        Integer s -> eval_sum c m ts == Some s
        _         -> False
    proof
        let sig = term.signature c
        let low = level AsGiven c m m.fuel
        have eval_is c m (App (Prim Add) ts)
        have term.sort_of_app sig [] (Prim Add) ts
        have app_value low AsGiven c m [] [] (Prim Add) ts
        match term.sorts_of sig [] ts
            Ok _  -> have adds_closed c m ts v
            Err _ -> auto

# Whether each of `ts` has a sort with no variable bound: the list form of
# `closed`. `adds_closed`'s induction needs it as one premise that it can
# pass to the rest of the list (`term.sorts_of_cons` splits it into the
# first's `closed` and the rest's), which `closed` of each term, a premise
# per term, doesn't give.
fn sorts_closed c ts -> r : c~Context, ts~List Term, r~Bool
    match term.sorts_of (term.signature c) [] ts
        Ok _  -> True
        Err _ -> False

# `adds`, at `eval`'s level, of terms each with a sort: the sum of their
# values.
lemma adds_closed c m ts v : c~Context, m~Model, ts~List Term, v~Value, sorts_closed c ts,
                             adds (level AsGiven c m m.fuel) AsGiven c m [] [] ts == Ok v
    ensures match v
        Integer s -> eval_sum c m ts == Some s
        _         -> False
    proof
        match ts
            []        -> auto
            t :: rest ->
                have term.sorts_of_cons (term.signature c) [] t rest
                have eval_is c m t
                match adds (level AsGiven c m m.fuel) AsGiven c m [] [] rest
                    Ok w  -> have adds_closed c m rest w
                    Err _ -> auto

# Where unary `-` applied to `a` has a value, `a` is an integer and the
# value is its negation.
export lemma neg_meaning c m a v : c~Context, m~Model, a~Term, v~Value, eval c m (App (Prim Neg) [a]) == Ok v
    ensures match eval c m a
        Ok (Integer x) -> v == Integer (0 - x)
        _              -> False
    proof
        let sig = term.signature c
        have eval_is c m (App (Prim Neg) [a])
        have term.sort_of_app sig [] (Prim Neg) [a]
        have term.sorts_of_cons sig [] a []
        have eval_is c m a
        match term.sort_of sig [] a
            Ok _  ->
                have closed c a
                have neg_value (level AsGiven c m m.fuel) AsGiven c m [] [] a v
            Err _ -> auto

lemma neg_value low mode c m env senv a v : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                            senv~List Sort, a~Term, v~Value,
                                            value low mode c m env senv (App (Prim Neg) [a]) == Ok v
    ensures match value low mode c m env senv a
        Ok (Integer x) -> v == Integer (0 - x)
        _              -> False
    proof
        have app_value low mode c m env senv (Prim Neg) [a]
        match value low mode c m env senv a
            Ok (Integer _) -> auto
            Ok _           -> auto
            Err _          -> auto

# A numeral's value, where it has one, is its number.
export lemma num_meaning c m n v : c~Context, m~Model, n~Nat, v~Value, eval c m (App (Num n) []) == Ok v
    ensures v == Integer n
    proof
        have eval_is c m (App (Num n) [])
        have num_value (level AsGiven c m m.fuel) AsGiven c m [] [] n

lemma num_value low mode c m env senv n : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                          senv~List Sort, n~Nat
    ensures value low mode c m env senv (App (Num n) []) == Ok (Integer n)
    proof
        have app_value low mode c m env senv (Num n) []

# ── Sequence lengths ─────────────────────────────────────────────────────────
# What `smt.cert`'s length steps (`LenNonneg`, `LenUnit`, `LenConcat`)
# rely on: each step's one atom is true wherever it has a value. A
# sequence is a `Sequence` of values, and `seq.len` its `len`, so
# these hold in every model, and `checks_sound` needs no premise for them.

# `(seq.len s)`.
export transparent fn len_of s -> t : s~Term, t~Term
    App (Prim SeqLen) [s]

# The lengths of `xs` added, right-nested:
# `(+ (seq.len x_0) (+ … (seq.len x_{n-1})))`; `(seq.len x)` for one term,
# and `0` for none. `LenConcat`'s clause has at least two: `seq.++` of fewer
# has no sort, so `smt.cert`'s `run` refuses the step (`model.booleans`),
# and the cases of one term and of none are never in an accepted clause
# (`cert_checks` shows it).
export transparent fn lengths xs -> t : xs~List Term, t~Term
    match xs
        []        -> App (Num 0) []
        [x]       -> len_of x
        x :: rest -> App (Prim Add) [len_of x, lengths rest]

# A sequence's length is never negative, wherever the atom has a value.
export lemma len_nonneg c m s : c~Context, m~Model, s~Term, has_value c m (App (Prim Ge) [len_of s, App (Num 0) []])
    ensures holds c m (App (Prim Ge) [len_of s, App (Num 0) []])
    proof
        let t = App (Prim Ge) [len_of s, App (Num 0) []]
        have eval_is c m t
        have nonneg_value (level AsGiven c m m.fuel) AsGiven c m [] [] s

# A unit sequence has length 1, wherever the atom has a value.
export lemma len_unit c m x : c~Context, m~Model, x~Term,
                              has_value c m (App (Prim Eq) [len_of (App (Prim SeqUnit) [x]), App (Num 1) []])
    ensures holds c m (App (Prim Eq) [len_of (App (Prim SeqUnit) [x]), App (Num 1) []])
    proof
        let t = App (Prim Eq) [len_of (App (Prim SeqUnit) [x]), App (Num 1) []]
        have eval_is c m t
        have unit_value (level AsGiven c m m.fuel) AsGiven c m [] [] x

# A concatenation's length is the sum of its parts', wherever the atom has
# a value.
export lemma len_concat c m xs : c~Context, m~Model, xs~List Term,
                                 has_value c m (App (Prim Eq) [len_of (App (Prim SeqConcat) xs), lengths xs])
    ensures holds c m (App (Prim Eq) [len_of (App (Prim SeqConcat) xs), lengths xs])
    proof
        let t = App (Prim Eq) [len_of (App (Prim SeqConcat) xs), lengths xs]
        have eval_is c m t
        have concat_value (level AsGiven c m m.fuel) AsGiven c m [] [] xs

# `(seq.len s)` is the length of `s`'s items.
lemma len_value low mode c m env senv s : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                          senv~List Sort, s~Term
    ensures value low mode c m env senv (len_of s)
        == match items (value low mode c m env senv s)
            Ok xs -> Ok (Integer (len xs))
            Err e -> Err e
    proof
        have app_value low mode c m env senv (Prim SeqLen) [s]

lemma nonneg_value low mode c m env senv s : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                             senv~List Sort, s~Term
    ensures match value low mode c m env senv (App (Prim Ge) [len_of s, App (Num 0) []])
        Ok v  -> v == Truth True
        Err _ -> True
    proof
        have app_value low mode c m env senv (Prim Ge) [len_of s, App (Num 0) []]
        have len_value low mode c m env senv s
        have num_value low mode c m env senv 0

lemma unit_value low mode c m env senv x : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                           senv~List Sort, x~Term
    ensures match value low mode c m env senv (App (Prim Eq) [len_of (App (Prim SeqUnit) [x]), App (Num 1) []])
        Ok v  -> v == Truth True
        Err _ -> True
    proof
        have app_value low mode c m env senv (Prim SeqUnit) [x]
        have len_value low mode c m env senv (App (Prim SeqUnit) [x])
        have num_value low mode c m env senv 1
        have app_value low mode c m env senv (Prim Eq) [len_of (App (Prim SeqUnit) [x]), App (Num 1) []]

lemma concat_value low mode c m env senv xs : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                              senv~List Sort, xs~List Term
    ensures match value low mode c m env senv (App (Prim Eq) [len_of (App (Prim SeqConcat) xs), lengths xs])
        Ok v  -> v == Truth True
        Err _ -> True
    proof
        have app_value low mode c m env senv (Prim SeqConcat) xs
        have len_value low mode c m env senv (App (Prim SeqConcat) xs)
        have lengths_value low mode c m env senv xs
        have app_value low mode c m env senv (Prim Eq) [len_of (App (Prim SeqConcat) xs), lengths xs]

# Where the parts' items are all known, `lengths` is the length of their
# concatenation.
lemma lengths_value low mode c m env senv xs : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                               senv~List Sort, xs~List Term
    ensures match concat_all (values low mode c m env senv xs)
        Ok ys -> value low mode c m env senv (lengths xs) == Ok (Integer (len ys))
        Err _ -> True
    proof
        match xs
            []        -> have num_value low mode c m env senv 0
            x :: rest ->
                have len_value low mode c m env senv x
                match items (value low mode c m env senv x)
                    Ok zs ->
                        match rest
                            []     -> have list.append_nil zs
                            _ :: _ ->
                                have lengths_value low mode c m env senv rest
                                have app_value low mode c m env senv (Prim Add) [len_of x, lengths rest]
                                match concat_all (values low mode c m env senv rest)
                                    Ok ws -> have list.len_append zs ws
                                    Err _ -> auto
                    Err _ -> auto

# ── Elements of sequences ───────────────────────────────────────────────────
# What `smt.cert`'s element steps (`NthUnit`, `NthLeft`) rely on: where its
# index is inside the sequence, `(seq.nth s i)` is `s`'s element there
# (`prim`), so a unit's element 0 is its argument, and a concatenation's
# element at an index inside its first part is that part's. Outside, the
# model says (`nth_out`), and nothing here is claimed: `NthLeft`'s clause
# has the bounds as literals of its own.

# `(seq.nth s i)`.
export transparent fn nth_of s i -> t : s~Term, i~Term, t~Term
    App (Prim SeqNth) [s, i]

# `NthUnit`'s atom: `(= (seq.nth (seq.unit x) 0) x)`.
export transparent fn nth_unit_atom x -> t : x~Term, t~Term
    App (Prim Eq) [nth_of (App (Prim SeqUnit) [x]) (App (Num 0) []), x]

# `NthLeft`'s atoms, `x` the first of `xs`: `(<= 0 i)`, `(< i (seq.len x))`
# and `(= (seq.nth (seq.++ xs) i) (seq.nth x i))`.
export transparent fn nth_from_atom i -> t : i~Term, t~Term
    App (Prim Le) [App (Num 0) [], i]

export transparent fn nth_below_atom x i -> t : x~Term, i~Term, t~Term
    App (Prim Lt) [i, len_of x]

export transparent fn nth_left_atom xs x i -> t : xs~List Term, x~Term, i~Term, t~Term
    App (Prim Eq) [nth_of (App (Prim SeqConcat) xs) i, nth_of x i]

# A unit's element 0 is its argument, wherever the atom has a value.
export lemma nth_unit c m x : c~Context, m~Model, x~Term, has_value c m (nth_unit_atom x)
    ensures holds c m (nth_unit_atom x)
    proof
        have eval_is c m (nth_unit_atom x)
        have nth_unit_value (level AsGiven c m m.fuel) AsGiven c m [] [] x

lemma nth_unit_value low mode c m env senv x : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                               senv~List Sort, x~Term
    ensures match value low mode c m env senv (nth_unit_atom x)
        Ok v  -> v == Truth True
        Err _ -> True
    proof
        let u = App (Prim SeqUnit) [x]
        have app_value low mode c m env senv (Prim SeqUnit) [x]
        have num_value low mode c m env senv 0
        have app_value low mode c m env senv (Prim SeqNth) [u, App (Num 0) []]
        have app_value low mode c m env senv (Prim Eq) [nth_of u (App (Num 0) []), x]

# A concatenation's element at an index inside its first part is that
# part's, wherever the three atoms have values and the bounds hold.
export lemma nth_left c m xs x i : c~Context, m~Model, xs~List Term, x~Term, i~Term, list.head xs == Some x,
                                   holds c m (nth_from_atom i), holds c m (nth_below_atom x i),
                                   has_value c m (nth_left_atom xs x i)
    ensures holds c m (nth_left_atom xs x i)
    proof
        let low = level AsGiven c m m.fuel
        let t = nth_left_atom xs x i
        have eval_is c m (nth_from_atom i)
        have eval_is c m (nth_below_atom x i)
        have eval_is c m t
        have nth_left_value low AsGiven c m [] [] xs x i
        match value low AsGiven c m [] [] t
            Ok v  -> have eval c m t == Ok v
            Err _ -> auto

lemma nth_left_value low mode c m env senv xs x i : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                    senv~List Sort, xs~List Term, x~Term, i~Term, list.head xs == Some x
    ensures match (value low mode c m env senv (nth_from_atom i), value low mode c m env senv (nth_below_atom x i),
                   value low mode c m env senv (nth_left_atom xs x i))
        (Ok (Truth True), Ok (Truth True), Ok v) -> v == Truth True
        _                                        -> True
    proof
        match xs
            y :: rest ->
                match (items (value low mode c m env senv y), concat_all (values low mode c m env senv rest),
                       as_int (value low mode c m env senv i))
                    (Ok ys, Ok zs, Ok n) ->
                        have bounds_value low mode c m env senv x i
                        if 0 <= n and n < len ys
                            have concat_items low mode c m env senv y rest ys zs
                            have list.drop_append_within n ys zs
                            have nth_in low mode c m env senv (App (Prim SeqConcat) xs) i (ys ++ zs) n
                            have nth_in low mode c m env senv x i ys n
                            have app_value low mode c m env senv (Prim Eq) [nth_of (App (Prim SeqConcat) xs) i, nth_of x i]
                        else
                            auto
                    _                    ->
                        have bounds_value low mode c m env senv x i
                        have nth_left_failed low mode c m env senv y rest i
            []        -> auto

# Where `(<= 0 i)` and `(< i (seq.len x))` are true, `i` and `x` have
# values, the index inside `x`'s items.
lemma bounds_value low mode c m env senv x i : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                               senv~List Sort, x~Term, i~Term
    ensures match (value low mode c m env senv (nth_from_atom i), value low mode c m env senv (nth_below_atom x i))
        (Ok (Truth True), Ok (Truth True)) ->
            match (as_int (value low mode c m env senv i), items (value low mode c m env senv x))
                (Ok n, Ok ys) -> 0 <= n and n < len ys
                _             -> False
        _                                  -> True
    proof
        have num_value low mode c m env senv 0
        have app_value low mode c m env senv (Prim Le) [App (Num 0) [], i]
        have app_value low mode c m env senv (Prim Lt) [i, len_of x]
        have len_value low mode c m env senv x

# Where the first part or the rest has no items, or the index no integer,
# the equality has no value or the bounds aren't both true.
lemma nth_left_failed low mode c m env senv y rest i : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                       senv~List Sort, y~Term, rest~List Term, i~Term
    ensures match (items (value low mode c m env senv y), concat_all (values low mode c m env senv rest),
                   as_int (value low mode c m env senv i))
        (Ok _, Ok _, Ok _) -> True
        _                  ->
            match value low mode c m env senv (nth_left_atom (y :: rest) y i)
                Ok _  -> match (value low mode c m env senv (nth_from_atom i), value low mode c m env senv (nth_below_atom y i))
                    (Ok (Truth True), Ok (Truth True)) -> False
                    _                                  -> True
                Err _ -> True
    proof
        have bounds_value low mode c m env senv y i
        have app_value low mode c m env senv (Prim SeqConcat) (y :: rest)
        have app_value low mode c m env senv (Prim SeqNth) [App (Prim SeqConcat) (y :: rest), i]
        have app_value low mode c m env senv (Prim Eq) [nth_of (App (Prim SeqConcat) (y :: rest)) i, nth_of y i]

# A concatenation's items are its first part's, then the rest's.
lemma concat_items low mode c m env senv y rest ys zs : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                        senv~List Sort, y~Term, rest~List Term, ys~List Value, zs~List Value,
                                                        items (value low mode c m env senv y) == Ok ys,
                                                        concat_all (values low mode c m env senv rest) == Ok zs
    ensures items (value low mode c m env senv (App (Prim SeqConcat) (y :: rest))) == Ok (ys ++ zs)
    proof
        have app_value low mode c m env senv (Prim SeqConcat) (y :: rest)

# Inside its items, `(seq.nth s i)` is the element there.
lemma nth_in low mode c m env senv s i ys n : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                              senv~List Sort, s~Term, i~Term, ys~List Value, n~Int,
                                              items (value low mode c m env senv s) == Ok ys,
                                              as_int (value low mode c m env senv i) == Ok n, 0 <= n, n < len ys
    ensures match term.element n ys
        Some v -> value low mode c m env senv (nth_of s i) == Ok v
        None   -> False
    proof
        have list.head_drop n ys
        have app_value low mode c m env senv (Prim SeqNth) [s, i]

# ── Division by a numeral ────────────────────────────────────────────────────
# What `smt.cert`'s division steps (`DivMod`, `ModNonneg`, `ModBelow`)
# rely on: each step's one atom is true wherever it has a value. By a
# nonzero `k`, `div` and `mod` are Checkers' `/` and `%` (`prim`), which
# are Euclidean, so these hold in every model; the model's `div_zero` and
# `mod_zero` never enter, and `checks_sound` needs no premise for them.

# The integer `k` as a numeral: `k`, or `(- n)` where `k` is `-n`.
export transparent fn numeral k -> t : k~Int, t~Term
    if k >= 0 then App (Num k) [] else App (Prim Neg) [App (Num (0 - k)) []]

# `(div x k)` and `(mod x k)`, `k` a numeral.
export transparent fn div_of x k -> t : x~Term, k~Int, t~Term
    App (Prim Div) [x, numeral k]

export transparent fn mod_of x k -> t : x~Term, k~Int, t~Term
    App (Prim Mod) [x, numeral k]

# `(= x (+ (* k (div x k)) (mod x k)))`.
export transparent fn div_mod_atom x k -> t : x~Term, k~Int, t~Term
    App (Prim Eq) [x, App (Prim Add) [App (Prim Mul) [numeral k, div_of x k], mod_of x k]]

# `(>= (mod x k) 0)`.
export transparent fn mod_nonneg_atom x k -> t : x~Term, k~Int, t~Term
    App (Prim Ge) [mod_of x k, App (Num 0) []]

# `(<= (mod x k) n)`, `n` the numeral `|k| - 1`.
export transparent fn mod_below_atom x k -> t : x~Term, k~Int, k != 0, t~Term
    App (Prim Le) [mod_of x k, App (Num (if k > 0 then k - 1 else 0 - k - 1)) []]

# `x` is `k` times its quotient by `k` plus its remainder, wherever the
# atom has a value.
export lemma div_mod c m x k : c~Context, m~Model, x~Term, k~Int, k != 0, has_value c m (div_mod_atom x k)
    ensures holds c m (div_mod_atom x k)
    proof
        have eval_is c m (div_mod_atom x k)
        have div_mod_value (level AsGiven c m m.fuel) AsGiven c m [] [] x k

# A remainder by a nonzero `k` is never negative, wherever the atom has a
# value.
export lemma mod_nonneg c m x k : c~Context, m~Model, x~Term, k~Int, k != 0, has_value c m (mod_nonneg_atom x k)
    ensures holds c m (mod_nonneg_atom x k)
    proof
        have eval_is c m (mod_nonneg_atom x k)
        have mod_nonneg_value (level AsGiven c m m.fuel) AsGiven c m [] [] x k

# A remainder by a nonzero `k` is at most `|k| - 1`, wherever the atom has
# a value.
export lemma mod_below c m x k : c~Context, m~Model, x~Term, k~Int, k != 0, has_value c m (mod_below_atom x k)
    ensures holds c m (mod_below_atom x k)
    proof
        have eval_is c m (mod_below_atom x k)
        have mod_below_value (level AsGiven c m m.fuel) AsGiven c m [] [] x k

lemma numeral_value low mode c m env senv k : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                              senv~List Sort, k~Int
    ensures value low mode c m env senv (numeral k) == Ok (Integer k)
    proof
        if k >= 0
            have num_value low mode c m env senv k
        else
            have num_value low mode c m env senv (0 - k)
            have app_value low mode c m env senv (Prim Neg) [App (Num (0 - k)) []]

# The values of `(div x k)` and `(mod x k)`, where `x` has an integer one.
lemma quotient_value low mode c m env senv x k : low~Lower, mode~Mode, c~Context, m~Model,
                                                 env~List (Result Unknown Value), senv~List Sort, x~Term, k~Int, k != 0
    ensures match value low mode c m env senv x
        Ok (Integer n) -> value low mode c m env senv (div_of x k) == Ok (Integer (n / k))
                          and value low mode c m env senv (mod_of x k) == Ok (Integer (n % k))
        _              -> True
    proof
        have numeral_value low mode c m env senv k
        have app_value low mode c m env senv (Prim Div) [x, numeral k]
        have app_value low mode c m env senv (Prim Mod) [x, numeral k]

lemma div_mod_value low mode c m env senv x k : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                senv~List Sort, x~Term, k~Int, k != 0
    ensures match value low mode c m env senv (div_mod_atom x k)
        Ok v  -> v == Truth True
        Err _ -> True
    proof
        have numeral_value low mode c m env senv k
        have quotient_value low mode c m env senv x k
        have app_value low mode c m env senv (Prim Mul) [numeral k, div_of x k]
        have app_value low mode c m env senv (Prim Add) [App (Prim Mul) [numeral k, div_of x k], mod_of x k]
        have app_value low mode c m env senv (Prim Eq) [x, App (Prim Add) [App (Prim Mul) [numeral k, div_of x k], mod_of x k]]
        match value low mode c m env senv x
            Ok (Integer n) ->
                let q = App (Prim Mul) [numeral k, div_of x k]
                let sum = App (Prim Add) [q, mod_of x k]
                have value low mode c m env senv (div_of x k) == Ok (Integer (n / k))
                have value low mode c m env senv (mod_of x k) == Ok (Integer (n % k))
                have value low mode c m env senv q == Ok (Integer (k * (n / k)))
                have value low mode c m env senv sum == Ok (Integer (k * (n / k) + n % k))
                have euclid n k
                # The equation's value, stated: without it Z3 runs out of work.
                have value low mode c m env senv (App (Prim Eq) [x, sum]) == Ok (Truth True)
            _              -> auto

# Checkers' `/` and `%` are Euclidean: by a nonzero `k`, `n` is `k` times
# its quotient plus its remainder.
lemma euclid n k : n~Int, k~Int, k != 0
    ensures n == k * (n / k) + n % k

lemma mod_nonneg_value low mode c m env senv x k : low~Lower, mode~Mode, c~Context, m~Model,
                                                   env~List (Result Unknown Value), senv~List Sort, x~Term, k~Int, k != 0
    ensures match value low mode c m env senv (mod_nonneg_atom x k)
        Ok v  -> v == Truth True
        Err _ -> True
    proof
        have quotient_value low mode c m env senv x k
        have num_value low mode c m env senv 0
        have app_value low mode c m env senv (Prim Ge) [mod_of x k, App (Num 0) []]

lemma mod_below_value low mode c m env senv x k : low~Lower, mode~Mode, c~Context, m~Model,
                                                  env~List (Result Unknown Value), senv~List Sort, x~Term, k~Int, k != 0
    ensures match value low mode c m env senv (mod_below_atom x k)
        Ok v  -> v == Truth True
        Err _ -> True
    proof
        let n = if k > 0 then k - 1 else 0 - k - 1
        have quotient_value low mode c m env senv x k
        have num_value low mode c m env senv n
        have app_value low mode c m env senv (Prim Le) [mod_of x k, App (Num n) []]

# ── Division by a term ───────────────────────────────────────────────────────
# What `smt.cert`'s steps for a remainder by any term (`ModNonnegBy`,
# `ModBelowPos`, `ModBelowNeg`) rely on: where `k`'s value isn't 0, a
# remainder by `k` is Checkers' `%` (`prim`), which is Euclidean. Each
# step's clause has an atom true wherever `k` could be 0, so the model's
# `mod_zero` never enters.

# `(mod x k)`, `k` any term.
export transparent fn mod_by x k -> t : x~Term, k~Term, t~Term
    App (Prim Mod) [x, k]

# `(>= (mod x k) 0)`.
export transparent fn mod_by_nonneg_atom x k -> t : x~Term, k~Term, t~Term
    App (Prim Ge) [mod_by x k, App (Num 0) []]

# `(< (mod x k) k)`.
export transparent fn mod_by_below_pos_atom x k -> t : x~Term, k~Term, t~Term
    App (Prim Lt) [mod_by x k, k]

# `(< (mod x k) (- k))`.
export transparent fn mod_by_below_neg_atom x k -> t : x~Term, k~Term, t~Term
    App (Prim Lt) [mod_by x k, App (Prim Neg) [k]]

# Where `(mod x k)` has a value and `k`'s isn't 0, `x` and `k` are integers
# and the value is `x % k`.
lemma mod_by_meaning c m x k r : c~Context, m~Model, x~Term, k~Term, r~Value, eval c m (mod_by x k) == Ok r
    ensures match (eval c m x, eval c m k)
        (Ok (Integer n), Ok (Integer d)) -> d == 0 or r == Integer (n % d)
        _                                -> False
    proof
        let sig = term.signature c
        have eval_is c m (mod_by x k)
        have term.sort_of_app sig [] (Prim Mod) [x, k]
        have term.sorts_of_cons sig [] x [k]
        have term.sorts_of_cons sig [] k []
        have eval_is c m x
        have eval_is c m k
        match (term.sort_of sig [] x, term.sort_of sig [] k)
            (Ok _, Ok _) ->
                have closed c x and closed c k
                have mod_by_value (level AsGiven c m m.fuel) AsGiven c m [] [] x k r
            _            -> auto

lemma mod_by_value low mode c m env senv x k r : low~Lower, mode~Mode, c~Context, m~Model,
                                                 env~List (Result Unknown Value), senv~List Sort, x~Term, k~Term,
                                                 r~Value, value low mode c m env senv (mod_by x k) == Ok r
    ensures match (value low mode c m env senv x, value low mode c m env senv k)
        (Ok (Integer n), Ok (Integer d)) -> d == 0 or r == Integer (n % d)
        _                                -> False
    proof
        have app_value low mode c m env senv (Prim Mod) [x, k]
        match (value low mode c m env senv x, value low mode c m env senv k)
            (Ok (Integer _), Ok (Integer _)) -> auto
            _                                -> auto

# A remainder by `k` is at least 0 where `k` isn't 0.
export lemma mod_by_nonneg c m x k : c~Context, m~Model, x~Term, k~Term, has_value c m (mod_by_nonneg_atom x k),
                                     boolean c (App (Prim Eq) [k, App (Num 0) []]),
                                     has_value c m (App (Prim Eq) [k, App (Num 0) []]),
                                     not (holds c m (App (Prim Eq) [k, App (Num 0) []]))
    ensures holds c m (mod_by_nonneg_atom x k)
    proof
        let z = App (Num 0) []
        have has_value_def c m (mod_by_nonneg_atom x k)
        have has_value_def c m (App (Prim Eq) [k, z])
        let Ok v = eval c m (mod_by_nonneg_atom x k)
        have int_meaning c m Ge (mod_by x k) z v
        let Ok u = eval c m z
        have num_meaning c m 0 u
        let Ok r = eval c m (mod_by x k)
        have mod_by_meaning c m x k r
        have eq_meaning c m k z

# A remainder by `k` is below `k` where `k` is positive.
export lemma mod_by_below_pos c m x k : c~Context, m~Model, x~Term, k~Term, has_value c m (mod_by_below_pos_atom x k),
                                        has_value c m (App (Prim Le) [k, App (Num 0) []]),
                                        not (holds c m (App (Prim Le) [k, App (Num 0) []]))
    ensures holds c m (mod_by_below_pos_atom x k)
    proof
        let z = App (Num 0) []
        have has_value_def c m (mod_by_below_pos_atom x k)
        have has_value_def c m (App (Prim Le) [k, z])
        let Ok v = eval c m (mod_by_below_pos_atom x k)
        let Ok w = eval c m (App (Prim Le) [k, z])
        have int_meaning c m Lt (mod_by x k) k v
        have int_meaning c m Le k z w
        let Ok u = eval c m z
        have num_meaning c m 0 u
        let Ok r = eval c m (mod_by x k)
        have mod_by_meaning c m x k r

# A remainder by `k` is below `-k` where `k` is negative.
export lemma mod_by_below_neg c m x k : c~Context, m~Model, x~Term, k~Term, has_value c m (mod_by_below_neg_atom x k),
                                        has_value c m (App (Prim Ge) [k, App (Num 0) []]),
                                        not (holds c m (App (Prim Ge) [k, App (Num 0) []]))
    ensures holds c m (mod_by_below_neg_atom x k)
    proof
        let z = App (Num 0) []
        let nk = App (Prim Neg) [k]
        have has_value_def c m (mod_by_below_neg_atom x k)
        have has_value_def c m (App (Prim Ge) [k, z])
        let Ok v = eval c m (mod_by_below_neg_atom x k)
        let Ok w = eval c m (App (Prim Ge) [k, z])
        have int_meaning c m Lt (mod_by x k) nk v
        have int_meaning c m Ge k z w
        let Ok u = eval c m z
        have num_meaning c m 0 u
        let Ok r = eval c m (mod_by x k)
        have mod_by_meaning c m x k r
        let Ok y = eval c m nk
        have neg_meaning c m k y

# ── Products of two terms ────────────────────────────────────────────────────
# What `smt.cert`'s steps for a product of any two terms (`MulNonneg`,
# `MulNonpos`, `MulMixed`, `MulMixedRev`, `MulAtLeastRight`,
# `MulAtLeastLeft`) rely on: `*` is `int_op`'s `Mul`, total, so each
# step's clause holds in every model where its atoms have values: where
# its first two atoms (bounds of `x` and `y`) are false, its last holds.

# `(* x y)`, `x` and `y` any terms.
export transparent fn mul_of x y -> t : x~Term, y~Term, t~Term
    App (Prim Mul) [x, y]

# A product is at least 0 where neither factor is negative.
export lemma mul_nonneg c m x y : c~Context, m~Model, x~Term, y~Term, has_value c m (App (Prim Ge) [mul_of x y, App (Num 0) []]),
                                  has_value c m (App (Prim Lt) [x, App (Num 0) []]), not (holds c m (App (Prim Lt) [x, App (Num 0) []])),
                                  has_value c m (App (Prim Lt) [y, App (Num 0) []]), not (holds c m (App (Prim Lt) [y, App (Num 0) []]))
    ensures holds c m (App (Prim Ge) [mul_of x y, App (Num 0) []])
    proof
        have has_value_def c m (App (Prim Ge) [mul_of x y, App (Num 0) []])
        have has_value_def c m (App (Prim Lt) [x, App (Num 0) []])
        have has_value_def c m (App (Prim Lt) [y, App (Num 0) []])
        let Ok v = eval c m (App (Prim Ge) [mul_of x y, App (Num 0) []])
        let Ok w1 = eval c m (App (Prim Lt) [x, App (Num 0) []])
        let Ok w2 = eval c m (App (Prim Lt) [y, App (Num 0) []])
        have int_meaning c m Ge (mul_of x y) (App (Num 0) []) v
        have int_meaning c m Lt x (App (Num 0) []) w1
        have int_meaning c m Lt y (App (Num 0) []) w2
        let Ok u0 = eval c m (App (Num 0) [])
        have num_meaning c m 0 u0
        let Ok r = eval c m (mul_of x y)
        have int_meaning c m Mul x y r

# A product is at least 0 where neither factor is positive.
export lemma mul_nonpos c m x y : c~Context, m~Model, x~Term, y~Term, has_value c m (App (Prim Ge) [mul_of x y, App (Num 0) []]),
                                  has_value c m (App (Prim Gt) [x, App (Num 0) []]), not (holds c m (App (Prim Gt) [x, App (Num 0) []])),
                                  has_value c m (App (Prim Gt) [y, App (Num 0) []]), not (holds c m (App (Prim Gt) [y, App (Num 0) []]))
    ensures holds c m (App (Prim Ge) [mul_of x y, App (Num 0) []])
    proof
        have has_value_def c m (App (Prim Ge) [mul_of x y, App (Num 0) []])
        have has_value_def c m (App (Prim Gt) [x, App (Num 0) []])
        have has_value_def c m (App (Prim Gt) [y, App (Num 0) []])
        let Ok v = eval c m (App (Prim Ge) [mul_of x y, App (Num 0) []])
        let Ok w1 = eval c m (App (Prim Gt) [x, App (Num 0) []])
        let Ok w2 = eval c m (App (Prim Gt) [y, App (Num 0) []])
        have int_meaning c m Ge (mul_of x y) (App (Num 0) []) v
        have int_meaning c m Gt x (App (Num 0) []) w1
        have int_meaning c m Gt y (App (Num 0) []) w2
        let Ok u0 = eval c m (App (Num 0) [])
        have num_meaning c m 0 u0
        let Ok r = eval c m (mul_of x y)
        have int_meaning c m Mul x y r

# A product is at most 0 where `x` isn't negative and `y` isn't positive.
export lemma mul_mixed c m x y : c~Context, m~Model, x~Term, y~Term, has_value c m (App (Prim Le) [mul_of x y, App (Num 0) []]),
                                 has_value c m (App (Prim Lt) [x, App (Num 0) []]), not (holds c m (App (Prim Lt) [x, App (Num 0) []])),
                                 has_value c m (App (Prim Gt) [y, App (Num 0) []]), not (holds c m (App (Prim Gt) [y, App (Num 0) []]))
    ensures holds c m (App (Prim Le) [mul_of x y, App (Num 0) []])
    proof
        have has_value_def c m (App (Prim Le) [mul_of x y, App (Num 0) []])
        have has_value_def c m (App (Prim Lt) [x, App (Num 0) []])
        have has_value_def c m (App (Prim Gt) [y, App (Num 0) []])
        let Ok v = eval c m (App (Prim Le) [mul_of x y, App (Num 0) []])
        let Ok w1 = eval c m (App (Prim Lt) [x, App (Num 0) []])
        let Ok w2 = eval c m (App (Prim Gt) [y, App (Num 0) []])
        have int_meaning c m Le (mul_of x y) (App (Num 0) []) v
        have int_meaning c m Lt x (App (Num 0) []) w1
        have int_meaning c m Gt y (App (Num 0) []) w2
        let Ok u0 = eval c m (App (Num 0) [])
        have num_meaning c m 0 u0
        let Ok r = eval c m (mul_of x y)
        have int_meaning c m Mul x y r

# A product is at most 0 where `x` isn't positive and `y` isn't negative.
export lemma mul_mixed_rev c m x y : c~Context, m~Model, x~Term, y~Term, has_value c m (App (Prim Le) [mul_of x y, App (Num 0) []]),
                                     has_value c m (App (Prim Gt) [x, App (Num 0) []]), not (holds c m (App (Prim Gt) [x, App (Num 0) []])),
                                     has_value c m (App (Prim Lt) [y, App (Num 0) []]), not (holds c m (App (Prim Lt) [y, App (Num 0) []]))
    ensures holds c m (App (Prim Le) [mul_of x y, App (Num 0) []])
    proof
        have has_value_def c m (App (Prim Le) [mul_of x y, App (Num 0) []])
        have has_value_def c m (App (Prim Gt) [x, App (Num 0) []])
        have has_value_def c m (App (Prim Lt) [y, App (Num 0) []])
        let Ok v = eval c m (App (Prim Le) [mul_of x y, App (Num 0) []])
        let Ok w1 = eval c m (App (Prim Gt) [x, App (Num 0) []])
        let Ok w2 = eval c m (App (Prim Lt) [y, App (Num 0) []])
        have int_meaning c m Le (mul_of x y) (App (Num 0) []) v
        have int_meaning c m Gt x (App (Num 0) []) w1
        have int_meaning c m Lt y (App (Num 0) []) w2
        let Ok u0 = eval c m (App (Num 0) [])
        have num_meaning c m 0 u0
        let Ok r = eval c m (mul_of x y)
        have int_meaning c m Mul x y r

# A product is at least `y` where `x` is at least 1 and `y` isn't negative.
export lemma mul_at_least_right c m x y : c~Context, m~Model, x~Term, y~Term, has_value c m (App (Prim Ge) [mul_of x y, y]),
                                          has_value c m (App (Prim Lt) [x, App (Num 1) []]), not (holds c m (App (Prim Lt) [x, App (Num 1) []])),
                                          has_value c m (App (Prim Lt) [y, App (Num 0) []]), not (holds c m (App (Prim Lt) [y, App (Num 0) []]))
    ensures holds c m (App (Prim Ge) [mul_of x y, y])
    proof
        have has_value_def c m (App (Prim Ge) [mul_of x y, y])
        have has_value_def c m (App (Prim Lt) [x, App (Num 1) []])
        have has_value_def c m (App (Prim Lt) [y, App (Num 0) []])
        let Ok v = eval c m (App (Prim Ge) [mul_of x y, y])
        let Ok w1 = eval c m (App (Prim Lt) [x, App (Num 1) []])
        let Ok w2 = eval c m (App (Prim Lt) [y, App (Num 0) []])
        have int_meaning c m Ge (mul_of x y) y v
        have int_meaning c m Lt x (App (Num 1) []) w1
        have int_meaning c m Lt y (App (Num 0) []) w2
        let Ok u0 = eval c m (App (Num 0) [])
        have num_meaning c m 0 u0
        let Ok u1 = eval c m (App (Num 1) [])
        have num_meaning c m 1 u1
        let Ok r = eval c m (mul_of x y)
        have int_meaning c m Mul x y r

# A product is at least `x` where `y` is at least 1 and `x` isn't negative.
export lemma mul_at_least_left c m x y : c~Context, m~Model, x~Term, y~Term, has_value c m (App (Prim Ge) [mul_of x y, x]),
                                         has_value c m (App (Prim Lt) [y, App (Num 1) []]), not (holds c m (App (Prim Lt) [y, App (Num 1) []])),
                                         has_value c m (App (Prim Lt) [x, App (Num 0) []]), not (holds c m (App (Prim Lt) [x, App (Num 0) []]))
    ensures holds c m (App (Prim Ge) [mul_of x y, x])
    proof
        have has_value_def c m (App (Prim Ge) [mul_of x y, x])
        have has_value_def c m (App (Prim Lt) [y, App (Num 1) []])
        have has_value_def c m (App (Prim Lt) [x, App (Num 0) []])
        let Ok v = eval c m (App (Prim Ge) [mul_of x y, x])
        let Ok w1 = eval c m (App (Prim Lt) [y, App (Num 1) []])
        let Ok w2 = eval c m (App (Prim Lt) [x, App (Num 0) []])
        have int_meaning c m Ge (mul_of x y) x v
        have int_meaning c m Lt y (App (Num 1) []) w1
        have int_meaning c m Lt x (App (Num 0) []) w2
        let Ok u0 = eval c m (App (Num 0) [])
        have num_meaning c m 0 u0
        let Ok u1 = eval c m (App (Num 1) [])
        have num_meaning c m 1 u1
        let Ok r = eval c m (mul_of x y)
        have int_meaning c m Mul x y r

# ── `ite` terms ──────────────────────────────────────────────────────────────
# What `smt.cert`'s `ite` steps (`IteThen`, `IteElse`) rely on: an `ite`
# term is its first branch's value where its condition is true and its
# second's where it is false, at any sort (`ite_meaning` is the `Bool`
# case, through `term.structure`).

# `(ite p a b)`.
export transparent fn ite_of p a b -> t : p~Term, a~Term, b~Term, t~Term
    App (Prim Ite) [p, a, b]

# Where `p` is true, a closed `(ite p a b)` (one with a sort) is `a`.
export lemma ite_then c m p a b s : c~Context, m~Model, p~Term, a~Term, b~Term, s~Sort,
                                    term.sort_of (term.signature c) [] (ite_of p a b) == Ok s, holds c m p
    ensures eval c m (ite_of p a b) == eval c m a
    proof
        have ite_closed c m p a b s
        have holds_is c m p
        have bool_of (eval c m p)
        have choose_of (as_bool (eval c m p)) (eval c m a) (eval c m b)

# Where `p` is false, a closed `(ite p a b)` is `b`.
export lemma ite_else c m p a b s : c~Context, m~Model, p~Term, a~Term, b~Term, s~Sort,
                                    term.sort_of (term.signature c) [] (ite_of p a b) == Ok s, fails c m p
    ensures eval c m (ite_of p a b) == eval c m b
    proof
        have ite_closed c m p a b s
        have holds_is c m p
        have bool_of (eval c m p)
        have choose_of (as_bool (eval c m p)) (eval c m a) (eval c m b)

# A closed `(ite p a b)`'s value is `choose`'s of its parts': `p`, `a`
# and `b` are closed too, so `eval` is `value` at each.
lemma ite_closed c m p a b s : c~Context, m~Model, p~Term, a~Term, b~Term, s~Sort,
                               term.sort_of (term.signature c) [] (ite_of p a b) == Ok s
    ensures eval c m (ite_of p a b) == choose (as_bool (eval c m p)) (eval c m a) (eval c m b)
    proof
        let sig = term.signature c
        let t = ite_of p a b
        have term.sort_of_app sig [] (Prim Ite) [p, a, b]
        have term.sorts_of_cons sig [] p [a, b]
        have term.sorts_of_cons sig [] a [b]
        have term.sorts_of_cons sig [] b []
        let low = level AsGiven c m m.fuel
        have closed c t
        have closed c p and closed c a and closed c b
        have eval_is c m t
        have eval_is c m p
        have eval_is c m a
        have eval_is c m b
        have eval c m t == value low AsGiven c m [] [] t
        have eval c m p == value low AsGiven c m [] [] p
        have eval c m a == value low AsGiven c m [] [] a
        have eval c m b == value low AsGiven c m [] [] b
        have ite_value low AsGiven c m [] [] p a b

# Congruence: one head applied to arguments of the same sorts, whose
# values (or lack of one) are the same, gives the same value (or the same
# lack of one).
export lemma congruent c m h xs ys : c~Context, m~Model, h~Head, xs~List Term, ys~List Term,
                                     term.sorts_of (term.signature c) [] xs == term.sorts_of (term.signature c) [] ys,
                                     evals c m xs == evals c m ys
    ensures eval c m (App h xs) == eval c m (App h ys)
    proof
        let sig = term.signature c
        let low = level AsGiven c m m.fuel
        have term.sort_of_app sig [] h xs
        have term.sort_of_app sig [] h ys
        have eval_is c m (App h xs)
        have eval_is c m (App h ys)
        match term.sorts_of sig [] xs
            Ok ss ->
                have evals_values c m xs ss
                have evals_values c m ys ss
                have app_value low AsGiven c m [] [] h xs
                have app_value low AsGiven c m [] [] h ys
                have closed c (App h xs) == closed c (App h ys)
                have apply_cong low AsGiven c m [] [] (App h xs) (App h ys) h xs ys ss
            Err _ -> auto

# Closed terms' values are their values at the top level.
lemma evals_values c m ts ss : c~Context, m~Model, ts~List Term, ss~List Sort,
                               term.sorts_of (term.signature c) [] ts == Ok ss
    ensures evals c m ts == values (level AsGiven c m m.fuel) AsGiven c m [] [] ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                have term.sorts_of_cons (term.signature c) [] t rest
                have eval_is c m t
                match ss
                    _ :: sr -> have evals_values c m rest sr

lemma conj_cong low mode c m env senv xs ys : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                              senv~List Sort, xs~List Term, ys~List Term,
                                              values low mode c m env senv xs == values low mode c m env senv ys
    ensures conj low mode c m env senv xs == conj low mode c m env senv ys
    proof
        match (xs, ys)
            (_ :: xr, _ :: yr) -> have conj_cong low mode c m env senv xr yr
            _                  -> auto

lemma adds_cong low mode c m env senv xs ys : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                              senv~List Sort, xs~List Term, ys~List Term,
                                              values low mode c m env senv xs == values low mode c m env senv ys
    ensures adds low mode c m env senv xs == adds low mode c m env senv ys
    proof
        match (xs, ys)
            (_ :: xr, _ :: yr) -> have adds_cong low mode c m env senv xr yr
            _                  -> auto

lemma disj_cong low mode c m env senv xs ys : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                              senv~List Sort, xs~List Term, ys~List Term,
                                              values low mode c m env senv xs == values low mode c m env senv ys
    ensures disj low mode c m env senv xs == disj low mode c m env senv ys
    proof
        match (xs, ys)
            (_ :: xr, _ :: yr) -> have disj_cong low mode c m env senv xr yr
            _                  -> auto

lemma prim_cong low mode c m env senv t1 t2 op xs ys ss : low~Lower, mode~Mode, c~Context, m~Model,
                                                          env~List (Result Unknown Value), senv~List Sort, t1~Term,
                                                          t2~Term, op~Op, xs~List Term, ys~List Term, ss~List Sort,
                                                          values low mode c m env senv xs == values low mode c m env senv ys,
                                                          term.sorts_of (term.signature c) senv xs == Ok ss,
                                                          term.sorts_of (term.signature c) senv ys == Ok ss,
                                                          sort_here c senv t1 == sort_here c senv t2
    ensures prim low mode c m env senv t1 op xs == prim low mode c m env senv t2 op ys
    proof
        let sig = term.signature c
        have adds_cong low mode c m env senv xs ys
        match op
            And -> have conj_cong low mode c m env senv xs ys
            Or  -> have disj_cong low mode c m env senv xs ys
            _   ->
                match (xs, ys)
                    ([_], [_])                   -> auto
                    ([a1, a2], [b1, b2])         ->
                        have term.sorts_of_cons sig senv a1 [a2]
                        have term.sorts_of_cons sig senv b1 [b2]
                    ([a1, a2, a3], [b1, b2, b3]) ->
                        have term.sorts_of_cons sig senv a1 [a2, a3]
                        have term.sorts_of_cons sig senv b1 [b2, b3]
                    _                            -> auto

lemma apply_cong low mode c m env senv t1 t2 h xs ys ss : low~Lower, mode~Mode, c~Context, m~Model,
                                                          env~List (Result Unknown Value), senv~List Sort, t1~Term,
                                                          t2~Term, h~Head, xs~List Term, ys~List Term, ss~List Sort,
                                                          values low mode c m env senv xs == values low mode c m env senv ys,
                                                          term.sorts_of (term.signature c) senv xs == Ok ss,
                                                          term.sorts_of (term.signature c) senv ys == Ok ss,
                                                          sort_here c senv t1 == sort_here c senv t2
    ensures apply low mode c m env senv t1 h xs == apply low mode c m env senv t2 h ys
    proof
        match h
            Prim op   -> have prim_cong low mode c m env senv t1 t2 op xs ys ss
            Sel _ _ _ ->
                match (xs, ys)
                    ([a], [b]) ->
                        have term.sorts_of_cons (term.signature c) senv a []
                        have term.sorts_of_cons (term.signature c) senv b []
                    _          -> auto
            _         -> auto

# ── The meaning doesn't use fuel ─────────────────────────────────────────────
# `Model.fuel` bounds how deep `refutes` unfolds definitions. The meaning
# (`eval`, `holds`, `fails`, `holds_all`, `holds_at`) unfolds none, so its
# answers are the same whatever the fuel: `eval_fuel`, `holds_fuel`,
# `fails_fuel`, `holds_all_fuel`, `holds_at_fuel`, `has_value_fuel`; and so
# are the premises a theorem takes of a model: `gives_fuel`,
# `arrays_ok_at_fuel`, `arrays_total_at_fuel`. `with_fuel` is transparent,
# so a model written out field by field is one of these.

# `m` with `n` levels of fuel.
export transparent fn with_fuel m n -> r : m~Model, n~Nat, r~Model
    Model m.funs m.select m.const m.store m.sum m.lambda m.array_in m.differ m.div_zero m.mod_zero m.nth_out m.wrong_sel m.domain n

lemma of_sort_fuel c m n s v : c~Context, m~Model, n~Nat, s~Sort, v~Value
    ensures of_sort c m s v == of_sort c (with_fuel m n) s v
    proof
        match (s, v)
            (Seq e, Sequence xs)            -> have all_of_sort_fuel c m n e xs
            (Data d args, Constructed k fs) ->
                match term.ctor (term.signature c) d k
                    Some kc -> have fields_of_sort_fuel c m n (list.map (term.instantiate args) (term.field_sorts kc.fields)) fs
                    None    -> auto
            _                               -> auto

lemma all_of_sort_fuel c m n s vs : c~Context, m~Model, n~Nat, s~Sort, vs~List Value
    ensures all_of_sort c m s vs == all_of_sort c (with_fuel m n) s vs
    proof
        match vs
            []        -> auto
            v :: rest ->
                have of_sort_fuel c m n s v
                have all_of_sort_fuel c m n s rest

lemma fields_of_sort_fuel c m n ss vs : c~Context, m~Model, n~Nat, ss~List Sort, vs~List Value
    ensures fields_of_sort c m ss vs == fields_of_sort c (with_fuel m n) ss vs
    proof
        match (ss, vs)
            (s :: sr, v :: vr) ->
                have of_sort_fuel c m n s v
                have fields_of_sort_fuel c m n sr vr
            _                  -> auto

lemma sorts_fuel c m n : c~Context, m~Model, n~Nat
    ensures forall s v : s~Sort, v~Value, of_sort c m s v == of_sort c (with_fuel m n) s v
    proof
        have of_sort_fuel c m n s v

lemma given_at c m n s h got : c~Context, m~Model, n~Nat, s~Sort, h~Head, got~Option Value
    ensures given c m s h got == given c (with_fuel m n) s h got
    proof
        match got
            Some v -> have of_sort_fuel c m n s v
            None   -> auto

lemma given_fuel c m n : c~Context, m~Model, n~Nat
    ensures forall s h got : s~Sort, h~Head, got~Option Value, given c m s h got == given c (with_fuel m n) s h got
    proof
        match got
            Some v -> have of_sort_fuel c m n s v
            None   -> auto

lemma value_fuel low low2 c m n env senv t : low~Lower, low2~Lower, c~Context, m~Model, n~Nat,
                                             env~List (Result Unknown Value), senv~List Sort, t~Term
    ensures value low AsGiven c m env senv t == value low2 AsGiven c (with_fuel m n) env senv t
    proof
        have sorts_fuel c m n
        match t
            App h args     -> have apply_fuel low low2 c m n env senv t h args
            Let binds body ->
                match term.sorts_of (term.signature c) senv (term.bind_terms binds)
                    Ok ss ->
                        have bound_fuel low low2 c m n env senv binds
                        let inner = list.reverse (bound low AsGiven c m env senv binds) ++ env
                        have value_fuel low low2 c m n inner (list.reverse ss ++ senv) body
                    Err _ -> auto
            _              -> auto

lemma apply_fuel low low2 c m n env senv t h args : low~Lower, low2~Lower, c~Context, m~Model, n~Nat,
                                                    env~List (Result Unknown Value), senv~List Sort, t~Term, h~Head,
                                                    args~List Term
    ensures apply low AsGiven c m env senv t h args == apply low2 AsGiven c (with_fuel m n) env senv t h args
    proof
        have given_fuel c m n
        have values_fuel low low2 c m n env senv args
        match h
            Prim op    -> have prim_fuel low low2 c m n env senv t op args
            Num _      -> auto
            Boolean _  -> auto
            EmptySeq _ -> auto
            ConstArr _ -> auto
            Con _ _ _  -> auto
            Is _ _     -> auto
            Sel d k j  ->
                match (args, values low AsGiven c m env senv args)
                    ([a], [Ok (Constructed l fs)]) ->
                        match (sort_here c senv a, sort_here c senv t)
                            (Ok (Data _ sargs), Ok fs_sort) ->
                                let got = m.wrong_sel d k j sargs (Constructed l fs)
                                have given_at c m n fs_sort h got
                            _                               -> auto
                    _                              -> auto
            Fun f      -> have call_fuel low low2 c m n senv t f (values low AsGiven c m env senv args)

lemma call_fuel low low2 c m n senv t f rs : low~Lower, low2~Lower, c~Context, m~Model, n~Nat, senv~List Sort, t~Term,
                                             f~Nat, rs~List (Result Unknown Value)
    ensures call low AsGiven c m senv t f rs == call low2 AsGiven c (with_fuel m n) senv t f rs
    proof
        match (all_known rs, sort_here c senv t)
            (Ok vs, Ok s) ->
                have given_at c m n s (Fun f) (m.funs f vs)
            _             -> auto

lemma prim_fuel low low2 c m n env senv t op args : low~Lower, low2~Lower, c~Context, m~Model, n~Nat,
                                                    env~List (Result Unknown Value), senv~List Sort, t~Term, op~Op,
                                                    args~List Term
    ensures prim low AsGiven c m env senv t op args == prim low2 AsGiven c (with_fuel m n) env senv t op args
    proof
        have given_fuel c m n
        have values_fuel low low2 c m n env senv args
        have conj_fuel low low2 c m n env senv args
        have adds_fuel low low2 c m n env senv args
        have disj_fuel low low2 c m n env senv args
        match args
            [a]       -> have value_fuel low low2 c m n env senv a
            [a, b]    ->
                have value_fuel low low2 c m n env senv a
                have value_fuel low low2 c m n env senv b
                let x = value low AsGiven c m env senv a
                let y = value low AsGiven c m env senv b
                match op
                    Select ->
                        match (x, y, sort_here c senv a, sort_here c senv t)
                            (Ok (ArrayElem k), Ok j, Ok sa, Ok w) ->
                                have given_at c m n w (Prim Select) (m.select sa k j)
                            _                                     -> auto
                    SeqNth ->
                        match (items x, as_int y, sort_here c senv t)
                            (Ok xs, Ok i, Ok e) ->
                                have given_at c m n e (Prim SeqNth) (m.nth_out e xs i)
                            _                   -> auto
                    _      -> auto
            [a, b, d] ->
                have value_fuel low low2 c m n env senv a
                have value_fuel low low2 c m n env senv b
                have value_fuel low low2 c m n env senv d
            _         -> auto

lemma values_fuel low low2 c m n env senv ts : low~Lower, low2~Lower, c~Context, m~Model, n~Nat,
                                               env~List (Result Unknown Value), senv~List Sort, ts~List Term
    ensures values low AsGiven c m env senv ts == values low2 AsGiven c (with_fuel m n) env senv ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                have value_fuel low low2 c m n env senv t
                have values_fuel low low2 c m n env senv rest

lemma bound_fuel low low2 c m n env senv bs : low~Lower, low2~Lower, c~Context, m~Model, n~Nat,
                                              env~List (Result Unknown Value), senv~List Sort, bs~List (Name, Term)
    ensures bound low AsGiven c m env senv bs == bound low2 AsGiven c (with_fuel m n) env senv bs
    proof
        match bs
            []             -> auto
            (_, t) :: rest ->
                have value_fuel low low2 c m n env senv t
                have bound_fuel low low2 c m n env senv rest

lemma conj_fuel low low2 c m n env senv ts : low~Lower, low2~Lower, c~Context, m~Model, n~Nat,
                                             env~List (Result Unknown Value), senv~List Sort, ts~List Term
    ensures conj low AsGiven c m env senv ts == conj low2 AsGiven c (with_fuel m n) env senv ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                have value_fuel low low2 c m n env senv t
                have conj_fuel low low2 c m n env senv rest

lemma adds_fuel low low2 c m n env senv ts : low~Lower, low2~Lower, c~Context, m~Model, n~Nat,
                                             env~List (Result Unknown Value), senv~List Sort, ts~List Term
    ensures adds low AsGiven c m env senv ts == adds low2 AsGiven c (with_fuel m n) env senv ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                have value_fuel low low2 c m n env senv t
                have adds_fuel low low2 c m n env senv rest

lemma disj_fuel low low2 c m n env senv ts : low~Lower, low2~Lower, c~Context, m~Model, n~Nat,
                                             env~List (Result Unknown Value), senv~List Sort, ts~List Term
    ensures disj low AsGiven c m env senv ts == disj low2 AsGiven c (with_fuel m n) env senv ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                have value_fuel low low2 c m n env senv t
                have disj_fuel low low2 c m n env senv rest

# The meaning of a term is the same whatever the fuel.
export lemma eval_fuel c m n t : c~Context, m~Model, n~Nat, t~Term
    ensures eval c m t == eval c (with_fuel m n) t
    proof
        have value_fuel (level AsGiven c m m.fuel) (level AsGiven c (with_fuel m n) n) c m n [] [] t

# So is whether an axiom holds at values.
export lemma holds_at_fuel c m n a vs : c~Context, m~Model, n~Nat, a~Axiom, vs~List Value
    ensures holds_at c m a vs == holds_at c (with_fuel m n) a vs
    proof
        have fields_of_sort_fuel c m n (term.var_sorts a.vars) vs
        have values_of_sorts c m (term.var_sorts a.vars) vs == values_of_sorts c (with_fuel m n) (term.var_sorts a.vars) vs
        let env = list.reverse (list.map (\v -> Ok v) vs)
        have value_fuel (level AsGiven c m m.fuel) (level AsGiven c (with_fuel m n) n) c m n env (term.binder_env a.vars) a.body

# So are `holds`, `fails` and `holds_all`.
export lemma holds_fuel c m n t : c~Context, m~Model, n~Nat, t~Term
    ensures holds c m t == holds c (with_fuel m n) t
    proof
        have eval_fuel c m n t

export lemma fails_fuel c m n t : c~Context, m~Model, n~Nat, t~Term
    ensures fails c m t == fails c (with_fuel m n) t
    proof
        have eval_fuel c m n t

export lemma holds_all_fuel c m n ts : c~Context, m~Model, n~Nat, ts~List Term
    ensures holds_all c m ts == holds_all c (with_fuel m n) ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                have holds_fuel c m n t
                have holds_all_fuel c m n rest

# So is whether a term has a value of its sort.
export lemma has_value_fuel c m n t : c~Context, m~Model, n~Nat, t~Term
    ensures has_value c m t == has_value c (with_fuel m n) t
    proof
        have eval_fuel c m n t
        match (term.sort_of (term.signature c) [] t, eval c m t)
            (Ok s, Ok v) -> have of_sort_fuel c m n s v
            _            -> auto

# So is whether the model answers a read.
export lemma gives_fuel c m n r : c~Context, m~Model, n~Nat, r~Read
    ensures gives c m r == gives c (with_fuel m n) r
    proof
        match r
            FunAt f vs              -> have gives_fun_fuel c m n f vs
            NthOutAt e xs i         -> have gives_nth_out_fuel c m n e xs i
            WrongSelAt d k j args v -> have gives_wrong_sel_fuel c m n d k j args v
            _                       -> auto

lemma answers_with_fuel c m n s got : c~Context, m~Model, n~Nat, s~Sort, got~Option Value
    ensures answers_with c m s got == answers_with c (with_fuel m n) s got
    proof
        match got
            Some v -> have of_sort_fuel c m n s v
            None   -> auto

lemma gives_fun_fuel c m n f vs : c~Context, m~Model, n~Nat, f~Nat, vs~List Value
    ensures gives_fun c m f vs == gives_fun c (with_fuel m n) f vs
    proof
        let sig = term.signature c
        if f < len sig.funs
            have fields_of_sort_fuel c m n sig.funs[f].params vs
            have answers_with_fuel c m n sig.funs[f].result (m.funs f vs)
        else
            auto

lemma gives_nth_out_fuel c m n e xs i : c~Context, m~Model, n~Nat, e~Sort, xs~List Value, i~Int
    ensures gives_nth_out c m e xs i == gives_nth_out c (with_fuel m n) e xs i
    proof
        have all_of_sort_fuel c m n e xs
        have answers_with_fuel c m n e (m.nth_out e xs i)

lemma gives_wrong_sel_fuel c m n d k j args v : c~Context, m~Model, n~Nat, d~Nat, k~Nat, j~Nat, args~List Sort, v~Value
    ensures gives_wrong_sel c m d k j args v == gives_wrong_sel c (with_fuel m n) d k j args v
    proof
        have of_sort_fuel c m n (Data d args) v
        match term.ctor (term.signature c) d k
            Some kc ->
                match term.element j kc.fields
                    Some fd -> have answers_with_fuel c m n (term.instantiate args fd.sort) (m.wrong_sel d k j args v)
                    None    -> auto
            None    -> auto

# So are the array laws, and whether the model answers the arrays' reads.
lemma sorted_at_fuel c m n s k i x : c~Context, m~Model, n~Nat, s~Sort, k~Nat, i~Value, x~Value
    ensures sorted_at c m s k i x == sorted_at c (with_fuel m n) s k i x
        and index_and_value c m s i x == index_and_value c (with_fuel m n) s i x
    proof
        match s
            Arr ix w ->
                have of_sort_fuel c m n ix i
                have of_sort_fuel c m n w x
            _        -> auto

lemma lambda_sorted_fuel c m n s env senv xs body : c~Context, m~Model, n~Nat, s~Sort, env~List Value, senv~List Sort,
                                                    xs~Sort, body~Term
    ensures lambda_sorted c m s env senv xs body == lambda_sorted c (with_fuel m n) s env senv xs body
    proof
        have fields_of_sort_fuel c m n (list.reverse senv) (list.reverse env)

lemma const_law_fuel c m n s x i : c~Context, m~Model, n~Nat, s~Sort, x~Value, i~Value
    ensures const_law c m s x i == const_law c (with_fuel m n) s x i
    proof
        have sorted_at_fuel c m n s 0 i x

lemma store_law_fuel c m n s k j x i : c~Context, m~Model, n~Nat, s~Sort, k~Nat, j~Value, x~Value, i~Value
    ensures store_law c m s k j x i == store_law c (with_fuel m n) s k j x i
    proof
        have sorted_at_fuel c m n s k j x
        have sorted_at_fuel c m n s k i x

lemma sum_law_fuel c m n s a b i : c~Context, m~Model, n~Nat, s~Sort, a~Nat, b~Nat, i~Value
    ensures sum_law c m s a b i == sum_law c (with_fuel m n) s a b i
    proof
        have sorted_at_fuel c m n s a i (Integer 0)

lemma ext_law_fuel c m n s a b : c~Context, m~Model, n~Nat, s~Sort, a~Nat, b~Nat
    ensures ext_law c m s a b == ext_law c (with_fuel m n) s a b
    proof
        match s
            Arr ix _ -> have of_sort_fuel c m n ix (m.differ s a b)
            _        -> auto

lemma lambda_law_fuel c m n s env senv xs body i : c~Context, m~Model, n~Nat, s~Sort, env~List Value, senv~List Sort,
                                                   xs~Sort, body~Term, i~Value
    ensures lambda_law c m s env senv xs body i == lambda_law c (with_fuel m n) s env senv xs body i
    proof
        have lambda_sorted_fuel c m n s env senv xs body
        have of_sort_fuel c m n xs i
        let at = Ok i :: list.map (\v -> Ok v) env
        have value_fuel (level AsGiven c m m.fuel) (level AsGiven c (with_fuel m n) n) c m n at (xs :: senv) body

export lemma arrays_ok_at_fuel c m n s a b i j x env senv xs body : c~Context, m~Model, n~Nat, s~Sort, a~Nat, b~Nat,
                                                                    i~Value, j~Value, x~Value, env~List Value,
                                                                    senv~List Sort, xs~Sort, body~Term
    ensures arrays_ok_at c m s a b i j x env senv xs body == arrays_ok_at c (with_fuel m n) s a b i j x env senv xs body
    proof
        have const_law_fuel c m n s x i
        have store_law_fuel c m n s a j x i
        have sum_law_fuel c m n s a b i
        have lambda_law_fuel c m n s env senv xs body i
        have ext_law_fuel c m n s a b

lemma gives_select_fuel c m n s k i : c~Context, m~Model, n~Nat, s~Sort, k~Nat, i~Value
    ensures gives_select c m s k i == gives_select c (with_fuel m n) s k i
    proof
        match s
            Arr ix w ->
                have of_sort_fuel c m n ix i
                match m.select s k i
                    Some v -> have of_sort_fuel c m n w v
                    None   -> auto
            _        -> auto

lemma gives_const_fuel c m n s x : c~Context, m~Model, n~Nat, s~Sort, x~Value
    ensures gives_const c m s x == gives_const c (with_fuel m n) s x
    proof
        match s
            Arr _ w -> have of_sort_fuel c m n w x
            _       -> auto

export lemma arrays_total_at_fuel c m n s a b i j x env senv xs body : c~Context, m~Model, n~Nat, s~Sort, a~Nat, b~Nat,
                                                                       i~Value, j~Value, x~Value, env~List Value,
                                                                       senv~List Sort, xs~Sort, body~Term
    ensures arrays_total_at c m s a b i j x env senv xs body
        == arrays_total_at c (with_fuel m n) s a b i j x env senv xs body
    proof
        have gives_select_fuel c m n s a i
        have gives_const_fuel c m n s x
        have sorted_at_fuel c m n s a j x
        have lambda_sorted_fuel c m n s env senv xs body

# ── Monotonicity ─────────────────────────────────────────────────────────────
# A definite answer in a model is the answer in every model that agrees
# with it wherever it answers (#86): `monotone`. A definite answer of
# unfolding is the answer at more fuel: `unfolding_more_fuel`.

# What a model is asked by `eval`: each of `Model`'s `funs`, `select`,
# `const`, `store`, `sum`, `lambda`, `div_zero`, `mod_zero`, `nth_out` and
# `wrong_sel` at its arguments. Not `array_in` and `domain`, which answer
# with a `Bool` and a `Domain` and get premises of their own in
# `monotone`, nor `differ` and `fuel`, which `eval` (the meaning) doesn't
# consult.
export enum Asked
    FunsAt f vs                : f~Nat, vs~List Value
    SelectAt s k i             : s~Sort, k~Nat, i~Value
    ConstAt s v                : s~Sort, v~Value
    StoreAt s k i v            : s~Sort, k~Nat, i~Value, v~Value
    SumAt s a b                : s~Sort, a~Nat, b~Nat
    LambdaAt s env senv x body : s~Sort, env~List Value, senv~List Sort, x~Sort, body~Term
    DivAt n                    : n~Int
    ModAt n                    : n~Int
    NthAt s xs i               : s~Sort, xs~List Value, i~Int
    SelAt d k j args v         : d~Nat, k~Nat, j~Nat, args~List Sort, v~Value

# What `m` says to `q`, as a value (an array's number as `ArrayElem`, an
# integer as `Integer`); `None` where it doesn't say.
export transparent fn said m q -> r : m~Model, q~Asked, r~Option Value
    match q
        FunsAt f vs                -> m.funs f vs
        SelectAt s k i             -> m.select s k i
        ConstAt s v                -> number_said (m.const s v)
        StoreAt s k i v            -> number_said (m.store s k i v)
        SumAt s a b                -> number_said (m.sum s a b)
        LambdaAt s env senv x body -> number_said (m.lambda s env senv x body)
        DivAt n                    -> integer_said (m.div_zero n)
        ModAt n                    -> integer_said (m.mod_zero n)
        NthAt s xs i               -> m.nth_out s xs i
        SelAt d k j args v         -> m.wrong_sel d k j args v

export transparent fn number_said r -> v : r~Option Nat, v~Option Value
    match r
        Some k -> Some (ArrayElem k)
        None   -> None

export transparent fn integer_said r -> v : r~Option Int, v~Option Value
    match r
        Some n -> Some (Integer n)
        None   -> None

# Whether `r2` is `r1` wherever `r1` is a value.
fn refines r1 r2 -> b : r1~Result Unknown Value, r2~Result Unknown Value, b~Bool
    match r1
        Ok v  -> r2 == Ok v
        Err _ -> True

# Whether each of `e2` refines the one in the same place of `e1`.
fn envs_refine e1 e2 -> b : e1~List (Result Unknown Value), e2~List (Result Unknown Value), b~Bool
    match (e1, e2)
        ([], [])           -> True
        (x :: xr, y :: yr) -> refines x y and envs_refine xr yr
        _                  -> False

lemma of_sort_mono c m n s v : c~Context, m~Model, n~Model, s~Sort, v~Value, of_sort c m s v,
                               arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                               domains: (forall u args k : u~Nat, args~List Sort, k~Nat,
                                         of_sort c m (Unin u args) (Element k), of_sort c n (Unin u args) (Element k))
    ensures of_sort c n s v
    proof
        match (s, v)
            (Seq e, Sequence xs)            -> have all_of_sort_mono c m n e xs
            (Arr _ _, ArrayElem k)          -> have arrays s k
            (Data d args, Constructed k fs) ->
                match term.ctor (term.signature c) d k
                    Some kc -> have fields_of_sort_mono c m n (list.map (term.instantiate args) (term.field_sorts kc.fields)) fs
                    None    -> auto
            (Unin u args, Element k)        -> have domains u args k
            _                               -> auto

lemma all_of_sort_mono c m n s vs : c~Context, m~Model, n~Model, s~Sort, vs~List Value, all_of_sort c m s vs,
                                    arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                    domains: (forall u args k : u~Nat, args~List Sort, k~Nat,
                                              of_sort c m (Unin u args) (Element k), of_sort c n (Unin u args) (Element k))
    ensures all_of_sort c n s vs
    proof
        match vs
            []        -> auto
            v :: rest ->
                have of_sort_mono c m n s v
                have all_of_sort_mono c m n s rest

lemma fields_of_sort_mono c m n ss vs : c~Context, m~Model, n~Model, ss~List Sort, vs~List Value, fields_of_sort c m ss vs,
                                        arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                        domains: (forall u args k : u~Nat, args~List Sort, k~Nat,
                                                  of_sort c m (Unin u args) (Element k), of_sort c n (Unin u args) (Element k))
    ensures fields_of_sort c n ss vs
    proof
        match (ss, vs)
            (s :: sr, v :: vr) ->
                have of_sort_mono c m n s v
                have fields_of_sort_mono c m n sr vr
            _                  -> auto

fn at e i -> r : e~List (Result Unknown Value), i~Nat, r~Result Unknown Value
    match term.element i e
        Some v -> v
        None   -> Err IllSorted

fn lists_refine p q -> b : p~Result Unknown (List Value), q~Result Unknown (List Value), b~Bool
    match p
        Ok x  -> q == Ok x
        Err _ -> True

fn opts_refine p q -> b : p~Option Value, q~Option Value, b~Bool
    match p
        Some x -> q == Some x
        None   -> True

fn bools_refine p q -> b : p~Result Unknown Bool, q~Result Unknown Bool, b~Bool
    match p
        Ok x  -> q == Ok x
        Err _ -> True

# The sort an answer to `q` must have where the evaluator reads it: a
# declared function's result sort, the elements' sort of `seq.nth`, the
# field's sort of a selector; `None` where no sort is checked (arrays,
# `div` and `mod`).
fn query_sort c q -> r : c~Context, q~Asked, r~Option Sort
    let sig = term.signature c
    match q
        FunsAt f _         -> if f < len sig.funs then Some sig.funs[f].result else None
        NthAt e _ _        -> Some e
        SelAt d k j args _ ->
            match term.ctor sig d k
                Some k_ctor ->
                    match term.element j k_ctor.fields
                        Some fd -> Some (term.instantiate args fd.sort)
                        None    -> None
                None        -> None
        _                  -> None

# Whether `x`, `m`'s answer to `q`, is of the sort the evaluator needs it
# to be: only such an answer can be a value (`given` makes any other
# `WrongSort`).
fn said_ok c m q x -> r : c~Context, m~Model, q~Asked, x~Value, r~Bool
    match query_sort c q
        Some s -> of_sort c m s x
        None   -> True

lemma said_refines c m n q : c~Context, m~Model, n~Model, q~Asked, query_sort c q == None,
                             said: (forall q2 x : q2~Asked, x~Value, said m q2 == Some x, said_ok c m q2 x, said n q2 == Some x)
    ensures opts_refine (said m q) (said n q)
    proof
        match said m q
            Some x -> have said q x
            None   -> auto

# Where `s` is the sort `q`'s answer must have, `n` gives a value wherever
# `m` does.
lemma given_sorted c m n s h q : c~Context, m~Model, n~Model, s~Sort, h~Head, q~Asked, query_sort c q == Some s,
                                 said: (forall q2 x : q2~Asked, x~Value, said m q2 == Some x, said_ok c m q2 x, said n q2 == Some x),
                                 arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                 domains: (forall u args k : u~Nat, args~List Sort, k~Nat,
                                           of_sort c m (Unin u args) (Element k), of_sort c n (Unin u args) (Element k))
    ensures refines (given c m s h (said m q)) (given c n s h (said n q))
    proof
        match said m q
            Some v ->
                if of_sort c m s v
                    have said q v
                    have of_sort_mono c m n s v
                else
                    auto
            None   -> auto

lemma at_mono e1 e2 i : e1~List (Result Unknown Value), e2~List (Result Unknown Value), i~Nat, envs_refine e1 e2
    ensures refines (at e1 i) (at e2 i)
    proof
        match (e1, e2)
            (_ :: xr, _ :: yr) -> if i == 0 then auto else have at_mono xr yr (i - 1)
            _                  -> auto

lemma known_mono e1 e2 : e1~List (Result Unknown Value), e2~List (Result Unknown Value), envs_refine e1 e2
    ensures lists_refine (all_known e1) (all_known e2)
    proof
        match (e1, e2)
            (_ :: xr, _ :: yr) -> have known_mono xr yr
            _                  -> auto

lemma reverse_mono a b e1 e2 : a~List (Result Unknown Value), b~List (Result Unknown Value), e1~List (Result Unknown Value),
                               e2~List (Result Unknown Value), envs_refine a b, envs_refine e1 e2
    ensures envs_refine (list.reverse a ++ e1) (list.reverse b ++ e2)
    proof
        match (a, b)
            (x :: ar, y :: br) ->
                have list.reverse_cons_append ar x e1
                have list.reverse_cons_append br y e2
                have reverse_mono ar br (x :: e1) (y :: e2)
            _                  -> auto

lemma given_mono c m n s h x y : c~Context, m~Model, n~Model, s~Sort, h~Head, x~Option Value, y~Option Value,
                                 opts_refine x y,
                                 arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                 domains: (forall u args k : u~Nat, args~List Sort, k~Nat,
                                           of_sort c m (Unin u args) (Element k), of_sort c n (Unin u args) (Element k))
    ensures refines (given c m s h x) (given c n s h y)
    proof
        match x
            Some v -> if of_sort c m s v then have of_sort_mono c m n s v else auto
            None   -> auto

lemma value_mono lm ln mode c m n e1 e2 senv t : lm~Lower, ln~Lower, mode~Mode, c~Context, m~Model, n~Model, e1~List (Result Unknown Value),
                                                 e2~List (Result Unknown Value), senv~List Sort, t~Term, envs_refine e1 e2,
                                                 lows: (forall f1 f2 s2 u : f1~List (Result Unknown Value), f2~List (Result Unknown Value), s2~List Sort, u~Term, envs_refine f1 f2,
                                                        mode == Unfolding implies refines (lm.value f1 s2 u) (ln.value f2 s2 u)),
                                                 said: (forall q x : q~Asked, x~Value, said m q == Some x, said_ok c m q x, said n q == Some x),
                                                 arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                                 domains: (forall u args k : u~Nat, args~List Sort, k~Nat, of_sort c m (Unin u args) (Element k),
                                                           of_sort c n (Unin u args) (Element k))
    ensures refines (value lm mode c m e1 senv t) (value ln mode c n e2 senv t)
    proof
        match t
            Var i          -> have at_mono e1 e2 i
            App h args     -> have apply_mono lm ln mode c m n e1 e2 senv t h args
            Let binds body ->
                have bound_mono lm ln mode c m n e1 e2 senv binds
                have reverse_mono (bound lm mode c m e1 senv binds) (bound ln mode c n e2 senv binds) e1 e2
                match term.sorts_of (term.signature c) senv (term.bind_terms binds)
                    Ok ss ->
                        let f1 = list.reverse (bound lm mode c m e1 senv binds) ++ e1
                        let f2 = list.reverse (bound ln mode c n e2 senv binds) ++ e2
                        have value_mono lm ln mode c m n f1 f2 (list.reverse ss ++ senv) body
                    Err _ -> auto
            Lam _ x body   ->
                have known_mono e1 e2
                match (sort_here c senv t, all_known e1)
                    (Ok s, Ok vs) ->
                        match m.lambda s vs senv x body
                            Some k ->
                                have said_refines c m n (LambdaAt s vs senv x body)
                                if m.array_in s k then have arrays s k else auto
                            None   -> auto
                    _             -> auto
            All _ _ _      -> auto

lemma values_mono lm ln mode c m n e1 e2 senv ts : lm~Lower, ln~Lower, mode~Mode, c~Context, m~Model, n~Model, e1~List (Result Unknown Value),
                                                   e2~List (Result Unknown Value), senv~List Sort, ts~List Term, envs_refine e1 e2,
                                                   lows: (forall f1 f2 s2 u : f1~List (Result Unknown Value), f2~List (Result Unknown Value), s2~List Sort, u~Term, envs_refine f1 f2,
                                                          mode == Unfolding implies refines (lm.value f1 s2 u) (ln.value f2 s2 u)),
                                                   said: (forall q x : q~Asked, x~Value, said m q == Some x, said_ok c m q x, said n q == Some x),
                                                   arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                                   domains: (forall u args k : u~Nat, args~List Sort, k~Nat, of_sort c m (Unin u args) (Element k),
                                                             of_sort c n (Unin u args) (Element k))
    ensures envs_refine (values lm mode c m e1 senv ts) (values ln mode c n e2 senv ts)
    proof
        match ts
            []        -> auto
            t :: rest ->
                have value_mono lm ln mode c m n e1 e2 senv t
                have values_mono lm ln mode c m n e1 e2 senv rest

lemma bound_mono lm ln mode c m n e1 e2 senv bs : lm~Lower, ln~Lower, mode~Mode, c~Context, m~Model, n~Model, e1~List (Result Unknown Value),
                                                  e2~List (Result Unknown Value), senv~List Sort, bs~List (term.Name, Term), envs_refine e1 e2,
                                                  lows: (forall f1 f2 s2 u : f1~List (Result Unknown Value), f2~List (Result Unknown Value), s2~List Sort, u~Term, envs_refine f1 f2,
                                                         mode == Unfolding implies refines (lm.value f1 s2 u) (ln.value f2 s2 u)),
                                                  said: (forall q x : q~Asked, x~Value, said m q == Some x, said_ok c m q x, said n q == Some x),
                                                  arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                                  domains: (forall u args k : u~Nat, args~List Sort, k~Nat, of_sort c m (Unin u args) (Element k),
                                                            of_sort c n (Unin u args) (Element k))
    ensures envs_refine (bound lm mode c m e1 senv bs) (bound ln mode c n e2 senv bs)
    proof
        match bs
            []             -> auto
            (_, t) :: rest ->
                have value_mono lm ln mode c m n e1 e2 senv t
                have bound_mono lm ln mode c m n e1 e2 senv rest

lemma conj_mono lm ln mode c m n e1 e2 senv ts : lm~Lower, ln~Lower, mode~Mode, c~Context, m~Model, n~Model, e1~List (Result Unknown Value),
                                                 e2~List (Result Unknown Value), senv~List Sort, ts~List Term, envs_refine e1 e2,
                                                 lows: (forall f1 f2 s2 u : f1~List (Result Unknown Value), f2~List (Result Unknown Value), s2~List Sort, u~Term, envs_refine f1 f2,
                                                        mode == Unfolding implies refines (lm.value f1 s2 u) (ln.value f2 s2 u)),
                                                 said: (forall q x : q~Asked, x~Value, said m q == Some x, said_ok c m q x, said n q == Some x),
                                                 arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                                 domains: (forall u args k : u~Nat, args~List Sort, k~Nat, of_sort c m (Unin u args) (Element k),
                                                           of_sort c n (Unin u args) (Element k))
    ensures bools_refine (conj lm mode c m e1 senv ts) (conj ln mode c n e2 senv ts)
    proof
        match ts
            []        -> auto
            t :: rest ->
                have value_mono lm ln mode c m n e1 e2 senv t
                have conj_mono lm ln mode c m n e1 e2 senv rest

lemma adds_mono lm ln mode c m n e1 e2 senv ts : lm~Lower, ln~Lower, mode~Mode, c~Context, m~Model, n~Model, e1~List (Result Unknown Value),
                                                 e2~List (Result Unknown Value), senv~List Sort, ts~List Term, envs_refine e1 e2,
                                                 lows: (forall f1 f2 s2 u : f1~List (Result Unknown Value), f2~List (Result Unknown Value), s2~List Sort, u~Term, envs_refine f1 f2,
                                                        mode == Unfolding implies refines (lm.value f1 s2 u) (ln.value f2 s2 u)),
                                                 said: (forall q x : q~Asked, x~Value, said m q == Some x, said_ok c m q x, said n q == Some x),
                                                 arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                                 domains: (forall u args k : u~Nat, args~List Sort, k~Nat, of_sort c m (Unin u args) (Element k),
                                                           of_sort c n (Unin u args) (Element k))
    ensures refines (adds lm mode c m e1 senv ts) (adds ln mode c n e2 senv ts)
    proof
        match ts
            []        -> auto
            t :: rest ->
                have value_mono lm ln mode c m n e1 e2 senv t
                have adds_mono lm ln mode c m n e1 e2 senv rest

lemma disj_mono lm ln mode c m n e1 e2 senv ts : lm~Lower, ln~Lower, mode~Mode, c~Context, m~Model, n~Model, e1~List (Result Unknown Value),
                                                 e2~List (Result Unknown Value), senv~List Sort, ts~List Term, envs_refine e1 e2,
                                                 lows: (forall f1 f2 s2 u : f1~List (Result Unknown Value), f2~List (Result Unknown Value), s2~List Sort, u~Term, envs_refine f1 f2,
                                                        mode == Unfolding implies refines (lm.value f1 s2 u) (ln.value f2 s2 u)),
                                                 said: (forall q x : q~Asked, x~Value, said m q == Some x, said_ok c m q x, said n q == Some x),
                                                 arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                                 domains: (forall u args k : u~Nat, args~List Sort, k~Nat, of_sort c m (Unin u args) (Element k),
                                                           of_sort c n (Unin u args) (Element k))
    ensures bools_refine (disj lm mode c m e1 senv ts) (disj ln mode c n e2 senv ts)
    proof
        match ts
            []        -> auto
            t :: rest ->
                have value_mono lm ln mode c m n e1 e2 senv t
                have disj_mono lm ln mode c m n e1 e2 senv rest

# The sort of an application of the `f`-th function is its result sort.
lemma fun_sort_here c senv f args s : c~Context, senv~List Sort, f~Nat, args~List Term, s~Sort,
                                      sort_here c senv (App (Fun f) args) == Ok s
    ensures query_sort c (FunsAt f []) == Some s
    proof
        let sig = term.signature c
        have term.sort_of_app sig senv (Fun f) args
        match term.sorts_of sig senv args
            Ok found -> have term.apply_fun sig f found
            Err _    -> auto

# The sort of a selector applied to `a`, of sort `(d sargs)`, is its field's.
lemma sel_sort_here c senv d k j a sargs e s v : c~Context, senv~List Sort, d~Nat, k~Nat, j~Nat, a~Term, sargs~List Sort,
                                                 e~Nat, s~Sort, v~Value, sort_here c senv a == Ok (Data e sargs),
                                                 sort_here c senv (App (Sel d k j) [a]) == Ok s
    ensures query_sort c (SelAt d k j sargs v) == Some s
    proof
        let sig = term.signature c
        have term.sort_of_app sig senv (Sel d k j) [a]
        have term.sorts_of_cons sig senv a []
        have term.sorts_of_nil sig senv
        have term.apply_sel sig d k j [Data e sargs]

lemma apply_mono lm ln mode c m n e1 e2 senv t h args : lm~Lower, ln~Lower, mode~Mode, c~Context, m~Model, n~Model, e1~List (Result Unknown Value),
                                                        e2~List (Result Unknown Value), senv~List Sort, t~Term, h~Head, args~List Term, envs_refine e1 e2,
                                                        t == App h args,
                                                        lows: (forall f1 f2 s2 u : f1~List (Result Unknown Value), f2~List (Result Unknown Value), s2~List Sort, u~Term, envs_refine f1 f2,
                                                               mode == Unfolding implies refines (lm.value f1 s2 u) (ln.value f2 s2 u)),
                                                        said: (forall q x : q~Asked, x~Value, said m q == Some x, said_ok c m q x, said n q == Some x),
                                                        arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                                        domains: (forall u args k : u~Nat, args~List Sort, k~Nat, of_sort c m (Unin u args) (Element k),
                                                                  of_sort c n (Unin u args) (Element k))
    ensures refines (apply lm mode c m e1 senv t h args) (apply ln mode c n e2 senv t h args)
    proof
        have values_mono lm ln mode c m n e1 e2 senv args
        match h
            Prim op    -> have prim_mono lm ln mode c m n e1 e2 senv t op args
            ConstArr s ->
                match values lm mode c m e1 senv args
                    [Ok x] ->
                        match m.const s x
                            Some k ->
                                have said_refines c m n (ConstAt s x)
                                if m.array_in s k then have arrays s k else auto
                            None   -> auto
                    _      -> auto
            Con _ _ _  -> have known_mono (values lm mode c m e1 senv args) (values ln mode c n e2 senv args)
            Sel d k j  ->
                match (args, values lm mode c m e1 senv args)
                    ([a], [Ok (Constructed l fs)]) ->
                        if k == l
                            auto
                        else
                            match (sort_here c senv a, sort_here c senv t)
                                (Ok (Data e sargs), Ok fs_sort) ->
                                    have sel_sort_here c senv d k j a sargs e fs_sort (Constructed l fs)
                                    have given_sorted c m n fs_sort h (SelAt d k j sargs (Constructed l fs))
                                _                               -> auto
                    _                              -> auto
            Fun f      ->
                let r1 = values lm mode c m e1 senv args
                let r2 = values ln mode c n e2 senv args
                have known_mono r1 r2
                match (mode, term.definition (term.defs c) f, all_known r1, sort_here c senv t)
                    (Unfolding, Some d, _, _) ->
                        if unfolds d
                            have reverse_mono r1 r2 [] []
                            have list.append_nil (list.reverse r1)
                            have list.append_nil (list.reverse r2)
                            have lows (list.reverse r1) (list.reverse r2) (term.binder_env d.params) d.body
                        else
                            auto
                    (_, _, Ok vs, Ok s)       ->
                        have fun_sort_here c senv f args s
                        have given_sorted c m n s (Fun f) (FunsAt f vs)
                    _                         -> auto
            _          -> auto

lemma concat_mono r1 r2 : r1~List (Result Unknown Value), r2~List (Result Unknown Value), envs_refine r1 r2
    ensures lists_refine (concat_all r1) (concat_all r2)
    proof
        match (r1, r2)
            (_ :: xr, _ :: yr) -> have concat_mono xr yr
            _                  -> auto

lemma prim_mono lm ln mode c m n e1 e2 senv t op args : lm~Lower, ln~Lower, mode~Mode, c~Context, m~Model, n~Model, e1~List (Result Unknown Value),
                                                        e2~List (Result Unknown Value), senv~List Sort, t~Term, op~Op, args~List Term, envs_refine e1 e2,
                                                        lows: (forall f1 f2 s2 u : f1~List (Result Unknown Value), f2~List (Result Unknown Value), s2~List Sort, u~Term, envs_refine f1 f2,
                                                               mode == Unfolding implies refines (lm.value f1 s2 u) (ln.value f2 s2 u)),
                                                        said: (forall q x : q~Asked, x~Value, said m q == Some x, said_ok c m q x, said n q == Some x),
                                                        arrays: (forall t k : t~Sort, k~Nat, m.array_in t k, n.array_in t k),
                                                        domains: (forall u args k : u~Nat, args~List Sort, k~Nat, of_sort c m (Unin u args) (Element k),
                                                                  of_sort c n (Unin u args) (Element k))
    ensures refines (prim lm mode c m e1 senv t op args) (prim ln mode c n e2 senv t op args)
    proof
        match (op, args)
            (And, _)                -> have conj_mono lm ln mode c m n e1 e2 senv args
            (Or, _)                 -> have disj_mono lm ln mode c m n e1 e2 senv args
            (Add, _ :: _ :: _ :: _) -> have adds_mono lm ln mode c m n e1 e2 senv args
            (SeqConcat, _)          ->
                have values_mono lm ln mode c m n e1 e2 senv args
                have concat_mono (values lm mode c m e1 senv args) (values ln mode c n e2 senv args)
            (Div, [a, b])           ->
                have value_mono lm ln mode c m n e1 e2 senv a
                have value_mono lm ln mode c m n e1 e2 senv b
                match (value lm mode c m e1 senv a, value lm mode c m e1 senv b)
                    (Ok (Integer x), Ok (Integer 0)) -> have said_refines c m n (DivAt x)
                    _                                -> auto
            (Mod, [a, b])           ->
                have value_mono lm ln mode c m n e1 e2 senv a
                have value_mono lm ln mode c m n e1 e2 senv b
                match (value lm mode c m e1 senv a, value lm mode c m e1 senv b)
                    (Ok (Integer x), Ok (Integer 0)) -> have said_refines c m n (ModAt x)
                    _                                -> auto
            (Select, [a, i])        ->
                have value_mono lm ln mode c m n e1 e2 senv a
                have value_mono lm ln mode c m n e1 e2 senv i
                match (value lm mode c m e1 senv a, value lm mode c m e1 senv i, sort_here c senv a, sort_here c senv t)
                    (Ok (ArrayElem k), Ok j, Ok s, Ok w) ->
                        have said_refines c m n (SelectAt s k j)
                        have given_mono c m n w (Prim Select) (m.select s k j) (n.select s k j)
                    _                                    -> auto
            (Store, [a, i, v])      ->
                have value_mono lm ln mode c m n e1 e2 senv a
                have value_mono lm ln mode c m n e1 e2 senv i
                have value_mono lm ln mode c m n e1 e2 senv v
                match (value lm mode c m e1 senv a, value lm mode c m e1 senv i, value lm mode c m e1 senv v, sort_here c senv t)
                    (Ok (ArrayElem k), Ok j, Ok y, Ok s) ->
                        match m.store s k j y
                            Some l ->
                                have said_refines c m n (StoreAt s k j y)
                                if m.array_in s l then have arrays s l else auto
                            None   -> auto
                    _                                    -> auto
            (MapAdd, [a, b])        ->
                have value_mono lm ln mode c m n e1 e2 senv a
                have value_mono lm ln mode c m n e1 e2 senv b
                match (value lm mode c m e1 senv a, value lm mode c m e1 senv b, sort_here c senv t)
                    (Ok (ArrayElem p), Ok (ArrayElem q), Ok s) ->
                        match m.sum s p q
                            Some l ->
                                have said_refines c m n (SumAt s p q)
                                if m.array_in s l then have arrays s l else auto
                            None   -> auto
                    _                                          -> auto
            (SeqNth, [a, i])        ->
                have value_mono lm ln mode c m n e1 e2 senv a
                have value_mono lm ln mode c m n e1 e2 senv i
                match (value lm mode c m e1 senv a, value lm mode c m e1 senv i, sort_here c senv t)
                    (Ok (Sequence xs), Ok (Integer k), Ok s) ->
                        have given_sorted c m n s (Prim SeqNth) (NthAt s xs k)
                    _                                        -> auto
            (_, [a])                -> have value_mono lm ln mode c m n e1 e2 senv a
            (_, [a, b])             ->
                have value_mono lm ln mode c m n e1 e2 senv a
                have value_mono lm ln mode c m n e1 e2 senv b
            (_, [a, b, d])          ->
                have value_mono lm ln mode c m n e1 e2 senv a
                have value_mono lm ln mode c m n e1 e2 senv b
                have value_mono lm ln mode c m n e1 e2 senv d
            _                       -> auto

lemma refines_ok r1 r2 v : r1~Result Unknown Value, r2~Result Unknown Value, v~Value, refines r1 r2, r1 == Ok v
    ensures r2 == Ok v

lemma eval_is c m t : c~Context, m~Model, t~Term
    ensures eval c m t == (if closed c t then value (level AsGiven c m m.fuel) AsGiven c m [] [] t else Err IllSorted)

# Monotonicity: a definite answer of `eval` in `m` is the answer in every
# model `n` that says what `m` says wherever `m` says something (`said`),
# names as arrays at least the arrays `m` names, and has at least `m`'s
# elements of each uninterpreted sort.
export lemma monotone c m n t v : c~Context, m~Model, n~Model, t~Term, v~Value, eval c m t == Ok v,
                                  said: (forall q x : q~Asked, x~Value, said m q == Some x, said n q == Some x),
                                  arrays: (forall s k : s~Sort, k~Nat, m.array_in s k, n.array_in s k),
                                  domains: (forall u args k : u~Nat, args~List Sort, k~Nat, of_sort c m (Unin u args) (Element k),
                                            of_sort c n (Unin u args) (Element k))
    ensures eval c n t == Ok v
    proof
        have eval_is c m t
        have eval_is c n t
        let r1 = value (level AsGiven c m m.fuel) AsGiven c m [] [] t
        let r2 = value (level AsGiven c n n.fuel) AsGiven c n [] [] t
        have value_mono (level AsGiven c m m.fuel) (level AsGiven c n n.fuel) AsGiven c m n [] [] [] t
        have refines_ok r1 r2 v

# Unfolding at `l` levels in `n` answers wherever unfolding at `k <= l`
# levels in `m` does, and the same, where `n` answers what `m` does
# wherever that is of the sort needed, with `m`'s arrays and domains. Used
# across fuel (`unfolding_more_fuel`), across models at one level
# (`completed_base_refines`) and in one model (`unfolds_within_more`).
lemma levels_more c m n k l : c~Context, m~Model, n~Model, k~Nat, l~Nat, k <= l,
                              said: (forall q x : q~Asked, x~Value, said m q == Some x, said_ok c m q x, said n q == Some x),
                              arrays: (forall s a : s~Sort, a~Nat, m.array_in s a, n.array_in s a),
                              domains: (forall u args e : u~Nat, args~List Sort, e~Nat, of_sort c m (Unin u args) (Element e),
                                        of_sort c n (Unin u args) (Element e))
    ensures forall e1 e2 senv t : e1~List (Result Unknown Value), e2~List (Result Unknown Value), senv~List Sort, t~Term, envs_refine e1 e2
                                  implies refines ((level Unfolding c m k).value e1 senv t) ((level Unfolding c n l).value e2 senv t)
    proof
        if k == 0
            auto
        else
            have levels_more c m n (k - 1) (l - 1)
            let lm = level Unfolding c m (k - 1)
            let ln = level Unfolding c n (l - 1)
            have value_mono lm ln Unfolding c m n e1 e2 senv t

# The same model at two fuels meets `levels_more`' premises.
lemma fuel_said c m p q : c~Context, m~Model, p~Nat, q~Nat
    ensures (forall x y : x~Asked, y~Value, said (with_fuel m p) x == Some y, said_ok c (with_fuel m p) x y, said (with_fuel m q) x == Some y)
        and (forall s a : s~Sort, a~Nat, (with_fuel m p).array_in s a, (with_fuel m q).array_in s a)
        and (forall u args e : u~Nat, args~List Sort, e~Nat, of_sort c (with_fuel m p) (Unin u args) (Element e),
             of_sort c (with_fuel m q) (Unin u args) (Element e))
    proof
        have sorts_fuel c m p
        have sorts_fuel c m q

# Fuel monotonicity: a definite answer of unfolding at some fuel is the
# answer at more fuel.
export lemma unfolding_more_fuel c m t v k l : c~Context, m~Model, t~Term, v~Value, k~Nat, l~Nat, k <= l,
                                               eval_unfolding c (with_fuel m k) t == Ok v
    ensures eval_unfolding c (with_fuel m l) t == Ok v
    proof
        have fuel_said c m k l
        have levels_more c (with_fuel m k) (with_fuel m l) k l
        have sorts_fuel c m k
        have sorts_fuel c m l
        let lm = level Unfolding c (with_fuel m k) k
        let ln = level Unfolding c (with_fuel m l) l
        have value_mono lm ln Unfolding c (with_fuel m k) (with_fuel m l) [] [] [] t
        have refines_ok (value lm Unfolding c (with_fuel m k) [] [] t) (value ln Unfolding c (with_fuel m l) [] [] t) v

# ── In a total model every term has a value ──────────────────────────────────

# Whether each of `rs` is a value of the sort in the same place of `ss`.
fn results_of_sorts c m rs ss -> r : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort, r~Bool
    match (rs, ss)
        ([], [])              -> True
        (Ok v :: rr, s :: sr) -> of_sort c m s v and results_of_sorts c m rr sr
        _                     -> False

lemma all_of_sort_append c m s xs ys : c~Context, m~Model, s~Sort, xs~List Value, ys~List Value, all_of_sort c m s xs,
                                       all_of_sort c m s ys
    ensures all_of_sort c m s (xs ++ ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have all_of_sort_append c m s rest ys

lemma all_of_sort_take c m s n xs : c~Context, m~Model, s~Sort, n~Nat, xs~List Value, all_of_sort c m s xs
    ensures all_of_sort c m s (if n <= len xs then take n xs else xs)
    proof
        match xs
            []        -> auto
            _ :: rest ->
                match n
                    0 -> auto
                    _ -> have all_of_sort_take c m s (n - 1) rest

lemma all_of_sort_drop c m s n xs : c~Context, m~Model, s~Sort, n~Nat, xs~List Value, all_of_sort c m s xs
    ensures all_of_sort c m s (if n <= len xs then drop n xs else [])
    proof
        match xs
            []        -> auto
            _ :: rest ->
                match n
                    0 -> auto
                    _ -> have all_of_sort_drop c m s (n - 1) rest

lemma all_of_sort_nth c m s xs i : c~Context, m~Model, s~Sort, xs~List Value, i~Nat, all_of_sort c m s xs,
                                   i < len xs
    ensures match term.element i xs
        Some x -> of_sort c m s x
        None   -> False
    proof
        match xs
            []        -> auto
            _ :: rest ->
                match i
                    0 -> auto
                    _ -> have all_of_sort_nth c m s rest (i - 1)

lemma results_reverse c m rs ss env senv : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort,
                                           env~List (Result Unknown Value), senv~List Sort, results_of_sorts c m rs ss,
                                           results_of_sorts c m env senv
    ensures results_of_sorts c m (list.reverse rs ++ env) (list.reverse ss ++ senv)
    proof
        match (rs, ss)
            ([], [])           ->
                have len (list.reverse rs) == len rs
                have len (list.reverse ss) == len ss
            (r :: rr, s :: sr) ->
                have list.reverse_cons_append rr r env
                have list.reverse_cons_append sr s senv
                have results_reverse c m rr sr (r :: env) (s :: senv)
            _                  -> auto

# Whether `r` is a value of sort `s`.
fn result_of_sort c m s r -> b : c~Context, m~Model, s~Sort, r~Result Unknown Value, b~Bool
    match r
        Ok v  -> of_sort c m s v
        Err _ -> False

lemma results_nth c m rs ss i : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort, i~Nat,
                                results_of_sorts c m rs ss
    ensures match term.element i ss
        Some s ->
            match term.element i rs
                Some r -> result_of_sort c m s r
                None   -> False
        None   -> True
    proof
        match (rs, ss)
            (_ :: rr, _ :: sr) ->
                match i
                    0 -> auto
                    _ -> have results_nth c m rr sr (i - 1)
            _                  -> auto

lemma all_known_total c m rs ss : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort,
                                  results_of_sorts c m rs ss
    ensures match all_known rs
        Ok vs -> fields_of_sort c m ss vs
        Err _ -> False
    proof
        match (rs, ss)
            (_ :: rr, _ :: sr) -> have all_known_total c m rr sr
            _                  -> auto

lemma fields_reverse c m ss vs acc_s acc_v : c~Context, m~Model, ss~List Sort, vs~List Value, acc_s~List Sort,
                                             acc_v~List Value, fields_of_sort c m ss vs, fields_of_sort c m acc_s acc_v
    ensures fields_of_sort c m (list.reverse ss ++ acc_s) (list.reverse vs ++ acc_v)
    proof
        match (ss, vs)
            (s :: sr, v :: vr) ->
                have list.reverse_cons_append sr s acc_s
                have list.reverse_cons_append vr v acc_v
                have fields_reverse c m sr vr (s :: acc_s) (v :: acc_v)
            _                  ->
                have len (list.reverse ss) == len ss
                have len (list.reverse vs) == len vs

lemma fields_nth c m ss vs j : c~Context, m~Model, ss~List Sort, vs~List Value, j~Nat, fields_of_sort c m ss vs
    ensures match term.element j ss
        Some s ->
            match term.element j vs
                Some x -> of_sort c m s x
                None   -> False
        None   -> True
    proof
        match (ss, vs)
            (_ :: sr, _ :: vr) ->
                match j
                    0 -> auto
                    _ -> have fields_nth c m sr vr (j - 1)
            _                  -> auto

lemma field_sort_nth args fs j : args~List Sort, fs~List term.Field, j~Nat
    ensures match term.element j fs
        Some f -> term.element j (list.map (term.instantiate args) (term.field_sorts fs)) == Some (term.instantiate args f.sort)
        None   -> True
    proof
        match fs
            []        -> auto
            _ :: rest ->
                match j
                    0 -> auto
                    _ -> have field_sort_nth args rest (j - 1)

# The pieces of a `seq.++` whose arguments are sequences of `e`.
lemma concat_total c m e rs ss : c~Context, m~Model, e~Sort, rs~List (Result Unknown Value), ss~List Sort,
                                 results_of_sorts c m rs ss, list.all (\s -> s == Seq e) ss
    ensures match concat_all rs
        Ok xs -> all_of_sort c m e xs
        Err _ -> False
    proof
        match (rs, ss)
            (Ok (Sequence ys) :: rr, _ :: sr) ->
                have concat_total c m e rr sr
                match concat_all rr
                    Ok zs -> have all_of_sort_append c m e ys zs
            (_ :: rr, _ :: sr)                -> have concat_total c m e rr sr
            _                                 -> auto

# Whether each of `ts` has the sort in the same place of `ss`.
fn sorted_each sig senv ts ss -> r : sig~Sig, senv~List Sort, ts~List Term, ss~List Sort, r~Bool
    match (ts, ss)
        ([], [])           -> True
        (t :: tr, s :: sr) -> term.sort_of sig senv t == Ok s and sorted_each sig senv tr sr
        _                  -> False

lemma sorts_of_each sig senv ts ss : sig~Sig, senv~List Sort, ts~List Term, ss~List Sort, term.sorts_of sig senv ts == Ok ss
    ensures sorted_each sig senv ts ss
    proof
        match ts
            []        -> have term.sorts_of_nil sig senv
            t :: rest ->
                have term.sorts_of_cons sig senv t rest
                match (term.sort_of sig senv t, term.sorts_of sig senv rest)
                    (Ok _, Ok more) -> have sorts_of_each sig senv rest more

# In a total model (`total`, `arrays`, `stores`, `lambdas`), every term of
# the context whose variables have values of their sorts has a value of its
# sort. `strict` asks totality of stores only at storable sorts, and of no
# `lambda`, for a term that has no other (`built`: `buildable`'s test).
lemma value_total low strict c m env senv t s : low~Lower, strict~Bool, c~Context, m~Model, env~List (Result Unknown Value), senv~List Sort,
                                                t~Term, s~Sort, results_of_sorts c m env senv,
                                                term.sorts_ok (term.signature c) 0 senv,
                                                term.sort_of (term.signature c) senv t == Ok s,
                                                total: forall r : r~Read, gives c m r,
                                                arrays: (forall s2 a2 b2 i2 x2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, x2~Value,
                                                         gives_select c m s2 a2 i2 and gives_const c m s2 x2 and gives_sum c m s2 a2 b2),
                                                stores: (forall s2 a2 j2 x2 : s2~Sort, a2~Nat, j2~Value, x2~Value,
                                                         not strict or storable (term.signature c) m.domain s2 implies gives_store c m s2 a2 j2 x2),
                                                lambdas: (forall s2 vs2 ss2 xs2 body2 : s2~Sort, vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                                                          not strict implies gives_lambda c m s2 vs2 ss2 xs2 body2),
                                                built: strict implies lambda_free t and stores_normal (term.signature c) m.domain senv t,
                                                free: term.quantifier_free t
    ensures result_of_sort c m s (value low AsGiven c m env senv t)
    proof
        let sig = term.signature c
        match t
            Var i          ->
                have term.sort_of_var sig senv i
                have results_nth c m env senv i
            App h args     ->
                have term.sort_of_app sig senv h args
                match term.sorts_of sig senv args
                    Ok found -> have apply_total low strict c m env senv t h args s found
            Let binds body ->
                have term.sort_of_let sig senv binds body
                match term.sorts_of sig senv (term.bind_terms binds)
                    Ok ss ->
                        have sorts_of_each sig senv (term.bind_terms binds) ss
                        have term.sorts_of_ok c senv (term.bind_terms binds) ss
                        have term.sorts_ok_reverse_append sig ss senv
                        have bound_total low strict c m env senv binds ss
                        let rs = bound low AsGiven c m env senv binds
                        have results_reverse c m rs ss env senv
                        have value_total low strict c m (list.reverse rs ++ env) (list.reverse ss ++ senv) body s
            Lam x xs body  ->
                have term.sort_of_lam sig senv x xs body
                have term.sort_of_lam sig senv b"x" xs body
                have term.sort_of_ok c senv t s
                have all_known_total c m env senv
                match (all_known env, term.sort_of sig (xs :: senv) body)
                    (Ok vs, Ok _) ->
                        have fields_reverse c m senv vs [] []
                        have list.append_nil (list.reverse senv)
                        have list.append_nil (list.reverse vs)
                        have lambdas s vs senv xs body
            All _ _ _      -> auto

lemma apply_total low strict c m env senv t h args s found : low~Lower, strict~Bool, c~Context, m~Model, env~List (Result Unknown Value),
                                                             senv~List Sort, t~Term, h~Head, args~List Term, s~Sort,
                                                             found~List Sort, t == App h args, results_of_sorts c m env senv,
                                                             term.sorts_ok (term.signature c) 0 senv,
                                                             term.sort_of (term.signature c) senv t == Ok s,
                                                             term.sorts_of (term.signature c) senv args == Ok found,
                                                             term.apply_sort (term.signature c) h found == Ok s,
                                                             total: forall r : r~Read, gives c m r,
                                                             arrays: (forall s2 a2 b2 i2 x2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, x2~Value,
                                                                      gives_select c m s2 a2 i2 and gives_const c m s2 x2 and gives_sum c m s2 a2 b2),
                                                             stores: (forall s2 a2 j2 x2 : s2~Sort, a2~Nat, j2~Value, x2~Value,
                                                                      not strict or storable (term.signature c) m.domain s2 implies gives_store c m s2 a2 j2 x2),
                                                             lambdas: (forall s2 vs2 ss2 xs2 body2 : s2~Sort, vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                                                                       not strict implies gives_lambda c m s2 vs2 ss2 xs2 body2),
                                                             built: strict implies lambda_free t and stores_normal (term.signature c) m.domain senv t,
                                                             free: term.quantifier_free t
    ensures result_of_sort c m s (apply low AsGiven c m env senv t h args)
    proof
        let sig = term.signature c
        have sorts_of_each sig senv args found
        have term.sorts_of_ok c senv args found
        have values_total low strict c m env senv args found
        let rs = values low AsGiven c m env senv args
        have all_known_total c m rs found
        match h
            Prim op       -> have prim_total low strict c m env senv t op args s found
            Num n         -> have term.apply_num sig n found
            Boolean b     -> have term.apply_boolean sig b found
            EmptySeq e    -> have term.apply_empty_seq sig e found
            ConstArr a    ->
                have term.apply_const_arr sig a found
                match rs
                    [Ok x] -> have arrays a 0 0 x x
                    _      -> auto
            Con d k cargs ->
                have term.apply_con sig d k cargs found
                have s == Data d cargs
            Is d k        -> have term.apply_is sig d k found
            Sel d k j     ->
                have term.apply_sel sig d k j found
                match (args, rs, found, term.ctor sig d k)
                    ([a], [Ok (Constructed l fs)], [Data _ sargs], Some kc) ->
                        match term.ctor sig d l
                            Some kl ->
                                have fields_nth c m (list.map (term.instantiate sargs) (term.field_sorts kl.fields)) fs j
                                have field_sort_nth sargs kl.fields j
                                have term.sort_of_ok c senv a (Data d sargs)
                                have total (WrongSelAt d k j sargs (Constructed l fs))
                            None    -> auto
                    _                                                       -> auto
            Fun f         ->
                have term.apply_fun sig f found
                match all_known rs
                    Ok vs -> have total (FunAt f vs)

lemma prim_total low strict c m env senv t op args s found : low~Lower, strict~Bool, c~Context, m~Model, env~List (Result Unknown Value),
                                                             senv~List Sort, t~Term, op~Op, args~List Term, s~Sort,
                                                             found~List Sort, t == App (Prim op) args,
                                                             results_of_sorts c m env senv,
                                                             term.sorts_ok (term.signature c) 0 senv,
                                                             term.sort_of (term.signature c) senv t == Ok s,
                                                             sorted_each (term.signature c) senv args found,
                                                             term.sorts_ok (term.signature c) 0 found,
                                                             term.apply_sort (term.signature c) (Prim op) found == Ok s,
                                                             total: forall r : r~Read, gives c m r,
                                                             arrays: (forall s2 a2 b2 i2 x2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, x2~Value,
                                                                      gives_select c m s2 a2 i2 and gives_const c m s2 x2 and gives_sum c m s2 a2 b2),
                                                             stores: (forall s2 a2 j2 x2 : s2~Sort, a2~Nat, j2~Value, x2~Value,
                                                                      not strict or storable (term.signature c) m.domain s2 implies gives_store c m s2 a2 j2 x2),
                                                             lambdas: (forall s2 vs2 ss2 xs2 body2 : s2~Sort, vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                                                                       not strict implies gives_lambda c m s2 vs2 ss2 xs2 body2),
                                                             built: strict implies lambda_free t and stores_normal (term.signature c) m.domain senv t,
                                                             free: term.quantifier_free t
    ensures result_of_sort c m s (prim low AsGiven c m env senv t op args)
    proof
        let sig = term.signature c
        have term.apply_prim sig op found
        have values_total low strict c m env senv args found
        match (op, args, found)
            (And, _, _)                            -> have conj_total low strict c m env senv args found
            (Or, _, _)                             -> have disj_total low strict c m env senv args found
            (Add, _ :: _ :: _ :: _, _)             -> have adds_total low strict c m env senv args found
            (SeqConcat, _, Seq e :: _)             -> have concat_total c m e (values low AsGiven c m env senv args) found
            (Div, [a, b], _)                       ->
                match value low AsGiven c m env senv a
                    Ok (Integer x) -> have total (DivZeroAt x)
                    _              -> auto
            (Mod, [a, b], _)                       ->
                match value low AsGiven c m env senv a
                    Ok (Integer x) -> have total (ModZeroAt x)
                    _              -> auto
            (Select, [a, i], [sa, _])              ->
                have term.sort_of_ok c senv a sa
                match (value low AsGiven c m env senv a, value low AsGiven c m env senv i)
                    (Ok (ArrayElem k), Ok j) -> have arrays sa k k j j
                    _                        -> auto
            (Store, [a, i, v], [sa, _, _])         ->
                have term.sort_of_ok c senv a sa
                match (value low AsGiven c m env senv a, value low AsGiven c m env senv i, value low AsGiven c m env senv v)
                    (Ok (ArrayElem k), Ok j, Ok x) -> have stores sa k j x
                    _                              -> auto
            (MapAdd, [a, b], [sa, _])              ->
                have term.sort_of_ok c senv a sa
                match (value low AsGiven c m env senv a, value low AsGiven c m env senv b)
                    (Ok (ArrayElem p), Ok (ArrayElem q)) -> have arrays s p q (Integer 0) (Integer 0)
                    _                                    -> auto
            (SeqNth, [a, i], [Seq e, _])           ->
                match (value low AsGiven c m env senv a, value low AsGiven c m env senv i)
                    (Ok (Sequence xs), Ok (Integer n)) ->
                        if 0 <= n and n < len xs
                            have all_of_sort_nth c m e xs n
                        else
                            have total (NthOutAt e xs n)
                    _                                  -> auto
            (SeqExtract, [a, i, n], [Seq e, _, _]) ->
                match (value low AsGiven c m env senv a, value low AsGiven c m env senv i, value low AsGiven c m env senv n)
                    (Ok (Sequence xs), Ok (Integer from), Ok (Integer count)) ->
                        if 0 <= from and from < len xs and 0 < count
                            have all_of_sort_drop c m e from xs
                            have all_of_sort_take c m e count (drop from xs)
                        else
                            auto
                    _                                                         -> auto
            _                                      -> auto

lemma values_total low strict c m env senv ts ss : low~Lower, strict~Bool, c~Context, m~Model, env~List (Result Unknown Value), senv~List Sort,
                                                   ts~List Term, ss~List Sort, results_of_sorts c m env senv,
                                                   term.sorts_ok (term.signature c) 0 senv,
                                                   sorted_each (term.signature c) senv ts ss,
                                                   total: forall r : r~Read, gives c m r,
                                                   arrays: (forall s2 a2 b2 i2 x2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, x2~Value,
                                                            gives_select c m s2 a2 i2 and gives_const c m s2 x2 and gives_sum c m s2 a2 b2),
                                                   stores: (forall s2 a2 j2 x2 : s2~Sort, a2~Nat, j2~Value, x2~Value,
                                                            not strict or storable (term.signature c) m.domain s2 implies gives_store c m s2 a2 j2 x2),
                                                   lambdas: (forall s2 vs2 ss2 xs2 body2 : s2~Sort, vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                                                             not strict implies gives_lambda c m s2 vs2 ss2 xs2 body2),
                                                   built: strict implies all_lambda_free ts and all_stores_normal (term.signature c) m.domain senv ts,
                                                   free: term.all_quantifier_free ts
    ensures results_of_sorts c m (values low AsGiven c m env senv ts) ss
    proof
        match (ts, ss)
            (t :: tr, s :: sr) ->
                have value_total low strict c m env senv t s
                have values_total low strict c m env senv tr sr
            _                  -> auto

lemma bound_total low strict c m env senv bs ss : low~Lower, strict~Bool, c~Context, m~Model, env~List (Result Unknown Value), senv~List Sort,
                                                  bs~List (Name, Term), ss~List Sort, results_of_sorts c m env senv,
                                                  term.sorts_ok (term.signature c) 0 senv,
                                                  sorted_each (term.signature c) senv (term.bind_terms bs) ss,
                                                  total: forall r : r~Read, gives c m r,
                                                  arrays: (forall s2 a2 b2 i2 x2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, x2~Value,
                                                           gives_select c m s2 a2 i2 and gives_const c m s2 x2 and gives_sum c m s2 a2 b2),
                                                  stores: (forall s2 a2 j2 x2 : s2~Sort, a2~Nat, j2~Value, x2~Value,
                                                           not strict or storable (term.signature c) m.domain s2 implies gives_store c m s2 a2 j2 x2),
                                                  lambdas: (forall s2 vs2 ss2 xs2 body2 : s2~Sort, vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                                                            not strict implies gives_lambda c m s2 vs2 ss2 xs2 body2),
                                                  built: strict implies binds_lambda_free bs and binds_stores_normal (term.signature c) m.domain senv bs,
                                                  free: term.binds_quantifier_free bs
    ensures results_of_sorts c m (bound low AsGiven c m env senv bs) ss
    proof
        match (bs, ss)
            ((_, t) :: rest, s :: sr) ->
                have value_total low strict c m env senv t s
                have bound_total low strict c m env senv rest sr
            _                         -> auto

lemma conj_total low strict c m env senv ts ss : low~Lower, strict~Bool, c~Context, m~Model, env~List (Result Unknown Value), senv~List Sort,
                                                 ts~List Term, ss~List Sort, results_of_sorts c m env senv,
                                                 term.sorts_ok (term.signature c) 0 senv,
                                                 sorted_each (term.signature c) senv ts ss, list.all (\x -> x == Bool) ss,
                                                 total: forall r : r~Read, gives c m r,
                                                 arrays: (forall s2 a2 b2 i2 x2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, x2~Value,
                                                          gives_select c m s2 a2 i2 and gives_const c m s2 x2 and gives_sum c m s2 a2 b2),
                                                 stores: (forall s2 a2 j2 x2 : s2~Sort, a2~Nat, j2~Value, x2~Value,
                                                          not strict or storable (term.signature c) m.domain s2 implies gives_store c m s2 a2 j2 x2),
                                                 lambdas: (forall s2 vs2 ss2 xs2 body2 : s2~Sort, vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                                                           not strict implies gives_lambda c m s2 vs2 ss2 xs2 body2),
                                                 built: strict implies all_lambda_free ts and all_stores_normal (term.signature c) m.domain senv ts,
                                                 free: term.all_quantifier_free ts
    ensures match conj low AsGiven c m env senv ts
        Ok _  -> True
        Err _ -> False
    proof
        match (ts, ss)
            (t :: tr, s :: sr) ->
                have value_total low strict c m env senv t s
                have conj_total low strict c m env senv tr sr
            _                  -> auto

lemma adds_total low strict c m env senv ts ss : low~Lower, strict~Bool, c~Context, m~Model, env~List (Result Unknown Value), senv~List Sort,
                                                 ts~List Term, ss~List Sort, results_of_sorts c m env senv,
                                                 term.sorts_ok (term.signature c) 0 senv,
                                                 sorted_each (term.signature c) senv ts ss, list.all (\x -> x == Int) ss,
                                                 total: forall r : r~Read, gives c m r,
                                                 arrays: (forall s2 a2 b2 i2 x2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, x2~Value,
                                                          gives_select c m s2 a2 i2 and gives_const c m s2 x2 and gives_sum c m s2 a2 b2),
                                                 stores: (forall s2 a2 j2 x2 : s2~Sort, a2~Nat, j2~Value, x2~Value,
                                                          not strict or storable (term.signature c) m.domain s2 implies gives_store c m s2 a2 j2 x2),
                                                 lambdas: (forall s2 vs2 ss2 xs2 body2 : s2~Sort, vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                                                           not strict implies gives_lambda c m s2 vs2 ss2 xs2 body2),
                                                 built: strict implies all_lambda_free ts and all_stores_normal (term.signature c) m.domain senv ts,
                                                 free: term.all_quantifier_free ts
    ensures match adds low AsGiven c m env senv ts
        Ok (Integer _) -> True
        _              -> False
    proof
        match (ts, ss)
            (t :: tr, s :: sr) ->
                have value_total low strict c m env senv t s
                have adds_total low strict c m env senv tr sr
            _                  -> auto

lemma disj_total low strict c m env senv ts ss : low~Lower, strict~Bool, c~Context, m~Model, env~List (Result Unknown Value), senv~List Sort,
                                                 ts~List Term, ss~List Sort, results_of_sorts c m env senv,
                                                 term.sorts_ok (term.signature c) 0 senv,
                                                 sorted_each (term.signature c) senv ts ss, list.all (\x -> x == Bool) ss,
                                                 total: forall r : r~Read, gives c m r,
                                                 arrays: (forall s2 a2 b2 i2 x2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, x2~Value,
                                                          gives_select c m s2 a2 i2 and gives_const c m s2 x2 and gives_sum c m s2 a2 b2),
                                                 stores: (forall s2 a2 j2 x2 : s2~Sort, a2~Nat, j2~Value, x2~Value,
                                                          not strict or storable (term.signature c) m.domain s2 implies gives_store c m s2 a2 j2 x2),
                                                 lambdas: (forall s2 vs2 ss2 xs2 body2 : s2~Sort, vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                                                           not strict implies gives_lambda c m s2 vs2 ss2 xs2 body2),
                                                 built: strict implies all_lambda_free ts and all_stores_normal (term.signature c) m.domain senv ts,
                                                 free: term.all_quantifier_free ts
    ensures match disj low AsGiven c m env senv ts
        Ok _  -> True
        Err _ -> False
    proof
        match (ts, ss)
            (t :: tr, s :: sr) ->
                have value_total low strict c m env senv t s
                have disj_total low strict c m env senv tr sr
            _                  -> auto

# In a model that answers every read (`gives`) and every array question
# (`arrays_total_at`), every closed term of the context without a `forall`
# in it (`term.quantifier_free`) has a value, of its sort. The array laws and the definitions' equations are not assumed or
# concluded: this is about values existing, not about what they are.
export lemma total_has_value c m t s : c~Context, m~Model, t~Term, s~Sort, term.sort_of (term.signature c) [] t == Ok s,
                                       term.quantifier_free t,
                                       total: forall r : r~Read, gives c m r,
                                       arrays_total: forall s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, j2~Value, x2~Value,
                                       vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                                       arrays_total_at c m s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2
    ensures has_value c m t
    proof
        have totals_select c m
        have totals_store c m
        have totals_lambda c m
        have value_total (level AsGiven c m m.fuel) False c m [] [] t s
        have eval c m t == value (level AsGiven c m m.fuel) AsGiven c m [] [] t

# `arrays_total_at` at every point, in the parts `value_total` asks.
lemma totals_select c m : c~Context, m~Model,
                          arrays_total: forall s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, j2~Value, x2~Value,
                          vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                          arrays_total_at c m s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2
    ensures forall s2 a2 b2 i2 x2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, x2~Value,
                                    gives_select c m s2 a2 i2 and gives_const c m s2 x2 and gives_sum c m s2 a2 b2
    proof
        have arrays_total s2 a2 b2 i2 i2 x2 [] [] Bool (Var 0)

lemma totals_store c m : c~Context, m~Model,
                         arrays_total: forall s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, j2~Value, x2~Value,
                         vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                         arrays_total_at c m s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2
    ensures forall s2 a2 j2 x2 : s2~Sort, a2~Nat, j2~Value, x2~Value, gives_store c m s2 a2 j2 x2
    proof
        have arrays_total s2 a2 a2 j2 j2 x2 [] [] Bool (Var 0)

lemma totals_lambda c m : c~Context, m~Model,
                          arrays_total: forall s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, j2~Value, x2~Value,
                          vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                          arrays_total_at c m s2 a2 b2 i2 j2 x2 vs2 ss2 xs2 body2
    ensures forall s2 vs2 ss2 xs2 body2 : s2~Sort, vs2~List Value, ss2~List Sort, xs2~Sort, body2~Term,
                                          gives_lambda c m s2 vs2 ss2 xs2 body2
    proof
        have arrays_total s2 0 0 (Truth True) (Truth True) (Truth True) vs2 ss2 xs2 body2

# ── Every value is of its term's sort ────────────────────────────────────────

# Whether `r`, if it is a value, is one of sort `s`.
fn ok_of_sort c m s r -> b : c~Context, m~Model, s~Sort, r~Result Unknown Value, b~Bool
    match r
        Ok v  -> of_sort c m s v
        Err _ -> True

# Whether each of `rs` that is a value is one of the sort in the same place
# of `ss`; an error may be anywhere.
fn oks_of_sorts c m rs ss -> r : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort, r~Bool
    match (rs, ss)
        ([], [])           -> True
        (x :: rr, s :: sr) -> ok_of_sort c m s x and oks_of_sorts c m rr sr
        _                  -> False

lemma oks_nth c m rs ss i : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort, i~Nat, oks_of_sorts c m rs ss
    ensures match term.element i ss
        Some s ->
            match term.element i rs
                Some r -> ok_of_sort c m s r
                None   -> False
        None   -> True
    proof
        match (rs, ss)
            (_ :: rr, _ :: sr) ->
                match i
                    0 -> auto
                    _ -> have oks_nth c m rr sr (i - 1)
            _                  -> auto

lemma oks_reverse c m rs ss env senv : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort,
                                       env~List (Result Unknown Value), senv~List Sort, oks_of_sorts c m rs ss,
                                       oks_of_sorts c m env senv
    ensures oks_of_sorts c m (list.reverse rs ++ env) (list.reverse ss ++ senv)
    proof
        match (rs, ss)
            ([], [])           ->
                have len (list.reverse rs) == len rs
                have len (list.reverse ss) == len ss
            (r :: rr, s :: sr) ->
                have list.reverse_cons_append rr r env
                have list.reverse_cons_append sr s senv
                have oks_reverse c m rr sr (r :: env) (s :: senv)
            _                  -> auto

lemma all_known_sorted c m rs ss : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort, oks_of_sorts c m rs ss
    ensures match all_known rs
        Ok vs -> fields_of_sort c m ss vs
        Err _ -> True
    proof
        match (rs, ss)
            (_ :: rr, _ :: sr) -> have all_known_sorted c m rr sr
            _                  -> auto

# The pieces of a `seq.++` whose arguments are sequences of `e`.
lemma concat_sorted c m e rs ss : c~Context, m~Model, e~Sort, rs~List (Result Unknown Value), ss~List Sort,
                                  oks_of_sorts c m rs ss, list.all (\s -> s == Seq e) ss
    ensures match concat_all rs
        Ok xs -> all_of_sort c m e xs
        Err _ -> True
    proof
        match (rs, ss)
            (Ok (Sequence ys) :: rr, _ :: sr) ->
                have concat_sorted c m e rr sr
                match concat_all rr
                    Ok zs -> have all_of_sort_append c m e ys zs
                    Err _ -> auto
            (_ :: rr, _ :: sr)                -> have concat_sorted c m e rr sr
            _                                 -> auto

# A term's value, where it has one, is of the term's sort, in any model, if
# its variables' values are of theirs and, unfolding, the level below's are
# (`lows`): every value is
# built from values of their sorts (the operations' results, by their
# types: `Truth`, `Integer`, a `Constructed` of its fields, a `Sequence` of
# its items), is an `Integer` the model gave for a division by zero (an
# `Int` by `div_zero`'s and `mod_zero`'s types), or is another answer of the
# model, which `given` and `given_array` check against the sort asked.
lemma value_sorted low mode c m env senv t s : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value), senv~List Sort,
                                               t~Term, s~Sort, oks_of_sorts c m env senv,
                                               term.sorts_ok (term.signature c) 0 senv,
                                               term.sort_of (term.signature c) senv t == Ok s,
                                               lows: (forall e2 s2 u r : e2~List (Result Unknown Value), s2~List Sort, u~Term, r~Sort,
                                                      oks_of_sorts c m e2 s2, term.sorts_ok (term.signature c) 0 s2, term.sort_of (term.signature c) s2 u == Ok r,
                                                      mode == Unfolding implies ok_of_sort c m r (low.value e2 s2 u))
    ensures ok_of_sort c m s (value low mode c m env senv t)
    proof
        let sig = term.signature c
        match t
            Var i          ->
                have term.sort_of_var sig senv i
                have oks_nth c m env senv i
            App h args     ->
                have term.sort_of_app sig senv h args
                match term.sorts_of sig senv args
                    Ok found -> have apply_sorted low mode c m env senv t h args s found
            Let binds body ->
                have term.sort_of_let sig senv binds body
                match term.sorts_of sig senv (term.bind_terms binds)
                    Ok ss ->
                        have sorts_of_each sig senv (term.bind_terms binds) ss
                        have term.sorts_of_ok c senv (term.bind_terms binds) ss
                        have term.sorts_ok_reverse_append sig ss senv
                        have bound_sorted low mode c m env senv binds ss
                        let rs = bound low mode c m env senv binds
                        have oks_reverse c m rs ss env senv
                        have value_sorted low mode c m (list.reverse rs ++ env) (list.reverse ss ++ senv) body s
            Lam x xs body  ->
                have term.sort_of_lam sig senv x xs body
            All _ _ _      -> auto

lemma apply_sorted low mode c m env senv t h args s found : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                            senv~List Sort, t~Term, h~Head, args~List Term, s~Sort,
                                                            found~List Sort, t == App h args, oks_of_sorts c m env senv,
                                                            term.sorts_ok (term.signature c) 0 senv,
                                                            term.sort_of (term.signature c) senv t == Ok s,
                                                            term.sorts_of (term.signature c) senv args == Ok found,
                                                            term.apply_sort (term.signature c) h found == Ok s,
                                                            lows: (forall e2 s2 u r : e2~List (Result Unknown Value), s2~List Sort, u~Term, r~Sort,
                                                                   oks_of_sorts c m e2 s2, term.sorts_ok (term.signature c) 0 s2, term.sort_of (term.signature c) s2 u == Ok r,
                                                                   mode == Unfolding implies ok_of_sort c m r (low.value e2 s2 u))
    ensures ok_of_sort c m s (apply low mode c m env senv t h args)
    proof
        let sig = term.signature c
        have sorts_of_each sig senv args found
        have term.sorts_of_ok c senv args found
        have values_sorted low mode c m env senv args found
        let rs = values low mode c m env senv args
        have all_known_sorted c m rs found
        match h
            Prim op       -> have prim_sorted low mode c m env senv t op args s found
            Num n         -> have term.apply_num sig n found
            Boolean b     -> have term.apply_boolean sig b found
            EmptySeq e    -> have term.apply_empty_seq sig e found
            ConstArr a    -> have term.apply_const_arr sig a found
            Con d k cargs ->
                have term.apply_con sig d k cargs found
                have s == Data d cargs
            Is d k        -> have term.apply_is sig d k found
            Sel d k j     ->
                have term.apply_sel sig d k j found
                match (args, rs, found, term.ctor sig d k)
                    ([a], [Ok (Constructed l fs)], [Data _ sargs], Some kc) ->
                        match term.ctor sig d l
                            Some kl ->
                                have fields_nth c m (list.map (term.instantiate sargs) (term.field_sorts kl.fields)) fs j
                                have field_sort_nth sargs kl.fields j
                                have term.sort_of_ok c senv a (Data d sargs)
                            None    -> auto
                    _                                                       -> auto
            Fun f         ->
                have term.apply_fun sig f found
                match (mode, term.definition (term.defs c) f)
                    (Unfolding, Some d) ->
                        have term.definition_listed (term.defs c) f d
                        have term.def_of_context c f d
                        have term.def_ok_def c f d
                        have term.def_fun_params d
                        have term.binder_env_def d.params
                        have term.check_term_def sig (term.binder_env d.params) d.body d.result
                        have oks_reverse c m rs found [] []
                        have list.append_nil (list.reverse rs)
                        have list.append_nil (list.reverse found)
                        have term.sorts_ok_reverse_append sig found []
                        if unfolds d then have lows (list.reverse rs) (term.binder_env d.params) d.body d.result else auto
                    _                   -> auto

lemma prim_sorted low mode c m env senv t op args s found : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                            senv~List Sort, t~Term, op~Op, args~List Term, s~Sort,
                                                            found~List Sort, t == App (Prim op) args,
                                                            oks_of_sorts c m env senv,
                                                            term.sorts_ok (term.signature c) 0 senv,
                                                            term.sort_of (term.signature c) senv t == Ok s,
                                                            sorted_each (term.signature c) senv args found,
                                                            term.sorts_ok (term.signature c) 0 found,
                                                            term.apply_sort (term.signature c) (Prim op) found == Ok s,
                                                            lows: (forall e2 s2 u r : e2~List (Result Unknown Value), s2~List Sort, u~Term, r~Sort,
                                                                   oks_of_sorts c m e2 s2, term.sorts_ok (term.signature c) 0 s2, term.sort_of (term.signature c) s2 u == Ok r,
                                                                   mode == Unfolding implies ok_of_sort c m r (low.value e2 s2 u))
    ensures ok_of_sort c m s (prim low mode c m env senv t op args)
    proof
        let sig = term.signature c
        have term.apply_prim sig op found
        have values_sorted low mode c m env senv args found
        match (op, args, found)
            (SeqConcat, _, Seq e :: _)             -> have concat_sorted c m e (values low mode c m env senv args) found
            (SeqNth, [a, i], [Seq e, _])           ->
                match (value low mode c m env senv a, value low mode c m env senv i)
                    (Ok (Sequence xs), Ok (Integer n)) ->
                        if 0 <= n and n < len xs
                            have all_of_sort_nth c m e xs n
                        else
                            auto
                    _                                  -> auto
            (SeqExtract, [a, i, n], [Seq e, _, _]) ->
                match (value low mode c m env senv a, value low mode c m env senv i, value low mode c m env senv n)
                    (Ok (Sequence xs), Ok (Integer from), Ok (Integer count)) ->
                        if 0 <= from and from < len xs and 0 < count
                            have all_of_sort_drop c m e from xs
                            have all_of_sort_take c m e count (drop from xs)
                        else
                            auto
                    _                                                         -> auto
            _                                      -> auto

lemma values_sorted low mode c m env senv ts ss : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value), senv~List Sort,
                                                  ts~List Term, ss~List Sort, oks_of_sorts c m env senv,
                                                  term.sorts_ok (term.signature c) 0 senv,
                                                  sorted_each (term.signature c) senv ts ss,
                                                  lows: (forall e2 s2 u r : e2~List (Result Unknown Value), s2~List Sort, u~Term, r~Sort,
                                                         oks_of_sorts c m e2 s2, term.sorts_ok (term.signature c) 0 s2, term.sort_of (term.signature c) s2 u == Ok r,
                                                         mode == Unfolding implies ok_of_sort c m r (low.value e2 s2 u))
    ensures oks_of_sorts c m (values low mode c m env senv ts) ss
    proof
        match (ts, ss)
            (t :: tr, s :: sr) ->
                have value_sorted low mode c m env senv t s
                have values_sorted low mode c m env senv tr sr
            _                  -> auto

lemma bound_sorted low mode c m env senv bs ss : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value), senv~List Sort,
                                                 bs~List (Name, Term), ss~List Sort, oks_of_sorts c m env senv,
                                                 term.sorts_ok (term.signature c) 0 senv,
                                                 sorted_each (term.signature c) senv (term.bind_terms bs) ss,
                                                 lows: (forall e2 s2 u r : e2~List (Result Unknown Value), s2~List Sort, u~Term, r~Sort,
                                                        oks_of_sorts c m e2 s2, term.sorts_ok (term.signature c) 0 s2, term.sort_of (term.signature c) s2 u == Ok r,
                                                        mode == Unfolding implies ok_of_sort c m r (low.value e2 s2 u))
    ensures oks_of_sorts c m (bound low mode c m env senv bs) ss
    proof
        match (bs, ss)
            ((_, t) :: rest, s :: sr) ->
                have value_sorted low mode c m env senv t s
                have bound_sorted low mode c m env senv rest sr
            _                         -> auto

# Unfolding at `k` levels gives, where it gives a value, one of the term's
# sort: a definition's body has its result sort (`term.def_of_context`).
lemma levels_sorted c m k : c~Context, m~Model, k~Nat
    ensures forall e2 s2 u r : e2~List (Result Unknown Value), s2~List Sort, u~Term, r~Sort,
                               oks_of_sorts c m e2 s2 and term.sorts_ok (term.signature c) 0 s2
                               and term.sort_of (term.signature c) s2 u == Ok r
                               implies ok_of_sort c m r ((level Unfolding c m k).value e2 s2 u)
    proof
        if k == 0
            auto
        else
            have levels_sorted c m (k - 1)
            have value_sorted (level Unfolding c m (k - 1)) Unfolding c m e2 s2 u r

# A term's value, where `eval` gives one, is of the term's sort, in every
# model. About `eval` only (the meaning, mode `AsGiven`), not
# `eval_unfolding`, which returns a body's value unchecked. "Of its sort"
# is `of_sort`: at a datatype, built by one of its constructors with fields
# of their sorts; at an array sort, only an array the model names
# (`array_in`); at an uninterpreted sort, only an element of the model's
# domain (`in_domain`).
export lemma eval_of_sort c m t s v : c~Context, m~Model, t~Term, s~Sort, v~Value,
                                      term.sort_of (term.signature c) [] t == Ok s, eval c m t == Ok v
    ensures of_sort c m s v
    proof
        have value_sorted (level AsGiven c m m.fuel) AsGiven c m [] [] t s
        have eval c m t == value (level AsGiven c m m.fuel) AsGiven c m [] [] t

# A value of a datatype, where a term of that datatype has one: built by
# one of its constructors, with exactly that constructor's fields.
export lemma eval_constructed c m t d args v : c~Context, m~Model, t~Term, d~Nat, args~List Sort, v~Value,
                                               term.sort_of (term.signature c) [] t == Ok (Data d args),
                                               eval c m t == Ok v
    ensures match v
        Constructed k fs ->
            match term.ctor (term.signature c) d k
                Some con -> len fs == len con.fields
                None     -> False
        _                -> False
    proof
        have eval_of_sort c m t (Data d args) v
        match v
            Constructed k fs ->
                match term.ctor (term.signature c) d k
                    Some con ->
                        have fields_length c m (list.map (term.instantiate args) (term.field_sorts con.fields)) fs
                        have list.len_map (term.instantiate args) (term.field_sorts con.fields)
                        have field_sorts_length con.fields
                    None     -> auto
            _                -> auto

lemma fields_length c m ss vs : c~Context, m~Model, ss~List Sort, vs~List Value, fields_of_sort c m ss vs
    ensures len vs == len ss
    proof
        match (ss, vs)
            (_ :: sr, _ :: vr) -> have fields_length c m sr vr
            _                  -> auto

lemma field_sorts_length fs : fs~List term.Field
    ensures len (term.field_sorts fs) == len fs
    proof
        match fs
            []        -> auto
            _ :: rest -> have field_sorts_length rest

# ── Constructors, testers and selectors ──────────────────────────────────────
# What a constructor's application, a tester and a selector mean, read from
# the value `eval` gives them. `smt.cert`'s datatype steps rest on these and
# on `eval_constructed`.

# A constructor application's value: `Constructed k` of its arguments'
# values, every one of which is a value.
export lemma con_meaning c m d k args xs w : c~Context, m~Model, d~Nat, k~Nat, args~List Sort, xs~List Term, w~Value,
                                             eval c m (App (Con d k args) xs) == Ok w
    ensures match w
        Constructed l vs -> l == k and evals c m xs == list.map (\v -> Ok v) vs
        _                -> False
    proof
        let sig = term.signature c
        let low = level AsGiven c m m.fuel
        have eval_is c m (App (Con d k args) xs)
        have term.sort_of_app sig [] (Con d k args) xs
        have app_value low AsGiven c m [] [] (Con d k args) xs
        have con_apply low AsGiven c m [] [] (App (Con d k args) xs) d k args xs
        match term.sorts_of sig [] xs
            Ok ss ->
                have evals_values c m xs ss
                have closed c (App (Con d k args) xs)
                match all_known (values low AsGiven c m [] [] xs)
                    Ok vs -> have all_known_oks (values low AsGiven c m [] [] xs) vs
            Err _ -> have not (closed c (App (Con d k args) xs))

# A tester's value: whether its argument's value was built by the tester's
# constructor.
export lemma is_meaning c m d l a w : c~Context, m~Model, d~Nat, l~Nat, a~Term, w~Value,
                                      eval c m (App (Is d l) [a]) == Ok w
    ensures match eval c m a
        Ok (Constructed k _) -> w == Truth (l == k)
        _                    -> False
    proof
        let sig = term.signature c
        have eval_is c m (App (Is d l) [a])
        have eval_is c m a
        have term.sort_of_app sig [] (Is d l) [a]
        have term.sorts_of_cons sig [] a []
        have term.sorts_of_nil sig []
        have app_value (level AsGiven c m m.fuel) AsGiven c m [] [] (Is d l) [a]
        have is_apply (level AsGiven c m m.fuel) AsGiven c m [] [] (App (Is d l) [a]) d l a
        match term.sort_of sig [] a
            Ok _  ->
                have closed c a
                have values (level AsGiven c m m.fuel) AsGiven c m [] [] [a]
                    == [value (level AsGiven c m m.fuel) AsGiven c m [] [] a]
            Err _ -> have not (closed c (App (Is d l) [a]))

# A selector's value at its own constructor's value: the field. (At
# another constructor's, it is `wrong_sel`'s, of which nothing is said.)
export lemma sel_meaning c m d k j a w : c~Context, m~Model, d~Nat, k~Nat, j~Nat, a~Term, w~Value,
                                         eval c m (App (Sel d k j) [a]) == Ok w
    ensures match eval c m a
        Ok (Constructed l fs) -> l == k implies term.element j fs == Some w
        _                     -> False
    proof
        let sig = term.signature c
        have eval_is c m (App (Sel d k j) [a])
        have eval_is c m a
        have term.sort_of_app sig [] (Sel d k j) [a]
        have term.sorts_of_cons sig [] a []
        have term.sorts_of_nil sig []
        have app_value (level AsGiven c m m.fuel) AsGiven c m [] [] (Sel d k j) [a]
        have sel_apply (level AsGiven c m m.fuel) AsGiven c m [] [] (App (Sel d k j) [a]) d k j a
        match term.sort_of sig [] a
            Ok _  ->
                have closed c a
                have values (level AsGiven c m m.fuel) AsGiven c m [] [] [a]
                    == [value (level AsGiven c m m.fuel) AsGiven c m [] [] a]
            Err _ -> have not (closed c (App (Sel d k j) [a]))

# One step of evaluating a constructor's application, a tester's and a
# selector's (at its own constructor's value), for any `low`.
lemma con_apply low mode c m env senv t d k args xs : low~Lower, mode~Mode, c~Context, m~Model,
                                                      env~List (Result Unknown Value), senv~List Sort, t~Term, d~Nat,
                                                      k~Nat, args~List Sort, xs~List Term
    ensures apply low mode c m env senv t (Con d k args) xs
        == match all_known (values low mode c m env senv xs)
            Ok vs -> Ok (Constructed k vs)
            Err e -> Err e

lemma is_apply low mode c m env senv t d l a : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                               senv~List Sort, t~Term, d~Nat, l~Nat, a~Term
    ensures apply low mode c m env senv t (Is d l) [a]
        == match value low mode c m env senv a
            Ok (Constructed k _) -> Ok (Truth (l == k))
            Ok _                 -> Err IllSorted
            Err e                -> Err e

lemma sel_apply low mode c m env senv t d k j a : low~Lower, mode~Mode, c~Context, m~Model,
                                                  env~List (Result Unknown Value), senv~List Sort, t~Term, d~Nat, k~Nat,
                                                  j~Nat, a~Term
    ensures match value low mode c m env senv a
        Ok (Constructed l fs) ->
            l == k
                implies apply low mode c m env senv t (Sel d k j) [a]
                    == match term.element j fs
                        Some x -> Ok x
                        None   -> Err IllSorted
        Ok _                  -> apply low mode c m env senv t (Sel d k j) [a] == Err IllSorted
        Err e                 -> apply low mode c m env senv t (Sel d k j) [a] == Err e

# Results `all_known` gives values of: those values.
lemma all_known_oks rs vs : rs~List (Result Unknown Value), vs~List Value, all_known rs == Ok vs
    ensures rs == list.map (\v -> Ok v) vs
    proof
        match rs
            []           -> auto
            Ok v :: rest ->
                match all_known rest
                    Ok ws -> have all_known_oks rest ws
                    Err _ -> auto
            Err _ :: _   -> auto

# What `has_value` is, for other modules (its body is sealed there).
export lemma has_value_def c m t : c~Context, m~Model, t~Term
    ensures has_value c m t
        == match (term.sort_of (term.signature c) [] t, eval c m t)
            (Ok s, Ok v) -> of_sort c m s v
            _            -> False

# ── Every definition's equation is an axiom of the context ───────────────────

# The parameters of a binder list, `Var (k - 1)` … `Var 0`, have its sorts,
# in order.
lemma params_sorted sig ss e : sig~Sig, ss~List Sort, e~List Sort
    ensures term.sorts_of sig (list.reverse ss ++ e) (params_from (len ss)) == Ok ss
    proof
        match ss
            []        -> have term.sorts_of_nil sig e
            x :: rest ->
                let env = list.reverse rest ++ (x :: e)
                have list.reverse_cons_append rest x e
                have len (list.reverse rest) == len rest
                have list.drop_append (list.reverse rest) (x :: e)
                have term.sort_of_var sig env (len rest)
                have params_sorted sig rest (x :: e)
                have term.sorts_of_cons sig env (Var (len rest)) (params_from (len rest))

# The equation of a definition of `c` is well-sorted in `c`: `holds_at`
# asks it at values, and is false of an axiom that isn't.
export lemma definition_axiom_ok c n d : c~Context, n~Nat, d~Def, contains (term.defs c) (n, d)
    ensures term.axiom_ok c (definition_axiom n d)
    proof
        let sig = term.signature c
        let env = term.binder_env d.params
        let ss = term.var_sorts d.params
        let ps = params_from (len d.params)
        let lhs = App (Fun n) ps
        have term.def_of_context c n d
        have term.def_ok_def c n d
        have term.def_fun_params d
        have term.axiom_ok_def c (definition_axiom n d)
        have term.binder_env_def d.params
        have term.var_sorts_length d.params
        have params_sorted sig ss []
        have list.append_nil (list.reverse ss)
        have term.check_term_def sig env d.body d.result
        have term.check_term_def sig env (App (Prim Eq) [lhs, d.body]) Bool
        have term.sort_of_app sig env (Prim Eq) [lhs, d.body]
        have term.sorts_of_cons sig env lhs [d.body]
        have term.sorts_of_cons sig env d.body []
        have term.sorts_of_nil sig env
        have term.sort_of_app sig env (Fun n) ps
        have term.apply_fun sig n ss
        have term.apply_prim sig Eq [d.result, d.result]

# Every definition's equation is an axiom of the context, all at once.
export lemma definitions_ok c : c~Context
    ensures forall n d : n~Nat, d~Def, contains (term.defs c) (n, d), term.axiom_ok c (definition_axiom n d)
    proof
        have definition_axiom_ok c n d

# ── `before` is a strict total order ─────────────────────────────────────────
# What normal forms rest on (#308's reading): `before` never
# holds of a value and itself, chains, and orders every two different
# values. `before` is private, and so are these: they are for this
# module's proofs about normal forms.

lemma before_irreflexive a : a~Value
    ensures not (before a a)
    proof
        match a
            Sequence xs      -> have all_before_irreflexive xs
            Constructed _ xs -> have all_before_irreflexive xs
            _                -> auto

lemma all_before_irreflexive xs : xs~List Value
    ensures not (all_before xs xs)
    proof
        match xs
            []        -> auto
            x :: rest ->
                have before_irreflexive x
                have all_before_irreflexive rest

lemma before_transitive a b d : a~Value, b~Value, d~Value, before a b, before b d
    ensures before a d
    proof
        match (a, b, d)
            (Sequence xs, Sequence ys, Sequence zs)                -> have all_before_transitive xs ys zs
            (Constructed k xs, Constructed l ys, Constructed j zs) ->
                if k == l and l == j then have all_before_transitive xs ys zs else auto
            _                                                      -> auto

lemma all_before_transitive xs ys zs : xs~List Value, ys~List Value, zs~List Value, all_before xs ys, all_before ys zs
    ensures all_before xs zs
    proof
        match (xs, ys, zs)
            (x :: xr, y :: yr, z :: zr) ->
                if before x y and before y z
                    have before_transitive x y z
                else if x == y and y == z
                    have all_before_transitive xr yr zr
                else
                    auto
            _                           -> auto

lemma before_total a b : a~Value, b~Value, a != b
    ensures before a b or before b a
    proof
        match (a, b)
            (Sequence xs, Sequence ys)           -> have all_before_total xs ys
            (Constructed _ xs, Constructed _ ys) -> if xs != ys then have all_before_total xs ys else auto
            _                                    -> auto

lemma all_before_total xs ys : xs~List Value, ys~List Value, xs != ys
    ensures all_before xs ys or all_before ys xs
    proof
        match (xs, ys)
            (x :: xr, y :: yr) -> if x == y then have all_before_total xr yr else have before_total x y
            _                  -> auto

# ── The normal forms satisfy the array laws ─────────────────────────────────

# `decode` reads back what `code` wrote: the bytes first, then the number.

lemma read_nat_bytes n rest : n~Nat, rest~List Nat
    ensures read_nat (nat_bytes n ++ rest) == Some (n, rest)
    proof
        decreasing n
        if n < 128
            auto
        else
            have read_nat_bytes (n / 128) rest

lemma read_value_bytes v rest : v~Value, rest~List Nat
    ensures read_value (value_bytes v ++ rest) == Some (v, rest)
    proof
        decreasing value_size v
        match v
            Truth _          -> auto
            Integer n        ->
                if n >= 0
                    have read_nat_bytes n rest
                else
                    have read_nat_bytes (0 - n) rest
            Sequence xs      ->
                have list.append_assoc (nat_bytes (len xs)) (values_bytes xs) rest
                have read_nat_bytes (len xs) (values_bytes xs ++ rest)
                have read_values_bytes xs rest
            Constructed k fs ->
                have list.append_assoc (nat_bytes (len fs)) (values_bytes fs) rest
                have list.append_assoc (nat_bytes k) (nat_bytes (len fs) ++ values_bytes fs) rest
                let tail = values_bytes fs ++ rest
                let after = nat_bytes (len fs) ++ tail
                have list.append_assoc (nat_bytes k) (nat_bytes (len fs)) (values_bytes fs)
                have read_nat_bytes k after
                have read_nat_bytes (len fs) tail
                have read_values_bytes fs rest
            Element n        -> have read_nat_bytes n rest
            ArrayElem k      -> have read_nat_bytes k rest

lemma read_values_bytes vs rest : vs~List Value, rest~List Nat
    ensures read_values (len vs) (values_bytes vs ++ rest) == Some (vs, rest)
    proof
        decreasing values_size vs
        match vs
            []        -> auto
            v :: more ->
                have list.append_assoc (value_bytes v) (values_bytes more) rest
                have read_value_bytes v (values_bytes more ++ rest)
                have read_values_bytes more rest

lemma read_stores_bytes st rest : st~List (Value, Value), rest~List Nat
    ensures read_stores (len st) (stores_bytes st ++ rest) == Some (st, rest)
    proof
        match st
            []             -> auto
            (j, x) :: more ->
                let after = stores_bytes more ++ rest
                have list.append_assoc (value_bytes j) (value_bytes x) (stores_bytes more)
                have list.append_assoc (value_bytes j) (value_bytes x ++ stores_bytes more) rest
                have list.append_assoc (value_bytes x) (stores_bytes more) rest
                have read_value_bytes j (value_bytes x ++ after)
                have read_value_bytes x after
                have read_stores_bytes more rest

lemma read_form_bytes f : f~Form
    ensures read_form (form_bytes f) == Some (f, [])
    proof
        let after = stores_bytes f.stores
        have list.append_assoc (value_bytes f.base) (nat_bytes (len f.stores)) after
        have list.append_nil after
        have read_value_bytes f.base (nat_bytes (len f.stores) ++ after)
        have read_nat_bytes (len f.stores) after
        have read_stores_bytes f.stores []

lemma bytes_small_append xs ys : xs~List Nat, ys~List Nat, list.all (\d -> d < 256) xs, list.all (\d -> d < 256) ys
    ensures list.all (\d -> d < 256) (xs ++ ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have bytes_small_append rest ys

lemma nat_bytes_small n : n~Nat
    ensures list.all (\d -> d < 256) (nat_bytes n)
    proof
        decreasing n
        if n < 128 then auto else have nat_bytes_small (n / 128)

lemma value_bytes_small v : v~Value
    ensures list.all (\d -> d < 256) (value_bytes v)
    proof
        decreasing value_size v
        match v
            Truth _          -> auto
            Integer n        -> if n >= 0 then have nat_bytes_small n else have nat_bytes_small (0 - n)
            Sequence xs      ->
                have nat_bytes_small (len xs)
                have values_bytes_small xs
                have bytes_small_append (nat_bytes (len xs)) (values_bytes xs)
            Constructed k fs ->
                have nat_bytes_small k
                have nat_bytes_small (len fs)
                have values_bytes_small fs
                have bytes_small_append (nat_bytes k) (nat_bytes (len fs))
                have bytes_small_append (nat_bytes k ++ nat_bytes (len fs)) (values_bytes fs)
            Element n        -> have nat_bytes_small n
            ArrayElem k      -> have nat_bytes_small k

lemma values_bytes_small vs : vs~List Value
    ensures list.all (\d -> d < 256) (values_bytes vs)
    proof
        decreasing values_size vs
        match vs
            []        -> auto
            v :: more ->
                have value_bytes_small v
                have values_bytes_small more
                have bytes_small_append (value_bytes v) (values_bytes more)

lemma stores_bytes_small st : st~List (Value, Value)
    ensures list.all (\d -> d < 256) (stores_bytes st)
    proof
        match st
            []             -> auto
            (j, x) :: more ->
                have value_bytes_small j
                have value_bytes_small x
                have stores_bytes_small more
                have bytes_small_append (value_bytes j) (value_bytes x)
                have bytes_small_append (value_bytes j ++ value_bytes x) (stores_bytes more)

lemma form_bytes_small f : f~Form
    ensures list.all (\d -> d < 256) (form_bytes f)
    proof
        have value_bytes_small f.base
        have nat_bytes_small (len f.stores)
        have stores_bytes_small f.stores
        have bytes_small_append (value_bytes f.base) (nat_bytes (len f.stores))
        have bytes_small_append (value_bytes f.base ++ nat_bytes (len f.stores)) (stores_bytes f.stores)

lemma digits_acc n acc : n~Nat, acc~List Nat
    ensures digits_of n acc == digits_of n [] ++ acc
    proof
        decreasing n
        if n == 0
            auto
        else
            have digits_acc (n / 256) (n % 256 :: acc)
            have digits_acc (n / 256) [n % 256]
            have list.append_assoc (digits_of (n / 256) []) [n % 256] acc

lemma digits_number ds acc : ds~List Nat, acc~Nat, list.all (\d -> d < 256) ds, acc > 0
    ensures digits_of (number_of ds acc) [] == digits_of acc [] ++ ds
    proof
        match ds
            []        -> have list.append_nil (digits_of acc [])
            d :: rest ->
                have digits_number rest (acc * 256 + d)
                have digits_acc acc [d]
                have (acc * 256 + d) % 256 == d
                have list.append_assoc (digits_of acc []) [d] rest

lemma decode_code f : f~Form
    ensures decode (code f) == Some f
    proof
        have form_bytes_small f
        have digits_number (form_bytes f) 1
        have read_form_bytes f

# An array number written in a form is less than the form's number.

lemma number_append ds es acc : ds~List Nat, es~List Nat, acc~Nat
    ensures number_of (ds ++ es) acc == number_of es (number_of ds acc)
    proof
        match ds
            []        -> auto
            d :: rest -> have number_append rest es (acc * 256 + d)

lemma number_at_least ds acc : ds~List Nat, acc~Nat
    ensures number_of ds acc >= acc
    proof
        match ds
            []        -> auto
            d :: rest -> have number_at_least rest (acc * 256 + d)

lemma number_nat_bytes k acc : k~Nat, acc~Nat, acc >= 1
    ensures number_of (nat_bytes k) acc > k * acc
    proof
        decreasing k
        if k < 128
            auto
        else
            let a = acc * 256 + 128 + k % 128
            let q = k / 128
            have number_nat_bytes q a
            have nat_bytes k == (128 + k % 128) :: nat_bytes q
            have number_of ((128 + k % 128) :: nat_bytes q) acc == number_of (nat_bytes q) (acc * 256 + (128 + k % 128))

# Whether every array number written in `v` is less than `b`.
fn arrays_below v b -> r : v~Value, b~Nat, r~Bool
    decreasing value_size v
    match v
        Sequence xs      -> all_arrays_below xs b
        Constructed _ fs -> all_arrays_below fs b
        ArrayElem k      -> k < b
        _                -> True

fn all_arrays_below vs b -> r : vs~List Value, b~Nat, r~Bool
    decreasing values_size vs
    match vs
        []        -> True
        v :: rest -> arrays_below v b and all_arrays_below rest b

lemma inner_below v es acc : v~Value, es~List Nat, acc~Nat, acc >= 1
    ensures arrays_below v (number_of (value_bytes v ++ es) acc)
    proof
        decreasing value_size v
        match v
            Sequence xs      ->
                let head = 2 :: nat_bytes (len xs)
                have value_bytes v == head ++ values_bytes xs
                have list.append_assoc head (values_bytes xs) es
                have number_append head (values_bytes xs ++ es) acc
                have number_at_least head acc
                have all_inner_below xs es (number_of head acc)
            Constructed k fs ->
                let head = 3 :: nat_bytes k ++ nat_bytes (len fs)
                have list.append_assoc head (values_bytes fs) es
                have number_append head (values_bytes fs ++ es) acc
                have number_at_least head acc
                have all_inner_below fs es (number_of head acc)
            ArrayElem k      ->
                have value_bytes v == 5 :: nat_bytes k
                have number_append (5 :: nat_bytes k) es acc
                have number_nat_bytes k (acc * 256 + 5)
                have number_at_least es (number_of (nat_bytes k) (acc * 256 + 5))
            _                -> auto

lemma all_inner_below vs es acc : vs~List Value, es~List Nat, acc~Nat, acc >= 1
    ensures all_arrays_below vs (number_of (values_bytes vs ++ es) acc)
    proof
        decreasing values_size vs
        match vs
            []        -> auto
            v :: rest ->
                have list.append_assoc (value_bytes v) (values_bytes rest) es
                have inner_below v (values_bytes rest ++ es) acc
                have number_append (value_bytes v) (values_bytes rest ++ es) acc
                have number_at_least (value_bytes v) acc
                have all_inner_below rest es (number_of (value_bytes v) acc)

fn stores_below st b -> r : st~List (Value, Value), b~Nat, r~Bool
    match st
        []             -> True
        (j, x) :: rest -> arrays_below j b and arrays_below x b and stores_below rest b

lemma stores_inner_below st es acc : st~List (Value, Value), es~List Nat, acc~Nat, acc >= 1
    ensures stores_below st (number_of (stores_bytes st ++ es) acc)
    proof
        match st
            []             -> auto
            (j, x) :: rest ->
                let after = stores_bytes rest ++ es
                have list.append_assoc (value_bytes j) (value_bytes x) (stores_bytes rest)
                have list.append_assoc (value_bytes j) (value_bytes x ++ stores_bytes rest) es
                have list.append_assoc (value_bytes x) (stores_bytes rest) es
                have inner_below j (value_bytes x ++ after) acc
                let aj = number_of (value_bytes j) acc
                have number_append (value_bytes j) (value_bytes x ++ after) acc
                have number_at_least (value_bytes j) acc
                have inner_below x after aj
                have number_append (value_bytes x) after aj
                have number_at_least (value_bytes x) aj
                have stores_inner_below rest es (number_of (value_bytes x) aj)

# The arrays written in a form number less than it.
lemma form_below f : f~Form
    ensures arrays_below f.base (code f) and stores_below f.stores (code f)
    proof
        let n = nat_bytes (len f.stores)
        let st = stores_bytes f.stores
        have list.append_assoc (value_bytes f.base) n st
        have inner_below f.base (n ++ st) 1
        have number_append (value_bytes f.base ++ n) st 1
        have number_at_least (value_bytes f.base ++ n) 1
        have list.append_nil st
        have stores_inner_below f.stores [] (number_of (value_bytes f.base ++ n) 1)

# Normalizing stores keeps what they read.

lemma read_insert j x st b i : j~Value, x~Value, st~List (Value, Value), b~Value, i~Value
    ensures read_stores_at (insert_store j x st) b i == (if i == j then x else read_stores_at st b i)
    proof
        match st
            []             -> auto
            (k, y) :: rest -> if j == k or before j k then auto else have read_insert j x rest b i

lemma read_sort st b i : st~List (Value, Value), b~Value, i~Value
    ensures read_stores_at (sort_stores st) b i == read_stores_at st b i
    proof
        match st
            []             -> auto
            (j, x) :: rest ->
                have read_insert j x (sort_stores rest) b i
                have read_sort rest b i

lemma sorted_skip j x k y more : j~Value, x~Value, k~Value, y~Value, more~List (Value, Value),
                                 sorted_stores ((j, x) :: (k, y) :: more)
    ensures sorted_stores ((j, x) :: more) and sorted_stores ((k, y) :: more)
    proof
        match more
            []          -> auto
            (l, _) :: _ -> have before_transitive j k l

# A sorted list has no other store at its first index.
lemma sorted_head_absent j x rest b : j~Value, x~Value, rest~List (Value, Value), b~Value, sorted_stores ((j, x) :: rest)
    ensures read_stores_at rest b j == b
    proof
        match rest
            []             -> auto
            (k, y) :: more ->
                have before_irreflexive j
                have sorted_skip j x k y more
                have sorted_head_absent j x more b

lemma sorted_tail j x rest : j~Value, x~Value, rest~List (Value, Value), sorted_stores ((j, x) :: rest)
    ensures sorted_stores rest
    proof
        match rest
            []     -> auto
            _ :: _ -> auto

lemma read_drop b st i : b~Value, st~List (Value, Value), i~Value, sorted_stores st
    ensures read_stores_at (drop_base b st) b i == read_stores_at st b i
    proof
        match st
            []             -> auto
            (j, x) :: rest ->
                have sorted_tail j x rest
                have read_drop b rest i
                have sorted_head_absent j x rest b
                have read_drop b rest j

# Every store of `drop_base b st` is after `j`, if every store of `st` is.
fn all_after j st -> r : j~Value, st~List (Value, Value), r~Bool
    match st
        []             -> True
        (k, _) :: rest -> before j k and all_after j rest

lemma sorted_all_after j x rest : j~Value, x~Value, rest~List (Value, Value), sorted_stores ((j, x) :: rest)
    ensures all_after j rest
    proof
        match rest
            []             -> auto
            (k, y) :: more ->
                have sorted_skip j x k y more
                have sorted_all_after j x more

lemma after_sorted j x rest : j~Value, x~Value, rest~List (Value, Value), all_after j rest, sorted_stores rest
    ensures sorted_stores ((j, x) :: rest)
    proof
        match rest
            []     -> auto
            _ :: _ -> auto

lemma drop_all_after j b st : j~Value, b~Value, st~List (Value, Value), all_after j st
    ensures all_after j (drop_base b st)
    proof
        match st
            []        -> auto
            _ :: rest -> have drop_all_after j b rest

lemma sorted_drop b st : b~Value, st~List (Value, Value), sorted_stores st
    ensures sorted_stores (drop_base b st) and no_store_of b (drop_base b st)
    proof
        match st
            []             -> auto
            (j, x) :: rest ->
                have sorted_tail j x rest
                have sorted_drop b rest
                have sorted_all_after j x rest
                have drop_all_after j b rest
                have after_sorted j x (drop_base b rest)

lemma insert_all_after k j x st : k~Value, j~Value, x~Value, st~List (Value, Value), all_after k st, before k j
    ensures all_after k (insert_store j x st)
    proof
        match st
            []        -> auto
            _ :: rest -> have insert_all_after k j x rest

lemma sorted_insert j x st : j~Value, x~Value, st~List (Value, Value), sorted_stores st
    ensures sorted_stores (insert_store j x st)
    proof
        match st
            []             -> auto
            (k, y) :: rest ->
                have sorted_tail k y rest
                have sorted_all_after k y rest
                if j == k
                    have after_sorted j x rest
                else if before j k
                    auto
                else
                    have before_total j k
                    have sorted_insert j x rest
                    have insert_all_after k j x rest
                    have after_sorted k y (insert_store j x rest)

lemma sorted_sort st : st~List (Value, Value)
    ensures sorted_stores (sort_stores st)
    proof
        match st
            []             -> auto
            (j, x) :: rest ->
                have sorted_sort rest
                have sorted_insert j x (sort_stores rest)

# At a listed index sort.

lemma sorted_after e rest : e~Value, rest~List Value, list.sorted_by before (e :: rest)
    ensures list.all (\x -> before e x) rest and list.sorted_by before rest
    proof
        match rest
            []        -> auto
            f :: more ->
                match more
                    []     -> auto
                    g :: _ ->
                        have before_transitive e f g
                        have sorted_after e (g :: drop 1 more)
                        have sorted_after f more

lemma after_absent p es : p~Value, es~List Value, list.all (\x -> before p x) es
    ensures not (contains es p)
    proof
        match es
            []        -> auto
            _ :: rest ->
                have before_irreflexive p
                have after_absent p rest

lemma listed_absent es st base a j : es~List Value, st~List (Value, Value), base~Value, a~Value, j~Value,
                                     not (contains es j)
    ensures read_stores_at (listed_stores es st base a) a j == a
    proof
        match es
            []        -> auto
            _ :: rest -> have listed_absent rest st base a j

lemma listed_read es st base a j : es~List Value, st~List (Value, Value), base~Value, a~Value, j~Value,
                                   list.sorted_by before es, contains es j
    ensures read_stores_at (listed_stores es st base a) a j == read_stores_at st base j
    proof
        match es
            []        -> auto
            e :: rest ->
                have sorted_after e rest
                if e == j
                    have after_absent e rest
                    have listed_absent rest st base a j
                else
                    have listed_read rest st base a j

lemma listed_after p es st base a : p~Value, es~List Value, st~List (Value, Value), base~Value, a~Value, list.all (\x -> before p x) es
    ensures all_after p (listed_stores es st base a)
    proof
        match es
            []        -> auto
            _ :: rest -> have listed_after p rest st base a

lemma listed_canonical es st base a : es~List Value, st~List (Value, Value), base~Value, a~Value, list.sorted_by before es
    ensures sorted_stores (listed_stores es st base a) and no_store_of a (listed_stores es st base a)
        and all_listed es (listed_stores es st base a)
    proof
        match es
            []        -> auto
            e :: rest ->
                have sorted_after e rest
                have listed_canonical rest st base a
                have listed_after e rest st base a
                have after_sorted e (read_stores_at st base e) (listed_stores rest st base a)
                have all_listed_grow e rest (listed_stores rest st base a)

lemma all_listed_grow e es st : e~Value, es~List Value, st~List (Value, Value), all_listed es st
    ensures all_listed (e :: es) st
    proof
        match st
            []        -> auto
            _ :: rest -> have all_listed_grow e es rest

lemma elements_sorted k count : k~Nat, count~Nat
    ensures list.sorted_by before (elements_from k count)
    proof
        decreasing count
        if count <= 1 then auto else have elements_sorted (k + 1) (count - 1)

lemma listed_sorted sig dom i es : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, es~List Value, index_kind sig dom i == Listed es
    ensures list.sorted_by before es
    proof
        match i
            Unin u args ->
                match dom u args
                    UpTo n -> have elements_sorted 0 (n + 1)
                    _      -> auto
            _           -> auto

# Whether `j` is an index the normal form at `i` speaks for: every value
# at an index sort that isn't listed, else one of the listed ones.
fn indexed sig dom i j -> r : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, j~Value, r~Bool
    match index_kind sig dom i
        Listed es -> contains es j
        _         -> True

lemma normalize_ok sig dom i base stores f j : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, base~Value,
                                               stores~List (Value, Value), f~Form, j~Value,
                                               normalize sig dom i base stores == Some f
    ensures canonical sig dom i f.base f.stores
        and (indexed sig dom i j implies read_stores_at f.stores f.base j == read_stores_at stores base j)
    proof
        match index_kind sig dom i
            Listed es ->
                have listed_sorted sig dom i es
                match es
                    first :: others ->
                        let a = read_stores_at stores base first
                        have sorted_after first others
                        have listed_canonical others stores base a
                        have after_absent first others
                        have listed_absent others stores base a first
                        if contains others j then have listed_read others stores base a j else auto
                    []              -> auto
            Unbounded ->
                have sorted_sort stores
                have sorted_drop base (sort_stores stores)
                have read_drop base (sort_stores stores) j
                have read_sort stores base j
            Opaque    -> auto

lemma elements_has k count n : k~Nat, count~Nat, n~Nat, k <= n, n < k + count
    ensures contains (elements_from k count) (Element n)
    proof
        decreasing count
        if n == k then auto else have elements_has (k + 1) (count - 1) n

# An index of its sort is one the normal forms speak for.
lemma index_indexed c m i j : c~Context, m~Model, i~Sort, j~Value, of_sort c m i j
    ensures indexed (term.signature c) m.domain i j
    proof
        match (i, j)
            (Unin u args, Element n) ->
                match m.domain u args
                    UpTo k -> if k < LISTED then have elements_has 0 (k + 1) n else auto
                    _      -> auto
            _                        -> auto

# Two different canonical store lists over one base read differently at
# one of their indices, and `first_difference` finds such an index.

lemma first_difference_finds sa sb base is j : sa~List (Value, Value), sb~List (Value, Value), base~Value, is~List Value,
                                               j~Value, contains is j,
                                               read_stores_at sa base j != read_stores_at sb base j
    ensures read_stores_at sa base (first_difference sa sb base is) != read_stores_at sb base (first_difference sa sb base is)
    proof
        match is
            []        -> auto
            k :: rest ->
                if read_stores_at sa base k != read_stores_at sb base k
                    auto
                else
                    have first_difference_finds sa sb base rest j

lemma after_absent_store j k st base : j~Value, k~Value, st~List (Value, Value), base~Value, all_after k st, before j k
    ensures read_stores_at st base j == base
    proof
        match st
            []             -> auto
            (l, _) :: rest ->
                have before_transitive j k l
                have before_irreflexive j
                have after_absent_store j k rest base

# An index where `sa` and `sb` read differently, if they differ.
fn diff_key sa sb -> d : sa~List (Value, Value), sb~List (Value, Value), d~Value
    match (sa, sb)
        ((j, x) :: ra, (k, y) :: rb) ->
            if j == k
                if x != y then j else diff_key ra rb
            else if before j k
                j
            else
                k
        ((j, _) :: _, [])            -> j
        ([], (k, _) :: _)            -> k
        ([], [])                     -> Truth False

lemma after_has_not j st d : j~Value, st~List (Value, Value), d~Value, all_after j st, contains (list.keys st) d
    ensures d != j
    proof
        match st
            []             -> auto
            (k, _) :: rest ->
                have before_irreflexive j
                if k == d then auto else have after_has_not j rest d

lemma diff_key_differs sa sb base : sa~List (Value, Value), sb~List (Value, Value), base~Value,
                                    sorted_stores sa, sorted_stores sb, no_store_of base sa, no_store_of base sb, sa != sb
    ensures read_stores_at sa base (diff_key sa sb) != read_stores_at sb base (diff_key sa sb)
        and contains (list.keys sa ++ list.keys sb) (diff_key sa sb)
    proof
        match (sa, sb)
            ((j, x) :: ra, (k, y) :: rb) ->
                have sorted_tail j x ra
                have sorted_tail k y rb
                have sorted_all_after j x ra
                have sorted_all_after k y rb
                have before_irreflexive j
                if j == k
                    if x != y
                        auto
                    else
                        let d = diff_key ra rb
                        have diff_key_differs ra rb base
                        have list.contains_append (list.keys ra) (list.keys rb) d
                        have list.contains_append (list.keys sa) (list.keys sb) d
                        if contains (list.keys ra) d then have after_has_not j ra d else have after_has_not k rb d
                else if before j k
                    have after_absent_store j k rb base
                    have list.contains_append (list.keys sa) (list.keys sb) j
                else
                    have before_total j k
                    have after_absent_store k j ra base
                    have list.contains_append (list.keys sa) (list.keys sb) k
            ((j, _) :: _, [])            -> have list.contains_append (list.keys sa) (list.keys sb) j
            ([], (k, _) :: _)            -> have list.contains_append (list.keys sa) (list.keys sb) k

# A constant array's normal form has no stores, at every index kind.
lemma normal_const_is sig dom i w v : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, w~Sort, v~Value
    ensures normal_const sig dom (Arr i w) v == Some (code (Form v []))
    proof
        match index_kind sig dom i
            Listed es ->
                have listed_sorted sig dom i es
                match es
                    first :: others -> have listed_empty others v
                    []              -> auto
            _         -> auto

lemma listed_empty es v : es~List Value, v~Value
    ensures listed_stores es [] v v == []
    proof
        match es
            []        -> auto
            _ :: rest -> have listed_empty rest v

# The constant array of a value of the element sort is a normal form.
lemma const_normal_in sig dom i w v : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, w~Sort, v~Value,
                                      normal_value sig dom w v (code (Form v []))
    ensures normal_in sig dom (Arr i w) (code (Form v []))
    proof
        have decode_code (Form v [])

lemma read_absent st b i : st~List (Value, Value), b~Value, i~Value, not (contains (list.keys st) i)
    ensures read_stores_at st b i == b
    proof
        match st
            []        -> auto
            _ :: rest -> have read_absent rest b i

# `sums_at` adds the two arrays at the indices it is given, and has no
# store elsewhere.
lemma sums_read sa sb ba bb is st i x y : sa~List (Value, Value), sb~List (Value, Value), ba~Value, bb~Value, is~List Value,
                                          st~List (Value, Value), i~Value, x~Int, y~Int, ba == Integer x, bb == Integer y,
                                          sums_at sa sb ba bb is == Some st, contains is i
    ensures match (read_stores_at sa ba i, read_stores_at sb bb i)
        (Integer p, Integer q) -> read_stores_at st (Integer (x + y)) i == Integer (p + q)
        _                      -> False
    proof
        match is
            []        -> auto
            j :: rest ->
                match (read_stores_at sa ba j, read_stores_at sb bb j, sums_at sa sb ba bb rest)
                    (Integer _, Integer _, Some more) -> if j == i then auto else have sums_read sa sb ba bb rest more i x y
                    _                                 -> auto

lemma sums_elsewhere sa sb ba bb is st i x y : sa~List (Value, Value), sb~List (Value, Value), ba~Value, bb~Value,
                                               is~List Value, st~List (Value, Value), i~Value, x~Int, y~Int,
                                               sums_at sa sb ba bb is == Some st, not (contains is i)
    ensures read_stores_at st (Integer (x + y)) i == Integer (x + y)
    proof
        match is
            []        -> auto
            j :: rest ->
                match (read_stores_at sa ba j, read_stores_at sb bb j, sums_at sa sb ba bb rest)
                    (Integer _, Integer _, Some more) -> have sums_elsewhere sa sb ba bb rest more i x y
                    _                                 -> auto

# `map +` of two normal forms reads, at every index of its sort, the sum.
lemma normal_sum_read sig dom ix w a b l i : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, a~Nat, b~Nat,
                                             l~Nat, i~Value, normal_sum sig dom (Arr ix w) a b == Some l,
                                             indexed sig dom ix i
    ensures match (normal_select l i, normal_select a i, normal_select b i)
        (Some (Integer p), Some (Integer q), Some (Integer r)) -> p == q + r
        _                                                      -> False
    proof
        match (decode a, decode b)
            (Some f, Some g) ->
                match (f.base, g.base)
                    (Integer x, Integer y) ->
                        let is = list.keys f.stores ++ list.keys g.stores
                        match sums_at f.stores g.stores f.base g.base is
                            Some st ->
                                have index_of (Arr ix w) == Some ix
                                have normal_sum sig dom (Arr ix w) a b == numbered (normalize sig dom ix (Integer (x + y)) st)
                                match normalize sig dom ix (Integer (x + y)) st
                                    Some h ->
                                        have decode_code h
                                        have normal_select b i == Some (read_stores_at g.stores g.base i)
                                        have normalize_ok sig dom ix (Integer (x + y)) st h i
                                        have list.contains_append (list.keys f.stores) (list.keys g.stores) i
                                        if contains is i
                                            have sums_read f.stores g.stores f.base g.base is st i x y
                                        else
                                            have sums_elsewhere f.stores g.stores f.base g.base is st i x y
                                            have read_absent f.stores f.base i
                                            have read_absent g.stores g.base i
                                    None   -> auto
                            None    ->
                                auto
                    _                      -> auto
            _                -> auto

# A store into a normal form reads, at every index of its sort, the stored
# value at its index and the old array's elsewhere.
lemma normal_store_read sig dom ix w k j x l i : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, k~Nat,
                                                 j~Value, x~Value, l~Nat, i~Value,
                                                 normal_store sig dom (Arr ix w) k j x == Some l, indexed sig dom ix i
    ensures normal_select l i == (if i == j then Some x else normal_select k i)
    proof
        match decode k
            Some f ->
                match normalize sig dom ix f.base ((j, x) :: f.stores)
                    Some h ->
                        have decode_code h
                        have normalize_ok sig dom ix f.base ((j, x) :: f.stores) h i
                    None   -> auto
            None   -> auto

# `normal_value` asks of the arrays in a value only that they are below
# its bound: any bound above them will do.
lemma normal_rebound sig dom s v b c : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, v~Value, b~Nat, c~Nat,
                                       normal_value sig dom s v b, arrays_below v c
    ensures normal_value sig dom s v c
    proof
        decreasing value_size v
        match (s, v)
            (Seq e, Sequence xs)            -> have all_rebound sig dom e xs b c
            (Data d args, Constructed k fs) ->
                match term.ctor sig d k
                    Some k_ctor -> have fields_rebound sig dom (list.map (term.instantiate args) (term.field_sorts k_ctor.fields)) fs b c
                    None        -> auto
            _                               -> auto

lemma all_rebound sig dom s vs b c : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, vs~List Value, b~Nat, c~Nat,
                                     normal_values sig dom s vs b, all_arrays_below vs c
    ensures normal_values sig dom s vs c
    proof
        decreasing values_size vs
        match vs
            []        -> auto
            v :: rest ->
                have normal_rebound sig dom s v b c
                have all_rebound sig dom s rest b c

lemma fields_rebound sig dom ss vs b c : sig~Sig, dom~(Nat -> List Sort -> Domain), ss~List Sort, vs~List Value, b~Nat,
                                         c~Nat, normal_fields sig dom ss vs b, all_arrays_below vs c
    ensures normal_fields sig dom ss vs c
    proof
        decreasing values_size vs
        match (ss, vs)
            (s :: sr, v :: vr) ->
                have normal_rebound sig dom s v b c
                have fields_rebound sig dom sr vr b c
            _                  -> auto

# Values of the normal forms stay so through normalizing.

lemma normal_below sig dom s v b : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, v~Value, b~Nat,
                                   normal_value sig dom s v b
    ensures arrays_below v b
    proof
        decreasing value_size v
        match (s, v)
            (Seq e, Sequence xs)            -> have all_normal_below sig dom e xs b
            (Data d args, Constructed k fs) ->
                match term.ctor sig d k
                    Some k_ctor -> have fields_normal_below sig dom (list.map (term.instantiate args) (term.field_sorts k_ctor.fields)) fs b
                    None        -> auto
            _                               -> auto

lemma all_normal_below sig dom s vs b : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, vs~List Value, b~Nat,
                                        normal_values sig dom s vs b
    ensures all_arrays_below vs b
    proof
        decreasing values_size vs
        match vs
            []        -> auto
            v :: rest ->
                have normal_below sig dom s v b
                have all_normal_below sig dom s rest b

lemma fields_normal_below sig dom ss vs b : sig~Sig, dom~(Nat -> List Sort -> Domain), ss~List Sort, vs~List Value,
                                            b~Nat, normal_fields sig dom ss vs b
    ensures all_arrays_below vs b
    proof
        decreasing values_size vs
        match (ss, vs)
            (s :: sr, v :: vr) ->
                have normal_below sig dom s v b
                have fields_normal_below sig dom sr vr b
            _                  -> auto

lemma below_more v b c : v~Value, b~Nat, c~Nat, arrays_below v b, b <= c
    ensures arrays_below v c
    proof
        decreasing value_size v
        match v
            Sequence xs      -> have all_below_more xs b c
            Constructed _ fs -> have all_below_more fs b c
            _                -> auto

lemma all_below_more vs b c : vs~List Value, b~Nat, c~Nat, all_arrays_below vs b, b <= c
    ensures all_arrays_below vs c
    proof
        decreasing values_size vs
        match vs
            []        -> auto
            v :: rest ->
                have below_more v b c
                have all_below_more rest b c

lemma read_normal sig dom w st base i ix b : sig~Sig, dom~(Nat -> List Sort -> Domain), w~Sort, st~List (Value, Value),
                                             base~Value, i~Value, ix~Sort, b~Nat, normal_value sig dom w base b,
                                             normal_stores sig dom ix w st b
    ensures normal_value sig dom w (read_stores_at st base i) b
    proof
        match st
            []             -> auto
            (_, _) :: rest -> have read_normal sig dom w rest base i ix b

lemma insert_normal sig dom ix w j x st b : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, j~Value, x~Value,
                                            st~List (Value, Value), b~Nat, normal_value sig dom ix j b,
                                            normal_value sig dom w x b, normal_stores sig dom ix w st b
    ensures normal_stores sig dom ix w (insert_store j x st) b
    proof
        match st
            []        -> auto
            _ :: rest -> have insert_normal sig dom ix w j x rest b

lemma sort_normal sig dom ix w st b : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, st~List (Value, Value),
                                      b~Nat, normal_stores sig dom ix w st b
    ensures normal_stores sig dom ix w (sort_stores st) b
    proof
        match st
            []             -> auto
            (j, x) :: rest ->
                have sort_normal sig dom ix w rest b
                have insert_normal sig dom ix w j x (sort_stores rest) b

lemma drop_normal sig dom ix w base st b : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, base~Value,
                                           st~List (Value, Value), b~Nat, normal_stores sig dom ix w st b
    ensures normal_stores sig dom ix w (drop_base base st) b
    proof
        match st
            []        -> auto
            _ :: rest -> have drop_normal sig dom ix w base rest b

lemma elements_normal sig dom u args k count last b : sig~Sig, dom~(Nat -> List Sort -> Domain), u~Nat, args~List Sort,
                                                      k~Nat, count~Nat, last~Nat, b~Nat, dom u args == UpTo last,
                                                      k + count <= last + 1
    ensures normal_values sig dom (Unin u args) (elements_from k count) b
    proof
        decreasing count
        if count == 0 then auto else have elements_normal sig dom u args (k + 1) (count - 1) last b

lemma listed_values_normal sig dom ix es b : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, es~List Value, b~Nat,
                                             index_kind sig dom ix == Listed es
    ensures normal_values sig dom ix es b
    proof
        match ix
            Unin u args ->
                match dom u args
                    UpTo n -> have elements_normal sig dom u args 0 (n + 1) n b
                    _      -> auto
            _           -> auto

lemma listed_normal sig dom ix w es st base a b : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort,
                                                  es~List Value, st~List (Value, Value), base~Value, a~Value, b~Nat,
                                                  normal_values sig dom ix es b, normal_value sig dom w base b,
                                                  normal_stores sig dom ix w st b
    ensures normal_stores sig dom ix w (listed_stores es st base a) b
    proof
        match es
            []        -> auto
            e :: rest ->
                have read_normal sig dom w st base e ix b
                have listed_normal sig dom ix w rest st base a b

# What `normalize` makes of normal values is normal.
lemma normalize_normal sig dom ix w base stores f b : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort,
                                                      base~Value, stores~List (Value, Value), f~Form, b~Nat,
                                                      normalize sig dom ix base stores == Some f,
                                                      normal_value sig dom w base b, normal_stores sig dom ix w stores b
    ensures normal_value sig dom w f.base b and normal_stores sig dom ix w f.stores b
    proof
        match index_kind sig dom ix
            Listed es ->
                have listed_values_normal sig dom ix es b
                match es
                    first :: others ->
                        have read_normal sig dom w stores base first ix b
                        have listed_normal sig dom ix w others stores base (read_stores_at stores base first) b
                    []              -> auto
            Unbounded ->
                have sort_normal sig dom ix w stores b
                have drop_normal sig dom ix w base (sort_stores stores) b
            Opaque    -> auto

lemma stores_rebound sig dom ix w st b c : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort,
                                           st~List (Value, Value), b~Nat, c~Nat, normal_stores sig dom ix w st b,
                                           stores_below st c
    ensures normal_stores sig dom ix w st c
    proof
        match st
            []             -> auto
            (j, x) :: rest ->
                have normal_rebound sig dom ix j b c
                have normal_rebound sig dom w x b c
                have stores_rebound sig dom ix w rest b c

# A canonical form of normal values, at any bound, is a normal form.
lemma form_normal_in sig dom ix w f b : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, f~Form, b~Nat,
                                        canonical sig dom ix f.base f.stores, normal_value sig dom w f.base b,
                                        normal_stores sig dom ix w f.stores b
    ensures normal_in sig dom (Arr ix w) (code f)
    proof
        have decode_code f
        have form_below f
        have normal_rebound sig dom w f.base b (code f)
        have stores_rebound sig dom ix w f.stores b (code f)

lemma stores_below_more st b c : st~List (Value, Value), b~Nat, c~Nat, stores_below st b, b <= c
    ensures stores_below st c
    proof
        match st
            []             -> auto
            (j, x) :: rest ->
                have below_more j b c
                have below_more x b c
                have stores_below_more rest b c

lemma stores_normal_below sig dom ix w st b : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort,
                                              st~List (Value, Value), b~Nat, normal_stores sig dom ix w st b
    ensures stores_below st b
    proof
        match st
            []             -> auto
            (j, x) :: rest ->
                have normal_below sig dom ix j b
                have normal_below sig dom w x b
                have stores_normal_below sig dom ix w rest b

# A normal form's parts are normal at any bound above its number.
lemma normal_parts sig dom ix w k f c : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, k~Nat, f~Form, c~Nat,
                                        normal_in sig dom (Arr ix w) k, decode k == Some f, k <= c
    ensures normal_value sig dom w f.base c and normal_stores sig dom ix w f.stores c
    proof
        have normal_below sig dom w f.base k
        have below_more f.base k c
        have normal_rebound sig dom w f.base k c
        have stores_normal_below sig dom ix w f.stores k
        have stores_below_more f.stores k c
        have stores_rebound sig dom ix w f.stores k c

# A store of normal values into a normal form is a normal form.
lemma normal_store_in sig dom ix w k j x l b : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, k~Nat, j~Value,
                                               x~Value, l~Nat, b~Nat, normal_in sig dom (Arr ix w) k,
                                               normal_value sig dom ix j b, normal_value sig dom w x b,
                                               normal_store sig dom (Arr ix w) k j x == Some l
    ensures normal_in sig dom (Arr ix w) l
    proof
        let c = k + b
        match decode k
            Some f ->
                have normal_parts sig dom ix w k f c
                have normal_below sig dom ix j b
                have below_more j b c
                have normal_rebound sig dom ix j b c
                have normal_below sig dom w x b
                have below_more x b c
                have normal_rebound sig dom w x b c
                match normalize sig dom ix f.base ((j, x) :: f.stores)
                    Some h ->
                        have normalize_normal sig dom ix w f.base ((j, x) :: f.stores) h c
                        have normalize_ok sig dom ix f.base ((j, x) :: f.stores) h j
                        have form_normal_in sig dom ix w h c
                    None   -> auto
            None   -> auto

lemma keys_normal sig dom ix w st c : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, st~List (Value, Value),
                                      c~Nat, normal_stores sig dom ix w st c
    ensures normal_values sig dom ix (list.keys st) c
    proof
        match st
            []        -> auto
            _ :: rest -> have keys_normal sig dom ix w rest c

lemma values_append_normal sig dom s xs ys c : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, xs~List Value,
                                               ys~List Value, c~Nat, normal_values sig dom s xs c,
                                               normal_values sig dom s ys c
    ensures normal_values sig dom s (xs ++ ys) c
    proof
        match xs
            []        -> auto
            _ :: rest -> have values_append_normal sig dom s rest ys c

lemma sums_normal sig dom ix sa sb ba bb is st c : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort,
                                                   sa~List (Value, Value), sb~List (Value, Value), ba~Value, bb~Value,
                                                   is~List Value, st~List (Value, Value), c~Nat,
                                                   normal_values sig dom ix is c, sums_at sa sb ba bb is == Some st
    ensures normal_stores sig dom ix Int st c
    proof
        match is
            []        -> auto
            j :: rest ->
                match (read_stores_at sa ba j, read_stores_at sb bb j, sums_at sa sb ba bb rest)
                    (Integer _, Integer _, Some more) -> have sums_normal sig dom ix sa sb ba bb rest more c
                    _                                 -> auto

# `map +` of two normal forms is a normal form.
lemma normal_sum_in sig dom ix a b l : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, a~Nat, b~Nat, l~Nat,
                                       normal_in sig dom (Arr ix Int) a, normal_in sig dom (Arr ix Int) b,
                                       normal_sum sig dom (Arr ix Int) a b == Some l
    ensures normal_in sig dom (Arr ix Int) l
    proof
        let c = a + b
        match (decode a, decode b)
            (Some f, Some g) ->
                have normal_parts sig dom ix Int a f c
                have normal_parts sig dom ix Int b g c
                have keys_normal sig dom ix Int f.stores c
                have keys_normal sig dom ix Int g.stores c
                let is = list.keys f.stores ++ list.keys g.stores
                have values_append_normal sig dom ix (list.keys f.stores) (list.keys g.stores) c
                have index_of (Arr ix Int) == Some ix
                match (f.base, g.base)
                    (Integer x, Integer y) ->
                        match sums_at f.stores g.stores f.base g.base is
                            Some st ->
                                have sums_normal sig dom ix f.stores g.stores f.base g.base is st c
                                have normal_sum sig dom (Arr ix Int) a b == numbered (normalize sig dom ix (Integer (x + y)) st)
                                match normalize sig dom ix (Integer (x + y)) st
                                    Some h ->
                                        have normalize_normal sig dom ix Int (Integer (x + y)) st h c
                                        have normalize_ok sig dom ix (Integer (x + y)) st h (Integer 0)
                                        have form_normal_in sig dom ix Int h c
                                    None   -> auto
                            None    -> auto
                    _                      -> auto
            _                -> auto

# Two different normal forms read differently where `normal_differ` looks.

lemma max_int_above used n : used~List Value, n~Int, contains used (Integer n)
    ensures n <= max_int used
    proof
        match used
            []        -> auto
            _ :: rest -> if list.head used == Some (Integer n) then auto else have max_int_above rest n

lemma max_element_above used n : used~List Value, n~Nat, contains used (Element n)
    ensures n <= max_element used
    proof
        match used
            []        -> auto
            _ :: rest -> if list.head used == Some (Element n) then auto else have max_element_above rest n

lemma max_length_above used xs : used~List Value, xs~List Value, contains used (Sequence xs)
    ensures len xs <= max_length used
    proof
        match used
            []        -> auto
            _ :: rest -> if list.head used == Some (Sequence xs) then auto else have max_length_above rest xs

lemma length_repeat n x : n~Nat, x~Value
    ensures len (repeat n x) == n
    proof
        decreasing n
        if n == 0 then auto else have length_repeat (n - 1) x

lemma bases_has used k f : used~List Value, k~Nat, f~Form, contains used (ArrayElem k), decode k == Some f
    ensures contains (bases used) f.base
    proof
        match used
            []        -> auto
            v :: rest ->
                if v == ArrayElem k
                    auto
                else
                    match v
                        ArrayElem l ->
                            match decode l
                                Some _ -> have bases_has rest k f
                                None   -> have bases_has rest k f
                        _           -> have bases_has rest k f

# At an unbounded index sort, `fresh` gives a value none of `used` is.
lemma fresh_new sig dom s used : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, used~List Value, unbounded sig dom s
    ensures match fresh sig s used
        Some v -> not (contains used v)
        None   -> False
    proof
        match s
            Int      ->
                if contains used (Integer (1 + max_int used)) then have max_int_above used (1 + max_int used) else auto
            Unin _ _ ->
                if contains used (Element (1 + max_element used))
                    have max_element_above used (1 + max_element used)
                else
                    auto
            Seq e    ->
                match value_of sig constant_number e
                    Some d ->
                        let xs = repeat (1 + max_length used) d
                        have length_repeat (1 + max_length used) d
                        if contains used (Sequence xs) then have max_length_above used xs else auto
                    None   -> auto
            Arr _ w  ->
                have fresh_new sig dom w (bases used)
                match fresh sig w (bases used)
                    Some b ->
                        let k = code (Form b [])
                        have decode_code (Form b [])
                        if contains used (ArrayElem k) then have bases_has used k (Form b []) else auto
            _        -> auto

lemma kind_unbounded sig dom i : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, index_kind sig dom i == Unbounded
    ensures unbounded sig dom i

lemma all_listed_keys es st j : es~List Value, st~List (Value, Value), j~Value, all_listed es st, not (contains es j)
    ensures not (contains (list.keys st) j)
    proof
        match st
            []        -> auto
            _ :: rest -> have all_listed_keys es rest j

lemma listed_nonempty sig dom i es : sig~Sig, dom~(Nat -> List Sort -> Domain), i~Sort, es~List Value,
                                     index_kind sig dom i == Listed es
    ensures es != []
    proof
        match i
            Unin u args ->
                match dom u args
                    UpTo n -> auto
                    _      -> auto
            _           -> auto

# A canonical form at a listed sort stores nothing at the first element.
lemma listed_first_base others st base first : others~List Value, st~List (Value, Value), base~Value, first~Value,
                                               st == [] or all_listed others st, not (contains others first)
    ensures read_stores_at st base first == base
    proof
        if st == []
            auto
        else
            have all_listed_keys others st first
            have read_absent st base first

# Two different normal forms read differently at the index `normal_differ`
# gives, at every index kind.
lemma normal_differ_differs sig dom ix w a b : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, a~Nat, b~Nat,
                                               normal_in sig dom (Arr ix w) a, normal_in sig dom (Arr ix w) b, a != b
    ensures normal_select a (normal_differ sig dom (Arr ix w) a b) != normal_select b (normal_differ sig dom (Arr ix w) a b)
    proof
        let d = normal_differ sig dom (Arr ix w) a b
        have index_of (Arr ix w) == Some ix
        match (decode a, decode b)
            (Some f, Some g) ->
                have normal_select b d == Some (read_stores_at g.stores g.base d)
                have canonical sig dom ix f.base f.stores
                have canonical sig dom ix g.base g.stores
                if f.base != g.base
                    match index_kind sig dom ix
                        Listed es ->
                            have listed_sorted sig dom ix es
                            have listed_nonempty sig dom ix es
                            match es
                                first :: others ->
                                    have sorted_after first others
                                    have after_absent first others
                                    have list.drop_cons_head 0 (first :: others) first
                                    have f.stores == [] or all_listed others f.stores
                                    have g.stores == [] or all_listed others g.stores
                                    have listed_first_base others f.stores f.base first
                                    have listed_first_base others g.stores g.base first
                        Unbounded ->
                            let used = list.keys f.stores ++ list.keys g.stores
                            have kind_unbounded sig dom ix
                            have fresh_new sig dom ix used
                            match fresh sig ix used
                                Some v ->
                                    have normal_differ sig dom (Arr ix w) a b == or_any (fresh sig ix used)
                                    have list.contains_append (list.keys f.stores) (list.keys g.stores) v
                                    have read_absent f.stores f.base v
                                    have read_absent g.stores g.base v
                        Opaque    -> auto
                else if f.stores == g.stores
                    have one_number sig dom (Arr ix w) a b
                else
                    have diff_key_differs f.stores g.stores f.base
                    have first_difference_finds f.stores g.stores f.base (list.keys f.stores ++ list.keys g.stores) (diff_key f.stores g.stores)

# A value of a sort in the normal forms' model, whose arrays number less
# than `b`, is one for `normal_value` at `b`; and back.
lemma sort_carries c m s v b : c~Context, m~Model, s~Sort, v~Value, b~Nat,
                               of_sort c (normal_arrays (term.signature c) m) s v, arrays_below v b
    ensures normal_value (term.signature c) m.domain s v b
    proof
        decreasing value_size v
        match (s, v)
            (Seq e, Sequence xs)            -> have all_sort_carries c m e xs b
            (Data d args, Constructed k fs) ->
                match term.ctor (term.signature c) d k
                    Some k_ctor -> have fields_carry c m (list.map (term.instantiate args) (term.field_sorts k_ctor.fields)) fs b
                    None        -> auto
            (Arr _ _, ArrayElem k)          -> auto
            (Unin _ _, Element _)           -> auto
            _                               -> auto

lemma all_sort_carries c m s vs b : c~Context, m~Model, s~Sort, vs~List Value, b~Nat,
                                    all_of_sort c (normal_arrays (term.signature c) m) s vs, all_arrays_below vs b
    ensures normal_values (term.signature c) m.domain s vs b
    proof
        decreasing values_size vs
        match vs
            []        -> auto
            v :: rest ->
                have sort_carries c m s v b
                have all_sort_carries c m s rest b

lemma fields_carry c m ss vs b : c~Context, m~Model, ss~List Sort, vs~List Value, b~Nat,
                                 fields_of_sort c (normal_arrays (term.signature c) m) ss vs, all_arrays_below vs b
    ensures normal_fields (term.signature c) m.domain ss vs b
    proof
        decreasing values_size vs
        match (ss, vs)
            (s :: sr, v :: vr) ->
                have sort_carries c m s v b
                have fields_carry c m sr vr b
            _                  -> auto

lemma normal_sorted c m s v b : c~Context, m~Model, s~Sort, v~Value, b~Nat,
                                normal_value (term.signature c) m.domain s v b
    ensures of_sort c (normal_arrays (term.signature c) m) s v
    proof
        decreasing value_size v
        match (s, v)
            (Seq e, Sequence xs)            -> have all_normal_sorted c m e xs b
            (Data d args, Constructed k fs) ->
                match term.ctor (term.signature c) d k
                    Some k_ctor -> have fields_normal_sorted c m (list.map (term.instantiate args) (term.field_sorts k_ctor.fields)) fs b
                    None        -> auto
            (Arr _ _, ArrayElem k)          -> auto
            (Unin _ _, Element _)           -> auto
            _                               -> auto

lemma all_normal_sorted c m s vs b : c~Context, m~Model, s~Sort, vs~List Value, b~Nat,
                                     normal_values (term.signature c) m.domain s vs b
    ensures all_of_sort c (normal_arrays (term.signature c) m) s vs
    proof
        decreasing values_size vs
        match vs
            []        -> auto
            v :: rest ->
                have normal_sorted c m s v b
                have all_normal_sorted c m s rest b

lemma fields_normal_sorted c m ss vs b : c~Context, m~Model, ss~List Sort, vs~List Value, b~Nat,
                                         normal_fields (term.signature c) m.domain ss vs b
    ensures fields_of_sort c (normal_arrays (term.signature c) m) ss vs
    proof
        decreasing values_size vs
        match (ss, vs)
            (s :: sr, v :: vr) ->
                have normal_sorted c m s v b
                have fields_normal_sorted c m sr vr b
            _                  -> auto

# The constant arrays `normal_arrays` names are arrays of it: the instance
# of `value_of_sort`'s `constants` for the normal forms. With it, every
# sort of the context has a value there.
export lemma normal_constants c m i w v : c~Context, m~Model, i~Sort, w~Sort, v~Value,
                                          term.sort_ok (term.signature c) 0 (Arr i w),
                                          of_sort c (normal_arrays (term.signature c) m) w v
    ensures konst_in (normal_arrays (term.signature c) m) (Arr i w) ((normal_arrays (term.signature c) m).const (Arr i w) v)
    proof
        let sig = term.signature c
        let k = code (Form v [])
        have normal_const_is sig m.domain i w v
        have form_below (Form v [])
        have sort_carries c m w v k
        have const_normal_in sig m.domain i w v

# The same, for the constants `value_of` takes inside the normal forms.
lemma constant_constants c m i w v : c~Context, m~Model, i~Sort, w~Sort, v~Value,
                                     term.sort_ok (term.signature c) 0 (Arr i w),
                                     of_sort c (normal_arrays (term.signature c) m) w v
    ensures konst_in (normal_arrays (term.signature c) m) (Arr i w) (constant_number (Arr i w) v)
    proof
        have normal_constants c m i w v
        have normal_const_is (term.signature c) m.domain i w v

lemma normal_constants_all c m : c~Context, m~Model
    ensures forall i w v : i~Sort, w~Sort, v~Value,
                           term.sort_ok (term.signature c) 0 (Arr i w) and of_sort c (normal_arrays (term.signature c) m) w v
                           implies konst_in (normal_arrays (term.signature c) m) (Arr i w) (constant_number (Arr i w) v)
    proof
        have constant_constants c m i w v

# Every sort of the context has a value in the normal forms' model: the
# one `value_of` gives with the normal forms' constants.
lemma normal_value_of c m s : c~Context, m~Model, s~Sort, term.sort_ok (term.signature c) 0 s
    ensures sort_value c (normal_arrays (term.signature c) m) s (value_of (term.signature c) constant_number s)
    proof
        have normal_constants_all c m
        have value_of_sort c (normal_arrays (term.signature c) m) constant_number s

# Every closed sort of the context has a value in the normal forms' model:
# the one `value_of` gives with its constant arrays.
export lemma normal_sort_value c m s : c~Context, m~Model, s~Sort, term.sort_ok (term.signature c) 0 s
    ensures sort_value c (normal_arrays (term.signature c) m) s (value_of (term.signature c) (normal_arrays (term.signature c) m).const s)
    proof
        have normal_const_values c m
        have value_of_sort c (normal_arrays (term.signature c) m) (normal_arrays (term.signature c) m).const s

lemma normal_const_values c m : c~Context, m~Model
    ensures forall i w v : i~Sort, w~Sort, v~Value,
                           term.sort_ok (term.signature c) 0 (Arr i w) and of_sort c (normal_arrays (term.signature c) m) w v
                           implies konst_in (normal_arrays (term.signature c) m) (Arr i w) ((normal_arrays (term.signature c) m).const (Arr i w) v)
    proof
        have normal_constants c m i w v

# What `normal_arrays` keeps of `m`, and which numbers are its arrays: the
# normal forms (`normal_in`).
export lemma normal_arrays_is sig m s k f vs i d j args x : sig~Sig, m~Model, s~Sort, k~Nat, f~Nat, vs~List Value,
                                                            i~Int, d~Nat, j~Nat, args~List Sort, x~Value
    ensures (normal_arrays sig m).domain == m.domain and (normal_arrays sig m).fuel == m.fuel
        and (normal_arrays sig m).funs f vs == m.funs f vs
        and (normal_arrays sig m).div_zero i == m.div_zero i and (normal_arrays sig m).mod_zero i == m.mod_zero i
        and (normal_arrays sig m).nth_out s vs i == m.nth_out s vs i
        and (normal_arrays sig m).wrong_sel d k j args x == m.wrong_sel d k j args x
        and (normal_arrays sig m).array_in s k == normal_in sig m.domain s k

lemma repeat_sorted c m e n d : c~Context, m~Model, e~Sort, n~Nat, d~Value, of_sort c m e d
    ensures all_of_sort c m e (repeat n d)
    proof
        decreasing n
        if n == 0 then auto else have repeat_sorted c m e (n - 1) d

# At an unbounded index sort of the context, `fresh` gives a value of it.
lemma fresh_sorted c m s used : c~Context, m~Model, s~Sort, used~List Value, term.sort_ok (term.signature c) 0 s,
                                unbounded (term.signature c) m.domain s
    ensures match fresh (term.signature c) s used
        Some v -> of_sort c (normal_arrays (term.signature c) m) s v
        None   -> True
    proof
        let sig = term.signature c
        let n = normal_arrays sig m
        match s
            Unin _ _ -> auto
            Seq e    ->
                have normal_value_of c m e
                match value_of sig constant_number e
                    Some d -> have repeat_sorted c n e (1 + max_length used) d
            Arr i w  ->
                have fresh_sorted c m w (bases used)
                match fresh sig w (bases used)
                    Some b ->
                        have normal_constants c m i w b
                        have normal_const_is sig m.domain i w b
                    None   -> auto
            _        -> auto

lemma first_difference_in sa sb base is j : sa~List (Value, Value), sb~List (Value, Value), base~Value, is~List Value,
                                            j~Value, contains is j,
                                            read_stores_at sa base j != read_stores_at sb base j
    ensures contains is (first_difference sa sb base is)
    proof
        match is
            []        -> auto
            k :: rest ->
                if read_stores_at sa base k != read_stores_at sb base k
                    auto
                else
                    have first_difference_in sa sb base rest j

lemma contains_normal sig dom s xs v b : sig~Sig, dom~(Nat -> List Sort -> Domain), s~Sort, xs~List Value, v~Value,
                                         b~Nat, normal_values sig dom s xs b, contains xs v
    ensures normal_value sig dom s v b
    proof
        match xs
            []        -> auto
            x :: rest -> if x == v then auto else have contains_normal sig dom s rest v b

# The index `normal_differ` gives two different normal forms is of the
# index sort.
lemma differ_sorted c m ix w a b : c~Context, m~Model, ix~Sort, w~Sort, a~Nat, b~Nat,
                                   term.sort_ok (term.signature c) 0 (Arr ix w),
                                   normal_in (term.signature c) m.domain (Arr ix w) a,
                                   normal_in (term.signature c) m.domain (Arr ix w) b, a != b
    ensures of_sort c (normal_arrays (term.signature c) m) ix (normal_differ (term.signature c) m.domain (Arr ix w) a b)
    proof
        let sig = term.signature c
        let dom = m.domain
        let n = normal_arrays sig m
        let d = normal_differ sig dom (Arr ix w) a b
        have index_of (Arr ix w) == Some ix
        have normal_value_of c m ix
        have sort_value_def c n ix (value_of sig constant_number ix)
        match (decode a, decode b)
            (Some f, Some g) ->
                if f.base != g.base
                    match index_kind sig dom ix
                        Listed es ->
                            have listed_values_normal sig dom ix es 0
                            have listed_nonempty sig dom ix es
                            match es
                                first :: _ -> have normal_sorted c m ix first 0
                        Unbounded ->
                            let used = list.keys f.stores ++ list.keys g.stores
                            have kind_unbounded sig dom ix
                            have fresh_new sig dom ix used
                            have fresh_sorted c m ix used
                            have normal_differ sig dom (Arr ix w) a b == or_any (fresh sig ix used)
                        Opaque    -> auto
                else if f.stores == g.stores
                    have one_number sig dom (Arr ix w) a b
                else
                    let is = list.keys f.stores ++ list.keys g.stores
                    let c2 = a + b
                    have canonical sig dom ix f.base f.stores
                    have canonical sig dom ix g.base g.stores
                    have diff_key_differs f.stores g.stores f.base
                    have first_difference_in f.stores g.stores f.base is (diff_key f.stores g.stores)
                    have normal_parts sig dom ix w a f c2
                    have normal_parts sig dom ix w b g c2
                    have keys_normal sig dom ix w f.stores c2
                    have keys_normal sig dom ix w g.stores c2
                    have values_append_normal sig dom ix (list.keys f.stores) (list.keys g.stores) c2
                    have contains_normal sig dom ix is (first_difference f.stores g.stores f.base is) c2
                    have normal_sorted c m ix (first_difference f.stores g.stores f.base is) c2

# Extensionality in the normal forms: two different arrays of an array
# sort of the context differ at the index `differ` gives, which is of the
# index sort. At every index kind: at an `Opaque` one a normal form has no
# stores, so different numbers have different constants, read at every
# index.
export lemma normal_extensional c m s a b : c~Context, m~Model, s~Sort, a~Nat, b~Nat
    ensures ext_law c (normal_arrays (term.signature c) m) s a b
    proof
        let sig = term.signature c
        let n = normal_arrays sig m
        match s
            Arr ix w ->
                if array_sort c s and a != b and n.array_in s a and n.array_in s b
                    let i = n.differ s a b
                    have differ_sorted c m ix w a b
                    have normal_differ_differs sig m.domain ix w a b
                else
                    auto
            _        -> auto

lemma normal_const_law c m s x i : c~Context, m~Model, s~Sort, x~Value, i~Value
    ensures const_law c (normal_arrays (term.signature c) m) s x i
    proof
        let sig = term.signature c
        let n = normal_arrays sig m
        match s
            Arr ix w ->
                if index_and_value c n s i x
                    let k = code (Form x [])
                    have normal_constants c m ix w x
                    have normal_const_is sig m.domain ix w x
                    have decode_code (Form x [])
                else
                    auto
            _        -> auto

lemma normal_store_law c m s k j x i : c~Context, m~Model, s~Sort, k~Nat, j~Value, x~Value, i~Value
    ensures store_law c (normal_arrays (term.signature c) m) s k j x i
    proof
        let sig = term.signature c
        let n = normal_arrays sig m
        match s
            Arr ix w ->
                if sorted_at c n s k j x and index_and_value c n s i x
                    match normal_store sig m.domain s k j x
                        Some l ->
                            # Any number above the arrays in `j` and `x` will do as
                            # their bound: a form holding both gives one (`form_below`).
                            let f = Form j [(x, x)]
                            have form_below f
                            have sort_carries c m ix j (code f)
                            have sort_carries c m w x (code f)
                            have normal_store_in sig m.domain ix w k j x l (code f)
                            have index_indexed c n ix i
                            have normal_store_read sig m.domain ix w k j x l i
                            # What `n` is at these arguments, stated: without it Z3 runs out of work.
                            have n.store s k j x == Some l
                            have n.array_in s l
                            have n.select s l i == normal_select l i
                            have n.select s k i == normal_select k i
                        None   -> auto
                else
                    auto
            _        -> auto

lemma normal_sum_law c m s a b i : c~Context, m~Model, s~Sort, a~Nat, b~Nat, i~Value
    ensures sum_law c (normal_arrays (term.signature c) m) s a b i
    proof
        let sig = term.signature c
        let n = normal_arrays sig m
        match s
            Arr ix Int ->
                if sorted_at c n s a i (Integer 0) and n.array_in s b
                    match normal_sum sig m.domain s a b
                        Some l ->
                            have index_indexed c n ix i
                            have normal_sum_read sig m.domain ix Int a b l i
                        None   -> auto
                else
                    auto
            _          -> auto

lemma normal_lambda_law c m s env senv xs body i : c~Context, m~Model, s~Sort, env~List Value, senv~List Sort, xs~Sort,
                                                   body~Term, i~Value
    ensures lambda_law c (normal_arrays (term.signature c) m) s env senv xs body i
    proof
        auto

# The normal forms satisfy the array laws at every point (`arrays_ok_at`):
# `const`, `store` and `map +` read back what they built, and
# extensionality holds. `lambda`'s law holds vacuously (`normal_arrays`
# names no `lambda`), and so does `store`'s where `store` answers `None`
# (at an `Opaque` index sort). That reads and builds answer is
# `normal_select_total`, `normal_const_total`, `normal_sum_total` and
# `normal_store_total`.
export lemma normal_arrays_ok c m : c~Context, m~Model
    ensures forall s a b i j x env senv xs body : s~Sort, a~Nat, b~Nat, i~Value, j~Value, x~Value, env~List Value,
                                                  senv~List Sort, xs~Sort, body~Term,
                                                  arrays_ok_at c (normal_arrays (term.signature c) m) s a b i j x env senv xs body
    proof
        have normal_const_law c m s x i
        have normal_store_law c m s a j x i
        have normal_sum_law c m s a b i
        have normal_lambda_law c m s env senv xs body i
        have normal_extensional c m s a b

# ── The normal forms answer ──────────────────────────────────────────────────
# Reads, constant arrays and `map +` at every sort; stores where the normal
# forms can store (`storable`); `lambda` nowhere. With them `checks_sound`'s
# `arrays` premise is met pointwise, at the sorts the terms reach, not for
# every sort: `storable` fails in every context at some sort, such as
# `(Array (Array Int Bool) Int)`.

# At an index sort that isn't `Opaque`, `normalize` gives a form.
lemma storable_normalizes sig dom ix base stores : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, base~Value,
                                                   stores~List (Value, Value), index_kind sig dom ix != Opaque
    ensures normalize sig dom ix base stores != None
    proof
        match index_kind sig dom ix
            Listed es -> have listed_nonempty sig dom ix es
            _         -> auto

# A store at an `Opaque` index sort has no normal form.
lemma normal_store_opaque sig dom ix w k j x : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, w~Sort, k~Nat,
                                               j~Value, x~Value, index_kind sig dom ix == Opaque
    ensures normal_store sig dom (Arr ix w) k j x == None
    proof
        have index_of (Arr ix w) == Some ix

# A read of a normal form, at an index of its sort, is a value of the
# element sort, at every sort. (The index's sort is `gives_select`'s guard;
# the proof doesn't need it.)
export lemma normal_select_total c m s k i : c~Context, m~Model, s~Sort, k~Nat, i~Value
    ensures gives_select c (normal_arrays (term.signature c) m) s k i
    proof
        let sig = term.signature c
        let n = normal_arrays sig m
        match s
            Arr ix w ->
                if array_sort c s and n.array_in s k and of_sort c n ix i
                    match decode k
                        Some f ->
                            have normal_parts sig m.domain ix w k f k
                            have read_normal sig m.domain w f.stores f.base i ix k
                            have normal_sorted c m w (read_stores_at f.stores f.base i) k
                            # `select`'s value and its sort, stated: without them Z3 runs out of work.
                            have n.select s k i == Some (read_stores_at f.stores f.base i)
                            have of_sort c n w (read_stores_at f.stores f.base i)
                else
                    auto
            _        -> auto

# The constant array of a value of the element sort is an array, at every
# sort.
export lemma normal_const_total c m s v : c~Context, m~Model, s~Sort, v~Value
    ensures gives_const c (normal_arrays (term.signature c) m) s v
    proof
        match s
            Arr ix w -> if array_sort c s and of_sort c (normal_arrays (term.signature c) m) w v then have normal_constants c m ix w v else auto
            _        -> auto

# A store of an index and a value of the sorts into an array is an array,
# where the normal forms can store.
export lemma normal_store_total c m s k j x : c~Context, m~Model, s~Sort, k~Nat, j~Value, x~Value,
                                              storable (term.signature c) m.domain s
    ensures gives_store c (normal_arrays (term.signature c) m) s k j x
    proof
        let sig = term.signature c
        let n = normal_arrays sig m
        match s
            Arr ix w ->
                if sorted_at c n s k j x
                    match decode k
                        Some f ->
                            have storable_normalizes sig m.domain ix f.base ((j, x) :: f.stores)
                            match normalize sig m.domain ix f.base ((j, x) :: f.stores)
                                Some h ->
                                    let g = Form j [(x, x)]
                                    have form_below g
                                    have sort_carries c m ix j (code g)
                                    have sort_carries c m w x (code g)
                                    have normal_store_in sig m.domain ix w k j x (code h) (code g)
                else
                    auto
            _        -> auto

lemma sums_some sig dom ix sa sb ba bb is c : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, sa~List (Value, Value),
                                              sb~List (Value, Value), ba~Value, bb~Value, is~List Value, c~Nat,
                                              normal_value sig dom Int ba c, normal_value sig dom Int bb c,
                                              normal_stores sig dom ix Int sa c, normal_stores sig dom ix Int sb c
    ensures sums_at sa sb ba bb is != None
    proof
        match is
            []        -> auto
            j :: rest ->
                have read_normal sig dom Int sa ba j ix c
                have read_normal sig dom Int sb bb j ix c
                have sums_some sig dom ix sa sb ba bb rest c

# The sum of two canonical forms normalizes: at an `Opaque` index sort
# neither has stores, so the sum has none.
lemma sum_normalizes sig dom ix f g z st : sig~Sig, dom~(Nat -> List Sort -> Domain), ix~Sort, f~Form, g~Form, z~Int,
                                           st~List (Value, Value), canonical sig dom ix f.base f.stores,
                                           canonical sig dom ix g.base g.stores,
                                           sums_at f.stores g.stores f.base g.base (list.keys f.stores ++ list.keys g.stores) == Some st
    ensures normalize sig dom ix (Integer z) st != None
    proof
        if index_kind sig dom ix != Opaque
            have storable_normalizes sig dom ix (Integer z) st
        else
            have f.stores == [] and g.stores == []
            have st == []

# `map +` of two arrays of `Int`s is an array, at every sort: at an
# `Opaque` index sort both have no stores, so the sum is a constant.
export lemma normal_sum_total c m s a b : c~Context, m~Model, s~Sort, a~Nat, b~Nat
    ensures gives_sum c (normal_arrays (term.signature c) m) s a b
    proof
        let sig = term.signature c
        let dom = m.domain
        let n = normal_arrays sig m
        match s
            Arr ix Int ->
                if array_sort c s and n.array_in s a and n.array_in s b
                    match (decode a, decode b)
                        (Some f, Some g) ->
                            let c2 = a + b
                            have normal_parts sig dom ix Int a f c2
                            have normal_parts sig dom ix Int b g c2
                            let is = list.keys f.stores ++ list.keys g.stores
                            have sums_some sig dom ix f.stores g.stores f.base g.base is c2
                            match (f.base, g.base, sums_at f.stores g.stores f.base g.base is)
                                (Integer x, Integer y, Some st) ->
                                    have canonical sig dom ix f.base f.stores
                                    have canonical sig dom ix g.base g.stores
                                    have sum_normalizes sig dom ix f g (x + y) st
                                    have index_of (Arr ix Int) == Some ix
                                    have normal_sum sig dom (Arr ix Int) a b == numbered (normalize sig dom ix (Integer (x + y)) st)
                                    match normalize sig dom ix (Integer (x + y)) st
                                        Some h ->
                                            have normal_sum sig dom (Arr ix Int) a b == Some (code h)
                                            have normal_sum_in sig dom ix a b (code h)
                                            have n.sum s a b == Some (code h)
                                            have n.array_in s (code h)
                else
                    auto
            _          -> auto

# The four above at once, where the normal forms can store: every read and
# every build of an array but `lambda`'s. A corollary; at a non-storable
# sort the three that need no `storable` still hold.
export lemma normal_arrays_total c m s a b i j x : c~Context, m~Model, s~Sort, a~Nat, b~Nat, i~Value, j~Value, x~Value,
                                                   storable (term.signature c) m.domain s
    ensures arrays_total_but_lambda c (normal_arrays (term.signature c) m) s a b i j x
    proof
        have normal_select_total c m s a i
        have normal_const_total c m s x
        have normal_store_total c m s a j x
        have normal_sum_total c m s a b

# ── The base completion ──────────────────────────────────────────────────────

# `got` where it is a value of sort `s` in `n`, else `value_of`'s value of
# `s` with `n`'s constant arrays.
fn sorted_or c n s got -> r : c~Context, n~Model, s~Sort, got~Option Value, r~Option Value
    match got
        Some v -> if of_sort c n s v then Some v else value_of (term.signature c) n.const s
        None   -> value_of (term.signature c) n.const s

# Whether the `f`-th function is one of `c`'s and no definition of it:
# `term.defs c` has no entry for it, as the evaluator looks (`call`).
fn declared c f -> r : c~Context, f~Nat, r~Bool
    f < len (term.signature c).funs and term.definition (term.defs c) f == None

fn base_fun c n f vs -> r : c~Context, n~Model, f~Nat, vs~List Value, r~Option Value
    let sig = term.signature c
    if declared c f and values_of_sorts c n sig.funs[f].params vs then sorted_or c n sig.funs[f].result (n.funs f vs) else n.funs f vs

fn zero_or r -> n : r~Option Int, n~Int
    match r
        Some x -> x
        None   -> 0

fn base_sel c n d k j args v -> r : c~Context, n~Model, d~Nat, k~Nat, j~Nat, args~List Sort, v~Value, r~Option Value
    match query_sort c (SelAt d k j args v)
        Some s -> sorted_or c n s (n.wrong_sel d k j args v)
        None   -> n.wrong_sel d k j args v

# `normal_arrays` of `m`, with an answer of the sort needed put where `m`
# gives none or one of another sort, as follows. That this makes it total
# wherever that needs no fuel is not stated here: it is step (4)'s, in
# `completed`'s lemma.
# - each function that is no definition of `c` (`term.defs c` has no
#   entry for it), at arguments of its parameters' sorts, answers what `m`
#   says where that is a value of its result sort, else `value_of`'s value
#   of it; elsewhere, and at a definition, `m.funs` as it is (`refutes`
#   runs every definition as its body, so it never reads them);
# - `div_zero n` and `mod_zero n` answer what `m` says, else `0`;
# - `nth_out e xs i` answers what `m` says where that is of sort `e`, else
#   `value_of`'s value of `e`;
# - `wrong_sel d k j args v` answers what `m` says where that is of the
#   field's sort (field `j` of constructor `k` of `d` at `args`), else
#   `value_of`'s value of it.
# The arrays, the domains and the fuel are `normal_arrays`'. `value_of`
# takes `normal_arrays`' constants.
export fn completed_base c m -> r : c~Context, m~Model, r~Model
    let n = normal_arrays (term.signature c) m
    let funs = \f vs -> base_fun c n f vs
    let div = \i -> Some (zero_or (n.div_zero i))
    let md = \i -> Some (zero_or (n.mod_zero i))
    let nth = \e xs i -> sorted_or c n e (n.nth_out e xs i)
    let sel = \d k j args v -> base_sel c n d k j args v
    Model funs n.select n.const n.store n.sum n.lambda n.array_in n.differ div md nth sel n.domain n.fuel

# What the base completion keeps of `normal_arrays`: its arrays (every
# array field), domains and fuel.
export lemma completed_base_is c m s k l i j x v env senv xs body : c~Context, m~Model, s~Sort, k~Nat, l~Nat, i~Value,
                                                                    j~Value, x~Value, v~Value, env~List Value,
                                                                    senv~List Sort, xs~Sort, body~Term
    ensures (completed_base c m).domain == m.domain and (completed_base c m).fuel == m.fuel
        and (completed_base c m).array_in s k == (normal_arrays (term.signature c) m).array_in s k
        and (completed_base c m).select s k i == (normal_arrays (term.signature c) m).select s k i
        and (completed_base c m).const s v == (normal_arrays (term.signature c) m).const s v
        and (completed_base c m).store s k j x == (normal_arrays (term.signature c) m).store s k j x
        and (completed_base c m).sum s k l == (normal_arrays (term.signature c) m).sum s k l
        and (completed_base c m).lambda s env senv xs body == None
        and (completed_base c m).differ s k l == (normal_arrays (term.signature c) m).differ s k l

# The base completion says what `normal_arrays` says wherever that is of
# the sort the evaluator needs.
lemma base_said c m q x : c~Context, m~Model, q~Asked, x~Value,
                          said (normal_arrays (term.signature c) m) q == Some x,
                          said_ok c (normal_arrays (term.signature c) m) q x
    ensures said (completed_base c m) q == Some x

# Unfolding's definite answers in `normal_arrays` of `m`, which `refutes`
# evaluates in, are its answers in the base completion: a value `m` gives
# is kept wherever it is of the sort needed, and a value that isn't is no
# answer there (`WrongSort`).
export lemma completed_base_refines c m t v : c~Context, m~Model, t~Term, v~Value,
                                              eval_unfolding c (normal_arrays (term.signature c) m) t == Ok v
    ensures eval_unfolding c (completed_base c m) t == Ok v
    proof
        let n = normal_arrays (term.signature c) m
        let b = completed_base c m
        have base_said_all c m
        have base_same c m
        have levels_more c n b n.fuel n.fuel
        let lm = level Unfolding c n n.fuel
        let lb = level Unfolding c b b.fuel
        have value_mono lm lb Unfolding c n b [] [] [] t
        have refines_ok (value lm Unfolding c n [] [] t) (value lb Unfolding c b [] [] t) v

lemma base_said_all c m : c~Context, m~Model
    ensures forall q x : q~Asked, x~Value, said (normal_arrays (term.signature c) m) q == Some x,
                         said_ok c (normal_arrays (term.signature c) m) q x, said (completed_base c m) q == Some x
    proof
        have base_said c m q x

lemma base_same c m : c~Context, m~Model
    ensures (forall s a : s~Sort, a~Nat, (normal_arrays (term.signature c) m).array_in s a, (completed_base c m).array_in s a)
        and (forall u args e : u~Nat, args~List Sort, e~Nat, of_sort c (normal_arrays (term.signature c) m) (Unin u args) (Element e),
             of_sort c (completed_base c m) (Unin u args) (Element e))

# ── Unfolding a definition at its arguments ──────────────────────────────────

# The value of the `f`-th function's body, a definition, at arguments
# `vs` of its parameters' sorts, run in the base completion within `k`
# levels, as unfolding runs a call of it (`apply`); `Err NotTerminating`
# where unfolding doesn't run it (a recursive definition not marked
# terminating), and `Err IllSorted` if `f` is no definition or `vs` aren't
# of those sorts. That a call of `f` evaluated at fuel `k + 1` gives this
# value at level `k` is step (4)'s to state.
export fn unfolded c m f vs k -> r : c~Context, m~Model, f~Nat, vs~List Value, k~Nat, r~Result Unknown Value
    match term.definition (term.defs c) f
        Some d ->
            let n = completed_base c m
            if not (values_of_sorts c n (term.var_sorts d.params) vs)
                Err IllSorted
            else if unfolds d
                value (level Unfolding c n k) Unfolding c n (list.reverse (list.map (\v -> Ok v) vs)) (term.binder_env d.params) d.body
            else
                Err NotTerminating
        None   -> Err IllSorted

# Whether that gives a value.
export transparent fn unfolds_within c m f vs k -> r : c~Context, m~Model, f~Nat, vs~List Value, k~Nat, r~Bool
    match unfolded c m f vs k
        Ok _  -> True
        Err _ -> False

lemma envs_refine_self e : e~List (Result Unknown Value)
    ensures envs_refine e e
    proof
        match e
            []        -> auto
            _ :: rest -> have envs_refine_self rest

# More levels keep the value.
export lemma unfolds_within_more c m f vs k l : c~Context, m~Model, f~Nat, vs~List Value, k~Nat, l~Nat, k <= l,
                                                unfolds_within c m f vs k
    ensures unfolds_within c m f vs l and unfolded c m f vs l == unfolded c m f vs k
    proof
        let n = completed_base c m
        match term.definition (term.defs c) f
            Some d ->
                let env = list.reverse (list.map (\v -> Ok v) vs)
                have envs_refine_self env
                have levels_more c n n k l
                let lk = level Unfolding c n k
                let ll = level Unfolding c n l
                let senv = term.binder_env d.params
                have value_mono lk ll Unfolding c n n env env senv d.body
                match value lk Unfolding c n env senv d.body
                    Ok v  -> have refines_ok (value lk Unfolding c n env senv d.body) (value ll Unfolding c n env senv d.body) v
                    Err _ -> auto
            None   -> auto

# ── Instances of definitions ─────────────────────────────────────────────────
# What `smt.cert`'s `Unfold` step rests on (#893): a definition's
# body with closed arguments put in (`term.instance_of`) has, at the top,
# the value the body has where its parameters have the arguments' values;
# so where the definition's equation holds at those values, a call equals
# its instance. Neither the body nor an argument has a `lambda`: a
# `lambda`'s value is the model's array for its syntax and environment,
# which putting arguments in changes (#895). Nor a `forall`, which has no
# value (`Quantified`).
#
# Several lemmas below take the values' results as a list `rs` with
# `rs == list.map (\v -> Ok v) vs` rather than writing the `map` in their
# statement. There, nothing fixes the lambda's error type: such a lemma
# proves, but the fact `have` gives is about a `map` at another type than
# the `Result Unknown Value` its uses have, so it proves nothing there
# (#1505). `rs`'s type fixes it.

# One head applied in two environments to arguments with the same values
# and sorts, as one term or another of the same sort, gives the same value:
# `apply_cong` with the environments apart.
lemma conj_cong2 low mode c m e1 s1 e2 s2 xs ys : low~Lower, mode~Mode, c~Context, m~Model, e1~List (Result Unknown Value),
                                                  s1~List Sort, e2~List (Result Unknown Value), s2~List Sort, xs~List Term,
                                                  ys~List Term, values low mode c m e1 s1 xs == values low mode c m e2 s2 ys
    ensures conj low mode c m e1 s1 xs == conj low mode c m e2 s2 ys
    proof
        match (xs, ys)
            (_ :: xr, _ :: yr) -> have conj_cong2 low mode c m e1 s1 e2 s2 xr yr
            _                  -> auto

lemma disj_cong2 low mode c m e1 s1 e2 s2 xs ys : low~Lower, mode~Mode, c~Context, m~Model, e1~List (Result Unknown Value),
                                                  s1~List Sort, e2~List (Result Unknown Value), s2~List Sort, xs~List Term,
                                                  ys~List Term, values low mode c m e1 s1 xs == values low mode c m e2 s2 ys
    ensures disj low mode c m e1 s1 xs == disj low mode c m e2 s2 ys
    proof
        match (xs, ys)
            (_ :: xr, _ :: yr) -> have disj_cong2 low mode c m e1 s1 e2 s2 xr yr
            _                  -> auto

lemma adds_cong2 low mode c m e1 s1 e2 s2 xs ys : low~Lower, mode~Mode, c~Context, m~Model, e1~List (Result Unknown Value),
                                                  s1~List Sort, e2~List (Result Unknown Value), s2~List Sort, xs~List Term,
                                                  ys~List Term, values low mode c m e1 s1 xs == values low mode c m e2 s2 ys
    ensures adds low mode c m e1 s1 xs == adds low mode c m e2 s2 ys
    proof
        match (xs, ys)
            (_ :: xr, _ :: yr) -> have adds_cong2 low mode c m e1 s1 e2 s2 xr yr
            _                  -> auto

lemma prim_cong2 low mode c m e1 s1 e2 s2 t1 t2 op xs ys ss : low~Lower, mode~Mode, c~Context, m~Model,
                                                              e1~List (Result Unknown Value), s1~List Sort,
                                                              e2~List (Result Unknown Value), s2~List Sort, t1~Term, t2~Term,
                                                              op~Op, xs~List Term, ys~List Term, ss~List Sort,
                                                              values low mode c m e1 s1 xs == values low mode c m e2 s2 ys,
                                                              term.sorts_of (term.signature c) s1 xs == Ok ss,
                                                              term.sorts_of (term.signature c) s2 ys == Ok ss,
                                                              sort_here c s1 t1 == sort_here c s2 t2
    ensures prim low mode c m e1 s1 t1 op xs == prim low mode c m e2 s2 t2 op ys
    proof
        let sig = term.signature c
        have adds_cong2 low mode c m e1 s1 e2 s2 xs ys
        match op
            And -> have conj_cong2 low mode c m e1 s1 e2 s2 xs ys
            Or  -> have disj_cong2 low mode c m e1 s1 e2 s2 xs ys
            _   ->
                match (xs, ys)
                    ([_], [_])                   -> auto
                    ([a1, a2], [b1, b2])         ->
                        have term.sorts_of_cons sig s1 a1 [a2]
                        have term.sorts_of_cons sig s2 b1 [b2]
                    ([a1, a2, a3], [b1, b2, b3]) ->
                        have term.sorts_of_cons sig s1 a1 [a2, a3]
                        have term.sorts_of_cons sig s2 b1 [b2, b3]
                    _                            -> auto

lemma apply_cong2 low mode c m e1 s1 e2 s2 t1 t2 h xs ys ss : low~Lower, mode~Mode, c~Context, m~Model,
                                                              e1~List (Result Unknown Value), s1~List Sort,
                                                              e2~List (Result Unknown Value), s2~List Sort, t1~Term, t2~Term,
                                                              h~Head, xs~List Term, ys~List Term, ss~List Sort,
                                                              values low mode c m e1 s1 xs == values low mode c m e2 s2 ys,
                                                              term.sorts_of (term.signature c) s1 xs == Ok ss,
                                                              term.sorts_of (term.signature c) s2 ys == Ok ss,
                                                              sort_here c s1 t1 == sort_here c s2 t2
    ensures apply low mode c m e1 s1 t1 h xs == apply low mode c m e2 s2 t2 h ys
    proof
        match h
            Prim op   -> have prim_cong2 low mode c m e1 s1 e2 s2 t1 t2 op xs ys ss
            Sel _ _ _ ->
                match (xs, ys)
                    ([a], [b]) ->
                        have term.sorts_of_cons (term.signature c) s1 a []
                        have term.sorts_of_cons (term.signature c) s2 b []
                    _          -> auto
            _         -> auto

# How many results `bound` gives: one for each binding.
lemma bound_length low mode c m env senv bs : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                              senv~List Sort, bs~List (Name, Term)
    ensures len (bound low mode c m env senv bs) == len bs
    proof
        match bs
            []        -> auto
            _ :: rest -> have bound_length low mode c m env senv rest

# A `lambda`-free term of sort `st` in `s1` has the same value with more
# variables bound outside (`e2`, `s2`): it uses only `e1`'s.
lemma value_weaken low mode c m e1 s1 e2 s2 t st : low~Lower, mode~Mode, c~Context, m~Model, e1~List (Result Unknown Value),
                                                   s1~List Sort, e2~List (Result Unknown Value), s2~List Sort, t~Term,
                                                   st~Sort, len e1 == len s1, lambda_free t, term.quantifier_free t,
                                                   term.sort_of (term.signature c) s1 t == Ok st
    ensures value low mode c m (e1 ++ e2) (s1 ++ s2) t == value low mode c m e1 s1 t
    proof
        decreasing (term.measure t, 0)
        let sig = term.signature c
        match t
            Var i          ->
                have term.sort_of_var sig s1 i
                have list.head_drop i s1
                have list.drop_append_within i e1 e2
            App h args     ->
                have app_value low mode c m (e1 ++ e2) (s1 ++ s2) h args
                have app_value low mode c m e1 s1 h args
                have term.sort_of_app sig s1 h args
                have term.sort_weaken sig s1 s2 t st
                match term.sorts_of sig s1 args
                    Ok ss ->
                        have term.sorts_weaken sig s1 s2 args ss
                        have values_weaken low mode c m e1 s1 e2 s2 args ss
                        have apply_cong2 low mode c m (e1 ++ e2) (s1 ++ s2) e1 s1 t t h args args ss
            Let binds body ->
                have let_value low mode c m (e1 ++ e2) (s1 ++ s2) binds body
                have let_value low mode c m e1 s1 binds body
                have term.sort_of_let sig s1 binds body
                have term.bind_terms_measure binds
                have term.binds_quantifier_free_terms binds
                match term.sorts_of sig s1 (term.bind_terms binds)
                    Ok ss ->
                        let bs1 = bound low mode c m e1 s1 binds
                        have term.sorts_weaken sig s1 s2 (term.bind_terms binds) ss
                        have bound_weaken low mode c m e1 s1 e2 s2 binds ss
                        have bound_length low mode c m e1 s1 binds
                        have term.sorts_length sig s1 (term.bind_terms binds) ss
                        have term.bind_terms_length binds
                        have list.len_append (list.reverse bs1) e1
                        have list.len_append (list.reverse ss) s1
                        have list.append_assoc (list.reverse bs1) e1 e2
                        have list.append_assoc (list.reverse ss) s1 s2
                        have value_weaken low mode c m (list.reverse bs1 ++ e1) (list.reverse ss ++ s1) e2 s2 body st
            All _ _ _      -> auto

lemma values_weaken low mode c m e1 s1 e2 s2 ts ss : low~Lower, mode~Mode, c~Context, m~Model, e1~List (Result Unknown Value),
                                                     s1~List Sort, e2~List (Result Unknown Value), s2~List Sort, ts~List Term,
                                                     ss~List Sort, len e1 == len s1, all_lambda_free ts, term.all_quantifier_free ts,
                                                     term.sorts_of (term.signature c) s1 ts == Ok ss
    ensures values low mode c m (e1 ++ e2) (s1 ++ s2) ts == values low mode c m e1 s1 ts
    proof
        decreasing (term.measures ts, 1)
        match ts
            []        -> auto
            t :: rest ->
                have term.sorts_of_cons (term.signature c) s1 t rest
                match (term.sort_of (term.signature c) s1 t, term.sorts_of (term.signature c) s1 rest)
                    (Ok s, Ok sr) ->
                        have value_weaken low mode c m e1 s1 e2 s2 t s
                        have values_weaken low mode c m e1 s1 e2 s2 rest sr

lemma bound_weaken low mode c m e1 s1 e2 s2 bs ss : low~Lower, mode~Mode, c~Context, m~Model, e1~List (Result Unknown Value),
                                                    s1~List Sort, e2~List (Result Unknown Value), s2~List Sort,
                                                    bs~List (Name, Term), ss~List Sort, len e1 == len s1,
                                                    binds_lambda_free bs, term.binds_quantifier_free bs,
                                                    term.sorts_of (term.signature c) s1 (term.bind_terms bs) == Ok ss
    ensures bound low mode c m (e1 ++ e2) (s1 ++ s2) bs == bound low mode c m e1 s1 bs
    proof
        decreasing (term.binds_measure bs, 1)
        match bs
            []             -> auto
            (_, t) :: rest ->
                have term.sorts_of_cons (term.signature c) s1 t (term.bind_terms rest)
                match (term.sort_of (term.signature c) s1 t, term.sorts_of (term.signature c) s1 (term.bind_terms rest))
                    (Ok s, Ok sr) ->
                        have value_weaken low mode c m e1 s1 e2 s2 t s
                        have bound_weaken low mode c m e1 s1 e2 s2 rest sr

# `list.len_map` at `rs`, for `params_values`: `have list.len_map
# (\v -> Ok v) rest` there leaves the lambda's error type free, and so
# speaks of another `map` (#1505, as above).
lemma oks_length rs vs : rs~List (Result Unknown Value), vs~List Value, rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs
    proof
        match (rs, vs)
            (_ :: rr, _ :: vr) -> have oks_length rr vr
            _                  -> auto

# As many values as terms.
lemma values_length low mode c m env senv ts : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                               senv~List Sort, ts~List Term
    ensures len (values low mode c m env senv ts) == len ts
    proof
        match ts
            []        -> auto
            _ :: rest -> have values_length low mode c m env senv rest

# The `k`-th value is the value of the `k`-th term.
lemma values_nth low mode c m env senv ts k : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                              senv~List Sort, ts~List Term, k~Nat
    ensures match term.element k ts
        Some t -> term.element k (values low mode c m env senv ts) == Some (value low mode c m env senv t)
        None   -> term.element k (values low mode c m env senv ts) == None
    proof
        match ts
            []        -> auto
            _ :: rest -> if k == 0 then auto else have values_nth low mode c m env senv rest (k - 1)

# Putting closed `lambda`-free arguments `rargs` (of sorts `ps`, values
# `vs`) in for the variables past `e` gives the value the term has where
# those variables have the arguments' values.
lemma value_instance low mode c m e s ps rargs vs t st : low~Lower, mode~Mode, c~Context, m~Model,
                                                         e~List (Result Unknown Value), s~List Sort, ps~List Sort,
                                                         rargs~List Term, vs~List Value, t~Term, st~Sort,
                                                         len e == len s,
                                                         term.sorts_of (term.signature c) [] rargs == Ok ps,
                                                         values low mode c m [] [] rargs == list.map (\v -> Ok v) vs, all_lambda_free rargs,
                                                         term.all_quantifier_free rargs, lambda_free t, term.quantifier_free t,
                                                         term.sort_of (term.signature c) (s ++ ps) t == Ok st
    ensures value low mode c m (e ++ list.map (\v -> Ok v) vs) (s ++ ps) t == value low mode c m e s (term.instance_at (len e) rargs t)
    proof
        decreasing (term.measure t, 0)
        let sig = term.signature c
        have term.sorts_length sig [] rargs ps
        match t
            Var i          ->
                have term.sort_of_var sig (s ++ ps) i
                have list.len_append s ps
                have list.len_append e (list.map (\v -> Ok v) vs)
                have list.len_map (\v -> Ok v) vs
                have values_length low mode c m [] [] rargs
                if i < len e
                    have list.head_drop i e
                    have list.drop_append_within i e (list.map (\v -> Ok v) vs)
                else
                    let k = i - len e
                    have list.drop_append_past i e (list.map (\v -> Ok v) vs)
                    have list.drop_append_past i s ps
                    have term.sorts_nth sig [] rargs ps k
                    have values_nth low mode c m [] [] rargs k
                    match term.element k rargs
                        Some a ->
                            have all_lambda_free_nth rargs k a
                            match term.element k ps
                                Some sa ->
                                    have term.quantifier_free_element rargs k a
                                    have value_weaken low mode c m [] [] e s a sa
            App h args     ->
                let iargs = term.instances_at (len e) rargs args
                have app_value low mode c m (e ++ list.map (\v -> Ok v) vs) (s ++ ps) h args
                have app_value low mode c m e s h iargs
                have term.sort_of_app sig (s ++ ps) h args
                have term.instance_at_sort sig s ps rargs t st
                match term.sorts_of sig (s ++ ps) args
                    Ok ss ->
                        have term.instances_at_sorts sig s ps rargs args ss
                        have values_instance low mode c m e s ps rargs vs args ss
                        have apply_cong2 low mode c m (e ++ list.map (\v -> Ok v) vs) (s ++ ps) e s t (term.instance_at (len e) rargs t) h args iargs ss
            Let binds body ->
                let ibinds = term.binds_at (len e) rargs binds
                have let_value low mode c m (e ++ list.map (\v -> Ok v) vs) (s ++ ps) binds body
                have let_value low mode c m e s ibinds (term.instance_at (len e + len binds) rargs body)
                have term.sort_of_let sig (s ++ ps) binds body
                have term.bind_terms_measure binds
                have term.bind_terms_at (len e) rargs binds
                have term.binds_at_length (len e) rargs binds
                have term.binds_quantifier_free_terms binds
                match term.sorts_of sig (s ++ ps) (term.bind_terms binds)
                    Ok ss ->
                        let bs = bound low mode c m e s ibinds
                        have term.instances_at_sorts sig s ps rargs (term.bind_terms binds) ss
                        have bound_instance low mode c m e s ps rargs vs binds ss
                        have bound_length low mode c m e s ibinds
                        have term.sorts_length sig (s ++ ps) (term.bind_terms binds) ss
                        have term.bind_terms_length binds
                        have list.len_append (list.reverse bs) e
                        have list.len_append (list.reverse ss) s
                        have list.append_assoc (list.reverse bs) e (list.map (\v -> Ok v) vs)
                        have list.append_assoc (list.reverse ss) s ps
                        have value_instance low mode c m (list.reverse bs ++ e) (list.reverse ss ++ s) ps rargs vs body st
            All _ _ _      -> auto

lemma values_instance low mode c m e s ps rargs vs ts ss : low~Lower, mode~Mode, c~Context, m~Model,
                                                           e~List (Result Unknown Value), s~List Sort, ps~List Sort,
                                                           rargs~List Term, vs~List Value, ts~List Term, ss~List Sort,
                                                           len e == len s,
                                                           term.sorts_of (term.signature c) [] rargs == Ok ps,
                                                           values low mode c m [] [] rargs == list.map (\v -> Ok v) vs, all_lambda_free rargs,
                                                           term.all_quantifier_free rargs, all_lambda_free ts, term.all_quantifier_free ts,
                                                           term.sorts_of (term.signature c) (s ++ ps) ts == Ok ss
    ensures values low mode c m (e ++ list.map (\v -> Ok v) vs) (s ++ ps) ts
        == values low mode c m e s (term.instances_at (len e) rargs ts)
    proof
        decreasing (term.measures ts, 1)
        match ts
            []        -> auto
            t :: rest ->
                have term.sorts_of_cons (term.signature c) (s ++ ps) t rest
                match (term.sort_of (term.signature c) (s ++ ps) t, term.sorts_of (term.signature c) (s ++ ps) rest)
                    (Ok st, Ok sr) ->
                        have value_instance low mode c m e s ps rargs vs t st
                        have values_instance low mode c m e s ps rargs vs rest sr

lemma bound_instance low mode c m e s ps rargs vs bs ss : low~Lower, mode~Mode, c~Context, m~Model,
                                                          e~List (Result Unknown Value), s~List Sort, ps~List Sort,
                                                          rargs~List Term, vs~List Value, bs~List (Name, Term),
                                                          ss~List Sort, len e == len s,
                                                          term.sorts_of (term.signature c) [] rargs == Ok ps,
                                                          values low mode c m [] [] rargs == list.map (\v -> Ok v) vs, all_lambda_free rargs,
                                                          term.all_quantifier_free rargs, binds_lambda_free bs, term.binds_quantifier_free bs,
                                                          term.sorts_of (term.signature c) (s ++ ps) (term.bind_terms bs) == Ok ss
    ensures bound low mode c m (e ++ list.map (\v -> Ok v) vs) (s ++ ps) bs == bound low mode c m e s (term.binds_at (len e) rargs bs)
    proof
        decreasing (term.binds_measure bs, 1)
        match bs
            []             -> auto
            (_, t) :: rest ->
                have term.sorts_of_cons (term.signature c) (s ++ ps) t (term.bind_terms rest)
                match (term.sort_of (term.signature c) (s ++ ps) t, term.sorts_of (term.signature c) (s ++ ps) (term.bind_terms rest))
                    (Ok st, Ok sr) ->
                        have value_instance low mode c m e s ps rargs vs t st
                        have bound_instance low mode c m e s ps rargs vs rest sr

lemma all_lambda_free_nth ts k t : ts~List Term, k~Nat, t~Term, all_lambda_free ts, term.element k ts == Some t
    ensures lambda_free t
    proof
        match ts
            []        -> auto
            _ :: rest -> if k == 0 then auto else have all_lambda_free_nth rest (k - 1) t

# `map` over an append: `std.collection.list` has no such lemma (#1504);
# `rs` for the `map` (#1505, as above).
lemma oks_append rs xs ys : rs~List (Result Unknown Value), xs~List Value, ys~List Value,
                            rs == list.map (\v -> Ok v) (xs ++ ys)
    ensures rs == list.map (\v -> Ok v) xs ++ list.map (\v -> Ok v) ys
    proof
        match (xs, rs)
            (_ :: rest, _ :: rr) -> have oks_append rr rest ys
            _                    -> auto

# `map` over a reversal: `std.collection.list` has no such lemma (#1504);
# `rs` for the `map` (#1505, as above).
lemma oks_map_reversed rs vs : rs~List (Result Unknown Value), vs~List Value, rs == list.map (\v -> Ok v) vs
    ensures list.map (\v -> Ok v) (list.reverse vs) == list.reverse rs
    proof
        match (rs, vs)
            (r :: rr, v :: rest) ->
                have oks_map_reversed rr rest
                have list.reverse_cons_append rest v []
                have list.reverse_cons_append rr r []
                have list.append_nil (list.reverse (v :: rest))
                have list.append_nil (list.reverse (r :: rr))
                have oks_append (list.map (\v -> Ok v) (list.reverse rest ++ [v])) (list.reverse rest) [v]
            _                    -> auto

lemma values_append low mode c m env senv xs ys : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                  senv~List Sort, xs~List Term, ys~List Term
    ensures values low mode c m env senv (xs ++ ys) == values low mode c m env senv xs ++ values low mode c m env senv ys
    proof
        match xs
            []        -> auto
            _ :: rest -> have values_append low mode c m env senv rest ys

lemma values_reverse low mode c m env senv ts : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                                senv~List Sort, ts~List Term
    ensures values low mode c m env senv (list.reverse ts) == list.reverse (values low mode c m env senv ts)
    proof
        match ts
            []        -> auto
            t :: rest ->
                let rs = values low mode c m env senv rest
                let r = value low mode c m env senv t
                have values_reverse low mode c m env senv rest
                have list.reverse_cons_append rest t []
                have list.reverse_cons_append rs r []
                have list.append_nil (list.reverse (t :: rest))
                have list.append_nil (list.reverse (r :: rs))
                have values_append low mode c m env senv (list.reverse rest) [t]

lemma all_lambda_free_append xs ys : xs~List Term, ys~List Term, all_lambda_free xs, all_lambda_free ys
    ensures all_lambda_free (xs ++ ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have all_lambda_free_append rest ys

lemma all_lambda_free_reverse ts : ts~List Term, all_lambda_free ts
    ensures all_lambda_free (list.reverse ts)
    proof
        match ts
            []        -> auto
            t :: rest ->
                have all_lambda_free_reverse rest
                have list.reverse_cons_append rest t []
                have list.append_nil (list.reverse (t :: rest))
                have all_lambda_free_append (list.reverse rest) [t]

lemma all_known_of_oks vs : vs~List Value
    ensures all_known (list.map (\v -> Ok v) vs) == Ok vs
    proof
        match vs
            []        -> auto
            _ :: rest -> have all_known_of_oks rest

# The parameters of a binder list, `Var (k - 1)` … `Var 0`, have the
# values bound to them, in order (`rs` for the `map`: #1505, as above).
lemma params_values low mode c m rs vs e senv : low~Lower, mode~Mode, c~Context, m~Model, rs~List (Result Unknown Value),
                                                vs~List Value, e~List (Result Unknown Value), senv~List Sort,
                                                rs == list.map (\v -> Ok v) vs
    ensures values low mode c m (list.reverse rs ++ e) senv (params_from (len vs)) == rs
    proof
        match (rs, vs)
            (r :: rr, _ :: rest) ->
                have list.reverse_cons_append rr r e
                have oks_length rr rest
                have list.drop_append (list.reverse rr) (r :: e)
                have params_values low mode c m rr rest (r :: e) senv
            _                    -> auto

# Closed terms' values, where they are `vs`, are of their sorts.
lemma evals_of_sorts c m ts ss vs : c~Context, m~Model, ts~List Term, ss~List Sort, vs~List Value,
                                    term.sorts_of (term.signature c) [] ts == Ok ss, evals c m ts == list.map (\v -> Ok v) vs
    ensures fields_of_sort c m ss vs
    proof
        match (ts, vs)
            (t :: rest, v :: vr) ->
                have term.sorts_of_cons (term.signature c) [] t rest
                match (term.sort_of (term.signature c) [] t, term.sorts_of (term.signature c) [] rest)
                    (Ok s, Ok sr) ->
                        have eval_of_sort c m t s v
                        have evals_of_sorts c m rest sr vr
            ([], _)              -> have term.sorts_of_nil (term.signature c) []
            _                    -> auto

# Unfolding: a call of a defined function at closed arguments, where the
# definition's equation holds at their values, equals its body with the
# arguments put in. Neither has a `lambda`: a `lambda`'s value is the
# model's array for its syntax and environment, which putting arguments in
# changes. Nor a `forall`, which a context `cert.checks` accepts never has.
export lemma instance_meaning c m n d args vs : c~Context, m~Model, n~Nat, d~Def, args~List Term, vs~List Value,
                                                contains (term.defs c) (n, d),
                                                lambda_free d.body, all_lambda_free args,
                                                term.quantifier_free d.body, term.all_quantifier_free args,
                                                evals c m args == list.map (\v -> Ok v) vs,
                                                boolean c (App (Prim Eq) [App (Fun n) args, term.instance_of d.body args]),
                                                holds_at c m (definition_axiom n d) vs
    ensures holds c m (App (Prim Eq) [App (Fun n) args, term.instance_of d.body args])
    proof
        let sig = term.signature c
        let low = level AsGiven c m m.fuel
        let ss = term.var_sorts d.params
        let benv = term.binder_env d.params
        let ps = params_from (len d.params)
        let lhs = App (Fun n) ps
        let call_ = App (Fun n) args
        let inst = term.instance_of d.body args
        let env = list.reverse (list.map (\v -> Ok v) vs)
        # The sorts: the arguments' are the parameters', both calls'
        # `d.result`, and the body's and the instance's too.
        have term.def_of_context c n d
        have term.def_ok_def c n d
        have term.def_fun_params d
        have term.binder_env_def d.params
        have term.var_sorts_length d.params
        have term.check_term_def sig benv d.body d.result
        have term.sort_of_app sig [] (Prim Eq) [call_, inst]
        have term.sorts_of_cons sig [] call_ [inst]
        have term.sort_of_app sig [] (Fun n) args
        match term.sorts_of sig [] args
            Ok found ->
                have term.apply_fun sig n found
                have found == ss
                have term.instance_sort sig d.params d.body args d.result
                have params_sorted sig ss []
                have list.append_nil (list.reverse ss)
                have term.sort_of_app sig benv (Fun n) ps
                have term.apply_fun sig n ss
                # The arguments' values: `vs`, of the parameters' sorts.
                have evals_values c m args ss
                have evals_of_sorts c m args ss vs
                have fields_length c m ss vs
                # The equation at `vs`: the call of the parameters is the
                # model's answer at `vs`, as is `call_`.
                have definition_axiom_ok c n d
                have eq_value low AsGiven c m env benv lhs d.body
                have app_value low AsGiven c m env benv (Fun n) ps
                have list.append_nil env
                have params_values low AsGiven c m (list.map (\v -> Ok v) vs) vs [] benv
                have all_known_of_oks vs
                have len vs == len d.params
                have sort_here c benv lhs == Ok d.result
                have value low AsGiven c m env benv lhs == given c m d.result (Fun n) (m.funs n vs)
                have eval_is c m call_
                have closed c call_
                have app_value low AsGiven c m [] [] (Fun n) args
                have sort_here c [] call_ == Ok d.result
                have eval c m call_ == given c m d.result (Fun n) (m.funs n vs)
                # The body at `vs` is the instance.
                have term.sorts_reverse sig [] args ss
                have values_reverse low AsGiven c m [] [] args
                have oks_map_reversed (list.map (\v -> Ok v) vs) vs
                have all_lambda_free_reverse args
                have term.all_quantifier_free_reverse args
                have value_instance low AsGiven c m [] [] benv (list.reverse args) (list.reverse vs) d.body d.result
                have eval_is c m inst
                have closed c inst
                have value low AsGiven c m env benv d.body == eval c m inst
                have value low AsGiven c m env benv (App (Prim Eq) [lhs, d.body]) == Ok (Truth True)
                have eq_meaning c m call_ inst
                match (given c m d.result (Fun n) (m.funs n vs), value low AsGiven c m env benv d.body)
                    (Ok x, Ok y)  -> have equal (Ok x) (Ok y) == Ok (Truth (x == y))
                    (Err e, _)    -> have equal (Err e) (value low AsGiven c m env benv d.body) == Err e
                    (Ok x, Err e) -> have equal (Ok x) (Err e) == Err e
            Err _    -> auto

# The values of `ts`, if each has one.
export transparent fn known_values c m ts -> r : c~Context, m~Model, ts~List Term, r~Option (List Value)
    match ts
        []        -> Some []
        t :: rest ->
            match (eval c m t, known_values c m rest)
                (Ok v, Some vs) -> Some (v :: vs)
                _               -> None

lemma known_of_all c m ts vs : c~Context, m~Model, ts~List Term, vs~List Value, all_known (evals c m ts) == Ok vs
    ensures known_values c m ts == Some vs and evals c m ts == list.map (\v -> Ok v) vs
    proof
        match (ts, vs)
            (t :: rest, _ :: vr) -> have known_of_all c m rest vr
            _                    -> auto

# A call's arguments have values where the call has one.
export lemma call_args c m n args w : c~Context, m~Model, n~Nat, args~List Term, w~Value,
                                      eval c m (App (Fun n) args) == Ok w
    ensures match known_values c m args
        Some vs -> evals c m args == list.map (\v -> Ok v) vs
        None    -> False
    proof
        let sig = term.signature c
        let low = level AsGiven c m m.fuel
        have eval_is c m (App (Fun n) args)
        have term.sort_of_app sig [] (Fun n) args
        have app_value low AsGiven c m [] [] (Fun n) args
        match term.sorts_of sig [] args
            Ok ss ->
                have evals_values c m args ss
                have closed c (App (Fun n) args)
                match all_known (values low AsGiven c m [] [] args)
                    Ok vs ->
                        have known_of_all c m args vs
            Err _ -> have not (closed c (App (Fun n) args))

# ── The completed model ──────────────────────────────────────────────────────

# `of_sort` reads a model only through its arrays and its domains.
lemma of_sort_same c m n s v : c~Context, m~Model, n~Model, s~Sort, v~Value, m.domain == n.domain,
                               arrays: (forall t k : t~Sort, k~Nat, m.array_in t k == n.array_in t k)
    ensures of_sort c m s v == of_sort c n s v
    proof
        match (s, v)
            (Seq e, Sequence xs)            -> have all_of_sort_same c m n e xs
            (Arr _ _, ArrayElem k)          -> have arrays s k
            (Data d args, Constructed k fs) ->
                match term.ctor (term.signature c) d k
                    Some kc -> have fields_of_sort_same c m n (list.map (term.instantiate args) (term.field_sorts kc.fields)) fs
                    None    -> auto
            _                               -> auto

lemma all_of_sort_same c m n s vs : c~Context, m~Model, n~Model, s~Sort, vs~List Value, m.domain == n.domain,
                                    arrays: (forall t k : t~Sort, k~Nat, m.array_in t k == n.array_in t k)
    ensures all_of_sort c m s vs == all_of_sort c n s vs
    proof
        match vs
            []        -> auto
            v :: rest ->
                have of_sort_same c m n s v
                have all_of_sort_same c m n s rest

lemma fields_of_sort_same c m n ss vs : c~Context, m~Model, n~Model, ss~List Sort, vs~List Value, m.domain == n.domain,
                                        arrays: (forall t k : t~Sort, k~Nat, m.array_in t k == n.array_in t k)
    ensures fields_of_sort c m ss vs == fields_of_sort c n ss vs
    proof
        match (ss, vs)
            (s :: sr, v :: vr) ->
                have of_sort_same c m n s v
                have fields_of_sort_same c m n sr vr
            _                  -> auto

# Values of their sorts, as results.
lemma oks_of_values c m ss vs : c~Context, m~Model, ss~List Sort, vs~List Value, fields_of_sort c m ss vs
    ensures oks_of_sorts c m (list.map (\v -> Ok v) vs) ss
    proof
        match (ss, vs)
            (_ :: sr, _ :: vr) -> have oks_of_values c m sr vr
            _                  -> auto

# A definition's arguments, as `unfolded` binds them: values of its
# parameters' sorts, the last one `Var 0`.
lemma args_bound c m d vs : c~Context, m~Model, d~Def, vs~List Value, fields_of_sort c m (term.var_sorts d.params) vs
    ensures oks_of_sorts c m (list.reverse (list.map (\v -> Ok v) vs)) (term.binder_env d.params)
    proof
        have oks_of_values c m (term.var_sorts d.params) vs
        have oks_reversed c m (list.map (\v -> Ok v) vs) (term.var_sorts d.params)
        have term.binder_env_def d.params

lemma oks_reversed c m rs ss : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort, oks_of_sorts c m rs ss
    ensures oks_of_sorts c m (list.reverse rs) (list.reverse ss)
    proof
        have oks_reverse c m rs ss [] []
        have list.append_nil (list.reverse rs)
        have list.append_nil (list.reverse ss)

lemma definition_keys ds f : ds~List (Nat, Def), f~Nat, not (contains (list.keys ds) f)
    ensures term.definition ds f == None
    proof
        match ds
            []             -> auto
            (g, _) :: rest -> have definition_keys rest f

# A definition's answer in the completed model: its body's value within
# `fuel_of f vs` levels, where that is a value; else the base completion's.
fn completed_fun c m fuel_of f vs -> r : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), f~Nat, vs~List Value,
                                         r~Option Value
    match term.definition (term.defs c) f
        Some _ ->
            match unfolded c m f vs (fuel_of f vs)
                Ok v  -> Some v
                Err _ -> (completed_base c m).funs f vs
        None   -> (completed_base c m).funs f vs

# The base completion with each definition's value: the `f`-th function,
# a definition of `c`, at `vs` where `unfolds_within c m f vs (fuel_of f
# vs)`, answers `unfolded c m f vs (fuel_of f vs)`'s value; everywhere
# else, and every other field, is the base completion's. It keeps
# `normal_arrays`' arrays exactly. It is a witness for `invalid_sound`, not
# something `refutes` or `checks` runs.
export fn completed c m fuel_of -> r : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), r~Model
    let b = completed_base c m
    let funs = \f vs -> completed_fun c m fuel_of f vs
    Model funs b.select b.const b.store b.sum b.lambda b.array_in b.differ b.div_zero b.mod_zero b.nth_out b.wrong_sel b.domain b.fuel

# What it keeps of the base completion: every field but `funs`, and
# `funs` at a function that is no definition (`definition` is private, so
# this is stated over `list.keys (term.defs c)`).
export lemma completed_is c m fuel_of f vs s k l i j x v env senv xs body z e ws d ctor field args : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), f~Nat, vs~List Value, s~Sort, k~Nat, l~Nat,
                                                                                                     i~Value, j~Value, x~Value, v~Value, env~List Value, senv~List Sort, xs~Sort, body~Term, z~Int,
                                                                                                     e~Sort, ws~List Value, d~Nat, ctor~Nat, field~Nat, args~List Sort
    ensures (completed c m fuel_of).domain == (completed_base c m).domain
        and (completed c m fuel_of).fuel == (completed_base c m).fuel
        and (completed c m fuel_of).array_in s k == (completed_base c m).array_in s k
        and (completed c m fuel_of).select s k i == (completed_base c m).select s k i
        and (completed c m fuel_of).const s v == (completed_base c m).const s v
        and (completed c m fuel_of).store s k j x == (completed_base c m).store s k j x
        and (completed c m fuel_of).sum s k l == (completed_base c m).sum s k l
        and (completed c m fuel_of).lambda s env senv xs body == (completed_base c m).lambda s env senv xs body
        and (completed c m fuel_of).differ s k l == (completed_base c m).differ s k l
        and (completed c m fuel_of).div_zero z == (completed_base c m).div_zero z
        and (completed c m fuel_of).mod_zero z == (completed_base c m).mod_zero z
        and (completed c m fuel_of).nth_out e ws z == (completed_base c m).nth_out e ws z
        and (completed c m fuel_of).wrong_sel d ctor field args v == (completed_base c m).wrong_sel d ctor field args v
        and (not (contains (list.keys (term.defs c)) f)
             implies (completed c m fuel_of).funs f vs == (completed_base c m).funs f vs)
    proof
        if contains (list.keys (term.defs c)) f
            auto
        else
            have definition_keys (term.defs c) f

# The field `j` of constructor `k` of a sort `(d args)` of the context is
# a sort of it.
lemma field_sort_ok c d args k j kc fd : c~Context, d~Nat, args~List Sort, k~Nat, j~Nat, kc~term.Ctor, fd~term.Field,
                                         term.sort_ok (term.signature c) 0 (Data d args),
                                         term.ctor (term.signature c) d k == Some kc, term.element j kc.fields == Some fd
    ensures term.sort_ok (term.signature c) 0 (term.instantiate args fd.sort)
    proof
        let sig = term.signature c
        let np = len sig.datatypes[d].params
        have term.datatypes_hold c d
        have term.datatype_ok_def sig d
        have term.ctor_fields_ok sig np sig.datatypes[d].ctors k kc
        have field_sort_in sig np kc.fields j fd
        have term.instantiate_ok sig np args fd.sort

lemma field_sort_in sig np fs j fd : sig~Sig, np~Nat, fs~List term.Field, j~Nat, fd~term.Field,
                                     term.sorts_ok sig np (term.field_sorts fs), term.element j fs == Some fd
    ensures term.sort_ok sig np fd.sort
    proof
        match fs
            []        -> auto
            _ :: rest -> if j == 0 then auto else have field_sort_in sig np rest (j - 1) fd

# `sorted_or` gives a value of `s` where `s` is a sort of the context.
lemma sorted_or_sorts c m s got : c~Context, m~Model, s~Sort, got~Option Value, term.sort_ok (term.signature c) 0 s
    ensures answers_with c (normal_arrays (term.signature c) m) s (sorted_or c (normal_arrays (term.signature c) m) s got)
    proof
        have normal_sort_value c m s

# A definition's body, run as `unfolded` runs it, gives a value of its
# result sort where it gives one.
lemma unfolded_sorted c m f d vs k : c~Context, m~Model, f~Nat, d~Def, vs~List Value, k~Nat,
                                     term.definition (term.defs c) f == Some d,
                                     fields_of_sort c (completed_base c m) (term.var_sorts d.params) vs
    ensures match unfolded c m f vs k
        Ok u  -> of_sort c (completed_base c m) d.result u
        Err _ -> True
    proof
        let sig = term.signature c
        let b = completed_base c m
        let env = list.reverse (list.map (\v -> Ok v) vs)
        have term.definition_listed (term.defs c) f d
        have term.def_of_context c f d
        have term.def_ok_def c f d
        have term.def_fun_params d
        have term.funs_well_sorted c f
        have args_bound c b d vs
        have term.binder_env_def d.params
        have term.sorts_ok_reverse_append sig (term.var_sorts d.params) []
        have list.append_nil (list.reverse (term.var_sorts d.params))
        have term.check_term_def sig (term.binder_env d.params) d.body d.result
        have levels_sorted c b k
        have value_sorted (level Unfolding c b k) Unfolding c b env (term.binder_env d.params) d.body d.result
        match unfolded c m f vs k
            Ok u  -> have unfolded_body c m f vs k u
            Err _ -> auto

# What `unfolded` gives, where it gives a value: the body's value, at
# arguments of the parameters' sorts.
lemma unfolded_body c m f vs k u : c~Context, m~Model, f~Nat, vs~List Value, k~Nat, u~Value, unfolded c m f vs k == Ok u
    ensures match term.definition (term.defs c) f
        Some d -> value (level Unfolding c (completed_base c m) k) Unfolding c (completed_base c m) (list.reverse (list.map (\v -> Ok v) vs)) (term.binder_env d.params) d.body == Ok u
        None   -> False

# Where the body gives a value, the completed model answers it.
lemma completed_fun_def c m fuel_of f d vs u : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), f~Nat, d~Def,
                                               vs~List Value, u~Value, term.definition (term.defs c) f == Some d,
                                               unfolded c m f vs (fuel_of f vs) == Ok u
    ensures (completed c m fuel_of).funs f vs == Some u

# A definition's answer, where its body gives a value within `fuel_of`'s
# levels, is of its result sort.
lemma completed_gives_def c m fuel_of f d vs : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), f~Nat, d~Def,
                                               vs~List Value, term.definition (term.defs c) f == Some d,
                                               values_of_sorts c (completed_base c m) (term.var_sorts d.params) vs,
                                               unfolds_within c m f vs (fuel_of f vs)
    ensures gives_fun c (completed c m fuel_of) f vs
    proof
        let sig = term.signature c
        let b = completed_base c m
        let cm = completed c m fuel_of
        have term.definition_listed (term.defs c) f d
        have term.def_of_context c f d
        have term.def_ok_def c f d
        have term.def_fun_params d
        have unfolded_sorted c m f d vs (fuel_of f vs)
        match unfolded c m f vs (fuel_of f vs)
            Ok u  ->
                have completed_fun_def c m fuel_of f d vs u
                have of_sort_same c cm b d.result u
                have answers_with c cm sig.funs[f].result (cm.funs f vs)
            Err _ -> auto

# Total: the completed model answers every read, with a value of the sort
# needed (`gives`): a definition by `terminates`, the rest by the base
# completion.
#
# `terminates`, here and in the three lemmas after, says that each call of
# a definition finishes within the fuel `fuel_of` gives, at every list of
# values of its parameters' sorts in `completed_base`. At an array sort
# those values are fewer than SMT-LIB's arrays: the arrays with finitely
# many stores, or at an `Opaque` index sort the constant arrays only. So
# it is weaker than "the definition terminates": a definition that reads
# an array can meet it and have no solution in SMT-LIB (two examples at
# `defs_array_free`, which `refutes` asks so that this doesn't matter).
export lemma completed_total c m fuel_of r : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), r~Read,
                                             terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                          values_of_sorts c (completed_base c m) (term.var_sorts d.params) vs,
                                                          unfolds_within c m n vs (fuel_of n vs))
    ensures gives c (completed c m fuel_of) r
    proof
        let sig = term.signature c
        let nm = normal_arrays sig m
        let b = completed_base c m
        let cm = completed c m fuel_of
        match r
            FunAt f vs              ->
                have term.funs_well_sorted c f
                if f < len sig.funs and values_of_sorts c cm sig.funs[f].params vs
                    have fields_of_sort_same c cm nm sig.funs[f].params vs
                    match term.definition (term.defs c) f
                        Some d ->
                            have term.definition_listed (term.defs c) f d
                            have term.def_of_context c f d
                            have term.def_ok_def c f d
                            have term.def_fun_params d
                            have fields_of_sort_same c cm b (term.var_sorts d.params) vs
                            have terminates f d vs
                            have completed_gives_def c m fuel_of f d vs
                        None   ->
                            have sorted_or_sorts c m sig.funs[f].result (nm.funs f vs)
                            match sorted_or c nm sig.funs[f].result (nm.funs f vs)
                                Some u -> have of_sort_same c cm nm sig.funs[f].result u
                                None   -> auto
                else
                    auto
            DivZeroAt _             -> auto
            ModZeroAt _             -> auto
            NthOutAt e xs i         ->
                if term.sort_ok sig 0 e
                    have sorted_or_sorts c m e (nm.nth_out e xs i)
                    have all_of_sort_same c cm nm e xs
                    match sorted_or c nm e (nm.nth_out e xs i)
                        Some u -> have of_sort_same c cm nm e u
                        None   -> auto
                else
                    auto
            WrongSelAt d k j args v ->
                match term.ctor sig d k
                    Some kc ->
                        match term.element j kc.fields
                            Some fd ->
                                if term.sort_ok sig 0 (Data d args)
                                    let fs = term.instantiate args fd.sort
                                    have field_sort_ok c d args k j kc fd
                                    have sorted_or_sorts c m fs (nm.wrong_sel d k j args v)
                                    have of_sort_same c cm nm (Data d args) v
                                    match sorted_or c nm fs (nm.wrong_sel d k j args v)
                                        Some u -> have of_sort_same c cm nm fs u
                                        None   -> auto
                                else
                                    auto
                            None    -> auto
                    None    -> auto

# The completed model answers every read, as one fact.
lemma completed_total_all c m fuel_of : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat),
                                        terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                     values_of_sorts c (completed_base c m) (term.var_sorts d.params) vs,
                                                     unfolds_within c m n vs (fuel_of n vs))
    ensures forall r : r~Read, gives c (completed c m fuel_of) r
    proof
        have completed_total c m fuel_of r

# The completed model's arrays are `normal_arrays`', so it answers the
# array questions where `normal_arrays` does.
lemma completed_gives_arrays c m fuel_of s a b i j x : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), s~Sort, a~Nat,
                                                       b~Nat, i~Value, j~Value, x~Value
    ensures gives_select c (completed c m fuel_of) s a i == gives_select c (normal_arrays (term.signature c) m) s a i
        and gives_const c (completed c m fuel_of) s x == gives_const c (normal_arrays (term.signature c) m) s x
        and gives_sum c (completed c m fuel_of) s a b == gives_sum c (normal_arrays (term.signature c) m) s a b
        and gives_store c (completed c m fuel_of) s a j x == gives_store c (normal_arrays (term.signature c) m) s a j x
    proof
        let cm = completed c m fuel_of
        let nm = normal_arrays (term.signature c) m
        match s
            Arr ix w ->
                have of_sort_same c cm nm ix i
                have of_sort_same c cm nm ix j
                have of_sort_same c cm nm w x
                have gives_const c cm s x == gives_const c nm s x
                have gives_sum c cm s a b == gives_sum c nm s a b
                have gives_store c cm s a j x == gives_store c nm s a j x
                match nm.select s a i
                    Some v -> have of_sort_same c cm nm w v
                    None   -> auto
            _        -> auto

lemma completed_arrays c m fuel_of : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat)
    ensures forall s2 a2 b2 i2 x2 : s2~Sort, a2~Nat, b2~Nat, i2~Value, x2~Value,
                                    gives_select c (completed c m fuel_of) s2 a2 i2 and gives_const c (completed c m fuel_of) s2 x2
                                    and gives_sum c (completed c m fuel_of) s2 a2 b2
    proof
        have normal_select_total c m s2 a2 i2
        have normal_const_total c m s2 x2
        have normal_sum_total c m s2 a2 b2
        have completed_gives_arrays c m fuel_of s2 a2 b2 i2 i2 x2

lemma completed_stores c m fuel_of : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat)
    ensures forall s2 a2 j2 x2 : s2~Sort, a2~Nat, j2~Value, x2~Value,
                                 storable (term.signature c) (completed c m fuel_of).domain s2
                                 implies gives_store c (completed c m fuel_of) s2 a2 j2 x2
    proof
        if storable (term.signature c) m.domain s2
            have normal_store_total c m s2 a2 j2 x2
            have completed_gives_arrays c m fuel_of s2 a2 a2 j2 j2 x2
        else
            auto

# The completed model satisfies the array laws at every point, as
# `normal_arrays` does (`normal_arrays_ok`). It keeps `normal_arrays`'
# arrays, domains, reads and builds (`completed_is`, `completed_base_is`),
# and names no `lambda`, so `lambda`'s law holds vacuously.
export lemma completed_arrays_ok c m fuel_of : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat)
    ensures forall s a b i j x env senv xs body : s~Sort, a~Nat, b~Nat, i~Value, j~Value, x~Value, env~List Value,
                                                  senv~List Sort, xs~Sort, body~Term,
                                                  arrays_ok_at c (completed c m fuel_of) s a b i j x env senv xs body
    proof
        have normal_arrays_ok c m
        have completed_ok_at c m fuel_of s a b i j x env senv xs body

# It answers every read and every build of an array but `lambda`'s where
# the normal forms can store, as `normal_arrays_total`.
export lemma completed_arrays_total c m fuel_of s a b i j x : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), s~Sort,
                                                              a~Nat, b~Nat, i~Value, j~Value, x~Value,
                                                              storable (term.signature c) m.domain s
    ensures arrays_total_but_lambda c (completed c m fuel_of) s a b i j x
    proof
        have normal_arrays_total c m s a b i j x
        have completed_gives_arrays c m fuel_of s a b i j x

# A value is of a sort in the completed model exactly when it is in
# `normal_arrays`: they have the same domains and arrays.
lemma completed_of_sort c m fuel_of s v : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), s~Sort, v~Value
    ensures of_sort c (completed c m fuel_of) s v == of_sort c (normal_arrays (term.signature c) m) s v
    proof
        have completed_array_in c m fuel_of
        have of_sort_same c (completed c m fuel_of) (normal_arrays (term.signature c) m) s v

# The laws at one point are `normal_arrays`' there.
lemma completed_ok_at c m fuel_of s a b i j x env senv xs body : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat),
                                                                 s~Sort, a~Nat, b~Nat, i~Value, j~Value, x~Value,
                                                                 env~List Value, senv~List Sort, xs~Sort, body~Term,
                                                                 arrays_ok_at c (normal_arrays (term.signature c) m) s a b i j x env senv xs body
    ensures arrays_ok_at c (completed c m fuel_of) s a b i j x env senv xs body
    proof
        have completed_const_law c m fuel_of s x i
        have completed_store_law c m fuel_of s a j x i
        have completed_sum_law c m fuel_of s a b i
        have completed_lambda_law c m fuel_of s env senv xs body i
        have completed_ext_law c m fuel_of s a b

# The completed model's array fields are `normal_arrays`', and it names no
# `lambda`.
lemma completed_fields c m fuel_of s k l i j x env senv xs body : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat),
                                                                  s~Sort, k~Nat, l~Nat, i~Value, j~Value, x~Value,
                                                                  env~List Value, senv~List Sort, xs~Sort, body~Term
    ensures (completed c m fuel_of).array_in s k == (normal_arrays (term.signature c) m).array_in s k
        and (completed c m fuel_of).select s k i == (normal_arrays (term.signature c) m).select s k i
        and (completed c m fuel_of).const s x == (normal_arrays (term.signature c) m).const s x
        and (completed c m fuel_of).store s k j x == (normal_arrays (term.signature c) m).store s k j x
        and (completed c m fuel_of).sum s k l == (normal_arrays (term.signature c) m).sum s k l
        and (completed c m fuel_of).lambda s env senv xs body == None
        and (completed c m fuel_of).differ s k l == (normal_arrays (term.signature c) m).differ s k l
    proof
        have completed_is c m fuel_of 0 [] s k l i j x x env senv xs body 0 s [] 0 0 0 []
        have completed_base_is c m s k l i j x x env senv xs body

lemma completed_const_law c m fuel_of s x i : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), s~Sort, x~Value,
                                              i~Value, const_law c (normal_arrays (term.signature c) m) s x i
    ensures const_law c (completed c m fuel_of) s x i
    proof
        match s
            Arr ix w ->
                have completed_of_sort c m fuel_of ix i
                have completed_of_sort c m fuel_of w x
                match (normal_arrays (term.signature c) m).const s x
                    Some k -> have completed_fields c m fuel_of s k k i i x [] [] s (term.Var 0)
                    None   -> have completed_fields c m fuel_of s 0 0 i i x [] [] s (term.Var 0)
            _        -> auto

lemma completed_store_law c m fuel_of s k j x i : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), s~Sort, k~Nat,
                                                  j~Value, x~Value, i~Value,
                                                  store_law c (normal_arrays (term.signature c) m) s k j x i
    ensures store_law c (completed c m fuel_of) s k j x i
    proof
        match s
            Arr ix w ->
                have completed_of_sort c m fuel_of ix i
                have completed_of_sort c m fuel_of ix j
                have completed_of_sort c m fuel_of w x
                have completed_fields c m fuel_of s k k i j x [] [] s (term.Var 0)
                have sorted_at c (completed c m fuel_of) s k j x == sorted_at c (normal_arrays (term.signature c) m) s k j x
                match (normal_arrays (term.signature c) m).store s k j x
                    Some l -> have completed_fields c m fuel_of s l l i j x [] [] s (term.Var 0)
                    None   -> auto
            _        -> auto

lemma completed_sum_law c m fuel_of s a b i : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), s~Sort, a~Nat, b~Nat,
                                              i~Value, sum_law c (normal_arrays (term.signature c) m) s a b i
    ensures sum_law c (completed c m fuel_of) s a b i
    proof
        match s
            Arr ix Int ->
                have completed_of_sort c m fuel_of ix i
                have completed_of_sort c m fuel_of Int (Integer 0)
                have completed_fields c m fuel_of s a b i i (Integer 0) [] [] s (term.Var 0)
                have completed_fields c m fuel_of s b a i i (Integer 0) [] [] s (term.Var 0)
                have sorted_at c (completed c m fuel_of) s a i (Integer 0) == sorted_at c (normal_arrays (term.signature c) m) s a i (Integer 0)
                match (normal_arrays (term.signature c) m).sum s a b
                    Some l -> have completed_fields c m fuel_of s l l i i (Integer 0) [] [] s (term.Var 0)
                    None   -> auto
            _          -> auto

lemma completed_lambda_law c m fuel_of s env senv xs body i : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat),
                                                              s~Sort, env~List Value, senv~List Sort, xs~Sort,
                                                              body~Term, i~Value
    ensures lambda_law c (completed c m fuel_of) s env senv xs body i
    proof
        have completed_fields c m fuel_of s 0 0 i i i env senv xs body

lemma completed_ext_law c m fuel_of s a b : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), s~Sort, a~Nat, b~Nat,
                                            ext_law c (normal_arrays (term.signature c) m) s a b
    ensures ext_law c (completed c m fuel_of) s a b
    proof
        match s
            Arr ix w ->
                let i = (normal_arrays (term.signature c) m).differ s a b
                have completed_of_sort c m fuel_of ix i
                have completed_fields c m fuel_of s a b i i i [] [] s (term.Var 0)
                have completed_fields c m fuel_of s b a i i i [] [] s (term.Var 0)
            _        -> auto

# In the completed model every closed term of the context that it can
# evaluate (`buildable`) has a value: it answers every read
# (`completed_total`), and every array `buildable` allows
# (`normal_arrays_total`).
export lemma completed_has_value c m fuel_of t s : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), t~Term, s~Sort,
                                                   terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                                values_of_sorts c (completed_base c m) (term.var_sorts d.params) vs,
                                                                unfolds_within c m n vs (fuel_of n vs)),
                                                   term.sort_of (term.signature c) [] t == Ok s, buildable c m t
    ensures has_value c (completed c m fuel_of) t
    proof
        let cm = completed c m fuel_of
        have completed_total_all c m fuel_of
        have completed_arrays c m fuel_of
        have completed_stores c m fuel_of
        have value_total (level AsGiven c cm cm.fuel) True c cm [] [] t s
        have eval c cm t == value (level AsGiven c cm cm.fuel) AsGiven c cm [] [] t

# ── Unfolding in the base completion agrees with the meaning in `completed`

# Whether `r1` and `r2` are the same value wherever both are values.
fn agree r1 r2 -> b : r1~Result Unknown Value, r2~Result Unknown Value, b~Bool
    match (r1, r2)
        (Ok x, Ok y) -> x == y
        _            -> True

fn envs_agree e1 e2 -> b : e1~List (Result Unknown Value), e2~List (Result Unknown Value), b~Bool
    match (e1, e2)
        ([], [])           -> True
        (x :: xr, y :: yr) -> agree x y and envs_agree xr yr
        _                  -> False

fn bools_agree p q -> b : p~Result Unknown Bool, q~Result Unknown Bool, b~Bool
    match (p, q)
        (Ok x, Ok y) -> x == y
        _            -> True

lemma at_agree e1 e2 i : e1~List (Result Unknown Value), e2~List (Result Unknown Value), i~Nat, envs_agree e1 e2
    ensures agree (at e1 i) (at e2 i)
    proof
        match (e1, e2)
            (_ :: xr, _ :: yr) -> if i == 0 then auto else have at_agree xr yr (i - 1)
            _                  -> auto

lemma agree_reverse a b e1 e2 : a~List (Result Unknown Value), b~List (Result Unknown Value), e1~List (Result Unknown Value),
                                e2~List (Result Unknown Value), envs_agree a b, envs_agree e1 e2
    ensures envs_agree (list.reverse a ++ e1) (list.reverse b ++ e2)
    proof
        match (a, b)
            (x :: ar, y :: br) ->
                have list.reverse_cons_append ar x e1
                have list.reverse_cons_append br y e2
                have agree_reverse ar br (x :: e1) (y :: e2)
            _                  ->
                have len (list.reverse a) == len a
                have len (list.reverse b) == len b

# Where both lists are values, they are the same.
lemma known_agree e1 e2 : e1~List (Result Unknown Value), e2~List (Result Unknown Value), envs_agree e1 e2
    ensures match (all_known e1, all_known e2)
        (Ok v1, Ok v2) -> v1 == v2
        _              -> True
    proof
        match (e1, e2)
            (_ :: xr, _ :: yr) -> have known_agree xr yr
            _                  -> auto

lemma concat_agree e1 e2 : e1~List (Result Unknown Value), e2~List (Result Unknown Value), envs_agree e1 e2
    ensures match (concat_all e1, concat_all e2)
        (Ok v1, Ok v2) -> v1 == v2
        _              -> True
    proof
        match (e1, e2)
            (_ :: xr, _ :: yr) -> have concat_agree xr yr
            _                  -> auto

# The base completion and `completed` read the same everywhere but at a
# definition's `funs`, so `given` is the same in both.
lemma given_same c m fuel_of s h got : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), s~Sort, h~Head, got~Option Value
    ensures given c (completed_base c m) s h got == given c (completed c m fuel_of) s h got
    proof
        match got
            Some v -> have of_sort_same c (completed_base c m) (completed c m fuel_of) s v
            None   -> auto

# Where a call reads the model (the meaning, or a function that is no
# definition), it is what the model answers, or an error.
lemma call_read low mode c n senv t f rs : low~Lower, mode~Mode, c~Context, n~Model, senv~List Sort, t~Term, f~Nat,
                                           rs~List (Result Unknown Value), mode == AsGiven or term.definition (term.defs c) f == None
    ensures match (all_known rs, sort_here c senv t)
        (Ok vs, Ok s) -> call low mode c n senv t f rs == given c n s (Fun f) (n.funs f vs)
        _             ->
            match call low mode c n senv t f rs
                Ok _  -> False
                Err _ -> True

# Unfolding a call of a definition runs its body, if it is one `refutes`
# runs.
lemma call_unfold low c n senv t f rs d : low~Lower, c~Context, n~Model, senv~List Sort, t~Term, f~Nat,
                                          rs~List (Result Unknown Value), d~Def, term.definition (term.defs c) f == Some d
    ensures call low Unfolding c n senv t f rs
        == (if unfolds d then low.value (list.reverse rs) (term.binder_env d.params) d.body else Err NotTerminating)

# A body's value within `k` levels is its value within any number of
# levels, where that gives one, at arguments that refine.
lemma body_levels c b j k e1 e2 senv t u : c~Context, b~Model, j~Nat, k~Nat, e1~List (Result Unknown Value),
                                           e2~List (Result Unknown Value), senv~List Sort, t~Term, u~Value, envs_refine e1 e2,
                                           value (level Unfolding c b k) Unfolding c b e2 senv t == Ok u
    ensures agree ((level Unfolding c b j).value e1 senv t) (Ok u)
    proof
        if j == 0
            auto
        else
            let lj = level Unfolding c b (j - 1)
            let lk = level Unfolding c b k
            have envs_refine_self e2
            if j - 1 <= k
                have levels_more c b b (j - 1) k
                have value_mono lj lk Unfolding c b b e1 e2 senv t
                match value lj Unfolding c b e1 senv t
                    Ok v  -> have refines_ok (value lj Unfolding c b e1 senv t) (value lk Unfolding c b e2 senv t) v
                    Err _ -> auto
            else
                have levels_more c b b k (j - 1)
                have value_mono lk lj Unfolding c b b e2 e2 senv t
                have refines_ok (value lk Unfolding c b e2 senv t) (value lj Unfolding c b e2 senv t) u
                have levels_more c b b (j - 1) (j - 1)
                have value_mono lj lj Unfolding c b b e1 e2 senv t
                match value lj Unfolding c b e1 senv t
                    Ok v  -> have refines_ok (value lj Unfolding c b e1 senv t) (value lj Unfolding c b e2 senv t) v
                    Err _ -> auto

# A definition's answer in `completed`, at arguments of its parameters'
# sorts: its body's value within `fuel_of`'s levels, of its result sort.
lemma completed_def_answer c m fuel_of f d vs : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), f~Nat, d~Def,
                                                vs~List Value, term.definition (term.defs c) f == Some d,
                                                fields_of_sort c (completed c m fuel_of) (term.var_sorts d.params) vs,
                                                terminates: (forall n e ws : n~Nat, e~Def, ws~List Value, contains (term.defs c) (n, e),
                                                             values_of_sorts c (completed_base c m) (term.var_sorts e.params) ws,
                                                             unfolds_within c m n ws (fuel_of n ws))
    ensures match unfolded c m f vs (fuel_of f vs)
        Ok u  ->
            (completed c m fuel_of).funs f vs == Some u and of_sort c (completed c m fuel_of) d.result u
                and value (level Unfolding c (completed_base c m) (fuel_of f vs)) Unfolding c (completed_base c m) (list.reverse (list.map (\v -> Ok v) vs)) (term.binder_env d.params) d.body == Ok u
        Err _ -> False
    proof
        let b = completed_base c m
        let cm = completed c m fuel_of
        have term.definition_listed (term.defs c) f d
        have fields_of_sort_same c cm b (term.var_sorts d.params) vs
        have terminates f d vs
        let k = fuel_of f vs
        have unfolded_sorted c m f d vs k
        match unfolded c m f vs k
            Ok u  ->
                have completed_fun_def c m fuel_of f d vs u
                have of_sort_same c cm b d.result u
                have unfolded_body c m f vs k u
            Err _ -> auto

# Arguments that agree with arguments that are all values refine them,
# reversed as a body binds them.
lemma agree_env r1 r2 vs : r1~List (Result Unknown Value), r2~List (Result Unknown Value), vs~List Value, envs_agree r1 r2,
                           all_known r2 == Ok vs
    ensures envs_refine (list.reverse r1) (list.reverse r2)
    proof
        have agree_known r1 r2 vs
        have reverse_mono r1 r2 [] []
        have list.append_nil (list.reverse r1)
        have list.append_nil (list.reverse r2)

lemma agree_known r1 r2 vs : r1~List (Result Unknown Value), r2~List (Result Unknown Value), vs~List Value, envs_agree r1 r2,
                             all_known r2 == Ok vs
    ensures envs_refine r1 r2
    proof
        match (r1, r2)
            (_ :: xr, Ok _ :: yr) ->
                match all_known yr
                    Ok ws -> have agree_known xr yr ws
                    Err _ -> auto
            _                     -> auto

# At a function that is no definition, `completed` answers the base
# completion's.
lemma completed_fun_none c m fuel_of f vs : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), f~Nat, vs~List Value,
                                            term.definition (term.defs c) f == None
    ensures (completed c m fuel_of).funs f vs == (completed_base c m).funs f vs

# A call of the `f`-th function: unfolding in the base completion, where
# it gives a value, gives the meaning's in `completed`. At a definition,
# the meaning reads `completed`'s answer, its body's value within
# `fuel_of`'s levels (`terminates`), and unfolding runs the same body
# within `j`; with more levels the value is the same (`levels_more`).
lemma meaning_call j lc c m fuel_of senv t f args r1 r2 s found : j~Nat, lc~Lower, c~Context, m~Model,
                                                                  fuel_of~(Nat -> List Value -> Nat), senv~List Sort, t~Term,
                                                                  f~Nat, args~List Term, r1~List (Result Unknown Value),
                                                                  r2~List (Result Unknown Value), s~Sort, found~List Sort,
                                                                  t == App (Fun f) args, envs_agree r1 r2,
                                                                  oks_of_sorts c (completed c m fuel_of) r2 found,
                                                                  term.sort_of (term.signature c) senv t == Ok s,
                                                                  term.sorts_of (term.signature c) senv args == Ok found,
                                                                  terminates: (forall n d vs : n~Nat, d~Def, vs~List Value,
                                                                               contains (term.defs c) (n, d),
                                                                               values_of_sorts c (completed_base c m) (term.var_sorts d.params) vs,
                                                                               unfolds_within c m n vs (fuel_of n vs))
    ensures agree (call (level Unfolding c (completed_base c m) j) Unfolding c (completed_base c m) senv t f r1) (call lc AsGiven c (completed c m fuel_of) senv t f r2)
    proof
        let sig = term.signature c
        let b = completed_base c m
        let cm = completed c m fuel_of
        let lb = level Unfolding c b j
        have term.sort_of_app sig senv (Fun f) args
        have term.apply_fun sig f found
        have call_read lc AsGiven c cm senv t f r2
        match term.definition (term.defs c) f
            Some d ->
                have call_unfold lb c b senv t f r1 d
                match all_known r2
                    Ok vs2 ->
                        have all_known_sorted c cm r2 found
                        have term.definition_listed (term.defs c) f d
                        have term.def_of_context c f d
                        have term.def_ok_def c f d
                        have term.def_fun_params d
                        have completed_def_answer c m fuel_of f d vs2
                        match unfolded c m f vs2 (fuel_of f vs2)
                            Ok u ->
                                have sort_here c senv t == Ok d.result
                                have given c cm d.result (Fun f) (cm.funs f vs2) == Ok u
                                have agree_env r1 r2 vs2
                                have all_known_oks r2 vs2
                                have body_levels c b j (fuel_of f vs2) (list.reverse r1) (list.reverse r2) (term.binder_env d.params) d.body u
                                if unfolds d then auto else auto
                    Err _  -> auto
            None   ->
                have call_read lb Unfolding c b senv t f r1
                have known_agree r1 r2
                match (all_known r1, all_known r2)
                    (Ok vs1, Ok vs2) ->
                        have completed_fun_none c m fuel_of f vs1
                        have given_same c m fuel_of s (Fun f) (b.funs f vs1)
                        have sort_here c senv t == Ok s
                    _                -> auto

# Two models that say the same but at functions.
fn same_said b n q -> r : b~Model, n~Model, q~Asked, r~Bool
    match q
        FunsAt _ _ -> True
        _          -> said b q == said n q

lemma given_agrees c b n s h x : c~Context, b~Model, n~Model, s~Sort, h~Head, x~Option Value, b.domain == n.domain,
                                 arrays: (forall u k : u~Sort, k~Nat, b.array_in u k == n.array_in u k)
    ensures given c b s h x == given c n s h x
    proof
        match x
            Some v -> have of_sort_same c b n s v
            None   -> auto

lemma given_array_agrees c b n s missing x : c~Context, b~Model, n~Model, s~Sort, missing~Unknown, x~Option Nat,
                                             arrays: (forall u k : u~Sort, k~Nat, b.array_in u k == n.array_in u k)
    ensures given_array c b s missing x == given_array c n s missing x
    proof
        match x
            Some k -> have arrays s k
            None   -> auto

lemma numbers_same x y : x~Option Nat, y~Option Nat, number_said x == number_said y
    ensures x == y
    proof
        match (x, y)
            (Some _, Some _) -> auto
            _                -> auto

lemma integers_same x y : x~Option Int, y~Option Int, integer_said x == integer_said y
    ensures x == y
    proof
        match (x, y)
            (Some _, Some _) -> auto
            _                -> auto

# Unfolding `t` in `b` and its meaning in `cm` are the same wherever both
# are values, where `b` and `cm` say the same but at functions and calls
# agree (`calls`).

lemma agree_value lb lc c b cm e1 e2 senv t s : lb~Lower, lc~Lower, c~Context, b~Model, cm~Model, e1~List (Result Unknown Value), e2~List (Result Unknown Value), senv~List Sort, t~Term, s~Sort,
                                                term.sort_of (term.signature c) senv t == Ok s,
                                                envs_agree e1 e2, oks_of_sorts c cm e2 senv, term.sorts_ok (term.signature c) 0 senv, b.domain == cm.domain,
                                                saids: (forall q : q~Asked, same_said b cm q),
                                                arrays: (forall u k : u~Sort, k~Nat, b.array_in u k == cm.array_in u k),
                                                calls: (forall senv2 t2 f args r1 r2 s2 found : senv2~List Sort, t2~Term, f~Nat, args~List Term, r1~List (Result Unknown Value), r2~List (Result Unknown Value), s2~Sort, found~List Sort,
                                                        t2 == App (Fun f) args, envs_agree r1 r2, oks_of_sorts c cm r2 found, term.sort_of (term.signature c) senv2 t2 == Ok s2,
                                                        term.sorts_of (term.signature c) senv2 args == Ok found, agree (call lb Unfolding c b senv2 t2 f r1) (call lc AsGiven c cm senv2 t2 f r2))
    ensures agree (value lb Unfolding c b e1 senv t) (value lc AsGiven c cm e2 senv t)
    proof
        let sig = term.signature c
        match t
            Var i          -> have at_agree e1 e2 i
            App h args     ->
                have term.sort_of_app sig senv h args
                match term.sorts_of sig senv args
                    Ok found -> have agree_apply lb lc c b cm e1 e2 senv t h args s found
            Let binds body ->
                have term.sort_of_let sig senv binds body
                match term.sorts_of sig senv (term.bind_terms binds)
                    Ok ss ->
                        have sorts_of_each sig senv (term.bind_terms binds) ss
                        have term.sorts_of_ok c senv (term.bind_terms binds) ss
                        have term.sorts_ok_reverse_append sig ss senv
                        have agree_bound lb lc c b cm e1 e2 senv binds ss
                        have bound_sorted lc AsGiven c cm e2 senv binds ss
                        let r1 = bound lb Unfolding c b e1 senv binds
                        let r2 = bound lc AsGiven c cm e2 senv binds
                        have agree_reverse r1 r2 e1 e2
                        have oks_reverse c cm r2 ss e2 senv
                        have agree_value lb lc c b cm (list.reverse r1 ++ e1) (list.reverse r2 ++ e2) (list.reverse ss ++ senv) body s
            Lam _ x body   ->
                have known_agree e1 e2
                match (sort_here c senv t, all_known e1, all_known e2)
                    (Ok s2, Ok vs, Ok _) ->
                        have saids (LambdaAt s2 vs senv x body)
                        have numbers_same (b.lambda s2 vs senv x body) (cm.lambda s2 vs senv x body)
                        have given_array_agrees c b cm s2 LambdaNotGiven (b.lambda s2 vs senv x body)
                    _                    -> auto
            All _ _ _      -> auto

lemma agree_each lb lc c b cm e1 e2 senv ts ss : lb~Lower, lc~Lower, c~Context, b~Model, cm~Model, e1~List (Result Unknown Value), e2~List (Result Unknown Value), senv~List Sort, ts~List Term, ss~List Sort,
                                                 sorted_each (term.signature c) senv ts ss,
                                                 envs_agree e1 e2, oks_of_sorts c cm e2 senv, term.sorts_ok (term.signature c) 0 senv, b.domain == cm.domain,
                                                 saids: (forall q : q~Asked, same_said b cm q),
                                                 arrays: (forall u k : u~Sort, k~Nat, b.array_in u k == cm.array_in u k),
                                                 calls: (forall senv2 t2 f args r1 r2 s2 found : senv2~List Sort, t2~Term, f~Nat, args~List Term, r1~List (Result Unknown Value), r2~List (Result Unknown Value), s2~Sort, found~List Sort,
                                                         t2 == App (Fun f) args, envs_agree r1 r2, oks_of_sorts c cm r2 found, term.sort_of (term.signature c) senv2 t2 == Ok s2,
                                                         term.sorts_of (term.signature c) senv2 args == Ok found, agree (call lb Unfolding c b senv2 t2 f r1) (call lc AsGiven c cm senv2 t2 f r2))
    ensures envs_agree (values lb Unfolding c b e1 senv ts) (values lc AsGiven c cm e2 senv ts)
    proof
        match (ts, ss)
            (t :: tr, s :: sr) ->
                have agree_value lb lc c b cm e1 e2 senv t s
                have agree_each lb lc c b cm e1 e2 senv tr sr
            _                  -> auto

lemma agree_conj lb lc c b cm e1 e2 senv ts ss : lb~Lower, lc~Lower, c~Context, b~Model, cm~Model, e1~List (Result Unknown Value), e2~List (Result Unknown Value), senv~List Sort, ts~List Term, ss~List Sort,
                                                 sorted_each (term.signature c) senv ts ss,
                                                 envs_agree e1 e2, oks_of_sorts c cm e2 senv, term.sorts_ok (term.signature c) 0 senv, b.domain == cm.domain,
                                                 saids: (forall q : q~Asked, same_said b cm q),
                                                 arrays: (forall u k : u~Sort, k~Nat, b.array_in u k == cm.array_in u k),
                                                 calls: (forall senv2 t2 f args r1 r2 s2 found : senv2~List Sort, t2~Term, f~Nat, args~List Term, r1~List (Result Unknown Value), r2~List (Result Unknown Value), s2~Sort, found~List Sort,
                                                         t2 == App (Fun f) args, envs_agree r1 r2, oks_of_sorts c cm r2 found, term.sort_of (term.signature c) senv2 t2 == Ok s2,
                                                         term.sorts_of (term.signature c) senv2 args == Ok found, agree (call lb Unfolding c b senv2 t2 f r1) (call lc AsGiven c cm senv2 t2 f r2))
    ensures bools_agree (conj lb Unfolding c b e1 senv ts) (conj lc AsGiven c cm e2 senv ts)
    proof
        match (ts, ss)
            (t :: tr, s :: sr) ->
                have agree_value lb lc c b cm e1 e2 senv t s
                have agree_conj lb lc c b cm e1 e2 senv tr sr
            _                  -> auto

lemma agree_adds lb lc c b cm e1 e2 senv ts ss : lb~Lower, lc~Lower, c~Context, b~Model, cm~Model, e1~List (Result Unknown Value), e2~List (Result Unknown Value), senv~List Sort, ts~List Term, ss~List Sort,
                                                 sorted_each (term.signature c) senv ts ss,
                                                 envs_agree e1 e2, oks_of_sorts c cm e2 senv, term.sorts_ok (term.signature c) 0 senv, b.domain == cm.domain,
                                                 saids: (forall q : q~Asked, same_said b cm q),
                                                 arrays: (forall u k : u~Sort, k~Nat, b.array_in u k == cm.array_in u k),
                                                 calls: (forall senv2 t2 f args r1 r2 s2 found : senv2~List Sort, t2~Term, f~Nat, args~List Term, r1~List (Result Unknown Value), r2~List (Result Unknown Value), s2~Sort, found~List Sort,
                                                         t2 == App (Fun f) args, envs_agree r1 r2, oks_of_sorts c cm r2 found, term.sort_of (term.signature c) senv2 t2 == Ok s2,
                                                         term.sorts_of (term.signature c) senv2 args == Ok found, agree (call lb Unfolding c b senv2 t2 f r1) (call lc AsGiven c cm senv2 t2 f r2))
    ensures agree (adds lb Unfolding c b e1 senv ts) (adds lc AsGiven c cm e2 senv ts)
    proof
        match (ts, ss)
            (t :: tr, s :: sr) ->
                have agree_value lb lc c b cm e1 e2 senv t s
                have agree_adds lb lc c b cm e1 e2 senv tr sr
            _                  -> auto

lemma agree_disj lb lc c b cm e1 e2 senv ts ss : lb~Lower, lc~Lower, c~Context, b~Model, cm~Model, e1~List (Result Unknown Value), e2~List (Result Unknown Value), senv~List Sort, ts~List Term, ss~List Sort,
                                                 sorted_each (term.signature c) senv ts ss,
                                                 envs_agree e1 e2, oks_of_sorts c cm e2 senv, term.sorts_ok (term.signature c) 0 senv, b.domain == cm.domain,
                                                 saids: (forall q : q~Asked, same_said b cm q),
                                                 arrays: (forall u k : u~Sort, k~Nat, b.array_in u k == cm.array_in u k),
                                                 calls: (forall senv2 t2 f args r1 r2 s2 found : senv2~List Sort, t2~Term, f~Nat, args~List Term, r1~List (Result Unknown Value), r2~List (Result Unknown Value), s2~Sort, found~List Sort,
                                                         t2 == App (Fun f) args, envs_agree r1 r2, oks_of_sorts c cm r2 found, term.sort_of (term.signature c) senv2 t2 == Ok s2,
                                                         term.sorts_of (term.signature c) senv2 args == Ok found, agree (call lb Unfolding c b senv2 t2 f r1) (call lc AsGiven c cm senv2 t2 f r2))
    ensures bools_agree (disj lb Unfolding c b e1 senv ts) (disj lc AsGiven c cm e2 senv ts)
    proof
        match (ts, ss)
            (t :: tr, s :: sr) ->
                have agree_value lb lc c b cm e1 e2 senv t s
                have agree_disj lb lc c b cm e1 e2 senv tr sr
            _                  -> auto

lemma agree_bound lb lc c b cm e1 e2 senv bs ss : lb~Lower, lc~Lower, c~Context, b~Model, cm~Model, e1~List (Result Unknown Value), e2~List (Result Unknown Value), senv~List Sort, bs~List (term.Name, Term), ss~List Sort,
                                                  sorted_each (term.signature c) senv (term.bind_terms bs) ss,
                                                  envs_agree e1 e2, oks_of_sorts c cm e2 senv, term.sorts_ok (term.signature c) 0 senv, b.domain == cm.domain,
                                                  saids: (forall q : q~Asked, same_said b cm q),
                                                  arrays: (forall u k : u~Sort, k~Nat, b.array_in u k == cm.array_in u k),
                                                  calls: (forall senv2 t2 f args r1 r2 s2 found : senv2~List Sort, t2~Term, f~Nat, args~List Term, r1~List (Result Unknown Value), r2~List (Result Unknown Value), s2~Sort, found~List Sort,
                                                          t2 == App (Fun f) args, envs_agree r1 r2, oks_of_sorts c cm r2 found, term.sort_of (term.signature c) senv2 t2 == Ok s2,
                                                          term.sorts_of (term.signature c) senv2 args == Ok found, agree (call lb Unfolding c b senv2 t2 f r1) (call lc AsGiven c cm senv2 t2 f r2))
    ensures envs_agree (bound lb Unfolding c b e1 senv bs) (bound lc AsGiven c cm e2 senv bs)
    proof
        match (bs, ss)
            ((_, t) :: rest, s :: sr) ->
                have agree_value lb lc c b cm e1 e2 senv t s
                have agree_bound lb lc c b cm e1 e2 senv rest sr
            _                         -> auto

lemma agree_apply lb lc c b cm e1 e2 senv t h args s found : lb~Lower, lc~Lower, c~Context, b~Model, cm~Model, e1~List (Result Unknown Value), e2~List (Result Unknown Value), senv~List Sort, t~Term, h~Head, args~List Term, s~Sort, found~List Sort,
                                                             t == App h args,
                                                             term.sort_of (term.signature c) senv t == Ok s,
                                                             term.sorts_of (term.signature c) senv args == Ok found,
                                                             envs_agree e1 e2, oks_of_sorts c cm e2 senv, term.sorts_ok (term.signature c) 0 senv, b.domain == cm.domain,
                                                             saids: (forall q : q~Asked, same_said b cm q),
                                                             arrays: (forall u k : u~Sort, k~Nat, b.array_in u k == cm.array_in u k),
                                                             calls: (forall senv2 t2 f args r1 r2 s2 found : senv2~List Sort, t2~Term, f~Nat, args~List Term, r1~List (Result Unknown Value), r2~List (Result Unknown Value), s2~Sort, found~List Sort,
                                                                     t2 == App (Fun f) args, envs_agree r1 r2, oks_of_sorts c cm r2 found, term.sort_of (term.signature c) senv2 t2 == Ok s2,
                                                                     term.sorts_of (term.signature c) senv2 args == Ok found, agree (call lb Unfolding c b senv2 t2 f r1) (call lc AsGiven c cm senv2 t2 f r2))
    ensures agree (apply lb Unfolding c b e1 senv t h args) (apply lc AsGiven c cm e2 senv t h args)
    proof
        let sig = term.signature c
        have sorts_of_each sig senv args found
        have term.sorts_of_ok c senv args found
        have agree_each lb lc c b cm e1 e2 senv args found
        have values_sorted lc AsGiven c cm e2 senv args found
        let r1 = values lb Unfolding c b e1 senv args
        let r2 = values lc AsGiven c cm e2 senv args
        have known_agree r1 r2
        match h
            Prim op    -> have agree_prim lb lc c b cm e1 e2 senv t op args s found
            ConstArr a ->
                match (r1, r2)
                    ([Ok x], [Ok _]) ->
                        have saids (ConstAt a x)
                        have numbers_same (b.const a x) (cm.const a x)
                        have given_array_agrees c b cm a (NotGiven h) (b.const a x)
                    _                -> auto
            Sel d k j  ->
                match (args, r1, r2)
                    ([a], [Ok (Constructed l fs)], [Ok _]) ->
                        match (sort_here c senv a, sort_here c senv t)
                            (Ok (Data _ sargs), Ok fs_sort) ->
                                have saids (SelAt d k j sargs (Constructed l fs))
                                have given_agrees c b cm fs_sort h (b.wrong_sel d k j sargs (Constructed l fs))
                            _                               -> auto
                    _                                      -> auto
            Fun f      -> have calls senv t f args r1 r2 s found
            _          -> auto

lemma agree_prim lb lc c b cm e1 e2 senv t op args s found : lb~Lower, lc~Lower, c~Context, b~Model, cm~Model, e1~List (Result Unknown Value), e2~List (Result Unknown Value), senv~List Sort, t~Term, op~Op, args~List Term, s~Sort, found~List Sort,
                                                             t == App (Prim op) args,
                                                             sorted_each (term.signature c) senv args found,
                                                             envs_agree e1 e2, oks_of_sorts c cm e2 senv, term.sorts_ok (term.signature c) 0 senv, b.domain == cm.domain,
                                                             saids: (forall q : q~Asked, same_said b cm q),
                                                             arrays: (forall u k : u~Sort, k~Nat, b.array_in u k == cm.array_in u k),
                                                             calls: (forall senv2 t2 f args r1 r2 s2 found : senv2~List Sort, t2~Term, f~Nat, args~List Term, r1~List (Result Unknown Value), r2~List (Result Unknown Value), s2~Sort, found~List Sort,
                                                                     t2 == App (Fun f) args, envs_agree r1 r2, oks_of_sorts c cm r2 found, term.sort_of (term.signature c) senv2 t2 == Ok s2,
                                                                     term.sorts_of (term.signature c) senv2 args == Ok found, agree (call lb Unfolding c b senv2 t2 f r1) (call lc AsGiven c cm senv2 t2 f r2))
    ensures agree (prim lb Unfolding c b e1 senv t op args) (prim lc AsGiven c cm e2 senv t op args)
    proof
        have agree_each lb lc c b cm e1 e2 senv args found
        let r1 = values lb Unfolding c b e1 senv args
        let r2 = values lc AsGiven c cm e2 senv args
        match (op, args)
            (And, _)                -> have agree_conj lb lc c b cm e1 e2 senv args found
            (Or, _)                 -> have agree_disj lb lc c b cm e1 e2 senv args found
            (Add, _ :: _ :: _ :: _) -> have agree_adds lb lc c b cm e1 e2 senv args found
            (SeqConcat, _)          -> have concat_agree r1 r2
            (Div, [x, y])           ->
                match (r1, r2)
                    ([Ok (Integer n), Ok (Integer 0)], [Ok _, Ok _]) ->
                        have saids (DivAt n)
                        have integers_same (b.div_zero n) (cm.div_zero n)
                    _                                                -> auto
            (Mod, [x, y])           ->
                match (r1, r2)
                    ([Ok (Integer n), Ok (Integer 0)], [Ok _, Ok _]) ->
                        have saids (ModAt n)
                        have integers_same (b.mod_zero n) (cm.mod_zero n)
                    _                                                -> auto
            (Select, [a, i])        ->
                match (r1, r2, sort_here c senv a, sort_here c senv t)
                    ([Ok (ArrayElem k), Ok j], [Ok _, Ok _], Ok sa, Ok w) ->
                        have saids (SelectAt sa k j)
                        have given_agrees c b cm w (Prim Select) (b.select sa k j)
                    _                                                     -> auto
            (Store, [a, i, v])      ->
                match (r1, r2, sort_here c senv t)
                    ([Ok (ArrayElem k), Ok j, Ok y], [Ok _, Ok _, Ok _], Ok w) ->
                        have saids (StoreAt w k j y)
                        have numbers_same (b.store w k j y) (cm.store w k j y)
                        have given_array_agrees c b cm w (NotGiven (Prim Store)) (b.store w k j y)
                    _                                                          -> auto
            (MapAdd, [x, y])        ->
                match (r1, r2, sort_here c senv t)
                    ([Ok (ArrayElem p), Ok (ArrayElem q)], [Ok _, Ok _], Ok w) ->
                        have saids (SumAt w p q)
                        have numbers_same (b.sum w p q) (cm.sum w p q)
                        have given_array_agrees c b cm w (NotGiven (Prim MapAdd)) (b.sum w p q)
                    _                                                          -> auto
            (SeqNth, [a, i])        ->
                # `prim`'s case through `nth_prim`: with `prim` unfolded, Z3 runs out of work.
                have nth_prim lb Unfolding c b e1 senv t a i
                have nth_prim lc AsGiven c cm e2 senv t a i
                match (r1, r2, sort_here c senv t)
                    ([Ok (Sequence xs), Ok (Integer n)], [Ok _, Ok _], Ok w) ->
                        have saids (NthAt w xs n)
                        have given_agrees c b cm w (Prim SeqNth) (b.nth_out w xs n)
                    _                                                        -> auto
            _                       -> auto

# `seq.nth`'s value, from its arguments' (`prim`'s case, stated alone:
# `agree_prim` uses it, since with `prim` unfolded there Z3 runs out of
# work).
lemma nth_prim low mode c m env senv t a i : low~Lower, mode~Mode, c~Context, m~Model, env~List (Result Unknown Value),
                                             senv~List Sort, t~Term, a~Term, i~Term
    ensures prim low mode c m env senv t SeqNth [a, i]
        == nth_given c m senv t (value low mode c m env senv a) (value low mode c m env senv i)

fn nth_given c m senv t ra ri -> r : c~Context, m~Model, senv~List Sort, t~Term, ra~Result Unknown Value,
                                     ri~Result Unknown Value, r~Result Unknown Value
    do
        xs <- items ra
        n <- as_int ri
        if 0 <= n and n < len xs
            match term.element n xs
                Some x -> Ok x
                None   -> Err IllSorted
        else
            do
                s <- sort_here c senv t
                given c m s (Prim SeqNth) (m.nth_out s xs n)

# The base completion and `completed` say the same but at functions.
lemma completed_said c m fuel_of : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat)
    ensures forall q : q~Asked, same_said (completed_base c m) (completed c m fuel_of) q

lemma completed_array_in c m fuel_of : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat)
    ensures (completed_base c m).domain == (completed c m fuel_of).domain
        and (forall u k : u~Sort, k~Nat, (completed_base c m).array_in u k == (completed c m fuel_of).array_in u k)

# Calls agree (`meaning_call`), as `agree_value` asks.
lemma meaning_calls j lc c m fuel_of : j~Nat, lc~Lower, c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat),
                                       terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                    values_of_sorts c (completed_base c m) (term.var_sorts d.params) vs,
                                                    unfolds_within c m n vs (fuel_of n vs))
    ensures forall senv2 t2 f args r1 r2 s2 found : senv2~List Sort, t2~Term, f~Nat, args~List Term, r1~List (Result Unknown Value), r2~List (Result Unknown Value), s2~Sort, found~List Sort, t2 == App (Fun f) args and envs_agree r1 r2 and oks_of_sorts c (completed c m fuel_of) r2 found and term.sort_of (term.signature c) senv2 t2 == Ok s2 and term.sorts_of (term.signature c) senv2 args == Ok found implies agree (call (level Unfolding c (completed_base c m) j) Unfolding c (completed_base c m) senv2 t2 f r1) (call lc AsGiven c (completed c m fuel_of) senv2 t2 f r2)
    proof
        have meaning_call j lc c m fuel_of senv2 t2 f args r1 r2 s2 found

# Unfolding a term in the base completion, within `j` levels, and its
# meaning in `completed` are the same wherever both are values, where the
# term is of its sort and its variables' values in `completed` of theirs.
lemma meaning_value j lc c m fuel_of e1 e2 senv t s : j~Nat, lc~Lower, c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), e1~List (Result Unknown Value), e2~List (Result Unknown Value), senv~List Sort, t~Term, s~Sort,
                                                      term.sort_of (term.signature c) senv t == Ok s,
                                                      envs_agree e1 e2, oks_of_sorts c (completed c m fuel_of) e2 senv, term.sorts_ok (term.signature c) 0 senv,
                                                      terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                                   values_of_sorts c (completed_base c m) (term.var_sorts d.params) vs,
                                                                   unfolds_within c m n vs (fuel_of n vs))
    ensures agree (value (level Unfolding c (completed_base c m) j) Unfolding c (completed_base c m) e1 senv t) (value lc AsGiven c (completed c m fuel_of) e2 senv t)
    proof
        have completed_said c m fuel_of
        have completed_array_in c m fuel_of
        have meaning_calls j lc c m fuel_of
        have agree_value (level Unfolding c (completed_base c m) j) lc c (completed_base c m) (completed c m fuel_of) e1 e2 senv t s

# Results that agree, where both are values, are the same value.
lemma agree_ok x y v : x~Result Unknown Value, y~Result Unknown Value, v~Value, agree x y, x == Ok v
    ensures match y
        Ok w  -> w == v
        Err _ -> True

# Unfolding's definite answers in `normal_arrays` of `m`, where `refutes`
# evaluates, are the meaning's answers in `completed`, at a term it can
# build (`buildable`).
export lemma completed_refines c m fuel_of t v : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), t~Term, v~Value,
                                                 terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                              values_of_sorts c (completed_base c m) (term.var_sorts d.params) vs,
                                                              unfolds_within c m n vs (fuel_of n vs)),
                                                 buildable c m t, eval_unfolding c (normal_arrays (term.signature c) m) t == Ok v
    ensures eval c (completed c m fuel_of) t == Ok v
    proof
        let b = completed_base c m
        let cm = completed c m fuel_of
        have completed_base_refines c m t v
        match term.sort_of (term.signature c) [] t
            Ok s ->
                let x = value (level Unfolding c b b.fuel) Unfolding c b [] [] t
                let y = value (level AsGiven c cm cm.fuel) AsGiven c cm [] [] t
                have completed_has_value c m fuel_of t s
                have eval_is c cm t
                have meaning_value b.fuel (level AsGiven c cm cm.fuel) c m fuel_of [] [] [] t s
                have agree_ok x y v

# ── Every definition's equation holds in `completed` ─────────────────────────

lemma keys_listed ds n d : ds~List (Nat, Def), n~Nat, d~Def, contains ds (n, d)
    ensures contains (list.keys ds) n
    proof
        match ds
            []        -> auto
            _ :: rest -> if list.head ds == Some (n, d) then auto else have keys_listed rest n d

# Where no number is defined twice, a listed definition is its number's.
lemma definition_unique ds n d : ds~List (Nat, Def), n~Nat, d~Def, list.unique (list.keys ds), contains ds (n, d)
    ensures term.definition ds n == Some d
    proof
        match ds
            []             -> auto
            (g, e) :: rest ->
                if (g, e) == (n, d)
                    auto
                else
                    have keys_listed rest n d
                    if g == n then auto else have definition_unique rest n d

lemma defs_lambda_free_listed ds n d : ds~List (Nat, Def), n~Nat, d~Def, defs_lambda_free ds, contains ds (n, d)
    ensures lambda_free d.body
    proof
        match ds
            []        -> auto
            _ :: rest -> if list.head ds == Some (n, d) then auto else have defs_lambda_free_listed rest n d

lemma defs_stores_listed sig dom ds n d : sig~Sig, dom~(Nat -> List Sort -> Domain), ds~List (Nat, Def), n~Nat, d~Def,
                                          defs_stores_normal sig dom ds, contains ds (n, d)
    ensures stores_normal sig dom (term.binder_env d.params) d.body
    proof
        match ds
            []        -> auto
            _ :: rest -> if list.head ds == Some (n, d) then auto else have defs_stores_listed sig dom rest n d

lemma known_oks vs : vs~List Value
    ensures all_known (list.map (\v -> Ok v) vs) == Ok vs
    proof
        match vs
            []        -> auto
            _ :: rest -> have known_oks rest

# The parameters `Var (k - 1)` … `Var 0` of a binder list of `k`, where
# its values are bound, last one first, are those values, in order.
lemma values_params low mode c m rs tail senv : low~Lower, mode~Mode, c~Context, m~Model, rs~List (Result Unknown Value),
                                                tail~List (Result Unknown Value), senv~List Sort
    ensures values low mode c m (list.reverse rs ++ tail) senv (params_from (len rs)) == rs
    proof
        match rs
            []      -> auto
            r :: rr ->
                have list.reverse_cons_append rr r tail
                have len (list.reverse rr) == len rr
                have list.drop_append (list.reverse rr) (r :: tail)
                have values_params low mode c m rr (r :: tail) senv

lemma oks_same_length c m rs ss : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort, oks_of_sorts c m rs ss
    ensures len rs == len ss
    proof
        match (rs, ss)
            (_ :: rr, _ :: sr) -> have oks_same_length c m rr sr
            _                  -> auto

lemma results_reversed c m rs ss : c~Context, m~Model, rs~List (Result Unknown Value), ss~List Sort, results_of_sorts c m rs ss
    ensures results_of_sorts c m (list.reverse rs) (list.reverse ss)
    proof
        have results_reverse c m rs ss [] []
        have list.append_nil (list.reverse rs)
        have list.append_nil (list.reverse ss)

# A definition's arguments, as a body binds them, have its parameters'
# sorts (`args_bound`, as `value_total` asks).
lemma results_bound c m d vs : c~Context, m~Model, d~Def, vs~List Value, fields_of_sort c m (term.var_sorts d.params) vs
    ensures results_of_sorts c m (list.reverse (list.map (\v -> Ok v) vs)) (term.binder_env d.params)
    proof
        have results_of_values c m (term.var_sorts d.params) vs
        have results_reversed c m (list.map (\v -> Ok v) vs) (term.var_sorts d.params)
        have term.binder_env_def d.params

# The sorts in a definition's equation, where its parameters are bound.
lemma definition_sides c n d : c~Context, n~Nat, d~Def, contains (term.defs c) (n, d)
    ensures term.sort_of (term.signature c) (term.binder_env d.params) (App (Fun n) (params_from (len d.params))) == Ok d.result
        and term.sort_of (term.signature c) (term.binder_env d.params) d.body == Ok d.result
        and term.sorts_ok (term.signature c) 0 (term.binder_env d.params)
    proof
        let sig = term.signature c
        let env = term.binder_env d.params
        let ss = term.var_sorts d.params
        let ps = params_from (len d.params)
        have term.def_of_context c n d
        have term.def_ok_def c n d
        have term.def_fun_params d
        have term.funs_well_sorted c n
        have term.binder_env_def d.params
        have term.var_sorts_length d.params
        have term.sorts_ok_reverse_append sig ss []
        have params_sorted sig ss []
        have list.append_nil (list.reverse ss)
        have term.check_term_def sig env d.body d.result
        have term.sort_of_app sig env (Fun n) ps
        have term.apply_fun sig n ss

lemma results_of_values c m ss vs : c~Context, m~Model, ss~List Sort, vs~List Value, fields_of_sort c m ss vs
    ensures results_of_sorts c m (list.map (\v -> Ok v) vs) ss
    proof
        match (ss, vs)
            (_ :: sr, _ :: vr) -> have results_of_values c m sr vr
            _                  -> auto

lemma agree_self e : e~List (Result Unknown Value)
    ensures envs_agree e e
    proof
        match e
            []        -> auto
            _ :: rest -> have agree_self rest

# A definition's body has a value of its result sort in `completed`, at
# values of its parameters' sorts, where `refutes` would run it (no
# `lambda`, every store storable).
lemma body_total c m fuel_of d vs : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), d~Def, vs~List Value,
                                    terminates: (forall n2 d2 ws : n2~Nat, d2~Def, ws~List Value, contains (term.defs c) (n2, d2),
                                                 values_of_sorts c (completed_base c m) (term.var_sorts d2.params) ws,
                                                 unfolds_within c m n2 ws (fuel_of n2 ws)),
                                    values_of_sorts c (completed c m fuel_of) (term.var_sorts d.params) vs, lambda_free d.body,
                                    term.quantifier_free d.body,
                                    stores_normal (term.signature c) m.domain (term.binder_env d.params) d.body,
                                    term.sort_of (term.signature c) (term.binder_env d.params) d.body == Ok d.result,
                                    term.sorts_ok (term.signature c) 0 (term.binder_env d.params)
    ensures result_of_sort c (completed c m fuel_of) d.result (value (level AsGiven c (completed c m fuel_of) (completed c m fuel_of).fuel) AsGiven c (completed c m fuel_of) (list.reverse (list.map (\v -> Ok v) vs)) (term.binder_env d.params) d.body)
    proof
        let cm = completed c m fuel_of
        let ss = term.var_sorts d.params
        have completed_total_all c m fuel_of
        have completed_arrays c m fuel_of
        have completed_stores c m fuel_of
        have completed_array_in c m fuel_of
        have completed_base_is c m Bool 0 0 (Truth True) (Truth True) (Truth True) (Truth True) [] [] Bool d.body
        have results_bound c cm d vs
        have value_total (level AsGiven c cm cm.fuel) True c cm (list.reverse (list.map (\v -> Ok v) vs)) (term.binder_env d.params) d.body d.result

# An equation whose two sides are one value is true.
lemma equation_true low c n e senv f ps body vs r u : low~Lower, c~Context, n~Model, e~List (Result Unknown Value), senv~List Sort,
                                                      f~Nat, ps~List Term, body~Term, vs~List Value, r~Sort, u~Value,
                                                      values low AsGiven c n e senv ps == list.map (\v -> Ok v) vs,
                                                      term.sort_of (term.signature c) senv (App (Fun f) ps) == Ok r,
                                                      n.funs f vs == Some u, of_sort c n r u,
                                                      value low AsGiven c n e senv body == Ok u
    ensures value low AsGiven c n e senv (App (Prim Eq) [App (Fun f) ps, body]) == Ok (Truth True)
    proof
        have known_oks vs
        have call_read low AsGiven c n senv (App (Fun f) ps) f (values low AsGiven c n e senv ps)

# Each definition's equation holds in `completed` at every value of its
# parameters.
export lemma completed_defines c m fuel_of goal n d vs : c~Context, m~Model, fuel_of~(Nat -> List Value -> Nat), goal~Term, n~Nat,
                                                         d~Def, vs~List Value, refutes c goal m,
                                                         terminates: (forall n2 d2 ws : n2~Nat, d2~Def, ws~List Value, contains (term.defs c) (n2, d2),
                                                                      values_of_sorts c (completed_base c m) (term.var_sorts d2.params) ws,
                                                                      unfolds_within c m n2 ws (fuel_of n2 ws)),
                                                         contains (term.defs c) (n, d)
    ensures holds_at c (completed c m fuel_of) (definition_axiom n d) vs
    proof
        let sig = term.signature c
        let b = completed_base c m
        let cm = completed c m fuel_of
        let env = term.binder_env d.params
        let ps = params_from (len d.params)
        let e = list.reverse (list.map (\v -> Ok v) vs)
        let lc = level AsGiven c cm cm.fuel
        have definition_axiom_ok c n d
        if values_of_sorts c cm (term.var_sorts d.params) vs
            have term.defs_unique c
            have definition_unique (term.defs c) n d
            have definition_sides c n d
            let rs = list.map (\v -> Ok v) vs
            have oks_of_values c cm (term.var_sorts d.params) vs
            have oks_same_length c cm rs (term.var_sorts d.params)
            have term.var_sorts_length d.params
            have values_params lc AsGiven c cm rs [] env
            have list.append_nil e
            have args_bound c cm d vs
            have defs_lambda_free_listed (term.defs c) n d
            have defs_forall_free_listed (term.defs c) n d
            have defs_stores_listed sig m.domain (term.defs c) n d
            have completed_def_answer c m fuel_of n d vs
            match unfolded c m n vs (fuel_of n vs)
                Ok u ->
                    have agree_self e
                    have meaning_value (fuel_of n vs) lc c m fuel_of e e env d.body d.result
                    have body_total c m fuel_of d vs
                    let y = value lc AsGiven c cm e env d.body
                    have agree_ok (value (level Unfolding c b (fuel_of n vs)) Unfolding c b e env d.body) y u
                    have equation_true lc c cm e env n ps d.body vs d.result u
        else
            auto
