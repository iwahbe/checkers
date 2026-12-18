# cert.ck — refutations, the checker `checks`, and why it is sound.
#
# A `Valid` answer carries a `Refutation`: steps that each add a clause,
# numbered from 0 in order, the last of them the empty clause. The clauses
# are made of literals, closed `Bool` terms of the context taken as true or
# false. A step adds a fact of the context, the goal taken as false, a
# clause the Boolean structure of a term gives (`term.structure`), an
# instance of an axiom of equality (reflexivity, symmetry, transitivity,
# congruence), a clause of integer arithmetic (comparisons that can't all
# hold, by a linear combination; equal integers in order; trichotomy), an
# instance of an axiom of datatypes (a selector or tester at a
# constructor's application, different constructors differ, one
# constructor's equal applications have equal fields, a value's shape from
# its tester), a length fact of sequences (a length is never negative, a
# unit's is 1, a concatenation's the sum of its parts'), a fact of `div`
# and `mod` by a nonzero numeral `k` (the dividend is `k` times the
# quotient plus the remainder, which is from 0 to `|k| - 1`), a bound of
# `mod` by any term `k` (where `k` isn't 0 the remainder is at least 0,
# and below `k` where `k` is positive, below `(- k)` where negative), a
# bound of a product of any two terms (not negative where both factors
# are at least 0 or both at most 0, not positive where one is at least 0
# and the other at most 0, and at least either factor where the other is
# at least 1 and that one isn't negative), an `ite`
# term's value by its condition (`(ite p a b)` is `a` where `p` is true,
# `b` where false), a definition's equation at closed arguments (a
# defined function's call is its body with the arguments put in; one
# defined without parameters is its body), or a clause that
# unit propagation on clauses before it shows to follow (in the style of
# LRAT: the step names the clauses, in the order propagation uses them).
# `checks` checks every step.
#
# `checks_sound` is the theorem the solver rests on (#72, design 1; the
# statement decided on #84 and #86, its `axioms` and `definitions`
# premises widened on #893): if `checks` accepts a refutation, the goal is
# true in every model of the context's facts in which the terms the
# refutation uses have values, the context's axioms and definitions hold at
# the values of those terms' closed subterms, and the array laws at the
# values of the terms themselves. Every
# satisfiable context has such a model, so it says something about every
# query it accepts: `checks`
# accepts nothing for a context with a `forall` inside a formula
# (`term.All`). Evaluation never decides one, so an interpretation that
# satisfies such a context may have no `Model` whose facts hold (one where
# the `forall` is reached), and the theorem would not speak of every
# interpretation.
#
# **The other answer.** `invalid_sound` is the `Invalid` theorem: when
# `model.refutes c goal m`, and every call of a definition finishes
# (`terminates`), the facts hold and the goal is false in
# `model.completed c m fuel_of`. `completed_frame` shows that model meets
# `checks_sound`'s premises, when the completion can evaluate a
# certificate's terms (`model.buildable`): the definitions' equations at
# all values, so at those of the terms' closed subterms too. And so
# `never_both`: no query is refuted by both a model and a checked
# certificate.
#
# **Later steps.** A theory's step (arithmetic, datatypes, arrays, an
# axiom's instance) is one more `Step` constructor adding one clause, as
# the equality steps are: `checks` checks it, its atoms are among the terms
# it uses, and its soundness rests on premises of `checks_sound`. Where the
# premises it needs are already there (values of the terms used; axioms and
# definitions at the values of their closed subterms), adding it changes
# `checks` and the proof, not the statement. A step that needs a premise at
# more values widens it, as `Unfold` widened `definitions` from the terms'
# values to their closed subterms'. The `arrays` premise asks nothing today:
# the terms used are closed `Bool` terms, so no array is among their values;
# a step that needs an array law will widen it the same way.

module cert

import std.collection.list
import term (Term, Context, Axiom, Def, Sort, Head, App, Prim, Eq, Num, Add, Sub, Neg, Mul, Lt, Le, Gt, Ge)
import term (Connective, ConstOf, NotOf, AndOf, OrOf, ImpliesOf, IteOf, IffOf)
import term (Sig, Con, Is, Sel, Data, SeqUnit, SeqConcat, Ite, Fun)
import model (Model, Value, ArrayElem, Integer, Truth, Constructed)

# ── Refutations ──────────────────────────────────────────────────────────────

# A literal: `atom` taken as true (`pos`) or as false.
export record Lit
    pos~Bool
    atom~Term

# One step of a refutation; each adds one clause.
#
# A known limit of this frame, for the theory steps to come: a step can
# only name terms, and `Term` has no head for the index `model.differ`
# gives two different arrays, so an extensionality step needs one first
# (S6c, S6e).
export enum Step
    # The `k`-th fact of the context (`term.facts`, from 0): `[fact]`.
    Fact k               : k~Nat
    # The goal, false: `[not goal]`.
    NotGoal
    # Clause `which` of those the Boolean structure of `t` gives
    # (`structure_clause`).
    Structure t which    : t~Term, which~Nat
    # `clause`, because unit propagation on the clauses numbered `hints`, in
    # that order, starting from the negation of `clause`, ends in a clause
    # with every literal false.
    Resolve clause hints : clause~List Lit, hints~List Nat
    # `[(= a a)]`.
    Refl a               : a~Term
    # `[not (= a b), (= b a)]`.
    Symm a b             : a~Term, b~Term
    # `[not (= a b), not (= b c), (= a c)]`.
    Trans a b c          : a~Term, b~Term, c~Term
    # Congruence: `[not (= x y)…, (= (h xs…) (h ys…))]`, with one literal
    # `not (= x y)` for each place where the argument `x` of `xs` and the
    # argument `y` of `ys` differ, in order. `h` is any head: a function,
    # a constructor, a tester, a selector, a built-in operation. `xs` and
    # `ys` must be equally long.
    Cong h xs ys         : h~Head, xs~List Term, ys~List Term
    # The literals `ls` can't all be true: their constraints
    # (`all_constraints`), multiplied by `ks`, one for each, and added, give
    # `0 <= bound` with `bound < 0` (`farkas`). `[not l…]` for each `l` of
    # `ls`.
    Linear ls ks         : ls~List Lit, ks~List Nat
    # Equal integers are in order: `[not (= a b), (<= a b)]`.
    EqLe a b             : a~Term, b~Term
    # The same the other way, on the same equality: `[not (= a b), (>= a b)]`.
    EqGe a b             : a~Term, b~Term
    # Trichotomy on `Int`: `[(= a b), (< a b), (< b a)]`.
    Split a b            : a~Term, b~Term
    # ── Datatypes ──
    # Each clause is fixed by the shape of the terms the step names: the
    # applications must be of constructors (and for `Distinct` and
    # `Inject`, of one datatype number `d`). That the clause's atoms are
    # well-sorted (one datatype at one sort's arguments, a constructor or
    # field the datatype has) is `run`'s `model.booleans`, as for every
    # step.
    #
    # `[(= (sel_j t) x_j)]`: `t` is `(C x_0 … x_{n-1})`, an application of
    # constructor `k` of datatype `d`, `sel_j` selector `Sel d k j`, and
    # `x_j` its `j`-th argument.
    SelCon t j           : t~Term, j~Nat
    # `[((_ is D) t)]` if `D` is `t`'s constructor, else
    # `[not ((_ is D) t)]`: `t` an application of constructor `k` of datatype
    # `d`, `D` the tester `Is d l`.
    IsCon t l            : t~Term, l~Nat
    # `[not (= t u)]`: `t` and `u` apply constructors `k` and `l` of datatype
    # `d`, `k` not `l`.
    Distinct t u         : t~Term, u~Term
    # `[not (= t u), (= x_j y_j)]`: `t` is `(C x…)` and `u` is `(C y…)`, one
    # constructor of datatype `d`, and `x_j`, `y_j` their `j`-th arguments.
    Inject t u j         : t~Term, u~Term, j~Nat
    # `[not ((_ is C) x), (= x (C (sel_0 x) … (sel_{n-1} x)))]`, `C` constructor
    # `k` of `x`'s datatype, of `n` fields; only the second literal when `C`
    # is its datatype's only constructor. Its atoms put the selections
    # `(sel_i x)` among the terms a refutation uses, so where `x`'s value is
    # another constructor's, `checks_sound`'s `defined` asks the model for
    # `wrong_sel`'s answers there (`checks_sound_everywhere`: a total model
    # gives them).
    Shape x k            : x~Term, k~Nat
    # ── Definitions ──
    # `[(= (f a…) body[a…])]`: `f` is the `n`-th function, defined by `d`
    # (the first definition of `n`, `term.definition`), applied to one
    # argument for each parameter; neither `d`'s body nor an argument has a
    # `lambda` or a `forall`; and a definition without parameters is a
    # `define-fun` (`Plain`): a recursive one without parameters is refused,
    # so that for a definition without parameters `Unfold` gives a clause
    # only where `Define` does (`model.constant_body`; `Unfold` also asks a
    # body with no `lambda` or `forall`), and the same clause where both
    # do. `body[a…]` is
    # `term.instance_of d.body args`. That the arguments are closed and of
    # their parameters' sorts is `run`'s `model.booleans`. It holds where the
    # definition's equation holds at the arguments' values. A recursive
    # definition with parameters that has no such solution there (one that
    # doesn't terminate, as `f x = f x + 1`) makes the script unsatisfiable
    # in SMT-LIB, so nothing more is asked of it; Z3 5.3.3 answers `sat` to
    # such a script all the same (`cert_checks`' `LOOP`).
    Unfold n args        : n~Nat, args~List Term
    # ── Sequences ──
    # The length facts. Each clause is fixed by the terms the step names.
    # That its atom is well-sorted (`s` a sequence; at least two `xs`, all
    # of one sequence sort) is `run`'s `model.booleans`, as for every step.
    #
    # `[(>= (seq.len s) 0)]`.
    LenNonneg s          : s~Term
    # `[(= (seq.len (seq.unit x)) 1)]`.
    LenUnit x            : x~Term
    # `[(= (seq.len (seq.++ x_0 … x_{n-1}))
    #     (+ (seq.len x_0) (+ … (seq.len x_{n-1}))))]` (`model.lengths`).
    LenConcat xs         : xs~List Term
    # The elements. Where its index is inside the sequence, `(seq.nth s i)`
    # is `s`'s element there (`model.nth_left`); outside, the model says,
    # so a clause about an index carries its bounds as literals.
    #
    # `[(= (seq.nth (seq.unit x) 0) x)]`.
    NthUnit x            : x~Term
    # `[not (<= 0 i), not (< i (seq.len x_0)),
    #   (= (seq.nth (seq.++ x_0 … x_{n-1}) i) (seq.nth x_0 i))]`, at least two
    # `xs`.
    NthLeft xs i         : xs~List Term, i~Term
    # ── Division by a numeral ──
    # `k` is a nonzero integer, written in the clause as a numeral
    # (`model.numeral`: `(- n)` where it is negative); a step with `k` 0
    # has no clause. That `x` is an `Int` term is `run`'s `model.booleans`.
    #
    # `[(= x (+ (* k (div x k)) (mod x k)))]`.
    DivMod x k           : x~Term, k~Int
    # `[(>= (mod x k) 0)]`.
    ModNonneg x k        : x~Term, k~Int
    # `[(<= (mod x k) n)]`, `n` the numeral `|k| - 1`.
    ModBelow x k         : x~Term, k~Int
    # ── Division by a term ──
    # `k` is any term; the clause's first atom (`k` is 0, or `k` on the
    # wrong side of 0) covers the models where the bound doesn't follow,
    # `k` = 0 among them, so `model.value`'s `mod_zero` never enters. That
    # `x` and `k` are `Int` terms is `run`'s `model.booleans`.
    #
    # `[(= k 0), (>= (mod x k) 0)]`.
    ModNonnegBy x k      : x~Term, k~Term
    # `[(<= k 0), (< (mod x k) k)]`.
    ModBelowPos x k      : x~Term, k~Term
    # `[(>= k 0), (< (mod x k) (- k))]`.
    ModBelowNeg x k      : x~Term, k~Term
    # ── Products of two terms ──
    # `x` and `y` are any terms; `p` is `(* x y)`. The clause's first two
    # atoms (`x` or `y` on the wrong side of a bound) cover the models where
    # the conclusion doesn't follow. That `x` and `y` are `Int` terms is
    # `run`'s `model.booleans`.
    #
    # `[(< x 0), (< y 0), (>= p 0)]`: where neither factor is negative,
    # the product isn't (`model.mul_nonneg`).
    MulNonneg x y        : x~Term, y~Term
    # `[(> x 0), (> y 0), (>= p 0)]`: where neither factor is positive,
    # the product isn't negative (`model.mul_nonpos`).
    MulNonpos x y        : x~Term, y~Term
    # `[(< x 0), (> y 0), (<= p 0)]`: where `x` isn't negative and `y`
    # isn't positive, the product isn't positive (`model.mul_mixed`).
    MulMixed x y         : x~Term, y~Term
    # `[(> x 0), (< y 0), (<= p 0)]`: where `x` isn't positive and `y`
    # isn't negative, the product isn't positive (`model.mul_mixed_rev`).
    MulMixedRev x y      : x~Term, y~Term
    # `[(< x 1), (< y 0), (>= p y)]`: where `x` is at least 1 and `y`
    # isn't negative, the product is at least `y`
    # (`model.mul_at_least_right`).
    MulAtLeastRight x y  : x~Term, y~Term
    # `[(< y 1), (< x 0), (>= p x)]`: where `y` is at least 1 and `x`
    # isn't negative, the product is at least `x`
    # (`model.mul_at_least_left`).
    MulAtLeastLeft x y   : x~Term, y~Term
    # ── `ite` terms ──
    # `t` is `(ite p a b)`; any other term has no clause. That the atoms
    # are closed `Bool` terms (so `t` is closed, at any sort) is `run`'s
    # `model.booleans`.
    #
    # `[(not p), (= t a)]`.
    IteThen t            : t~Term
    # `[p, (= t b)]`.
    IteElse t            : t~Term
    # ── Definitions ──
    # `[(= f b)]`: `f` is the `n`-th function, defined without parameters
    # as `b` (`model.constant_body`): a `define-fun` of a constant, as `ckc`
    # names a `let`'s value. It holds where the definition's equation does,
    # at no values (`checks_sound`'s `definitions`). That the atom is
    # well-sorted is `run`'s `model.booleans`.
    Define n             : n~Nat

# The steps; the last one adds the empty clause.
export record Refutation
    steps~List Step

# ── The clauses of a step ────────────────────────────────────────────────────

export transparent fn negated l -> r : l~Lit, r~Lit
    Lit (not l.pos) l.atom

export transparent fn atoms cl -> ts : cl~List Lit, ts~List Term
    match cl
        []        -> []
        l :: rest -> l.atom :: atoms rest

fn yes t -> l : t~Term, l~Lit
    Lit True t

fn no t -> l : t~Term, l~Lit
    Lit False t

# Each of `ts`, false.
export transparent fn all_no ts -> r : ts~List Term, r~List Lit
    match ts
        []        -> []
        t :: rest -> Lit False t :: all_no rest

# Each of `ts`, true.
export transparent fn all_yes ts -> r : ts~List Term, r~List Lit
    match ts
        []        -> []
        t :: rest -> Lit True t :: all_yes rest

# The clauses the Boolean structure of `t` gives, numbered by `which`:
#
# | `t` is            | clauses                                                            |
# |-------------------|--------------------------------------------------------------------|
# | `b` (a constant)  | 0: `[t]` if `b`, `[not t]` if not                                   |
# | `(not a)`         | 0: `[not t, not a]`; 1: `[t, a]`                                     |
# | `(and p…)`        | 0: `[t, not p…]`; 1 + i: `[not t, p_i]`                             |
# | `(or p…)`         | 0: `[not t, p…]`; 1 + i: `[t, not p_i]`                             |
# | `(=> a b)`        | 0: `[not t, not a, b]`; 1: `[t, a]`; 2: `[t, not b]`                |
# | `(ite p a b)`     | 0: `[not t, not p, a]`; 1: `[not t, p, b]`; 2: `[t, not p, not a]`; 3: `[t, p, not b]` |
# | `(= a b)`         | 0: `[not t, not a, b]`; 1: `[not t, a, not b]`; 2: `[t, a, b]`; 3: `[t, not a, not b]` |
export transparent fn structure_clause t which -> r : t~Term, which~Nat, r~Option (List Lit)
    match term.structure t
        ConstOf b     -> if which == 0 then Some [Lit b t] else None
        NotOf a       -> if which == 0 then Some [no t, no a] else if which == 1 then Some [yes t, yes a] else None
        AndOf ps      ->
            if which == 0
                Some (yes t :: all_no ps)
            else
                match term.element (which - 1) ps
                    Some p -> Some [no t, yes p]
                    None   -> None
        OrOf ps       ->
            if which == 0
                Some (no t :: all_yes ps)
            else
                match term.element (which - 1) ps
                    Some p -> Some [yes t, no p]
                    None   -> None
        ImpliesOf a b ->
            if which == 0
                Some [no t, no a, yes b]
            else if which == 1
                Some [yes t, yes a]
            else if which == 2
                Some [yes t, no b]
            else
                None
        IteOf p a b   ->
            if which == 0
                Some [no t, no p, yes a]
            else if which == 1
                Some [no t, yes p, yes b]
            else if which == 2
                Some [yes t, no p, no a]
            else if which == 3
                Some [yes t, yes p, no b]
            else
                None
        IffOf a b     ->
            if which == 0
                Some [no t, no a, yes b]
            else if which == 1
                Some [no t, yes a, no b]
            else if which == 2
                Some [yes t, yes a, yes b]
            else if which == 3
                Some [yes t, no a, no b]
            else
                None
        _             -> None

# `(= a b)`.
export transparent fn eq a b -> t : a~Term, b~Term, t~Term
    App (Prim Eq) [a, b]

# `not (= x y)` for each place where `xs` and `ys` differ, in order; `None`
# if they aren't equally long.
export transparent fn differing xs ys -> r : xs~List Term, ys~List Term, r~Option (List Lit)
    match (xs, ys)
        ([], [])           -> Some []
        (x :: xr, y :: yr) ->
            match differing xr yr
                Some ls -> Some (if x == y then ls else no (eq x y) :: ls)
                None    -> None
        _                  -> None

# The parts of a connective.
export transparent fn parts s -> ts : s~Connective, ts~List Term
    match s
        NotOf a       -> [a]
        AndOf ps      -> ps
        OrOf ps       -> ps
        ImpliesOf a b -> [a, b]
        IteOf p a b   -> [p, a, b]
        IffOf a b     -> [a, b]
        _             -> []

# `[(sel_j x), …, (sel_{n-1} x)]`, `sel_i` selector `i` of constructor `k`
# of datatype `d` (`Sel d k i`).
fn selections d k j n x -> r : d~Nat, k~Nat, j~Nat, n~Nat, j <= n, x~Term, r~List Term
    decreasing n - j
    if j < n then App (Sel d k j) [x] :: selections d k (j + 1) n x else []

# `Shape x k`'s clause, if `x` is a closed term of a datatype `d` that has
# a constructor `k`.
fn shape_clause sig x k -> r : sig~Sig, x~Term, k~Nat, r~Option (List Lit)
    match term.sort_of sig [] x
        Ok (Data d args) ->
            match term.ctor sig d k
                Some con ->
                    let whole = yes (eq x (App (Con d k args) (selections d k 0 (len con.fields) x)))
                    if len sig.datatypes[d].ctors == 1 then Some [whole] else Some [no (App (Is d k) [x]), whole]
                None     -> None
        _                -> None

# The clause step `s` adds, if it names one.
export transparent fn step_clause c goal s -> r : c~Context, goal~Term, s~Step, r~Option (List Lit)
    match s
        Fact k              ->
            match term.element k (term.facts c)
                Some f -> Some [yes f]
                None   -> None
        NotGoal             -> Some [no goal]
        Structure t which   -> structure_clause t which
        Resolve clause _    -> Some clause
        Refl a              -> Some [yes (eq a a)]
        Symm a b            -> Some [no (eq a b), yes (eq b a)]
        Trans a b d         -> Some [no (eq a b), no (eq b d), yes (eq a d)]
        Cong h xs ys        ->
            match differing xs ys
                Some ls -> Some (ls ++ [yes (eq (App h xs) (App h ys))])
                None    -> None
        Linear ls ks        -> if farkas ls ks then Some (negate_all ls) else None
        EqLe a b            -> Some (eqle_clause a b)
        EqGe a b            -> Some (eqge_clause a b)
        Split a b           -> Some (split_clause a b)
        SelCon t j          ->
            match t
                App (Con d k _) xs ->
                    match term.element j xs
                        Some x -> Some [yes (eq (App (Sel d k j) [t]) x)]
                        None   -> None
                _                  -> None
        IsCon t l           ->
            match t
                App (Con d k _) _ -> Some [Lit (k == l) (App (Is d l) [t])]
                _                 -> None
        Distinct t u        ->
            match (t, u)
                (App (Con d k _) _, App (Con e l _) _) -> if d == e and k != l then Some [no (eq t u)] else None
                _                                      -> None
        Inject t u j        ->
            match (t, u)
                (App (Con d k _) xs, App (Con e l _) ys) ->
                    if d == e and k == l
                        match (term.element j xs, term.element j ys)
                            (Some x, Some y) -> Some [no (eq t u), yes (eq x y)]
                            _                -> None
                    else
                        None
                _                                        -> None
        Shape x k           -> shape_clause (term.signature c) x k
        LenNonneg s         -> Some [yes (App (Prim Ge) [model.len_of s, App (Num 0) []])]
        LenUnit x           -> Some [yes (eq (model.len_of (App (Prim SeqUnit) [x])) (App (Num 1) []))]
        LenConcat xs        -> Some [yes (eq (model.len_of (App (Prim SeqConcat) xs)) (model.lengths xs))]
        NthUnit x           -> Some [yes (model.nth_unit_atom x)]
        NthLeft xs i        ->
            match xs
                x :: _ :: _ -> Some [no (model.nth_from_atom i), no (model.nth_below_atom x i), yes (model.nth_left_atom xs x i)]
                _           -> None
        DivMod x k          -> if k != 0 then Some [yes (model.div_mod_atom x k)] else None
        ModNonneg x k       -> if k != 0 then Some [yes (model.mod_nonneg_atom x k)] else None
        ModBelow x k        -> if k != 0 then Some [yes (model.mod_below_atom x k)] else None
        ModNonnegBy x k     -> Some [yes (eq k (App (Num 0) [])), yes (model.mod_by_nonneg_atom x k)]
        ModBelowPos x k     -> Some [yes (App (Prim Le) [k, App (Num 0) []]), yes (model.mod_by_below_pos_atom x k)]
        ModBelowNeg x k     -> Some [yes (App (Prim Ge) [k, App (Num 0) []]), yes (model.mod_by_below_neg_atom x k)]
        MulNonneg x y       -> Some [yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, App (Num 0) []])]
        MulNonpos x y       -> Some [yes (App (Prim Gt) [x, App (Num 0) []]), yes (App (Prim Gt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, App (Num 0) []])]
        MulMixed x y        -> Some [yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Gt) [y, App (Num 0) []]), yes (App (Prim Le) [model.mul_of x y, App (Num 0) []])]
        MulMixedRev x y     -> Some [yes (App (Prim Gt) [x, App (Num 0) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Le) [model.mul_of x y, App (Num 0) []])]
        MulAtLeastRight x y -> Some [yes (App (Prim Lt) [x, App (Num 1) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, y])]
        MulAtLeastLeft x y  -> Some [yes (App (Prim Lt) [y, App (Num 1) []]), yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, x])]
        Unfold n args       ->
            match term.definition (term.defs c) n
                Some d ->
                    if len args == len d.params and (len args > 0 or d.kind == term.Plain) and model.lambda_free d.body
                        and model.all_lambda_free args and term.quantifier_free d.body and term.all_quantifier_free args
                            Some [yes (eq (App (Fun n) args) (term.instance_of d.body args))]
                    else
                        None
                None   -> None
        IteThen t           ->
            match t
                App (Prim Ite) [p, a, _] -> Some [no p, yes (eq t a)]
                _                        -> None
        IteElse t           ->
            match t
                App (Prim Ite) [p, _, b] -> Some [yes p, yes (eq t b)]
                _                        -> None
        Define n            ->
            match model.constant_body c n
                Some b -> Some [yes (eq (App (Fun n) []) b)]
                None   -> None

# The terms the steps use: the atoms of the clauses they add.
export transparent fn terms_of c goal steps -> ts : c~Context, goal~Term, steps~List Step, ts~List Term
    match steps
        []        -> []
        s :: rest ->
            match step_clause c goal s
                Some cl -> atoms cl ++ terms_of c goal rest
                None    -> terms_of c goal rest

# The terms `refutation` uses: the goal, and the atoms of the clauses its
# steps add (each fact a `Fact` step cites among them).
export transparent fn terms c goal refutation -> ts : c~Context, goal~Term, refutation~Refutation, ts~List Term
    goal :: terms_of c goal refutation.steps

# ── Checking ─────────────────────────────────────────────────────────────────

# The clauses added so far are `db`, the last first: clause `h` (numbered
# from 0, in the order added) is the one with `h` clauses before it.
export transparent fn clause_at db h -> r : db~List (List Lit), h~Nat, r~Option (List Lit)
    if h < len db then term.element (len db - 1 - h) db else None

# The literals of `cl` whose negation isn't in `assigned`.
export transparent fn open_lits assigned cl -> r : assigned~List Lit, cl~List Lit, r~List Lit
    match cl
        []        -> []
        l :: rest -> if contains assigned (negated l) then open_lits assigned rest else l :: open_lits assigned rest

# Unit propagation along `hints`, from the literals `assigned`: whether it
# reaches a clause with every literal false. Each hint must leave one
# literal open, which is then assigned, or none.
export transparent fn propagate db assigned hints -> r : db~List (List Lit), assigned~List Lit, hints~List Nat, r~Bool
    match hints
        []        -> False
        h :: rest ->
            match clause_at db h
                Some cl ->
                    match open_lits assigned cl
                        []  -> True
                        [l] -> propagate db (l :: assigned) rest
                        _   -> False
                None    -> False

# Each literal of `cl`, negated.
export transparent fn negate_all cl -> r : cl~List Lit, r~List Lit
    match cl
        []        -> []
        l :: rest -> negated l :: negate_all rest

# Whether step `s`, adding `cl` after `db`, is right.
export transparent fn step_ok c db s cl -> r : c~Context, db~List (List Lit), s~Step, cl~List Lit, r~Bool
    match s
        Structure t _   -> model.boolean c t and model.booleans c (parts (term.structure t))
        Resolve _ hints -> propagate db (negate_all cl) hints
        _               -> True

# The clauses after the steps, the last first, if every step is right and
# every atom is a closed `Bool` term of `c`.
export transparent fn run c goal db steps -> r : c~Context, goal~Term, db~List (List Lit), steps~List Step,
                                                 r~Option (List (List Lit))
    match steps
        []        -> Some db
        s :: rest ->
            match step_clause c goal s
                Some cl ->
                    if model.booleans c (atoms cl) and step_ok c db s cl then run c goal (cl :: db) rest else None
                None    -> None

# Whether `refutation` refutes the facts of `c` and the goal taken as false:
# the goal is a closed `Bool` term of `c`, every step is right, the last
# adds the empty clause, and neither `c` (`term.context_quantifier_free`)
# nor a term the refutation uses has a `forall` inside a formula
# (`term.All`): no model gives one a value, so an interpretation that
# satisfies a context with one, where it is reached, may have no `Model`
# meeting `checks_sound`'s premises, and the theorem would not speak of
# every interpretation.
export transparent fn checks c goal refutation -> r : c~Context, goal~Term, refutation~Refutation, r~Bool
    model.boolean c goal and term.context_quantifier_free c and term.all_quantifier_free (terms c goal refutation)
        and match run c goal [] refutation.steps
            Some (last :: _) -> last == []
            _                -> False

# ── Truth of literals and clauses ────────────────────────────────────────────

export transparent fn lit_holds c m l -> r : c~Context, m~Model, l~Lit, r~Bool
    if l.pos then model.holds c m l.atom else model.fails c m l.atom

# Whether some literal of `cl` is true.
export transparent fn clause_holds c m cl -> r : c~Context, m~Model, cl~List Lit, r~Bool
    match cl
        []        -> False
        l :: rest -> lit_holds c m l or clause_holds c m rest

# Whether every literal of `ls` is true.
export transparent fn lits_hold c m ls -> r : c~Context, m~Model, ls~List Lit, r~Bool
    match ls
        []        -> True
        l :: rest -> lit_holds c m l and lits_hold c m rest

# Whether every clause of `db` is true.
export transparent fn db_holds c m db -> r : c~Context, m~Model, db~List (List Lit), r~Bool
    match db
        []         -> True
        cl :: rest -> clause_holds c m cl and db_holds c m rest

# Whether each of `ts` has a value of its sort.
export transparent fn valued c m ts -> r : c~Context, m~Model, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> model.has_value c m t and valued c m rest

lemma lit_not_both c m l : c~Context, m~Model, l~Lit
    ensures not (lit_holds c m l and lit_holds c m (negated l))
    proof
        have model.not_both c m l.atom

lemma lit_two c m l : c~Context, m~Model, l~Lit, model.boolean c l.atom, model.has_value c m l.atom
    ensures lit_holds c m l or lit_holds c m (negated l)
    proof
        have model.two_valued c m l.atom

lemma contains_holds c m ls x : c~Context, m~Model, ls~List Lit, x~Lit, lits_hold c m ls, contains ls x
    ensures lit_holds c m x
    proof
        match ls
            []        -> auto
            l :: rest -> if l == x then auto else have contains_holds c m rest x

# A true clause keeps a true literal among those `assigned` doesn't falsify.
lemma open_holds c m assigned cl : c~Context, m~Model, assigned~List Lit, cl~List Lit, lits_hold c m assigned,
                                   clause_holds c m cl
    ensures clause_holds c m (open_lits assigned cl)
    proof
        match cl
            []        -> auto
            l :: rest ->
                if lit_holds c m l
                    if contains assigned (negated l)
                        have contains_holds c m assigned (negated l)
                        have lit_not_both c m l
                    else
                        auto
                else
                    have open_holds c m assigned rest

lemma drop_holds c m db k cl : c~Context, m~Model, db~List (List Lit), k~Nat, cl~List Lit, db_holds c m db,
                               term.element k db == Some cl
    ensures clause_holds c m cl
    proof
        match db
            []        -> auto
            d :: rest -> if k == 0 then auto else have drop_holds c m rest (k - 1) cl

lemma at_holds c m db h cl : c~Context, m~Model, db~List (List Lit), h~Nat, cl~List Lit, db_holds c m db,
                             clause_at db h == Some cl
    ensures clause_holds c m cl
    proof
        have drop_holds c m db (len db - 1 - h) cl

# From true literals, unit propagation over true clauses never reaches a
# clause with every literal false.
lemma propagate_sound c m db assigned hints : c~Context, m~Model, db~List (List Lit), assigned~List Lit, hints~List Nat,
                                              db_holds c m db, lits_hold c m assigned
    ensures not (propagate db assigned hints)
    proof
        match hints
            []        -> auto
            h :: rest ->
                match clause_at db h
                    Some cl ->
                        have at_holds c m db h cl
                        have open_holds c m assigned cl
                        match open_lits assigned cl
                            []  -> auto
                            [l] -> have propagate_sound c m db (l :: assigned) rest
                            _   -> auto
                    None    -> auto

# A clause that isn't true, whose atoms have values: every literal's
# negation is true.
lemma negations_hold c m cl : c~Context, m~Model, cl~List Lit, model.booleans c (atoms cl), valued c m (atoms cl),
                              not (clause_holds c m cl)
    ensures lits_hold c m (negate_all cl)
    proof
        match cl
            []        -> auto
            l :: rest ->
                have lit_two c m l
                have negations_hold c m rest

lemma resolve_sound c m db cl hints : c~Context, m~Model, db~List (List Lit), cl~List Lit, hints~List Nat,
                                      model.booleans c (atoms cl), valued c m (atoms cl), db_holds c m db,
                                      propagate db (negate_all cl) hints
    ensures clause_holds c m cl
    proof
        if clause_holds c m cl
            auto
        else
            have negations_hold c m cl
            have propagate_sound c m db (negate_all cl) hints

lemma atoms_no ts : ts~List Term
    ensures atoms (all_no ts) == ts
    proof
        match ts
            []        -> auto
            _ :: rest -> have atoms_no rest

lemma atoms_yes ts : ts~List Term
    ensures atoms (all_yes ts) == ts
    proof
        match ts
            []        -> auto
            _ :: rest -> have atoms_yes rest

lemma nth_holds c m ps i p : c~Context, m~Model, ps~List Term, i~Nat, p~Term, model.holds_all c m ps,
                             term.element i ps == Some p
    ensures model.holds c m p
    proof
        match ps
            []        -> auto
            q :: rest ->
                have model.holds_all_cons c m q rest
                if i == 0 then auto else have nth_holds c m rest (i - 1) p

lemma nth_fails c m ps i p : c~Context, m~Model, ps~List Term, i~Nat, p~Term, model.fails_all c m ps,
                             term.element i ps == Some p
    ensures model.fails c m p
    proof
        match ps
            []        -> auto
            _ :: rest -> if i == 0 then auto else have nth_fails c m rest (i - 1) p

lemma nth_fails_one c m ps i p : c~Context, m~Model, ps~List Term, i~Nat, p~Term, model.fails c m p,
                                 term.element i ps == Some p
    ensures model.fails_one c m ps
    proof
        match ps
            []        -> auto
            _ :: rest -> if i == 0 then auto else have nth_fails_one c m rest (i - 1) p

lemma nth_holds_one c m ps i p : c~Context, m~Model, ps~List Term, i~Nat, p~Term, model.holds c m p,
                                 term.element i ps == Some p
    ensures model.holds_one c m ps
    proof
        match ps
            []        -> auto
            _ :: rest -> if i == 0 then auto else have nth_holds_one c m rest (i - 1) p

# Parts with values not all true: one is false.
lemma some_false c m ps : c~Context, m~Model, ps~List Term, model.booleans c ps, valued c m ps,
                          not (model.holds_all c m ps)
    ensures clause_holds c m (all_no ps)
    proof
        match ps
            []        -> have model.holds_all_nil c m
            p :: rest ->
                have model.holds_all_cons c m p rest
                have model.two_valued c m p
                if model.holds c m p then have some_false c m rest else auto

# Parts with values not all false: one is true.
lemma some_true c m ps : c~Context, m~Model, ps~List Term, model.booleans c ps, valued c m ps,
                         not (model.fails_all c m ps)
    ensures clause_holds c m (all_yes ps)
    proof
        match ps
            []        -> auto
            p :: rest ->
                have model.two_valued c m p
                if model.fails c m p then have some_true c m rest else auto

# Whether each of `ts` is true or false.
export transparent fn decided c m ts -> r : c~Context, m~Model, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> (model.holds c m t or model.fails c m t) and decided c m rest

lemma decided_of c m ts : c~Context, m~Model, ts~List Term, model.booleans c ts, valued c m ts
    ensures decided c m ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                have model.two_valued c m t
                have decided_of c m rest

# Every clause the Boolean structure of `t` gives is true, where its atoms
# have values.
lemma structure_sound c m t which cl : c~Context, m~Model, t~Term, which~Nat, cl~List Lit,
                                       structure_clause t which == Some cl, model.boolean c t,
                                       model.booleans c (parts (term.structure t)), model.booleans c (atoms cl),
                                       valued c m (atoms cl)
    ensures clause_holds c m cl
    proof
        have model.not_both c m t
        have decided_of c m (atoms cl)
        match term.structure t
            ConstOf b     ->
                have model.const_meaning c m t b
                have model.holds_is c m t
            NotOf a       ->
                have model.not_meaning c m t a
                have model.not_both c m a
            AndOf ps      ->
                have model.and_meaning c m t ps
                if which == 0
                    have atoms_no ps
                    if model.holds c m t then auto else have some_false c m ps
                else
                    match term.element (which - 1) ps
                        Some p ->
                            if model.holds c m t then have nth_holds c m ps (which - 1) p else auto
                        None   -> auto
            OrOf ps       ->
                have model.or_meaning c m t ps
                if which == 0
                    have atoms_yes ps
                    if model.holds c m t then have some_true c m ps else auto
                else
                    match term.element (which - 1) ps
                        Some p ->
                            have model.not_both c m p
                            if model.holds c m p then have nth_holds_one c m ps (which - 1) p else auto
                        None   -> auto
            ImpliesOf a b ->
                have model.implies_meaning c m t a b
                have model.not_both c m a
                have model.not_both c m b
            IteOf p a b   ->
                have model.ite_meaning c m t p a b
                have model.holds_is c m t
                have model.holds_is c m a
                have model.holds_is c m b
                have model.not_both c m p
                have model.not_both c m a
                have model.not_both c m b
            IffOf a b     ->
                have model.iff_meaning c m t a b
                have model.not_both c m a
                have model.not_both c m b
            _             -> auto

lemma fact_holds c m fs k f : c~Context, m~Model, fs~List Term, k~Nat, f~Term, model.holds_all c m fs,
                              term.element k fs == Some f
    ensures model.holds c m f
    proof
        have nth_holds c m fs k f

# The atoms in front of a list of terms that all have values have values.
lemma valued_front c m xs ys : c~Context, m~Model, xs~List Term, ys~List Term,
                               defined: (forall t : t~Term, contains (xs ++ ys) t, model.has_value c m t)
    ensures valued c m xs
    proof
        match xs
            []        -> auto
            x :: rest ->
                have defined x
                have valued_front c m rest ys

lemma defined_back c m xs ys : c~Context, m~Model, xs~List Term, ys~List Term,
                               defined: (forall t : t~Term, contains (xs ++ ys) t, model.has_value c m t)
    ensures forall t : t~Term, contains ys t implies model.has_value c m t
    proof
        have list.contains_append xs ys t
        have defined t

# ── Equality ─────────────────────────────────────────────────────────────────
# Each equality step's clause is true where its atoms have values: `(= a b)`
# compares the values of `a` and `b` (`model.eq_meaning`), so its value
# gives them values, and one head applied to arguments with the same values
# and sorts has one value (`model.congruent`).

# The sides of a closed `Bool` equality have one sort.
lemma eq_sorts c a b : c~Context, a~Term, b~Term, model.boolean c (eq a b)
    ensures term.sort_of (term.signature c) [] a == term.sort_of (term.signature c) [] b
    proof
        let sig = term.signature c
        have term.sort_of_app sig [] (Prim Eq) [a, b]
        have term.sorts_of_cons sig [] a [b]
        have term.sorts_of_cons sig [] b []
        have term.sorts_of_nil sig []
        match term.sort_of sig [] a
            Ok x  ->
                match term.sort_of sig [] b
                    Ok y  -> have term.apply_prim sig Eq [x, y]
                    Err _ -> auto
            Err _ -> auto

# A true equality's sides have one value; an equality whose sides have one
# value is true, if it has a value.
lemma eq_holds c m a b : c~Context, m~Model, a~Term, b~Term, model.boolean c (eq a b)
    ensures (model.holds c m (eq a b) implies model.eval c m a == model.eval c m b)
        and (model.has_value c m (eq a b) and model.eval c m a == model.eval c m b implies model.holds c m (eq a b))
    proof
        have model.eq_meaning c m a b
        have model.holds_is c m (eq a b)
        have model.has_value_def c m (eq a b)

lemma refl_sound c m a : c~Context, m~Model, a~Term, model.booleans c (atoms [yes (eq a a)]),
                         valued c m (atoms [yes (eq a a)])
    ensures clause_holds c m [yes (eq a a)]
    proof
        have eq_holds c m a a

lemma symm_sound c m a b : c~Context, m~Model, a~Term, b~Term, model.booleans c (atoms [no (eq a b), yes (eq b a)]),
                           valued c m (atoms [no (eq a b), yes (eq b a)])
    ensures clause_holds c m [no (eq a b), yes (eq b a)]
    proof
        have eq_holds c m a b
        have eq_holds c m b a
        have model.two_valued c m (eq a b)

lemma trans_sound c m a b d : c~Context, m~Model, a~Term, b~Term, d~Term,
                              model.booleans c (atoms [no (eq a b), no (eq b d), yes (eq a d)]),
                              valued c m (atoms [no (eq a b), no (eq b d), yes (eq a d)])
    ensures clause_holds c m [no (eq a b), no (eq b d), yes (eq a d)]
    proof
        have eq_holds c m a b
        have eq_holds c m b d
        have eq_holds c m a d
        have model.two_valued c m (eq a b)
        have model.two_valued c m (eq b d)

lemma atoms_append xs ys : xs~List Lit, ys~List Lit
    ensures atoms (xs ++ ys) == atoms xs ++ atoms ys
    proof
        match xs
            []        -> auto
            _ :: rest -> have atoms_append rest ys

lemma booleans_append c xs ys : c~Context, xs~List Term, ys~List Term
    ensures model.booleans c (xs ++ ys) == (model.booleans c xs and model.booleans c ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have booleans_append c rest ys

lemma valued_append c m xs ys : c~Context, m~Model, xs~List Term, ys~List Term
    ensures valued c m (xs ++ ys) == (valued c m xs and valued c m ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have valued_append c m rest ys

lemma clause_append c m xs ys : c~Context, m~Model, xs~List Lit, ys~List Lit
    ensures clause_holds c m (xs ++ ys) == (clause_holds c m xs or clause_holds c m ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have clause_append c m rest ys

# Where no literal of `differing xs ys` is true and each has a value, the
# arguments in each place have one value and one sort.
lemma differing_same c m xs ys ls : c~Context, m~Model, xs~List Term, ys~List Term, ls~List Lit, differing xs ys == Some ls,
                                    model.booleans c (atoms ls), valued c m (atoms ls), not (clause_holds c m ls)
    ensures model.evals c m xs == model.evals c m ys
        and term.sorts_of (term.signature c) [] xs == term.sorts_of (term.signature c) [] ys
    proof
        let sig = term.signature c
        match (xs, ys)
            (x :: xr, y :: yr) ->
                have term.sorts_of_cons sig [] x xr
                have term.sorts_of_cons sig [] y yr
                match differing xr yr
                    Some rest ->
                        if x == y
                            have differing_same c m xr yr rest
                        else
                            have eq_sorts c x y
                            have eq_holds c m x y
                            have model.two_valued c m (eq x y)
                            have differing_same c m xr yr rest
            _                  -> auto

lemma cong_sound c m h xs ys ls : c~Context, m~Model, h~Head, xs~List Term, ys~List Term, ls~List Lit,
                                  differing xs ys == Some ls,
                                  model.booleans c (atoms (ls ++ [yes (eq (App h xs) (App h ys))])),
                                  valued c m (atoms (ls ++ [yes (eq (App h xs) (App h ys))]))
    ensures clause_holds c m (ls ++ [yes (eq (App h xs) (App h ys))])
    proof
        let last = [yes (eq (App h xs) (App h ys))]
        have atoms_append ls last
        have booleans_append c (atoms ls) (atoms last)
        have valued_append c m (atoms ls) (atoms last)
        have clause_append c m ls last
        if clause_holds c m ls
            auto
        else
            have differing_same c m xs ys ls
            have model.congruent c m h xs ys
            have eq_holds c m (App h xs) (App h ys)

# ── Datatypes ────────────────────────────────────────────────────────────────
# Each datatype step's clause is true where its atoms have values: a
# constructor's application is `Constructed` of its arguments' values
# (`model.con_meaning`), a tester compares constructors
# (`model.is_meaning`), a selector at its own constructor's value gives the
# field (`model.sel_meaning`), and a datatype's value is built by one of its
# constructors with exactly its fields (`model.eval_constructed`).

lemma selcon_sound c m d k args xs j x : c~Context, m~Model, d~Nat, k~Nat, args~List Sort, xs~List Term, j~Nat, x~Term,
                                         term.element j xs == Some x,
                                         model.booleans c (atoms [yes (eq (App (Sel d k j) [App (Con d k args) xs]) x)]),
                                         valued c m (atoms [yes (eq (App (Sel d k j) [App (Con d k args) xs]) x)])
    ensures clause_holds c m [yes (eq (App (Sel d k j) [App (Con d k args) xs]) x)]
    proof
        let t = App (Con d k args) xs
        let s = App (Sel d k j) [t]
        have eq_holds c m s x
        have model.eq_meaning c m s x
        have model.has_value_def c m (eq s x)
        match model.eval c m s
            Ok w ->
                have model.sel_meaning c m d k j t w
                match model.eval c m t
                    Ok tv ->
                        have model.con_meaning c m d k args xs tv
                        match tv
                            Constructed _ vs -> have model.evals_nth c m xs vs j x

lemma iscon_sound c m d k args xs l : c~Context, m~Model, d~Nat, k~Nat, args~List Sort, xs~List Term, l~Nat,
                                      model.booleans c [App (Is d l) [App (Con d k args) xs]],
                                      valued c m [App (Is d l) [App (Con d k args) xs]]
    ensures clause_holds c m [Lit (k == l) (App (Is d l) [App (Con d k args) xs])]
    proof
        let t = App (Con d k args) xs
        let s = App (Is d l) [t]
        have model.has_value_def c m s
        have model.holds_is c m s
        match model.eval c m s
            Ok w ->
                have model.is_meaning c m d l t w
                match model.eval c m t
                    Ok tv -> have model.con_meaning c m d k args xs tv

lemma distinct_sound c m d k a xs l b ys : c~Context, m~Model, d~Nat, k~Nat, a~List Sort, xs~List Term, l~Nat,
                                           b~List Sort, ys~List Term, k != l,
                                           model.booleans c [eq (App (Con d k a) xs) (App (Con d l b) ys)],
                                           valued c m [eq (App (Con d k a) xs) (App (Con d l b) ys)]
    ensures clause_holds c m [no (eq (App (Con d k a) xs) (App (Con d l b) ys))]
    proof
        let t = App (Con d k a) xs
        let u = App (Con d l b) ys
        have model.eq_meaning c m t u
        have model.has_value_def c m (eq t u)
        have model.holds_is c m (eq t u)
        match (model.eval c m t, model.eval c m u)
            (Ok tv, Ok uv) ->
                have model.con_meaning c m d k a xs tv
                have model.con_meaning c m d l b ys uv
            _              -> auto

lemma inject_sound c m d k a xs b ys j x y : c~Context, m~Model, d~Nat, k~Nat, a~List Sort, xs~List Term, b~List Sort,
                                             ys~List Term, j~Nat, x~Term, y~Term,
                                             term.element j xs == Some x, term.element j ys == Some y,
                                             model.booleans c (atoms [no (eq (App (Con d k a) xs) (App (Con d k b) ys)), yes (eq x y)]),
                                             valued c m (atoms [no (eq (App (Con d k a) xs) (App (Con d k b) ys)), yes (eq x y)])
    ensures clause_holds c m [no (eq (App (Con d k a) xs) (App (Con d k b) ys)), yes (eq x y)]
    proof
        let t = App (Con d k a) xs
        let u = App (Con d k b) ys
        have eq_holds c m x y
        have model.two_valued c m (eq t u)
        if model.holds c m (eq t u)
            have model.eq_meaning c m t u
            have model.holds_is c m (eq t u)
            match model.eval c m t
                Ok tv ->
                    have model.con_meaning c m d k a xs tv
                    have model.con_meaning c m d k b ys tv
                    match tv
                        Constructed _ vs ->
                            have model.evals_nth c m xs vs j x
                            have model.evals_nth c m ys vs j y
        else
            auto

# Where `x`'s value is `Constructed k fs` and the selections from `j` have
# values `vs`, those are the fields from `j`.
lemma selections_values c m d k j n x fs vs : c~Context, m~Model, d~Nat, k~Nat, j~Nat, n~Nat, x~Term, fs~List Value,
                                              vs~List Value, model.eval c m x == Ok (Constructed k fs),
                                              len fs == n, j <= n,
                                              model.evals c m (selections d k j n x) == list.map (\v -> Ok v) vs
    ensures vs == drop j fs
    proof
        decreasing n - j
        if j < n
            match vs
                v :: vr ->
                    have model.sel_meaning c m d k j x v
                    have list.drop_cons_head j fs v
                    have selections_values c m d k (j + 1) n x fs vr
        else
            have list.head_drop j fs

# The clause of `Shape x k` is true where its atoms have values: `x`'s value
# is built by some constructor `l` with exactly its fields; if `l` isn't
# `k`, the tester is false; if it is, the selections give its fields, and
# the application of `k` to them has `x`'s value. With one constructor, `l`
# and `k` are both 0.
lemma shape_sound c m x k cl : c~Context, m~Model, x~Term, k~Nat, cl~List Lit,
                               shape_clause (term.signature c) x k == Some cl,
                               model.booleans c (atoms cl), valued c m (atoms cl)
    ensures clause_holds c m cl
    proof
        let sig = term.signature c
        match term.sort_of sig [] x
            Ok (Data d args) ->
                match term.ctor sig d k
                    Some con ->
                        let n = len con.fields
                        let r = App (Con d k args) (selections d k 0 n x)
                        have eq_holds c m x r
                        have model.eq_meaning c m x r
                        have model.has_value_def c m (eq x r)
                        match (model.eval c m x, model.eval c m r)
                            (Ok xv, Ok rv) ->
                                have model.eval_constructed c m x d args xv
                                match xv
                                    Constructed l fs ->
                                        if len sig.datatypes[d].ctors == 1
                                            have list.head_drop k sig.datatypes[d].ctors
                                            have list.head_drop l sig.datatypes[d].ctors
                                            have model.con_meaning c m d k args (selections d k 0 n x) rv
                                            match rv
                                                Constructed _ vs -> have selections_values c m d k 0 n x fs vs
                                        else
                                            let s = App (Is d k) [x]
                                            have model.has_value_def c m s
                                            have model.holds_is c m s
                                            match model.eval c m s
                                                Ok w ->
                                                    have model.is_meaning c m d k x w
                                                    if l == k
                                                        have model.con_meaning c m d k args (selections d k 0 n x) rv
                                                        match rv
                                                            Constructed _ vs -> have selections_values c m d k 0 n x fs vs
                                                    else
                                                        auto

# ── Definitions ──────────────────────────────────────────────────────────────
# `Unfold`'s clause is true where its atom has a value and the definition's
# equation holds at the values of the closed subterms of the terms used:
# the call's value gives its arguments values (`model.call_args`), the
# arguments are among those subterms, and there the equation gives the
# instance (`model.instance_meaning`).

# A term among `ts` has its closed subterms among theirs.
lemma subterms_within ts t x : ts~List Term, t~Term, x~Term, contains ts t,
                               contains (term.closed_subterms [t]) x
    ensures contains (term.closed_subterms ts) x
    proof
        match ts
            []        -> auto
            u :: rest ->
                match u
                    App _ args ->
                        have list.contains_append (term.closed_subterms args) (term.closed_subterms rest) x
                        have list.contains_append (term.closed_subterms args) (term.closed_subterms []) x
                        if u == t then auto else have subterms_within rest t x
                    _          -> if u == t then auto else have subterms_within rest t x

# Each of `ts` is among its closed subterms.
lemma subterms_contain ts x : ts~List Term, x~Term, contains ts x
    ensures contains (term.closed_subterms ts) x
    proof
        match ts
            []        -> auto
            u :: rest ->
                match u
                    App _ args ->
                        have list.contains_append (term.closed_subterms args) (term.closed_subterms rest) x
                        if u == x then auto else have subterms_contain rest x
                    _          -> if u == x then auto else have subterms_contain rest x

# The arguments of a call on one side of an equation among `used` are
# among the closed subterms of `used`.
lemma args_among used n args r : used~List Term, n~Nat, args~List Term, r~Term,
                                 contains used (eq (App (Fun n) args) r)
    ensures forall a : a~Term, contains args a implies contains (term.closed_subterms used) a
    proof
        let call_ = App (Fun n) args
        have term.closed_subterms [call_, r] == call_ :: term.closed_subterms args ++ term.closed_subterms [r]
        have term.closed_subterms [eq call_ r] == eq call_ r :: term.closed_subterms [call_, r] ++ term.closed_subterms []
        have subterms_contain args a
        have list.contains_append (term.closed_subterms args) (term.closed_subterms [r]) a
        have list.contains_append (term.closed_subterms [call_, r]) (term.closed_subterms []) a
        have subterms_within used (eq call_ r) a

# The value of a term among `ts` is among their values.
lemma among_contains c m ts t v : c~Context, m~Model, ts~List Term, t~Term, v~Value, contains ts t,
                                  model.eval c m t == Ok v
    ensures value_among c m ts v
    proof
        match ts
            []        -> auto
            u :: rest -> if u == t then auto else have among_contains c m rest t v

# The values of terms among `ts` are among their values.
lemma among_of_evals c m ts args vs : c~Context, m~Model, ts~List Term, args~List Term, vs~List Value,
                                      inside: (forall a : a~Term, contains args a, contains ts a),
                                      model.evals c m args == list.map (\v -> Ok v) vs
    ensures values_among c m ts vs
    proof
        match (args, vs)
            (a :: rest, v :: vr) ->
                have inside a
                have among_contains c m ts a v
                have among_of_evals c m ts rest vr
            _                    -> auto

lemma unfold_sound c m n d args used : c~Context, m~Model, n~Nat, d~Def, args~List Term, used~List Term,
                                       term.definition (term.defs c) n == Some d,
                                       model.lambda_free d.body, model.all_lambda_free args,
                                       term.quantifier_free d.body, term.all_quantifier_free args,
                                       model.booleans c (atoms [yes (eq (App (Fun n) args) (term.instance_of d.body args))]),
                                       valued c m (atoms [yes (eq (App (Fun n) args) (term.instance_of d.body args))]),
                                       contains used (eq (App (Fun n) args) (term.instance_of d.body args)),
                                       definitions: (forall g e vs : g~Nat, e~Def, vs~List Value,
                                                     contains (term.defs c) (g, e),
                                                     values_among c m (term.closed_subterms used) vs,
                                                     model.holds_at c m (model.definition_axiom g e) vs)
    ensures clause_holds c m [yes (eq (App (Fun n) args) (term.instance_of d.body args))]
    proof
        let call_ = App (Fun n) args
        let inst = term.instance_of d.body args
        have term.definition_listed (term.defs c) n d
        have model.has_value_def c m (eq call_ inst)
        have model.eq_meaning c m call_ inst
        match model.eval c m call_
            Ok w  ->
                have model.call_args c m n args w
                match model.known_values c m args
                    Some vs ->
                        have args_among used n args inst
                        have among_of_evals c m (term.closed_subterms used) args vs
                        have definitions n d vs
                        have model.instance_meaning c m n d args vs
            Err _ -> auto

# Terms among `xs ++ ys` that are among `used`: those of `xs`, and those of
# `ys`. `list.contains_append` at each term, stated over all of them:
# `run_sound`'s `inside` premise and `step_sound`'s `in_used` are
# `forall`s, proved at a call at a fresh term the proof can't name, so
# std's lemma, which takes the term as an argument, can't be given there;
# these give it under the `forall`.
lemma used_front used xs ys : used~List Term, xs~List Term, ys~List Term,
                              inside: (forall t : t~Term, contains (xs ++ ys) t, contains used t)
    ensures forall t : t~Term, contains xs t implies contains used t
    proof
        have list.contains_append xs ys t
        have inside t

lemma used_back used xs ys : used~List Term, xs~List Term, ys~List Term,
                             inside: (forall t : t~Term, contains (xs ++ ys) t, contains used t)
    ensures forall t : t~Term, contains ys t implies contains used t
    proof
        have list.contains_append xs ys t
        have inside t

# The clause a right step adds is true, where the goal isn't.
lemma step_sound c goal m db s cl used : c~Context, goal~Term, m~Model, db~List (List Lit), s~Step, cl~List Lit,
                                         used~List Term, step_clause c goal s == Some cl, model.booleans c (atoms cl),
                                         step_ok c db s cl, valued c m (atoms cl), db_holds c m db,
                                         model.holds_all c m (term.facts c), not (model.holds c m goal),
                                         in_used: (forall t : t~Term, contains (atoms cl) t, contains used t),
                                         definitions: (forall g e vs : g~Nat, e~Def, vs~List Value,
                                                       contains (term.defs c) (g, e),
                                                       values_among c m (term.closed_subterms used) vs,
                                                       model.holds_at c m (model.definition_axiom g e) vs)
    ensures clause_holds c m cl
    proof
        match s
            Fact k               ->
                match term.element k (term.facts c)
                    Some f -> have fact_holds c m (term.facts c) k f
                    None   -> auto
            NotGoal              -> have model.two_valued c m goal
            Structure t which    -> have structure_sound c m t which cl
            Resolve clause hints -> have resolve_sound c m db cl hints
            Refl a               -> have refl_sound c m a
            Symm a b             -> have symm_sound c m a b
            Trans a b d          -> have trans_sound c m a b d
            Cong h xs ys         ->
                match differing xs ys
                    Some ls -> have cong_sound c m h xs ys ls
                    None    -> auto
            Linear ls ks         -> have linear_sound c m ls ks
            EqLe a b             -> have eqle_sound c m a b
            EqGe a b             -> have eqge_sound c m a b
            Split a b            -> have split_sound c m a b
            SelCon t j           ->
                match t
                    App (Con d k args) xs ->
                        match term.element j xs
                            Some x -> have selcon_sound c m d k args xs j x
                            None   -> auto
                    _                     -> auto
            IsCon t l            ->
                match t
                    App (Con d k args) xs -> have iscon_sound c m d k args xs l
                    _                     -> auto
            Distinct t u         ->
                match (t, u)
                    (App (Con d k a) xs, App (Con _ l b) ys) -> have distinct_sound c m d k a xs l b ys
                    _                                        -> auto
            Inject t u j         ->
                match (t, u)
                    (App (Con d k a) xs, App (Con _ _ b) ys) ->
                        match (term.element j xs, term.element j ys)
                            (Some x, Some y) -> have inject_sound c m d k a xs b ys j x y
                            _                -> auto
                    _                                        -> auto
            Shape x k            -> have shape_sound c m x k cl
            Unfold n args        ->
                match term.definition (term.defs c) n
                    Some d ->
                        have in_used (eq (App (Fun n) args) (term.instance_of d.body args))
                        have unfold_sound c m n d args used
                    None   -> auto
            LenNonneg t          -> have model.len_nonneg c m t
            LenUnit x            -> have model.len_unit c m x
            LenConcat xs         -> have model.len_concat c m xs
            NthUnit x            -> have model.nth_unit c m x
            NthLeft xs i         ->
                match xs
                    x :: _ :: _ -> have nth_left_sound c m xs x i
                    _           -> auto
            DivMod x k           -> have model.div_mod c m x k
            ModNonneg x k        -> have model.mod_nonneg c m x k
            ModBelow x k         -> have model.mod_below c m x k
            ModNonnegBy x k      -> have mod_nonneg_by_sound c m x k
            ModBelowPos x k      -> have mod_below_pos_sound c m x k
            ModBelowNeg x k      -> have mod_below_neg_sound c m x k
            MulNonneg x y        -> have mul_nonneg_sound c m x y
            MulNonpos x y        -> have mul_nonpos_sound c m x y
            MulMixed x y         -> have mul_mixed_sound c m x y
            MulMixedRev x y      -> have mul_mixed_rev_sound c m x y
            MulAtLeastRight x y  -> have mul_at_least_right_sound c m x y
            MulAtLeastLeft x y   -> have mul_at_least_left_sound c m x y
            IteThen t            ->
                match t
                    App (Prim Ite) [p, a, b] -> have ite_then_sound c m p a b
                    _                        -> auto
            IteElse t            ->
                match t
                    App (Prim Ite) [p, a, b] -> have ite_else_sound c m p a b
                    _                        -> auto
            Define n             ->
                match model.constant_body c n
                    Some b ->
                        have definitions_at_none c m (term.closed_subterms used)
                        have model.constant_holds c m n b
                    None   -> auto

# Running the steps from true clauses adds only true clauses, where the goal
# isn't true.
lemma run_sound c goal m db steps out used : c~Context, goal~Term, m~Model, db~List (List Lit), steps~List Step,
                                             out~List (List Lit), used~List Term, run c goal db steps == Some out,
                                             db_holds c m db, model.holds_all c m (term.facts c),
                                             not (model.holds c m goal),
                                             defined: (forall t : t~Term, contains (terms_of c goal steps) t,
                                                       model.has_value c m t),
                                             inside: (forall t : t~Term, contains (terms_of c goal steps) t,
                                                      contains used t),
                                             definitions: (forall g e vs : g~Nat, e~Def, vs~List Value,
                                                           contains (term.defs c) (g, e),
                                                           values_among c m (term.closed_subterms used) vs,
                                                           model.holds_at c m (model.definition_axiom g e) vs)
    ensures db_holds c m out
    proof
        match steps
            []        -> auto
            s :: rest ->
                match step_clause c goal s
                    Some cl ->
                        have valued_front c m (atoms cl) (terms_of c goal rest)
                        have defined_back c m (atoms cl) (terms_of c goal rest)
                        have used_front used (atoms cl) (terms_of c goal rest)
                        have used_back used (atoms cl) (terms_of c goal rest)
                        have step_sound c goal m db s cl used
                        have run_sound c goal m (cl :: db) rest out used
                    None    -> auto

# ── Linear arithmetic ────────────────────────────────────────────────────────
# Integer comparisons read as linear constraints (S6d, #798). A sum is
# integer multiples of terms and a constant; a constraint says a sum of
# multiples is at most a bound. Everything here is the checker's side: a
# `Linear` step names its coefficients, and `farkas` checks them.

# A linear constraint over the integers: the sum of `k * t` for each
# `(t, k)` of `terms` is at most `bound`. A term may occur more than once.
export record Constraint
    terms~List (Term, Int)
    bound~Int

# Each coefficient multiplied by `k`.
export transparent fn scale k ts -> r : k~Int, ts~List (Term, Int), r~List (Term, Int)
    list.map (\(t, j) -> (t, k * j)) ts

# `t` as integer multiples of terms and a constant: numerals, `+` (of two
# or more), `-` (binary and unary), and `*` with a side whose sum has no
# terms are taken apart; any other term is one term with coefficient 1
# (an application of a function, a selector, `div`, `mod`, `*` of two sums
# with terms, `seq.len`, `select`, `ite`, a `let`, and an arithmetic
# operation applied to other than its number of arguments, which is no
# closed term).
export transparent fn sum_of t -> r : t~Term, r~(List (Term, Int), Int)
    match t
        App (Num n) []        -> ([], n)
        App (Prim Add) [a, b] ->
            let (xs, i) = sum_of a
            let (ys, j) = sum_of b
            (xs ++ ys, i + j)
        App (Prim Add) args if len args >= 3 -> sums_of args
        App (Prim Sub) [a, b] ->
            let (xs, i) = sum_of a
            let (ys, j) = sum_of b
            (xs ++ scale (-1) ys, i - j)
        App (Prim Neg) [a]    ->
            let (xs, i) = sum_of a
            (scale (-1) xs, 0 - i)
        App (Prim Mul) [a, b] ->
            match (sum_of a, sum_of b)
                (([], i), (ys, j)) -> (scale i ys, i * j)
                ((xs, i), ([], j)) -> (scale j xs, i * j)
                _                  -> ([(t, 1)], 0)
        _                     -> ([(t, 1)], 0)

# The sums of `ts` added: their terms in order, and their constants'
# sum.
export transparent fn sums_of ts -> r : ts~List Term, r~(List (Term, Int), Int)
    match ts
        []        -> ([], 0)
        t :: rest ->
            let (xs, i) = sum_of t
            let (ys, j) = sums_of rest
            (xs ++ ys, i + j)

# `a - b <= k`.
export transparent fn at_most a b k -> r : a~Term, b~Term, k~Int, r~Constraint
    let (xs, i) = sum_of a
    let (ys, j) = sum_of b
    Constraint (xs ++ scale (-1) ys) (k - i + j)

# The constraints literal `l` states, if it is an integer comparison:
#
# | atom       | true          | false         |
# |------------|---------------|---------------|
# | `(<= a b)` | `a - b <= 0`  | `b - a <= -1` |
# | `(< a b)`  | `a - b <= -1` | `b - a <= 0`  |
# | `(>= a b)` | `b - a <= 0`  | `a - b <= -1` |
# | `(> a b)`  | `b - a <= -1` | `a - b <= 0`  |
#
# `<` becomes `<= -1` because the sort is `Int` (a comparison has a sort
# only on two `Int`s, `term.int2`). An equality gives none: `EqLe` turns a
# true one into comparisons, `Split` a false one.
export transparent fn constraints l -> r : l~Lit, r~Option (List Constraint)
    match l.atom
        App (Prim Le) [a, b] -> Some [if l.pos then at_most a b 0 else at_most b a (-1)]
        App (Prim Lt) [a, b] -> Some [if l.pos then at_most a b (-1) else at_most b a 0]
        App (Prim Ge) [a, b] -> Some [if l.pos then at_most b a 0 else at_most a b (-1)]
        App (Prim Gt) [a, b] -> Some [if l.pos then at_most b a (-1) else at_most a b 0]
        _                    -> None

# The constraints of `ls`, in order, if every literal has some.
export transparent fn all_constraints ls -> r : ls~List Lit, r~Option (List Constraint)
    match ls
        []        -> Some []
        l :: rest ->
            match (constraints l, all_constraints rest)
                (Some cs, Some more) -> Some (cs ++ more)
                _                    -> None

# `cs` multiplied by `ks` and added, if there is one coefficient for each.
export transparent fn combine cs ks -> r : cs~List Constraint, ks~List Nat, r~Option Constraint
    match (cs, ks)
        ([], [])             -> Some (Constraint [] 0)
        (x :: xs, k :: rest) ->
            match combine xs rest
                Some s -> Some (Constraint (scale k x.terms ++ s.terms) (k * x.bound + s.bound))
                None   -> None
        _                    -> None

# `acc` with `k` added to the coefficient of `t` (at the end if it has
# none).
export transparent fn add_to acc t k -> r : acc~List (Term, Int), t~Term, k~Int, r~List (Term, Int)
    match acc
        []             -> [(t, k)]
        (u, j) :: rest -> if u == t then (u, j + k) :: rest else (u, j) :: add_to rest t k

# `ts` with each term once (terms compared as terms), its coefficients
# added, after `acc`: `std.collection.list.foldl` with `add_to`, written
# out (to be replaced, #1412).
export transparent fn collect ts acc -> r : ts~List (Term, Int), acc~List (Term, Int), r~List (Term, Int)
    match ts
        []             -> acc
        (t, k) :: rest -> collect rest (add_to acc t k)

# Whether every coefficient is 0.
export transparent fn all_zero ts -> r : ts~List (Term, Int), r~Bool
    list.all (\(_, k) -> k == 0) ts

# Whether the constraints of `ls`, multiplied by `ks` and added, give
# `0 <= bound` with `bound < 0`: every term's coefficients add to 0.
export transparent fn farkas ls ks -> r : ls~List Lit, ks~List Nat, r~Bool
    match all_constraints ls
        Some cs ->
            match combine cs ks
                Some s -> all_zero (collect s.terms []) and s.bound < 0
                None   -> False
        None    -> False

# `EqLe`'s clause: `[not (= a b), (<= a b)]`.
export transparent fn eqle_clause a b -> r : a~Term, b~Term, r~List Lit
    [no (eq a b), yes (App (Prim Le) [a, b])]

# `EqGe`'s clause: `[not (= a b), (>= a b)]`.
export transparent fn eqge_clause a b -> r : a~Term, b~Term, r~List Lit
    [no (eq a b), yes (App (Prim Ge) [a, b])]

# `Split`'s clause: `[(= a b), (< a b), (< b a)]`.
export transparent fn split_clause a b -> r : a~Term, b~Term, r~List Lit
    [yes (eq a b), yes (App (Prim Lt) [a, b]), yes (App (Prim Lt) [b, a])]

# `Σ k * v` over `ts`, `v` the value of each term, if each is an integer.
export transparent fn terms_value c m ts -> r : c~Context, m~Model, ts~List (Term, Int), r~Option Int
    match ts
        []             -> Some 0
        (t, k) :: rest ->
            match (model.eval c m t, terms_value c m rest)
                (Ok (Integer v), Some w) -> Some (k * v + w)
                _                        -> None

# The value of a sum (`sum_of`), if each of its terms is an integer.
export transparent fn sum_value c m s -> r : c~Context, m~Model, s~(List (Term, Int), Int), r~Option Int
    let (ts, k) = s
    match terms_value c m ts
        Some v -> Some (v + k)
        None   -> None

# Whether `k` holds in `m`: its terms are integers and its sum is at most
# its bound.
export transparent fn satisfied c m k -> r : c~Context, m~Model, k~Constraint, r~Bool
    match terms_value c m k.terms
        Some v -> v <= k.bound
        None   -> False

# Whether each of `ks` holds in `m`.
export transparent fn all_satisfied c m ks -> r : c~Context, m~Model, ks~List Constraint, r~Bool
    match ks
        []        -> True
        k :: rest -> satisfied c m k and all_satisfied c m rest

# ── Linear arithmetic: soundness ─────────────────────────────────────────────
# A sum's value follows the terms' values (`sum_meaning`); a true comparison
# satisfies its constraints (`constraints_hold`); constraints that all hold
# combine into one that holds (`combine_sound`), and collecting its terms
# keeps its value (`collect_value`), so a combination whose terms cancel is
# `0 <= bound` (`zero_value`), false when `bound < 0`.

lemma scale_value c m k ts : c~Context, m~Model, k~Int, ts~List (Term, Int)
    ensures terms_value c m (scale k ts)
        == match terms_value c m ts
            Some v -> Some (k * v)
            None   -> None
    proof
        match ts
            []             -> auto
            (_, _) :: rest -> have scale_value c m k rest

lemma append_value c m xs ys : c~Context, m~Model, xs~List (Term, Int), ys~List (Term, Int)
    ensures terms_value c m (xs ++ ys)
        == match (terms_value c m xs, terms_value c m ys)
            (Some a, Some b) -> Some (a + b)
            _                -> None
    proof
        match xs
            []             -> auto
            (_, _) :: rest -> have append_value c m rest ys

# An integer's value is its sum's value: each term of `sum_of t` is an
# integer, and the multiples and the constant add up to `t`'s value.
lemma sum_meaning c m t v : c~Context, m~Model, t~Term, v~Int, model.eval c m t == Ok (Integer v)
    ensures sum_value c m (sum_of t) == Some v
    proof
        match t
            App (Num n) []        -> have model.num_meaning c m n (Integer v)
            App (Prim Add) [a, b] ->
                have model.int_meaning c m Add a b (Integer v)
                match (model.eval c m a, model.eval c m b)
                    (Ok (Integer x), Ok (Integer y)) ->
                        have sum_meaning c m a x
                        have sum_meaning c m b y
                        let (xs, _) = sum_of a
                        let (ys, _) = sum_of b
                        have append_value c m xs ys
            App (Prim Add) args if len args >= 3 ->
                have model.adds_meaning c m args (Integer v)
                have sums_meaning c m args v
            App (Prim Sub) [a, b] ->
                have model.int_meaning c m Sub a b (Integer v)
                match (model.eval c m a, model.eval c m b)
                    (Ok (Integer x), Ok (Integer y)) ->
                        have sum_meaning c m a x
                        have sum_meaning c m b y
                        let (xs, _) = sum_of a
                        let (ys, _) = sum_of b
                        have scale_value c m (-1) ys
                        have append_value c m xs (scale (-1) ys)
            App (Prim Neg) [a]    ->
                have model.neg_meaning c m a (Integer v)
                match model.eval c m a
                    Ok (Integer x) ->
                        have sum_meaning c m a x
                        let (xs, _) = sum_of a
                        have scale_value c m (-1) xs
            App (Prim Mul) [a, b] ->
                have model.int_meaning c m Mul a b (Integer v)
                match (model.eval c m a, model.eval c m b)
                    (Ok (Integer x), Ok (Integer y)) ->
                        have sum_meaning c m a x
                        have sum_meaning c m b y
                        match (sum_of a, sum_of b)
                            (([], i), (ys, j)) ->
                                have scale_value c m i ys
                                have x == i
                                have terms_value c m ys == Some (y - j)
                                have i * (y - j) + i * j == x * y
                                have terms_value c m (scale i ys) == Some (i * (y - j))
                                have v == x * y
                                have sum_of t == (scale i ys, i * j)
                            ((xs, i), ([], j)) ->
                                have scale_value c m j xs
                                have y == j
                                have terms_value c m xs == Some (x - i)
                                have j * (x - i) + i * j == x * y
                                have terms_value c m (scale j xs) == Some (j * (x - i))
                                have v == x * y
                                have sum_of t == (scale j xs, i * j)
                            _                  -> auto
            _                     -> auto

# The sums of terms with values: each term of `sums_of ts` is an
# integer, and they add up to the values' sum.
lemma sums_meaning c m ts v : c~Context, m~Model, ts~List Term, v~Int, model.eval_sum c m ts == Some v
    ensures sum_value c m (sums_of ts) == Some v
    proof
        match ts
            []        -> auto
            t :: rest ->
                match (model.eval c m t, model.eval_sum c m rest)
                    (Ok (Integer x), Some y) ->
                        have sum_meaning c m t x
                        have sums_meaning c m rest y
                        let (xs, _) = sum_of t
                        let (ys, _) = sums_of rest
                        have append_value c m xs ys
                    _                        -> auto

# `a - b <= k` holds exactly when the values do.
lemma at_most_value c m a b k x y : c~Context, m~Model, a~Term, b~Term, k~Int, x~Int, y~Int,
                                    model.eval c m a == Ok (Integer x), model.eval c m b == Ok (Integer y)
    ensures satisfied c m (at_most a b k) == (x - y <= k)
    proof
        have sum_meaning c m a x
        have sum_meaning c m b y
        let (xs, _) = sum_of a
        let (ys, _) = sum_of b
        have scale_value c m (-1) ys
        have append_value c m xs (scale (-1) ys)

# A true literal satisfies each of its constraints.
lemma constraints_hold c m l cs : c~Context, m~Model, l~Lit, cs~List Constraint, lit_holds c m l,
                                  constraints l == Some cs
    ensures all_satisfied c m cs
    proof
        have model.holds_is c m l.atom
        match l.atom
            App (Prim Le) [a, b] -> have comparison_holds c m Le a b l.pos
            App (Prim Lt) [a, b] -> have comparison_holds c m Lt a b l.pos
            App (Prim Ge) [a, b] -> have comparison_holds c m Ge a b l.pos
            App (Prim Gt) [a, b] -> have comparison_holds c m Gt a b l.pos
            _                    -> auto

# `x` and `y` compared by `op` (`<=`, `<`, `>=`, else `>`).
fn compared op x y -> r : op~term.Op, x~Int, y~Int, r~Bool
    match op
        Le -> x <= y
        Lt -> x < y
        Ge -> x >= y
        _  -> x > y

# A comparison whose value is `p`: the values of its sides, compared.
lemma comparison_holds c m op a b p : c~Context, m~Model, op~term.Op, a~Term, b~Term, p~Bool,
                                      op == Le or op == Lt or op == Ge or op == Gt,
                                      model.eval c m (App (Prim op) [a, b]) == Ok (Truth p)
    ensures match (model.eval c m a, model.eval c m b)
        (Ok (Integer x), Ok (Integer y)) ->
            satisfied c m (at_most a b 0) == (x <= y) and satisfied c m (at_most b a (-1)) == (y < x)
                and satisfied c m (at_most a b (-1)) == (x < y) and satisfied c m (at_most b a 0) == (y <= x)
                and p == compared op x y
        _                                -> False
    proof
        have model.int_meaning c m op a b (Truth p)
        match (model.eval c m a, model.eval c m b)
            (Ok (Integer x), Ok (Integer y)) ->
                have at_most_value c m a b 0 x y
                have at_most_value c m b a (-1) y x
                have at_most_value c m a b (-1) x y
                have at_most_value c m b a 0 y x

lemma all_satisfied_append c m xs ys : c~Context, m~Model, xs~List Constraint, ys~List Constraint
    ensures all_satisfied c m (xs ++ ys) == (all_satisfied c m xs and all_satisfied c m ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have all_satisfied_append c m rest ys

# True literals satisfy all their constraints.
lemma all_constraints_hold c m ls cs : c~Context, m~Model, ls~List Lit, cs~List Constraint, lits_hold c m ls,
                                       all_constraints ls == Some cs
    ensures all_satisfied c m cs
    proof
        match ls
            []        -> auto
            l :: rest ->
                match (constraints l, all_constraints rest)
                    (Some here, Some more) ->
                        have constraints_hold c m l here
                        have all_constraints_hold c m rest more
                        have all_satisfied_append c m here more
                    _                      -> auto

# Constraints that all hold, multiplied by non-negative coefficients and
# added, give one that holds.
lemma combine_sound c m cs ks s : c~Context, m~Model, cs~List Constraint, ks~List Nat, s~Constraint,
                                  all_satisfied c m cs, combine cs ks == Some s
    ensures satisfied c m s
    proof
        match (cs, ks)
            (x :: xs, k :: rest) ->
                match combine xs rest
                    Some more ->
                        have combine_sound c m xs rest more
                        have scale_value c m k x.terms
                        have append_value c m (scale k x.terms) more.terms
                    None      -> auto
            _                    -> auto

# Adding `k` to `t`'s coefficient adds `k` times its value.
lemma add_to_value c m acc t k w v : c~Context, m~Model, acc~List (Term, Int), t~Term, k~Int, w~Int, v~Int,
                                     terms_value c m acc == Some w, model.eval c m t == Ok (Integer v)
    ensures terms_value c m (add_to acc t k) == Some (w + k * v)
    proof
        match acc
            []             -> auto
            (u, j) :: rest ->
                match terms_value c m rest
                    Some r -> if u == t then auto else have add_to_value c m rest t k r v
                    None   -> auto

# Collecting terms keeps the value of a sum.
lemma collect_value c m ts acc v w : c~Context, m~Model, ts~List (Term, Int), acc~List (Term, Int), v~Int, w~Int,
                                     terms_value c m ts == Some v, terms_value c m acc == Some w
    ensures terms_value c m (collect ts acc) == Some (v + w)
    proof
        match ts
            []             -> auto
            (t, k) :: rest ->
                match (model.eval c m t, terms_value c m rest)
                    (Ok (Integer x), Some r) ->
                        have add_to_value c m acc t k w x
                        have collect_value c m rest (add_to acc t k) r (w + k * x)
                    _                        -> auto

# A sum whose coefficients are all 0 is 0.
lemma zero_value c m ts v : c~Context, m~Model, ts~List (Term, Int), v~Int, all_zero ts,
                            terms_value c m ts == Some v
    ensures v == 0
    proof
        match ts
            []             -> auto
            (_, _) :: rest ->
                match terms_value c m rest
                    Some r -> have zero_value c m rest r
                    None   -> auto

lemma negate_twice ls : ls~List Lit
    ensures negate_all (negate_all ls) == ls
    proof
        match ls
            []        -> auto
            _ :: rest -> have negate_twice rest

lemma atoms_negated ls : ls~List Lit
    ensures atoms (negate_all ls) == atoms ls
    proof
        match ls
            []        -> auto
            _ :: rest -> have atoms_negated rest

# `Linear`'s clause is true where its atoms have values.
lemma linear_sound c m ls ks : c~Context, m~Model, ls~List Lit, ks~List Nat, farkas ls ks,
                               model.booleans c (atoms (negate_all ls)), valued c m (atoms (negate_all ls))
    ensures clause_holds c m (negate_all ls)
    proof
        match clause_holds c m (negate_all ls)
            True  -> auto
            False ->
                have negations_hold c m (negate_all ls)
                have negate_twice ls
                have atoms_negated ls
                match all_constraints ls
                    Some cs ->
                        have all_constraints_hold c m ls cs
                        match combine cs ks
                            Some s ->
                                have combine_sound c m cs ks s
                                match terms_value c m s.terms
                                    Some v ->
                                        have collect_value c m s.terms [] v 0
                                        have zero_value c m (collect s.terms []) (v + 0)
                                    None   -> auto
                            None   -> auto
                    None    -> auto

# `EqLe`'s clause is true where its atoms have values.
lemma eqle_sound c m a b : c~Context, m~Model, a~Term, b~Term, model.booleans c (atoms (eqle_clause a b)),
                           valued c m (atoms (eqle_clause a b))
    ensures clause_holds c m (eqle_clause a b)
    proof
        let le = App (Prim Le) [a, b]
        have model.has_value_def c m le
        have model.holds_is c m le
        have model.holds_is c m (eq a b)
        have model.eq_meaning c m a b
        match model.eval c m le
            Ok v -> have model.int_meaning c m Le a b v
            _    -> auto

# `EqGe`'s clause is true where its atoms have values.
lemma eqge_sound c m a b : c~Context, m~Model, a~Term, b~Term, model.booleans c (atoms (eqge_clause a b)),
                           valued c m (atoms (eqge_clause a b))
    ensures clause_holds c m (eqge_clause a b)
    proof
        let ge = App (Prim Ge) [a, b]
        have model.has_value_def c m ge
        have model.holds_is c m ge
        have model.holds_is c m (eq a b)
        have model.eq_meaning c m a b
        match model.eval c m ge
            Ok v -> have model.int_meaning c m Ge a b v
            _    -> auto

# `Split`'s clause is true where its atoms have values.
lemma split_sound c m a b : c~Context, m~Model, a~Term, b~Term, model.booleans c (atoms (split_clause a b)),
                            valued c m (atoms (split_clause a b))
    ensures clause_holds c m (split_clause a b)
    proof
        let lt = App (Prim Lt) [a, b]
        have model.has_value_def c m lt
        have model.holds_is c m lt
        have model.holds_is c m (App (Prim Lt) [b, a])
        have model.holds_is c m (eq a b)
        have model.eq_meaning c m a b
        match model.eval c m lt
            Ok v ->
                have model.int_meaning c m Lt a b v
                match (model.eval c m a, model.eval c m b)
                    (Ok (Integer x), Ok (Integer y)) ->
                        have model.has_value_def c m (App (Prim Lt) [b, a])
                        match model.eval c m (App (Prim Lt) [b, a])
                            Ok w -> have model.int_meaning c m Lt b a w
                            _    -> auto
            _    -> auto

# `IteThen`'s clause is true where its atoms have values.
lemma ite_then_sound c m p a b : c~Context, m~Model, p~Term, a~Term, b~Term,
                                 model.booleans c (atoms [no p, yes (eq (model.ite_of p a b) a)]),
                                 valued c m (atoms [no p, yes (eq (model.ite_of p a b) a)])
    ensures clause_holds c m [no p, yes (eq (model.ite_of p a b) a)]
    proof
        let t = model.ite_of p a b
        let sig = term.signature c
        have model.two_valued c m p
        have eq_holds c m t a
        have term.sort_of_app sig [] (Prim Eq) [t, a]
        have term.sorts_of_cons sig [] t [a]
        if model.holds c m p
            match term.sort_of (term.signature c) [] (model.ite_of p a b)
                Ok s -> have model.ite_then c m p a b s
                _    -> auto
        else
            auto

# `IteElse`'s clause is true where its atoms have values.
lemma ite_else_sound c m p a b : c~Context, m~Model, p~Term, a~Term, b~Term,
                                 model.booleans c (atoms [yes p, yes (eq (model.ite_of p a b) b)]),
                                 valued c m (atoms [yes p, yes (eq (model.ite_of p a b) b)])
    ensures clause_holds c m [yes p, yes (eq (model.ite_of p a b) b)]
    proof
        let t = model.ite_of p a b
        let sig = term.signature c
        have model.two_valued c m p
        have eq_holds c m t b
        have term.sort_of_app sig [] (Prim Eq) [t, b]
        have term.sorts_of_cons sig [] t [b]
        if model.fails c m p
            match term.sort_of (term.signature c) [] (model.ite_of p a b)
                Ok s -> have model.ite_else c m p a b s
                _    -> auto
        else
            auto

# `ModNonnegBy`'s clause is true where its atoms have values.
lemma mod_nonneg_by_sound c m x k : c~Context, m~Model, x~Term, k~Term,
                                    model.booleans c (atoms [yes (eq k (App (Num 0) [])), yes (model.mod_by_nonneg_atom x k)]),
                                    valued c m (atoms [yes (eq k (App (Num 0) [])), yes (model.mod_by_nonneg_atom x k)])
    ensures clause_holds c m [yes (eq k (App (Num 0) [])), yes (model.mod_by_nonneg_atom x k)]
    proof
        if not (model.holds c m (eq k (App (Num 0) [])))
            have model.mod_by_nonneg c m x k
        else
            auto

# `NthLeft`'s clause is true where its atoms have values: where both
# bounds hold, `model.nth_left` gives the equality.
lemma nth_left_sound c m xs x i : c~Context, m~Model, xs~List Term, x~Term, i~Term, list.head xs == Some x,
                                  model.booleans c (atoms [no (model.nth_from_atom i), no (model.nth_below_atom x i),
                                                           yes (model.nth_left_atom xs x i)]),
                                  valued c m (atoms [no (model.nth_from_atom i), no (model.nth_below_atom x i),
                                                     yes (model.nth_left_atom xs x i)])
    ensures clause_holds c m [no (model.nth_from_atom i), no (model.nth_below_atom x i), yes (model.nth_left_atom xs x i)]
    proof
        have model.two_valued c m (model.nth_from_atom i)
        have model.two_valued c m (model.nth_below_atom x i)
        if model.holds c m (model.nth_from_atom i) and model.holds c m (model.nth_below_atom x i)
            have model.nth_left c m xs x i
        else
            auto

# `ModBelowPos`'s clause is true where its atoms have values.
lemma mod_below_pos_sound c m x k : c~Context, m~Model, x~Term, k~Term,
                                    model.booleans c (atoms [yes (App (Prim Le) [k, App (Num 0) []]),
                                                             yes (model.mod_by_below_pos_atom x k)]),
                                    valued c m (atoms [yes (App (Prim Le) [k, App (Num 0) []]),
                                                       yes (model.mod_by_below_pos_atom x k)])
    ensures clause_holds c m [yes (App (Prim Le) [k, App (Num 0) []]), yes (model.mod_by_below_pos_atom x k)]
    proof
        if not (model.holds c m (App (Prim Le) [k, App (Num 0) []]))
            have model.mod_by_below_pos c m x k
        else
            auto

# `ModBelowNeg`'s clause is true where its atoms have values.
lemma mod_below_neg_sound c m x k : c~Context, m~Model, x~Term, k~Term,
                                    model.booleans c (atoms [yes (App (Prim Ge) [k, App (Num 0) []]),
                                                             yes (model.mod_by_below_neg_atom x k)]),
                                    valued c m (atoms [yes (App (Prim Ge) [k, App (Num 0) []]),
                                                       yes (model.mod_by_below_neg_atom x k)])
    ensures clause_holds c m [yes (App (Prim Ge) [k, App (Num 0) []]), yes (model.mod_by_below_neg_atom x k)]
    proof
        if not (model.holds c m (App (Prim Ge) [k, App (Num 0) []]))
            have model.mod_by_below_neg c m x k
        else
            auto

# `MulNonneg`'s clause is true where its atoms have values.
lemma mul_nonneg_sound c m x y : c~Context, m~Model, x~Term, y~Term, model.booleans c (atoms [yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, App (Num 0) []])]),
                                 valued c m (atoms [yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, App (Num 0) []])])
    ensures clause_holds c m [yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, App (Num 0) []])]
    proof
        if not (model.holds c m (App (Prim Lt) [x, App (Num 0) []])) and not (model.holds c m (App (Prim Lt) [y, App (Num 0) []]))
            have model.mul_nonneg c m x y
        else
            auto

# `MulNonpos`'s clause is true where its atoms have values.
lemma mul_nonpos_sound c m x y : c~Context, m~Model, x~Term, y~Term, model.booleans c (atoms [yes (App (Prim Gt) [x, App (Num 0) []]), yes (App (Prim Gt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, App (Num 0) []])]),
                                 valued c m (atoms [yes (App (Prim Gt) [x, App (Num 0) []]), yes (App (Prim Gt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, App (Num 0) []])])
    ensures clause_holds c m [yes (App (Prim Gt) [x, App (Num 0) []]), yes (App (Prim Gt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, App (Num 0) []])]
    proof
        if not (model.holds c m (App (Prim Gt) [x, App (Num 0) []])) and not (model.holds c m (App (Prim Gt) [y, App (Num 0) []]))
            have model.mul_nonpos c m x y
        else
            auto

# `MulMixed`'s clause is true where its atoms have values.
lemma mul_mixed_sound c m x y : c~Context, m~Model, x~Term, y~Term, model.booleans c (atoms [yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Gt) [y, App (Num 0) []]), yes (App (Prim Le) [model.mul_of x y, App (Num 0) []])]),
                                valued c m (atoms [yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Gt) [y, App (Num 0) []]), yes (App (Prim Le) [model.mul_of x y, App (Num 0) []])])
    ensures clause_holds c m [yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Gt) [y, App (Num 0) []]), yes (App (Prim Le) [model.mul_of x y, App (Num 0) []])]
    proof
        if not (model.holds c m (App (Prim Lt) [x, App (Num 0) []])) and not (model.holds c m (App (Prim Gt) [y, App (Num 0) []]))
            have model.mul_mixed c m x y
        else
            auto

# `MulMixedRev`'s clause is true where its atoms have values.
lemma mul_mixed_rev_sound c m x y : c~Context, m~Model, x~Term, y~Term, model.booleans c (atoms [yes (App (Prim Gt) [x, App (Num 0) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Le) [model.mul_of x y, App (Num 0) []])]),
                                    valued c m (atoms [yes (App (Prim Gt) [x, App (Num 0) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Le) [model.mul_of x y, App (Num 0) []])])
    ensures clause_holds c m [yes (App (Prim Gt) [x, App (Num 0) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Le) [model.mul_of x y, App (Num 0) []])]
    proof
        if not (model.holds c m (App (Prim Gt) [x, App (Num 0) []])) and not (model.holds c m (App (Prim Lt) [y, App (Num 0) []]))
            have model.mul_mixed_rev c m x y
        else
            auto

# `MulAtLeastRight`'s clause is true where its atoms have values.
lemma mul_at_least_right_sound c m x y : c~Context, m~Model, x~Term, y~Term, model.booleans c (atoms [yes (App (Prim Lt) [x, App (Num 1) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, y])]),
                                         valued c m (atoms [yes (App (Prim Lt) [x, App (Num 1) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, y])])
    ensures clause_holds c m [yes (App (Prim Lt) [x, App (Num 1) []]), yes (App (Prim Lt) [y, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, y])]
    proof
        if not (model.holds c m (App (Prim Lt) [x, App (Num 1) []])) and not (model.holds c m (App (Prim Lt) [y, App (Num 0) []]))
            have model.mul_at_least_right c m x y
        else
            auto

# `MulAtLeastLeft`'s clause is true where its atoms have values.
lemma mul_at_least_left_sound c m x y : c~Context, m~Model, x~Term, y~Term, model.booleans c (atoms [yes (App (Prim Lt) [y, App (Num 1) []]), yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, x])]),
                                        valued c m (atoms [yes (App (Prim Lt) [y, App (Num 1) []]), yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, x])])
    ensures clause_holds c m [yes (App (Prim Lt) [y, App (Num 1) []]), yes (App (Prim Lt) [x, App (Num 0) []]), yes (App (Prim Ge) [model.mul_of x y, x])]
    proof
        if not (model.holds c m (App (Prim Lt) [y, App (Num 1) []])) and not (model.holds c m (App (Prim Lt) [x, App (Num 0) []]))
            have model.mul_at_least_left c m x y
        else
            auto

# ── The statement ────────────────────────────────────────────────────────────

# Whether `v` is the value in `m` of one of `ts`.
export transparent fn value_among c m ts v -> r : c~Context, m~Model, ts~List Term, v~Value, r~Bool
    match ts
        []        -> False
        t :: rest -> model.eval c m t == Ok v or value_among c m rest v

# Whether each of `vs` is the value in `m` of one of `ts`.
export transparent fn values_among c m ts vs -> r : c~Context, m~Model, ts~List Term, vs~List Value, r~Bool
    match vs
        []        -> True
        v :: rest -> value_among c m ts v and values_among c m ts rest

# If `checks` accepts `refutation`, the goal is true in every model `m` where
#
# - `facts`: every fact of `c` is true;
# - `defined`: every term `refutation` uses has a value of its sort (a model
#   whose functions answer wherever these terms need them);
# - `axioms`, `definitions`: each axiom of `c`, and each definition's
#   equation, holds at the values of the terms `term.closed_subterms`
#   lists for the terms `refutation` uses: each of them and, recursively,
#   each application's arguments; a binder is kept whole (nothing under a
#   `let`, a `lambda` or a `forall`, and none of a `let`'s bound terms).
#   They are closed because `checks` requires the terms used to be, not
#   because `closed_subterms` picks them. So a step may use an equation at
#   a call's arguments;
# - `arrays`: the array laws but `lambda`'s hold, and the model answers, at
#   the values of the terms used (`model.arrays_ok_but_lambda`,
#   `model.arrays_total_but_lambda`).
#
# Why this isn't vacuous, an argument outside Checkers (as `smt.model`'s
# header gives it): `checks` requires every term used to be a closed `Bool`
# term of `c`, so in any SMT-LIB model of `c` each has a value, and so has
# each of its closed subterms; there every axiom and every definition's
# equation hold at every value. That model, restricted to the finitely many
# values these terms and their closed subterms have, with the answers each
# axiom's and definition's body reads when evaluated there (`holds_at`
# takes a call's value from the model, so that is one level of reads), is
# a `Model` meeting every premise. In Checkers, `cert_checks` builds such
# models for accepted refutations, one of them using `Unfold`;
# `axiom_premises_ok` shows that no axiom of `c` makes `axioms`
# unsatisfiable at no values, and `model.definitions_ok` the same for
# `definitions`. The `Unfold` and `Define` steps use `definitions`
# (`Define` at no values: a definition without parameters is its body).
# No step here uses `axioms`: it is widened with `definitions` so that the
# axiom instance step (#1414) builds on one statement change, reviewed
# once. `arrays` asks nothing today: the terms used are closed
# `Bool` terms, so no array is among their values. A step that needs an
# array law will widen `arrays` as `Unfold` widened `definitions`, and a
# step that needs `lambda`'s law adds a premise for the `lambda`s it names.
# Definitions' equations at the values of any terms hold at no values,
# which are among any terms' (`Define`'s premise).
lemma definitions_at_none c m ts : c~Context, m~Model, ts~List Term,
                                   definitions: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                 values_among c m ts vs, model.holds_at c m (model.definition_axiom n d) vs)
    ensures forall n d : n~Nat, d~Def, contains (term.defs c) (n, d) implies model.holds_at c m (model.definition_axiom n d) []
    proof
        have definitions n d []

export lemma checks_sound c goal refutation m : c~Context, goal~Term, refutation~Refutation, checks c goal refutation, m~Model,
                                                facts: model.holds_all c m (term.facts c),
                                                defined: (forall t : t~Term, contains (terms c goal refutation) t,
                                                          model.has_value c m t),
                                                axioms: (forall a vs : a~Axiom, vs~List Value, contains (term.axioms c) a,
                                                         values_among c m (term.closed_subterms (terms c goal refutation)) vs,
                                                         model.holds_at c m a vs),
                                                definitions: (forall n d vs : n~Nat, d~Def, vs~List Value,
                                                              contains (term.defs c) (n, d),
                                                              values_among c m (term.closed_subterms (terms c goal refutation)) vs,
                                                              model.holds_at c m (model.definition_axiom n d) vs),
                                                arrays: (forall s a b i j x : s~Sort, a~Nat, b~Nat, i~Value, j~Value, x~Value,
                                                         values_among c m (terms c goal refutation) [ArrayElem a, ArrayElem b, i, j, x],
                                                         model.arrays_ok_but_lambda c m s a b i j x
                                                         and model.arrays_total_but_lambda c m s a b i j x)
    ensures model.holds c m goal
    proof
        if model.holds c m goal
            auto
        else
            have defined_back c m [goal] (terms_of c goal refutation.steps)
            have used_back (terms c goal refutation) [goal] (terms_of c goal refutation.steps)
            match run c goal [] refutation.steps
                Some out ->
                    have run_sound c goal m [] refutation.steps out (terms c goal refutation)
                    match out
                        last :: _ -> auto
                        []        -> auto
                None     -> auto

# A refutation `checks` accepts has steps. That its last clause is empty
# is `checks`' definition itself (transparent, above), and `cert_checks`
# checks both at examples; this lemma states the first.
export lemma checks_has_steps c goal refutation : c~Context, goal~Term, refutation~Refutation, checks c goal refutation
    ensures refutation.steps != []
    proof
        match refutation.steps
            []     -> auto
            _ :: _ -> auto

# The goal is among the terms a refutation uses, and so is every fact a
# `Fact` step cites: `defined` covers them.
export lemma goal_used c goal refutation : c~Context, goal~Term, refutation~Refutation
    ensures contains (terms c goal refutation) goal

export lemma fact_used c goal refutation k f : c~Context, goal~Term, refutation~Refutation, k~Nat, f~Term,
                                               contains refutation.steps (Fact k),
                                               term.element k (term.facts c) == Some f
    ensures contains (terms c goal refutation) f
    proof
        have fact_in_steps c goal refutation.steps k f

lemma fact_in_steps c goal steps k f : c~Context, goal~Term, steps~List Step, k~Nat, f~Term, contains steps (Fact k),
                                       term.element k (term.facts c) == Some f
    ensures contains (terms_of c goal steps) f
    proof
        match steps
            []        -> auto
            s :: rest ->
                if s == Fact k
                    auto
                else
                    have fact_in_steps c goal rest k f
                    match step_clause c goal s
                        Some cl -> have list.contains_append (atoms cl) (terms_of c goal rest) f
                        None    -> auto

# Every axiom of `c` is well-sorted in it, so `model.holds_at` evaluates it
# rather than being false: the `axioms` premise can be met.
export lemma axiom_premises_ok c a : c~Context, a~Axiom, contains (term.axioms c) a
    ensures term.axiom_ok c a
    proof
        have term.axioms_well_sorted c
        have term.axiom_listed c (term.axioms c) a

# `not fails` for a partial model: if `checks` accepts `refutation`, the
# goal isn't false in any model `m` that a model `n` meeting
# `checks_sound`'s premises extends (`model.monotone`: `n` says what `m`
# says wherever `m` says something, names `m`'s arrays, and has `m`'s
# elements). Every definite answer of `m` is `n`'s, and in `n` the goal
# holds.
export lemma not_refuted c goal refutation m n : c~Context, goal~Term, refutation~Refutation, checks c goal refutation,
                                                 m~Model, n~Model,
                                                 facts: model.holds_all c n (term.facts c),
                                                 defined: (forall t : t~Term, contains (terms c goal refutation) t,
                                                           model.has_value c n t),
                                                 axioms: (forall a vs : a~Axiom, vs~List Value, contains (term.axioms c) a,
                                                          values_among c n (term.closed_subterms (terms c goal refutation)) vs,
                                                          model.holds_at c n a vs),
                                                 definitions: (forall d_n d vs : d_n~Nat, d~Def, vs~List Value,
                                                               contains (term.defs c) (d_n, d),
                                                               values_among c n (term.closed_subterms (terms c goal refutation)) vs,
                                                               model.holds_at c n (model.definition_axiom d_n d) vs),
                                                 arrays: (forall s a b i j x : s~Sort, a~Nat, b~Nat, i~Value, j~Value, x~Value,
                                                          values_among c n (terms c goal refutation) [ArrayElem a, ArrayElem b, i, j, x],
                                                          model.arrays_ok_but_lambda c n s a b i j x
                                                          and model.arrays_total_but_lambda c n s a b i j x),
                                                 said: (forall q v : q~model.Asked, v~Value, model.said m q == Some v,
                                                        model.said n q == Some v),
                                                 named: (forall s k : s~Sort, k~Nat, m.array_in s k, n.array_in s k),
                                                 domains: (forall u args k : u~Nat, args~List Sort, k~Nat,
                                                           model.of_sort c m (term.Unin u args) (model.Element k),
                                                           model.of_sort c n (term.Unin u args) (model.Element k))
    ensures not (model.fails c m goal)
    proof
        have checks_sound c goal refutation n
        have model.holds_is c m goal
        have model.holds_is c n goal
        have model.not_both c n goal
        if model.fails c m goal
            have model.monotone c m n goal (model.Truth False)
        else
            auto

# Every term a refutation `checks` accepts uses is a closed `Bool` term of
# `c`: the goal, and each atom of each step's clause.
lemma run_boolean c goal db steps out t : c~Context, goal~Term, db~List (List Lit), steps~List Step, out~List (List Lit),
                                          t~Term, run c goal db steps == Some out, contains (terms_of c goal steps) t
    ensures model.boolean c t
    proof
        match steps
            []        -> auto
            s :: rest ->
                match step_clause c goal s
                    Some cl ->
                        have list.contains_append (atoms cl) (terms_of c goal rest) t
                        if contains (atoms cl) t
                            have booleans_contain c (atoms cl) t
                        else
                            have run_boolean c goal (cl :: db) rest out t
                    None    -> auto

lemma booleans_contain c ts t : c~Context, ts~List Term, t~Term, model.booleans c ts, contains ts t
    ensures model.boolean c t
    proof
        match ts
            []        -> auto
            u :: rest -> if u == t then auto else have booleans_contain c rest t

export lemma used_boolean c goal refutation t : c~Context, goal~Term, refutation~Refutation, t~Term, checks c goal refutation,
                                                contains (terms c goal refutation) t
    ensures model.boolean c t
    proof
        if t == goal
            auto
        else
            match run c goal [] refutation.steps
                Some out -> have run_boolean c goal [] refutation.steps out t
                None     -> auto

# In a total model, every term a checked refutation uses has a value.
lemma all_defined c goal refutation m : c~Context, goal~Term, refutation~Refutation, checks c goal refutation, m~Model,
                                        total: (forall r : r~model.Read, model.gives c m r),
                                        arrays_total: (forall s a b i j x env senv xs body : s~Sort, a~Nat, b~Nat, i~Value,
                                                       j~Value, x~Value, env~List Value, senv~List Sort, xs~Sort, body~Term,
                                                       model.arrays_total_at c m s a b i j x env senv xs body)
    ensures forall t : t~Term, contains (terms c goal refutation) t implies model.has_value c m t
    proof
        have used_boolean c goal refutation t
        have quantifier_free_member (terms c goal refutation) t
        have model.total_has_value c m t term.Bool

# A term of a list without a `forall` in it has none.
lemma quantifier_free_member ts t : ts~List Term, t~Term, term.all_quantifier_free ts, contains ts t
    ensures term.quantifier_free t
    proof
        match ts
            []        -> auto
            u :: rest -> if u == t then auto else have quantifier_free_member rest t

# `checks_sound` with its premises at all values (S-A): every function of
# the model total (`model.gives` at every read), and the axioms, the
# definitions' equations and the array laws, with the model answering, at
# all values. It asks more of the model than `checks_sound`, so it follows
# from it: `model.total_has_value` gives every term used a value.
export lemma checks_sound_everywhere c goal refutation m : c~Context, goal~Term, refutation~Refutation,
                                                           checks c goal refutation, m~Model,
                                                           facts: model.holds_all c m (term.facts c),
                                                           total: (forall r : r~model.Read, model.gives c m r),
                                                           axioms: (forall a vs : a~Axiom, vs~List Value,
                                                                    contains (term.axioms c) a, model.holds_at c m a vs),
                                                           definitions: (forall n d vs : n~Nat, d~Def, vs~List Value,
                                                                         contains (term.defs c) (n, d),
                                                                         model.holds_at c m (model.definition_axiom n d) vs),
                                                           arrays: (forall s a b i j x env senv xs body : s~Sort, a~Nat, b~Nat,
                                                                    i~Value, j~Value, x~Value, env~List Value, senv~List Sort,
                                                                    xs~Sort, body~Term,
                                                                    model.arrays_ok_at c m s a b i j x env senv xs body
                                                                    and model.arrays_total_at c m s a b i j x env senv xs body)
    ensures model.holds c m goal
    proof
        have all_defined c goal refutation m
        have arrays_but_lambda c m
        have checks_sound c goal refutation m

# The array laws at all values give those but `lambda`'s.
lemma arrays_but_lambda c m : c~Context, m~Model,
                              arrays: (forall s a b i j x env senv xs body : s~Sort, a~Nat, b~Nat, i~Value, j~Value,
                                       x~Value, env~List Value, senv~List Sort, xs~Sort, body~Term,
                                       model.arrays_ok_at c m s a b i j x env senv xs body
                                       and model.arrays_total_at c m s a b i j x env senv xs body)
    ensures forall s a b i j x : s~Sort, a~Nat, b~Nat, i~Value, j~Value, x~Value,
                                 model.arrays_ok_but_lambda c m s a b i j x and model.arrays_total_but_lambda c m s a b i j x
    proof
        have arrays s a b i j x [] [] s (term.Var 0)
        have model.arrays_split c m s a b i j x [] [] s (term.Var 0)

# ── The `Invalid` theorem ────────────────────────────────────────────────────
# A refuted query's completed model (`model.completed`) is a model of its
# facts in which its goal is false (`invalid_sound`), and it meets
# `checks_sound`'s premises (`completed_frame`: the definitions' equations
# at all values, so at the closed subterms' that `definitions` asks).
# So no query is both refuted and refuted by a checked certificate
# (`never_both`).

# A value among `Bool` terms is a truth value.
lemma booleans_truths c m ts v : c~Context, m~Model, ts~List Term, v~Value, model.booleans c ts, value_among c m ts v
    ensures match v
        Truth _ -> True
        _       -> False
    proof
        match ts
            t :: rest ->
                if model.eval c m t == Ok v
                    have model.eval_of_sort c m t term.Bool v
                    have model.has_value_def c m t
                    have model.two_valued c m t
                    have model.holds_is c m t
                else
                    have booleans_truths c m rest v

# Terms each of which holds.
lemma holds_listed c m ts : c~Context, m~Model, ts~List Term, all: (forall t : t~Term, contains ts t, model.holds c m t)
    ensures model.holds_all c m ts
    proof
        match ts
            []        -> have model.holds_all_nil c m
            t :: rest ->
                have all t
                have model.holds_all_cons c m t rest
                have holds_listed c m rest

# Every fact holds in the completed model.
lemma facts_completed c goal m fuel_of : c~Context, goal~Term, m~Model, fuel_of~(Nat -> List Value -> Nat), model.refutes c goal m,
                                         terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                      model.values_of_sorts c (model.completed_base c m) (term.var_sorts d.params) vs,
                                                      model.unfolds_within c m n vs (fuel_of n vs))
    ensures forall t : t~Term, contains (term.facts c) t implies model.holds c (model.completed c m fuel_of) t
    proof
        have model.refutes_is c goal m t
        have model.completed_refines c m fuel_of t (Truth True)
        have model.holds_is c (model.completed c m fuel_of) t

# The `Invalid` theorem. Suppose `refutes c goal m`, and every call of a
# definition at arguments of its parameters' sorts finishes with some fuel
# (`terminates`). That is in Skolem form: `fuel_of` gives a fuel for each
# call; a lemma's variable of function type ranges over every function
# (#486 (A)), and how strong this statement is depends on that: were it to
# range over fewer, `terminates` would ask more. Then in
# `model.completed c m fuel_of` every fact holds and the goal is false.
#
# That is all this lemma states. Other lemmas say the rest of what makes
# that model an interpretation of the context: each definition's equation
# holds at every value (`model.completed_defines`); every read is answered
# (`model.completed_total`); the array laws hold at every point
# (`model.completed_arrays_ok`); and every read and build of an array but
# `lambda`'s is answered at a storable sort (`model.completed_arrays_total`).
# `refutes` allows no axioms. That such a model gives an SMT-LIB structure
# in which the facts hold and the goal is false is an argument outside
# Checkers, as `smt.model`'s header gives it: nothing in Checkers speaks of
# SMT-LIB's structures.
export lemma invalid_sound c goal m fuel_of : c~Context, goal~Term, m~Model, fuel_of~(Nat -> List Value -> Nat),
                                              model.refutes c goal m,
                                              terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                           model.values_of_sorts c (model.completed_base c m) (term.var_sorts d.params) vs,
                                                           model.unfolds_within c m n vs (fuel_of n vs))
    ensures model.holds_all c (model.completed c m fuel_of) (term.facts c)
        and model.fails c (model.completed c m fuel_of) goal
    proof
        let cm = model.completed c m fuel_of
        have model.refutes_is c goal m
        have model.completed_refines c m fuel_of goal (Truth False)
        have model.holds_is c cm goal
        have facts_completed c goal m fuel_of
        have holds_listed c cm (term.facts c)

# `completed_frame`'s first conjunct: the goal and every term of `ts` have
# values, by `model.completed_has_value`. `refutes` asks that the goal be
# buildable, and the premise asks it of each of `ts`.
lemma frame_values c goal m fuel_of ts : c~Context, goal~Term, m~Model, fuel_of~(Nat -> List Value -> Nat), ts~List Term,
                                         model.refutes c goal m,
                                         terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                      model.values_of_sorts c (model.completed_base c m) (term.var_sorts d.params) vs,
                                                      model.unfolds_within c m n vs (fuel_of n vs)),
                                         model.booleans c ts,
                                         buildable: (forall t : t~Term, contains ts t, model.buildable c m t)
    ensures forall t : t~Term, contains (goal :: ts) t implies model.has_value c (model.completed c m fuel_of) t
    proof
        have model.refutes_is c goal m
        if t == goal
            have model.completed_has_value c m fuel_of goal term.Bool
        else
            have buildable t
            have booleans_contain c ts t
            have model.completed_has_value c m fuel_of t term.Bool

# `completed_frame`'s second conjunct: `model.completed_defines` at every
# definition and value.
lemma frame_definitions c goal m fuel_of : c~Context, goal~Term, m~Model, fuel_of~(Nat -> List Value -> Nat),
                                           model.refutes c goal m,
                                           terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                        model.values_of_sorts c (model.completed_base c m) (term.var_sorts d.params) vs,
                                                        model.unfolds_within c m n vs (fuel_of n vs))
    ensures forall n d vs : n~Nat, d~Def, vs~List Value,
                            contains (term.defs c) (n, d) implies model.holds_at c (model.completed c m fuel_of) (model.definition_axiom n d) vs
    proof
        have model.completed_defines c m fuel_of goal n d vs

# `completed_frame`'s last conjunct, which asks nothing: the terms are
# `Bool` terms, so no array element is among their values
# (`booleans_truths`).
lemma frame_arrays c goal m fuel_of ts : c~Context, goal~Term, m~Model, fuel_of~(Nat -> List Value -> Nat), ts~List Term,
                                         model.refutes c goal m,
                                         model.booleans c ts
    ensures forall s a b i j x : s~Sort, a~Nat, b~Nat, i~Value, j~Value, x~Value,
                                 values_among c (model.completed c m fuel_of) (goal :: ts) [ArrayElem a, ArrayElem b, i, j, x]
                                 implies model.arrays_ok_but_lambda c (model.completed c m fuel_of) s a b i j x
                                 and model.arrays_total_but_lambda c (model.completed c m fuel_of) s a b i j x
    proof
        have model.refutes_is c goal m
        if value_among c (model.completed c m fuel_of) (goal :: ts) (ArrayElem a)
            have booleans_truths c (model.completed c m fuel_of) (goal :: ts) (ArrayElem a)
        else
            auto

# `checks_sound`'s premises but `facts` and `axioms`, in the completed
# model, at the terms `goal :: ts`, where `ts` are `Bool` terms that the
# completion can evaluate (`model.buildable`):
# - each term has a value (the completion answers every read
#   (`model.completed_total`), and arrays where `buildable` says);
# - each definition's equation holds, at every value
#   (`model.completed_defines`), so at the values among them;
# - `arrays` holds.
# `facts` is `invalid_sound`'s. `axioms` is met only because `refutes`
# allows no axioms (`model.refutes_is`). For a certificate,
# `ts = terms_of c goal refutation.steps`, so that `goal :: ts` is
# `terms c goal refutation`; `steps_booleans` gives `booleans` there.
#
# `arrays` asks nothing here. That is the frame as decided, not a gap: the
# terms are `Bool`, so the values among them are truth values, and no array
# element is among them. The laws themselves hold in the completed model
# at every point (`model.completed_arrays_ok`), and it answers at every
# storable sort (`model.completed_arrays_total`), so a step that puts a
# non-`Bool` term among `checks`' terms owes only a store at a
# non-storable sort.
export lemma completed_frame c goal m fuel_of ts : c~Context, goal~Term, m~Model, fuel_of~(Nat -> List Value -> Nat), ts~List Term,
                                                   model.refutes c goal m,
                                                   terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                                model.values_of_sorts c (model.completed_base c m) (term.var_sorts d.params) vs,
                                                                model.unfolds_within c m n vs (fuel_of n vs)),
                                                   model.booleans c ts,
                                                   buildable: (forall t : t~Term, contains ts t, model.buildable c m t)
    ensures (forall t : t~Term, contains (goal :: ts) t implies model.has_value c (model.completed c m fuel_of) t)
        and (forall n d vs : n~Nat, d~Def, vs~List Value,
             contains (term.defs c) (n, d) implies model.holds_at c (model.completed c m fuel_of) (model.definition_axiom n d) vs)
        and (forall s a b i j x : s~Sort, a~Nat, b~Nat, i~Value, j~Value, x~Value,
             values_among c (model.completed c m fuel_of) (goal :: ts) [ArrayElem a, ArrayElem b, i, j, x]
             implies model.arrays_ok_but_lambda c (model.completed c m fuel_of) s a b i j x
             and model.arrays_total_but_lambda c (model.completed c m fuel_of) s a b i j x)
    proof
        have frame_values c goal m fuel_of ts
        have frame_definitions c goal m fuel_of
        have frame_arrays c goal m fuel_of ts

# The terms a checked refutation's steps use are closed `Bool` terms.
export lemma steps_booleans c goal refutation : c~Context, goal~Term, refutation~Refutation, checks c goal refutation
    ensures model.booleans c (terms_of c goal refutation.steps)
    proof
        match run c goal [] refutation.steps
            Some out -> have run_booleans c goal [] refutation.steps out
            None     -> auto

lemma run_booleans c goal db steps out : c~Context, goal~Term, db~List (List Lit), steps~List Step, out~List (List Lit),
                                         run c goal db steps == Some out
    ensures model.booleans c (terms_of c goal steps)
    proof
        match steps
            []        -> auto
            s :: rest ->
                match step_clause c goal s
                    Some cl ->
                        have booleans_append c (atoms cl) (terms_of c goal rest)
                        have run_booleans c goal (cl :: db) rest out
                    None    -> auto

# A query is never both `Valid` and `Invalid`, under two hypotheses:
# - `terminates`, as `invalid_sound` asks it. It is the caller's word for
#   a recursive definition (`Def.terminates`); that every `define-fun`
#   meets it is not yet proved (#984).
# - `buildable`: every term of the certificate can be evaluated by the
#   completion (`model.buildable` for the refuting model: no `lambda`, and
#   every store at a storable sort). `checks` doesn't ask it. A certificate
#   with another term isn't covered: it needs arrays the normal forms don't
#   name (#858).
# What is not yet shown, to speak of `smt.solve`'s answers: that a
# certificate `solve` gives has only buildable terms when the query's are.
export lemma never_both c goal refutation m fuel_of : c~Context, goal~Term, refutation~Refutation, m~Model,
                                                      fuel_of~(Nat -> List Value -> Nat), checks c goal refutation,
                                                      model.refutes c goal m,
                                                      terminates: (forall n d vs : n~Nat, d~Def, vs~List Value, contains (term.defs c) (n, d),
                                                                   model.values_of_sorts c (model.completed_base c m) (term.var_sorts d.params) vs,
                                                                   model.unfolds_within c m n vs (fuel_of n vs)),
                                                      buildable: (forall t : t~Term, contains (terms c goal refutation) t,
                                                                  model.buildable c m t)
    ensures False
    proof
        let cm = model.completed c m fuel_of
        let ts = terms_of c goal refutation.steps
        have model.refutes_is c goal m
        have invalid_sound c goal m fuel_of
        have steps_booleans c goal refutation
        have completed_frame c goal m fuel_of ts
        have checks_sound c goal refutation cm
        have model.not_both c cm goal
