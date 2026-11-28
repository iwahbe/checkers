# solve.ck — the solver's top level (#72, "Interface").
#
# `solve` answers whether a goal follows from a context. Its answers are
# never trusted: `Valid` carries a refutation that `cert.checks` accepted
# (so `cert.checks_sound` applies to it), `Invalid` a model that
# `model.refutes` accepted, and anything else is `Unknown`, with why.
#
# The search is conflict-driven clause learning (`smt.cdcl`, #750) over the
# facts, the goal taken as false, and the clauses the Boolean structure of
# their terms gives (`cert.structure_clause`), each atom a Boolean unknown.
# A refutation it finds is the clauses it used and the clauses it learned,
# each learned one a `Resolve` step. Where the clauses can all be satisfied
# it gives up (`Incomplete`): a satisfying assignment of the Boolean
# structure is not a model of the query, so it never answers `Invalid`;
# that needs the theories (S6e). The search is not proved; its answers are
# checked.

module solve

import std.array
import std.list
import term (Term, Context, ConstOf, Var, App, Let, Lam)
import term (Head, Fun, Con, Is, Sel, Num, Boolean, Prim, ConstArr, EmptySeq)
import cdcl (Satisfied, Unsatisfiable, Exhausted, Failed, Derived)
import model (Model)
import cert (Refutation, Step, Fact, NotGoal, Structure, Resolve, Lit)

# How much work `solve` may do, in its own units (#72, design 5): here, one
# unit per term looked at, per clause made, per literal numbered, and in the
# search per clause looked at in propagation, per literal looked at in
# conflict analysis, and per variable looked at to decide.
export record Limits
    work~Nat

# Why `solve` gave up.
export enum GiveUp
    # It used all the work it was allowed.
    OutOfWork
    # The query needs something it doesn't do, named by `what`.
    Unsupported what : what~String
    # Nothing left to try: the search found an assignment of true and false
    # to the atoms (each an unknown of its own) that satisfies every clause
    # it has, the Boolean structure of the facts and the goal taken as
    # false, and it has no theory to rule the assignment out. That is not a
    # model of the query: an atom's theory may make it impossible.
    Incomplete

# The work shared by every goal under `c`. Persistent: extending it with
# `assume` leaves it usable.
export abstract record Prepared c : c~ghost Context
    context~Context, context == c

export fn prepare c -> p : c~Context, p~Prepared c
    Prepared c

# #72's `assume` (`p` with facts added, `q~Prepared (term.with_facts c fs)`)
# waits for #488: a call in a result type can't yet use the preconditions
# before it.

# The answer about `goal` under `c`.
export enum Answer c goal : c~ghost Context, goal~ghost Term
    # `goal` follows: `refutation` refutes the facts and `not goal`.
    Valid refutation  : refutation~Refutation, cert.checks c goal refutation
    # `m` is a counterexample: the facts hold in it, and `goal` fails.
    Invalid m         : m~Model, model.refutes c goal m
    Unknown why guess : why~GiveUp, guess~Option Model

# What an answer says, without its evidence: for modules that also name
# answers of their own.
export enum Verdict
    Proved
    Refuted
    GaveUp why : why~GiveUp

export fn verdict a -> v : a~Answer c goal, v~Verdict
    match a
        Valid _       -> Proved
        Invalid _     -> Refuted
        Unknown why _ -> GaveUp why

# The answer, the work it took, and, where the search found a refutation
# (`cert.checks` accepting it or not), how many clauses it learned from
# conflicts: none when unit propagation alone found it. 0 where it found
# none.
export record Outcome c goal lim : c~ghost Context, goal~ghost Term, lim~ghost Limits
    answer~Answer c goal
    work~Nat, work <= lim.work
    learned~Nat

# A pure function of its arguments: the same answer whatever else was solved.
export fn solve p goal lim -> r : p~Prepared c, goal~Term, lim~Limits, r~Outcome c goal lim
    let c = p.context
    let made = gather c goal lim.work
    # What making the clauses used.
    let spent = lim.work - made.left
    if not made.done
        Outcome (Unknown OutOfWork None) spent 0
    else
        let numbered = numbered_clauses made.inputs made.left
        if not numbered.done
            Outcome (Unknown OutOfWork None) (lim.work - numbered.left) 0
        else
            let found = cdcl.search_clauses numbered.atoms.count numbered.clauses numbered.left
            let work = lim.work - found.left
            match found.ended
                Unsatisfiable derived learned ->
                    let refutation = refutation_of made.inputs (array.from_list (list.reverse numbered.atoms.terms)) derived
                    if cert.checks c goal refutation
                        Outcome (Valid refutation) work learned
                    else
                        # The checker refused what the search found: the
                        # goal isn't a closed `Bool` term of `c` (never so
                        # for a query's, `smtlib.query_goal_boolean`), or
                        # the search has a bug. Never an answer.
                        Outcome (Unknown (Unsupported "a refutation `cert.checks` rejects") None) work learned
                Satisfied values              ->
                    if satisfies (array.from_list values) numbered.clauses
                        Outcome (Unknown Incomplete None) work 0
                    else
                        # The search says every clause is satisfied, and
                        # one isn't: a bug. Never an answer.
                        Outcome (Unknown (Unsupported "an assignment the search found doesn't satisfy its clauses") None) work 0
                Failed what                   -> Outcome (Unknown (Unsupported ("the search erred: " ++ what)) None) work 0
                Exhausted                     -> Outcome (Unknown OutOfWork None) work 0

# Whether every clause has a literal true under `values` (atom `v`'s value
# is `values[v]`).
fn satisfies values clauses -> r : values~Array Bool, clauses~List (List Nat), r~Bool
    match clauses
        []         -> True
        cl :: rest -> list.any (\l -> l / 2 < len values and values[l / 2] == (l % 2 == 0)) cl and satisfies values rest

# The clauses `solve` searches for `goal` under `p`: over atoms numbered
# from 0, atom `v` true the literal `2 v` and false `2 v + 1` (`smt.cdcl`'s);
# none if `lim` runs out before they are made. For measuring the search
# against another SAT solver: `solve` should refute the goal exactly when
# these can't all be satisfied, unless it runs out of work. That is
# measured (`scripts/smt-propositional.py`, `scripts/smt-generate.py`), not
# proved.
export record Clauses
    atoms~Nat
    clauses~List (List Nat)

export fn clauses_of p goal lim -> r : p~Prepared c, goal~Term, lim~Limits, r~Option Clauses
    let made = gather p.context goal lim.work
    if not made.done
        None
    else
        let numbered = numbered_clauses made.inputs made.left
        if numbered.done then Some (Clauses numbered.atoms.count numbered.clauses) else None

# ── The clauses ──────────────────────────────────────────────────────────────

# A clause the search may use, and the step that adds it.
record Input
    lits~List Lit
    step~Step

# Clauses made, and the work left after making them: one unit for each
# term looked at and each clause made. `done` is false if the work ran out
# first; then `inputs` is what was made before it did.
record Made
    inputs~List Input
    left~Nat
    done~Bool

# The facts, the goal taken as false, and the clauses of the Boolean
# structure of every connective reachable from them, within `budget`.
fn gather c goal budget -> r : c~Context, goal~Term, budget~Nat, r~Made, r.left <= budget
    let facts = term.facts c
    let units = fact_units c facts 0 budget
    if not units.done
        units
    else if units.left == 0
        Made units.inputs 0 False
    else
        let g = if model.boolean c goal then [Input [Lit False goal] NotGoal] else []
        let more = expand c (goal :: facts) [] (units.left - 1)
        Made (units.inputs ++ g ++ more.inputs) more.left more.done

fn fact_units c fs k budget -> r : c~Context, fs~List Term, k~Nat, budget~Nat, r~Made, r.left <= budget
    match fs
        []        -> Made [] budget True
        f :: rest ->
            if budget == 0
                Made [] 0 False
            else
                let more = fact_units c rest (k + 1) (budget - 1)
                let here = if model.boolean c f then [Input [Lit True f] (Fact k)] else []
                Made (here ++ more.inputs) more.left more.done

# The structure clauses of each connective reachable from `todo` through
# parts, skipping those in `seen`, within `budget`.
fn expand c todo seen budget -> r : c~Context, todo~List Term, seen~List Term, budget~Nat, r~Made, r.left <= budget
    decreasing budget
    match todo
        []        -> Made [] budget True
        t :: rest ->
            if budget == 0
                Made [] 0 False
            else if list.contains seen t
                expand c rest seen (budget - 1)
            else
                let ps = cert.parts (term.structure t)
                let made = if ps != [] and model.boolean c t and model.booleans c ps
                    structure_of t 0 (list.length ps + 4)
                else if model.boolean c t and is_constant t
                    structure_of t 0 1
                else
                    []
                let cost = 1 + list.length made
                if cost > budget
                    Made [] budget False
                else
                    let more = expand c (ps ++ rest) (t :: seen) (budget - cost)
                    Made (made ++ more.inputs) more.left more.done

fn is_constant t -> r : t~Term, r~Bool
    match term.structure t
        ConstOf _ -> True
        _         -> False

# Clauses `which`, `which + 1`, … of `t`'s structure, at most `count`.
fn structure_of t which count -> r : t~Term, which~Nat, count~Nat, r~List Input
    if count == 0
        []
    else
        match cert.structure_clause t which
            Some cl -> Input cl (Structure t which) :: structure_of t (which + 1) (count - 1)
            None    -> []

# ── Atoms ────────────────────────────────────────────────────────────────────

# The atoms numbered so far, in a table by `hash`: `buckets` holds each
# atom with its number, `terms` the atoms, the last numbered first. A
# table of our own: `std` has no map yet (#31).
record Atoms
    buckets~Array (List (Term, Nat))
    terms~List Term
    count~Nat

# The clauses of the inputs, over numbered atoms (`cdcl`'s literals), and
# the work left after numbering them: one unit per literal. `done` is false
# if the work ran out first.
record Numbered
    atoms~Atoms
    clauses~List (List Nat)
    left~Nat
    done~Bool

fn numbered_clauses inputs budget -> r : inputs~List Input, budget~Nat, r~Numbered, r.left <= budget
    let size = buckets_for (lits_in inputs 0) 1
    number_all (Atoms (array.repeat size []) [] 0) inputs [] budget

fn lits_in inputs n -> r : inputs~List Input, n~Nat, r~Nat
    match inputs
        []        -> n
        i :: rest -> lits_in rest (n + list.length i.lits)

# The least power of 2 from `size` that is at least `2 n`.
fn buckets_for n size -> r : n~Nat, size~Nat, size >= 1, r~Nat
    decreasing if size >= 2 * n then 0 else 2 * n - size
    if size >= 2 * n then size else buckets_for n (2 * size)

fn number_all atoms inputs done budget -> r : atoms~Atoms, inputs~List Input, done~List (List Nat), budget~Nat,
                                              r~Numbered, r.left <= budget
    match inputs
        []        -> Numbered atoms (list.reverse done) budget True
        i :: rest ->
            let cost = list.length i.lits
            if cost > budget
                Numbered atoms [] 0 False
            else
                let (more, cl) = number_lits atoms i.lits []
                number_all more rest (cl :: done) (budget - cost)

fn number_lits atoms lits done -> r : atoms~Atoms, lits~List Lit, done~List Nat, r~(Atoms, List Nat)
    match lits
        []        -> (atoms, list.reverse done)
        l :: rest ->
            let (more, v) = atom_number atoms l.atom
            number_lits more rest ((if l.pos then cdcl.positive v else cdcl.negative v) :: done)

# The number of atom `t`, given it if it has none.
fn atom_number atoms t -> r : atoms~Atoms, t~Term, r~(Atoms, Nat)
    let n = len atoms.buckets
    if n == 0
        (atoms, 0)
    else
        let b = hash t 3 % n
        let bucket = atoms.buckets[b]
        match find bucket t
            Some v -> (atoms, v)
            None   ->
                let v = atoms.count
                let buckets = array.set atoms.buckets b ((t, v) :: bucket)
                (Atoms buckets (t :: atoms.terms) (v + 1), v)

fn find bucket t -> r : bucket~List (Term, Nat), t~Term, r~Option Nat
    match bucket
        []             -> None
        (u, v) :: rest -> if u == t then Some v else find rest t

# A hash of `t`'s shape to `depth`: equal terms have equal hashes.
fn hash t depth -> h : t~Term, depth~Nat, h~Nat
    match t
        Var i         -> mix 1 i
        App head args -> if depth == 0 then mix 2 (head_hash head) else hash_all args (depth - 1) (mix 2 (head_hash head))
        Let _ body    -> if depth == 0 then 3 else mix 3 (hash body (depth - 1))
        Lam _ _ body  -> if depth == 0 then 4 else mix 4 (hash body (depth - 1))

fn hash_all ts depth h -> r : ts~List Term, depth~Nat, h~Nat, r~Nat
    match ts
        []        -> h
        t :: rest -> hash_all rest depth (mix h (hash t depth))

fn head_hash h -> r : h~Head, r~Nat
    match h
        Fun f      -> mix 1 f
        Con d k _  -> mix (mix 2 d) k
        Is d k     -> mix (mix 3 d) k
        Sel d k j  -> mix (mix (mix 4 d) k) j
        Num n      -> mix 5 n
        Boolean b  -> if b then 6 else 7
        Prim _     -> 8
        ConstArr _ -> 9
        EmptySeq _ -> 10

fn mix h x -> r : h~Nat, x~Nat, r~Nat
    (h * 1000003 + x) % 4294967291

# ── The refutation ───────────────────────────────────────────────────────────

# The steps of the inputs and derived clauses the last derived clause (the
# empty one) needs, renumbered in order: each input its step, each derived
# clause a `Resolve` step. `atoms` are the atoms by number.
fn refutation_of inputs atoms derived -> r : inputs~List Input, atoms~Array Term, derived~List Derived, r~Refutation
    let given = list.length inputs
    let total = given + list.length derived
    let needed = match list.reverse derived
        last :: _ -> needs (list.reverse derived) (mark (array.repeat total False) last.id)
        []        -> array.repeat total False
    let numbers = renumbering needed 0 0 (array.repeat total 0)
    Refutation (given_steps inputs needed 0 ++ derived_steps derived atoms needed numbers)

fn mark needed i -> r : needed~Array Bool, i~Nat, r~Array Bool
    if i < len needed then array.set needed i True else needed

fn is_needed needed i -> r : needed~Array Bool, i~Nat, r~Bool
    i < len needed and needed[i]

fn mark_all needed hints -> r : needed~Array Bool, hints~List Nat, r~Array Bool
    match hints
        []        -> needed
        h :: rest -> mark_all (mark needed h) rest

# The clauses needed: walking the derived clauses from the last, the hints
# of each one needed. (`newest` holds them the last first.)
fn needs newest needed -> r : newest~List Derived, needed~Array Bool, r~Array Bool
    match newest
        []        -> needed
        d :: rest -> needs rest (if is_needed needed d.id then mark_all needed d.hints else needed)

# Each needed clause's number among the needed ones, from `i` on.
fn renumbering needed i next numbers -> r : needed~Array Bool, i~Nat, i <= len needed, next~Nat, numbers~Array Nat,
                                            r~Array Nat
    decreasing len needed - i
    if i < len needed
        if needed[i]
            renumbering needed (i + 1) (next + 1) (if i < len numbers then array.set numbers i next else numbers)
        else
            renumbering needed (i + 1) next numbers
    else
        numbers

fn given_steps inputs needed k -> r : inputs~List Input, needed~Array Bool, k~Nat, r~List Step
    match inputs
        []        -> []
        i :: rest -> if is_needed needed k then i.step :: given_steps rest needed (k + 1) else given_steps rest needed (k + 1)

fn derived_steps derived atoms needed numbers -> r : derived~List Derived, atoms~Array Term, needed~Array Bool,
                                                     numbers~Array Nat, r~List Step
    match derived
        []        -> []
        d :: rest ->
            let more = derived_steps rest atoms needed numbers
            if is_needed needed d.id then Resolve (lits_of atoms d.lits) (renumber numbers d.hints) :: more else more

fn lits_of atoms ls -> r : atoms~Array Term, ls~List Nat, r~List Lit
    match ls
        []        -> []
        l :: rest ->
            let v = l / 2
            if v < len atoms then Lit (l % 2 == 0) atoms[v] :: lits_of atoms rest else lits_of atoms rest

fn renumber numbers hints -> r : numbers~Array Nat, hints~List Nat, r~List Nat
    match hints
        []        -> []
        h :: rest -> (if h < len numbers then numbers[h] else 0) :: renumber numbers rest
