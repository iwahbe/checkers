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
# An assignment it finds is checked against equality and congruence
# (`smt.euf`, #751) and linear integer arithmetic (`smt.lia`, #798); one
# they rule out gives the clauses that rule it out (equality's axioms as
# `Refl`, `Symm`, `Trans` and `Cong` steps, arithmetic's as `Linear`,
# `EqLe`, `EqGe` and `Split`), and the search runs again with them (theory
# clauses on demand). A refutation
# it finds is the clauses it used and the clauses it learned, each learned
# one a `Resolve` step. Where an assignment survives the check it gives up
# (`Incomplete`): that is not a model of the query, so it never answers
# `Invalid`; that needs the other theories. The search is not
# proved; its answers are checked.

module solve

import std.array
import std.list
import term (Term, Context, ConstOf, Var, App, Let, Lam)
import term (Head, Fun, Con, Is, Sel, Num, Boolean, Prim, ConstArr, EmptySeq)
import cdcl (Satisfied, Unsatisfiable, Exhausted, Failed, Derived)
import model (Model)
import cert (Refutation, Step, Fact, NotGoal, Structure, Resolve, Lit, Cong, Linear, EqLe, EqGe)
import euf
import lia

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
    # to the atoms that satisfies every clause it has (the Boolean
    # structure of the facts and the goal taken as false, and the clauses
    # the theories added), and that equality, congruence and linear
    # arithmetic don't rule out. That is not a model of the query: integer
    # reasoning beyond `<`, another theory (datatypes, arrays, quantifiers)
    # or an opaque term (`ite`, a recursive function) may make it
    # impossible.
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
# conflicts in its last round (the one that found it): none when unit
# propagation alone found it. 0 where it found none. `rounds` is the round it
# ended in: 1 for the first search, one more each time equality added
# clauses; 0 if the first round's clauses weren't made.
export record Outcome c goal lim : c~ghost Context, goal~ghost Term, lim~ghost Limits
    answer~Answer c goal
    work~Nat, work <= lim.work
    learned~Nat
    rounds~Nat

# A pure function of its arguments: the same answer whatever else was solved.
export fn solve p goal lim -> r : p~Prepared c, goal~Term, lim~Limits, r~Outcome c goal lim
    let c = p.context
    let made = gather c goal lim.work
    # What making the clauses used.
    let spent = lim.work - made.left
    if not made.done
        Outcome (Unknown OutOfWork None) spent 0 0
    else
        rounds p goal lim made.inputs [] made.left 1

# The search over `inputs`, and, while what it finds is an assignment that
# the theories rule out (or arithmetic asks for a clause), again with the
# clauses added (`theories`, `step_inputs`): theory steps, which
# `cert.checks` checks like any other step. `theory` are the steps added so far. Every
# round spends work, so the rounds end.
fn rounds p goal lim inputs theory budget round -> r : p~Prepared c, goal~Term, lim~Limits, inputs~List Input,
                                                       theory~List Step,
                                                       budget~Nat, budget <= lim.work, round~Nat, r~Outcome c goal lim
    decreasing budget
    let c = p.context
    let numbered = numbered_clauses inputs budget
    if not numbered.done
        Outcome (Unknown OutOfWork None) (lim.work - numbered.left) 0 round
    else
        let found = cdcl.search_clauses numbered.atoms.count numbered.clauses numbered.left
        let work = lim.work - found.left
        let atoms = array.from_list (list.reverse numbered.atoms.terms)
        match found.ended
            Unsatisfiable derived learned ->
                let refutation = refutation_of inputs atoms derived
                if cert.checks c goal refutation
                    Outcome (Valid refutation) work learned round
                else
                    # The checker refused what the search found: the
                    # goal isn't a closed `Bool` term of `c` (never so
                    # for a query's, `smtlib.query_goal_boolean`), or
                    # the search or the equality check has a bug. Never
                    # an answer.
                    Outcome (Unknown (Unsupported "a refutation `cert.checks` rejects") None) work learned round
            Satisfied values              ->
                let vals = array.from_list values
                if not (satisfies vals numbered.clauses)
                    # The search says every clause is satisfied, and
                    # one isn't: a bug. Never an answer.
                    Outcome (Unknown (Unsupported "an assignment the search found doesn't satisfy its clauses") None) work 0 round
                else
                    let checks = theories c atoms vals found.left
                    match checks.verdict
                        Stopped why          -> Outcome (Unknown why None) (lim.work - checks.left) 0 round
                        Steps steps conflict ->
                            # Comparing each step with those before it:
                            # charged as `steps` times all the steps.
                            let cost = list.length steps * (list.length theory + list.length steps)
                            if cost + 1 > checks.left
                                Outcome (Unknown OutOfWork None) lim.work 0 round
                            else
                                let fresh = new_steps steps theory []
                                if fresh == [] and conflict
                                    # Not expected: the clauses of a conflict
                                    # rule out the assignment by unit
                                    # propagation, so a search that already
                                    # had them can't have found it. A bug if
                                    # it happens; never an answer.
                                    Outcome (Unknown (Unsupported "the theory checks found only clauses the search already had") None) (lim.work - checks.left) 0 round
                                else if fresh == []
                                    if checks.complete
                                        Outcome (Unknown Incomplete None) (lim.work - checks.left) 0 round
                                    else
                                        Outcome (Unknown (Unsupported "the equality check ran out of fuel") None) (lim.work - checks.left) 0 round
                                else
                                    match step_inputs c goal fresh
                                        Some more ->
                                            rounds p goal lim (inputs ++ more) (theory ++ fresh) (checks.left - cost - 1) (round + 1)
                                        None      ->
                                            # Not expected: the checks make
                                            # their steps from the assignment's
                                            # atoms and the e-graph's terms,
                                            # closed and of their sorts.
                                            Outcome (Unknown (Unsupported "a step a theory check made has no clause") None) (lim.work - checks.left) 0 round
            Failed what                   -> Outcome (Unknown (Unsupported ("the search erred: " ++ what)) None) work 0 round
            Exhausted                     -> Outcome (Unknown OutOfWork None) work 0 round

# Whether every clause has a literal true under `values` (atom `v`'s value
# is `values[v]`).
fn satisfies values clauses -> r : values~Array Bool, clauses~List (List Nat), r~Bool
    match clauses
        []         -> True
        cl :: rest -> list.any (\l -> l / 2 < len values and values[l / 2] == (l % 2 == 0)) cl and satisfies values rest

# The clauses `solve` searches for `goal` under `p`: over atoms numbered
# from 0, atom `v` true the literal `2 v` and false `2 v + 1` (`smt.cdcl`'s);
# none if `lim` runs out before they are made. These are the first round's
# clauses, the Boolean structure's, before equality adds any. For measuring
# the search against another SAT solver: `solve` should refute the goal
# when these can't all be satisfied, unless it runs out of work, and may
# refute it when they can (by equality). That is measured
# (`scripts/smt-propositional.py`, `scripts/smt-generate.py`), not proved.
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

# ── Equality ─────────────────────────────────────────────────────────────────
# An assignment the search found, checked against equality and congruence
# (`smt.euf`): the equalities assigned true are merged; a conflict is an
# equality assigned false whose sides are in one class, or two
# applications of one head, one true and one false, whose arguments are
# in one class each. Each conflict gives the steps that rule it out: the
# explanation's `Symm`, `Trans` and `Cong` (and, for two applications,
# `Cong` of them and the structure of the equality it gives). `=` between
# `Bool`s is a connective (`term.IffOf`), not an equality here.
#
# What isn't a conflict here, and stays `Incomplete`: two different
# numerals, constructors or other values in one class (arithmetic, below,
# rules out two numerals; datatypes are their own theory), and anything under a `let` or a
# `lambda` (a leaf of the e-graph).

enum Found
    Consistent
    Conflicts steps : steps~List Step
    # An explanation that ran out of its fuel (`euf.Explanation.complete`).
    Short
    NoWork

record Checked
    found~Found
    # Whether the e-graph's closure finished (`euf.complete`).
    complete~Bool
    left~Nat

# An equality atom's sides, if they aren't `Bool`s.
fn sides c t -> r : c~Context, t~Term, r~Option (Term, Term)
    match t
        App (Prim Eq) [x, y] ->
            match term.sort_of (term.signature c) [] x
                Ok s  -> if s == term.Bool then None else Some (x, y)
                Err _ -> None
        _                    -> None

# An application that isn't a connective or an equality: a predicate.
fn is_predicate t -> r : t~Term, r~Bool
    match t
        App (Prim _) _ -> False
        App _ _        -> term.structure t == term.Atom
        _              -> False

record Split
    equal~List (Term, Term, Term)
    unequal~List (Term, Term, Term)
    holds~List Term
    fails~List Term

# The atoms by kind, with their values: atom `v` is `atoms[v]`, its value
# `values[v]`.
fn split c atoms values v acc -> r : c~Context, atoms~Array Term, values~Array Bool, v~Nat, v <= len atoms, acc~Split,
                                     r~Split
    decreasing len atoms - v
    if v < len atoms
        let t = atoms[v]
        let b = v < len values and values[v]
        let next = match sides c t
            Some (x, y) ->
                if b
                    Split ((x, y, t) :: acc.equal) acc.unequal acc.holds acc.fails
                else
                    Split acc.equal ((x, y, t) :: acc.unequal) acc.holds acc.fails
            None        ->
                if is_predicate t
                    if b then Split acc.equal acc.unequal (t :: acc.holds) acc.fails else Split acc.equal acc.unequal acc.holds (t :: acc.fails)
                else
                    acc
        split c atoms values (v + 1) next
    else
        acc

# The equalities assigned true merged, in order.
fn merge_all g eqs -> r : g~euf.Egraph, eqs~List (Term, Term, Term), r~euf.Egraph
    match eqs
        []                -> g
        (x, y, t) :: rest ->
            let (g1, a) = euf.add g x
            let (g2, b) = euf.add g1 y
            merge_all (euf.merge g2 a b (euf.Given t)) rest

# The sides of each equality assigned false added, as numbers.
fn add_sides g eqs -> r : g~euf.Egraph, eqs~List (Term, Term, Term), r~(euf.Egraph, List (Nat, Nat))
    match eqs
        []                -> (g, [])
        (x, y, _) :: rest ->
            let (g1, a) = euf.add g x
            let (g2, b) = euf.add g1 y
            let (g3, more) = add_sides g2 rest
            (g3, (a, b) :: more)

fn add_terms g ts -> r : g~euf.Egraph, ts~List Term, r~euf.Egraph
    match ts
        []        -> g
        t :: rest ->
            let (g1, _) = euf.add g t
            add_terms g1 rest

# The assignment `values` of `atoms`, checked against equality within
# `budget`. Charged: four units per atom (looking at it, adding the terms
# it brings, at most two, and merging at most once), a unit per pair of
# applications compared, and the explanations' work (`euf.explain`: a
# unit per pair explained and per step made). Not charged: the e-graph's
# closure inside `add` and `merge`, which its own fuel bounds (`count² + 1`
# per call, `count` the terms added). Running out leaves no work
# (`NoWork`, `left` 0).
fn equality c atoms values budget -> r : c~Context, atoms~Array Term, values~Array Bool, budget~Nat, r~Checked,
                                         r.left <= budget
    if 4 * len atoms > budget
        Checked NoWork True 0
    else
        let s = split c atoms values 0 (Split [] [] [] [])
        let (g1, unequal) = add_sides (merge_all euf.empty s.equal) s.unequal
        # The predicates' terms are added for their congruences; `against`
        # adds their arguments again, and uses the e-graph that gives.
        let g = add_terms g1 (s.holds ++ s.fails)
        let left = budget - 4 * len atoms
        let a = unequal_conflicts g unequal [] left
        match a.found
            Conflicts first ->
                let b = predicate_conflicts g s.holds s.fails first a.left
                Checked b.found (euf.complete g) b.left
            _               -> Checked a.found (euf.complete g) a.left

# How an explanation within the work left ended, for `Checked`: its steps,
# or why there are none.
fn ending e -> r : e~euf.Explanation, r~Option Found
    match e.ended
        Whole  -> None
        Short  -> Some Short
        NoWork -> Some NoWork

# The steps for each equality assigned false whose sides `(a, b)` are in
# one class.
fn unequal_conflicts g ts steps budget -> r : g~euf.Egraph, ts~List (Nat, Nat), steps~List Step, budget~Nat, r~Checked,
                                              r.left <= budget
    match ts
        []             -> Checked (Conflicts steps) True budget
        (a, b) :: rest ->
            match euf.explain g a b budget
                Some e ->
                    match ending e
                        Some NoWork -> Checked NoWork True 0
                        Some other  -> Checked other True e.left
                        None        -> unequal_conflicts g rest (steps ++ e.steps) e.left
                None   -> unequal_conflicts g rest steps budget

# The steps for each pair of applications of one head, one true and one
# false, with their arguments in one class each.
fn predicate_conflicts g holds fails steps budget -> r : g~euf.Egraph, holds~List Term, fails~List Term, steps~List Step,
                                                         budget~Nat, r~Checked, r.left <= budget
    match holds
        []        -> Checked (if steps == [] then Consistent else Conflicts steps) True budget
        t :: rest ->
            let one = against g t fails steps budget
            match one.found
                Conflicts more -> predicate_conflicts g rest fails more one.left
                _              -> one

fn against g t fails steps budget -> r : g~euf.Egraph, t~Term, fails~List Term, steps~List Step, budget~Nat, r~Checked,
                                         r.left <= budget
    match fails
        []        -> Checked (Conflicts steps) True budget
        u :: rest ->
            if budget == 0
                Checked NoWork True 0
            else
                let one = congruence g t u (budget - 1)
                match one.found
                    Conflicts more -> against g t rest (steps ++ more) one.left
                    Consistent     -> against g t rest steps one.left
                    _              -> one

# If `t` and `u` apply one head to arguments in one class each: the steps
# deriving `(= t u)` and the structure of that equality between `Bool`s
# (`Conflicts`), within `budget`; `Consistent` if they don't.
fn congruence g t u budget -> r : g~euf.Egraph, t~Term, u~Term, budget~Nat, r~Checked, r.left <= budget
    match (t, u)
        (App h xs, App k ys) ->
            if h != k or list.length xs != list.length ys
                Checked Consistent True budget
            else
                let (g1, ks) = euf.add_all g xs
                let (g2, ls) = euf.add_all g1 ys
                match euf.explain_all g2 (differing ks ls) budget
                    Some e ->
                        match ending e
                            Some NoWork -> Checked NoWork True 0
                            Some other  -> Checked other True e.left
                            None        ->
                                let p = cert.eq t u
                                let more = [Cong h xs ys, Structure p 0, Structure p 1, Structure p 2, Structure p 3]
                                if list.length more > e.left
                                    Checked NoWork True 0
                                else
                                    Checked (Conflicts (e.steps ++ more)) True (e.left - list.length more)
                    None   -> Checked Consistent True budget
        _                    -> Checked Consistent True budget

# The pairs of arguments that differ.
fn differing ks ls -> r : ks~List Nat, ls~List Nat, r~List (Nat, Nat)
    match (ks, ls)
        (k :: kr, l :: lr) -> if k == l then differing kr lr else (k, l) :: differing kr lr
        _                  -> []

# The steps of `steps` that aren't in `old` or before them in `steps`.
fn new_steps steps old acc -> r : steps~List Step, old~List Step, acc~List Step, r~List Step
    match steps
        []        -> list.reverse acc
        s :: rest -> if list.contains old s or list.contains acc s then new_steps rest old acc else new_steps rest old (s :: acc)

# Each step as an input: its clause and the step; `None` if a step has no
# clause (`cert.step_clause`).
fn step_inputs c goal steps -> r : c~Context, goal~Term, steps~List Step, r~Option (List Input)
    match steps
        []        -> Some []
        s :: rest ->
            match (cert.step_clause c goal s, step_inputs c goal rest)
                (Some cl, Some more) -> Some (Input cl s :: more)
                _                    -> None

# ── The theory checks ───────────────────────────────────────────────────────
# Equality, then arithmetic, on one assignment: the steps they add (the
# clauses that rule the assignment out, and those arithmetic asks for on
# demand), whether some of them is a conflict, or why the checks stopped.

enum Theory
    # `steps` to add; `conflict` if some of them rules the assignment out.
    Steps steps conflict : steps~List Step, conflict~Bool
    Stopped why          : why~GiveUp

record Checks
    verdict~Theory
    # Whether the e-graph's closure finished (`euf.complete`).
    complete~Bool
    left~Nat

fn theories c atoms values budget -> r : c~Context, atoms~Array Term, values~Array Bool, budget~Nat, r~Checks,
                                         r.left <= budget
    let checked = equality c atoms values budget
    match checked.found
        Short  -> Checks (Stopped (Unsupported "an explanation of an equality ran out of fuel")) checked.complete checked.left
        NoWork -> Checks (Stopped OutOfWork) checked.complete 0
        _      ->
            let from_equality = match checked.found
                Conflicts steps -> steps
                _               -> []
            let a = arithmetic c atoms values checked.left
            match a.stop
                Some why -> Checks (Stopped why) checked.complete a.left
                None     ->
                    Checks (Steps (from_equality ++ a.steps) (from_equality != [] or a.conflict)) checked.complete a.left

# ── Arithmetic ───────────────────────────────────────────────────────────────
# The assignment's integer comparisons, given to `lia.refute`: a conflict it
# finds is a `Linear` step. Each integer equality the assignment has true
# gives `EqLe` and `EqGe` (the comparisons it implies), each it has false
# `Split` (trichotomy, for the search to choose a side); `theory`'s
# comparison in `rounds` adds each once. Opaque terms (`cert.sum_of`'s:
# applications, `ite`, `div`, `mod`, a product of two variables) are
# compared as terms, but for the equalities the e-graph gives (below).

record Arith
    steps~List Step
    conflict~Bool
    stop~Option GiveUp
    left~Nat

# Four units per atom (the e-graph of the equalities assigned true, built
# again as `equality` builds and charges it), then `lia.refute`'s work, and
# the explanations a conflict uses.
fn arithmetic c atoms values budget -> r : c~Context, atoms~Array Term, values~Array Bool, budget~Nat, r~Arith,
                                           r.left <= budget
    if 4 * len atoms > budget
        Arith [] False (Some OutOfWork) 0
    else
        let steps = integer_equalities c atoms values 0 []
        let lits = comparisons atoms values 0 []
        let s = split c atoms values 0 (Split [] [] [] [])
        let (g, pairs) = same_class (merge_all euf.empty s.equal) (opaque_terms lits [])
        let found = lia.refute (lits ++ pair_lits pairs) (budget - 4 * len atoms)
        match found.found
            Conflict ls ks ->
                let shared = explained g (used_pairs pairs ls) [] found.left
                match shared.stop
                    Some why -> Arith [] False (Some why) shared.left
                    None     -> Arith (steps ++ shared.steps ++ [Linear ls ks]) True None shared.left
            Feasible       -> Arith steps False None found.left
            NoWork         -> Arith [] False (Some OutOfWork) 0
            Refused        ->
                # Not expected: `lia` checks its conflicts with
                # `cert.farkas`. A bug if it happens; never an answer.
                Arith [] False (Some (Unsupported "a combination of comparisons `cert.farkas` refuses")) found.left

# ── Arithmetic: equalities from the e-graph ──────────────────────────────────
# Arithmetic compares opaque terms as terms; the e-graph may know two of
# them equal (by the equalities assigned true, and congruence). For each
# class with more than one, arithmetic is given `t <= u` and `t >= u` as
# true for the first `t` and each other `u`; a conflict that uses them
# brings the e-graph's steps deriving `(= t u)`, and `EqLe` and `EqGe`
# from it, so the next round derives them by unit propagation.

# The opaque terms of the constraints of `ls` (`cert.sum_of`'s), each once,
# in order.
fn opaque_terms ls acc -> r : ls~List Lit, acc~List Term, r~List Term
    match ls
        []        -> list.reverse acc
        l :: rest ->
            match cert.constraints l
                Some ks -> opaque_terms rest (constraint_terms ks acc)
                None    -> opaque_terms rest acc

fn constraint_terms ks acc -> r : ks~List cert.Constraint, acc~List Term, r~List Term
    match ks
        []        -> acc
        k :: rest -> constraint_terms rest (new_terms k.terms acc)

fn new_terms ts acc -> r : ts~List (Term, Int), acc~List Term, r~List Term
    match ts
        []             -> acc
        (t, _) :: rest -> new_terms rest (if list.contains acc t then acc else t :: acc)

# The terms added to `g`, and for each class that holds more than one of
# them, its first term and each other, with their numbers in `g`.
fn same_class g ts -> r : g~euf.Egraph, ts~List Term, r~(euf.Egraph, List (Term, Nat, Term, Nat))
    let (g1, ks) = euf.add_all g ts
    (g1, pairs_of g1 (zipped ts ks) [])

# Each term with its number, in order: written here until `std.list` has
# a zip (#861).
fn zipped ts ks -> r : ts~List Term, ks~List Nat, r~List (Term, Nat)
    match (ts, ks)
        (t :: tr, k :: kr) -> (t, k) :: zipped tr kr
        _                  -> []

fn pairs_of g tks firsts -> r : g~euf.Egraph, tks~List (Term, Nat), firsts~List (Term, Nat),
                                r~List (Term, Nat, Term, Nat)
    match tks
        []             -> []
        (u, l) :: rest ->
            match first_in_class g l firsts
                Some (t, k) -> (t, k, u, l) :: pairs_of g rest firsts
                None        -> pairs_of g rest ((u, l) :: firsts)

fn first_in_class g l firsts -> r : g~euf.Egraph, l~Nat, firsts~List (Term, Nat), r~Option (Term, Nat)
    match firsts
        []             -> None
        (t, k) :: rest -> if euf.equal g k l then Some (t, k) else first_in_class g l rest

fn le a b -> t : a~Term, b~Term, t~Term
    App (Prim term.Le) [a, b]

fn ge a b -> t : a~Term, b~Term, t~Term
    App (Prim term.Ge) [a, b]

fn pair_lits pairs -> r : pairs~List (Term, Nat, Term, Nat), r~List Lit
    match pairs
        []                   -> []
        (t, _, u, _) :: rest -> Lit True (le t u) :: Lit True (ge t u) :: pair_lits rest

# The pairs whose comparisons `ls` uses.
fn used_pairs pairs ls -> r : pairs~List (Term, Nat, Term, Nat), ls~List Lit, r~List (Term, Nat, Term, Nat)
    match pairs
        []                   -> []
        (t, k, u, l) :: rest ->
            if list.contains ls (Lit True (le t u)) or list.contains ls (Lit True (ge t u))
                (t, k, u, l) :: used_pairs rest ls
            else
                used_pairs rest ls

record Shared
    steps~List Step
    stop~Option GiveUp
    left~Nat

# For each pair, the e-graph's steps deriving `(= t u)`, then `EqLe` and
# `EqGe`.
fn explained g pairs steps budget -> r : g~euf.Egraph, pairs~List (Term, Nat, Term, Nat), steps~List Step, budget~Nat,
                                         r~Shared, r.left <= budget
    match pairs
        []                   -> Shared steps None budget
        (t, k, u, l) :: rest ->
            match euf.explain g k l budget
                Some e ->
                    match e.ended
                        Whole  -> explained g rest (steps ++ e.steps ++ [EqLe t u, EqGe t u]) e.left
                        Short  -> Shared [] (Some (Unsupported "an explanation of an equality ran out of fuel")) e.left
                        NoWork -> Shared [] (Some OutOfWork) 0
                None   -> Shared [] (Some (Unsupported "two terms the e-graph put in one class have no explanation")) budget

fn value_of values v -> r : values~Array Bool, v~Nat, r~Bool
    v < len values and values[v]

# The comparisons among `atoms`, with their values, in order.
fn comparisons atoms values v acc -> r : atoms~Array Term, values~Array Bool, v~Nat, v <= len atoms, acc~List Lit,
                                         r~List Lit
    decreasing len atoms - v
    if v < len atoms
        let t = atoms[v]
        let more = match cert.constraints (Lit True t)
            Some _ -> Lit (value_of values v) t :: acc
            None   -> acc
        comparisons atoms values (v + 1) more
    else
        list.reverse acc

# For each integer equality among `atoms`: `EqLe` and `EqGe` if it is true,
# `Split` if it is false.
fn integer_equalities c atoms values v acc -> r : c~Context, atoms~Array Term, values~Array Bool, v~Nat, v <= len atoms,
                                                  acc~List Step, r~List Step
    decreasing len atoms - v
    if v < len atoms
        let more = match atoms[v]
            App (Prim Eq) [a, b] ->
                if term.sort_of (term.signature c) [] a == Ok term.Int
                    if value_of values v then EqGe a b :: EqLe a b :: acc else cert.Split a b :: acc
                else
                    acc
            _                    -> acc
        integer_equalities c atoms values (v + 1) more
    else
        list.reverse acc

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
