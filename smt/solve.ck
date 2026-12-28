# solve.ck — the solver's top level (#72, "Interface").
#
# `solve` answers whether a goal follows from a context. Its answers are
# never trusted: `Valid` carries a refutation that `cert.checks` accepted
# (so `cert.checks_sound` applies to it), `Invalid` a model that
# `model.refutes` accepted, and anything else is `Unknown`, with why.
#
# The search is conflict-driven clause learning (`smt.cdcl`, #750) over the
# facts, the goal taken as false, the equation of each function a
# `define-fun` defines without parameters (`Define`: the function is its
# body), and the clauses the Boolean structure of their terms gives
# (`cert.structure_clause`), each atom a Boolean unknown.
# An assignment it finds is checked against equality and congruence
# (`smt.euf`, #751); one equality rules out gives the clauses that rule it
# out, equality's axioms as `Refl`, `Symm`, `Trans` and `Cong` steps, and
# the search runs again with them (theory clauses on demand). The same
# e-graph gives the datatype steps it calls for (`SelCon`, `IsCon`,
# `Distinct`, `Inject`, `Shape`, #799), which go to the next round too, as
# do the length steps of the sequences the atoms measure (`LenNonneg`,
# `LenUnit`, `LenConcat`, #986), which arithmetic then uses. An
# assignment equality doesn't rule out is checked against linear integer
# arithmetic (`smt.lia`, #798): a conflict gives a `Linear` step, with the
# `EqLe`, `EqGe` and e-graph steps giving its literals that aren't atoms;
# where there is none, `Split`s of the integer equalities assigned false
# that arithmetic may refute. A refutation it finds is the clauses it used
# and the clauses it learned, each learned one a `Resolve` step. Where an
# assignment survives the checks and calls for no new step, the length
# steps at the units and concatenations of the measured sequences' classes
# are made (`in_classes`), and the division steps at each `div` and `mod`
# by a nonzero numeral (`DivMod`, `ModNonneg`, `ModBelow`), at each `mod`
# by another term (`ModNonnegBy`, `ModBelowPos`, `ModBelowNeg`), the
# product steps at each product of two terms (`MulNonneg`, `MulNonpos`,
# `MulMixed`, `MulMixedRev`, `MulAtLeastRight`, `MulAtLeastLeft`) and at
# each non-`Bool` `ite` (`IteThen`, `IteElse`, `term_steps`); where none of
# those is new either, and arithmetic found the literals consistent, the
# pairs of arguments of two applications that arithmetic makes equal are
# probed (`Split` and the two conflicts' steps, `implied`); where none is
# new either, it gives up
# (`Incomplete`): that is not a model of the query, so it never answers
# `Invalid`; that needs the other theories (S6e). The search is not
# proved; its answers are checked.

module solve

import std.collection.array
import std.collection.list
import term (Term, Context, ConstOf, NotOf, AndOf, OrOf, Var, App, Let, Lam, All, Axiom)
import term (Head, Fun, Con, Is, Sel, Num, Boolean, Prim, ConstArr, EmptySeq, Data, Select, SeqLen, SeqNth, SeqUnit, SeqConcat, Div, Mod, Neg, Ite)
import term
import cdcl (Satisfied, Unsatisfiable, Exhausted, Failed, Derived)
import cdcl
import model (Model)
import model
import cert (Refutation, Step, Symm, Fact, NotGoal, Structure, Resolve, Lit, Cong, SelCon, IsCon, Distinct, Inject, Shape)
import cert (Linear, EqLe, EqGe, Split, LenNonneg, LenUnit, LenConcat, DivMod, ModNonneg, ModBelow, ModNonnegBy, ModBelowPos, ModBelowNeg,
             MulNonneg, MulNonpos, MulMixed, MulMixedRev, MulAtLeastRight, MulAtLeastLeft,
             IteThen, IteElse, NthUnit, NthLeft, Define)
import cert
import euf
import lia

# How much work `solve` may do, in its own units (#72, design 5): one unit
# per term looked at, per clause made, per literal numbered, a new atom's
# sort (`sorting`), per atom and per bucket when the atoms' table grows
# (`number_all`), and in the
# search per clause looked at in propagation, per literal looked at in
# conflict analysis, and per variable looked at to decide; the theory
# checks charge by the size of what they walk (`term.size`) and, in
# arithmetic, by the length of its numbers (`lia.walk`, and `lia`'s rows).
# Charges are bounds up to a constant factor, not counts of machine steps.
export record Limits
    work~Nat

# Why `solve` gave up.
export enum GiveUp
    # It used all the work it was allowed.
    OutOfWork
    # The query needs something it doesn't do, named by `what`.
    Unsupported what : what~String
    # The problem holds a `forall` inside a formula (`term.All`), in the
    # goal, a fact, an axiom or a definition's body: no model gives one a
    # value (`model.value`), so `cert.checks` accepts no refutation of such
    # a problem, and the search, which would take one for an atom, knows
    # nothing of its parts.
    Quantified
    # Nothing left to try: the search found an assignment of true and false
    # to the atoms that satisfies every clause it has (the Boolean structure
    # of the facts and the goal taken as false, and the clauses the checks
    # added), that equality and congruence don't rule out, nor arithmetic,
    # and that calls for no datatype step, length step or `Split` not yet
    # added. The length steps at the units and concatenations of the
    # measured sequences' classes, the element steps at the atoms'
    # `seq.nth` terms, the division steps at each `div` and `mod` by a
    # nonzero numeral and at each `mod` by another term, the product steps,
    # and the steps at each non-`Bool` `ite`, are made only then, before
    # giving up (`in_classes`, `term_steps`): this answer comes only where
    # they are not new either. That is not a model of the query: another theory (arrays,
    # quantifiers), or what the checks leave out, may make it impossible:
    # that some tester holds, and acyclicity; sequences beyond the lengths
    # the length pass finds (the empty sequence's, `seq.nth` beyond that two
    # `Bool` ones in one class have one value and the element steps, which
    # say nothing past a concatenation's first part, `seq.extract`, equality
    # of sequences); integer reasoning beyond `<` becoming `<= -1`
    # (`2x = 1` has a rational solution); equalities arithmetic implies,
    # but for those between arguments of two applications of one head that
    # could make them congruent (`implied`); congruence through a `Bool` argument
    # by an atom's value (that `p` is true doesn't put `p` in one class
    # with `true`); an equality under a `let` or a `lambda`, which the
    # e-graph isn't given; and what is under an opaque term
    # (a `div` by a term, of which nothing is said, a `mod` by a term
    # beyond its bounds, a product of two terms beyond its bounds by its
    # factors, which say it isn't negative or isn't positive but not its
    # strict sign, and a `div`, `mod`, `*` or `ite` under a `let` or a
    # `lambda`).
    Incomplete

# The work shared by every goal under `c`. Persistent: extending it with
# `assume` leaves it usable.
export abstract record Prepared c : c~Context
    context~Context, context == c

export fn prepare c -> p : c~Context, p~Prepared c
    Prepared c

# #72's `assume` (`p` with facts added, `q~Prepared (term.with_facts c fs)`)
# waits for #488: a call in a result type can't yet use the preconditions
# before it.

# The answer about `goal` under `c`.
export enum Answer c goal : c~Context, goal~Term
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
# ended in: 1 for the first search, one more each time the checks added
# clauses; 0 if the first round's clauses weren't made.
export record Outcome c goal lim : c~Context, goal~Term, lim~Limits
    answer~Answer c goal
    work~Nat, work <= lim.work
    learned~Nat
    rounds~Nat

# A pure function of its arguments: the same answer whatever else was solved.
export fn solve p goal lim -> r : p~Prepared c, goal~Term, lim~Limits, r~Outcome c goal lim
    solve_from p goal lim (Walk True 0 None [] (atoms_for 0))

# `solve`, its length walk starting from `lengths` (`solve`'s has walked
# nothing; a check gives it one that has, to reach `Unexpected`).
fn solve_from p goal lim lengths -> r : p~Prepared c, goal~Term, lim~Limits, lengths~Walk, r~Outcome c goal lim
    let c = p.context
    let looked = quantified_defs (term.defs c) lim.work (quantified_axioms (term.axioms c) lim.work (quantified_in (goal :: term.facts c) lim.work))
    if not looked.done
        Outcome (Unknown OutOfWork None) (lim.work - looked.left) 0 0
    else if looked.found
        Outcome (Unknown Quantified None) (lim.work - looked.left) 0 0
    else
        let made = gather c goal looked.left
        # What looking for a `forall` and making the clauses used.
        let spent = lim.work - made.left
        if not made.done
            Outcome (Unknown OutOfWork None) spent 0 0
        else
            let lits = lits_in made.inputs 0
            rounds p goal lim made.inputs made.inputs (atoms_for lits) base_for [] (steps_for lits) [] lengths made.left 1 []

# Whether a walk found a `forall` inside a formula (`found`), or ran out
# of work first (`done` false), and the work left, a unit per node walked.
record Looked budget : budget~Nat
    found~Bool
    left~Nat, left <= budget
    done~Bool

fn quantified_in ts budget -> r : ts~List Term, budget~Nat, r~Looked budget
    match ts
        []        -> Looked False budget True
        t :: rest ->
            let a = quantified t budget
            if a.found or not a.done
                a
            else
                let b = quantified_in rest a.left
                Looked b.found b.left b.done

fn quantified t budget -> r : t~Term, budget~Nat, r~Looked budget
    if budget == 0
        Looked False 0 False
    else
        match t
            Var _          -> Looked False (budget - 1) True
            App _ args     ->
                let a = quantified_in args (budget - 1)
                Looked a.found a.left a.done
            Let binds body ->
                let a = quantified_binds binds (budget - 1)
                if a.found or not a.done
                    Looked a.found a.left a.done
                else
                    let b = quantified body a.left
                    Looked b.found b.left b.done
            Lam _ _ body   ->
                let a = quantified body (budget - 1)
                Looked a.found a.left a.done
            All _ _ _      -> Looked True (budget - 1) True

fn quantified_binds bs budget -> r : bs~List (term.Name, Term), budget~Nat, r~Looked budget
    match bs
        []             -> Looked False budget True
        (_, t) :: rest ->
            let a = quantified t budget
            if a.found or not a.done
                a
            else
                let b = quantified_binds rest a.left
                Looked b.found b.left b.done

# The axioms' bodies and patterns walked, after `before`, if it found none.
fn quantified_axioms xs budget before -> r : xs~List Axiom, budget~Nat, before~Looked budget, r~Looked budget
    match xs
        []        -> before
        a :: rest ->
            if before.found or not before.done
                before
            else
                let b = quantified a.body before.left
                if b.found or not b.done
                    Looked b.found b.left b.done
                else
                    let q = quantified_patterns a.patterns b.left
                    quantified_axioms rest budget (Looked q.found q.left q.done)

# The definitions' bodies walked, after `before`, if it found none: a
# definition is a fact a `Define` step can cite.
fn quantified_defs ds budget before -> r : ds~List (Nat, term.Def), budget~Nat, before~Looked budget, r~Looked budget
    match ds
        []             -> before
        (_, d) :: rest ->
            if before.found or not before.done
                before
            else
                let b = quantified d.body before.left
                quantified_defs rest budget (Looked b.found b.left b.done)

# Patterns walked as bodies are, a `lambda` in one looked into.
fn quantified_patterns ps budget -> r : ps~List (List Term), budget~Nat, r~Looked budget
    match ps
        []        -> Looked False budget True
        p :: rest ->
            let a = quantified_in p budget
            if a.found or not a.done
                a
            else
                let b = quantified_patterns rest a.left
                Looked b.found b.left b.done

# The search over `inputs`, and, while what it finds is an assignment that
# equality or arithmetic rules out, or that calls for datatype steps,
# length steps or `Split`s not yet added, again with those clauses added
# (`equality`, `datatypes`, `sequences_of`, `arithmetic`, `step_inputs`):
# theory steps, which `cert.checks` checks like any other step. `fresh`
# are the inputs added since the last round (all of them in the first),
# the last of `inputs`; the others' clauses are `done`, the last first,
# over the atoms of `table`, which keep their numbers from round to round
# (`number_all`). Clause `i` is input `i`'s (`refutation_of` relies on
# it): of the lengths, that `done` and `fresh` together are as many as
# `inputs` is stated. `known` are the steps added so far, and `shapes` the
# `Shape`s the query's terms may call for, found in the first round
# (`candidates`) and never again; `lengths` the length pass's walk so
# far, so that each atom is walked once (`sequences_of`); `prev` the codes
# of the literals the last arithmetic pass gave `lia` (`Arith`'s `codes`),
# none before the first, kept through a round without one. Where nothing
# else is new, the length steps `in_classes` makes, and again with those
# if one is new; then the equalities arithmetic implies (`probed`). Every
# round spends work, so the rounds end.
fn rounds p goal lim inputs fresh table base done known shapes lengths budget round prev -> r : p~Prepared c, goal~Term, lim~Limits,
                                                                                                inputs~List Input, fresh~List Input,
                                                                                                table~Atoms, kept c table, base~Base, extends table.terms base.terms,
                                                                                                shaped c base.terms base.sides,
                                                                                                done~List (List Nat),
                                                                                                len done + len fresh
                                                                                                == len inputs,
                                                                                                known~Steps, shapes~List Candidate,
                                                                                                lengths~Walk, budget~Nat, budget <= lim.work,
                                                                                                round~Nat, prev~List Nat, r~Outcome c goal lim
    decreasing (budget, 4)
    let c = p.context
    let numbered = number_all c table fresh done budget
    if not numbered.done
        Outcome (Unknown OutOfWork None) (lim.work - numbered.left) 0 round
    else
        # Reversed in a walk as long as the clauses, which the search
        # charges a unit each for before anything else (`start_units`).
        let clauses = list.reverse numbered.backwards
        let found = cdcl.search_clauses numbered.atoms.count clauses numbered.left
        let work = lim.work - found.left
        match found.ended
            Unsatisfiable derived learned ->
                # The atoms by number: a walk of them, once, as the query
                # ends here, no longer than the literals numbered, each
                # charged a unit.
                let atoms = array.from (list.reverse numbered.atoms.terms)
                let refutation = refutation_of inputs atoms derived
                if cert.checks c goal refutation
                    Outcome (Valid refutation) work learned round
                else
                    # The checker refused what the search found: the
                    # goal isn't a closed `Bool` term of `c` (never so
                    # for a query's, `smtlib.query_goal_boolean`), or
                    # the search or a theory check has a bug. Never an
                    # answer.
                    Outcome (Unknown (Unsupported "a refutation `cert.checks` rejects") None) work learned round
            Satisfied values              ->
                # The atoms and their sorts by number: walks as long as
                # the atoms, which `equality` charges four units each for
                # (`equality_cost`) before it reads them.
                let atoms = array.from (list.reverse numbered.atoms.terms)
                let sorts = array.from (list.reverse numbered.atoms.sorts)
                have len (list.reverse numbered.atoms.terms) == len numbered.atoms.terms
                have len (list.reverse numbered.atoms.sorts) == len numbered.atoms.sorts
                have array.len_from (list.reverse numbered.atoms.terms)
                have array.len_from (list.reverse numbered.atoms.sorts)
                let vals = array.from values
                if not (satisfies vals clauses)
                    # The search says every clause is satisfied, and
                    # one isn't: a bug. Never an answer.
                    Outcome (Unknown (Unsupported "an assignment the search found doesn't satisfy its clauses") None) work 0 round
                else
                    let cands = if round == 1 then candidates_of c atoms found.left else Cands shapes False found.left True
                    if not cands.done
                        Outcome (Unknown OutOfWork None) lim.work 0 round
                    else
                        have extends_trans numbered.atoms.terms table.terms base.terms
                        let based = based_on c base numbered.atoms.terms numbered.atoms.sorts numbered.atoms.count cands.left
                        if not based.done
                            Outcome (Unknown OutOfWork None) lim.work 0 round
                        else
                            # By number, as `atoms` (`based.base.terms` is
                            # `numbered.atoms.terms`): a walk as long as the
                            # atoms, before `equality` tests its budget, like
                            # the walks for `atoms`, `sorts` and `vals`; its
                            # four units per atom cover them.
                            let numbers = array.from (list.reverse based.base.sides)
                            have len (list.reverse based.base.sides) == len based.base.sides
                            have array.len_from (list.reverse based.base.sides)
                            let checked = equality c atoms based.base.graph numbers vals cands.list (if round == 1 then measuring lengths cands.measures else lengths) based.left
                            match checked.found
                                Consistent      ->
                                    consistent p goal lim inputs numbered.atoms based.base numbered.backwards known cands.list checked atoms sorts vals budget round prev clauses numbered.atoms.count
                                Short           ->
                                    Outcome (Unknown (Unsupported "an explanation of an equality ran out of fuel") None) (lim.work - checked.left) 0 round
                                NoWork          -> Outcome (Unknown OutOfWork None) (lim.work - checked.left) 0 round
                                Stray           ->
                                    Outcome (Unknown (Unsupported "an atom's side isn't a term of the atoms' e-graph") None) (lim.work - checked.left) 0 round
                                Unexpected what ->
                                    Outcome (Unknown (Unsupported what) None) (lim.work - checked.left) 0 round
                                Conflicts steps ->
                                    let f = fresh_of steps known [] checked.left
                                    if not f.done
                                        Outcome (Unknown OutOfWork None) lim.work 0 round
                                    else if f.steps == []
                                        # Not expected: the clauses of a conflict
                                        # rule out the assignment by unit
                                        # propagation, so a search that already
                                        # had them can't have found it. A bug if
                                        # it happens; never an answer.
                                        Outcome (Unknown (Unsupported "the equality check found only clauses the search already had") None) (lim.work - f.left) 0 round
                                    else
                                        # Taken apart, as above.
                                        match f
                                            Fresh found table left _ ->
                                                let more = fresh_of checked.instances table [] left
                                                if not more.done
                                                    Outcome (Unknown OutOfWork None) lim.work 0 round
                                                else
                                                    again p goal lim inputs numbered.atoms based.base numbered.backwards more.known cands.list checked.lengths (found ++ more.steps) more.left budget round prev
            Failed what                   -> Outcome (Unknown (Unsupported ("the search erred: " ++ what)) None) work 0 round
            Exhausted                     -> Outcome (Unknown OutOfWork None) work 0 round

# `rounds` where equality found the assignment consistent: arithmetic, and
# again with the steps it and equality's instances add that are new;
# where none is and arithmetic is complete, the length and term steps
# (`complete`). `table`, `base` and `done` are those `again` takes for the
# next round. Its own function, as `complete` is, so that each
# `left <= budget` a call needs follows from a few postconditions, not the
# whole round's.
fn consistent p goal lim inputs table base done known shapes checked atoms sorts vals budget round prev clauses count -> r : p~Prepared c, goal~Term,
                                                                                                                             lim~Limits, inputs~List Input,
                                                                                                                             table~Atoms, kept c table,
                                                                                                                             base~Base, extends table.terms base.terms,
                                                                                                                             shaped c base.terms base.sides,
                                                                                                                             done~List (List Nat),
                                                                                                                             len done
                                                                                                                             == len inputs,
                                                                                                                             known~Steps, shapes~List Candidate,
                                                                                                                             checked~Assessed, atoms~Array Term,
                                                                                                                             sorts~Array (Option term.Sort),
                                                                                                                             len sorts == len atoms,
                                                                                                                             vals~Array Bool, budget~Nat,
                                                                                                                             checked.left <= budget,
                                                                                                                             budget <= lim.work, round~Nat,
                                                                                                                             prev~List Nat, clauses~List (List Nat), count~Nat,
                                                                                                                             r~Outcome c goal lim
    decreasing (budget, 3)
    # In round 1, `arithmetic` finds the atoms of the unit clauses among
    # `clauses`; `count` is how many atoms there are (#1024).
    let a = arithmetic prev round clauses count checked.graph atoms sorts vals checked.left
    match a.stop
        Some why -> Outcome (Unknown why None) (lim.work - a.left) 0 round
        None     ->
            let f = fresh_of a.steps known [] a.left
            if not f.done
                Outcome (Unknown OutOfWork None) lim.work 0 round
            else if a.conflict and f.steps == []
                # Not expected, as for equality's conflicts (`rounds`). A
                # bug if it happens; never an answer.
                Outcome (Unknown (Unsupported "the arithmetic check found only clauses the search already had") None) (lim.work - f.left) 0 round
            else
                # Taken apart, so that the table reaches `fresh_of`
                # unshared.
                match f
                    Fresh found added left _ ->
                        let more = fresh_of checked.instances added [] left
                        if not more.done
                            Outcome (Unknown OutOfWork None) lim.work 0 round
                        else if found != [] or more.steps != []
                            again p goal lim inputs table base done more.known shapes checked.lengths (found ++ more.steps) more.left budget round a.codes
                        else if a.complete
                            complete p goal lim inputs table base done more.known shapes checked atoms a.probe more.left budget round a.codes
                        else
                            Outcome (Unknown (Unsupported "the equality check ran out of fuel") None) (lim.work - more.left) 0 round

# `consistent` where nothing else is new: the length and element steps
# `in_classes` makes and the term steps, and again with those that are
# new; else the equalities arithmetic implies (`probed`).
fn complete p goal lim inputs table base done known shapes checked atoms probe left budget round prev -> r : p~Prepared c, goal~Term, lim~Limits,
                                                                                                             inputs~List Input, table~Atoms,
                                                                                                             kept c table, base~Base,
                                                                                                             extends table.terms base.terms,
                                                                                                             shaped c base.terms base.sides,
                                                                                                             done~List (List Nat),
                                                                                                             len done == len inputs,
                                                                                                             known~Steps, shapes~List Candidate,
                                                                                                             checked~Assessed, atoms~Array Term,
                                                                                                             probe~Option Probe,
                                                                                                             left~Nat, budget~Nat, left <= budget,
                                                                                                             budget <= lim.work, round~Nat,
                                                                                                             prev~List Nat, r~Outcome c goal lim
    decreasing (budget, 2)
    let c = p.context
    let x = in_classes c checked.graph checked.lengths.measured checked.lengths.indexed.terms [] [] left
    match ended x
        Some why -> Outcome (Unknown why None) (lim.work - x.left) 0 round
        None     ->
            let d = term_steps c atoms x.left
            if not d.done
                Outcome (Unknown OutOfWork None) lim.work 0 round
            else
                let deep = fresh_of (x.steps ++ d.steps) known [] d.left
                if not deep.done
                    Outcome (Unknown OutOfWork None) lim.work 0 round
                else if deep.steps != []
                    again p goal lim inputs table base done deep.known shapes checked.lengths deep.steps deep.left budget round prev
                else
                    probed p goal lim inputs table base done deep.known shapes checked.lengths probe deep.left budget round prev

# `complete` where nothing else is new: the equalities arithmetic implies
# (`implied`, on what `arithmetic` kept where `lia` found its literals
# consistent), and again with those that are new; else the search is
# incomplete. Last, as probing costs two runs of `lia` per pair.
fn probed p goal lim inputs table base done known shapes lengths probe left budget round prev -> r : p~Prepared c, goal~Term, lim~Limits,
                                                                                                     inputs~List Input, table~Atoms,
                                                                                                     kept c table, base~Base,
                                                                                                     extends table.terms base.terms,
                                                                                                     shaped c base.terms base.sides,
                                                                                                     done~List (List Nat),
                                                                                                     len done == len inputs,
                                                                                                     known~Steps, shapes~List Candidate,
                                                                                                     lengths~Walk, probe~Option Probe,
                                                                                                     left~Nat, budget~Nat, left <= budget,
                                                                                                     budget <= lim.work, round~Nat,
                                                                                                     prev~List Nat, r~Outcome c goal lim
    decreasing (budget, 1)
    match probe
        None    -> Outcome (Unknown Incomplete None) (lim.work - left) 0 round
        Some pr ->
            let i = implied pr.graph pr.marked pr.lits pr.numbered left
            match i.stop
                Some why -> Outcome (Unknown why None) (lim.work - i.left) 0 round
                None     ->
                    let f = fresh_of i.steps known [] i.left
                    if not f.done
                        Outcome (Unknown OutOfWork None) lim.work 0 round
                    else if f.steps != []
                        again p goal lim inputs table base done f.known shapes lengths f.steps f.left budget round prev
                    else
                        Outcome (Unknown Incomplete None) (lim.work - f.left) 0 round

# The steps added so far, in a table by `step_hash`, as `Atoms` keeps the
# atoms: telling a step made again (the datatype pass makes its steps again
# each round, `in_classes` those of the classes it looks in, and
# arithmetic its `Split`s) from a new one costs the steps in its bucket,
# not all of them.
# It has at least as many buckets as steps (`fresh_of` grows it).
record Steps
    buckets~Array (List Step), len buckets >= 1
    count~Nat
    # The steps' sizes summed (`step_size`): what growing the table costs.
    weight~Nat

# A table sized for `n` steps, as `Atoms` is (`buckets_for`).
fn steps_for n -> r : n~Nat, r~Steps
    Steps (array.repeat (buckets_for n 1) []) 0 0

# A hash of a step: equal steps have equal hashes.
fn step_hash s -> h : s~Step, h~Nat
    match s
        Fact k              -> mix 1 k
        NotGoal             -> 2
        Structure t which   -> mix (mix 3 (hash t 3)) which
        Resolve cl hints    -> hash_nats hints (hash_lits cl (mix 4 (len hints)))
        Refl a              -> mix 5 (hash a 3)
        Symm a b            -> mix (mix 6 (hash a 3)) (hash b 3)
        Trans a b d         -> mix (mix (mix 7 (hash a 3)) (hash b 3)) (hash d 3)
        Cong h xs ys        -> hash_all ys 2 (hash_all xs 2 (mix 8 (head_hash h)))
        SelCon t j          -> mix (mix 9 (hash t 3)) j
        IsCon t l           -> mix (mix 10 (hash t 3)) l
        Distinct t u        -> mix (mix 11 (hash t 3)) (hash u 3)
        Inject t u j        -> mix (mix (mix 12 (hash t 3)) (hash u 3)) j
        Shape x k           -> mix (mix 13 (hash x 3)) k
        Linear ls ks        -> hash_nats ks (hash_lits ls 14)
        EqLe a b            -> mix (mix 15 (hash a 3)) (hash b 3)
        EqGe a b            -> mix (mix 16 (hash a 3)) (hash b 3)
        Split a b           -> mix (mix 17 (hash a 3)) (hash b 3)
        LenNonneg t         -> mix 18 (hash t 3)
        LenUnit x           -> mix 19 (hash x 3)
        LenConcat xs        -> hash_all xs 2 20
        DivMod x k          -> mix (mix 21 (hash x 3)) (zigzag k)
        ModNonneg x k       -> mix (mix 22 (hash x 3)) (zigzag k)
        ModBelow x k        -> mix (mix 23 (hash x 3)) (zigzag k)
        IteThen t           -> mix 24 (hash t 3)
        IteElse t           -> mix 25 (hash t 3)
        ModNonnegBy x k     -> mix (mix 26 (hash x 3)) (hash k 3)
        ModBelowPos x k     -> mix (mix 27 (hash x 3)) (hash k 3)
        ModBelowNeg x k     -> mix (mix 28 (hash x 3)) (hash k 3)
        MulNonneg x y       -> mix (mix 29 (hash x 3)) (hash y 3)
        MulNonpos x y       -> mix (mix 30 (hash x 3)) (hash y 3)
        MulMixed x y        -> mix (mix 31 (hash x 3)) (hash y 3)
        MulMixedRev x y     -> mix (mix 32 (hash x 3)) (hash y 3)
        MulAtLeastRight x y -> mix (mix 33 (hash x 3)) (hash y 3)
        MulAtLeastLeft x y  -> mix (mix 34 (hash x 3)) (hash y 3)
        NthUnit x           -> mix 35 (hash x 3)
        NthLeft xs i        -> mix (hash_all xs 2 36) (hash i 3)
        Define n            -> mix 37 n

# An integer as a natural number, each one its own: `2 k` for `k >= 0`,
# `-2 k - 1` below.
fn zigzag k -> r : k~Int, r~Nat
    if k >= 0 then 2 * k else 0 - 2 * k - 1

fn hash_lits ls h -> r : ls~List Lit, h~Nat, r~Nat
    match ls
        []        -> h
        l :: rest -> hash_lits rest (mix (mix h (if l.pos then 1 else 0)) (hash l.atom 3))

fn hash_nats ns h -> r : ns~List Nat, h~Nat, r~Nat
    match ns
        []        -> h
        n :: rest -> hash_nats rest (mix h n)

# Two `Linear` steps of the same lengths, `x <= 0` and `y <= 0` each with
# the multiplier 1, hash apart, into different buckets of a table of 64:
# the hash reads the literals, not only how many there are.
lemma step_hash_reads_literals
    ensures step_hash (Linear [Lit True (App (Prim term.Le) [App (Fun 0) [], App (Num 0) []])] [1]) % 64
            != step_hash (Linear [Lit True (App (Prim term.Le) [App (Fun 1) [], App (Num 0) []])] [1]) % 64

# The steps of `steps` that aren't in `known` or before them in `steps`, in
# order, and `known` with them added, within `budget`: for each step, its
# size (`step_size`: hashing it), a unit, and the sizes of the steps of its
# bucket (comparing it with each); and when the table grows, the sizes of
# all its steps (hashing each again).
record Fresh
    steps~List Step
    known~Steps
    left~Nat
    done~Bool

fn fresh_of steps known acc budget -> r : steps~List Step, known~Steps, acc~List Step, budget~Nat, r~Fresh,
                                          r.left <= budget
    match steps
        []        -> Fresh (list.reverse acc) known budget True
        s :: rest ->
            let z = step_size s
            if z > budget
                Fresh [] known 0 False
            else
                # Taken apart, so that `array.set` updates the buckets in
                # place: nothing else refers to them.
                match known
                    Steps bs count weight ->
                        let n = len bs
                        let b = step_hash s % n
                        let bucket = bs[b]
                        let cost = z + 1 + steps_size bucket
                        if cost > budget
                            Fresh [] (Steps bs count weight) 0 False
                        else if contains bucket s
                            fresh_of rest (Steps bs count weight) acc (budget - cost)
                        else
                            # Whether the table grows is decided before it
                            # is changed.
                            let grows = count + 1 > n
                            let growing = if grows then weight + z else 0
                            if cost + growing > budget
                                Fresh [] (Steps bs count weight) 0 False
                            else
                                let added = Steps (array.set bs b (s :: bucket)) (count + 1) (weight + z)
                                if grows
                                    fresh_of rest (grown added) (s :: acc) (budget - cost - growing)
                                else
                                    fresh_of rest added (s :: acc) (budget - cost)

# The table's steps in a table with twice the buckets: each step hashed
# again (charged by `fresh_of`, at the table's weight).
fn grown known -> r : known~Steps, r~Steps
    insert_all (flatten (list.from known.buckets)) (Steps (array.repeat (2 * len known.buckets) []) 0 known.weight)

# The multipliers' sizes: each what an operation on it costs
# (`term.number_cost`, as `term.size` of a numeral).
fn multipliers_size ks -> r : ks~List Nat, r~Nat
    match ks
        []        -> 0
        k :: rest -> term.number_cost k + multipliers_size rest

fn steps_size ss -> r : ss~List Step, r~Nat
    match ss
        []        -> 0
        s :: rest -> step_size s + steps_size rest

# A step's size: a unit, its terms' sizes and its literals' (`term.size`),
# and its numbers. What hashing it or comparing it with another costs.
fn step_size s -> r : s~Step, r~Nat
    match s
        Fact _              -> 1
        NotGoal             -> 1
        Structure t _       -> 1 + term.size t
        Resolve cl hints    -> 1 + lits_size cl + len hints
        Refl a              -> 1 + term.size a
        Symm a b            -> 1 + term.size a + term.size b
        Trans a b d         -> 1 + term.size a + term.size b + term.size d
        Cong _ xs ys        -> 1 + term.sizes xs + term.sizes ys
        Linear ls ks        -> 1 + lits_size ls + multipliers_size ks
        EqLe a b            -> 1 + term.size a + term.size b
        EqGe a b            -> 1 + term.size a + term.size b
        Split a b           -> 1 + term.size a + term.size b
        SelCon t _          -> 1 + term.size t
        IsCon t _           -> 1 + term.size t
        Distinct t u        -> 1 + term.size t + term.size u
        Inject t u _        -> 1 + term.size t + term.size u
        Shape x _           -> 1 + term.size x
        LenNonneg t         -> 1 + term.size t
        LenUnit x           -> 1 + term.size x
        LenConcat xs        -> 1 + term.sizes xs
        DivMod x k          -> 1 + term.size x + term.size (model.numeral k)
        ModNonneg x k       -> 1 + term.size x + term.size (model.numeral k)
        ModBelow x k        -> 1 + term.size x + term.size (model.numeral k)
        IteThen t           -> 1 + term.size t
        IteElse t           -> 1 + term.size t
        ModNonnegBy x k     -> 1 + term.size x + term.size k
        ModBelowPos x k     -> 1 + term.size x + term.size k
        ModBelowNeg x k     -> 1 + term.size x + term.size k
        MulNonneg x y       -> 1 + term.size x + term.size y
        MulNonpos x y       -> 1 + term.size x + term.size y
        MulMixed x y        -> 1 + term.size x + term.size y
        MulMixedRev x y     -> 1 + term.size x + term.size y
        MulAtLeastRight x y -> 1 + term.size x + term.size y
        MulAtLeastLeft x y  -> 1 + term.size x + term.size y
        NthUnit x           -> 1 + term.size x
        NthLeft xs i        -> 1 + term.sizes xs + term.size i
        Define _            -> 1

fn flatten xss -> r : xss~List (List a), r~List a
    match xss
        []         -> []
        xs :: rest -> xs ++ flatten rest

fn insert_all steps known -> r : steps~List Step, known~Steps, r~Steps
    match steps
        []        -> known
        s :: rest ->
            # Taken apart, so that `array.set` updates the buckets in place.
            match known
                Steps bs count weight ->
                    let b = step_hash s % len bs
                    let bucket = bs[b]
                    insert_all rest (Steps (array.set bs b (s :: bucket)) (count + 1) weight)

# The next round, with the steps `fresh` added, from the work `left`: a
# unit for the round, and the clauses' (`step_inputs`). `table` and `done`
# are the atoms and the clauses (the last first) of `inputs` so far, kept
# for the next round to number only the new inputs (`rounds`).
fn again p goal lim inputs table base done known shapes lengths fresh left budget round prev -> r : p~Prepared c, goal~Term, lim~Limits,
                                                                                                    inputs~List Input, table~Atoms, kept c table, base~Base, extends table.terms base.terms,
                                                                                                    shaped c base.terms base.sides,
                                                                                                    done~List (List Nat),
                                                                                                    len done == len inputs,
                                                                                                    known~Steps,
                                                                                                    shapes~List Candidate, lengths~Walk, fresh~List Step, left~Nat,
                                                                                                    budget~Nat, left <= budget, budget <= lim.work,
                                                                                                    round~Nat, prev~List Nat, r~Outcome c goal lim
    decreasing (budget, 0)
    let c = p.context
    if left == 0
        Outcome (Unknown OutOfWork None) lim.work 0 round
    else
        match step_inputs c goal fresh (left - 1)
            Some made ->
                let t = if made.done then turned lengths made.inputs made.left else Turned lengths 0 False
                if t.done
                    have list.len_append inputs made.inputs
                    rounds p goal lim (inputs ++ made.inputs) made.inputs table base done known shapes t.lengths t.left (round + 1) prev
                else
                    Outcome (Unknown OutOfWork None) lim.work 0 round
            None      ->
                # Not expected: equality, datatypes, the length and element
                # passes (`NthUnit` with its equality's structure clauses and
                # its element's), the division and `ite` steps (with their
                # conditions' structure clauses) and arithmetic make their
                # steps from the e-graph's terms and the assignment's atoms,
                # closed and of their sorts. A bug if it happens; never an answer.
                Outcome (Unknown (Unsupported "a step a theory check made has no clause") None) (lim.work - left) 0 round

# Whether every clause has a literal true under `values` (atom `v`'s value
# is `values[v]`).
fn satisfies values clauses -> r : values~Array Bool, clauses~List (List Nat), r~Bool
    match clauses
        []         -> True
        cl :: rest -> list.any (\l -> l / 2 < len values and values[l / 2] == (l % 2 == 0)) cl and satisfies values rest

# The clauses `solve` searches for `goal` under `p`: over atoms numbered
# from 0, atom `v` true the literal `2 v` and false `2 v + 1` (`smt.cdcl`'s);
# `OutOfWork` if `lim` runs out before they are made, and `Quantified` for a
# problem holding a `forall` inside a formula, for which `solve` searches
# nothing (looking for one is charged first, as in `solve`). These are the first round's
# clauses, the Boolean structure's, before equality adds any. For measuring
# the search against another SAT solver: `solve` should refute the goal
# when these can't all be satisfied, unless it runs out of work, and may
# refute it when they can (by equality). That is measured
# (`scripts/smt-propositional.py`, `scripts/smt-generate.py`), not proved.
# Numbering them finds and charges each equality atom's sort, as `solve`
# does (`atom_number`), though no theory check reads it here: within the
# same `lim`, there are none where `solve` would run out of work numbering.
export record Clauses
    atoms~Nat
    clauses~List (List Nat)

export fn clauses_of p goal lim -> r : p~Prepared c, goal~Term, lim~Limits, r~Result GiveUp Clauses
    let c = p.context
    let looked = quantified_defs (term.defs c) lim.work (quantified_axioms (term.axioms c) lim.work (quantified_in (goal :: term.facts c) lim.work))
    if not looked.done
        Err OutOfWork
    else if looked.found
        Err Quantified
    else
        let made = gather c goal looked.left
        if not made.done
            Err OutOfWork
        else
            let numbered = numbered_clauses c made.inputs made.left
            if numbered.done then Ok (Clauses numbered.atoms.count (list.reverse numbered.backwards)) else Err OutOfWork

# ── The clauses ──────────────────────────────────────────────────────────────

# A clause the search may use, and the step that adds it.
record Input
    lits~List Lit
    step~Step

# Clauses made, and the work left after making them. `done` is false if
# the work ran out first; then `inputs` is what was made before it did.
record Made
    inputs~List Input
    left~Nat
    done~Bool

# The facts, the goal taken as false, the equations of the constants
# (`constants`), and the clauses of the Boolean structure of every
# connective reachable from them, within `budget`: `expanded`'s walk of the
# goal and the facts, which finds their sorts, then a unit for the goal
# and one per fact (`fact_units`' walk), those whose sort is `Bool` taken
# as units; then the constants' (`defined_units`).
fn gather c goal budget -> r : c~Context, goal~Term, budget~Nat, r~Made, r.left <= budget
    let facts = term.facts c
    let sig = term.signature c
    let e = expanded c (goal :: facts) budget
    if not e.made.done
        e.made
    else if e.made.left == 0
        Made [] 0 False
    else
        let s :: ss = e.sorts
        let g = if is_bool s then [Input [Lit False goal] NotGoal] else []
        let units = fact_units sig facts ss 0 (g ++ e.made.inputs) (e.made.left - 1)
        if units.done then defined_units c units else units

# The functions a `define-fun` without parameters defines, as `ckc` names
# a `let`'s value, each with its equation `(= f body)`: `cert.Define`'s
# clause (`model.constant_body`).
fn constants ds -> r : ds~List (Nat, term.Def), r~List (Nat, Term)
    match ds
        []             -> []
        (n, d) :: rest ->
            let more = constants rest
            match d.kind
                Plain     -> if d.params == [] then (n, cert.eq (App (Fun n) []) d.body) :: more else more
                Recursive -> more

# `made`'s clauses, then a unit for each constant's equation (`constants`,
# a `Define` step each) and the clauses of its Boolean structure
# (`expand`), so that the search sees into a `Bool` constant's body as it
# does into a fact. Charged: a unit per definition looked at and per
# equation, and `expand`'s.
fn defined_units c made -> r : c~Context, made~Made, r~Made, r.left <= made.left
    let ds = term.defs c
    let consts = constants ds
    let cost = len ds + len consts
    if cost > made.left
        Made [] 0 False
    else
        let d = expand c (list.map (\(_, t) -> t) consts) (made.left - cost)
        let units = list.map (\(n, t) -> Input [Lit True t] (Define n)) consts
        Made (made.inputs ++ units ++ d.inputs) d.left d.done

# A unit clause for each fact whose sort (`sorts`, in order) is `Bool`,
# the `k`-th fact first, in front of `tail`: a unit per fact.
fn fact_units sig fs sorts k tail budget -> r : sig~term.Sig, fs~List Term, sorts~List (Result term.Problem term.Sort),
                                                sorts == list.map (sort_at sig) fs, k~Nat, tail~List Input, budget~Nat, r~Made,
                                                r.left <= budget
    match fs
        []        -> Made tail budget True
        f :: rest ->
            if budget == 0
                Made [] 0 False
            else
                let s :: more = sorts
                let after = fact_units sig rest more (k + 1) tail (budget - 1)
                if is_bool s then Made (Input [Lit True f] (Fact k) :: after.inputs) after.left after.done else after

# The structure clauses of each connective reachable from `roots` through
# parts, within `budget`: those of a connective that is a `Bool` and whose
# parts are all `Bool`s, and those of `true` and `false`, in preorder (a
# connective's before its parts', the roots in order). A connective
# reached twice gives its clauses twice: each root is walked as a tree,
# each node once for each place it has in it. Charged: `walked`'s, and
# `emitted`'s.
fn expand c roots budget -> r : c~Context, roots~List Term, budget~Nat, r~Made, r.left <= budget
    (expanded c roots budget).made

# `expand`'s clauses, and the roots' sorts, in order, as `term.sort_of`
# gives them.
record Expanded
    sorts~List (Result term.Problem term.Sort)
    made~Made

fn expanded c roots budget -> r : c~Context, roots~List Term, budget~Nat, r~Expanded, r.made.left <= budget,
                                  not r.made.done or r.sorts == list.map (sort_at (term.signature c)) roots
    let sig = term.signature c
    let w = walked_all sig roots [] budget
    if not w.done
        Expanded [] (Made [] w.left False)
    else
        let made = emitted w.entries w.left
        if made.done then Expanded w.sorts made else Expanded [] made

# A term's sort, `term.sort_of`'s, with no variable bound.
fn sort_at sig t -> r : sig~term.Sig, t~Term, r~Result term.Problem term.Sort
    term.sort_of sig [] t

fn is_bool s -> r : s~Result term.Problem term.Sort, r~Bool
    s == Ok term.Bool

# What `walked` found of a connective, or a constant: its term; whether
# it is a `Bool` (`bool`) and its parts are all `Bool`s (`parts_bool`; a
# constant's always are, as it has none), which `emitted` requires of it;
# how many of its clauses `structure_of` is asked for (`count`); and
# `work`, a bound on making them (`clause_work`).
record Entry
    term~Term
    bool~Bool
    parts_bool~Bool
    count~Nat
    work~Nat

# The clauses of `entries`, in order: an entry that gives none, a unit;
# one that does, its `work`, charged before they are made.
fn emitted entries budget -> r : entries~List Entry, budget~Nat, r~Made, r.left <= budget
    match entries
        []        -> Made [] budget True
        e :: rest ->
            let gives = e.bool and e.parts_bool
            let cost = if gives then e.work else 1
            if cost > budget
                Made [] budget False
            else
                let made = if gives then structure_of e.term 0 e.count else []
                let more = emitted rest (budget - cost)
                Made (made ++ more.inputs) more.left more.done

# A bound on the work of making the clauses of `s`, `t`'s structure, `n`
# parts, `t` under `lets` nested `let`s: `cert.structure_clause` asked
# `calls` times (`structure_of` stops at the first `None`), a unit each
# (and its clause put in front of the others'); each time it finds
# `term.structure t` again, `lets * (n + 1)` under `let`s (`term.under`
# maps the parts at each); and for an `and` or an `or`, the parts listed
# in clause 0 (`n`), and the parts dropped to reach part `i` in clause
# `1 + i` (`i`) and by the last call, which finds none (`n`):
# `n (n + 1) / 2` in all.
fn clause_work s n lets -> r : s~term.Connective, n~Nat, lets~Nat, r~Nat
    let calls = match s
        ConstOf _ -> 1
        NotOf _   -> 3
        AndOf _   -> n + 2
        OrOf _    -> n + 2
        _         -> 5
    let wide = match s
        AndOf _ -> n + n * (n + 1) / 2
        OrOf _  -> n + n * (n + 1) / 2
        _       -> 0
    calls + calls * lets * (n + 1) + wide

# How many `let`s `t` is under: `Let binds (Let binds' … body)`.
fn let_depth t -> r : t~Term, r~Nat
    match t
        Let _ body -> 1 + let_depth body
        _          -> 0

# One term's walk (`walked`): its sort, as `term.sort_of` gives it, and
# the entries before, this term's and its parts' put in front.
record Shaped
    sort~Result term.Problem term.Sort
    entries~List Entry
    left~Nat
    done~Bool

# The walk of `t` through its connectives, `entries` those found before:
# each connective's sort found from its parts' (`term.apply_sort`, as
# `term.sort_of` finds it), and each atom's by `term.sorted`, once each.
# Its entry and its parts' are put in front of `entries` in preorder: its
# parts are walked last to first (`walked_all`), and it is put in front
# of theirs. Charged:
# - `term.structure t`: a unit (a connective's charged before its parts
#   are walked), and under `lets` nested `let`s,
#   `lets * (n + 1)` (`term.under` maps the `n` parts at each) and `lets`
#   to count them (`let_depth`), these walks done before the budget is
#   tested, as `term.sorted`'s are;
# - an atom: `term.sorted`'s cost, its walk done before the test;
# - a connective: `walked_all`'s (a unit per part), two per part
#   (`firsts` and `list.all` over the parts' sorts), and its sort from
#   theirs, `term.apply_cost`; or, under a `let` (its parts are
#   `Let binds part`, not subterms), `term.sorted`'s cost, its walk done
#   before the test.
# The sort is `term.sort_of`'s, and each entry says whether
# `term.sort_of` gives its term and each of its parts `Bool` (`exact`).
fn walked sig t entries budget -> r : sig~term.Sig, t~Term, entries~List Entry, exact sig entries, budget~Nat, r~Shaped,
                                      r.left <= budget, not r.done or r.sort == sort_at sig t,
                                      not r.done or exact sig r.entries
    decreasing (budget, 0)
    let s = term.structure t
    let ps = cert.parts s
    let lets = let_depth t
    if ps == []
        let here = 1 + 2 * lets
        match s
            ConstOf _ ->
                have constant_sort sig t
                if here > budget
                    Shaped (Ok term.Bool) [] budget False
                else
                    Shaped (Ok term.Bool) (Entry t True True 1 (clause_work s 0 lets) :: entries) (budget - here) True
            _         ->
                let one = term.sorted sig [] t
                if here + one.cost > budget then Shaped one.sort [] budget False else Shaped one.sort entries (budget - here - one.cost) True
    else if budget == 0
        Shaped (Ok term.Bool) [] 0 False
    else
        let parts = walked_all sig ps entries (budget - 1)
        let n = parts.count
        let here = lets * (n + 1) + lets + 2 * n
        if not parts.done or here > parts.left
            Shaped (Ok term.Bool) [] parts.left False
        else
            let bools = list.all is_bool parts.sorts
            let mine = sort_from sig t parts.sorts
            have sort_from_exact sig t
            if mine.cost > parts.left - here
                Shaped mine.sort [] parts.left False
            else
                let e = Entry t (is_bool mine.sort) bools (n + 4) (clause_work s n lets)
                have exact_cons sig e parts.entries
                Shaped mine.sort (e :: parts.entries) (parts.left - here - mine.cost) True

# Whether each entry of `es` says exactly whether `term.sort_of` gives
# its term `Bool`, and each of its parts.
fn exact sig es -> r : sig~term.Sig, es~List Entry, r~Bool
    match es
        []        -> True
        e :: rest ->
            e.bool == is_bool (sort_at sig e.term)
                and e.parts_bool == list.all is_bool (list.map (sort_at sig) (cert.parts (term.structure e.term)))
                and exact sig rest

# An entry that says exactly whether its term and its parts are `Bool`s,
# before entries that do.
lemma exact_cons sig e es : sig~term.Sig, e~Entry, es~List Entry, exact sig es,
                            e.bool == is_bool (sort_at sig e.term),
                            e.parts_bool == list.all is_bool (list.map (sort_at sig) (cert.parts (term.structure e.term)))
    ensures exact sig (e :: es)

# `true` and `false` are `Bool`s.
lemma constant_sort sig t : sig~term.Sig, t~Term
    ensures not (term.structure t == ConstOf True or term.structure t == ConstOf False) or sort_at sig t == Ok term.Bool
    proof
        match t
            App h args ->
                have term.sort_of_app sig [] h args
                have term.sorts_of_nil sig []
                match h
                    Boolean b -> have term.apply_boolean sig b []
                    _         -> auto
            _          -> auto

# The sort of the connective `t` from its parts' sorts `found`, as
# `term.sort_of` finds it, with what that cost.
fn sort_from sig t found -> r : sig~term.Sig, t~Term, found~List (Result term.Problem term.Sort), r~term.Sorted
    match t
        App h _ ->
            match firsts found
                Ok ss -> term.Sorted (term.apply_sort sig h ss) (term.apply_cost sig h ss)
                Err e -> term.Sorted (Err e) 0
        _       -> term.sorted sig [] t

# The first `Err` of `rs`, or each one's sort.
fn firsts rs -> r : rs~List (Result term.Problem term.Sort), r~Result term.Problem (List term.Sort)
    match rs
        []           -> Ok []
        Ok s :: rest ->
            match firsts rest
                Ok ss -> Ok (s :: ss)
                Err e -> Err e
        Err e :: _   -> Err e

lemma firsts_each sig ts : sig~term.Sig, ts~List Term
    ensures firsts (list.map (sort_at sig) ts) == term.sorts_of sig [] ts
    proof
        match ts
            []        -> have term.sorts_of_nil sig []
            t :: rest ->
                have firsts_each sig rest
                have term.sorts_of_cons sig [] t rest

# A connective's sort from its parts' is `term.sort_of`'s.
lemma sort_from_exact sig t : sig~term.Sig, t~Term
    ensures cert.parts (term.structure t) == []
            or (sort_from sig t (list.map (sort_at sig) (cert.parts (term.structure t)))).sort == sort_at sig t
    proof
        match t
            App h args ->
                have parts_app h args
                have firsts_each sig args
                have term.sort_of_app sig [] h args
            _          -> auto

# An application's parts, where it is a connective, are its arguments.
lemma parts_app h args : h~term.Head, args~List Term
    ensures cert.parts (term.structure (App h args)) == [] or cert.parts (term.structure (App h args)) == args
    proof
        auto

# All of `ts`' walks (`walked`), the last first: their sorts, in order,
# and their entries in front of `entries` (the first's in front), a unit
# per term.
record ShapedAll
    sorts~List (Result term.Problem term.Sort)
    entries~List Entry
    count~Nat
    left~Nat
    done~Bool

fn walked_all sig ts entries budget -> r : sig~term.Sig, ts~List Term, entries~List Entry, exact sig entries, budget~Nat,
                                           r~ShapedAll, r.left <= budget,
                                           not r.done or r.sorts == list.map (sort_at sig) ts,
                                           not r.done or r.count == len ts, not r.done or exact sig r.entries
    decreasing (budget, len ts + 1)
    match ts
        []        -> ShapedAll [] entries 0 budget True
        t :: rest ->
            if budget == 0
                ShapedAll [] [] 0 0 False
            else
                let more = walked_all sig rest entries (budget - 1)
                if not more.done
                    ShapedAll [] [] 0 more.left False
                else
                    let w = walked sig t more.entries more.left
                    if not w.done then ShapedAll [] [] 0 w.left False else ShapedAll (w.sort :: more.sorts) w.entries (more.count + 1) w.left True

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
# atom with its number, `terms` the atoms, the last numbered first, so
# atom `v` is the one `count - 1 - v` places in, and `sorts` the sort of
# each equality's left side, in the same order (`sort_of_sides`), found
# once, when it is numbered. A table of our own: `std` has no map yet
# (#31). Not stated: that each `(t, v)` of `buckets` is atom `v` of
# `terms`, which `array.set` can't carry over yet (#1000); `check`s below
# show it.
record Atoms
    buckets~Array (List (Term, Nat)), len buckets >= 1
    terms~List Term
    count~Nat, count == len terms
    sorts~List (Option term.Sort), len sorts == count

# A table for the atoms of `n` literals: one with no atom, whose buckets
# are at least twice as many.
fn atoms_for n -> r : n~Nat, r~Atoms
    Atoms (array.repeat (buckets_for n 1) []) [] 0 []

# Whether `new` is `old` with none or more atoms numbered after its own:
# `new`'s terms, the last numbered first, end with `old`'s. The atoms of
# `old` keep their numbers in `new`.
fn extends new old -> r : new~List Term, old~List Term, r~Bool
    if new == old
        True
    else
        match new
            []        -> False
            _ :: rest -> extends rest old

lemma extends_trans a b c : a~List Term, b~List Term, c~List Term, extends a b, extends b c
    ensures extends a c
    proof
        if a == b
            auto
        else
            match a
                []        -> auto
                _ :: rest -> have extends_trans rest b c

# Whether each of `atoms`' sorts is its atom's under `c`
# (`sort_of_sides`): `sorts[i]` is `terms[i]`'s.
fn kept c atoms -> r : c~Context, atoms~Atoms, r~Bool
    sorted_as c atoms.terms atoms.sorts

fn sorted_as c ts ss -> r : c~Context, ts~List Term, ss~List (Option term.Sort), r~Bool
    match (ts, ss)
        ([], [])           -> True
        (t :: tr, s :: sr) -> s == sort_of_sides c t and sorted_as c tr sr
        _                  -> False

# The clauses of the inputs, over numbered atoms (`cdcl`'s literals), the
# last first (`backwards`), and the work left after numbering them: one
# unit per literal, a new atom's sort (`atom_number`), and the table's
# growth (`number_all`). `done` is false if the work ran out first.
record Numbered
    atoms~Atoms
    backwards~List (List Nat)
    left~Nat
    done~Bool

fn numbered_clauses c inputs budget -> r : c~Context, inputs~List Input, budget~Nat, r~Numbered, r.left <= budget
    number_all c (atoms_for (lits_in inputs 0)) inputs [] budget

fn lits_in inputs n -> r : inputs~List Input, n~Nat, r~Nat
    match inputs
        []        -> n
        i :: rest -> lits_in rest (n + len i.lits)

# The least power of 2 from `size` that is at least `2 n`.
fn buckets_for n size -> r : n~Nat, size~Nat, size >= 1, r~Nat, r >= 1
    decreasing if size >= 2 * n then 0 else 2 * n - size
    if size >= 2 * n then size else buckets_for n (2 * size)

# The clauses of `inputs` numbered after those of `atoms` and `done` (the
# clauses so far, the last first), within `budget`: a unit per literal and
# a new atom's sort (`atom_number`), and where the table would hold more
# atoms than it has buckets, it grows first (`rehash`: a unit per atom and
# per bucket). The atoms numbered before keep their numbers (`extends`).
fn number_all c atoms inputs done budget -> r : c~Context, atoms~Atoms, inputs~List Input, done~List (List Nat),
                                                budget~Nat, r~Numbered, r.left <= budget, extends r.atoms.terms atoms.terms,
                                                not (kept c atoms) or kept c r.atoms,
                                                not r.done or len r.backwards == len done + len inputs
    match inputs
        []        -> Numbered atoms done budget True
        i :: rest ->
            let k = len i.lits
            # `k` counts the literals, not the new atoms among them: the
            # table may grow sooner than it needs to, never later.
            let grows = atoms.count + k > len atoms.buckets
            let size = if grows then buckets_for (atoms.count + k) (len atoms.buckets) else len atoms.buckets
            let cost = k + (if grows then atoms.count + size else 0)
            if cost > budget
                Numbered atoms [] 0 False
            else
                let room = if grows then rehash atoms size else atoms
                let more = number_lits c room i.lits [] (budget - cost)
                if not more.done
                    Numbered atoms [] 0 False
                else
                    let all = number_all c more.atoms rest (more.lits :: done) more.left
                    have extends_trans all.atoms.terms more.atoms.terms atoms.terms
                    all

# `atoms` in a table of `size` buckets: each atom hashed again, with its
# number.
fn rehash atoms size -> r : atoms~Atoms, size~Nat, size >= 1, r~Atoms, r.terms == atoms.terms,
                            r.sorts == atoms.sorts
    Atoms (rehashed (flatten (list.from atoms.buckets)) (array.repeat size [])) atoms.terms atoms.count atoms.sorts

fn rehashed pairs bs -> r : pairs~List (Term, Nat), bs~Array (List (Term, Nat)), len bs >= 1,
                            r~Array (List (Term, Nat)), len r == len bs
    match pairs
        []             -> bs
        (t, v) :: rest ->
            let b = hash t 3 % len bs
            rehashed rest (array.set bs b ((t, v) :: bs[b]))

# Literals numbered: the table after, the literals, and the work left
# (`done` if it sufficed).
record Given
    atoms~Atoms
    lits~List Nat
    left~Nat
    done~Bool

fn number_lits c atoms lits done budget -> r : c~Context, atoms~Atoms, lits~List Lit, done~List Nat, budget~Nat, r~Given,
                                               r.left <= budget, extends r.atoms.terms atoms.terms,
                                               not (kept c atoms) or kept c r.atoms
    match lits
        []        -> Given atoms (list.reverse done) budget True
        l :: rest ->
            let one = atom_number c atoms l.atom budget
            if not one.done
                Given atoms [] 0 False
            else
                let v = one.number
                let all = number_lits c one.atoms rest ((if l.pos then cdcl.positive v else cdcl.negative v) :: done) one.left
                have extends_trans all.atoms.terms one.atoms.terms atoms.terms
                all

# An atom's number: the table after, the number, and the work left
# (`done` if it sufficed).
record Numbering
    atoms~Atoms
    number~Nat
    left~Nat
    done~Bool

# The number of atom `t`, given it if it has none; a new atom's sort found
# then (`sort_of_sides`), charged (`sorting`), the only time it is. Each new
# atom copies the buckets (`array.set` while `atoms` still holds them,
# #987): O(number of buckets), not charged, until #987 is fixed.
fn atom_number c atoms t budget -> r : c~Context, atoms~Atoms, t~Term, budget~Nat, r~Numbering, r.left <= budget,
                                       extends r.atoms.terms atoms.terms,
                                       r.atoms.sorts == atoms.sorts
                                       or r.atoms.sorts == sort_of_sides c t :: atoms.sorts,
                                       not (kept c atoms) or kept c r.atoms
    let b = hash t 3 % len atoms.buckets
    let bucket = atoms.buckets[b]
    match find bucket t
        Some v -> Numbering atoms v budget True
        None   ->
            let cost = sorting c t
            if cost > budget
                Numbering atoms 0 0 False
            else
                let v = atoms.count
                let buckets = array.set atoms.buckets b ((t, v) :: bucket)
                Numbering (Atoms buckets (t :: atoms.terms) (v + 1) (sort_of_sides c t :: atoms.sorts)) v (budget - cost) True

# The number `bucket` gives `t`, if it gives one:
# `std.collection.list.lookup`, written out (to be replaced, #1412).
fn find bucket t -> r : bucket~List (Term, Nat), t~Term, r~Option Nat
    match bucket
        []             -> None
        (u, v) :: rest -> if u == t then Some v else find rest t

# A hash of `t`'s shape to `depth`: equal terms have equal hashes. Terms
# that differ only below `depth` share a bucket; `find` compares whole
# terms, and the comparisons are charged, so that costs work, not answers.
fn hash t depth -> h : t~Term, depth~Nat, h~Nat
    match t
        Var i         -> mix 1 i
        App head args -> if depth == 0 then mix 2 (head_hash head) else hash_all args (depth - 1) (mix 2 (head_hash head))
        Let _ body    -> if depth == 0 then 3 else mix 3 (hash body (depth - 1))
        Lam _ _ body  -> if depth == 0 then 4 else mix 4 (hash body (depth - 1))
        All _ body _  -> if depth == 0 then 5 else mix 5 (hash body (depth - 1))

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
# equality assigned false whose sides are in one class, or two predicates
# in one class (`is_predicate`: applications of a function, a selector or
# a tester, `select` and `seq.nth`), one true and one false. Each conflict
# gives the steps that rule it out: the explanation's `Symm`, `Trans` and
# `Cong` (and, for two predicates, the structure of their equality). `=` between
# `Bool`s is a connective (`term.IffOf`) to the search, and an equality
# here as any other is; an atom's value isn't one (that `p` is true
# doesn't put `p` in one class with `true`).
#
# What isn't a conflict here: two different constructors' applications in
# one class, which the datatype steps rule out (`datatypes`, below), and two
# different numerals, which arithmetic does (`arithmetic`). What stays
# `Incomplete`: other values in one class, and anything under a `let` or a
# `lambda` (a leaf of the e-graph).

enum Found
    Consistent
    Conflicts steps : steps~List Step
    # An explanation that ran out of its fuel (`euf.Explanation.complete`).
    Short
    NoWork
    # The length pass found what can't happen, named by `what`: the atoms
    # it walked in earlier rounds aren't the first of this round's
    # (`Walk`). A bug if it happens; never an answer.
    Unexpected what : what~String
    # An atom's side that isn't a term of the atoms' e-graph (`Base`).
    # An exit for a fact that can't be stated yet, not a check standing
    # for a proof the code needs (`euf.merge` has no precondition on its
    # numbers): that `based_on` gives only numbers of its e-graph's terms
    # needs a postcondition of `euf.add`, which #1002 stops. When it is
    # fixed, that bound is a postcondition of `based_on`, and `Stray`,
    # `Kinds.stray` and `split`'s `n` go. Never an answer, and never a
    # merge skipped.
    Stray

record Checked
    found~Found
    left~Nat

# An equality atom's sides, `Bool`s too, given its left side's sort `s`
# (`sort_of_sides`).
fn sides t s -> r : t~Term, s~Option term.Sort, r~Option (Term, Term)
    match (t, s)
        (App (Prim Eq) [x, y], Some _) -> Some (x, y)
        _                              -> None

# An application that isn't a connective, an equality or a comparison: a
# predicate (a `select` or `seq.nth` atom too).
fn is_predicate t -> r : t~Term, r~Bool
    match t
        App (Prim Select) _ -> True
        App (Prim SeqNth) _ -> True
        App (Prim _) _      -> False
        App _ _             -> term.structure t == term.Atom
        _                   -> False

# The atoms by kind, with their values: the equalities assigned true, by
# their sides' numbers in the e-graph and the atom (`merges`); the sides'
# numbers of those assigned false (`pairs`); the predicates assigned true
# (`holds`, for the datatype steps); and the predicates' numbers in the
# e-graph, by value (`held`, `failed`).
record Kinds
    merges~List (Nat, Nat, Term)
    pairs~List (Nat, Nat)
    holds~List Term
    held~List Nat
    failed~List Nat
    # Whether a number of `sides` isn't one of the e-graph's (`Stray`).
    stray~Bool

# The atoms by kind, with their values: atom `v` is `atoms[v]`, its value
# `values[v]`, its sides in the e-graph `sides[v]` (`Base`), whose terms
# are numbered below `n`.
fn split atoms sides values n v acc -> r : atoms~Array Term, sides~Array Sides, len sides == len atoms,
                                           values~Array Bool, n~Nat, v~Nat, v <= len atoms, acc~Kinds, r~Kinds
    decreasing len atoms - v
    if v < len atoms
        let t = atoms[v]
        let b = v < len values and values[v]
        let next = match sides[v]
            Pair x y ->
                let stray = acc.stray or x >= n or y >= n
                if b
                    Kinds ((x, y, t) :: acc.merges) acc.pairs acc.holds acc.held acc.failed stray
                else
                    Kinds acc.merges ((x, y) :: acc.pairs) acc.holds acc.held acc.failed stray
            Single k ->
                let stray = acc.stray or k >= n
                if b
                    Kinds acc.merges acc.pairs (t :: acc.holds) (k :: acc.held) acc.failed stray
                else
                    Kinds acc.merges acc.pairs acc.holds acc.held (k :: acc.failed) stray
            Neither  -> acc
        split atoms sides values n (v + 1) next
    else
        acc

# What `equality` costs: four units per atom (building the arrays of the
# atoms and their sides, looking at it, and merging at most once). Their
# sorts were found when they were numbered, and their terms added to the
# e-graph once (`based_on`).
fn equality_cost atoms -> r : atoms~Array Term, r~Nat
    4 * len atoms

# What finding atom `t`'s sort costs (`sort_of_sides`): for an equality,
# its left side's (`term.sort_cost`).
fn sorting c t -> r : c~Context, t~Term, r~Nat
    match t
        App (Prim Eq) [x, _] -> term.sort_cost (term.signature c) [] x
        _                    -> 0

# The sort of an equality atom's left side; `None` for any other atom, or
# one whose sort isn't found.
fn sort_of_sides c t -> r : c~Context, t~Term, r~Option term.Sort
    match t
        App (Prim Eq) [x, _] ->
            match term.sort_of (term.signature c) [] x
                Ok s  -> Some s
                Err _ -> None
        _                    -> None

# The atoms' terms in an e-graph, kept from round to round beside the
# atoms' table (`rounds`), with no merge: each round's `equality` merges
# into it, and the next round starts from it again. `euf` is persistent,
# so nothing is copied: a merge into a map the kept `graph` shares copies the path
# it changes, `O(log size)` per `put`, as a `put` costs anyway; and that
# is inside `euf.merge`'s closure, not charged, which its fuel bounds.
# `sides` has an entry for each atom, the last numbered first.
# `terms` are the atoms it has, the last numbered first: `rounds` keeps
# them a tail of the table's (`extends`), and each of `sides` fits the atom
# at its place (`shaped`). Not stated: that each number of `sides` is one
# of `graph`'s terms, which `euf.add` can't say yet (#1002), so
# `equality` ends at one that isn't (`Stray`); and that `graph` has no
# merge, which `euf` has no way to say yet (#1003) and holds because
# `based_on` only adds to it.
record Base
    graph~euf.Egraph
    terms~List Term
    sides~List Sides
    count~Nat, count == len sides, count == len terms

# An atom's terms in the e-graph: an equality's sides (`Bool`s too), a
# predicate, or neither (any other atom). A predicate's number tells it is
# a term of the e-graph (`Stray`), and is the one its class is found by
# (`predicate_conflicts`).
enum Sides
    Pair a b : a~Nat, b~Nat
    Single k : k~Nat
    Neither

fn base_for -> r : r~Base
    Base euf.empty [] [] 0

# Whether `e` is what `based_on` gives for atom `t` under `c`: an
# equality's sides (`Bool`s too) a `Pair`, a predicate a `Single`, any
# other atom `Neither`. Not what their numbers are (#1002).
fn fits c t e -> r : c~Context, t~Term, e~Sides, r~Bool
    match sides t (sort_of_sides c t)
        Some _ ->
            match e
                Pair _ _ -> True
                _        -> False
        None   ->
            if is_predicate t
                match e
                    Single _ -> True
                    _        -> False
            else
                e == Neither

# Whether each of `es` fits the atom at the same place of `ts`.
fn shaped c ts es -> r : c~Context, ts~List Term, es~List Sides, r~Bool
    match (ts, es)
        ([], [])           -> True
        (t :: tr, e :: er) -> fits c t e and shaped c tr er
        _                  -> False

# Whether `new` is `old`, or longer: an `extends` is never shorter.
lemma extends_length new old : new~List Term, old~List Term, extends new old
    ensures new == old or len old < len new
    proof
        if new == old
            auto
        else
            match new
                []        -> auto
                _ :: rest -> have extends_length rest old

# `base` with the terms of the atoms of `ts` it hasn't added, and the work
# left (`done` if it sufficed). `ts` and `ss` are the atoms and their
# sorts, the last numbered first, `n` of them, ending with those of
# `base`. Each atom's terms are charged before they are added
# (`adding_cost`, against the leaves the e-graph has then): once, in the
# round that first checks the atom. It recurses before it adds, as deep as
# the atoms new to `base`, as `number_all` numbers them.
record Extended
    base~Base
    left~Nat
    done~Bool

fn based_on c base ts ss n budget -> r : c~Context, base~Base, shaped c base.terms base.sides, ts~List Term,
                                         extends ts base.terms, ss~List (Option term.Sort), sorted_as c ts ss, n~Nat,
                                         n == len ts, len ss == n, budget~Nat, r~Extended, r.left <= budget,
                                         not r.done or r.base.terms == ts and shaped c ts r.base.sides
    have extends_length ts base.terms
    if n == base.count
        Extended base budget True
    else
        match (ts, ss)
            (t :: tr, s :: sr) ->
                let e = based_on c base tr sr (n - 1) budget
                if not e.done
                    e
                else
                    let g = e.base.graph
                    match sides t s
                        Some (x, y) ->
                            let cost = adding_cost g [x, y]
                            if cost > e.left
                                Extended e.base 0 False
                            else
                                let (g1, a) = euf.add g x
                                let (g2, b) = euf.add g1 y
                                Extended (Base g2 (t :: e.base.terms) (Pair a b :: e.base.sides) (e.base.count + 1)) (e.left - cost) True
                        None        ->
                            if is_predicate t
                                let cost = adding_cost g [t]
                                if cost > e.left
                                    Extended e.base 0 False
                                else
                                    let (g1, k) = euf.add g t
                                    Extended (Base g1 (t :: e.base.terms) (Single k :: e.base.sides) (e.base.count + 1)) (e.left - cost) True
                            else
                                Extended (Base g (t :: e.base.terms) (Neither :: e.base.sides) (e.base.count + 1)) e.left True
            _                  -> Extended base 0 False

# The equalities assigned true merged, in order.
fn merged g eqs -> r : g~euf.Egraph, eqs~List (Nat, Nat, Term), r~euf.Egraph, euf.size r == euf.size g
    match eqs
        []                -> g
        (a, b, t) :: rest -> merged (euf.merge g a b (euf.Given t)) rest

# An assignment checked: what equality found, its e-graph (for
# arithmetic), the datatype and length steps it calls for, the length
# pass's walk so far, and the work left.
record Assessed
    found~Found
    graph~euf.Egraph
    instances~List Step
    lengths~Walk
    left~Nat

# The assignment `values` of `atoms`, checked against equality within
# `budget`, the datatype steps its e-graph calls for (`datatypes`, with the
# `Shape`s of `shapes`), and the length steps of the atoms not walked
# before (`sequences_of`, from `lengths`, which it gives back). `base` has
# the atoms' terms, with no merge, and `sides` their numbers there
# (`Base`). Charged: `equality_cost` (the atoms looked at); per pair of
# predicates compared, a unit, and per conflict between them, a unit per
# step of their equality's structure (`predicate_conflicts`); the
# explanations' work (`euf.explain`: a unit per pair explained and per step
# made), and the datatype and length passes'.
# Not charged: the e-graph's closure inside `merge`, which its own fuel
# bounds (`count² + 1` per call, `count` the terms). Running out leaves no
# work (`NoWork`, `left` 0).
fn equality c atoms base sides values shapes lengths budget -> r : c~Context, atoms~Array Term, base~euf.Egraph,
                                                                   sides~Array Sides, len sides == len atoms, values~Array Bool,
                                                                   shapes~List Candidate, lengths~Walk, budget~Nat, r~Assessed,
                                                                   r.left <= budget
    let cost = equality_cost atoms
    if cost > budget
        Assessed NoWork euf.empty [] lengths 0
    else
        let s = split atoms sides values (euf.size base) 0 (Kinds [] [] [] [] [] False)
        if s.stray
            Assessed Stray base [] lengths (budget - cost)
        else
            checked_graph c atoms s (merged base s.merges) s.pairs shapes lengths (budget - cost)

# The conflicts, datatype steps and length steps of the e-graph `g` of the
# atoms `s`, `unequal` the numbers of the sides of the equalities assigned
# false.
fn checked_graph c atoms s g unequal shapes lengths left -> r : c~Context, atoms~Array Term, s~Kinds, g~euf.Egraph,
                                                                unequal~List (Nat, Nat), shapes~List Candidate,
                                                                lengths~Walk, left~Nat, r~Assessed, r.left <= left
    let a = unequal_conflicts g unequal [] left
    let e = match a.found
        Conflicts first -> predicate_conflicts g s.held s.failed first a.left
        _               -> a
    match e.found
        NoWork -> Assessed NoWork g [] lengths 0
        Short  -> Assessed Short g [] lengths e.left
        _      ->
            let d = datatypes c g s.holds shapes e.left
            if not d.done
                Assessed NoWork g [] lengths 0
            else
                let q = sequences_of atoms lengths d.left
                match q.unexpected
                    Some what -> Assessed (Unexpected what) g [] q.lengths q.left
                    None      ->
                        if q.done then Assessed e.found g (d.steps ++ q.steps) q.lengths q.left else Assessed NoWork g [] q.lengths 0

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
        []             -> Checked (Conflicts steps) budget
        (a, b) :: rest ->
            match euf.explain g a b budget
                Some e ->
                    match ending e
                        Some NoWork -> Checked NoWork 0
                        Some other  -> Checked other e.left
                        None        -> unequal_conflicts g rest (steps ++ e.steps) e.left
                None   -> unequal_conflicts g rest steps budget

# The steps for each pair of predicates in one class, one assigned true
# and one false (their numbers in `g`): the explanation of their equality
# and its structure, which with their values is a conflict.
fn predicate_conflicts g held failed steps budget -> r : g~euf.Egraph, held~List Nat, failed~List Nat, steps~List Step,
                                                         budget~Nat, r~Checked, r.left <= budget
    match held
        []        -> Checked (if steps == [] then Consistent else Conflicts steps) budget
        k :: rest ->
            let one = against g k failed steps budget
            match one.found
                Conflicts more -> predicate_conflicts g rest failed more one.left
                _              -> one

# A unit per pair compared, then the explanation's work (`euf.explain`)
# and a unit per step of the equality's structure.
fn against g k failed steps budget -> r : g~euf.Egraph, k~Nat, failed~List Nat, steps~List Step, budget~Nat, r~Checked,
                                          r.left <= budget
    match failed
        []        -> Checked (Conflicts steps) budget
        l :: rest ->
            if budget == 0
                Checked NoWork 0
            else
                match euf.explain g k l (budget - 1)
                    Some e ->
                        match ending e
                            Some NoWork -> Checked NoWork 0
                            Some other  -> Checked other e.left
                            None        ->
                                let p = cert.eq (euf.term_of g k) (euf.term_of g l)
                                let more = [Structure p 0, Structure p 1, Structure p 2, Structure p 3]
                                if len more > e.left
                                    Checked NoWork 0
                                else
                                    against g k rest (steps ++ e.steps ++ more) (e.left - len more)
                    None   -> against g k rest steps (budget - 1)

# Each step as an input: its clause and the step, within `budget`, each
# charged before its clause is made (`step_cost`); `None` if a step has no
# clause.
fn step_inputs c goal steps budget -> r : c~Context, goal~Term, steps~List Step, budget~Nat, r~Option Made,
                                          match r
                                              Some m -> m.left <= budget
                                              None   -> True
    match steps
        []        -> Some (Made [] budget True)
        s :: rest ->
            let cost = step_cost c goal s
            if cost > budget
                Some (Made [] 0 False)
            else
                match cert.step_clause c goal s
                    Some cl ->
                        match step_inputs c goal rest (budget - cost)
                            Some more -> Some (Made (Input cl s :: more.inputs) more.left more.done)
                            None      -> None
                    None    -> None

# What making step `s`'s clause costs (`cert.step_clause`): a unit, and
# about the size (`term.size`) of each atom it builds; for `Linear`, also
# `cert.farkas`'s check (`lia.farkas_cost`); for `Shape`, finding its
# subject's sort (`term.sort_cost`), its constructor and the constructors. The cost is found by walking the step's terms, which is
# no longer than the cost; so when the work left falls short, at most that
# walk was done unpaid. `step_inputs` is given only the steps the theory
# checks make, never `Fact`, `NotGoal`, `Resolve` or `Define`: their arms are there
# only so that the function is total over `Step`.
fn step_cost c goal s -> r : c~Context, goal~Term, s~Step, r~Nat
    match s
        Fact k              ->
            match term.element k (term.facts c)
                Some f -> 1 + k + term.size f
                None   -> 1 + k
        NotGoal             -> 1 + term.size goal
        Structure t _       -> 1 + 2 * term.size t
        Resolve cl hints    -> 1 + lits_size cl + len hints
        Refl a              -> 2 + 2 * term.size a
        Symm a b            -> 3 + 2 * (term.size a + term.size b)
        Trans a b d         -> 4 + 2 * (term.size a + term.size b + term.size d)
        Cong _ xs ys        -> 4 + 3 * (term.sizes xs + term.sizes ys)
        Linear ls ks        -> 1 + lits_size ls + multipliers_size ks + lia.farkas_cost ls ks
        EqLe a b            -> 3 + 2 * (term.size a + term.size b)
        EqGe a b            -> 3 + 2 * (term.size a + term.size b)
        Split a b           -> 4 + 3 * (term.size a + term.size b)
        SelCon t j          -> 3 + j + 2 * term.size t
        IsCon t _           -> 2 + term.size t
        Distinct t u        -> 2 + term.size t + term.size u
        Inject t u j        -> 3 + j + 2 * (term.size t + term.size u)
        Shape x k           ->
            let n = term.size x
            let (fields, ctors) = fields_of c x k
            1 + k + ctors + term.sort_cost (term.signature c) [] x + (3 + fields) * (1 + n)
        LenNonneg t         -> 3 + 2 * term.size t
        LenUnit x           -> 5 + term.size x
        LenConcat xs        -> 5 + 3 * term.sizes xs + 2 * len xs
        # A unit and the atom's nodes: `x` and the numeral three times
        # each in `DivMod`'s, with `=`, `+`, `*`, `div` and `mod`; once
        # each in the others', with the comparison, `mod`, and `0` or the
        # bound `|k| - 1` (a numeral, its size at most the divisor's).
        DivMod x k          -> 6 + 3 * term.size x + 3 * term.size (model.numeral k)
        ModNonneg x k       -> 4 + term.size x + term.size (model.numeral k)
        ModBelow x k        -> 3 + term.size x + 2 * term.size (model.numeral k)
        # A unit and the atoms' nodes: the condition, and `=` with `t`
        # and the branch (`t`'s size bounds the condition's and the
        # branch's together).
        IteThen t           -> 2 + 2 * term.size t
        IteElse t           -> 2 + 2 * term.size t
        # A unit and the atoms' nodes: `k` compared with `0`, and the
        # remainder `(mod x k)` compared with `0`, `k` or `(- k)`.
        ModNonnegBy x k     -> 6 + term.size x + 2 * term.size k
        ModBelowPos x k     -> 5 + term.size x + 3 * term.size k
        ModBelowNeg x k     -> 6 + term.size x + 3 * term.size k
        # A unit and the atoms' nodes: `x` and `y` compared with `0` or `1`,
        # and the product `(* x y)` compared with `0`, `y` or `x`.
        MulNonneg x y       -> 8 + 2 * (term.size x + term.size y)
        MulNonpos x y       -> 8 + 2 * (term.size x + term.size y)
        MulMixed x y        -> 8 + 2 * (term.size x + term.size y)
        MulMixedRev x y     -> 8 + 2 * (term.size x + term.size y)
        MulAtLeastRight x y -> 7 + 2 * term.size x + 3 * term.size y
        MulAtLeastLeft x y  -> 7 + 3 * term.size x + 2 * term.size y
        # A unit and the atom's nodes: `=`, `seq.nth`, `seq.unit`, `0`, and
        # `x` twice.
        NthUnit x           -> 5 + 2 * term.size x
        # A unit and the atoms' nodes: `(<= 0 i)`, `(< i (seq.len x_0))`, and
        # `=` between `(seq.nth (seq.++ xs…) i)` and `(seq.nth x_0 i)`, eight
        # besides `xs`, `i` and `x_0`; `i` four times, `x_0` three times (once
        # among `xs`).
        NthLeft xs i        -> 9 + term.sizes xs + 4 * term.size i + 2 * first_size xs
        # Never charged here: `gather` makes these, and `defined_units`
        # charges them. The arm is a bound like the others: a unit, the
        # definitions looked at to find the `n`-th, and the atom's nodes.
        Define n            ->
            match model.constant_body c n
                Some b -> 3 + len (term.defs c) + term.size b
                None   -> 1 + len (term.defs c)

# The size of the first of `ts`, 0 for none.
fn first_size ts -> r : ts~List Term, r~Nat
    match ts
        t :: _ -> term.size t
        []     -> 0

fn lits_size ls -> r : ls~List Lit, r~Nat
    match ls
        []        -> 0
        l :: rest -> term.size l.atom + lits_size rest

# How many fields constructor `k` of `x`'s datatype has, and how many
# constructors the datatype has (`shape_clause` counts them); 0 if `x`
# isn't of a datatype.
fn fields_of c x k -> r : c~Context, x~Term, k~Nat, r~(Nat, Nat)
    let sig = term.signature c
    match term.sort_of sig [] x
        Ok (Data d _) ->
            let ctors = if d < len sig.datatypes then len sig.datatypes[d].ctors else 0
            match term.ctor sig d k
                Some con -> (len con.fields, ctors)
                None     -> (0, ctors)
        _             -> (0, 0)

# ── Arithmetic ───────────────────────────────────────────────────────────────
# An assignment equality found consistent, checked against linear integer
# arithmetic (`smt.lia`, #798): `lia.refute_numbered` is given
#
# - the comparisons (`<=`, `<`, `>=`, `>`) as assigned;
# - for each integer equality `(= a b)` assigned true, `a <= b` and
#   `a >= b`, which `EqLe a b` and `EqGe a b` give;
# - for each class of the e-graph holding more than one of the opaque
#   terms of these (`cert.sum_of`'s: applications, `ite`, `div`, `mod`, a
#   product of two sums with terms), its first `t` and each other `u`,
#   `t <= u` and `t >= u`, which the e-graph's explanation of `(= t u)` and
#   `EqLe t u`, `EqGe t u` give. An equality between two opaque terms is
#   left to these: given both, its own would say the same.
#
# Where some of the first two kinds are new since the last pass and some
# not (a class literal is never new), `lia` is first given those sharing
# terms with a new one, transitively, the class literals' included
# (`changed_first`), and all of them only if those have no conflict.
#
# A conflict it finds is a `Linear` step, with the steps giving each
# literal it uses that isn't an atom: the next round derives those
# literals by unit propagation. Where `lia` finds none, each integer
# equality assigned false that arithmetic may refute gives `Split`
# (trichotomy, for the search to choose a side): `may_equal`, its sides'
# difference with its terms' coefficients summed by class has every class
# whose sum isn't 0 marked (with a term of the comparisons), or, where
# every sum is 0, the constant 0 (where it is another constant, the
# e-graph already makes the equality false). An equality arithmetic
# implies (`x <= y` and `y <= x`) isn't merged here: where nothing else
# is new, the pairs of arguments that could make two applications
# congruent are probed later (`implied`, on what `Arith.probe` keeps).

record Arith
    steps~List Step
    # Whether `steps` rule the assignment out (and aren't only `Split`s).
    conflict~Bool
    # Whether the e-graph's closure finished (`euf.complete`), with the
    # opaque terms added.
    complete~Bool
    stop~Option GiveUp
    left~Nat
    # The codes of the literals read for `lia` (`read`), those whose
    # constraint `opaque` doesn't make included, for the next pass to tell
    # which are new (`changed_first`).
    codes~List Nat
    # Where `lia` found every literal given consistent together: what
    # probing for the equalities arithmetic implies needs, should nothing
    # else be new this round (`probed`).
    probe~Option Probe

# The literals given to `lia` where it found them consistent, the e-graph
# with their opaque terms, and its classes marked with a term of them
# (`classes`).
record Probe
    graph~euf.Egraph
    marked~Array (Option (Term, Nat))
    lits~List (Lit, Origin)
    # Their constraints (of those that have one), in order, their terms
    # numbered by the e-graph.
    numbered~List lia.Numbered

# Where a literal given to `lia` comes from: an atom of the assignment, an
# `EqLe` or `EqGe` of an equality assigned true, or one of two terms of a
# class (numbered `k` and `l` in the e-graph).
enum Origin
    Assigned
    Implied step   : step~Step
    Class k l step : k~Nat, l~Nat, step~Step

# A literal for `lia`, where it comes from, and whether it is a root
# literal (#1024): in round 1, its atom, or for an `EqLe` or `EqGe` its
# equality, is that of a one-literal input clause (`root_first`). In any
# later round no literal is a root (`rooting` marks none), so `root` is
# always `False` there.
record LiaLit
    lit~Lit
    origin~Origin
    root~Bool

# The atoms read: the literals for `lia` and their codes (both in
# reverse), the integer equalities assigned false, the work left, and
# whether it sufficed. A literal's code is its atom's literal (`2 v` if
# atom `v` is assigned true, `2 v + 1` if false), as `smt.cdcl` numbers
# them; for the `EqLe` and `EqGe` of an equality assigned true, its own.
record Read
    lits~List LiaLit
    codes~List Nat
    unequal~List (Term, Term)
    left~Nat
    done~Bool

# The assignment `values` of `atoms`, its e-graph `g` (from `equality`),
# checked against arithmetic within `budget`, each stage charged before it
# runs, but for the walk that finds its cost, which is no longer than the
# cost: in round 1, finding the atoms of the unit clauses (`rooting`: the
# `count` atoms and the clauses); reading each atom (`reading_atom`);
# telling the literals new since the last pass, whose codes are `prev` (a
# table of every code an atom has, `prev` marked in it, and each literal's
# code looked up); per literal a unit, making its
# constraint (`lia.made`) and adding its opaque terms to the e-graph
# (`adding_cost`); twice the e-graph's terms and a unit per opaque
# term (the tables of `classes`); then, for the class literals and the
# numbering (`renumbered`), ten units per pair of a class, the e-graph's
# terms, a unit per opaque term and per literal given, and the literals'
# sizes (`origins` compares a conflict's literals with them); then
# `root_first`'s work (the root literals' pass first in round 1, then
# `changed_first`'s); if the root pass found the conflicts, picking the
# root literals out of `entries` (`matched`), a unit per literal read;
# for each conflict it found (every one of
# the pass that found one, in order), its literals' count times their
# sizes (`contradictory`) and the explanations' work (`euf.explain`), and
# for each after the first, matching its literals to their origins again
# (a unit per literal given and their sizes, `conflicts_steps`);
# where there is none, each `Split`'s check (`splits`). Not charged: the
# e-graph's closure inside `add`, as for `equality`.
fn arithmetic prev round clauses count g atoms sorts values budget -> r : prev~List Nat, round~Nat, clauses~List (List Nat),
                                                                          count~Nat, g~euf.Egraph, atoms~Array Term,
                                                                          sorts~Array (Option term.Sort), len sorts == len atoms,
                                                                          values~Array Bool, budget~Nat, r~Arith, r.left <= budget
    # The atoms of the unit input clauses, in round 1 only (`rooting`,
    # #1024), marked in an array of all `count` atoms.
    let rooted = rooting round clauses count budget
    let s = if rooted.done then read rooted.units atoms sorts values 0 (Read [] [] [] rooted.left True) else Read [] [] [] 0 False
    # In order, each with whether it is a root literal; then without that.
    # Walks no longer than the atoms read, each charged at least a unit for
    # each literal it gives (`reading_atom`).
    let entries = list.reverse s.lits
    let given = list.map (\x -> (x.lit, x.origin)) entries
    let marking = 2 * len atoms + len prev + len s.codes
    let o = if s.done and marking <= s.left
        let news = changed s.codes (marked prev (array.repeat (2 * len atoms) False)) []
        opaque g entries news [] [] [] 0 0 [] (s.left - marking)
    else
        Opaque g [] [] [] 0 0 [] 0 False
    # The tables of `classes`, before it.
    let grouping = 2 * euf.size o.graph + len o.terms
    if not o.done or grouping > o.left
        Arith [] False True (Some OutOfWork) 0 [] None
    else
        let cl = classes o.graph o.terms
        # Making the class literals and their constraints, and numbering
        # every constraint's terms again (the table and each term), before
        # they are made; then matching a conflict's literals to their
        # origins (`origins`: each literal given compared with those of the
        # conflict, at its size).
        let making = 10 * len cl.pairs + euf.size o.graph + len o.terms + len given
                     + sizes_of given + pair_sizes cl.pairs
        if making > o.left - grouping
            Arith [] False True (Some OutOfWork) 0 [] None
        else
            let lits = given ++ class_lits cl.pairs
            let all_numbered = o.numbered ++ class_numbered cl.pairs
            let numbered = renumbered all_numbered (array.repeat (euf.size o.graph) None) 0 [] 0 0
            let tried = root_first o.rooted numbered o.flags o.given o.new (euf.size o.graph) (o.left - grouping - making)
            let found = tried.searched
            match found.found
                Conflict first more ->
                    let m = matched tried.root entries lits found.left
                    if not m.done
                        Arith [] False True (Some OutOfWork) 0 [] None
                    else
                        let all = conflicts_steps o.graph m.lits first more m.left
                        match all.stop
                            Some why -> Arith [] False True (Some why) all.left [] None
                            None     -> Arith all.steps True (euf.complete o.graph) None all.left s.codes None
                Feasible            ->
                    let sp = splits o.graph cl.marked s.unequal [] found.left
                    if sp.done
                        Arith sp.steps False (euf.complete o.graph) None sp.left s.codes (Some (Probe o.graph cl.marked lits all_numbered))
                    else
                        Arith [] False True (Some OutOfWork) 0 [] None
                NoWork              -> Arith [] False True (Some OutOfWork) 0 [] None
                Refused             ->
                    # Not expected: `lia` checks its conflicts with
                    # `cert.farkas`. A bug if it happens; never an answer,
                    # as a later conflict's explanation failing other than
                    # by running out isn't (`conflicts_steps`).
                    Arith [] False True (Some (Unsupported "a combination of comparisons `cert.farkas` refuses")) found.left [] None

# `table` with each of `cs` (codes) set; a code not below its length is
# left out.
fn marked cs table -> r : cs~List Nat, table~Array Bool, r~Array Bool
    match cs
        []        -> table
        c :: rest -> marked rest (if c < len table then array.set table c True else table)

# For each of `cs` (codes, the last first), whether it isn't set in
# `seen` (a code not below its length isn't), put before `acc`, the first
# first.
fn changed cs seen acc -> r : cs~List Nat, seen~Array Bool, acc~List Bool, r~List Bool
    match cs
        []        -> acc
        c :: rest -> changed rest seen (not (c < len seen and seen[c]) :: acc)

# `lia.refute_numbered` on `all` within `budget`, but first, on part of
# its constraints when some of the `given` first ones (those `opaque`
# made; the class literals' come after them and are never new) are new
# since the last pass (`new` of them, flagged in `flags`, in order) and
# not all of them: those connected to a new one through the terms they
# share, transitively, and those without terms, their terms numbered
# again. When all of the `given` are new, every class literal's
# constraint shares a term with one of them (`classes` pairs only the
# opaque terms of the literals given), so the part would be all of them:
# there is no first pass. The first pass's result is the result, unless
# it is `Feasible`: then all of them are searched with the work left
# (#996). Every term is numbered below `n` (`renumbered`); the tables'
# reads and writes are guarded all the same. Each walk is charged before it,
# but for the one that finds its charge, which is no longer than the
# charge: with `m` the constraints, `k` their terms and `n` the numbers
# (as `renumbered` counted them), the table of the terms reached (`n`),
# walking the flags (`m`) and marking the terms of each constraint
# reached (`k`: each is reached once); each pass looking for constraints
# not reached that have a term reached (a unit, `m` and `k`), until one
# marks no new term; picking those reached (`m`); and numbering their
# terms again (`n`, and a unit per constraint picked and per term).
fn changed_first all flags given new budget -> r : all~Renumbered, flags~List Bool, given~Nat, new~Nat, budget~Nat, r~lia.Searched,
                                                   r.left <= budget
    let ns = all.numbered
    let n = all.count
    if new == 0 or new >= given
        lia.refute_numbered ns n budget
    else
        let marking = n + all.constraints + all.terms
        if marking > budget
            lia.Searched lia.NoWork 0
        else
            let start = entered ns flags (array.repeat n False) 0
            let reached = closure ns start (1 + all.constraints + all.terms) (budget - marking)
            let picking = all.constraints
            if not reached.done or picking > reached.left
                lia.Searched lia.NoWork 0
            else
                let part = picked ns reached.marks.ins
                let numbering = n + part.constraints + reached.marks.terms
                if part.constraints == all.constraints
                    lia.refute_numbered ns n (reached.left - picking)
                else if numbering > reached.left - picking
                    lia.Searched lia.NoWork 0
                else
                    let sub = renumbered part.list (array.repeat n None) 0 [] 0 0
                    let first = lia.refute_numbered sub.numbered sub.count (reached.left - picking - numbering)
                    match first.found
                        Feasible -> lia.refute_numbered ns n first.left
                        _        -> first

# Which constraints are reached (`ins`, one per constraint, in order),
# the terms reached (`table`), how many terms the constraints reached
# have, and whether a pass marked a term not marked before (`grew`).
record Marks
    ins~List Bool
    table~Array Bool
    terms~Nat
    grew~Bool

# The constraints flagged new (`flags`; those after its end are not)
# reached, and their terms marked in `table`; `terms` counted so far.
fn entered ns flags table terms -> r : ns~List lia.Numbered, flags~List Bool, table~Array Bool, terms~Nat, r~Marks
    match ns
        []        -> Marks [] table terms False
        x :: rest ->
            let (flag, more) = match flags
                f :: others -> (f, others)
                []          -> (False, [])
            if flag
                let (marked_now, _, count) = mark_terms x.terms table False 0
                let m = entered rest more marked_now (terms + count)
                Marks (True :: m.ins) m.table m.terms False
            else
                let m = entered rest more table terms
                Marks (False :: m.ins) m.table m.terms False

# `table` with each of `ts`'s terms marked, whether one wasn't before (or
# `grew`), and how many there are (with `count`).
fn mark_terms ts table grew count -> r : ts~List (Nat, Int), table~Array Bool, grew~Bool, count~Nat, r~(Array Bool, Bool, Nat)
    match ts
        []             -> (table, grew, count)
        (i, _) :: rest ->
            if i < len table and not table[i]
                mark_terms rest (array.set table i True) True (count + 1)
            else
                mark_terms rest table grew (count + 1)

# Whether one of `ts`'s terms is marked in `table`.
fn touches ts table -> r : ts~List (Nat, Int), table~Array Bool, r~Bool
    list.any (\(i, _) -> i < len table and table[i]) ts

# What the passes over the constraints reached, and the work left.
record Reached
    marks~Marks
    left~Nat
    done~Bool

# Passes over `ns` from `marks` (`spread`), each charged `pass` before
# it, until one marks no new term.
fn closure ns marks pass budget -> r : ns~List lia.Numbered, marks~Marks, pass~Nat, pass >= 1, budget~Nat, r~Reached,
                                       r.left <= budget
    decreasing budget
    if pass > budget
        Reached marks 0 False
    else
        let next = spread ns marks.ins marks.table marks.terms False
        if next.grew then closure ns next pass (budget - pass) else Reached next (budget - pass) True

# Each of `ns` not reached (`ins`) that has a term marked in `table`
# reached, in order, and its terms marked.
fn spread ns ins table terms grew -> r : ns~List lia.Numbered, ins~List Bool, table~Array Bool, terms~Nat, grew~Bool, r~Marks
    match (ns, ins)
        (x :: rest, i :: more) ->
            if i
                let m = spread rest more table terms grew
                Marks (True :: m.ins) m.table m.terms m.grew
            else if touches x.terms table
                let (marked_now, g, count) = mark_terms x.terms table grew 0
                let m = spread rest more marked_now (terms + count) g
                Marks (True :: m.ins) m.table m.terms m.grew
            else
                let m = spread rest more table terms grew
                Marks (False :: m.ins) m.table m.terms m.grew
        _                      -> Marks [] table terms grew

# The constraints of `ns` reached (`ins`), or without terms, in order,
# and how many.
record Picked
    list~List lia.Numbered
    constraints~Nat

fn picked ns ins -> r : ns~List lia.Numbered, ins~List Bool, r~Picked
    match (ns, ins)
        (x :: rest, i :: more) ->
            let p = picked rest more
            if i or x.terms == [] then Picked (x :: p.list) (p.constraints + 1) else p
        _                      -> Picked [] 0

# The steps of each conflict `lia` found in a pass (#998), in its order.
# The first's are as `conflict_steps` charges them, and if it fails, the
# check fails with it. Each later one's are charged the same, and also for
# matching its literals to their origins again (`origins`, which `making`
# in `arithmetic` pays for once): `matching`, a unit per literal given and
# each one's size, found here once. If a later one runs out of work, the
# steps so far are kept and the rest given up. Any other stop of a later
# one (`Short`, or two terms of a class without an explanation) ends the
# check as the first's would: it is a bug of the solver, which shows
# whatever the order of the conflicts.
fn conflicts_steps g lits first more budget -> r : g~euf.Egraph, lits~List (Lit, Origin), first~lia.Combination,
                                                   more~List lia.Combination, budget~Nat, r~Shared, r.left <= budget
    let one = conflict_steps g lits first.lits first.ks budget
    match one.stop
        Some _ -> one
        None   ->
            # A walk of `lits` no longer than `matching`, which each later
            # conflict is charged before it runs.
            let matching = len lits + sizes_of lits
            later_steps g lits matching more (list.reverse one.steps) one.left

# The later conflicts' steps after `backwards` (those so far, the last
# first), each charged `matching` too, as `conflicts_steps` says. Work
# running out inside one leaves nothing (`left` 0); too little for the
# next one's `matching` leaves the budget unspent.
fn later_steps g lits matching cs backwards budget -> r : g~euf.Egraph, lits~List (Lit, Origin), matching~Nat,
                                                          cs~List lia.Combination, backwards~List Step, budget~Nat, r~Shared,
                                                          r.left <= budget
    match cs
        []        -> Shared (list.reverse backwards) None budget
        c :: rest ->
            if matching > budget
                Shared (list.reverse backwards) None budget
            else
                let one = conflict_steps g lits c.lits c.ks (budget - matching)
                match one.stop
                    Some OutOfWork -> Shared (list.reverse backwards) None 0
                    Some _         -> one
                    None           -> later_steps g lits matching rest (onto one.steps backwards) one.left

# A conflict among the root literals first (#1024): the literals of the
# atoms of one-literal input clauses (a fact, the goal's negation, or a
# unit `Structure` clause), and the `EqLe` and `EqGe` of such an
# equality. Such a conflict refutes the query whatever the search chose:
# its clause is false at the root. Fourier-Motzkin finds which of a pass's
# conflicts it finds by how it eliminates, and `lia.distinct` keeps, of
# two rows of one direction, the tighter, so a conflict through the root
# literals alone can be passed over for one through a literal the search
# chose. Only when the root literals have none (`Feasible`) does `lia` run
# on all of `numbered`, with the work left; when there are none, or they
# are all of them, it runs on `numbered` alone. Charged before each:
# counting: a unit per root literal (a walk of `rooted`) and a unit per
# constraint of `numbered` (its count is kept, `numbered.constraints`, not
# walked), charged even when the root pass is then skipped because the
# root literals are all of them; numbering the root literals' terms again
# among themselves (`renumbered`): an entry for each of the e-graph's
# `size` terms and a unit for each term of theirs.
#
# What this gives up:
# - Work on every query whose round 1 has root literals, conflict or not:
#   finding them (`rooting`), counting, and when they are fewer than all,
#   the root pass. On the corpus (`smt/corpus`) three queries proved
#   without it run out of work with it: `std.html`'s 561667e9e4c8d0e5,
#   88ab17705e74acfd and 9a817518cd89b6c8, each needing about 15,100
#   units more than its 1,000,000 (about 4,300 for finding the roots,
#   10,800 for a root pass with no conflict).
# - Any result of the root pass but `Feasible` is final: when the root
#   literals run out of work, the round ends out of work, though the pass
#   on every literal might have found a conflict within it. On the
#   corpus the root pass never runs out: a build that ends the round with
#   an unsupported answer instead gives that answer for no query.
# - Round 1 only: if round 1 ends before `arithmetic` (`equality` finds
#   conflicts), `arithmetic` first runs in a later round, where nothing is
#   a root, and the root pass never runs for that query. On the corpus 79
#   queries are such.
# - The roots are the atoms of one-literal input clauses only: not what
#   unit propagation forces, nor a unit clause a later round adds, nor an
#   equality of two opaque terms, which reaches `lia` only as a class's
#   literals (`opaque_term`), and a class's literals are never roots.
# - A root literal's sign is the search's value of its atom. It is the
#   unit clause's own: `rounds` checked that the assignment satisfies
#   every clause (`satisfies`) before any theory check.
fn root_first rooted numbered flags given new size budget -> r : rooted~List lia.Numbered, numbered~Renumbered, flags~List Bool,
                                                                 given~Nat, new~Nat, size~Nat, budget~Nat, r~Tried,
                                                                 r.searched.left <= budget
    match rooted
        []     -> Tried (changed_first numbered flags given new budget) False
        _ :: _ ->
            let counting = len rooted + numbered.constraints
            if counting > budget
                Tried (lia.Searched lia.NoWork 0) False
            else if len rooted >= numbered.constraints
                Tried (changed_first numbered flags given new (budget - counting)) False
            else
                let numbering = size + terms_in rooted
                if counting + numbering > budget
                    Tried (lia.Searched lia.NoWork 0) False
                else
                    let part = renumbered rooted (array.repeat size None) 0 [] 0 0
                    let first = lia.refute_numbered part.numbered part.count (budget - counting - numbering)
                    match first.found
                        Feasible -> Tried (changed_first numbered flags given new first.left) False
                        _        -> Tried first True

# What `root_first` found, and whether the root pass found it (`root`).
record Tried
    searched~lia.Searched
    root~Bool

# The literals a conflict is matched with (`origins`), and the work left.
record Matched
    lits~List (Lit, Origin)
    left~Nat
    done~Bool

# The literals a conflict of the pass is matched with: for one the root
# pass found (`root`), the root literals of `entries` alone, picked out by
# a walk of them, a unit each; otherwise `lits`, every literal given. An
# atom the search assigned can be the same literal as an `EqLe` or `EqGe`
# of a root equality; `origins` takes the first equal literal given, and
# matched with the search's, the conflict's steps would leave out the
# `EqLe` or `EqGe` step that ties the literal to the root equality, so its
# clause would not be false at the root. As the inputs are now (`gather`:
# the one-literal inputs before the others, atoms numbered in that order,
# literals given in the atoms' order), a root literal is always given
# before any equal one, and `origins` would find it first anyway; this
# keeps that from resting on the order.
fn matched root entries lits budget -> r : root~Bool, entries~List LiaLit, lits~List (Lit, Origin), budget~Nat,
                                           r~Matched, r.left <= budget
    if not root
        Matched lits budget True
    else if len entries > budget
        Matched [] 0 False
    else
        Matched (roots_of entries) (budget - len entries) True

# The root literals of `es`, in order.
fn roots_of es -> r : es~List LiaLit, r~List (Lit, Origin)
    match es
        []        -> []
        x :: rest -> if x.root then (x.lit, x.origin) :: roots_of rest else roots_of rest

# The atoms of the one-literal input clauses, for `root_first` (#1024), in
# round 1 only (`None` in any other): an array as long as the atoms and a
# walk of the clauses, a unit each, charged before.
record Rooting
    units~Option (Array Bool)
    left~Nat
    done~Bool

fn rooting round clauses count budget -> r : round~Nat, clauses~List (List Nat), count~Nat, budget~Nat, r~Rooting,
                                             r.left <= budget
    if round != 1
        Rooting None budget True
    else
        let cost = count + len clauses
        if cost > budget then Rooting None 0 False else Rooting (Some (units_of clauses (array.repeat count False))) (budget - cost) True

# How many terms `ns` have, together.
fn terms_in ns -> r : ns~List lia.Numbered, r~Nat
    match ns
        []        -> 0
        x :: rest -> len x.terms + terms_in rest

# `us` with the atom of each unit clause of `cs` marked (#1024).
fn units_of cs us -> r : cs~List (List Nat), us~Array Bool, r~Array Bool, len r == len us
    match cs
        []        -> us
        c :: rest ->
            match c
                [l] -> units_of rest (if cdcl.var_of l < len us then array.set us (cdcl.var_of l) True else us)
                _   -> units_of rest us

# `xs` reversed onto `ys`: a walk of `xs`. `std.collection.list`'s `reverse_onto`,
# which `std` doesn't export (#1033).
fn onto xs ys -> r : xs~List a, ys~List a, r~List a
    match xs
        []        -> ys
        x :: rest -> onto rest (x :: ys)

# The steps a conflict `ls`, `ks` found among `lits` gives: those giving
# each literal that isn't an atom (`derived`), and the `Linear` step,
# unless `ls` has a literal and its negation (`contradictory`).
fn conflict_steps g lits ls ks budget -> r : g~euf.Egraph, lits~List (Lit, Origin), ls~List Lit, ks~List Nat,
                                             budget~Nat, r~Shared, r.left <= budget
    # Looking for a literal and its negation among `ls`: each literal
    # compared with each after it, at its size.
    let pairs = len ls * (1 + lit_sizes ls)
    if pairs > budget
        Shared [] (Some OutOfWork) 0
    else
        let shared = derived g (origins lits ls) [] (budget - pairs)
        match shared.stop
            Some _ -> shared
            None   -> Shared (shared.steps ++ (if contradictory ls then [] else [Linear ls ks])) None shared.left

# The atoms from `v` on, read, each charged before it is read
# (`reading_atom`).
fn read units atoms sorts values v acc -> r : units~Option (Array Bool), atoms~Array Term, sorts~Array (Option term.Sort),
                                              len sorts == len atoms,
                                              values~Array Bool, v~Nat, v <= len atoms, acc~Read, r~Read, r.left <= acc.left
    decreasing len atoms - v
    if v < len atoms and acc.done
        let t = atoms[v]
        let b = v < len values and values[v]
        let cost = reading_atom t sorts[v]
        let u = match units
            Some us -> v < len us and us[v]
            None    -> False
        if cost > acc.left
            Read [] [] [] 0 False
        else
            let left = acc.left - cost
            let next = if lia.walk t > 1
                Read (LiaLit (Lit b t) Assigned u :: acc.lits) ((2 * v + (if b then 0 else 1)) :: acc.codes) acc.unequal left True
            else
                match integer_sides t sorts[v]
                    Some (x, y) ->
                        if not b
                            Read acc.lits acc.codes ((x, y) :: acc.unequal) left True
                        else if opaque_term x and opaque_term y
                            Read acc.lits acc.codes acc.unequal left True
                        else
                            let both = [LiaLit (Lit True (ge x y)) (Implied (EqGe x y)) u, LiaLit (Lit True (le x y)) (Implied (EqLe x y)) u]
                            Read (both ++ acc.lits) (2 * v :: 2 * v :: acc.codes) acc.unequal left True
                    None        -> Read acc.lits acc.codes acc.unequal left True
            read units atoms sorts values (v + 1) next
    else
        acc

# What reading atom `t` costs, its left side's sort `s` (found when it
# was numbered, `sort_of_sides`): a unit and its walk (`lia.walk`: whether
# it is a comparison); for an equality, two units, and if its sides are
# `Int`s, for each, whether it is one term to arithmetic (`opaque_term`:
# `cert.sum_of`, `lia.made_sum`, and a comparison of the side with
# itself, its size). The cost is found by walks no longer than it.
fn reading_atom t s -> r : t~Term, s~Option term.Sort, r~Nat
    match t
        App (Prim Eq) [x, y] ->
            if s == Some term.Int then 2 + term.size x + term.size y + lia.made_sum x + lia.made_sum y else 2
        _                    -> 1 + lia.walk t

# An equality's sides, if they are `Int`s, given its left side's sort `s`.
fn integer_sides t s -> r : t~Term, s~Option term.Sort, r~Option (Term, Term)
    match t
        App (Prim Eq) [x, y] -> if s == Some term.Int then Some (x, y) else None
        _                    -> None

# Whether `t` is one term to arithmetic (`cert.sum_of`).
fn opaque_term t -> r : t~Term, r~Bool
    cert.sum_of t == ([(t, 1)], 0)

fn le a b -> t : a~Term, b~Term, t~Term
    App (Prim term.Le) [a, b]

fn ge a b -> t : a~Term, b~Term, t~Term
    App (Prim term.Ge) [a, b]

# The literals' constraints made and their opaque terms added, within the
# work left.
record Opaque
    graph~euf.Egraph
    numbered~List lia.Numbered
    # Those of `numbered` from root literals, in order (#1024).
    rooted~List lia.Numbered
    # For each of `numbered`, whether it is new since the last pass; how
    # many are, and how many `numbered` are.
    flags~List Bool
    new~Nat
    given~Nat
    terms~List (Term, Nat)
    left~Nat
    done~Bool

# Each literal's constraint (`cert.constraints`), its opaque terms added
# to `g` and numbered by it (`lia.Numbered`), with its flag of `cs` (one
# per literal of `ls`, in order: whether it is new), how many are new and
# how many there are, and each occurrence of an opaque term with its
# number, in order; those of root literals also apart. Charged before
# each: a unit and making the constraint (`lia.made`), then adding its
# opaque terms (`adding_cost`).
fn opaque g ls cs ns rooted fs new given acc budget -> r : g~euf.Egraph, ls~List LiaLit, cs~List Bool, ns~List lia.Numbered,
                                                           rooted~List lia.Numbered, fs~List Bool, new~Nat, given~Nat,
                                                           acc~List (Term, Nat), budget~Nat, r~Opaque, r.left <= budget
    match ls
        []        -> Opaque g (list.reverse ns) (list.reverse rooted) (list.reverse fs) new given (list.reverse acc) budget True
        e :: rest ->
            let l = e.lit
            let (flag, more_cs) = match cs
                c :: others -> (c, others)
                []          -> (False, [])
            let making = 1 + lia.made l.atom
            if making > budget
                Opaque g [] [] [] 0 0 [] 0 False
            else
                match cert.constraints l
                    Some [k] ->
                        let adding = adding_cost g (list.map (\(t, _) -> t) k.terms)
                        if making + adding > budget
                            Opaque g [] [] [] 0 0 [] 0 False
                        else
                            let (g1, ts, more) = added g k.terms [] acc
                            let x = lia.Numbered l ts k.bound
                            let rooted1 = if e.root then x :: rooted else rooted
                            opaque g1 rest more_cs (x :: ns) rooted1 (flag :: fs) (if flag then new + 1 else new) (given + 1) more (budget - making - adding)
                    _        -> opaque g rest more_cs ns rooted fs new given acc (budget - making)

# What `euf.add` costs on `ts`, one after another: their sizes (it walks
# each), and for each leaf it reaches (a `let` or a `lambda`, as a whole,
# through applications), a comparison with every leaf the e-graph has
# then (`euf.find_leaf`), each at most the reached leaf's size. With `s`
# the reached leaves' sizes summed and `m` how many, the e-graph has at
# most `euf.leaf_count g + m` leaves at each: `s (euf.leaf_count g + m)`.
fn adding_cost g ts -> r : g~euf.Egraph, ts~List Term, r~Nat
    term.sizes ts + adding_leaves g ts

# `adding_cost g [t]`, `n` being `t`'s size, known already.
fn adding_sized g t n -> r : g~euf.Egraph, t~Term, n~Nat, r~Nat
    n + adding_leaves g [t]

# `adding_cost`'s comparisons of leaves, without the sizes.
fn adding_leaves g ts -> r : g~euf.Egraph, ts~List Term, r~Nat
    let (s, m) = leaves_in ts (0, 0)
    if m == 0 then 0 else s * (euf.leaf_count g + m)

# What `euf.lookup` costs on each of `ts`: as `adding_cost`, but it adds
# no leaf: `s (euf.leaf_count g)`.
fn lookup_cost g ts -> r : g~euf.Egraph, ts~List Term, r~Nat
    let (s, m) = leaves_in ts (0, 0)
    term.sizes ts + (if m == 0 then 0 else s * euf.leaf_count g)

# The leaves `euf.add` and `euf.lookup` reach in `ts` (through
# applications: a `let`, a `lambda` or a variable, as a whole): their
# sizes summed and how many, added to `acc`.
fn leaves_in ts acc -> r : ts~List Term, acc~(Nat, Nat), r~(Nat, Nat)
    match ts
        []        -> acc
        t :: rest ->
            let more = match t
                App _ args -> leaves_in args acc
                _          ->
                    let (s, m) = acc
                    (s + term.size t, m + 1)
            leaves_in rest more

fn added g ts nums acc -> r : g~euf.Egraph, ts~List (Term, Int), nums~List (Nat, Int), acc~List (Term, Nat),
                              r~(euf.Egraph, List (Nat, Int), List (Term, Nat))
    match ts
        []             -> (g, list.reverse nums, acc)
        (t, j) :: rest ->
            let (g1, k) = euf.add g t
            added g1 rest ((k, j) :: nums) ((t, k) :: acc)

# The sizes of the class literals `class_lits` makes from `pairs`: two
# per pair, each a comparison of its two terms.
fn pair_sizes pairs -> r : pairs~List (Term, Nat, Term, Nat), r~Nat
    match pairs
        []                   -> 0
        (t, _, u, _) :: rest -> 2 * (1 + term.size t + term.size u) + pair_sizes rest

# The literals' sizes summed (`term.size` of each atom).
fn sizes_of ls -> r : ls~List (Lit, Origin), r~Nat
    match ls
        []             -> 0
        (l, _) :: rest -> term.size l.atom + sizes_of rest

# The constraints of `class_lits`' literals, in the same order: `t <= u` is
# `t - u <= 0`, `t >= u` is `u - t <= 0`.
fn class_numbered pairs -> r : pairs~List (Term, Nat, Term, Nat), r~List lia.Numbered
    match pairs
        []                   -> []
        (t, k, u, l) :: rest ->
            let both = [lia.Numbered (Lit True (le t u)) [(k, 1), (l, -1)] 0, lia.Numbered (Lit True (ge t u)) [(l, 1), (k, -1)] 0]
            both ++ class_numbered rest

# Constraints with their terms numbered again: how many numbers there
# are, how many constraints, and how many terms they have (counted in the
# walk that numbers them).
record Renumbered
    numbered~List lia.Numbered
    count~Nat
    constraints~Nat
    terms~Nat

# The constraints with their terms numbered again from `next`, in the
# order met, through `index` (the e-graph's numbers to the new ones); `acc`
# those so far (the last first, `m` of them, with `k` terms).
fn renumbered ns index next acc m k -> r : ns~List lia.Numbered, index~Array (Option Nat), next~Nat, acc~List lia.Numbered,
                                           m~Nat, k~Nat, r~Renumbered
    match ns
        []        -> Renumbered (list.reverse acc) next m k
        x :: rest ->
            let (ts, index1, next1, k1) = renumber_terms x.terms index next [] k
            renumbered rest index1 next1 (lia.Numbered x.lit ts x.bound :: acc) (m + 1) k1

fn renumber_terms ts index next acc k -> r : ts~List (Nat, Int), index~Array (Option Nat), next~Nat, acc~List (Nat, Int), k~Nat,
                                             r~(List (Nat, Int), Array (Option Nat), Nat, Nat)
    match ts
        []             -> (list.reverse acc, index, next, k)
        (t, j) :: rest ->
            if t < len index
                match index[t]
                    Some i -> renumber_terms rest index next ((i, j) :: acc) (k + 1)
                    None   -> renumber_terms rest (array.set index t (Some next)) (next + 1) ((next, j) :: acc) (k + 1)
            else
                # Not expected: every number is the e-graph's. Kept apart.
                renumber_terms rest index (next + 1) ((next, j) :: acc) (k + 1)

# The classes of the opaque terms: for each class with more than one, its
# first term and each other (`pairs`), and, by number, which terms are in
# a class with one of them (`marked`, indexed by `euf.find`).
record Classes
    pairs~List (Term, Nat, Term, Nat)
    marked~Array (Option (Term, Nat))

fn classes g ts -> r : g~euf.Egraph, ts~List (Term, Nat), r~Classes
    let n = euf.size g
    grouped g ts (array.repeat n False) [] (array.repeat n None)

# The arrays are arguments of their own, not a record's fields, so that
# `array.set` updates them in place: nothing else refers to them.
fn grouped g ts seen pairs marked -> r : g~euf.Egraph, ts~List (Term, Nat), seen~Array Bool,
                                         pairs~List (Term, Nat, Term, Nat), marked~Array (Option (Term, Nat)), r~Classes
    match ts
        []             -> Classes (list.reverse pairs) marked
        (u, l) :: rest ->
            let root = euf.find g l
            if l >= len seen or root >= len marked or seen[l]
                grouped g rest seen pairs marked
            else
                let now = array.set seen l True
                match marked[root]
                    Some (t, k) -> grouped g rest now ((t, k, u, l) :: pairs) marked
                    None        -> grouped g rest now pairs (array.set marked root (Some (u, l)))

fn class_lits pairs -> r : pairs~List (Term, Nat, Term, Nat), r~List (Lit, Origin)
    match pairs
        []                   -> []
        (t, k, u, l) :: rest -> (Lit True (le t u), Class k l (EqLe t u)) :: (Lit True (ge t u), Class k l (EqGe t u))
                                    :: class_lits rest

fn lit_sizes ls -> r : ls~List Lit, r~Nat
    match ls
        []        -> 0
        l :: rest -> term.size l.atom + lit_sizes rest

# The origins of `ls`, the literals of a conflict: `lia` keeps the order
# of the literals given, so each is the first of those left that is it.
fn origins lits ls -> r : lits~List (Lit, Origin), ls~List Lit, r~List Origin
    match (lits, ls)
        ((l, o) :: rest, m :: more) -> if l == m then o :: origins rest more else origins rest ls
        _                           -> []

# Whether `ls` has a literal and its negation: then the steps giving the
# one that isn't an atom rule the assignment out by themselves, and the
# `Linear` step's clause would hold anyway.
fn contradictory ls -> r : ls~List Lit, r~Bool
    match ls
        []        -> False
        l :: rest -> contains rest (Lit (not l.pos) l.atom) or contradictory rest

record Shared
    steps~List Step
    stop~Option GiveUp
    left~Nat

# The steps giving each literal of `os` that isn't an atom: its `EqLe` or
# `EqGe`, after the e-graph's explanation of its equality for a class's.
fn derived g os steps budget -> r : g~euf.Egraph, os~List Origin, steps~List Step, budget~Nat, r~Shared,
                                    r.left <= budget
    match os
        []                  -> Shared (list.reverse steps) None budget
        Assigned :: rest    -> derived g rest steps budget
        Implied s :: rest   -> derived g rest (s :: steps) budget
        Class k l s :: rest ->
            match euf.explain g k l budget
                Some e ->
                    match e.ended
                        Whole  -> derived g rest ((s :: list.reverse e.steps) ++ steps) e.left
                        Short  -> Shared [] (Some (Unsupported "an explanation of an equality ran out of fuel")) e.left
                        NoWork -> Shared [] (Some OutOfWork) 0
                None   -> Shared [] (Some (Unsupported "two terms the e-graph put in one class have no explanation")) budget

record Splits
    steps~List Step
    left~Nat
    done~Bool

# `Split a b` for each equality `(a, b)` assigned false that arithmetic
# may refute (`may_equal`): `a - b` collected (`cert.collect`), its terms'
# coefficients summed by e-graph class, has every class whose sum isn't 0
# marked (with a term of the literals given to `lia`), or, where every sum
# is 0, the constant 0; within `budget`. Where every sum is 0 and the
# constant isn't, the equality is false whatever the values; where a class
# whose sum isn't 0 isn't marked, nothing arithmetic has bounds it. Terms
# whose sums cancel in a class no literal has are connected by the class
# literals once the `Split`'s `<` is assigned (`classes`).
fn splits g marked eqs acc budget -> r : g~euf.Egraph, marked~Array (Option (Term, Nat)), eqs~List (Term, Term),
                                         acc~List Step, budget~Nat, r~Splits, r.left <= budget
    match eqs
        []             -> Splits (list.reverse acc) budget True
        (a, b) :: rest ->
            # `a - b` made (`lia.made_sum`), its terms collected (each
            # compared with those before it, at most their sizes), and its
            # opaque terms looked up (`lookup_cost`: no more than looking up
            # `a` and `b`); then per term the classes before it (`by_class`).
            let d = App (Prim term.Sub) [a, b]
            let cost = 1 + lia.made_sum d + lia.terms_sum d * (1 + term.size d) + lookup_cost g [a, b]
            if cost > budget
                Splits [] 0 False
            else
                let k = cert.at_most a b 0
                let ts = nonzero_terms (cert.collect k.terms [])
                let summing = len ts * len ts
                if summing > budget - cost
                    Splits [] 0 False
                else
                    let wanted = may_equal g marked k.bound ts
                    splits g marked rest (if wanted then Split a b :: acc else acc) (budget - cost - summing)

# Whether arithmetic may make two terms equal whose difference is `ts`
# (collected, no coefficient 0) plus `bound`: `ts`' coefficients summed by
# class (`by_class`), every class whose sum isn't 0 is marked, or, where
# every sum is 0, `bound` is 0. False if a term isn't in the e-graph.
fn may_equal g marked bound ts -> r : g~euf.Egraph, marked~Array (Option (Term, Nat)), bound~Int, ts~List (Term, Int), r~Bool
    match by_class g ts []
        Some cs ->
            let live = nonzero_classes cs
            if live == [] then bound == 0 else list.all (\c -> c < len marked and marked[c] != None) live
        None    -> False

# ── Equalities arithmetic implies ───────────────────────────────────────────
# Where `lia` finds no conflict and nothing else is new, the pairs of
# arguments it may make equal, and whether it does. Two applications of one
# head (a function, a constructor, a selector, a tester, a constant array,
# or an operation other than `+`, `-`, a comparison, `=`, a connective and
# `ite`; a product only where it is one term to arithmetic), in different
# classes, give their arguments at each position where they are in different
# classes, if at every such position arithmetic may make them equal: `a - b`
# collected, its terms' coefficients summed by class, has each class whose
# sum isn't 0 marked (with a term of the literals), or, where every sum is
# 0, the constant 0. Only then can those equalities make the two
# applications congruent. Of the operations left out, arithmetic sees
# through `+`, `-` and the comparisons, and `ite` terms are their branches
# (`term_steps`); `=` and the connectives are the search's, but under
# another application (`(q (= x u))`) their arguments aren't paired, a gap
# (`implied_excluded_head`). A pair is kept once, by its sides' classes
# either way round. Each pair `(a, b)` is probed: `lia` on `a < b` and the
# constraints connected to its terms (`component`), then on them and `b <
# a`. A term of `a - b` that no literal has is connected through its class:
# the literals `t <= u` and `t >= u` of the class's first term `t` of the
# literals and it, or, in a class no literal has, of the first of `a - b`'s
# terms in it and it (their origin `Class`, as `classes` makes). Where both
# conflict, each using the probed literal, its steps are `Split a b` and
# both conflicts' (`conflict_steps`: the `Linear` step, unless the conflict
# is a literal and its negation, and those giving the literals that aren't
# atoms), whose clauses give `(= a b)` by unit propagation; nothing more is
# trusted.
#
# Charged before each (but the links a union-find follows, charged after the
# walk that counts them, `root_of`): the table of `heads_of`, and per node
# of the e-graph a unit, the groups in its bucket and what `worth_pairing`
# costs, then a unit per bucket and per group; the table of classes kept
# (`seen`, a unit per node); per pair of applications a unit; per position a
# unit, and where its arguments are in different classes, a unit and the
# classes kept with the lower-numbered of the two, and for a pair not kept
# before, collecting `a - b` (as `splits` charges it), looking up its terms
# and per term the classes before it (`positions`); per pair given, a unit
# and the classes kept with the lower-numbered of its two (`kept_new`).
# Once, if there is a pair: matching the constraints to their literals (a
# unit per literal and its size), marking their terms (the table, a unit per
# term), and their components: the union-find's tables (two units per node),
# joining each constraint's terms (per term after the first, a unit for each
# root and the links followed), and the groups (a unit per node, and per
# constraint a unit and the links followed) (`basis`). Per pair: making
# `a < b`'s constraint and looking up its terms, and per term the classes
# before it; the constraints connected to its terms (`component`: per term a
# unit, the links followed, charged after the walk that counts them, and the
# roots found before it, and per root a unit and per constraint of its group
# a unit and its terms); whether each of its terms has both signs among them
# (the tables, a unit per node, and a unit per term); numbering them and
# `a < b` again, once (as `changed_first`), and for `b < a`, replacing the
# last (a unit per constraint); per side, `lia` within the work left (it
# charges its own), and for a conflict, looking for the probed literal among
# its literals (a unit and the literal's size per literal), matching them to
# their origins (a unit per literal given and its size) and `conflict_steps`
# (it charges its own).
record Probed
    steps~List Step
    stop~Option GiveUp
    left~Nat

fn implied g marked lits ns budget -> r : g~euf.Egraph, marked~Array (Option (Term, Nat)), lits~List (Lit, Origin),
                                          ns~List lia.Numbered, budget~Nat, r~Probed, r.left <= budget
    let h = heads_of g budget
    if not h.done
        Probed [] (Some OutOfWork) 0
    else
        let c = if euf.size g > h.left
            Pairs [] (array.repeat 0 []) 0 False
        else
            pairs_in g marked h.groups (array.repeat (euf.size g) []) [] (h.left - euf.size g)
        if not c.done
            Probed [] (Some OutOfWork) 0
        else if c.pairs == []
            Probed [] None c.left
        else
            let b = basis g ns lits c.left
            if not b.done then Probed [] (Some OutOfWork) 0 else probe_all g marked b c.pairs [] b.left

# Whether arguments under `h` are worth a pair: not under an operation
# arithmetic or another pass sees through.
fn congruent_head h -> r : h~Head, r~Bool
    match h
        Prim op   ->
            not (op == term.Add or op == term.Sub or op == term.Neg or op == term.Lt or op == term.Le or op == term.Gt
                 or op == term.Ge or op == term.Eq or op == term.Not or op == term.And or op == term.Or
                 or op == term.Implies or op == term.Ite)
        Num _     -> False
        Boolean _ -> False
        _         -> True

# Whether application `t` of head `h` is worth a pair: `congruent_head`,
# and a product only where arithmetic doesn't see it as a constant times a
# sum (`opaque_term`: `(* 2 x)` is `2x` to it).
fn worth_pairing h t -> r : h~Head, t~Term, r~Bool
    congruent_head h and (h != Prim term.Mul or opaque_term t)

# What `worth_pairing` costs: a unit, and for a product, `opaque_term`'s
# `cert.sum_of` (`lia.made_sum`) and its comparison with `t` (`t`'s size),
# as `reading_atom` charges it.
fn pairing_cost h t -> r : h~Head, t~Term, r~Nat
    if h == Prim term.Mul then 1 + lia.made_sum t + term.size t else 1

# The applications with arguments, by head: each node and its arguments'
# nodes.
record Heads
    groups~List (Head, List (Nat, List Nat))
    left~Nat
    done~Bool

# The applications worth a pair (`worth_pairing`), put with those of their
# head: in a table by `head_hash`, one bucket per node, then its buckets'
# groups in order. Per node a unit, the groups in its bucket (each head
# compared), and what `worth_pairing` costs; then a unit per bucket and per
# group.
fn heads_of g budget -> r : g~euf.Egraph, budget~Nat, r~Heads, r.left <= budget
    let n = euf.size g
    let table = n + 1
    if table > budget
        Heads [] 0 False
    else
        let b = bucketed g 0 (array.repeat table []) 0 (budget - table)
        if not b.done or table + b.groups > b.left
            Heads [] 0 False
        else
            Heads (gathered_groups b.buckets 0 []) (b.left - table - b.groups) True

record Bucketed
    buckets~Array (List (Head, List (Nat, List Nat)))
    groups~Nat
    left~Nat
    done~Bool

fn bucketed g k buckets groups budget -> r : g~euf.Egraph, k~Nat, buckets~Array (List (Head, List (Nat, List Nat))),
                                             len buckets >= 1, groups~Nat, budget~Nat, r~Bucketed, r.left <= budget
    decreasing if k < euf.size g then euf.size g - k else 0
    if k < euf.size g
        let t = euf.term_of g k
        match (t, euf.args_of g k)
            (App h _, Some args) ->
                let i = head_hash h % len buckets
                let here = buckets[i]
                let cost = 1 + len here + pairing_cost h t
                if cost > budget
                    Bucketed buckets 0 0 False
                else if args != [] and worth_pairing h t
                    let fresh = not (list.any (\(h2, _) -> h2 == h) here)
                    let more = if fresh then groups + 1 else groups
                    bucketed g (k + 1) (array.set buckets i (group_into here h (k, args))) more (budget - cost)
                else
                    bucketed g (k + 1) buckets groups (budget - cost)
            _                    ->
                if budget == 0 then Bucketed buckets 0 0 False else bucketed g (k + 1) buckets groups (budget - 1)
    else
        Bucketed buckets groups budget True

# The groups of `buckets` from `i` on, after `acc`.
fn gathered_groups buckets i acc -> r : buckets~Array (List (Head, List (Nat, List Nat))), i~Nat,
                                        acc~List (Head, List (Nat, List Nat)), r~List (Head, List (Nat, List Nat))
    decreasing if i < len buckets then len buckets - i else 0
    if i < len buckets then gathered_groups buckets (i + 1) (onto buckets[i] acc) else list.reverse acc

fn group_into acc h x -> r : acc~List (Head, List (Nat, List Nat)), h~Head, x~(Nat, List Nat), r~List (Head, List (Nat, List Nat))
    match acc
        []               -> [(h, [x])]
        (h2, xs) :: rest -> if h2 == h then (h2, x :: xs) :: rest else (h2, xs) :: group_into rest h x

# The pairs kept, and for each class (by `euf.find`), the classes it was
# kept with (`seen`).
record Pairs
    pairs~List (Term, Term)
    seen~Array (List Nat)
    left~Nat
    done~Bool

# The pairs of each group's applications, two by two, each kept once.
fn pairs_in g marked groups seen acc budget -> r : g~euf.Egraph, marked~Array (Option (Term, Nat)),
                                                   groups~List (Head, List (Nat, List Nat)), seen~Array (List Nat),
                                                   acc~List (Term, Term), budget~Nat, r~Pairs, r.left <= budget
    match groups
        []              -> Pairs (list.reverse acc) seen budget True
        (_, xs) :: rest ->
            let p = pairs_among g marked xs seen acc budget
            if p.done then pairs_in g marked rest p.seen p.pairs p.left else Pairs [] (array.repeat 0 []) 0 False

fn pairs_among g marked xs seen acc budget -> r : g~euf.Egraph, marked~Array (Option (Term, Nat)), xs~List (Nat, List Nat),
                                                  seen~Array (List Nat), acc~List (Term, Term), budget~Nat, r~Pairs,
                                                  r.left <= budget
    match xs
        []             -> Pairs acc seen budget True
        (k, a) :: rest ->
            let p = pairs_with g marked k a rest seen acc budget
            if p.done then pairs_among g marked rest p.seen p.pairs p.left else Pairs [] (array.repeat 0 []) 0 False

# Application `k`, its arguments `a`, with each of `ys` not in its class.
fn pairs_with g marked k a ys seen acc budget -> r : g~euf.Egraph, marked~Array (Option (Term, Nat)), k~Nat, a~List Nat,
                                                     ys~List (Nat, List Nat), seen~Array (List Nat), acc~List (Term, Term),
                                                     budget~Nat, r~Pairs, r.left <= budget
    match ys
        []             -> Pairs acc seen budget True
        (l, b) :: rest ->
            if budget == 0
                Pairs [] (array.repeat 0 []) 0 False
            else if euf.find g k == euf.find g l
                pairs_with g marked k a rest seen acc (budget - 1)
            else
                let p = positions g marked seen a b [] True (budget - 1)
                if not p.done
                    Pairs [] (array.repeat 0 []) 0 False
                else
                    let kept = if p.all then kept_new p.pairs seen acc p.left else Pairs acc seen p.left True
                    if kept.done then pairs_with g marked k a rest kept.seen kept.pairs kept.left else Pairs [] (array.repeat 0 []) 0 False

record Positions
    pairs~List (Term, Term, Nat, Nat)
    all~Bool
    left~Nat
    done~Bool

# The pairs of arguments of `xs` and `ys` (one application's and
# another's) at the positions where they are in different classes, each
# arithmetic may make equal, with their classes, and whether every such
# position gave one. A pair of classes kept before (`seen`) is one, and
# isn't given again: looking for it costs a unit and the classes kept with
# its first. Else `a - b` collected (as `splits` charges it), then its
# terms' coefficients summed by class (`by_class`: looking up each term,
# and per term the classes before it); it is one if `may_equal`, as for
# `splits`.
fn positions g marked seen xs ys acc all budget -> r : g~euf.Egraph, marked~Array (Option (Term, Nat)), seen~Array (List Nat),
                                                       xs~List Nat, ys~List Nat, acc~List (Term, Term, Nat, Nat), all~Bool,
                                                       budget~Nat, r~Positions, r.left <= budget
    match (xs, ys)
        (x :: xr, y :: yr) ->
            if budget == 0
                Positions [] False 0 False
            else if euf.find g x == euf.find g y
                positions g marked seen xr yr acc all (budget - 1)
            else
                let i = euf.find g x
                let j = euf.find g y
                let lo = if i < j then i else j
                let hi = if i < j then j else i
                let with = if lo < len seen then seen[lo] else []
                let looking = 1 + len with
                if looking > budget
                    Positions [] False 0 False
                else if contains with hi
                    positions g marked seen xr yr acc all (budget - looking)
                else
                    let a = euf.term_of g x
                    let b = euf.term_of g y
                    let d = App (Prim term.Sub) [a, b]
                    let cost = lia.made_sum d + lia.terms_sum d * (1 + term.size d)
                    if cost > budget - looking
                        Positions [] False 0 False
                    else
                        let k = cert.at_most a b 0
                        let ts = nonzero_terms (cert.collect k.terms [])
                        let n = len ts
                        let summing = lookup_cost g (list.map (\(t, _) -> t) ts) + n * n
                        if summing > budget - looking - cost
                            Positions [] False 0 False
                        else
                            let wanted = may_equal g marked k.bound ts
                            let acc1 = if wanted then (a, b, i, j) :: acc else acc
                            positions g marked seen xr yr acc1 (all and wanted) (budget - looking - cost - summing)
        _                  -> Positions acc all budget True

# `ts`' coefficients summed by class (`euf.find` of each term), after
# `acc`; none if a term isn't in the e-graph. A fold that stops at the
# first `None`, which `std.collection.list` doesn't have.
fn by_class g ts acc -> r : g~euf.Egraph, ts~List (Term, Int), acc~List (Nat, Int), r~Option (List (Nat, Int))
    match ts
        []             -> Some acc
        (t, j) :: rest ->
            match euf.lookup g t
                Some n -> by_class g rest (add_class acc (euf.find g n) j)
                None   -> None

# `acc` with `j` added to class `c`'s sum (at the end if it has none), as
# `cert.add_to` does for terms: an update in a list of pairs (#787).
fn add_class acc c j -> r : acc~List (Nat, Int), c~Nat, j~Int, r~List (Nat, Int)
    match acc
        []             -> [(c, j)]
        (d, k) :: rest -> if d == c then (d, k + j) :: rest else (d, k) :: add_class rest c j

# The classes whose sum isn't 0: a filter and a map (#805).
fn nonzero_classes cs -> r : cs~List (Nat, Int), r~List Nat
    match cs
        []             -> []
        (c, k) :: rest -> if k == 0 then nonzero_classes rest else c :: nonzero_classes rest

# `ps` put before `acc`, each whose classes `seen` hasn't either way round;
# per pair, a unit and the classes kept with the lower-numbered of its two
# (`seen` is indexed by it).
fn kept_new ps seen acc budget -> r : ps~List (Term, Term, Nat, Nat), seen~Array (List Nat), acc~List (Term, Term), budget~Nat,
                                      r~Pairs, r.left <= budget
    match ps
        []                   -> Pairs acc seen budget True
        (a, b, i, j) :: rest ->
            let lo = if i < j then i else j
            let hi = if i < j then j else i
            if lo >= len seen
                # Not expected: every class is below the e-graph's size. Kept,
                # as `positions` treats it as not kept before.
                if budget == 0 then Pairs [] (array.repeat 0 []) 0 False else kept_new rest seen ((a, b) :: acc) (budget - 1)
            else
                let with = seen[lo]
                let cost = 1 + len with
                if cost > budget
                    Pairs [] (array.repeat 0 []) 0 False
                else if contains with hi
                    kept_new rest seen acc (budget - cost)
                else
                    kept_new rest (array.set seen lo (hi :: with)) ((a, b) :: acc) (budget - cost)

# What probing needs of the constraints given to `lia`, once per round:
# the e-graph's nodes that are their terms (`nodes`), and their
# components, the constraints sharing terms, transitively: a union-find
# over the nodes (`parent`), and each constraint, with its literal's
# origin, kept by its root (`groups`).
record Basis
    nodes~Array Bool
    parent~Array Nat
    groups~Array (List (lia.Numbered, Origin))
    left~Nat
    done~Bool

# `ns` matched to the literals `lits` they were made from (in order: a
# literal without a constraint has none), their terms marked, and their
# components. Charged before each: a unit per literal and its size; the
# table of nodes and a unit per term; the union-find's tables (two units
# per node); joining each constraint's terms (`joined_all`); the groups'
# table (a unit per node) and putting each constraint in its root's
# (`by_component`).
fn basis g ns lits budget -> r : g~euf.Egraph, ns~List lia.Numbered, lits~List (Lit, Origin), budget~Nat, r~Basis,
                                 r.left <= budget
    let n = euf.size g
    let matching = len lits + sizes_of lits
    let marking = n + terms_in ns
    if matching + marking + 3 * n > budget
        Basis (array.repeat 0 False) (array.repeat 0 0) (array.repeat 0 []) 0 False
    else
        let paired = with_origins ns lits []
        let nodes = nodes_of ns (array.repeat n False)
        let j = joined_all paired (array.init n (\i -> i)) (array.repeat n 0) (budget - matching - marking - 3 * n)
        if not j.done
            Basis (array.repeat 0 False) (array.repeat 0 0) (array.repeat 0 []) 0 False
        else
            let c = by_component paired j.parent (array.repeat n []) j.left
            if not c.done
                Basis (array.repeat 0 False) (array.repeat 0 0) (array.repeat 0 []) 0 False
            else
                Basis nodes j.parent c.groups c.left True

# The root of node `i`'s component in `parent`, and how many links were
# followed (at most `fuel`).
fn root_of parent i fuel -> r : parent~Array Nat, i~Nat, fuel~Nat, r~(Nat, Nat)
    decreasing fuel
    if fuel == 0 or i >= len parent
        (i, 0)
    else
        let p = parent[i]
        if p == i
            (i, 0)
        else
            let (q, k) = root_of parent p (fuel - 1)
            (q, k + 1)

record Joined
    parent~Array Nat
    rank~Array Nat
    left~Nat
    done~Bool

# Each constraint's terms joined into one component (`joined_terms`).
fn joined_all xs parent rank budget -> r : xs~List (lia.Numbered, Origin), parent~Array Nat, rank~Array Nat, budget~Nat,
                                           r~Joined, r.left <= budget
    match xs
        []             -> Joined parent rank budget True
        (x, _) :: rest ->
            match x.terms
                []             -> joined_all rest parent rank budget
                (t, _) :: more ->
                    let j = joined_terms t more parent rank budget
                    if j.done then joined_all rest j.parent j.rank j.left else Joined parent rank 0 False

# Node `t` joined with each of `ts`: their roots found (a unit each and
# the links followed, charged after the walk that counts them) and, if
# they differ, the lower-ranked put under the other.
fn joined_terms t ts parent rank budget -> r : t~Nat, ts~List (Nat, Int), parent~Array Nat, rank~Array Nat, budget~Nat,
                                               r~Joined, r.left <= budget
    match ts
        []             -> Joined parent rank budget True
        (u, _) :: rest ->
            let (a, i) = root_of parent t (len parent)
            let (b, k) = root_of parent u (len parent)
            let cost = 2 + i + k
            if cost > budget
                Joined parent rank 0 False
            else if a == b or a >= len parent or b >= len parent or a >= len rank or b >= len rank
                joined_terms t rest parent rank (budget - cost)
            else if rank[a] < rank[b]
                joined_terms t rest (array.set parent a b) rank (budget - cost)
            else if rank[b] < rank[a]
                joined_terms t rest (array.set parent b a) rank (budget - cost)
            else
                let higher = rank[a] + 1
                joined_terms t rest (array.set parent b a) (array.set rank a higher) (budget - cost)

record Grouped
    groups~Array (List (lia.Numbered, Origin))
    left~Nat
    done~Bool

# Each constraint put in its root's group: a unit and the links followed.
# One without terms is left out: arithmetic found the literals consistent,
# so its bound isn't negative, and it adds nothing to a conflict.
fn by_component xs parent groups budget -> r : xs~List (lia.Numbered, Origin), parent~Array Nat,
                                               groups~Array (List (lia.Numbered, Origin)), budget~Nat, r~Grouped, r.left <= budget
    match xs
        []             -> Grouped groups budget True
        (x, o) :: rest ->
            match x.terms
                []          -> by_component rest parent groups budget
                (t, _) :: _ ->
                    let (a, i) = root_of parent t (len parent)
                    if 1 + i > budget
                        Grouped groups 0 False
                    else if a < len groups
                        let here = groups[a]
                        by_component rest parent (array.set groups a ((x, o) :: here)) (budget - 1 - i)
                    else
                        by_component rest parent groups (budget - 1 - i)

fn with_origins ns lits acc -> r : ns~List lia.Numbered, lits~List (Lit, Origin), acc~List (lia.Numbered, Origin),
                                   r~List (lia.Numbered, Origin)
    match (ns, lits)
        (x :: rest, (l, o) :: more) -> if l == x.lit then with_origins rest more ((x, o) :: acc) else with_origins ns more acc
        _                           -> list.reverse acc

fn nodes_of ns table -> r : ns~List lia.Numbered, table~Array Bool, r~Array Bool
    match ns
        []        -> table
        x :: rest ->
            let (marked_now, _, _) = mark_terms x.terms table False 0
            nodes_of rest marked_now

# Each pair probed (`probe`), the steps of those arithmetic makes equal;
# `acc` holds those found so far, the last first, each pair's put on it
# in a walk of them (`onto`), so the steps are walked a bounded number of
# times however many pairs there are.
fn probe_all g marked b ps acc budget -> r : g~euf.Egraph, marked~Array (Option (Term, Nat)), b~Basis, ps~List (Term, Term),
                                             acc~List Step, budget~Nat, r~Probed, r.left <= budget
    match ps
        []              -> Probed (list.reverse acc) None budget
        (a, b1) :: rest ->
            let one = probe g marked b a b1 budget
            match one.stop
                Some _ -> one
                None   -> probe_all g marked b rest (onto one.steps acc) one.left

# What a side of a probe found: whether `lia` found a conflict using the
# probed literal, and its steps.
record Side
    found~Bool
    steps~List Step
    stop~Option GiveUp
    left~Nat

fn probe g marked b x y budget -> r : g~euf.Egraph, marked~Array (Option (Term, Nat)), b~Basis, x~Term, y~Term, budget~Nat,
                                      r~Probed, r.left <= budget
    let d = App (Prim term.Sub) [x, y]
    # Collecting `x - y` (as `positions`), then looking up its terms and
    # per term the classes before it (`numbered_by`'s `reps`), each charged
    # before it.
    let collecting = 1 + lia.made_sum d + lia.terms_sum d * (1 + term.size d)
    if collecting > budget
        Probed [] (Some OutOfWork) 0
    else
        let k = cert.at_most x y (-1)
        let ts = nonzero_terms (cert.collect k.terms [])
        let n = len ts
        let making = collecting + lookup_cost g (list.map (\(t, _) -> t) ts) + n * n
        if making > budget
            Probed [] (Some OutOfWork) 0
        else
            match numbered_by g marked b.nodes ts [] [] []
                None              -> Probed [] None (budget - making)
                Some (nts, extra) ->
                    let below = lia.Numbered (Lit True (App (Prim term.Lt) [x, y])) nts k.bound
                    # `y - x <= -1`: `x - y`'s terms negated, and its bound, as
                    # `cert.at_most y x (-1)` makes it, `-2` less `k`'s.
                    let above = lia.Numbered (Lit True (App (Prim term.Lt) [y, x])) (list.map (\(i, j) -> (i, 0 - j)) nts) (-2 - k.bound)
                    let c = component b (class_numbered extra) nts (budget - making)
                    if not c.done
                        Probed [] (Some OutOfWork) 0
                    else
                        let others = c.list ++ with_class extra
                        # Each term of `x - y` needs a constraint with it of
                        # each sign among the others, or neither side can
                        # conflict: the signs' tables (a unit per node) and a
                        # unit per term of the others.
                        let signing = euf.size g + c.terms
                        if signing > c.left
                            Probed [] (Some OutOfWork) 0
                        else if not (both_signs nts (signs_of others (array.repeat (euf.size g) False) (array.repeat (euf.size g) False)))
                            Probed [] None (c.left - signing)
                        else
                            # `others` and `x < y` numbered again, once (as
                            # `changed_first`: a unit per node of the table,
                            # per constraint and per term); `y < x` replaces
                            # the last, a walk of them.
                            let numbering = euf.size g + len others + 1 + c.terms
                            if numbering > c.left - signing
                                Probed [] (Some OutOfWork) 0
                            else
                                let sub = renumbered (list.map (\(o, _) -> o) others ++ [below]) (array.repeat (euf.size g) None) 0 [] 0 0
                                let first = side g others sub.numbered sub.count below (c.left - signing - numbering)
                                match first.stop
                                    Some why -> Probed [] (Some why) first.left
                                    None     ->
                                        if not first.found
                                            Probed [] None first.left
                                        else
                                            let swapping = 1 + len others
                                            if swapping > first.left
                                                Probed [] (Some OutOfWork) 0
                                            else
                                                let second = side g others (negate_last sub.numbered above) sub.count above (first.left - swapping)
                                                match second.stop
                                                    Some why -> Probed [] (Some why) second.left
                                                    None     -> if second.found then Probed ((Split x y :: first.steps) ++ second.steps) None second.left else Probed [] None second.left

# `ns` with its last constraint's terms negated, for `l`'s literal and
# bound: `y < x` from `x < y`, numbered alike.
fn negate_last ns l -> r : ns~List lia.Numbered, l~lia.Numbered, r~List lia.Numbered
    match ns
        []        -> []
        x :: rest ->
            match rest
                [] -> [lia.Numbered l.lit (list.map (\(i, j) -> (i, 0 - j)) x.terms) l.bound]
                _  -> x :: negate_last rest l

# For each node, whether some constraint of `xs` has it with a positive
# coefficient (`pos`), and with a negative one (`neg`).
fn signs_of xs pos neg -> r : xs~List (lia.Numbered, Origin), pos~Array Bool, neg~Array Bool, r~(Array Bool, Array Bool)
    match xs
        []             -> (pos, neg)
        (x, _) :: rest ->
            let (p, n) = signed x.terms pos neg
            signs_of rest p n

fn signed ts pos neg -> r : ts~List (Nat, Int), pos~Array Bool, neg~Array Bool, r~(Array Bool, Array Bool)
    match ts
        []             -> (pos, neg)
        (i, j) :: rest ->
            if j > 0 and i < len pos
                signed rest (array.set pos i True) neg
            else if j < 0 and i < len neg
                signed rest pos (array.set neg i True)
            else
                signed rest pos neg

# Whether each of `ts`' nodes has both signs in `signs`.
fn both_signs ts signs -> r : ts~List (Nat, Int), signs~(Array Bool, Array Bool), r~Bool
    let (pos, neg) = signs
    list.all (\(i, _) -> i < len pos and pos[i] and i < len neg and neg[i]) ts

# The terms whose coefficient isn't 0, with it: a filter, which
# `std.collection.list` doesn't have (#805).
fn nonzero_terms ts -> r : ts~List (Term, Int), r~List (Term, Int)
    match ts
        []             -> []
        (t, j) :: rest -> if j == 0 then nonzero_terms rest else (t, j) :: nonzero_terms rest

# `ts`' terms numbered by the e-graph, and the class literals' pairs that
# connect them: for a term that no constraint has (`nodes`) in a marked
# class, it and its class's first term of the literals (`marked`); for a
# term in a class no literal has, it and the first of `ts`' terms in its
# class (`reps`, by class), if it isn't that one. None if a term isn't in
# the e-graph.
fn numbered_by g marked nodes ts reps acc extra -> r : g~euf.Egraph, marked~Array (Option (Term, Nat)), nodes~Array Bool,
                                                       ts~List (Term, Int), reps~List (Nat, Term, Nat), acc~List (Nat, Int),
                                                       extra~List (Term, Nat, Term, Nat),
                                                       r~Option (List (Nat, Int), List (Term, Nat, Term, Nat))
    match ts
        []             -> Some (list.reverse acc, list.reverse extra)
        (t, j) :: rest ->
            match euf.lookup g t
                Some n ->
                    let root = euf.find g n
                    let first = if root < len marked then marked[root] else None
                    match first
                        Some (u, m) ->
                            let known = n == m or (n < len nodes and nodes[n])
                            numbered_by g marked nodes rest reps ((n, j) :: acc) (if known then extra else (u, m, t, n) :: extra)
                        None        ->
                            match rep_of reps root
                                Some (u, m) ->
                                    numbered_by g marked nodes rest reps ((n, j) :: acc) (if n == m then extra else (u, m, t, n) :: extra)
                                None        -> numbered_by g marked nodes rest ((root, t, n) :: reps) ((n, j) :: acc) extra
                None   -> None

# The first term of class `c` in `reps`, if it has one: a lookup by the
# first of three, which `std.collection.list.lookup` (of pairs) isn't.
fn rep_of reps c -> r : reps~List (Nat, Term, Nat), c~Nat, r~Option (Term, Nat)
    match reps
        []                -> None
        (d, u, m) :: rest -> if d == c then Some (u, m) else rep_of rest c

# The class literals of `pairs` with their constraints, in order.
fn with_class pairs -> r : pairs~List (Term, Nat, Term, Nat), r~List (lia.Numbered, Origin)
    zip_origins (class_numbered pairs) (class_lits pairs)

# `ns` paired with `lits`' origins, in order: a zip, which
# `std.collection.list` doesn't have (#861).
fn zip_origins ns lits -> r : ns~List lia.Numbered, lits~List (Lit, Origin), r~List (lia.Numbered, Origin)
    match (ns, lits)
        (x :: rest, (_, o) :: more) -> (x, o) :: zip_origins rest more
        _                           -> []

# The constraints of `b` connected to `seeds` (the probed literal's
# terms) and to `extra`'s terms, through the terms they share,
# transitively: the groups of their roots (`b.groups`), and how many terms
# they and `extra` have (for numbering them again). Charged: per term of
# the seeds and of `extra`, a unit, the links followed (after the walk
# that counts them, `root_of`) and the roots found before it
# (`component_roots`); per root, before it, a unit, and per constraint of
# its group a unit and its terms (`groups_of`). The groups are given root
# by root, in the order the roots were found.
record Component
    list~List (lia.Numbered, Origin)
    terms~Nat
    left~Nat
    done~Bool

fn component b extra seeds budget -> r : b~Basis, extra~List lia.Numbered, seeds~List (Nat, Int), budget~Nat,
                                         r~Component, r.left <= budget
    let start_terms = terms_onto extra seeds
    let found = component_roots b.parent start_terms [] budget
    if not found.done
        Component [] 0 0 False
    else
        let c = groups_of b.groups found.roots [] 0 found.left
        if c.done then Component c.list (c.terms + len start_terms) c.left True else Component [] 0 0 False

record Roots
    roots~List Nat
    left~Nat
    done~Bool

fn component_roots parent ts acc budget -> r : parent~Array Nat, ts~List (Nat, Int), acc~List Nat, budget~Nat, r~Roots, r.left <= budget
    match ts
        []             -> Roots acc budget True
        (t, _) :: rest ->
            let (a, i) = root_of parent t (len parent)
            let cost = 1 + i + len acc
            if cost > budget
                Roots [] 0 False
            else
                component_roots parent rest (if contains acc a then acc else a :: acc) (budget - cost)

fn groups_of groups roots acc terms budget -> r : groups~Array (List (lia.Numbered, Origin)), roots~List Nat,
                                                  acc~List (lia.Numbered, Origin), terms~Nat, budget~Nat, r~Component,
                                                  r.left <= budget
    match roots
        []        -> Component acc terms budget True
        a :: rest ->
            let here = if a < len groups then groups[a] else []
            let weight = 1 + group_weight here
            if weight > budget
                Component [] 0 0 False
            else
                groups_of groups rest (onto here acc) (terms + group_terms here) (budget - weight)

# A unit and its terms per constraint of `xs`.
fn group_weight xs -> r : xs~List (lia.Numbered, Origin), r~Nat
    match xs
        []             -> 0
        (x, _) :: rest -> 1 + len x.terms + group_weight rest

fn group_terms xs -> r : xs~List (lia.Numbered, Origin), r~Nat
    match xs
        []             -> 0
        (x, _) :: rest -> len x.terms + group_terms rest

# `ns`' terms before `acc`: a `concat_map`, which `std.collection.list`
# doesn't have (#1363).
fn terms_onto ns acc -> r : ns~List lia.Numbered, acc~List (Nat, Int), r~List (Nat, Int)
    match ns
        []        -> acc
        x :: rest -> x.terms ++ terms_onto rest acc

# One side: `lia` on `ns`, `others`' constraints and `l`'s, numbered
# again (`count` numbers); a conflict that uses `l`
# gives its steps (`conflict_steps`), after looking for `l` among its
# literals (a unit and `l`'s size per literal) and matching them to their
# origins (a unit per literal given and its size). Only the first
# conflict is looked at: `others` without `l` are consistent (arithmetic
# found the literals so, and the class literals only make terms no
# constraint has equal to others), so every conflict uses `l`; one that
# doesn't (not expected) gives nothing, not the next.
fn side g others ns count l budget -> r : g~euf.Egraph, others~List (lia.Numbered, Origin), ns~List lia.Numbered, count~Nat,
                                          l~lia.Numbered, budget~Nat, r~Side, r.left <= budget
    let all = others ++ [(l, Assigned)]
    let found = lia.refute_numbered ns count budget
    match found.found
        Conflict first _ ->
            let looking = len first.lits * (1 + term.size l.lit.atom)
            if looking > found.left
                Side False [] (Some OutOfWork) 0
            else if not (contains first.lits l.lit)
                Side False [] None (found.left - looking)
            else
                let given = list.map (\(x, o) -> (x.lit, o)) all
                let matching = len given + sizes_of given
                if matching > found.left - looking
                    Side False [] (Some OutOfWork) 0
                else
                    let st = conflict_steps g given first.lits first.ks (found.left - looking - matching)
                    Side (st.stop == None) st.steps st.stop st.left
        Feasible         -> Side False [] None found.left
        NoWork           -> Side False [] (Some OutOfWork) 0
        Refused          -> Side False [] (Some (Unsupported "a combination of comparisons `cert.farkas` refuses")) found.left

# ── Datatypes ────────────────────────────────────────────────────────────────
# The datatype steps (#799) an assignment's e-graph calls for, on terms it
# already has. In a class with constructor applications, `t` the first of
# them:
#
# - another, `u`, of a different constructor: `Distinct t u` (the next
#   round's equality check then explains `(= t u)`, which its clause makes
#   false);
# - another, `u`, of the same constructor, whose field `j` is in another
#   class than `t`'s: `Inject t u j`;
# - a selector `(sel_j a)`, `a` in the class: `SelCon t j`, if it is `t`'s
#   constructor's selector (at another, nothing: `wrong_sel`);
# - a tester `(is_l a)`, `a` in the class: `IsCon t l`.
#
# And `Shape x k` for each of `shapes` whose `x` has no constructor
# application in its class and whose tester, if it has one, is true.
#
# Each step's clause goes to the next round's search, whose e-graph then
# has its atoms; their congruences with the terms above (`(sel_j a)` with
# `(sel_j t)`) are equality's. **Why the steps are finitely many:**
# `SelCon`, `IsCon`, `Distinct` and `Inject` take a constructor
# application and a head of the e-graph, and the new terms they name
# (`(sel_j t)`, `(is_l t)`) are none of these; `Shape`s are triggered only
# by `shapes`, found once from the query's own terms (`candidates`), never
# by a term a step introduced.
#
# An equality between `Bool`s that a `SelCon` or an `Inject` names (a
# field of sort `Bool`) is a connective, so the pass adds its structure's
# clauses too, as a conflict between predicates does, and its fields'
# where they are connectives or constants (`bool_structure`).
#
# Charged: a unit per term looked at (in each pass), per pair of
# constructor applications compared, per field compared, per step made and
# per structure clause; per candidate looked at, with the true atoms it is
# looked up in and looking its subject up (`lookup_cost`); and, for the
# candidates of the first round, a unit per atom and per term walked
# (`applications`).

# A `Shape` the query's terms may call for: `x` of a datatype with
# constructor `k`, when `tester` is true; with no tester (`x` a selector's
# argument, its datatype with one constructor), always.
record Candidate
    x~Term
    k~Nat
    tester~Option Term

record Cands
    list~List Candidate
    # Whether a `seq.len` or a `seq.nth` is among the terms walked.
    measures~Bool
    left~Nat
    done~Bool

# The `Shape`s the applications `apps` may call for (`applications`), and
# whether a `seq.len` is among them, within `budget`: a unit per
# application, and per candidate it gives, a unit per candidate found so
# far it is compared with.
fn candidates c apps acc measures budget -> r : c~Context, apps~List Term, acc~List Candidate, measures~Bool, budget~Nat,
                                                r~Cands, r.left <= budget
    match apps
        []        -> Cands (list.reverse acc) measures budget True
        t :: rest ->
            let (found, length) = match t
                App (Prim SeqLen) _ -> (None, True)
                App (Prim SeqNth) _ -> (None, True)
                App h args          -> (candidate c h args, False)
                _                   -> (None, False)
            let cost = match found
                Some _ -> 1 + len acc
                None   -> 1
            if cost > budget
                Cands [] False 0 False
            else
                match found
                    Some x -> candidates c rest (if contains acc x then acc else x :: acc) (measures or length) (budget - cost)
                    None   -> candidates c rest acc (measures or length) (budget - cost)

# The candidates of the atoms `atoms` and their subterms, within `budget`.
fn candidates_of c atoms budget -> r : c~Context, atoms~Array Term, budget~Nat, r~Cands, r.left <= budget
    let w = applications atoms budget
    if w.done then candidates c w.apps [] False w.left else Cands [] False 0 False

fn candidate c h args -> r : c~Context, h~Head, args~List Term, r~Option Candidate
    match (h, args)
        (Is _ k, [x])    -> Some (Candidate x k (Some (App h args)))
        (Sel d _ _, [x]) -> if one_constructor (term.signature c) d then Some (Candidate x 0 None) else None
        _                -> None

# ── The query's terms ────────────────────────────────────────────────────────

# The applications among some terms and their subterms, each as often as
# it occurs, parents first, and the work left.
record Walked
    apps~List Term
    left~Nat
    done~Bool

# The applications among the atoms `atoms` and their subterms, through
# applications (not looking under a `let` or a `lambda`), within `budget`:
# `candidates`' walk in the first round. A term that occurs twice is
# walked twice: the atoms are terms written out, so the walk costs their
# size, what is written, and keeps no table. Charged: a unit per atom, and
# `walk`'s.
fn applications atoms budget -> r : atoms~Array Term, budget~Nat, r~Walked, r.left <= budget
    if len atoms > budget then Walked [] 0 False else walk (list.from atoms) [] (budget - len atoms)

# The applications among `todo` and their subterms, within `budget`: a unit
# per term looked at.
fn walk todo acc budget -> r : todo~List Term, acc~List Term, budget~Nat, r~Walked, r.left <= budget
    decreasing budget
    match todo
        []        -> Walked (list.reverse acc) budget True
        t :: rest ->
            if budget == 0
                Walked [] 0 False
            else
                match t
                    App _ args -> walk (args ++ rest) (t :: acc) (budget - 1)
                    _          -> walk rest acc (budget - 1)

# ── Sequence lengths ─────────────────────────────────────────────────────────
# The length steps the atoms call for (#986), in two parts.
#
# Every round, for each `(seq.len s)` among the atoms and their subterms
# (`walk`: not under a `let` or a `lambda`) of the atoms new in this round
# (`Walk`): `LenNonneg s`, and `LenUnit x` if `s` is `(seq.unit x)`,
# `LenConcat xs` if it is `(seq.++ xs…)` (`top_steps`). A `LenConcat`'s
# new atoms are its parts' lengths, which the next round's walk sees, one
# level a round. `s` is then measured, and a later `(seq.len s)` makes no
# step again.
#
# In a round that would otherwise give up (`Incomplete`: an assignment no
# check rules out, and no step new), the steps at the units and
# concatenations of each class of that round's e-graph a measured
# sequence is in, the sequence added to it (`in_classes`): the e-graph
# joins `(seq.len s)` to their lengths, so arithmetic has them through an
# equality such as `(= s (seq.++ a b))`. By then every part of a measured
# sequence is measured too: a `LenConcat` step's clause has its parts'
# lengths, which the next round's walk measures, and a round that would
# give up made no step new. Only then, so that a query the every-round
# steps decide runs the rounds it would without them (#995 measured these
# steps made every round, with the parts' followed down: 5 queries of the
# corpus that `smt` proves went out of work). Only those classes: a step
# at every unit and concatenation of the atoms was measured to cost twice
# the work (#994).
#
# Arithmetic then has the lengths as linear facts about the `seq.len`
# terms, which it takes as opaque. Finite: every step's terms are
# subterms of the round's atoms, or of terms of the e-graph, which holds
# only those, and their lengths; the new atoms (lengths and sums of them)
# add no sequence, so a later round's steps are of the same terms; and
# `fresh_of` drops the steps already added. Charged: `walk`'s;
# `sequences`' (a unit per application and per step made, and each
# measured sequence's size and its comparisons with those measured
# before); `in_classes`'; and, while the walk is off, `turned`'s.

# ── Division, products, and `ite` terms ─────────────────────────────────
# The steps at the atoms' `div`, `mod`, `*` and `ite` terms (#986), made in a
# round that would otherwise give up, as `in_classes`' steps are; the
# rounds go on with those that are new (`fresh_of`). The atoms are walked
# with `applications` (not under a `let` or a `lambda`).
#
# - At each `(div x k)` and `(mod x k)`, `k` a nonzero numeral
#   (`numeral_of`): `DivMod x k`, `ModNonneg x k` and `ModBelow x k`: `x`
#   is `k` times the quotient plus the remainder, and the remainder is
#   from 0 to `|k| - 1`. Arithmetic has them as linear facts about the
#   `div` and `mod` terms, which it takes as opaque (`cert.sum_of` takes
#   `(* k (div x k))` apart, `k` a numeral).
# - At each `(mod x k)`, `k` not a numeral: `ModNonnegBy x k`,
#   `ModBelowPos x k` and `ModBelowNeg x k`: `k` is 0 or the remainder is
#   at least 0; `k` is at most 0 or the remainder is below `k`; `k` is at
#   least 0 or it is below `(- k)`. The search splits on the comparisons
#   of `k` with 0, and arithmetic has the bounds as linear facts about the
#   `mod` term, which it takes as opaque. A `(div x k)` gets no step:
#   nothing is said of the quotient (`x` as `k` times it plus the
#   remainder is a product of two terms), and the bounds of a `(mod x k)`
#   no atom has could take no part in a refutation.
# - At each `(* x y)` that arithmetic takes as an opaque term
#   (`opaque_product`: `cert.sum_of` keeps it whole, as neither factor's
#   sum is a constant; a product with a constant factor, such as
#   `(* 2 y)` or `(* (+ 1 1) y)`, is linear and gets no step), six steps;
#   `p` is the product, and each clause is `cert.step_clause`'s, true by
#   the `smt.model` lemma named: `MulNonneg`, `[(< x 0), (< y 0),
#   (>= p 0)]` (`mul_nonneg`); `MulNonpos`, `[(> x 0), (> y 0),
#   (>= p 0)]` (`mul_nonpos`); `MulMixed`, `[(< x 0), (> y 0), (<= p 0)]`
#   (`mul_mixed`); `MulMixedRev`, `[(> x 0), (< y 0), (<= p 0)]`
#   (`mul_mixed_rev`); `MulAtLeastRight`, `[(< x 1), (< y 0), (>= p y)]`
#   (`mul_at_least_right`); `MulAtLeastLeft`, `[(< y 1), (< x 0),
#   (>= p x)]` (`mul_at_least_left`). Where `x` is `y`, four:
#   `MulMixedRev x x` is `MulMixed x x`'s clause, and `MulAtLeastLeft x x`
#   is `MulAtLeastRight x x`'s (`product_steps`). The search splits on the
#   comparisons of `x` and `y` with 0 and 1, and arithmetic has the
#   product as an opaque term with these bounds: that it isn't negative,
#   or isn't positive, by its factors' signs, and at least a factor. Nothing
#   else of it: not its value where the factors' are known (`(* x y)` is
#   not 6 where `x` is 2 and `y` 3), nor its strict sign (where `x` and `y`
#   are negative, nothing says `p` is positive, nor that it isn't 0
#   where neither factor is), nor that `(* x y)` and `(* y x)` are equal,
#   nor a bound beyond these (where `x` is 2, nothing says `p` is `y + y`).
# - At each `(ite p a b)` whose sort is found and isn't `Bool` (a `Bool`
#   one is `term.structure`'s; one with no sort gets no step): `IteThen`
#   and `IteElse`, `p` false or the term equal to `a`, and `p` true or
#   equal to `b`. The search then splits on `p` and gives the e-graph and
#   arithmetic the equation.
#
# Finite: the steps name only terms the atoms have, and `(mod x k)` for a
# `(div x k)` by a numeral and `(- k)`, so the walk of a later round meets
# no `div`, `mod`, `*` or `ite` whose steps it hadn't made: their atoms are
# equations and comparisons of those terms, and the conditions, subterms
# of them; the one new `mod`, `(mod x k)`, has the steps of `(div x k)`
# (`division` gives the same `x` and `k` for both). `fresh_of`
# drops the steps made in an earlier round as known.
# An `ite`'s condition is a new atom, and may be a connective the walk
# went through rather than one `gather` expanded: its structure clauses
# are added (`expand`), so that the search splits on its parts. `expand`'s
# atoms may be `Let binds part` (`term.structure` of a connective under a
# `let`), which `walk` doesn't enter, so they bring no step. Where
# `gather` expanded a condition already (it is reachable from a fact or
# the goal), its structure clauses are made again, and added again: what
# `fresh_of` knows starts empty, not with `gather`'s steps (a check below
# measures the choice); so is a condition two `ite`s share, as `expand`
# keeps no record of what it expanded. Each round that would give up walks every atom and
# makes the steps again, those made before dropped by `fresh_of`: measured
# on the corpus for the division steps, the walks and steps cost 4.30M
# units of 402.80M, and those made again 0.60M of them (#1054): too little
# to carry the walk from round to round. Charged: `applications`' (a unit
# per atom, and per term walked); for each `div` or `mod` by a numeral,
# and each `mod` by a term, the size of the term per step made; for each
# product, the size of the term for telling whether it is opaque and
# whether its factors are one term (`opaque_product`, `product_steps`),
# and, where it is opaque, the size of the term per step made; for each
# `ite`, finding its sort
# (`term.sorted`'s cost, the walk of the whole term done before the budget
# is tested, as `step_cost`'s convention has it) and, where it isn't
# `Bool`, the size of the term per step made; and `expand`'s, for the
# conditions.
fn term_steps c atoms budget -> r : c~Context, atoms~Array Term, budget~Nat, r~Instances, r.left <= budget
    let w = applications atoms budget
    if w.done
        let d = steps_at c w.apps [] w.left
        if d.done
            # The conditions' connectives, as `gather` expands the facts'.
            let e = expand c (conditions d.steps) d.left
            if e.done then Instances (d.steps ++ list.map (\i -> i.step) e.inputs) e.left True else Instances [] 0 False
        else
            d
    else
        Instances [] 0 False

# The condition of each `IteThen` among `steps`.
fn conditions steps -> r : steps~List Step, r~List Term
    match steps
        []                                         -> []
        IteThen (App (Prim Ite) [p, _, _]) :: rest -> p :: conditions rest
        _ :: rest                                  -> conditions rest

# The steps at the applications `apps` (`applications`' walk), onto `acc`
# (the latest first), within `budget`.
fn steps_at c apps acc budget -> r : c~Context, apps~List Term, acc~List Step, budget~Nat, r~Instances, r.left <= budget
    match apps
        []        -> Instances (list.reverse acc) budget True
        t :: rest ->
            match division t
                Some (x, k) ->
                    let cost = 3 * term.size t
                    if cost > budget
                        Instances [] 0 False
                    else
                        steps_at c rest (ModBelow x k :: ModNonneg x k :: DivMod x k :: acc) (budget - cost)
                None        ->
                    match t
                        App (Prim Mod) [x, k] if numeral_of k == None ->
                            let cost = 3 * term.size t
                            if cost > budget
                                Instances [] 0 False
                            else
                                steps_at c rest (ModBelowNeg x k :: ModBelowPos x k :: ModNonnegBy x k :: acc) (budget - cost)
                        App (Prim Mul) [x, y]    ->
                            # Telling whether arithmetic keeps it opaque
                            # (`cert.sum_of` of each factor) and whether
                            # `x` is `y`: a walk of each, the size of `t`.
                            let look = term.size t
                            if look > budget
                                Instances [] 0 False
                            else if not (opaque_product x y)
                                steps_at c rest acc (budget - look)
                            else
                                let made = product_steps x y
                                let cost = len made * term.size t
                                if cost > budget - look
                                    Instances [] 0 False
                                else
                                    steps_at c rest (list.reverse made ++ acc) (budget - look - cost)
                        App (Prim Ite) [_, _, _] ->
                            let sorted = term.sorted (term.signature c) [] t
                            let valued = match sorted.sort
                                Ok s -> s != term.Bool
                                _    -> False
                            let cost = sorted.cost + (if valued then 2 * term.size t else 0)
                            if cost > budget
                                Instances [] 0 False
                            else if valued
                                steps_at c rest (IteElse t :: IteThen t :: acc) (budget - cost)
                            else
                                steps_at c rest acc (budget - cost)
                        _                        -> steps_at c rest acc budget

# Whether arithmetic takes `(* x y)` as an opaque term: `cert.sum_of`
# takes a product apart where either factor's sum has no terms (a
# constant, such as `2`, `(+ 1 1)` or `(* 2 3)`), and keeps it whole
# otherwise.
fn opaque_product x y -> r : x~Term, y~Term, r~Bool
    match (cert.sum_of x, cert.sum_of y)
        (([], _), _) -> False
        (_, ([], _)) -> False
        _            -> True

# The product steps at `(* x y)`: six, or four where `x` is `y`, as
# `MulMixed x x` and `MulMixedRev x x` have one clause, and so do
# `MulAtLeastRight x x` and `MulAtLeastLeft x x`.
fn product_steps x y -> r : x~Term, y~Term, r~List Step
    if x == y
        [MulNonneg x x, MulNonpos x x, MulMixed x x, MulAtLeastRight x x]
    else
        [MulNonneg x y, MulNonpos x y, MulMixed x y, MulMixedRev x y, MulAtLeastRight x y, MulAtLeastLeft x y]

# `(x, k)` where `t` is `(div x k)` or `(mod x k)`, `k` a nonzero numeral.
fn division t -> r : t~Term, r~Option (Term, Int)
    match t
        App (Prim Div) [x, d] -> nonzero_divisor x (numeral_of d)
        App (Prim Mod) [x, d] -> nonzero_divisor x (numeral_of d)
        _                     -> None

fn nonzero_divisor x k -> r : x~Term, k~Option Int, r~Option (Term, Int)
    match k
        Some n -> if n != 0 then Some (x, n) else None
        None   -> None

# The integer a numeral denotes: `n`, or `(- n)` (`model.numeral` writes
# it so).
fn numeral_of d -> r : d~Term, r~Option Int
    match d
        App (Num n) []                  -> Some n
        App (Prim Neg) [App (Num n) []] -> Some (0 - n)
        _                               -> None

# The length pass's walk so far, carried from round to round: whether it
# runs (`active`), how many of the atoms it has walked (`walked`), the
# last of them (`last`), and the sequences measured (`measured`). A later
# round walks only the atoms after the first `walked`: they are the ones
# walked before, since a round's inputs are the round before's and more
# after them (`again` appends them) and `number_all` numbers atoms as it
# first meets them, keeping their numbers; and each step they called for
# is among the known steps (`fresh_of`). That is checked, not assumed:
# the atom at `walked - 1` must be `last`, else the round answers
# `Unsupported` (`Unexpected`), never `Incomplete` with lengths unlooked
# at.
record Walk
    # False where the atoms walked so far have no `seq.len` and no
    # `seq.nth` (the first round's, `measuring`): the pass is not run
    # until a new step's clause has one (`turned`).
    active~Bool
    walked~Nat
    last~Option Term
    # `s` of each `(seq.len s)` among the terms looked at, once each, with
    # its size.
    measured~List (Term, Nat)
    # Each `(seq.nth s i)` among the terms looked at, once each, in a table
    # as `Atoms` keeps the atoms (its sorts unused, each `None`): the
    # element pass's terms (`in_classes` adds them to the e-graph, as it
    # does `measured`), so that one inside a comparison, which equality's
    # e-graph doesn't have, is looked at too. A table, not a list: a query
    # can have thousands, and comparing each with all before is quadratic.
    indexed~Atoms

# The length steps of the atoms `atoms` after those walked before, within
# `budget`, and the walk with them (unless `done`, as it was, but out of
# work in the walk with its `seq.nth` table empty, `sequences_of`);
# `unexpected`, what can't happen, if it did (`Unexpected`).
record Lengths
    steps~List Step
    lengths~Walk
    left~Nat
    done~Bool
    unexpected~Option String

# The walk `lengths`, run only if `measures`: the first round's atoms have
# a `seq.len` or a `seq.nth` (`candidates` saw them all). A later round's
# atoms are those and the new steps', and `again` looks in those for one
# while the walk is off, turning it on for one (`turned`): so the pass is
# never off where an atom has a `seq.len` or a `seq.nth`. An inactive walk has walked nothing
# (`sequences_of` leaves it as it was), so the walk turned on starts from
# the first atom.
fn measuring lengths measures -> r : lengths~Walk, measures~Bool, r~Walk
    match lengths
        Walk _ walked last measured indexed -> Walk measures walked last measured indexed

# The walk `lengths`, turned on if it is off and the clauses of `inputs`,
# a round's new steps', have a `seq.len` or a `seq.nth` (not under a `let`
# or a `lambda`, as `candidates` sees them, `starts_walk`): the next
# round's walk then records it. Charged while the walk is off: `walk`'s, a unit per term of
# the clauses' atoms looked at. On, it is given back as it is, uncharged.
fn turned lengths inputs budget -> r : lengths~Walk, inputs~List Input, budget~Nat, r~Turned, r.left <= budget
    if lengths.active
        Turned lengths budget True
    else
        let w = walk (atoms_of inputs []) [] budget
        if w.done then Turned (measuring lengths (list.any starts_walk w.apps)) w.left True else Turned lengths 0 False

record Turned
    lengths~Walk
    left~Nat
    done~Bool

# The atoms of the clauses of `inputs`, onto `acc`.
fn atoms_of inputs acc -> r : inputs~List Input, acc~List Term, r~List Term
    match inputs
        []        -> acc
        i :: rest -> atoms_of rest (list.map (\l -> l.atom) i.lits ++ acc)

# Whether `t` is a term the length pass's walk is for: a `seq.len`, whose
# sequence is measured, or a `seq.nth`, the element pass's.
fn starts_walk t -> r : t~Term, r~Bool
    match t
        App (Prim SeqLen) _ -> True
        App (Prim SeqNth) _ -> True
        _                   -> False

# The length steps of this round's new atoms. Charged: checking the
# last atom walked (comparing it whole) and a unit per atom left to walk,
# before walking; `term.size` of that atom is computed before the test.
# Out of work in the walk, the walk given back has an empty `seq.nth`
# table: the round ends out of work (`NoWork`) and never reads it, and
# not keeping the old walk leaves the table unshared, so `index_term`
# updates it in place from the round's first term.
fn sequences_of atoms lengths budget -> r : atoms~Array Term, lengths~Walk, budget~Nat, r~Lengths, r.left <= budget
    let checking = match lengths.last
        Some t -> term.size t
        None   -> 0
    let first = checking + 1 + (if lengths.walked <= len atoms then len atoms - lengths.walked else 0)
    if not lengths.active
        Lengths [] lengths budget True None
    else if first > budget
        Lengths [] lengths 0 False None
    else if not (still_first atoms lengths)
        Lengths [] lengths (budget - checking) False (Some "the atoms the length pass walked changed between rounds")
    else
        match lengths
            Walk active walked _ measured indexed ->
                let w = walk (list.from (array.slice atoms walked (len atoms))) [] (budget - first)
                if not w.done
                    Lengths [] (Walk active walked None measured (atoms_for 0)) 0 False None
                else
                    let q = sequences w.apps [] measured indexed w.left
                    let last = if len atoms == 0 then None else Some atoms[len atoms - 1]
                    let after = Walk active (len atoms) last q.measured q.indexed
                    if not q.done
                        Lengths [] (Walk active walked None measured (atoms_for 0)) 0 False None
                    else
                        Lengths q.steps after q.left True None

# Whether the atoms walked before are the first of `atoms`: `walked` of
# them, the last of them `last`.
fn still_first atoms lengths -> r : atoms~Array Term, lengths~Walk, r~Bool, r implies lengths.walked <= len atoms
    match lengths.last
        Some t -> lengths.walked >= 1 and lengths.walked <= len atoms and atoms[lengths.walked - 1] == t
        None   -> lengths.walked == 0

record Measured
    steps~List Step
    measured~List (Term, Nat)
    indexed~Atoms
    left~Nat
    done~Bool

# The length steps the applications `apps` call for (`top_steps`), and
# the sequences measured, `measured` and those they measure, within
# `budget`: a unit per application; and for a `(seq.len s)`, `s`'s size,
# comparing it with each sequence measured before (`measured_before`),
# and, if it is new, a unit per step made, all done before the test, as
# `step_cost`'s walk is. A sequence measured before has no steps made
# again. Its parts' steps come in later rounds, one level a round.
fn sequences apps acc measured indexed budget -> r : apps~List Term, acc~List Step, measured~List (Term, Nat),
                                                     indexed~Atoms, budget~Nat,
                                                     r~Measured, r.left <= budget
    match apps
        []        -> Measured (list.reverse acc) measured indexed budget True
        t :: rest ->
            match t
                App (Prim SeqLen) [s] ->
                    let n = term.size s
                    let (before, comparing) = measured_before s n measured (False, 0)
                    # Measured before: its steps were made then.
                    let made = if before then [] else top_steps s
                    let cost = 1 + n + comparing + len made
                    if cost > budget then Measured [] [] (atoms_for 0) 0 False else sequences rest (list.reverse made ++ acc) (if before then measured else (s, n) :: measured) indexed (budget - cost)
                App (Prim SeqNth) _   ->
                    # Looked up in the table, and added if new
                    # (`index_term`), charged with a unit for the term.
                    let ix = index_term indexed t (term.size t)
                    let cost = 1 + ix.cost
                    if cost > budget then Measured [] [] (atoms_for 0) 0 False else sequences rest acc measured ix.indexed (budget - cost)
                _                     -> if budget == 0 then Measured [] [] (atoms_for 0) 0 False else sequences rest acc measured indexed (budget - 1)

# The steps at a written `(seq.len s)`: `LenNonneg s`, and `s`'s own
# (`own_step`).
fn top_steps s -> r : s~Term, r~List Step
    match own_step s
        Some step -> [LenNonneg s, step]
        None      -> [LenNonneg s]

# The step at `s` as a unit or a concatenation: `LenUnit x` if `s` is
# `(seq.unit x)`, `LenConcat xs` if it is `(seq.++ xs…)`.
fn own_step s -> r : s~Term, r~Option Step
    match s
        App (Prim SeqUnit) [x]  -> Some (LenUnit x)
        App (Prim SeqConcat) xs -> Some (LenConcat xs)
        _                       -> None

# Whether `s`, of size `n`, is among `measured`, and what finding out
# costs, added to `acc`: a unit per entry, and `n` for comparing `s` with
# each entry of its size.
fn measured_before s n measured acc -> r : s~Term, n~Nat, measured~List (Term, Nat), acc~(Bool, Nat), r~(Bool, Nat)
    match measured
        []             -> acc
        (t, m) :: rest ->
            let (_, cost) = acc
            if m != n
                measured_before s n rest (False, cost + 1)
            else if t == s
                (True, cost + 1 + n)
            else
                measured_before s n rest (False, cost + 1 + n)

# `t`, of size `n`, among the `seq.nth` terms of `indexed`, added if it is
# new, numbered as `atom_number` numbers an atom; the table grows first
# where it would hold more terms than it has buckets (`rehash`). Charged:
# `n` to hash `t`, `n` per term of its bucket compared with it, and in
# growing, a unit per term and per bucket, as `number_all` charges: the
# work done before the test. The table is taken apart before its bucket is
# set, so the update is in place (as `insert_all`'s): no copy of the
# buckets per term. Not `atom_number`: that one finds a new atom's sort,
# needing the context and charging it, where these terms need none; nor
# `number_all`'s growth, decided per clause by its literals, not per term.
record Indexing
    indexed~Atoms
    cost~Nat

fn index_term indexed t n -> r : indexed~Atoms, t~Term, n~Nat, r~Indexing
    let bucket = indexed.buckets[hash t 3 % len indexed.buckets]
    let looking = n + n * len bucket
    match find bucket t
        Some _ -> Indexing indexed looking
        None   ->
            let grows = indexed.count + 1 > len indexed.buckets
            let size = if grows then buckets_for (indexed.count + 1) (len indexed.buckets) else len indexed.buckets
            let cost = looking + (if grows then indexed.count + size else 0)
            let room = if grows then rehash indexed size else indexed
            match room
                Atoms buckets terms count sorts ->
                    let b = hash t 3 % len buckets
                    let bucket_b = buckets[b]
                    Indexing (Atoms (array.set buckets b ((t, count) :: bucket_b)) (t :: terms) (count + 1) (None :: sorts)) cost

# For each sequence `s` of `measured`, the length steps at the units and
# concatenations of its class in the e-graph `g` (`member_steps`): the
# e-graph joins `(seq.len s)` to theirs, so arithmetic has them through an
# equality such as `(= s (seq.++ a b))`. `s` is added to `g` first, so
# that congruence finds its class where `s` is in no equality or
# predicate. Each class once (`roots`, those looked in). `g` is this
# round's, `equality`'s: the sides of the equalities and the predicates
# the assignment makes true or false, and their subterms, all subterms of
# the round's atoms, each closed and of its sort (the search's atoms are,
# `model.boolean`, as `run` asks); and the measured sequences, subterms of
# the atoms too. So every unit and concatenation of a class is too, and
# each step `member_steps` makes at one is one `run` accepts:
# `(seq.unit x)` of a closed term, or `(seq.++ xs…)` of at least two of
# one sequence sort. Charged, per sequence: adding it (`adding_cost`, its
# size the one stored) and comparing its class with those looked in, done
# before the test, as `step_cost`'s walk is; and in a new class, a unit
# per member and per step made, the steps made before the test. Not
# charged: the e-graph's closure inside `euf.add`, which its own fuel
# bounds, as for `equality` and `arithmetic`. `rounds` calls it only with
# `g` complete (`euf.complete`, else it doesn't give up), and adding a
# sequence closes the e-graph within its fuel; if an addition runs out, a
# merge may be missing: not expected (a new node has no uses), and it
# ends (`complete` false, `rounds` answers `Unsupported`), never
# `Incomplete` with classes unlooked at. Then, every sequence looked in,
# the element steps at `g`'s `seq.nth` terms (`elements`), each with the
# structure clauses of its equality where that is between `Bool`s, and
# its element's where that is a connective or a constant
# (`bool_structure`): the steps come after the length steps.
fn in_classes c g measured indexed roots acc budget -> r : c~Context, g~euf.Egraph, measured~List (Term, Nat), indexed~List Term,
                                                           roots~List Nat, acc~List Step,
                                                           budget~Nat, r~ClassSteps, r.left <= budget
    match measured
        []             ->
            let ix = with_indexed g indexed [] budget
            let e = if ix.done then elements ix.graph ix.nodes [] ix.left else Instances [] 0 False
            if not ix.done
                ClassSteps [] ix.left False ix.complete
            else if not e.done
                ClassSteps [] 0 False True
            else
                let b = bool_structure c e.steps e.steps [] e.left
                if b.done then ClassSteps (list.reverse acc ++ b.steps) b.left True True else ClassSteps [] 0 False True
        (s, n) :: rest ->
            let adding = adding_sized g s n
            let (g1, k0) = euf.add g s
            let k = euf.find g1 k0
            let looked = adding + len roots
            if looked > budget
                ClassSteps [] 0 False True
            else if not (euf.complete g1)
                ClassSteps [] (budget - looked) False False
            else if contains roots k
                in_classes c g1 rest indexed roots acc (budget - looked)
            else
                let members = euf.members g1 k
                let (steps, made) = class_lengths g1 members (acc, 0)
                let cost = looked + len members + made
                if cost > budget then ClassSteps [] 0 False True else in_classes c g1 rest indexed (k :: roots) steps (budget - cost)

# `g` with each term of `indexed` added (the atoms' `seq.nth` terms, from
# the length pass's walk), for the element pass, and their nodes (`nodes`,
# the last first): charged as `in_classes` charges a measured sequence's
# adding (`adding_cost`), before the test. As there, an addition that
# leaves the e-graph incomplete ends it (`complete` false), never
# `Incomplete`. Every `seq.nth` node of the e-graph the element pass looks
# at is one of `nodes`: the walk records each `seq.nth` of the atoms
# outside a `let` or a `lambda`, and equality's e-graph has no other.
record Indexed
    graph~euf.Egraph
    nodes~List Nat
    left~Nat
    done~Bool
    complete~Bool

fn with_indexed g indexed nodes budget -> r : g~euf.Egraph, indexed~List Term, nodes~List Nat, budget~Nat, r~Indexed,
                                              r.left <= budget
    match indexed
        []        -> Indexed g nodes budget True True
        t :: rest ->
            let adding = adding_cost g [t]
            if adding > budget
                Indexed g [] 0 False True
            else
                let (g1, k) = euf.add g t
                if not (euf.complete g1) then Indexed g1 [] (budget - adding) False False else with_indexed g1 rest (k :: nodes) (budget - adding)

# The element steps at each `(seq.nth s i)` among the nodes `ks` of the
# e-graph `g` (`with_indexed`'s), onto `acc`: for each unit `(seq.unit x)` in `s`'s class, where
# `i`'s class has the numeral 0, `NthUnit x`; for each concatenation
# `(seq.++ xs…)` there, `NthLeft xs i`. A concatenation gives one step per
# `seq.nth` term whose sequence is in its class; the step's clause adds
# `(seq.nth x_0 i)`, a term at `x_0`, a part, so a later round's steps are
# at parts of parts: as many rounds as the concatenations nest.
# The steps are finitely many: a step is a pair of a unit or concatenation
# term and an index term, and the steps' clauses bring in no sequence
# term but a part of a concatenation there already, and no index term but
# those there and the numeral 0. Each pair is made again each round,
# classes that are cycles too, and `fresh_of` drops it as known.
# Charged: a unit per node of `ks`; at a `seq.nth`, a unit per member of
# `s`'s class and of `i`'s, and per step made: the walk done before the
# test, as `in_classes`' is, bounded by the two classes' sizes. No other
# node is looked at: a query with no `seq.nth` costs nothing here.
fn elements g ks acc budget -> r : g~euf.Egraph, ks~List Nat, acc~List Step, budget~Nat, r~Instances, r.left <= budget
    match ks
        []        -> Instances (list.reverse acc) budget True
        k :: rest ->
            if budget == 0
                Instances [] 0 False
            else
                match (euf.term_of g k, euf.args_of g k)
                    (App (Prim SeqNth) [_, i], Some [sk, ik]) ->
                        let members = euf.members g (euf.find g sk)
                        let indices = euf.members g (euf.find g ik)
                        let zero = list.any (\j -> euf.term_of g j == App (Num 0) []) indices
                        let (made, count) = element_steps g members i zero (acc, 0)
                        let cost = 1 + len members + len indices + count
                        if cost > budget then Instances [] 0 False else elements g rest made (budget - cost)
                    _                                         -> elements g rest acc (budget - 1)

# The element steps at the units and concatenations among `ks`, the
# members of a `seq.nth`'s sequence's class, `i` its index and `zero`
# whether `i`'s class has the numeral 0; onto `acc` (the latest first,
# with how many were made).
fn element_steps g ks i zero acc -> r : g~euf.Egraph, ks~List Nat, i~Term, zero~Bool, acc~(List Step, Nat), r~(List Step, Nat)
    let (steps, made) = acc
    match ks
        []        -> acc
        k :: rest ->
            match euf.term_of g k
                App (Prim SeqUnit) [x]                -> element_steps g rest i zero (if zero then (NthUnit x :: steps, made + 1) else acc)
                App (Prim SeqConcat) (x :: y :: more) -> element_steps g rest i zero (NthLeft (x :: y :: more) i :: steps, made + 1)
                _                                     -> element_steps g rest i zero acc

record ClassSteps
    steps~List Step
    left~Nat
    done~Bool
    # Whether no addition lost the e-graph's completeness
    # (`euf.complete`).
    complete~Bool

# How `in_classes` ended, where it ended the round: a closure out of fuel
# (`Unsupported`, tested first: then `done` is false too), or the work out
# (`OutOfWork`, `left` 0); `None` where it ended with its steps.
fn ended x -> r : x~ClassSteps, r~Option GiveUp
    if not x.complete
        Some (Unsupported "the e-graph's closure ran out of fuel adding a measured sequence or a `seq.nth` term")
    else if not x.done
        Some OutOfWork
    else
        None

# The length steps at the units and concatenations among `ks`
# (`member_steps`), onto `acc`.
fn class_lengths g ks acc -> r : g~euf.Egraph, ks~List Nat, acc~(List Step, Nat), r~(List Step, Nat)
    match ks
        []        -> acc
        k :: rest -> class_lengths g rest (member_steps (euf.term_of g k) acc)

# The length step at a class member `s`, onto `acc` (the latest first,
# with how many were made): `s`'s own (`own_step`), the step `top_steps`
# makes besides `LenNonneg`. Its parts' are not made here:
# `LenConcat`'s clause has their lengths, which a later round's walk
# measures, and the gate after it looks in their classes. Following them
# down here was measured against this on the corpus (#986): not a `valid`
# more, and where the parts are measured its steps are ones `fresh_of`
# drops. No size is computed: a member's isn't charged.
fn member_steps s acc -> r : s~Term, acc~(List Step, Nat), r~(List Step, Nat)
    let (steps, made) = acc
    match own_step s
        Some step -> (step :: steps, made + 1)
        None      -> acc

fn one_constructor sig d -> r : sig~term.Sig, d~Nat, r~Bool
    d < len sig.datatypes and len sig.datatypes[d].ctors == 1

record Instances
    steps~List Step
    left~Nat
    done~Bool

# The datatype steps the e-graph `g` calls for, `holds` the predicates
# assigned true, within `budget`; and for each equality between `Bool`s a
# `SelCon` or `Inject` names, the clauses of its structure, as a conflict
# between predicates adds them (an equality between `Bool`s is a
# connective, `term.IffOf`, whose clauses are otherwise made only for the
# first round's terms), and of its fields where they are connectives or
# constants (`bool_structure`).
fn datatypes c g holds shapes budget -> r : c~Context, g~euf.Egraph, holds~List Term, shapes~List Candidate, budget~Nat,
                                            r~Instances, r.left <= budget
    let n = euf.size g
    if n > budget
        Instances [] 0 False
    else
        let firsts = first_cons g 0 (array.repeat n None)
        let a = class_steps g 0 firsts [] (budget - n)
        if not a.done
            a
        else if n > a.left
            Instances [] 0 False
        else
            let b = head_steps g 0 firsts a.steps (a.left - n)
            if not b.done
                b
            else
                let d = shape_steps g holds firsts shapes b.steps b.left
                if not d.done then d else bool_structure c d.steps d.steps [] d.left

# For each term, by number, the first constructor application of its
# class, if it has one.
fn first_cons g k firsts -> r : g~euf.Egraph, k~Nat, firsts~Array (Option Nat), k <= len firsts, r~Array (Option Nat)
    decreasing len firsts - k
    if k < len firsts
        if euf.find g k == k
            match first_con g (euf.members g k)
                Some t -> first_cons g (k + 1) (mark_each firsts (euf.members g k) t)
                None   -> first_cons g (k + 1) firsts
        else
            first_cons g (k + 1) firsts
    else
        firsts

fn first_con g ks -> r : g~euf.Egraph, ks~List Nat, r~Option Nat
    match ks
        []        -> None
        k :: rest -> if is_con (euf.term_of g k) then Some k else first_con g rest

fn is_con t -> r : t~Term, r~Bool
    match t
        App (Con _ _ _) _ -> True
        _                 -> False

fn mark_each firsts ks t -> r : firsts~Array (Option Nat), ks~List Nat, t~Nat, r~Array (Option Nat), len r == len firsts
    match ks
        []        -> firsts
        k :: rest -> mark_each (if k < len firsts then array.set firsts k (Some t) else firsts) rest t

fn first_of firsts k -> r : firsts~Array (Option Nat), k~Nat, r~Option Nat
    if k < len firsts then firsts[k] else None

# `Distinct` and `Inject` for each class, from the class of term `k` on:
# its first constructor application against each other one.
fn class_steps g k firsts acc budget -> r : g~euf.Egraph, k~Nat, firsts~Array (Option Nat), k <= len firsts, acc~List Step,
                                            budget~Nat, r~Instances, r.left <= budget
    decreasing len firsts - k
    if k < len firsts
        match first_of firsts k
            Some t ->
                if euf.find g k == k
                    let one = against_first g t (euf.members g k) acc budget
                    if one.done then class_steps g (k + 1) firsts one.steps one.left else one
                else
                    class_steps g (k + 1) firsts acc budget
            None   -> class_steps g (k + 1) firsts acc budget
    else
        Instances acc budget True

fn against_first g t us acc budget -> r : g~euf.Egraph, t~Nat, us~List Nat, acc~List Step, budget~Nat, r~Instances,
                                          r.left <= budget
    match us
        []        -> Instances acc budget True
        u :: rest ->
            if budget == 0
                Instances [] 0 False
            else if u == t
                against_first g t rest acc (budget - 1)
            else
                match (euf.term_of g t, euf.term_of g u, euf.args_of g t, euf.args_of g u)
                    (App (Con d k _) _, App (Con e l _) _, Some xs, Some ys) ->
                        if d != e
                            against_first g t rest acc (budget - 1)
                        else if k != l
                            if budget < 2
                                Instances [] 0 False
                            else
                                against_first g t rest (Distinct (euf.term_of g t) (euf.term_of g u) :: acc) (budget - 2)
                        else
                            let f = field_steps g (euf.term_of g t) (euf.term_of g u) xs ys 0 acc (budget - 1)
                            if f.done then against_first g t rest f.steps f.left else f
                    _                                                        -> against_first g t rest acc (budget - 1)

# `Inject t u j` for each field `j`, from `j` on, whose arguments (by
# number, `xs` and `ys`) are in different classes.
fn field_steps g t u xs ys j acc budget -> r : g~euf.Egraph, t~Term, u~Term, xs~List Nat, ys~List Nat, j~Nat,
                                               acc~List Step, budget~Nat, r~Instances, r.left <= budget
    match (xs, ys)
        (x :: xr, y :: yr) ->
            if budget < 2
                Instances [] 0 False
            else if euf.equal g x y
                field_steps g t u xr yr (j + 1) acc (budget - 1)
            else
                field_steps g t u xr yr (j + 1) (Inject t u j :: acc) (budget - 2)
        _                  -> Instances acc budget True

# `SelCon` and `IsCon` for each selector and tester, from term `k` on,
# whose argument's class has an application of a constructor of its
# datatype (`run` would refuse the step at another datatype's: its atom is
# ill-sorted).
fn head_steps g k firsts acc budget -> r : g~euf.Egraph, k~Nat, firsts~Array (Option Nat), k <= len firsts, acc~List Step,
                                           budget~Nat, r~Instances, r.left <= budget
    decreasing len firsts - k
    if k < len firsts
        match (euf.term_of g k, euf.args_of g k)
            (App (Sel d c j) _, Some [a]) ->
                match first_term g firsts a
                    Some t ->
                        match t
                            App (Con e l _) _ ->
                                if d == e and l == c
                                    if budget == 0 then Instances [] 0 False else head_steps g (k + 1) firsts (SelCon t j :: acc) (budget - 1)
                                else
                                    head_steps g (k + 1) firsts acc budget
                            _                 -> head_steps g (k + 1) firsts acc budget
                    None   -> head_steps g (k + 1) firsts acc budget
            (App (Is d l) _, Some [a])    ->
                match first_term g firsts a
                    Some t ->
                        match t
                            App (Con e _ _) _ ->
                                if d == e
                                    if budget == 0 then Instances [] 0 False else head_steps g (k + 1) firsts (IsCon t l :: acc) (budget - 1)
                                else
                                    head_steps g (k + 1) firsts acc budget
                            _                 -> head_steps g (k + 1) firsts acc budget
                    None   -> head_steps g (k + 1) firsts acc budget
            _                             -> head_steps g (k + 1) firsts acc budget
    else
        Instances acc budget True

# The first constructor application of the class of the term numbered `a`,
# if it has one.
fn first_term g firsts a -> r : g~euf.Egraph, firsts~Array (Option Nat), a~Nat, r~Option Term
    match first_of firsts a
        Some t -> Some (euf.term_of g t)
        None   -> None

# `Shape x k` for each candidate whose `x` has no constructor application
# in its class (or isn't in the e-graph) and whose tester, if any, is among
# `holds`: a unit, the true atoms it is looked up in, and looking `x` up
# (`lookup_cost`).
fn shape_steps g holds firsts shapes acc budget -> r : g~euf.Egraph, holds~List Term, firsts~Array (Option Nat),
                                                       shapes~List Candidate, acc~List Step, budget~Nat, r~Instances,
                                                       r.left <= budget
    match shapes
        []           -> Instances acc budget True
        cand :: rest ->
            let cost = 1 + lookup_cost g [cand.x] + (if cand.tester == None then 0 else len holds)
            if cost > budget
                Instances [] 0 False
            else
                let triggered = match cand.tester
                    Some p -> contains holds p
                    None   -> True
                let constructed = match euf.lookup g cand.x
                    Some k -> first_of firsts k != None
                    None   -> False
                if triggered and not constructed
                    shape_steps g holds firsts rest (Shape cand.x cand.k :: acc) (budget - cost)
                else
                    shape_steps g holds firsts rest acc (budget - cost)

# The structure clauses of each equality between `Bool`s that a `SelCon`,
# an `Inject` or an `NthUnit` of `todo` names, added to `acc`: a unit per
# step looked at, per clause, and finding its equality's sort
# (`term.sort_cost`): the cost is found by finding it, which costs no
# more. Then those equalities' element sides (`named_sides`, gathered in
# `elems`) expanded, as `term_steps` expands an `ite`'s condition: a
# connective gets its structure clauses and a constant its unit clause
# (`expand`, charged as it charges), so that the search splits on the
# parts of an element `(and u v)`, and `true` holds. With no side
# gathered, `acc` is the answer as it is, not walked.
fn bool_structure c todo acc elems budget -> r : c~Context, todo~List Step, acc~List Step, elems~List Term, budget~Nat,
                                                 r~Instances, r.left <= budget
    match todo
        []        ->
            match elems
                [] -> Instances acc budget True
                _  ->
                    let e = expand c (list.reverse elems) budget
                    if e.done then Instances (acc ++ list.map (\i -> i.step) e.inputs) e.left True else Instances [] 0 False
        s :: rest ->
            # The equality's sort found first (`term.sort_cost`).
            let finding = match named_equality s
                Some (App (Prim Eq) [x, _]) -> term.sort_cost (term.signature c) [] x
                _                           -> 0
            let (more, sides) = match bool_equality c s
                Some (p, ss) -> ([Structure p 0, Structure p 1, Structure p 2, Structure p 3], ss)
                None         -> ([], [])
            let cost = 1 + finding + len more
            if cost > budget
                Instances [] 0 False
            else
                bool_structure c rest (more ++ acc) (list.reverse sides ++ elems) (budget - cost)

# The equality a `SelCon`, an `Inject` or an `NthUnit` names, with its
# element sides (`named_sides`), if its sides are `Bool`s.
fn bool_equality c s -> r : c~Context, s~Step, r~Option (Term, List Term)
    match named_sides s
        Some (q, ss) -> if is_bool_equality c q then Some (q, ss) else None
        None         -> None

# The equality a `SelCon`, an `Inject` or an `NthUnit` names.
fn named_equality s -> r : s~Step, r~Option Term
    match named_sides s
        Some (q, _) -> Some q
        None        -> None

# The equality a `SelCon`, an `Inject` or an `NthUnit` names, and its
# element sides: `NthUnit x`'s `x`, the field a `SelCon` selects, the two
# fields an `Inject` equates. Not an `NthLeft`'s: its equality is between
# two `seq.nth` terms, predicates where they are `Bool`s, and two
# predicates in one class have one value (`predicate_conflicts`) without
# its structure clauses.
fn named_sides s -> r : s~Step, r~Option (Term, List Term)
    match s
        NthUnit x    -> Some (model.nth_unit_atom x, [x])
        SelCon t j   ->
            match t
                App (Con d k _) xs ->
                    match term.element j xs
                        Some x -> Some (cert.eq (App (Sel d k j) [t]) x, [x])
                        None   -> None
                _                  -> None
        Inject t u j ->
            match (t, u)
                (App (Con _ _ _) xs, App (Con _ _ _) ys) ->
                    match (term.element j xs, term.element j ys)
                        (Some x, Some y) -> Some (cert.eq x y, [x, y])
                        _                -> None
                _                                        -> None
        _            -> None

fn is_bool_equality c t -> r : c~Context, t~Term, r~Bool
    sort_of_sides c t == Some term.Bool

# ── The refutation ───────────────────────────────────────────────────────────

# The steps of the inputs and derived clauses the last derived clause (the
# empty one) needs, renumbered in order: each input its step, each derived
# clause a `Resolve` step. `atoms` are the atoms by number.
fn refutation_of inputs atoms derived -> r : inputs~List Input, atoms~Array Term, derived~List Derived, r~Refutation
    let given = len inputs
    let total = given + len derived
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

# ── Checks of the charges ────────────────────────────────────────────────────

let CX = App (Fun 0) []
let CY = App (Fun 1) []
let LE_X = Lit True (App (Prim term.Le) [CX, App (Num 0) []])

# A multiplier costs what an operation on it costs (`term.number_cost`):
# 10^40 takes three words, 9, against 1 for 1.
lemma step_size_of_large_multiplier
    ensures step_size (Linear [LE_X] [10000000000000000000000000000000000000000]) == step_size (Linear [LE_X] [1]) + 8
# Making a `Linear` step's clause: a unit, its literal's size (3), the
# multipliers' (9 for 10^40, 1 for 1) and `cert.farkas`'s check (25
# against 9: `x <= 0` made, 4, a unit, and its one term, of size 1,
# multiplied and collected, `1 + 1 + 2 c`, with `c` 9 against 1).
lemma step_cost_of_large_multiplier
    ensures step_cost term.empty CX (Linear [LE_X] [10000000000000000000000000000000000000000]) == 1 + 3 + 9 + 25
lemma step_cost_of_unit_multiplier
    ensures step_cost term.empty CX (Linear [LE_X] [1]) == 1 + 3 + 1 + 9

# A `let` as a leaf of the e-graph: `(let ((a x)) a)` and the like.
fn leaf k -> t : k~Nat, t~Term
    Let [(b"a", App (Fun k) [])] (Var 0)

# An e-graph with three leaves, and `(g L4 L5)`, two more under an
# application: adding it walks it (its size, 1 + 2 * 4) and compares each
# of its two leaves (size 4 each) with every leaf there is then, at most
# 3 + 2: `8 * 5`. Looking it up adds no leaf: `8 * 3`.
let THREE_LEAVES = added_all [leaf 1, leaf 2, leaf 3]

fn added_all ts -> g : ts~List Term, g~euf.Egraph
    let (g, _) = euf.add_all euf.empty ts
    g
let TWO_UNDER = App (Fun 9) [leaf 4, leaf 5]

lemma let_leaf_size
    ensures term.size (leaf 4) == 4
lemma adding_cost_compares_new_leaves
    ensures adding_cost THREE_LEAVES [TWO_UNDER] == 9 + 8 * 5
lemma lookup_cost_compares_existing_leaves
    ensures lookup_cost THREE_LEAVES [TWO_UNDER] == 9 + 8 * 3
lemma adding_cost_without_leaves
    ensures adding_cost THREE_LEAVES [CX] == 1

# Telling new steps from known ones (`fresh_of`): a step's size, a unit,
# and the sizes of the steps in its bucket. `(<= x y)` twice: the second is
# compared with the first. Three steps of size 3 in a table of two buckets:
# all three hash to the first, so the second is compared with one step and
# the third with two; and the third grows the table, each step hashed
# again (the table's weight and its own).
let STEP = EqLe CX CY

lemma fresh_of_compares_repeated_step
    ensures (fresh_of [STEP, STEP] (steps_for 1) [] 1000).left == 1000 - (2 * step_size STEP + 1) - (step_size STEP + 1)
lemma step_size_of_eq_le
    ensures step_size STEP == 3
lemma fresh_of_grows_table
    ensures (fresh_of [EqLe CX CY, EqGe CX CY, Split CX CY] (steps_for 1) [] 1000).left
            == 1000 - 3 * (3 + 1) - (3 + 2 * 3) - 3 * 3
lemma step_hash_same_bucket
    ensures list.map (\s -> step_hash s % 2) [EqLe CX CY, EqGe CX CY, Split CX CY] == [0, 0, 0]

# On a concatenation nested `n` deep, of size `3 n + 1`, the every-round
# pass (`sequences`) makes the steps at the `seq.len` alone, `LenNonneg`
# and `LenConcat`, charged a unit, the size and the two steps; the same
# `seq.len` again costs its size and one comparison of that size, and
# makes no step. In the nest's class, `in_classes` makes the step at the
# nest alone (`member_steps`), charged adding it, its one member and the
# step. These pin the charges and the steps, not the work done: a `check`
# sees values.
fn nest n -> t : n~Nat, t~Term
    decreasing n
    if n == 0 then CX else App (Prim SeqConcat) [nest (n - 1), App (Prim SeqUnit) [CX]]

let DEEP = App (Prim SeqLen) [nest 1000]

lemma nest_size
    ensures term.size (nest 1000) == 3001
lemma sequences_charges_deep_len
    ensures (sequences [DEEP] [] [] (atoms_for 0) 100000).left == 100000 - (1 + 3001 + 2)
lemma sequences_charges_repeated_len
    ensures (sequences [DEEP, DEEP] [] [] (atoms_for 0) 100000).left == 100000 - (1 + 3001 + 2) - (1 + 3001 + (1 + 3001))
lemma sequences_measures_once
    ensures len (sequences [DEEP, DEEP] [] [] (atoms_for 0) 100000).measured == 1
lemma sequences_steps_at_two_lens
    ensures len (sequences [DEEP, App (Prim SeqLen) [nest 999]] [] [] (atoms_for 0) 100000).steps == 4
lemma sequences_steps_at_len_alone
    ensures (sequences [DEEP] [] [] (atoms_for 0) 100000).steps == top_steps (nest 1000)

# The `seq.nth` terms the walk meets, each once, in a table
# (`index_term`): the first in a table of one bucket costs its size to
# hash; the second, its size, its size again for the term in its bucket,
# and the table's growth to 4 buckets, a unit per term and per bucket. A
# term met again is found, not added.
let NTH_A = App (Prim SeqNth) [CX, App (Num 0) []]
let NTH_B = App (Prim SeqNth) [CY, App (Num 0) []]
let NTH_FIRST = index_term (atoms_for 0) NTH_A (term.size NTH_A)
let NTH_SECOND = index_term NTH_FIRST.indexed NTH_B (term.size NTH_B)

lemma index_term_first_term
    ensures NTH_FIRST.indexed.terms == [NTH_A] and NTH_FIRST.cost == term.size NTH_A
lemma index_term_grows_to_four
    ensures NTH_SECOND.indexed.terms == [NTH_B, NTH_A] and len NTH_SECOND.indexed.buckets == 4
lemma index_term_second_cost
    ensures NTH_SECOND.cost == term.size NTH_B + term.size NTH_B + (1 + 4)
lemma index_term_finds_term_again
    ensures (index_term NTH_SECOND.indexed NTH_A (term.size NTH_A)).indexed.count == 2
lemma index_term_cost_of_found_term
    ensures (index_term NTH_SECOND.indexed NTH_A (term.size NTH_A)).cost
            == term.size NTH_A * (1 + len NTH_SECOND.indexed.buckets[hash NTH_A 3 % len NTH_SECOND.indexed.buckets])
# In the walk, a `seq.nth` costs a unit and `index_term`'s charge.
lemma sequences_charges_nth
    ensures (sequences [NTH_A] [] [] (atoms_for 0) 1000).left == 1000 - (1 + term.size NTH_A)
lemma sequences_indexes_nth_once
    ensures (sequences [NTH_A, NTH_B, NTH_A] [] [] (atoms_for 0) 1000).indexed.terms == [NTH_B, NTH_A]

let NESTED = in_classes WITH_S euf.empty [(nest 1000, 3001)] [] [] [] 100000

lemma in_classes_nest_done
    ensures NESTED.done and NESTED.complete
lemma in_classes_nest_step_alone
    ensures NESTED.steps == drop 1 (top_steps (nest 1000))
lemma in_classes_nest_charges
    ensures NESTED.left == 100000 - adding_sized euf.empty (nest 1000) 3001 - (1 + 1)

# The gate on a nest 100 deep whose levels are all measured, as the rounds
# leave it: each level, the unit and `x` in a class of its own. A step at
# each concatenation and at the unit, none at `x`; charged, per level,
# adding it (the first adds the whole nest, the others find it) and
# comparing its class with those looked in before, and a unit for its one
# member and one for its step: 20607 in all. Of that, 15253 is adding the
# levels (each its size, found or not: the sum of the sizes, which grows
# with the square of the levels), 5151 comparing the classes with those
# looked in (`roots`, which grows the same way), and 203 the members and
# steps.
fn levels n -> r : n~Nat, r~List (Term, Nat)
    decreasing n
    if n == 0 then [(CX, 1)] else (nest n, term.size (nest n)) :: levels (n - 1)

let ALL_LEVELS = in_classes WITH_S euf.empty ((App (Prim SeqUnit) [CX], 2) :: levels 100) [] [] [] 10000000

lemma in_classes_all_levels_done
    ensures ALL_LEVELS.done and ALL_LEVELS.complete
lemma in_classes_step_per_level
    ensures len ALL_LEVELS.steps == 101
lemma in_classes_all_levels_charges
    ensures ALL_LEVELS.left == 10000000 - 20607

# The every-round pass makes no step at a part: its walk of
# `(seq.len (nest 3))` makes `LenNonneg` and `LenConcat` there, and
# measures the nest alone.
let SHALLOW = sequences_of (array.from [App (Prim SeqLen) [nest 3]]) (Walk True 0 None [] (atoms_for 0)) 1000

lemma sequences_of_no_step_at_part
    ensures SHALLOW.steps == top_steps (nest 3)
lemma sequences_of_measures_nest_alone
    ensures SHALLOW.lengths.measured == [(nest 3, 10)]

# A sequence measured before makes no step in `sequences` again: the
# lengths of every part of a nest 100 deep, measured once, make none the
# second time.
fn part_lengths n -> r : n~Nat, r~List Term
    decreasing n
    if n == 0 then [App (Prim SeqLen) [CX]] else App (Prim SeqLen) [nest (n - 1)] :: App (Prim SeqLen) [App (Prim SeqUnit) [CX]] :: part_lengths (n - 1)

lemma sequences_measured_before_no_step
    ensures (sequences (part_lengths 100) [] (sequences (part_lengths 100) [] [] (atoms_for 0) 10000000).measured (atoms_for 0) 10000000).steps == []

# A walk off (the first round's atoms have no `seq.len`) has walked
# nothing and makes no step. A new step's clause with a `seq.len` turns
# it on (`turned`, as `again` does), charged a unit per term of the
# clause's atoms: `(= (seq.len x) (seq.len y))` has five. One without
# leaves it off, charged the same way; one on is given back uncharged.
# Turned on, the next round's walk measures from the first atom.
let OFF = Walk False 0 None [] (atoms_for 0)
let LEN_X = App (Prim SeqLen) [CX]
let LEN_Y = App (Prim SeqLen) [CY]
let LEN_CONG = Input [Lit True (cert.eq LEN_X LEN_Y)] (Cong (Prim SeqLen) [CX] [CY])
let PLAIN = Input [Lit True (cert.eq CX CY)] (Cong (Fun 7) [CX] [CY])
let ON = turned OFF [LEN_CONG] 1000

lemma walk_off_makes_no_step
    ensures (sequences_of (array.from [DEEP]) OFF 100000).steps == []
lemma turned_on_by_len_clause
    ensures ON.done and ON.lengths.active and ON.left == 1000 - 5
lemma turned_stays_off_without_len
    ensures (turned OFF [PLAIN] 1000).done and not (turned OFF [PLAIN] 1000).lengths.active and (turned OFF [PLAIN] 1000).left == 1000 - 3
lemma turned_on_walk_uncharged
    ensures (turned (Walk True 0 None [] (atoms_for 0)) [LEN_CONG] 1000).left == 1000
lemma turned_runs_out
    ensures not (turned OFF [LEN_CONG] 4).done
# A `seq.nth` turns the walk on too (`starts_walk`), a `seq.len`'s
# sequence alone not.
lemma starts_walk_on_nth_not_seq
    ensures starts_walk NTH_A and starts_walk LEN_X and not (starts_walk CX)
lemma turned_on_by_nth
    ensures (turned OFF [Input [Lit True (App (Prim term.Le) [NTH_A, App (Num 0) []])] (cert.Fact 0)] 1000).lengths.active
lemma turned_on_measures_from_first_atom
    ensures (sequences_of (array.from [cert.eq LEN_X LEN_Y]) ON.lengths 1000).steps == [LenNonneg CX, LenNonneg CY]

# The carried walk is checked: the atom at `walked - 1` must be the last
# walked, else the round answers `Unsupported` (`Unexpected`).
let WALKED = Walk True 2 (Some CY) [] (atoms_for 0)

lemma still_first_with_last_walked
    ensures still_first (array.from [CX, CY, CX]) WALKED
lemma still_first_rejects_moved_atom
    ensures not (still_first (array.from [CY, CX]) WALKED)
lemma still_first_rejects_short_atoms
    ensures not (still_first (array.from [CY]) WALKED)
lemma sequences_of_flags_changed_atoms
    ensures (sequences_of (array.from [CY, CX]) WALKED 1000).unexpected != None
lemma sequences_of_accepts_same_atoms
    ensures (sequences_of (array.from [CX, CY, CX]) WALKED 1000).unexpected == None

# Through `rounds`: a walk said to have walked an atom the first round
# doesn't have answers `Unsupported` there, where the walk that has
# walked nothing proves `(<= 0 (seq.len s))`.
let WITH_S = match term.context [term.DeclareFun (term.FunDecl b"s" [] (term.Seq term.Int) term.Constant)]
    Ok c  -> c
    Err _ -> term.empty
let S_NONNEG = App (Prim term.Le) [App (Num 0) [], App (Prim SeqLen) [App (Fun 0) []]]

lemma rounds_fresh_walk_proves
    ensures verdict (solve_from (prepare WITH_S) S_NONNEG (Limits 100000) (Walk True 0 None [] (atoms_for 0))).answer == Proved
lemma rounds_stale_walk_unsupported
    ensures verdict (solve_from (prepare WITH_S) S_NONNEG (Limits 100000) WALKED).answer
            == GaveUp (Unsupported "the atoms the length pass walked changed between rounds")

# The switch in `again`: with the walk off and a new step whose clause has
# a `seq.len` (`(= (seq.len s) (seq.len t))`, a congruence), the next
# round's walk measures `s` and `t` and their `LenNonneg`s take two more
# rounds: 4 rounds, where a walk left off ends after 2.
let WITH_ST = match term.context [term.DeclareFun (term.FunDecl b"s" [] (term.Seq term.Int) term.Constant), term.DeclareFun (term.FunDecl b"t" [] (term.Seq term.Int) term.Constant)]
    Ok c  -> c
    Err _ -> term.empty
let LEN_STEP = Cong (Prim SeqLen) [App (Fun 0) []] [App (Fun 1) []]
let SWITCHED = again (prepare WITH_ST) (App (Boolean False) []) (Limits 100000) [] (atoms_for 0) base_for [] (steps_for 0) [] OFF [LEN_STEP] 100000 100000 1 []

lemma again_switches_walk_on
    ensures SWITCHED.rounds == 4

# The gate's `ite` steps (`term_steps`): at `(ite (not (> n 10)) n 10)`,
# `IteThen` and `IteElse`, then the structure clauses of the condition, a
# connective (`(not (> n 10))` false or `(> n 10)` false, and one of them
# true), so that the search splits on `(> n 10)`, which arithmetic
# reads. A `Bool` `ite` gets no step.
let WITH_N = match term.context [term.DeclareFun (term.FunDecl b"n" [] term.Int term.Constant)]
    Ok c  -> c
    Err _ -> term.empty
let N = App (Fun 0) []
let ABOVE = App (Prim term.Gt) [N, App (Num 10) []]
let NOT_ABOVE = App (Prim term.Not) [ABOVE]
let CLAMP = App (Prim Ite) [NOT_ABOVE, N, App (Num 10) []]
let CLAMPED = App (Prim term.Le) [CLAMP, App (Num 10) []]

lemma term_steps_ite_and_condition
    ensures (term_steps WITH_N (array.from [CLAMPED]) 1000).steps
            == [IteThen CLAMP, IteElse CLAMP, cert.Structure NOT_ABOVE 0, cert.Structure NOT_ABOVE 1]
let ONE = term_steps WITH_N (array.from [CLAMPED]) 1000

# Charged 63: a unit for the atom and nine for the terms walked
# (`applications`), 20 for the `ite`'s sort (`term.sorted`), 14 for its two
# steps (twice its size, 7), and `expand`'s 19: a unit for the root
# (`walked_all`); four for the `not` (a unit, a unit for its one part, and
# two for `firsts` and `list.all` over its sort); for `(> n 10)`, a unit
# for its `term.structure` and eight for its sort (`term.sorted`); two for
# the `not`'s sort from its part's (`term.apply_cost`); and three for
# making its clauses, a unit per `cert.structure_clause` asked
# (`clause_work`); pinned, so that dropping any of them shows.
lemma term_steps_ite_charges
    ensures ONE.done and term.sort_cost (term.signature WITH_N) [] ABOVE == 8 and ONE.left == 937
lemma term_steps_ite_runs_out
    ensures not (term_steps WITH_N (array.from [CLAMPED]) 10).done
let BOOL_ITE = term_steps WITH_N (array.from [App (Prim Ite) [ABOVE, ABOVE, NOT_ABOVE]]) 1000

lemma term_steps_bool_ite_none
    ensures BOOL_ITE.done and BOOL_ITE.steps == []
# A condition that is an `and`: its structure clauses, three for two parts.
let BOTH = App (Prim term.And) [ABOVE, App (Prim term.Gt) [N, App (Num 20) []]]
let CLAMP_BOTH = App (Prim Ite) [BOTH, N, App (Num 10) []]

lemma term_steps_and_condition
    ensures (term_steps WITH_N (array.from [App (Prim term.Le) [CLAMP_BOTH, App (Num 10) []]]) 1000).steps
            == [IteThen CLAMP_BOTH, IteElse CLAMP_BOTH, cert.Structure BOTH 0, cert.Structure BOTH 1, cert.Structure BOTH 2]
# An `ite` inside another's condition: the walk goes through the
# condition, so both get their steps, the outer first.
let INNER = App (Prim Ite) [ABOVE, N, App (Num 5) []]
let OUTER = App (Prim Ite) [App (Prim term.Gt) [INNER, App (Num 10) []], N, App (Num 10) []]

lemma term_steps_nested_ite
    ensures (term_steps WITH_N (array.from [App (Prim term.Le) [OUTER, App (Num 10) []]]) 1000).steps
            == [IteThen OUTER, IteElse OUTER, IteThen INNER, IteElse INNER]
# The same `ite` in two atoms: its steps twice, as the walk meets it, and
# its condition's structure clauses twice (`expand` keeps no record of the
# connectives it has expanded); `fresh_of` keeps one of each.
lemma term_steps_same_ite_twice
    ensures (term_steps WITH_N (array.from [CLAMPED, App (Prim term.Ge) [CLAMP, App (Num 0) []]]) 1000).steps
            == [IteThen CLAMP, IteElse CLAMP, IteThen CLAMP, IteElse CLAMP, cert.Structure NOT_ABOVE 0, cert.Structure NOT_ABOVE 1,
                cert.Structure NOT_ABOVE 0, cert.Structure NOT_ABOVE 1]
# Under a `lambda` the walk doesn't look: no step.
let UNDER = App (Prim term.Select) [Lam b"y" term.Int (App (Prim Ite) [App (Prim term.Gt) [Var 0, App (Num 0) []], Var 0, App (Num 0) []]), N]

lemma term_steps_not_under_lambda
    ensures (term_steps WITH_N (array.from [App (Prim term.Ge) [UNDER, App (Num 0) []]]) 1000).steps == []
# Through `solve`: with `n >= 0`, the clamp is at most 10, by a
# refutation `cert.checks` accepts (`Proved` is given only then). Without
# the condition's structure clauses it is `Incomplete`: `(not (> n 10))`
# would be an atom arithmetic doesn't read (measured: the golden
# `ite_clamp` is `unknown` without them).
let N_NONNEG = match term.context [term.DeclareFun (term.FunDecl b"n" [] term.Int term.Constant), term.Assert (App (Prim term.Ge) [N, App (Num 0) []]) None]
    Ok c  -> c
    Err _ -> term.empty

lemma solve_proves_clamp
    ensures verdict (solve_from (prepare N_NONNEG) CLAMPED (Limits 100000) (Walk True 0 None [] (atoms_for 0))).answer == Proved

# A condition `gather` expanded already, the fact `(not (> n 10))`: the
# gate makes its structure clauses again, and the round adds them again,
# since what `fresh_of` knows starts empty (`steps_for`), not with
# `gather`'s steps. Repeated clauses change no answer. Seeding what
# `fresh_of` knows with `gather`'s steps was measured on the corpus: no
# answer gained, 6 more rows out of work and 12.2M more work (441.20M
# against 428.97M), since every query pays for hashing them; the repeats
# were found in 75 queries.
let N_CAPPED = match term.context [term.DeclareFun (term.FunDecl b"n" [] term.Int term.Constant), term.Assert NOT_ABOVE None]
    Ok c  -> c
    Err _ -> term.empty
let GATHERED = list.map (\i -> i.step) (gather N_CAPPED CLAMPED 1000).inputs

lemma gather_expands_condition
    ensures contains GATHERED (cert.Structure NOT_ABOVE 0) and contains GATHERED (cert.Structure NOT_ABOVE 1)
lemma term_steps_expands_condition_again
    ensures contains (term_steps N_CAPPED (array.from [CLAMPED]) 1000).steps (cert.Structure NOT_ABOVE 0)
lemma solve_proves_capped_clamp
    ensures verdict (solve_from (prepare N_CAPPED) CLAMPED (Limits 100000) (Walk True 0 None [] (atoms_for 0))).answer == Proved

# A connective two facts share, `(or p q)`, the second fact's part: its
# structure clauses twice, once from each fact, as `expand` walks each
# root as a tree and keeps no record of what it expanded. The walks are
# bounded by the roots' sizes as trees; repeated clauses change no answer.
let WITH_PQR = match term.context [term.DeclareFun (term.FunDecl b"p" [] term.Bool term.Constant), term.DeclareFun (term.FunDecl b"q" [] term.Bool term.Constant), term.DeclareFun (term.FunDecl b"r" [] term.Bool term.Constant), term.Assert (App (Prim term.Or) [App (Fun 0) [], App (Fun 1) []]) None, term.Assert (App (Prim term.And) [App (Prim term.Or) [App (Fun 0) [], App (Fun 1) []], App (Fun 2) []]) None]
    Ok c  -> c
    Err _ -> term.empty
let P_OR_Q = App (Prim term.Or) [App (Fun 0) [], App (Fun 1) []]
let BOTH_FACTS = App (Prim term.And) [P_OR_Q, App (Fun 2) []]

lemma gather_shared_connective_twice
    ensures list.map (\i -> i.step) (gather WITH_PQR (App (Fun 2) []) 1000).inputs
            == [cert.Fact 0, cert.Fact 1, NotGoal, Structure P_OR_Q 0, Structure P_OR_Q 1, Structure P_OR_Q 2, Structure BOTH_FACTS 0,
                Structure BOTH_FACTS 1, Structure BOTH_FACTS 2, Structure P_OR_Q 0, Structure P_OR_Q 1, Structure P_OR_Q 2]
lemma solve_proves_shared_connective
    ensures verdict (solve_from (prepare WITH_PQR) (App (Fun 2) []) (Limits 100000) (Walk True 0 None [] (atoms_for 0))).answer == Proved

# A connective that isn't a `Bool` gets no clauses, nor does one with a
# part that isn't: a one-part `and` has `term.structure`'s shape of a
# connective, but no sort (`term.prim_sort`), so neither it nor an `or`
# with it as a part gives clauses, nor is either taken as the goal (their
# sorts' `Err`, `firsts`' for the `or`). The facts' are as above.
let P = App (Fun 0) []
let Q = App (Fun 1) []
let FACTS_PQR = [cert.Fact 0, cert.Fact 1, Structure P_OR_Q 0, Structure P_OR_Q 1, Structure P_OR_Q 2, Structure BOTH_FACTS 0,
                 Structure BOTH_FACTS 1, Structure BOTH_FACTS 2, Structure P_OR_Q 0, Structure P_OR_Q 1, Structure P_OR_Q 2]

lemma gather_one_part_and_no_clauses
    ensures list.map (\i -> i.step) (gather WITH_PQR (App (Prim term.And) [P]) 1000).inputs == FACTS_PQR
lemma gather_or_of_one_part_and
    ensures list.map (\i -> i.step) (gather WITH_PQR (App (Prim term.Or) [App (Prim term.And) [P], Q]) 1000).inputs == FACTS_PQR

# A connective under a `let`: its parts are `Let binds part`, atoms
# here, and its sort is `term.sorted`'s of the whole term.
let LET_AND = Let [(b"a", P)] (App (Prim term.And) [Var 0, Q])

lemma expand_connective_under_let
    ensures list.map (\i -> i.step) (expand WITH_PQR [LET_AND] 1000).inputs
            == [Structure LET_AND 0, Structure LET_AND 1, Structure LET_AND 2]
# Charged 61, of which `term.sorted`'s cost of the whole term, 11, for its
# sort, and 21 for its clauses (`clause_work`): four calls of
# `cert.structure_clause`, each finding `term.structure` again under the
# `let` (three each, `term.under` mapping the two parts), and five for
# the parts listed and dropped.
lemma let_and_sort_and_clause_work
    ensures term.sort_cost (term.signature WITH_PQR) [] LET_AND == 11 and clause_work (term.structure LET_AND) 2 1 == 21
lemma expand_let_and_charges
    ensures (expand WITH_PQR [LET_AND] 1000).left == 939

# A wide `and`, of 100 parts: making its clauses takes about 100^2 / 2
# steps (`cert.structure_clause` drops `i` parts to reach part `i`), and
# that is charged before they are made (`clause_work`: 5252 of the 5955
# its walk and clauses cost), so a budget that would cover a unit per
# clause runs out.
fn copies n t -> r : n~Nat, t~Term, r~List Term
    decreasing n
    if n == 0 then [] else t :: copies (n - 1) t

let WIDE = App (Prim term.And) (copies 100 P)

lemma clause_work_wide_and
    ensures clause_work (term.structure WIDE) 100 0 == 5252
lemma expand_wide_and_charges
    ensures (expand WITH_PQR [WIDE] 100000).done and (expand WITH_PQR [WIDE] 100000).left == 100000 - 5955
lemma expand_wide_and_one_short
    ensures not (expand WITH_PQR [WIDE] 5954).done
lemma expand_wide_and_clause_budget
    ensures not (expand WITH_PQR [WIDE] 2000).done

# A `Bool` `ite` as a function's argument gets no step, and stays opaque
# to the e-graph: `(f (ite p true true))` and `(f true)` aren't joined.
let WITH_FP = match term.context [term.DeclareFun (term.FunDecl b"f" [term.Bool] term.Int term.Declared), term.DeclareFun (term.FunDecl b"p" [] term.Bool term.Constant)]
    Ok c  -> c
    Err _ -> term.empty
let TRUE = App (Boolean True) []
let F_ITE = App (Prim term.Eq) [App (Fun 0) [App (Prim Ite) [App (Fun 1) [], TRUE, TRUE]], App (Fun 0) [TRUE]]

lemma solve_bool_ite_argument_opaque
    ensures verdict (solve_from (prepare WITH_FP) F_ITE (Limits 100000) (Walk True 0 None [] (atoms_for 0))).answer == GaveUp Incomplete

# How the gate ends: the closure out of fuel first (`complete` false, and
# `done` with it), then the work out, else on with the steps.
lemma ended_closure_out_of_fuel
    ensures ended (ClassSteps [] 5 False False) == Some (Unsupported "the e-graph's closure ran out of fuel adding a measured sequence or a `seq.nth` term")
lemma ended_out_of_work
    ensures ended (ClassSteps [] 0 False True) == Some OutOfWork
lemma ended_goes_on
    ensures ended (ClassSteps [LenUnit CX] 7 True True) == None

# Each class once: `CX` and `CY` in one class, both measured; the
# second is found among the classes looked in (`roots`), adding it and
# that comparison charged, its class's members not again.
fn cx_cy_merged -> g : g~euf.Egraph
    let (two, ks) = euf.add_all euf.empty [CX, CY]
    match ks
        a :: b :: _ -> euf.merge two a b (euf.Given (cert.eq CX CY))
        _           -> two

let MERGED = cx_cy_merged

lemma in_classes_merged_class_once
    ensures (in_classes WITH_S MERGED [(CY, 1), (CX, 1)] [] [] [] 1000).left == 1000 - (1 + 2) - (1 + 1)
lemma adding_sized_is_adding_cost
    ensures adding_sized THREE_LEAVES TWO_UNDER (term.size TWO_UNDER) == adding_cost THREE_LEAVES [TWO_UNDER]

# A measured `let` leaf: adding it compares it with every leaf there is
# (`adding_cost`); its class of one makes no step.
let LET_ALONE = in_classes WITH_S THREE_LEAVES [(leaf 4, 4)] [] [] [] 1000

lemma in_classes_let_alone_no_step
    ensures LET_ALONE.steps == [] and LET_ALONE.done
lemma in_classes_let_alone_charges
    ensures LET_ALONE.left == 1000 - adding_cost THREE_LEAVES [leaf 4] - 1

# The same leaf in one class with a concatenation, as after `(= (let …)
# (seq.++ x y))`: the step at the concatenation.
fn let_with_concat -> g : g~euf.Egraph
    let (two, ks) = euf.add_all euf.empty [leaf 4, App (Prim SeqConcat) [CX, CY]]
    match ks
        a :: b :: _ -> euf.merge two a b (euf.Given (cert.eq (leaf 4) (App (Prim SeqConcat) [CX, CY])))
        _           -> two

lemma in_classes_let_with_concat_step
    ensures (in_classes WITH_S let_with_concat [(leaf 4, 4)] [] [] [] 1000).steps == [LenConcat [CX, CY]]

# The element pass: `(seq.nth x 0)`, only among the atoms' terms
# (`indexed`, as inside a comparison), is added to the e-graph, where `x`'s
# class has a unit `(seq.unit y)` and a concatenation `(seq.++ y x)`; the
# index's class has 0. Both steps are made: `NthUnit y` and
# `NthLeft [y, x] 0`.
let NTH_X = App (Prim SeqNth) [CX, App (Num 0) []]

fn unit_and_concat -> g : g~euf.Egraph
    let (three, ks) = euf.add_all euf.empty [CX, App (Prim SeqUnit) [CY], App (Prim SeqConcat) [CY, CX]]
    match ks
        a :: b :: d :: _ ->
            let one = euf.merge three a b (euf.Given (cert.eq CX (App (Prim SeqUnit) [CY])))
            euf.merge one a d (euf.Given (cert.eq CX (App (Prim SeqConcat) [CY, CX])))
        _                -> three

let UNIT_AND_CONCAT = unit_and_concat
let ELEMENTS = in_classes WITH_S UNIT_AND_CONCAT [] [NTH_X] [] [] 1000

lemma elements_done
    ensures ELEMENTS.done and ELEMENTS.complete
lemma elements_unit_and_left_steps
    ensures len ELEMENTS.steps == 2 and contains ELEMENTS.steps (NthUnit CY)
            and contains ELEMENTS.steps (NthLeft [CY, CX] (App (Num 0) []))
# Charged: adding `(seq.nth x 0)` (`adding_cost`); at it, the one node the
# element pass looks at, a unit, one per member of `x`'s class (3) and of
# `0`'s (1), and one per step (2); and `bool_structure`'s unit per step,
# with finding `NthUnit`'s equality's sort (`NthLeft` names none). `CY`
# isn't declared in `WITH_S`, so that equality has no sort, and no
# element is expanded.
lemma elements_charges
    ensures ELEMENTS.left
            == 1000 - adding_cost UNIT_AND_CONCAT [NTH_X] - (1 + 3 + 1 + 2)
               - (1 + term.sort_cost (term.signature WITH_S) [] (App (Prim SeqNth) [App (Prim SeqUnit) [CY], App (Num 0) []])) - 1
# Without the index's 0, no `NthUnit`; past the work, `OutOfWork`.
lemma elements_no_unit_past_index_zero
    ensures (in_classes WITH_S UNIT_AND_CONCAT [] [App (Prim SeqNth) [CX, App (Num 1) []]] [] [] 1000).steps
            == [NthLeft [CY, CX] (App (Num 1) [])]
# The budgets below what it needs at which it isn't done, none of them:
# running out at any point is `OutOfWork`.
fn elements_short b top -> r : b~Nat, top~Nat, b <= top, r~List Nat
    decreasing top - b
    if b < top
        let rest = elements_short (b + 1) top
        if (in_classes WITH_S UNIT_AND_CONCAT [] [NTH_X] [] [] b).done then b :: rest else rest
    else
        []

lemma elements_short_budget_never_done
    ensures elements_short 0 (1000 - ELEMENTS.left) == []

# The numbering kept (`number_all`): the inputs numbered in two calls, the
# first from a table of one bucket, give the clauses one call gives. The
# first call's two literals make the table grow to four buckets first (two
# units for the literals, four for the buckets, none for the atoms, which
# it has none of); the second's two fit, and cost their two units.
let LE_Y = Lit True (App (Prim term.Le) [CY, App (Num 0) []])
let IN_X = Input [LE_X, LE_Y] (Fact 0)
let IN_Y = Input [LE_Y, LE_X] (Fact 1)
let FIRST = number_all term.empty (atoms_for 0) [IN_X] [] 1000
let SECOND = number_all term.empty FIRST.atoms [IN_Y] FIRST.backwards 1000

lemma atoms_for_zero_one_bucket
    ensures len (atoms_for 0).buckets == 1
lemma number_all_first_grows_table
    ensures FIRST.left == 1000 - (2 + 4) and len FIRST.atoms.buckets == 4
lemma number_all_second_fits
    ensures SECOND.left == 1000 - 2 and SECOND.atoms.count == 2
lemma number_all_two_calls_as_one
    ensures SECOND.backwards == (numbered_clauses term.empty [IN_X, IN_Y] 1000).backwards
lemma number_all_second_clauses
    ensures SECOND.backwards == [[2, 0], [0, 2]]

# A table with atoms grows: three new atoms after `FIRST`'s two, five in
# four buckets, so it grows to sixteen first, charged the three literals,
# the two atoms hashed again and the sixteen buckets. Every earlier atom
# keeps its number; the new ones come after. One unit less, and the
# growth is what runs out.
let LE_1 = Lit True (App (Prim term.Le) [CX, App (Num 1) []])
let LE_2 = Lit True (App (Prim term.Le) [CX, App (Num 2) []])
let LE_3 = Lit True (App (Prim term.Le) [CX, App (Num 3) []])
let IN_3 = Input [LE_1, LE_2, LE_3] (Fact 2)
let GROWN = number_all term.empty FIRST.atoms [IN_3] FIRST.backwards 1000

lemma number_all_grows_to_sixteen
    ensures GROWN.done and GROWN.left == 1000 - (3 + 2 + 16) and len GROWN.atoms.buckets == 16
lemma number_all_keeps_atom_numbers
    ensures list.map (\l -> (atom_number term.empty GROWN.atoms l.atom 1000).number) [LE_X, LE_Y, LE_1, LE_2, LE_3] == [0, 1, 2, 3, 4]
lemma atom_number_finds_known_atom
    ensures (atom_number term.empty GROWN.atoms LE_X.atom 1000).atoms.count == 5
lemma number_all_grown_as_one_call
    ensures GROWN.backwards == (numbered_clauses term.empty [IN_X, IN_3] 1000).backwards
lemma number_all_exact_budget
    ensures (number_all term.empty FIRST.atoms [IN_3] FIRST.backwards (3 + 2 + 16)).done
lemma number_all_one_short_at_growth
    ensures not (number_all term.empty FIRST.atoms [IN_3] FIRST.backwards (3 + 2 + 15)).done

# An equality's sort is found when it is numbered, and only then: an atom
# in two inputs is charged it once.
let EQ_XY = Lit True (cert.eq CX CY)
let TWICE = number_all term.empty (atoms_for 2) [Input [EQ_XY] (Fact 0), Input [EQ_XY] (Fact 1)] [] 1000

lemma sorting_charges_equality
    ensures sorting term.empty (cert.eq CX CY) >= 1
lemma number_all_sorts_atom_once
    ensures TWICE.left == 1000 - 2 - sorting term.empty (cert.eq CX CY) and TWICE.atoms.sorts == [None]

# The sorts kept, by kind: `Int`, `Bool`, and a datatype's, under a
# context with a datatype `D` and a constant `x` of it; `None` for an
# atom that isn't an equality.
let WITH_D = match term.context [term.DeclareDatatypes [term.Datatype b"D" [] [term.Ctor b"mk" []]], term.DeclareFun (term.FunDecl b"x" [] (term.Data 0 []) term.Constant)]
    Ok c  -> c
    Err _ -> term.empty
let EQ_INT = cert.eq (App (Num 1) []) (App (Num 2) [])
let EQ_BOOL = cert.eq (App (Boolean True) []) (App (Boolean False) [])
let EQ_D = cert.eq (App (Fun 0) []) (App (Fun 0) [])
let KINDS = number_all WITH_D (atoms_for 4) [Input [Lit True EQ_INT, Lit True EQ_BOOL, Lit True EQ_D, LE_X] (Fact 0)] [] 1000

lemma number_all_keeps_sorts_by_kind
    ensures KINDS.done and KINDS.atoms.sorts == [None, Some (term.Data 0 []), Some term.Bool, Some term.Int]
lemma kinds_kept
    ensures kept WITH_D KINDS.atoms

# Reading an equality charges its sides only if they are `Int`s.
lemma reading_atom_without_sort
    ensures reading_atom EQ_INT None == 2
lemma reading_atom_int_sides
    ensures reading_atom EQ_INT (Some term.Int) == 2 + term.size (App (Num 1) []) + term.size (App (Num 2) []) + lia.made_sum (App (Num 1) []) + lia.made_sum (App (Num 2) [])
lemma reading_atom_int_charges_more
    ensures reading_atom EQ_INT (Some term.Int) > 2

# A known equality atom costs its literal's unit and nothing more, in a
# later `number_all` too.
let AGAIN = number_all term.empty TWICE.atoms [Input [EQ_XY] (Fact 2)] TWICE.backwards 1000

lemma number_all_known_equality_unit
    ensures AGAIN.left == 1000 - 1 and AGAIN.atoms.count == 1

# Growing keeps the sorts.
lemma rehash_keeps_sorts
    ensures (rehash KINDS.atoms 64).sorts == KINDS.atoms.sorts

# Running out exactly at the sort: one unit less than the literal and the
# sort, and numbering stops.
lemma number_all_exact_at_sort
    ensures (number_all term.empty (atoms_for 1) [Input [EQ_XY] (Fact 0)] [] (1 + sorting term.empty (cert.eq CX CY))).done
lemma number_all_out_at_sort
    ensures not (number_all term.empty (atoms_for 1) [Input [EQ_XY] (Fact 0)] [] (sorting term.empty (cert.eq CX CY))).done

# The atoms' terms in the e-graph (`based_on`): an equality's sides (a
# `Bool` equality's too), not a comparison's, each term once (`x` of
# `(= x x)`).
# `based_on` where its preconditions hold.
fn base_of c base ts ss budget -> r : c~Context, base~Base, ts~List Term, ss~List (Option term.Sort), budget~Nat, r~Extended
    if shaped c base.terms base.sides and extends ts base.terms and sorted_as c ts ss and len ss == len ts
        based_on c base ts ss (len ts) budget
    else
        Extended base 0 False

let BASE = base_of WITH_D base_for KINDS.atoms.terms KINDS.atoms.sorts 1000
lemma based_on_adds_sides
    ensures BASE.done and BASE.base.count == 4 and euf.size BASE.base.graph == 5
lemma based_on_sides
    ensures BASE.base.sides == [Neither, Pair 4 4, Pair 2 3, Pair 0 1]
lemma based_on_charges
    ensures BASE.left
            == 1000 - adding_cost euf.empty [App (Num 1) [], App (Num 2) []] - adding_cost euf.empty [App (Boolean True) [], App (Boolean False) []]
               - adding_cost euf.empty [App (Fun 0) [], App (Fun 0) []]
# The next round: the atoms already there cost nothing, a new one its
# terms, and its sides that are there keep their numbers.
lemma based_on_known_atoms_free
    ensures (base_of WITH_D BASE.base KINDS.atoms.terms KINDS.atoms.sorts 1000).left == 1000
let EQ_13 = cert.eq (App (Num 1) []) (App (Num 3) [])
let NEXT = base_of WITH_D BASE.base (EQ_13 :: KINDS.atoms.terms) (Some term.Int :: KINDS.atoms.sorts) 1000
lemma based_on_new_atom_keeps_numbers
    ensures NEXT.done and NEXT.base.sides == Pair 0 5 :: BASE.base.sides and euf.size NEXT.base.graph == 6
lemma based_on_new_atom_charges
    ensures NEXT.left == 1000 - adding_cost BASE.base.graph [App (Num 1) [], App (Num 3) []]
# A round's merges stay out of the base the next round starts from.
lemma merges_stay_out_of_base
    ensures euf.equal (merged BASE.base.graph [(0, 1, EQ_INT)]) 0 1 and not (euf.equal BASE.base.graph 0 1)
# Running out exactly at an atom's terms.
lemma based_on_exact_budget
    ensures (base_of WITH_D base_for [EQ_INT] [Some term.Int] (adding_cost euf.empty [App (Num 1) [], App (Num 2) []])).done
lemma based_on_one_short
    ensures not (base_of WITH_D base_for [EQ_INT] [Some term.Int] (adding_cost euf.empty [App (Num 1) [], App (Num 2) []] - 1)).done
# A side that isn't a term of the e-graph ends the check (`Stray`), and
# isn't merged.
let STRAY_ATOMS = array.from [EQ_INT]
let STRAY_SIDES = array.from [Pair 5 6]
lemma equality_stray_side
    ensures len STRAY_SIDES == len STRAY_ATOMS
            and (equality WITH_D STRAY_ATOMS euf.empty STRAY_SIDES (array.from [True]) [] (Walk True 0 None [] (atoms_for 0)) 1000).found == Stray
# The same through an equality assigned false, whose sides aren't merged
# but compared.
lemma equality_stray_side_assigned_false
    ensures len STRAY_SIDES == len STRAY_ATOMS
            and (equality WITH_D STRAY_ATOMS euf.empty STRAY_SIDES (array.from [False]) [] (Walk True 0 None [] (atoms_for 0)) 1000).found == Stray
# A predicate (`p`, a `Bool` constant) is added as itself (`Single`).
let WITH_P = match term.context [term.DeclareFun (term.FunDecl b"p" [] term.Bool term.Constant)]
    Ok c  -> c
    Err _ -> term.empty
let HOLDS = App (Fun 0) []
let PREDICATE = base_of WITH_P base_for [HOLDS] [None] 1000
lemma based_on_predicate_single
    ensures is_predicate HOLDS and PREDICATE.done and PREDICATE.base.sides == [Single 0]
lemma based_on_predicate_charges
    ensures PREDICATE.left == 1000 - adding_cost euf.empty [HOLDS]

# Every conflict of a pass becomes steps (`conflicts_steps`), in `lia`'s
# order: `y <= 0`, `x - y <= 0`, `x <= 0` and `x >= 1` give two, each its
# `Linear` step (`lia_checks` has how they are found).
let TWO_WAYS = [Lit True (App (Prim term.Le) [CY, App (Num 0) []]), Lit True (App (Prim term.Le) [App (Prim term.Sub) [CX, CY], App (Num 0) []]),
                Lit True (App (Prim term.Le) [CX, App (Num 0) []]), Lit True (App (Prim term.Ge) [CX, App (Num 1) []])]
let TWO_WAYS_FOUND = (lia.refute TWO_WAYS 10000).found
let TWO_WAYS_STEPS = match TWO_WAYS_FOUND
    Conflict first more -> (conflicts_steps euf.empty (list.map (\l -> (l, Assigned)) TWO_WAYS) first more 10000).steps
    _                   -> []
lemma conflicts_steps_two_linear
    ensures TWO_WAYS_STEPS
            == [Linear [Lit True (App (Prim term.Le) [CX, App (Num 0) []]), Lit True (App (Prim term.Ge) [CX, App (Num 1) []])] [1, 1],
                Linear [Lit True (App (Prim term.Le) [CY, App (Num 0) []]), Lit True (App (Prim term.Le) [App (Prim term.Sub) [CX, CY], App (Num 0) []]),
                        Lit True (App (Prim term.Ge) [CX, App (Num 1) []])] [1, 1, 1]]
# Literals that aren't atoms: an `Implied` one's step comes before the
# `Linear` step; a `Class` one with no explanation (two terms the e-graph
# never put in one class) in the second conflict ends the check, as it
# would in the first: a bug, never an answer.
fn two_ways_more o more budget -> r : o~Origin, more~List lia.Combination, budget~Nat, r~Shared
    let lits = match TWO_WAYS
        [a, b, c, d] -> [(a, Assigned), (b, o), (c, Assigned), (d, Assigned)]
        _            -> []
    match TWO_WAYS_FOUND
        Conflict first _ -> conflicts_steps euf.empty lits first more budget
        _                -> Shared [] None 0
fn two_ways_with o budget -> r : o~Origin, budget~Nat, r~Shared
    match TWO_WAYS_FOUND
        Conflict _ more -> two_ways_more o more budget
        _               -> Shared [] None 0
let FIRST_LINEAR = Linear [Lit True (App (Prim term.Le) [CX, App (Num 0) []]), Lit True (App (Prim term.Ge) [CX, App (Num 1) []])] [1, 1]
let SECOND_LINEAR = Linear [Lit True (App (Prim term.Le) [CY, App (Num 0) []]),
                            Lit True (App (Prim term.Le) [App (Prim term.Sub) [CX, CY], App (Num 0) []]),
                            Lit True (App (Prim term.Ge) [CX, App (Num 1) []])] [1, 1, 1]
lemma conflicts_steps_implied_first
    ensures (two_ways_with (Implied (EqLe CX CY)) 10000).steps == [FIRST_LINEAR, EqLe CX CY, SECOND_LINEAR]
lemma conflicts_steps_unexplained_class
    ensures (two_ways_with (Class 0 1 (EqLe CX CY)) 10000).steps == []
          and (two_ways_with (Class 0 1 (EqLe CX CY)) 10000).stop == Some (Unsupported "two terms the e-graph put in one class have no explanation")
# The charges: each conflict as `conflict_steps` charges it, and the
# second also its matching (`origins` again: a unit per literal given and
# their sizes). Running out at the second conflict keeps the first's
# steps: too little for its matching leaves that budget unspent; running
# out inside it leaves nothing.
let ASSIGNED = list.map (\l -> (l, Assigned)) TWO_WAYS
let FIRST_WORK = match TWO_WAYS_FOUND
    Conflict first _ -> 10000 - (conflict_steps euf.empty ASSIGNED first.lits first.ks 10000).left
    _                -> 0
let SECOND_WORK = match TWO_WAYS_FOUND
    Conflict _ [second] -> 10000 - (conflict_steps euf.empty ASSIGNED second.lits second.ks 10000).left
    _                   -> 0
let MATCHING = len ASSIGNED + sizes_of ASSIGNED
lemma two_ways_work_positive
    ensures MATCHING == 18 and FIRST_WORK > 0 and SECOND_WORK > 0
lemma conflicts_steps_charges
    ensures (two_ways_with Assigned 10000).steps == [FIRST_LINEAR, SECOND_LINEAR]
            and (two_ways_with Assigned 10000).left == 10000 - FIRST_WORK - MATCHING - SECOND_WORK
lemma conflicts_steps_first_only
    ensures (two_ways_with Assigned FIRST_WORK).steps == [FIRST_LINEAR] and (two_ways_with Assigned FIRST_WORK).stop == None
lemma conflicts_steps_short_of_matching
    ensures (two_ways_with Assigned (FIRST_WORK + MATCHING - 1)).steps == [FIRST_LINEAR]
            and (two_ways_with Assigned (FIRST_WORK + MATCHING - 1)).left == MATCHING - 1
lemma conflicts_steps_out_in_second
    ensures (two_ways_with Assigned (FIRST_WORK + MATCHING + 1)).steps == [FIRST_LINEAR]
            and (two_ways_with Assigned (FIRST_WORK + MATCHING + 1)).left == 0
lemma conflicts_steps_out_in_first
    ensures (two_ways_with Assigned (FIRST_WORK - 1)).stop == Some OutOfWork
# Three conflicts, the second running out: the first's steps, and the
# third isn't tried.
let THREE = match TWO_WAYS_FOUND
    Conflict first [second] -> two_ways_more Assigned [second, first] (FIRST_WORK + MATCHING + 1)
    _                       -> Shared [] None 1
lemma conflicts_steps_third_not_tried
    ensures THREE.steps == [FIRST_LINEAR] and THREE.stop == None and THREE.left == 0

# Root literals first (`root_first`, #1024): `x <= 0` alone has no
# conflict, so the pass on all three runs with the work left, after
# counting both lists (1 and 3), numbering the root literals' terms (an
# entry for each of the e-graph's 2 terms, and their 1) and the root
# pass's work. `x <= 0` and `x >= 1` together refute: the pass on all
# three never runs.
let R_LE = lia.Numbered (Lit True (App (Prim term.Le) [CX, App (Num 0) []])) [(0, 1)] 0
let R_GE = lia.Numbered (Lit True (App (Prim term.Ge) [CX, App (Num 1) []])) [(0, -1)] (0 - 1)
let R_OTHER = lia.Numbered (Lit True (App (Prim term.Le) [CY, App (Num 5) []])) [(1, 1)] 5
# The same, as `arithmetic` gives them to `root_first`: numbered again, none new.
let RN_THREE = renumbered [R_LE, R_GE, R_OTHER] (array.repeat 2 None) 0 [] 0 0
let RN_TWO = renumbered [R_LE, R_GE] (array.repeat 2 None) 0 [] 0 0
fn spent ns n budget -> r : ns~List lia.Numbered, n~Nat, budget~Nat, r~Nat
    budget - (lia.refute_numbered ns n budget).left
let ROOT_FEASIBLE = root_first [R_LE] RN_THREE [] 3 0 2 10000
lemma root_first_feasible_then_all
    ensures ROOT_FEASIBLE.searched.found == (lia.refute_numbered [R_LE, R_GE, R_OTHER] 2 10000).found and not ROOT_FEASIBLE.root
            and ROOT_FEASIBLE.searched.left == 10000 - 4 - 3 - spent [R_LE] 1 10000 - spent [R_LE, R_GE, R_OTHER] 2 10000
let ROOT_CONFLICT = root_first [R_LE, R_GE] RN_THREE [] 3 0 2 10000
lemma root_first_conflict_final
    ensures ROOT_CONFLICT.root and ROOT_CONFLICT.searched.found == (lia.refute_numbered [R_LE, R_GE] 1 10000).found
            and ROOT_CONFLICT.searched.left == 10000 - 5 - 4 - spent [R_LE, R_GE] 1 10000
# No root literals, or all of them: the one pass, with no root pass's
# charges (counting only when there are some).
lemma root_first_without_roots
    ensures root_first [] RN_TWO [] 2 0 1 10000 == Tried (lia.refute_numbered [R_LE, R_GE] 1 10000) False
lemma root_first_all_roots
    ensures not (root_first [R_LE, R_GE] RN_TWO [] 2 0 1 10000).root
            and (root_first [R_LE, R_GE] RN_TWO [] 2 0 1 10000).searched.left + 4 == (lia.refute_numbered [R_LE, R_GE] 1 10000).left
# Running out: before counting (3 of its 4), before numbering (6 of the
# 7), and inside the root pass (one unit short of its work). A root
# pass that runs out is final: the pass on all three never runs.
lemma root_first_out_before_counting
    ensures root_first [R_LE] RN_THREE [] 3 0 2 3 == Tried (lia.Searched lia.NoWork 0) False
lemma root_first_out_before_numbering
    ensures root_first [R_LE] RN_THREE [] 3 0 2 6 == Tried (lia.Searched lia.NoWork 0) False
lemma root_first_out_in_root_pass
    ensures (root_first [R_LE] RN_THREE [] 3 0 2 (7 + spent [R_LE] 1 10000 - 1)).searched.found == lia.NoWork
            and (root_first [R_LE] RN_THREE [] 3 0 2 (7 + spent [R_LE] 1 10000 - 1)).root
# The atoms of the unit clauses (`units_of`), in round 1 only
# (`rooting`): charged the atoms and the clauses (4 and 3), and nothing in
# another round.
lemma units_of_marks_unit_atoms
    ensures list.from (units_of [[1], [2, 5], [4]] (array.repeat 4 False)) == [True, False, True, False]
lemma rooting_first_round
    ensures rooting 1 [[1], [2, 5], [4]] 4 100 == Rooting (Some (units_of [[1], [2, 5], [4]] (array.repeat 4 False))) 93 True
lemma rooting_out_of_work
    ensures rooting 1 [[1], [2, 5], [4]] 4 6 == Rooting None 0 False
lemma rooting_later_round_free
    ensures rooting 2 [[1], [2, 5], [4]] 4 6 == Rooting None 6 True
# A literal given twice, as an atom the search assigned and as the `EqGe`
# of a root equality. Matched with every literal given (`origins` takes
# the first equal one), the conflict's steps are its `Linear` alone, with
# nothing tying `x >= y` to the root equality; matched with the root
# literals alone (`matched`, for the root pass's), the `EqGe` step comes
# first. Picking the root literals out costs a unit per literal given.
let SHARED = Lit True (App (Prim term.Ge) [CX, CY])
let SHARED_ENTRIES = [LiaLit SHARED Assigned False, LiaLit SHARED (Implied (EqGe CX CY)) True]
let SHARED_LITS = [(SHARED, Assigned), (SHARED, Implied (EqGe CX CY))]
lemma matched_roots_implied
    ensures matched True SHARED_ENTRIES SHARED_LITS 10 == Matched [(SHARED, Implied (EqGe CX CY))] 8 True
lemma matched_out_of_work
    ensures matched True SHARED_ENTRIES SHARED_LITS 1 == Matched [] 0 False
lemma matched_all_lits
    ensures matched False SHARED_ENTRIES SHARED_LITS 1 == Matched SHARED_LITS 1 True
lemma conflict_steps_linear_alone
    ensures (conflict_steps euf.empty SHARED_LITS [SHARED] [1] 1000).steps == [Linear [SHARED] [1]]
lemma conflict_steps_root_eq_ge_first
    ensures (conflict_steps euf.empty (matched True SHARED_ENTRIES SHARED_LITS 1000).lits [SHARED] [1] 1000).steps
            == [EqGe CX CY, Linear [SHARED] [1]]

# ── Arithmetic on what changed first (#996) ──────────────────────────────────

let CZ = App (Fun 2) []
fn le_n t k -> l : t~Term, k~Nat, l~Lit
    Lit True (App (Prim term.Le) [t, App (Num k) []])
fn ge_n t k -> l : t~Term, k~Nat, l~Lit
    Lit True (App (Prim term.Ge) [t, App (Num k) []])
let X_LE_Y = Lit True (App (Prim term.Le) [App (Prim term.Sub) [CX, CY], App (Num 0) []])

# Constraints as `arithmetic` makes them for `changed_first`: `opaque`
# numbering their terms in an e-graph, with `flags`, then `renumbered`.
record MadeFor
    all~Renumbered
    flags~List Bool
    given~Nat
    new~Nat

fn made_for ls flags -> r : ls~List Lit, flags~List Bool, r~MadeFor
    let o = opaque euf.empty (list.map (\l -> LiaLit l Assigned False) ls) flags [] [] [] 0 0 [] 100000
    MadeFor (renumbered o.numbered (array.repeat (euf.size o.graph) None) 0 [] 0 0) o.flags o.given o.new

fn first_with ls flags budget -> r : ls~List Lit, flags~List Bool, budget~Nat, r~lia.Searched
    let m = made_for ls flags
    changed_first m.all m.flags m.given m.new budget

fn plain ls budget -> r : ls~List Lit, budget~Nat, r~lia.Searched
    let m = made_for ls []
    lia.refute_numbered m.all.numbered m.all.count budget

# `x <= 0` new, `x >= 1`, `z <= 0` and `z >= 0` not: `lia` is given
# `x <= 0` and `x >= 1` first, and their conflict is the result. Charged
# before it, with 4 constraints of a term each and 2 numbers: the table and
# marking (2 + 4 + 4), one pass that marks nothing new (1 + 4 + 4),
# picking (4), numbering the two again (2 + 2 + 2).
let SUBSET = [le_n CZ 0, ge_n CZ 0, le_n CX 0, ge_n CX 1]
let NEW_X = [False, False, True, False]
let SUBSET_CHARGES = 10 + 9 + 4 + 6
lemma made_for_subset
    ensures made_for SUBSET NEW_X == MadeFor (Renumbered (made_for SUBSET []).all.numbered 2 4 4) NEW_X 4 1
lemma first_with_subset_charges
    ensures first_with SUBSET NEW_X 10000 == plain [le_n CX 0, ge_n CX 1] (10000 - SUBSET_CHARGES)
lemma first_with_subset_conflict
    ensures match (first_with SUBSET NEW_X 10000).found
        Conflict first [] -> first.lits == [le_n CX 0, ge_n CX 1]
        _                 -> False
let SUBSET_WORK = 10000 - SUBSET_CHARGES - (plain [le_n CX 0, ge_n CX 1] (10000 - SUBSET_CHARGES)).left
lemma subset_work_positive
    ensures SUBSET_WORK > 0
# Running out of work at each charge, and in the pass on the subset.
lemma first_with_out_at_table
    ensures first_with SUBSET NEW_X (10 - 1) == lia.Searched lia.NoWork 0
lemma first_with_out_at_pass
    ensures first_with SUBSET NEW_X (10 + 9 - 1) == lia.Searched lia.NoWork 0
lemma first_with_out_at_picking
    ensures first_with SUBSET NEW_X (10 + 9 + 4 - 1) == lia.Searched lia.NoWork 0
lemma first_with_out_at_numbering
    ensures first_with SUBSET NEW_X (SUBSET_CHARGES - 1) == lia.Searched lia.NoWork 0
lemma first_with_out_in_subset_pass
    ensures first_with SUBSET NEW_X (SUBSET_CHARGES + SUBSET_WORK - 1) == lia.Searched lia.NoWork 0
lemma first_with_subset_exact_budget
    ensures (first_with SUBSET NEW_X (SUBSET_CHARGES + SUBSET_WORK)).found != lia.NoWork

# `x <= 0` new, `x >= 0`, `z <= 0` and `z >= 1` not: the subset has no
# conflict (`Feasible`), so all four are searched with the work left, and
# their conflict is `z`'s.
let APART = [le_n CZ 0, ge_n CZ 1, le_n CX 0, ge_n CX 0]
let APART_FIRST = plain [le_n CX 0, ge_n CX 0] (10000 - SUBSET_CHARGES)
lemma apart_subset_feasible
    ensures APART_FIRST.found == lia.Feasible
lemma first_with_apart_searches_all
    ensures first_with APART NEW_X 10000 == plain APART APART_FIRST.left
lemma first_with_apart_conflict
    ensures match (first_with APART NEW_X 10000).found
        Conflict first [] -> first.lits == [le_n CZ 0, ge_n CZ 1]
        _                 -> False
let APART_WORK = 10000 - (plain APART 10000).left
lemma first_with_apart_out_of_work
    ensures first_with APART NEW_X (10000 - APART_FIRST.left + APART_WORK - 1) == lia.Searched lia.NoWork 0
lemma first_with_apart_exact_budget
    ensures (first_with APART NEW_X (10000 - APART_FIRST.left + APART_WORK)).found != lia.NoWork

# None new, or all: no first pass, and nothing more charged.
lemma first_with_no_flags
    ensures first_with SUBSET [] 10000 == plain SUBSET 10000
lemma first_with_none_new
    ensures first_with SUBSET [False, False, False, False] 10000 == plain SUBSET 10000
lemma first_with_all_new
    ensures first_with SUBSET [True, True, True, True] 10000 == plain SUBSET 10000
# All of them reached from `x <= 0`, through `x - y <= 0`: no first pass,
# after the table and marking (2 + 3 + 4), two passes, the second marking
# nothing new (2 (1 + 3 + 4)), and picking (3). The work runs out in the
# second pass, and in picking.
let CHAIN = [le_n CX 0, X_LE_Y, ge_n CY 1]
let CHAIN_CHARGES = 9 + 16 + 3
lemma first_with_chain_charges
    ensures first_with CHAIN [True] 10000 == plain CHAIN (10000 - CHAIN_CHARGES)
lemma first_with_chain_out_in_pass
    ensures first_with CHAIN [True] (9 + 16 - 1) == lia.Searched lia.NoWork 0
lemma first_with_chain_out_at_picking
    ensures first_with CHAIN [True] (CHAIN_CHARGES - 1) == lia.Searched lia.NoWork 0

# `arithmetic` gives each literal's code, and tells those in `prev` from
# the new ones: `x <= 0` false is atom 0's `1`, `z <= 0` true atom 1's
# `2`. With neither in `prev`, or both, there is no first pass, and `prev`
# costs a unit each to mark; with `x`'s, `z <= 0` is searched first.
let TWO_ATOMS = array.from [(le_n CX 0).atom, (le_n CZ 0).atom]
let TWO_SORTS = array.from [None, None]
fn arith_after prev budget -> r : prev~List Nat, budget~Nat, r~Arith
    arithmetic prev 2 [] 0 euf.empty TWO_ATOMS TWO_SORTS (array.from [False, True]) budget
lemma arith_after_codes
    ensures (arith_after [] 10000).codes == [2, 1] and (arith_after [1] 10000).codes == [2, 1]
lemma arith_after_marks_prev
    ensures (arith_after [1, 2] 10000).left + 2 == (arith_after [] 10000).left
lemma arith_after_first_pass_charged
    ensures (arith_after [1] 10000).left < (arith_after [1, 2] 10000).left
lemma arith_after_no_stop
    ensures (arith_after [] 10000).stop == None and (arith_after [1] 10000).stop == None

# The codes carried from round to round (`rounds`' `prev`). With `f`,
# `x`, `y`, `z`, the facts `x = y`, `f x = f y or x <= 0` and `z <= 0`: the
# first round's search makes `f x = f y` false (`smt.cdcl` tries false
# first), which equality rules out; the second's makes it true and `x <= 0`
# false, which arithmetic doesn't, and nothing else is new: the second
# round is the last (`Incomplete`). Its pass's `z <= 0` (atom 2, code `4`)
# is old if `prev` has it, from before the first round: `x`'s literals
# are then searched first. With no `prev`, every literal is new, as in
# `solve`.
let WITH_F = match term.context [term.DeclareFun (term.FunDecl b"f" [term.Int] term.Int term.Declared),
                                 term.DeclareFun (term.FunDecl b"x" [] term.Int term.Constant),
                                 term.DeclareFun (term.FunDecl b"y" [] term.Int term.Constant),
                                 term.DeclareFun (term.FunDecl b"z" [] term.Int term.Constant),
                                 term.Assert (cert.eq (App (Fun 1) []) (App (Fun 2) [])) None,
                                 term.Assert (App (Prim term.Or) [cert.eq (App (Fun 0) [App (Fun 1) []]) (App (Fun 0) [App (Fun 2) []]),
                                                                  App (Prim term.Le) [App (Fun 1) [], App (Num 0) []]]) None,
                                 term.Assert (App (Prim term.Le) [App (Fun 3) [], App (Num 0) []]) None]
    Ok c  -> c
    Err _ -> term.empty
let NO_GOAL = App (Boolean False) []

let CARRYING = Limits 100000

# `solve` of `goal` under `c`, its first round given `prev`.
fn carried_in c goal prev -> r : c~Context, goal~Term, prev~List Nat, r~Outcome c goal CARRYING
    let looked = quantified_defs (term.defs c) CARRYING.work (quantified_axioms (term.axioms c) CARRYING.work (quantified_in (goal :: term.facts c) CARRYING.work))
    let made = gather c goal looked.left
    if not looked.done or not made.done
        Outcome (Unknown OutOfWork None) 0 0 0
    else if looked.found
        Outcome (Unknown Quantified None) 0 0 0
    else
        let lits = lits_in made.inputs 0
        let walk = Walk True 0 None [] (atoms_for 0)
        rounds (prepare c) goal CARRYING made.inputs made.inputs (atoms_for lits) base_for [] (steps_for lits) [] walk made.left 1 prev

fn carried prev -> r : prev~List Nat, r~Outcome WITH_F NO_GOAL CARRYING
    carried_in WITH_F NO_GOAL prev

let F_MADE = gather WITH_F NO_GOAL 100000
let F_ATOMS = number_all WITH_F (atoms_for (lits_in F_MADE.inputs 0)) F_MADE.inputs [] 100000
lemma atom_number_of_z_le
    ensures (atom_number WITH_F F_ATOMS.atoms (App (Prim term.Le) [App (Fun 3) [], App (Num 0) []]) 1000).number == 2
lemma carried_rounds_incomplete
    ensures (carried []).rounds == 2 and verdict (carried []).answer == GaveUp Incomplete
lemma carried_without_prev_as_solve
    ensures (carried []).work == (solve (prepare WITH_F) NO_GOAL CARRYING).work
lemma carried_old_code_more_work
    ensures (carried [4, 5]).rounds == 2 and (carried [4, 5]).work > (carried []).work
# Codes no atom has (`2 v + 1` at most, `v` below the atoms' count) are
# charged a unit each to mark, and are no literal's: given before the first
# round, they reach the second's pass, as `prev` passes through the first.
let FAR = [1000, 1001, 1002]
lemma carried_far_codes_charged
    ensures (carried FAR).work == (carried []).work + 3

# After a round with an arithmetic pass, the next is given that pass's
# codes (`Arith`'s `codes`), not `prev`: codes given before the first round
# are charged in its pass alone. With `x >= 1`, `y >= 1` and
# `x <= 0 or y <= 0`, the first two rounds' passes each find a conflict,
# and the third round's search refutes the clauses.
let WITH_X = match term.context [term.DeclareFun (term.FunDecl b"x" [] term.Int term.Constant),
                                 term.DeclareFun (term.FunDecl b"y" [] term.Int term.Constant),
                                 term.Assert (App (Prim term.Ge) [App (Fun 0) [], App (Num 1) []]) None,
                                 term.Assert (App (Prim term.Ge) [App (Fun 1) [], App (Num 1) []]) None,
                                 term.Assert (App (Prim term.Or) [App (Prim term.Le) [App (Fun 0) [], App (Num 0) []],
                                                                  App (Prim term.Le) [App (Fun 1) [], App (Num 0) []]]) None]
    Ok c  -> c
    Err _ -> term.empty
lemma carried_in_proves_in_three
    ensures (carried_in WITH_X NO_GOAL []).rounds == 3 and verdict (carried_in WITH_X NO_GOAL []).answer == Proved
lemma carried_in_far_codes_first_round_only
    ensures (carried_in WITH_X NO_GOAL FAR).work == (carried_in WITH_X NO_GOAL []).work + 3
# The same after a round whose pass finds nothing and whose `div` and
# `mod` steps are new (`term_steps`): `x mod 2` is 0 or 1, proved in a
# later round.
let MOD_X = App (Prim term.Mod) [App (Fun 0) [], App (Num 2) []]
let PARITY = App (Prim term.Or) [cert.eq MOD_X (App (Num 0) []), cert.eq MOD_X (App (Num 1) [])]
let ONLY_X = match term.context [term.DeclareFun (term.FunDecl b"x" [] term.Int term.Constant)]
    Ok c  -> c
    Err _ -> term.empty
lemma carried_in_proves_parity
    ensures verdict (carried_in ONLY_X PARITY []).answer == Proved and (carried_in ONLY_X PARITY []).rounds >= 2
lemma carried_in_parity_far_codes
    ensures (carried_in ONLY_X PARITY FAR).work == (carried_in ONLY_X PARITY []).work + 3

# By a term (`y`, not a numeral): a `mod` gives the three steps of its
# bounds, a `div` none. Charged 15: the walk's 6 (a unit for the atom,
# one per term of it) and `3 ×` the `mod`'s size 3, tested before they
# are made. By the numeral 0, no step.
let X_Y = match term.context [term.DeclareFun (term.FunDecl b"x" [] term.Int term.Constant),
                              term.DeclareFun (term.FunDecl b"y" [] term.Int term.Constant)]
    Ok c  -> c
    Err _ -> term.empty
let DIV_XY = App (Prim term.Div) [App (Fun 0) [], App (Fun 1) []]
let MOD_XY = App (Prim term.Mod) [App (Fun 0) [], App (Fun 1) []]
let BY_Y = [ModNonnegBy (App (Fun 0) []) (App (Fun 1) []), ModBelowPos (App (Fun 0) []) (App (Fun 1) []),
            ModBelowNeg (App (Fun 0) []) (App (Fun 1) [])]

lemma term_steps_div_no_step
    ensures (term_steps X_Y (array.from [cert.eq DIV_XY (App (Num 3) [])]) 1000).steps == []
lemma term_steps_mod_by_term
    ensures (term_steps X_Y (array.from [cert.eq MOD_XY (App (Num 3) [])]) 1000).steps == BY_Y
lemma term_steps_mod_charges
    ensures (term_steps X_Y (array.from [cert.eq MOD_XY (App (Num 3) [])]) 1000).left == 1000 - 15
lemma term_steps_mod_runs_out
    ensures not (term_steps X_Y (array.from [cert.eq MOD_XY (App (Num 3) [])]) 14).done
lemma term_steps_mod_by_zero
    ensures (term_steps X_Y (array.from [cert.eq (App (Prim term.Mod) [App (Fun 0) [], App (Num 0) []]) (App (Num 3) [])]) 1000).steps
            == []

# A product of two terms gives the six product steps. Charged 27: the
# walk's 6, the product's size 3 for telling it is opaque, and `6 ×` its
# size, each tested before it is spent. A product of a term with itself
# gives four (21: 6, 3 and `4 × 3`). A product with a constant factor is
# linear: no step, charged the walk's and the size of the term.
let MUL_XY = App (Prim term.Mul) [App (Fun 0) [], App (Fun 1) []]
let X0 = App (Fun 0) []
let Y1 = App (Fun 1) []

lemma term_steps_product_steps
    ensures (term_steps X_Y (array.from [cert.eq MUL_XY (App (Num 3) [])]) 1000).steps
            == [MulNonneg X0 Y1, MulNonpos X0 Y1, MulMixed X0 Y1, MulMixedRev X0 Y1, MulAtLeastRight X0 Y1, MulAtLeastLeft X0 Y1]
lemma term_steps_product_charges
    ensures (term_steps X_Y (array.from [cert.eq MUL_XY (App (Num 3) [])]) 1000).left == 1000 - 27
lemma term_steps_product_one_short
    ensures not (term_steps X_Y (array.from [cert.eq MUL_XY (App (Num 3) [])]) 26).done
lemma term_steps_product_short_of_steps
    ensures not (term_steps X_Y (array.from [cert.eq MUL_XY (App (Num 3) [])]) 8).done

let MUL_XX = App (Prim term.Mul) [X0, X0]

lemma term_steps_square_steps
    ensures (term_steps X_Y (array.from [cert.eq MUL_XX (App (Num 3) [])]) 1000).steps
            == [MulNonneg X0 X0, MulNonpos X0 X0, MulMixed X0 X0, MulAtLeastRight X0 X0]
lemma term_steps_square_charges
    ensures (term_steps X_Y (array.from [cert.eq MUL_XX (App (Num 3) [])]) 1000).left == 1000 - 21
lemma term_steps_square_runs_out
    ensures not (term_steps X_Y (array.from [cert.eq MUL_XX (App (Num 3) [])]) 20).done

let MUL_2X = App (Prim term.Mul) [App (Num 2) [], X0]

lemma term_steps_constant_factor
    ensures (term_steps X_Y (array.from [cert.eq MUL_2X (App (Num 3) [])]) 1000).steps == []
lemma term_steps_constant_factor_charges
    ensures (term_steps X_Y (array.from [cert.eq MUL_2X (App (Num 3) [])]) 1000).left == 1000 - 9
lemma term_steps_constant_sum_factor
    ensures (term_steps X_Y (array.from [cert.eq (App (Prim term.Mul) [App (Prim term.Add) [App (Num 1) [], App (Num 1) []], Y1])
                                         (App (Num 3) [])]) 1000).steps
            == []
lemma term_steps_constant_product_factor
    ensures (term_steps X_Y (array.from [cert.eq (App (Prim term.Mul) [X0, App (Prim term.Mul) [App (Num 2) [], App (Num 3) []]])
                                         (App (Num 3) [])]) 1000).steps
            == []

# An out-of-range code in `prev` is charged and marks nothing; running out
# at telling the literals new from old (`marking`, after reading them).
lemma arith_after_out_of_range_code
    ensures (arith_after [1000] 10000).left + 1 == (arith_after [] 10000).left
let TWO_READ = reading_atom (le_n CX 0).atom None + reading_atom (le_n CZ 0).atom None
lemma arith_after_out_at_marking
    ensures (arith_after [] (TWO_READ + 2 * 2 + 2 - 1)).stop == Some OutOfWork and (arith_after [] (TWO_READ + 2 * 2 + 2 - 1)).left == 0

# A chain met against the order in which it reaches: `x3 - x4 <= 0`,
# `x2 - x3 <= 0`, `x1 - x2 <= 0`, then `x1 <= 0` new, and `w <= 0`. Four
# passes, each reaching one more constraint but the last: with 5
# constraints, 8 terms and 5 numbers, the table and marking (5 + 5 + 8),
# four passes (4 (1 + 5 + 8)), picking (5), numbering the four again
# (5 + 4 + 7). They have no conflict; all five are searched after.
fn below_n a b -> l : a~Term, b~Term, l~Lit
    Lit True (App (Prim term.Le) [App (Prim term.Sub) [a, b], App (Num 0) []])
let C3 = App (Fun 3) []
let C4 = App (Fun 4) []
let BACKWARD = [below_n C3 C4, below_n CY C3, below_n CX CY, le_n CX 0, le_n CZ 0]
let BACKWARD_FIRST = plain [below_n C3 C4, below_n CY C3, below_n CX CY, le_n CX 0] (10000 - (18 + 56 + 5 + 16))
lemma backward_chain_feasible
    ensures BACKWARD_FIRST.found == lia.Feasible
lemma first_with_backward_chain
    ensures first_with BACKWARD [False, False, False, True] 10000 == plain BACKWARD BACKWARD_FIRST.left
lemma first_with_backward_out_in_passes
    ensures first_with BACKWARD [False, False, False, True] (18 + 56 - 1) == lia.Searched lia.NoWork 0
lemma first_with_backward_out_at_picking
    ensures first_with BACKWARD [False, False, False, True] (18 + 56 + 5 - 1) == lia.Searched lia.NoWork 0

# A constraint without terms (`1 <= 0`) is in the part searched first,
# reached or not: there it is the conflict. Charged: the table and marking
# (2 + 3 + 2), one pass (1 + 3 + 2), picking (3), numbering two (2 + 2 + 1).
let ONE_LE_ZERO = Lit True (App (Prim term.Le) [App (Num 1) [], App (Num 0) []])
lemma first_with_constant_constraint
    ensures first_with [le_n CZ 0, ONE_LE_ZERO, le_n CX 0] [False, False, True] 10000 == plain [ONE_LE_ZERO, le_n CX 0] (10000 - 21)
lemma first_with_constant_conflict
    ensures match (first_with [le_n CZ 0, ONE_LE_ZERO, le_n CX 0] [False, False, True] 10000).found
        Conflict first [] -> first.lits == [ONE_LE_ZERO]
        _                 -> False

# A first pass `cert.farkas` refuses (constraints that aren't their
# literals': `x <= 0` said to be `x <= -1`) is the result: not searched
# again. Charged: the table and marking (2 + 3 + 3), one pass (1 + 3 + 3),
# picking (3), numbering two (2 + 2 + 2).
let LYING = [lia.Numbered (le_n CX 0) [(0, 1)] (-1), lia.Numbered (ge_n CX 0) [(0, -1)] 0, lia.Numbered (le_n CZ 0) [(1, 1)] 0]
let LYING_ALL = renumbered LYING (array.repeat 2 None) 0 [] 0 0
lemma changed_first_refused
    ensures (changed_first LYING_ALL [True] 3 1 10000).found == lia.Refused
lemma changed_first_refusal_is_result
    ensures changed_first LYING_ALL [True] 3 1 10000
            == lia.refute_numbered (renumbered [lia.Numbered (le_n CX 0) [(0, 1)] (-1), lia.Numbered (ge_n CX 0) [(0, -1)] 0] (array.repeat 2 None) 0 [] 0 0).numbered 1 (10000 - 24)

# Class literals' constraints come after the literals given, and are
# never new (`flags` is shorter). `x <= 0` new, `z <= 0` and `y >= 1` not,
# `x` and `y` in one class: the first pass reaches `y >= 1` through the
# class's `x <= y` and `x >= y`, and finds `x <= 0`, `x >= y`, `y >= 1`.
# Charged: with 5 constraints, 7 terms and 3 numbers, the table and marking
# (3 + 5 + 7), two passes (2 (1 + 5 + 7)), picking (5), numbering four
# (3 + 4 + 6).
fn number_in ts t -> r : ts~List (Term, Nat), t~Term, r~Nat
    match ts
        []             -> 0
        (u, k) :: rest -> if u == t then k else number_in rest t

fn classed ls flags t u -> r : ls~List Lit, flags~List Bool, t~Term, u~Term, r~MadeFor
    let o = opaque euf.empty (list.map (\l -> LiaLit l Assigned False) ls) flags [] [] [] 0 0 [] 100000
    let pairs = [(t, number_in o.terms t, u, number_in o.terms u)]
    MadeFor (renumbered (o.numbered ++ class_numbered pairs) (array.repeat (euf.size o.graph) None) 0 [] 0 0) o.flags o.given o.new

let THROUGH = classed [le_n CZ 0, le_n CX 0, ge_n CY 1] [False, True] CX CY
let THROUGH_PART = renumbered (drop 1 THROUGH.all.numbered) (array.repeat 3 None) 0 [] 0 0
lemma classed_counts
    ensures THROUGH.all.constraints == 5 and THROUGH.all.terms == 7 and THROUGH.all.count == 3 and THROUGH.given == 3
lemma changed_first_through_class
    ensures changed_first THROUGH.all THROUGH.flags THROUGH.given THROUGH.new 10000
            == lia.refute_numbered THROUGH_PART.numbered THROUGH_PART.count (10000 - (15 + 26 + 5 + 13))
lemma changed_first_class_conflict
    ensures match (changed_first THROUGH.all THROUGH.flags THROUGH.given THROUGH.new 10000).found
        Conflict first _ -> not (contains first.lits (le_n CZ 0)) and contains first.lits (ge_n CY 1)
        _                -> False
# Every literal given new, a class's after them: no first pass, nothing
# charged.
let ALL_NEW = classed [le_n CX 0, ge_n CY 1] [True, True] CX CY
lemma changed_first_all_new_with_class
    ensures changed_first ALL_NEW.all ALL_NEW.flags ALL_NEW.given ALL_NEW.new 10000
            == lia.refute_numbered ALL_NEW.all.numbered ALL_NEW.all.count 10000

# Through `arithmetic`: `x = y + 1` (an `EqGe` and an `EqLe`), `x <= u`,
# `w <= y` and `z <= 0` true, `u` and `w` in one class of the e-graph.
# With `z <= 0`'s code (`6`) old, the first pass is given the others and
# the class's literals, and finds `x >= y + 1`, `x <= u`, `u <= w`,
# `w <= y`: its steps are those of the pass on all of them, the `EqGe`
# step first, then the class literal's `EqLe` and its explanation.
let CU = C3
let CW = C4
let Y_1 = App (Prim term.Add) [CY, App (Num 1) []]
let FIVE_ATOMS = array.from [cert.eq CX Y_1, App (Prim term.Le) [CX, CU], App (Prim term.Le) [CW, CY], App (Prim term.Le) [CZ, App (Num 0) []]]
let FIVE_SORTS = array.from [Some term.Int, None, None, None]
let U_IS_W = match euf.add euf.empty CU
    (g1, ku) ->
        match euf.add g1 CW
            (g2, kw) -> euf.merge g2 ku kw (euf.Given (cert.eq CU CW))
lemma five_sorts_match_atoms
    ensures len FIVE_SORTS == len FIVE_ATOMS
fn through_classes prev -> r : prev~List Nat, r~Arith
    arithmetic prev 2 [] 0 U_IS_W FIVE_ATOMS FIVE_SORTS (array.from [True, True, True, True]) 100000
lemma arithmetic_classes_conflict
    ensures (through_classes [6]).conflict and (through_classes [6]).stop == None
lemma arithmetic_classes_old_same_steps
    ensures (through_classes [6]).steps == (through_classes []).steps
lemma arithmetic_classes_steps
    ensures (through_classes [6]).steps
            == [EqGe CX Y_1, EqLe CU CW,
                Linear [Lit True (App (Prim term.Ge) [CX, Y_1]), Lit True (App (Prim term.Le) [CX, CU]), Lit True (App (Prim term.Le) [CW, CY]),
                        Lit True (App (Prim term.Le) [CU, CW])] [1, 1, 1, 1]]

# The equalities arithmetic implies (`implied`), on what `arithmetic`
# keeps where `lia` finds its literals consistent (`Arith.probe`): with
# `x <= y` and `y <= x` true and `(f x)`, `(f y)` in the e-graph, the
# pair `(x, y)` is probed and both `<` are ruled out: `Split x y`, then
# each conflict's `Linear` step.
let FX = App (Fun 5) [CX]
let FY = App (Fun 5) [CY]
# The e-graph with `ts` added, the last first: `std.collection.list.foldr`
# with `euf.add`, written out (to be replaced, #1412).
fn graph_of ts -> g : ts~List Term, g~euf.Egraph
    match ts
        []        -> euf.empty
        t :: rest ->
            match euf.add (graph_of rest) t
                (g1, _) -> g1
let LE_XY = App (Prim term.Le) [CX, CY]
let LE_YX = App (Prim term.Le) [CY, CX]
fn arith_on ts atoms -> r : ts~List Term, atoms~List Term, r~Arith
    let n = len atoms
    arithmetic [] 2 [] 0 (graph_of ts) (array.from atoms) (array.repeat n None) (array.repeat n True) 100000
fn implied_on ts atoms budget -> r : ts~List Term, atoms~List Term, budget~Nat, r~Probed
    match (arith_on ts atoms).probe
        Some pr -> implied pr.graph pr.marked pr.lits pr.numbered budget
        None    -> Probed [] (Some (Unsupported "no probe")) 0
let LT_XY = App (Prim term.Lt) [CX, CY]
let LT_YX = App (Prim term.Lt) [CY, CX]
lemma implied_both_bounds
    ensures (implied_on [FX, FY] [LE_XY, LE_YX] 100000).steps
            == [Split CX CY, Linear [Lit True LE_YX, Lit True LT_XY] [1, 1], Linear [Lit True LE_XY, Lit True LT_YX] [1, 1]]
lemma implied_both_bounds_no_stop
    ensures (implied_on [FX, FY] [LE_XY, LE_YX] 100000).stop == None
# With `x <= y` only, `y < x` is ruled out but not `x < y`: nothing.
lemma implied_one_bound_nothing
    ensures (implied_on [FX, FY] [LE_XY] 100000).steps == [] and (implied_on [FX, FY] [LE_XY] 100000).stop == None
# Under an operation arithmetic sees through, no pair: `x + 1` and `y + 1`
# are terms of `lia`'s own.
lemma implied_not_under_sum
    ensures (implied_on [App (Prim term.Add) [CX, App (Num 1) []], App (Prim term.Add) [CY, App (Num 1) []]] [LE_XY, LE_YX] 100000).steps
            == []
lemma congruent_head_fun_mul_nth
    ensures congruent_head (Fun 5) and congruent_head (Prim term.Mul) and congruent_head (Prim term.SeqNth)
lemma congruent_head_not_add_ite_eq
    ensures not (congruent_head (Prim term.Add)) and not (congruent_head (Prim term.Ite)) and not (congruent_head (Prim term.Eq))
lemma congruent_head_not_constants
    ensures not (congruent_head (Num 1)) and not (congruent_head (Boolean True))
# Two applications that differ at two positions: `x`, `y` and `u`, `w`.
# Where no literal has `u` or `w`, no equality of `x` and `y` could make
# them congruent, so no pair is probed; where `u <= w` is given, both
# pairs are, and only `(x, y)` is made equal.
let H_XU = App (Fun 6) [CX, CU]
let H_YW = App (Fun 6) [CY, CW]
lemma implied_unconstrained_position
    ensures (implied_on [H_XU, H_YW] [LE_XY, LE_YX] 100000).steps == []
lemma implied_both_positions_constrained
    ensures (implied_on [H_XU, H_YW] [LE_XY, LE_YX, App (Prim term.Le) [CU, CW]] 100000).steps
            == (implied_on [FX, FY] [LE_XY, LE_YX] 100000).steps
# The charges of finding the applications (`heads_of`): the table (a
# unit per node and one more); per node a unit, the groups in its bucket
# and `worth_pairing`'s unit; then a unit per bucket and per group.
# `(f y)` and `(f x)` are added, `y` and `x` with them: nodes `y`,
# `(f y)`, `x`, `(f x)`, five buckets; `x`'s is `f`'s (`head_hash`), so
# both `x` and `(f x)` compare `f`'s group.
lemma heads_of_charges
    ensures (heads_of (graph_of [FX, FY]) 1000).left == 1000 - (5 + (2 + 2 + 3 + 3) + (5 + 1))
lemma heads_of_one_group
    ensures len (heads_of (graph_of [FX, FY]) 1000).groups == 1
lemma heads_of_runs_out
    ensures (heads_of (graph_of [FX, FY]) 5).done == False
# Keeping pairs (`kept_new`): by their sides' classes, either way round;
# per pair a unit and the classes kept with the lower-numbered of its two.
lemma kept_new_either_way_round
    ensures kept_new [(CX, CY, 0, 1), (CY, CX, 1, 0)] (array.repeat 2 []) [] 100 == Pairs [(CX, CY)] (array.from [[1], []]) (100 - 1 - 2) True
# A product is worth a pair only where arithmetic doesn't see through it.
lemma worth_pairing_opaque_product
    ensures worth_pairing (Prim term.Mul) (App (Prim term.Mul) [CX, CY])
# What `worth_pairing` costs for a product: a unit, `cert.sum_of`'s walk
# and the comparison of its result with the product (its size).
lemma pairing_cost_of_product
    ensures pairing_cost (Prim term.Mul) (App (Prim term.Mul) [CX, CY]) == 1 + lia.made_sum (App (Prim term.Mul) [CX, CY]) + 3
lemma pairing_cost_of_product_pinned
    ensures pairing_cost (Prim term.Mul) (App (Prim term.Mul) [CX, CY]) == 7
lemma pairing_cost_of_function
    ensures pairing_cost (Fun 5) FX == 1
lemma worth_pairing_not_linear_product
    ensures not (worth_pairing (Prim term.Mul) (App (Prim term.Mul) [App (Num 2) [], CX]))
# Arithmetic on the e-graph `g` with `atoms` assigned `values`.
fn implied_given g atoms values -> r : g~euf.Egraph, atoms~List Term, values~List Bool, r~Probed
    let n = len atoms
    let a = arithmetic [] 2 [] 0 g (array.from atoms) (array.repeat n None) (array.from values) 100000
    match a.probe
        Some pr -> implied pr.graph pr.marked pr.lits pr.numbered 100000
        None    -> Probed [] (Some (Unsupported "no probe")) 0
# Each `<` ruled out by its own negation, assigned: no `Linear` step,
# `Split x y` alone.
lemma implied_ruled_out_by_negations
    ensures (implied_given (graph_of [FX, FY]) [LT_XY, LT_YX] [False, False]).steps == [Split CX CY]
# One by its negation, the other by arithmetic.
lemma implied_negation_and_arithmetic
    ensures (implied_given (graph_of [FX, FY]) [LE_XY, LT_XY] [True, False]).steps
            == [Split CX CY, Linear [Lit True LE_XY, Lit True LT_YX] [1, 1]]
# Two applications in one class aren't paired: `(f x)` and `(f y)` merged.
let F_MERGED = match euf.lookup (graph_of [FX, FY]) FX
    Some kx ->
        match euf.lookup (graph_of [FX, FY]) FY
            Some ky -> euf.merge (graph_of [FX, FY]) kx ky (euf.Given (cert.eq FX FY))
            None    -> graph_of [FX, FY]
    None    -> graph_of [FX, FY]
lemma implied_merged_not_paired
    ensures (implied_given F_MERGED [LE_XY, LE_YX] [True, True]).steps == []
# An argument arithmetic sees only through its class: `x` merged with `w`,
# `w <= y` and `y <= w` given. The class literals `w <= x` and `w >= x`
# connect `x` (their steps: the explanation of `(= w x)`, `EqLe`, `EqGe`).
let LE_WY = App (Prim term.Le) [CW, CY]
let LE_YW = App (Prim term.Le) [CY, CW]
let X_IS_W = match euf.add (graph_of [FX, FY]) CW
    (g1, kw) ->
        match euf.lookup g1 CX
            Some kx -> euf.merge g1 kx kw (euf.Given (cert.eq CX CW))
            None    -> g1
lemma implied_through_class
    ensures (implied_given X_IS_W [LE_WY, LE_YW] [True, True]).steps
            == [Split CX CY, Symm CX CW, EqLe CW CX,
                Linear [Lit True LE_YW, Lit True (App (Prim term.Le) [CW, CX]), Lit True LT_XY] [1, 1, 1], Symm CX CW, EqGe CW CX,
                Linear [Lit True LE_WY, Lit True (App (Prim term.Ge) [CW, CX]), Lit True LT_YX] [1, 1, 1]]
# Under a product arithmetic sees through, `(* 2 x)` and `(* 2 y)`, no
# pair: they are `2x` and `2y` to it.
lemma implied_not_under_linear_product
    ensures (implied_on [App (Prim term.Mul) [App (Num 2) [], CX], App (Prim term.Mul) [App (Num 2) [], CY]] [LE_XY, LE_YX] 100000).steps == []
# `a - b` collecting to the constant 0: `(+ x 1)` and `(+ 1 x)` under
# `f`, with no literal: each `<` is ruled out by itself.
let X_PLUS_1 = App (Prim term.Add) [CX, App (Num 1) []]
let ONE_PLUS_X = App (Prim term.Add) [App (Num 1) [], CX]
# A pair of classes kept before (`seen`) is wanted and not given again:
# looking it up costs a unit and the classes kept with the lower-numbered
# one. Nodes `y` 0, `(f y)` 1, `x` 2, `(f x)` 3; `y`'s class was kept with
# `x`'s.
lemma positions_seen_pair_not_again
    ensures positions (graph_of [FX, FY]) (array.repeat 4 None) (array.from [[2], [], [], []]) [2] [0] [] True 100
            == Positions [] True (100 - (1 + 1)) True
# Arguments in a class no literal has, cancelling: `(+ u 1)` and `(+ 1 w)`
# with `u` and `w` merged. The class literals `u <= w`, `u >= w` connect
# them (their steps: `EqGe`, `EqLe`; `(= u w)` is given, so its
# explanation has no step).
let U_PLUS_1 = App (Prim term.Add) [CU, App (Num 1) []]
let ONE_PLUS_W = App (Prim term.Add) [App (Num 1) [], CW]
let U_IS_W_UNDER_F = match euf.lookup (graph_of [App (Fun 5) [U_PLUS_1], App (Fun 5) [ONE_PLUS_W]]) CU
    Some ku ->
        let g0 = graph_of [App (Fun 5) [U_PLUS_1], App (Fun 5) [ONE_PLUS_W]]
        match euf.lookup g0 CW
            Some kw -> euf.merge g0 ku kw (euf.Given (cert.eq CU CW))
            None    -> g0
    None    -> euf.empty
lemma implied_cancelling_class
    ensures (implied_given U_IS_W_UNDER_F [] []).steps
            == [Split U_PLUS_1 ONE_PLUS_W, EqGe CU CW,
                Linear [Lit True (App (Prim term.Ge) [CU, CW]), Lit True (App (Prim term.Lt) [U_PLUS_1, ONE_PLUS_W])] [1, 1], EqLe CU CW,
                Linear [Lit True (App (Prim term.Le) [CU, CW]), Lit True (App (Prim term.Lt) [ONE_PLUS_W, U_PLUS_1])] [1, 1]]
# The same as an equality assigned false (`splits`): `(+ u 1)` against
# `(+ 1 w)` cancels within the class, so it gets `Split`. Against `w`,
# every class sums to 0 and the constant is 1, so it doesn't, even with
# `u`'s class marked: the e-graph already makes the equality false.
let NO_MARKS = array.repeat (euf.size U_IS_W_UNDER_F) None
# `marks` with the class of each of `ts` marked with it.
fn marked_at g ts marks -> r : g~euf.Egraph, ts~List Term, marks~Array (Option (Term, Nat)), r~Array (Option (Term, Nat))
    match ts
        []        -> marks
        t :: rest ->
            match euf.lookup g t
                Some k ->
                    let c = euf.find g k
                    marked_at g rest (if c < len marks then array.set marks c (Some (t, k)) else marks)
                None   -> marked_at g rest marks
let U_MARKED = marked_at U_IS_W_UNDER_F [CU] NO_MARKS
lemma splits_cancelling_class
    ensures (splits U_IS_W_UNDER_F NO_MARKS [(U_PLUS_1, ONE_PLUS_W)] [] 100000).steps == [Split U_PLUS_1 ONE_PLUS_W]
lemma splits_constant_differs
    ensures (splits U_IS_W_UNDER_F U_MARKED [(U_PLUS_1, CW)] [] 100000).steps == []
# A class that cancels, unmarked (`u`, `w`), beside classes that don't,
# marked (`x`, `y`): `(+ u x)` against `(+ w y)` gets `Split`.
let U_X = App (Prim term.Add) [CU, CX]
let W_Y = App (Prim term.Add) [CW, CY]
let UX_WY = match euf.lookup (graph_of [U_X, W_Y]) CU
    Some ku ->
        let g0 = graph_of [U_X, W_Y]
        match euf.lookup g0 CW
            Some kw -> euf.merge g0 ku kw (euf.Given (cert.eq CU CW))
            None    -> g0
    None    -> euf.empty
lemma splits_cancelling_beside_marked
    ensures (splits UX_WY (marked_at UX_WY [CX, CY] (array.repeat (euf.size UX_WY) None)) [(U_X, W_Y)] [] 100000).steps == [Split U_X W_Y]
lemma implied_sums_collect_to_zero
    ensures (implied_on [App (Fun 5) [X_PLUS_1], App (Fun 5) [ONE_PLUS_X]] [] 100000).steps
            == [Split X_PLUS_1 ONE_PLUS_X, Linear [Lit True (App (Prim term.Lt) [X_PLUS_1, ONE_PLUS_X])] [1],
                Linear [Lit True (App (Prim term.Lt) [ONE_PLUS_X, X_PLUS_1])] [1]]
# Each term of `x - y` needs both signs among the other constraints
# (`both_signs`): with `x - y <= 0` alone, `x` is only positive, so no
# `lia` runs; with `y - x <= 0` too, both do.
let N_XY = lia.Numbered (Lit True LE_XY) [(0, 1), (1, -1)] 0
let N_YX = lia.Numbered (Lit True LE_YX) [(1, 1), (0, -1)] 0
lemma both_signs_one_sided
    ensures not (both_signs [(0, 1), (1, -1)] (signs_of [(N_XY, Assigned)] (array.repeat 2 False) (array.repeat 2 False)))
lemma both_signs_both_sides
    ensures both_signs [(0, 1), (1, -1)] (signs_of [(N_XY, Assigned), (N_YX, Assigned)] (array.repeat 2 False) (array.repeat 2 False))
# The other side's constraint replaces the last, its terms negated
# (`negate_last`).
lemma negate_last_replaces_last
    ensures negate_last [N_XY, N_XY] (lia.Numbered (Lit True LT_YX) [] (-1)) == [N_XY, lia.Numbered (Lit True LT_YX) [(0, -1), (1, 1)] (-1)]
# The components (`basis`, `component`): `x <= y` and `y <= x` share `x`;
# `u <= w` shares nothing with them.
let LE_UW = App (Prim term.Le) [CU, CW]
fn part_size ts atoms seed -> r : ts~List Term, atoms~List Term, seed~Term, r~Nat
    match (arith_on ts atoms).probe
        Some pr ->
            let b = basis pr.graph pr.numbered pr.lits 100000
            match euf.lookup pr.graph seed
                Some k -> len (component b [] [(k, 1)] 100000).list
                None   -> 0
        None    -> 0
lemma part_size_shared_term
    ensures part_size [FX, FY] [LE_XY, LE_YX, LE_UW] CX == 2
lemma part_size_separate
    ensures part_size [FX, FY] [LE_XY, LE_YX, LE_UW] CU == 1
# A part spanning two groups: from `x` and `u`, their groups, root by
# root in the order the roots were found (`x`'s first), each group in its
# constraints' order.
fn seed_of g t -> r : g~euf.Egraph, t~Term, r~(Nat, Int)
    match euf.lookup g t
        Some k -> (k, 1)
        None   -> (0, 1)
fn part_lits ts atoms seeds -> r : ts~List Term, atoms~List Term, seeds~List Term, r~List Lit
    match (arith_on ts atoms).probe
        Some pr ->
            let b = basis pr.graph pr.numbered pr.lits 100000
            let ks = list.map (\t -> seed_of pr.graph t) seeds
            list.map (\(x, _) -> x.lit) (component b [] ks 100000).list
        None    -> []
lemma part_lits_two_groups
    ensures part_lits [FX, FY] [LE_XY, LE_YX, LE_UW] [CX, CU] == [Lit True LE_XY, Lit True LE_YX, Lit True LE_UW]
# Running out in the union-find and the groups: joining a constraint's
# two terms (two roots, no links), putting it in its group (a unit), and
# finding a seed's root (a unit), each with no work left, and with enough.
let IDENTITY_2 = array.init 2 (\i -> i)
lemma joined_all_out_of_work
    ensures not (joined_all [(N_XY, Assigned)] IDENTITY_2 (array.repeat 2 0) 1).done
lemma joined_all_charges
    ensures (joined_all [(N_XY, Assigned)] IDENTITY_2 (array.repeat 2 0) 100).left == 100 - 2
lemma by_component_out_of_work
    ensures not (by_component [(N_XY, Assigned)] IDENTITY_2 (array.repeat 2 []) 0).done
lemma by_component_charges
    ensures (by_component [(N_XY, Assigned)] IDENTITY_2 (array.repeat 2 []) 100).left == 100 - 1
lemma component_roots_out_of_work
    ensures not (component_roots IDENTITY_2 [(0, 1)] [] 0).done
lemma component_roots_charges
    ensures (component_roots IDENTITY_2 [(0, 1)] [] 100).left == 100 - 1
# The work of the probing pass, pinned: with one bound (no `lia` run, by
# the signs) and with both (both sides run, numbered once).
lemma implied_one_bound_work
    ensures (implied_on [FX, FY] [LE_XY] 100000).left == 100000 - 108
lemma implied_both_bounds_work
    ensures (implied_on [FX, FY] [LE_XY, LE_YX] 100000).left == 100000 - 560
# A side with a constant: `(+ x 1)` and `y`, from `y - 1 <= x <= y - 1`;
# `y < x + 1` is `y - x <= 0` (its bound isn't `x + 1 < y`'s, `-2`).
let SUM_LO = App (Prim term.Le) [App (Prim term.Sub) [CY, App (Num 1) []], CX]
let SUM_HI = App (Prim term.Le) [CX, App (Prim term.Sub) [CY, App (Num 1) []]]
lemma implied_side_with_constant
    ensures (implied_on [App (Fun 5) [X_PLUS_1], FY] [SUM_LO, SUM_HI] 100000).steps
            == [Split X_PLUS_1 CY, Linear [Lit True SUM_LO, Lit True (App (Prim term.Lt) [X_PLUS_1, CY])] [1, 1],
                Linear [Lit True SUM_HI, Lit True (App (Prim term.Lt) [CY, X_PLUS_1])] [1, 1]]
