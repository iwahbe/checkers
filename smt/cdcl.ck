# cdcl.ck — conflict-driven clause learning over numbered literals.
#
# `search` decides whether clauses over variables `0 … n - 1` can all be
# satisfied: with two watched literals per clause, decisions by activity,
# conflict analysis to the first unique implication point, learned
# clauses, and restarts. A literal is a variable taken as true (`2 v`) or
# as false (`2 v + 1`). Clause `k` is the `k`-th given; the clauses the
# search derives are numbered after them, in the order derived.
#
# Each derived clause comes with the clauses it follows from by unit
# propagation, in the order propagation uses them (the hints of
# `cert.Resolve`): its negation, then those clauses, reach a clause with
# every literal false. So a refutation is the derived clauses, the last of
# them empty, and `smt.solve` turns it into `cert.Resolve` steps for
# `cert.checks` to check. Nothing here is proved but that the work stays
# within its budget: the search's answers are checked, never trusted.
#
# The state is records of arrays updated in place: each update takes its
# record apart with `match`, so the record is the function's own and its
# arrays have no other reference (SPEC §14, "Memory").
#
# Derived clauses keep their hints small: a literal assigned at level 0
# by a clause of two or more literals is first derived as a clause of its
# own (`[l]`, from the units of the other literals and that clause), so
# every level-0 literal has a one-literal clause as its reason, and a
# learned clause names the reasons of its level-0 literals as one hint
# each.

module cdcl

import std.array
import std.list

# A clause derived by unit propagation: `lits`, from the clauses `hints`
# (numbered as above), in order. Clause `id` is the one numbered so.
export record Derived
    id~Nat
    lits~List Nat
    hints~List Nat

# How the search ended: every clause satisfied at once (`values`, the value
# of each variable); a refutation (`derived`, every clause derived in the
# order derived, the last one empty, and `learned`, how many conflicts it
# analysed: each gave a learned clause, and none means unit propagation
# alone refuted the clauses); or out of work.
export enum Ended
    Satisfied values        : values~List Bool
    Refuted derived learned : derived~List Derived, learned~Nat
    OutOfWork

export record Searched
    ended~Ended
    left~Nat

# ── Literals ─────────────────────────────────────────────────────────────────

export fn positive v -> l : v~Nat, l~Nat
    2 * v

export fn negative v -> l : v~Nat, l~Nat
    2 * v + 1

fn var_of l -> v : l~Nat, v~Nat
    l / 2

fn neg l -> r : l~Nat, r~Nat
    if l % 2 == 0 then l + 1 else l - 1

# Whether `l` takes its variable as true.
fn is_pos l -> r : l~Nat, r~Bool
    l % 2 == 0

# ── State ────────────────────────────────────────────────────────────────────

# A variable's value: unassigned, true or false.
let UNSET = 0
let TRUE = 1
let FALSE = 2

# The reason of a decision: no clause. (Never read: a decision is never
# resolved, and no level-0 literal is one.)
let NONE = 0

# Per variable: its value, the level it was assigned at, the clause that
# gave it, the value it last had, its activity, and whether conflict
# analysis has seen it (false between analyses).
record Vars
    vals~Array Nat
    levels~Array Nat
    reasons~Array Nat
    phases~Array Bool
    acts~Array Nat
    seen~Array Bool

# The literals assigned, the last first, and how many; those not yet
# propagated; the decision level, and the number of literals assigned
# before each decision, the last first.
record Trail
    lits~List Nat
    assigned~Nat
    queue~List Nat
    level~Nat
    starts~List Nat

# The clauses (given, then derived; the array has room for more than
# `count`), and for each literal the clauses that watch it: two literals of
# each clause of two or more, kept as its first two. `derived` are the
# derived clauses, the last first.
record Db
    clauses~Array (Array Nat)
    count~Nat
    watches~Array (List Nat)
    derived~List Derived

# How much activity a conflict adds, conflicts since the last restart,
# restarts so far, and conflicts so far.
record Stats
    bump~Nat
    conflicts~Nat
    restarts~Nat
    learned~Nat

record State
    vars~Vars
    trail~Trail
    db~Db
    stats~Stats

fn get xs i -> r : xs~Array Nat, i~Nat, r~Nat
    if i < len xs then xs[i] else 0

fn put xs i x -> r : xs~Array Nat, i~Nat, x~Nat, r~Array Nat
    if i < len xs then array.set xs i x else xs

fn put_bool xs i x -> r : xs~Array Bool, i~Nat, x~Bool, r~Array Bool
    if i < len xs then array.set xs i x else xs

fn clause_at db c -> r : db~Db, c~Nat, r~Array Nat
    if c < len db.clauses then db.clauses[c] else array.from_list []

# The value of literal `l`: `UNSET`, `TRUE` or `FALSE`.
fn value vs l -> r : vs~Vars, l~Nat, r~Nat
    let v = get vs.vals (var_of l)
    if v == UNSET then UNSET else if (v == TRUE) == is_pos l then TRUE else FALSE

fn level_of vs l -> r : vs~Vars, l~Nat, r~Nat
    get vs.levels (var_of l)

fn reason_of vs l -> r : vs~Vars, l~Nat, r~Nat
    get vs.reasons (var_of l)

# Clause `c` added to the clauses `l` watches.
fn watch_in ws l c -> r : ws~Array (List Nat), l~Nat, c~Nat, r~Array (List Nat)
    if l < len ws
        let w = ws[l]
        array.set ws l (c :: w)
    else
        ws

# Clause `cl` added, numbered `db.count`, and if `watched`, watched by its
# first two literals.
fn add_clause db cl watched -> r : db~Db, cl~Array Nat, watched~Bool, r~Db
    match db
        Db cs count ws ds ->
            let grown = if count < len cs then array.set cs count cl else cs ++ array.repeat (len cs + 1) cl
            if watched and len cl >= 2
                let first = cl[0]
                let second = cl[1]
                Db grown (count + 1) (watch_in (watch_in ws first count) second count) ds
            else
                Db grown (count + 1) ws ds

# Clause `lits` derived from `hints`, numbered `st.db.count`, and watched.
fn derive st lits hints -> r : st~State, lits~List Nat, hints~List Nat, r~State
    match st
        State vs tr db ss ->
            let d = Derived db.count lits hints
            match add_clause db (array.from_list lits) True
                Db cs count ws ds -> State vs tr (Db cs count ws (d :: ds)) ss

# Clause `c` of the clauses now `cl` (the same literals, in another order).
fn store st c cl -> r : st~State, c~Nat, cl~Array Nat, r~State
    match st
        State vs tr db ss ->
            match db
                Db cs count ws ds -> State vs tr (Db (if c < len cs then array.set cs c cl else cs) count ws ds) ss

fn watch st l c -> r : st~State, l~Nat, c~Nat, r~State
    match st
        State vs tr db ss ->
            match db
                Db cs count ws ds -> State vs tr (Db cs count (watch_in ws l c) ds) ss

# `l` made true at the current level, because of clause `reason`.
fn assign st l reason -> r : st~State, l~Nat, reason~Nat, r~State
    match st
        State vs tr db ss ->
            let v = var_of l
            let x = if is_pos l then TRUE else FALSE
            let assigned = match vs
                Vars vals levels reasons phases acts seen ->
                    Vars (put vals v x) (put levels v tr.level) (put reasons v reason) phases acts seen
            State assigned (Trail (l :: tr.lits) (tr.assigned + 1) (l :: tr.queue) tr.level tr.starts) db ss

# The reasons of the variables of `lits`: at level 0, the one-literal
# clauses that assigned them.
fn reasons_of vs lits -> r : vs~Vars, lits~List Nat, r~List Nat
    match lits
        []        -> []
        l :: rest -> reason_of vs l :: reasons_of vs rest

# `l` made true by clause `c`, whose other literals are false. At level 0
# with other literals, `[l]` is derived first and is the reason.
fn imply st l c -> r : st~State, l~Nat, c~Nat, r~State
    let cl = clause_at st.db c
    if st.trail.level == 0 and len cl >= 2
        let hints = reasons_of st.vars (list.drop 1 (array.to_list cl)) ++ [c]
        let unit = st.db.count
        assign (derive st [l] hints) l unit
    else
        assign st l c

# ── Propagation ──────────────────────────────────────────────────────────────

# How propagation ended: with clause `conflict` false, or with nothing left
# to propagate.
record Propagated
    state~State
    conflict~Option Nat
    left~Nat

fn propagate st budget -> r : st~State, budget~Nat, r~Propagated, r.left <= budget
    decreasing budget
    match st.trail.queue
        []        -> Propagated st None budget
        p :: rest ->
            if budget == 0
                Propagated st None 0
            else
                let f = neg p
                let (taken, ws) = take_watches st f rest
                let visited = visit taken f ws [] (budget - 1)
                match visited.conflict
                    Some _ -> visited
                    None   -> propagate visited.state visited.left

# The clauses watching `f`, and the state without them, its queue `rest`.
fn take_watches st f rest -> r : st~State, f~Nat, rest~List Nat, r~(State, List Nat)
    match st
        State vs tr db ss ->
            match db
                Db cs count ws ds ->
                    let popped = Trail tr.lits tr.assigned rest tr.level tr.starts
                    if f < len ws
                        let w = ws[f]
                        (State vs popped (Db cs count (array.set ws f []) ds) ss, w)
                    else
                        (State vs popped (Db cs count ws ds) ss, [])

# `kept` watching `f` again.
fn rewatch st f kept -> r : st~State, f~Nat, kept~List Nat, r~State
    match st
        State vs tr db ss ->
            match db
                Db cs count ws ds ->
                    if f < len ws
                        let w = ws[f]
                        State vs tr (Db cs count (array.set ws f (kept ++ w)) ds) ss
                    else
                        State vs tr (Db cs count ws ds) ss

# The clauses `ws` watching `f`, which is now false, each looked at: `kept`
# are those still watching it.
fn visit st f ws kept budget -> r : st~State, f~Nat, ws~List Nat, kept~List Nat, budget~Nat, r~Propagated,
                                    r.left <= budget
    decreasing budget
    match ws
        []        -> Propagated (rewatch st f kept) None budget
        c :: rest ->
            if budget == 0
                Propagated (rewatch st f (ws ++ kept)) None 0
            else
                let cl0 = clause_at st.db c
                if len cl0 < 2
                    visit st f rest kept (budget - 1)
                else
                    # `f` second.
                    let swap = cl0[0] == f
                    let other = cl0[1]
                    let cl = if swap then array.set (array.set cl0 0 other) 1 f else cl0
                    let first = cl[0]
                    let st2 = if swap then store st c cl else st
                    if value st2.vars first == TRUE
                        visit st2 f rest (c :: kept) (budget - 1)
                    else
                        match replacement st2.vars cl 2
                            Some k if k < len cl ->
                                let x = cl[k]
                                let moved = array.set (array.set cl 1 x) k f
                                visit (watch (store st2 c moved) x c) f rest kept (budget - 1)
                            _ ->
                                if value st2.vars first == FALSE
                                    Propagated (rewatch st2 f (c :: rest ++ kept)) (Some c) (budget - 1)
                                else
                                    visit (imply st2 first c) f rest (c :: kept) (budget - 1)

# The position, from `k`, of a literal of `cl` that isn't false.
fn replacement vs cl k -> r : vs~Vars, cl~Array Nat, k~Nat, k <= len cl, r~Option Nat
    decreasing len cl - k
    if k < len cl
        if value vs cl[k] != FALSE then Some k else replacement vs cl (k + 1)
    else
        None

# ── Conflict analysis ────────────────────────────────────────────────────────

# What analysing a conflict gives: the learned clause (its literal of the
# conflict's level first), its hints, the level to go back to, and the
# variables to bump; or nothing (`lits` empty) if the work ran out.
record Learned
    lits~List Nat
    hints~List Nat
    back~Nat
    bumped~List Nat

# The state after analysis, with its marks cleared, what it learned, and
# the work left.
record Analysed
    state~State
    learned~Learned
    left~Nat

# The marks after resolving, what was learned, and the work left.
record Resolved
    marks~Marks
    learned~Learned
    left~Nat

let NOTHING = Learned [] [] 0 []

# The marks of conflict analysis: the variables seen (`seen`, taken out of
# the state while it runs, and `vars`), the conflict level's literals seen
# and not yet resolved, the learned clause's other literals, and the
# level-0 reasons.
record Marks
    seen~Array Bool
    vars~List Nat
    open~Nat
    others~List Nat
    zeros~List Nat

fn is_seen seen v -> r : seen~Array Bool, v~Nat, r~Bool
    v < len seen and seen[v]

# The literals `lits` of a clause, each false, marked; `skip` is the
# variable the clause gives, left out.
fn mark vs level m lits skip -> r : vs~Vars, level~Nat, m~Marks, lits~List Nat, skip~Nat, r~Marks
    match lits
        []        -> m
        q :: rest ->
            let v = var_of q
            if v == skip or is_seen m.seen v
                mark vs level m rest skip
            else
                let lv = get vs.levels v
                match m
                    Marks seen vars open others zeros ->
                        let seen2 = put_bool seen v True
                        let marked = if lv == 0
                            Marks seen2 (v :: vars) open others (get vs.reasons v :: zeros)
                        else if lv == level
                            Marks seen2 (v :: vars) (open + 1) others zeros
                        else
                            Marks seen2 (v :: vars) open (q :: others) zeros
                        mark vs level marked rest skip

# The conflict on clause `conflict` analysed: the learned clause, and the
# state with its marks cleared.
fn analyze st conflict budget -> r : st~State, conflict~Nat, budget~Nat, r~Analysed, r.left <= budget
    match st
        State vs tr db ss ->
            match vs
                Vars vals levels reasons phases acts seen ->
                    let bare = Vars vals levels reasons phases acts (array.from_list [])
                    let cl = array.to_list (clause_at db conflict)
                    let m = mark bare tr.level (Marks seen [] 0 [] []) cl (len vals)
                    let cost = list.length cl
                    let done = if cost >= budget
                        Resolved m NOTHING 0
                    else
                        resolve bare db tr.level m tr.lits [] conflict (budget - cost)
                    match bare
                        Vars vals2 levels2 reasons2 phases2 acts2 _ ->
                            let cleared = clear done.marks.seen done.marks.vars
                            Analysed (State (Vars vals2 levels2 reasons2 phases2 acts2 cleared) tr db ss) done.learned done.left

fn clear seen vs -> r : seen~Array Bool, vs~List Nat, r~Array Bool
    match vs
        []        -> seen
        v :: rest -> clear (put_bool seen v False) rest

# Walking the trail from its last literal: each marked literal of the
# conflict level resolved with its reason, until one is left, the first
# unique implication point. `used` are the reasons resolved, the first
# assigned first.
fn resolve vs db level m trail used conflict budget -> r : vs~Vars, db~Db, level~Nat, m~Marks, trail~List Nat,
                                                           used~List Nat, conflict~Nat, budget~Nat, r~Resolved,
                                                           r.left <= budget
    decreasing budget
    match trail
        []        -> Resolved m NOTHING budget
        p :: rest ->
            if budget == 0
                Resolved m NOTHING 0
            else
                let v = var_of p
                if not (is_seen m.seen v)
                    resolve vs db level m rest used conflict (budget - 1)
                else if m.open <= 1
                    let lits = neg p :: m.others
                    let hints = m.zeros ++ used ++ [conflict]
                    Resolved m (Learned (second_highest vs lits) hints (back_level vs m.others 0) m.vars) (budget - 1)
                else
                    let c = get vs.reasons v
                    let reason = array.to_list (clause_at db c)
                    let cost = 1 + list.length reason
                    if cost > budget
                        Resolved m NOTHING 0
                    else
                        let fewer = match m
                            Marks seen vars open others zeros -> Marks seen vars (open - 1) others zeros
                        resolve vs db level (mark vs level fewer reason v) rest (c :: used) conflict (budget - cost)

# The highest level among `lits`, or `best` if higher.
fn back_level vs lits best -> r : vs~Vars, lits~List Nat, best~Nat, r~Nat
    match lits
        []        -> best
        l :: rest ->
            let lv = level_of vs l
            back_level vs rest (if lv > best then lv else best)

# `lits` with a literal of the highest level among the others second, so
# the two watched are the last to become false again.
fn second_highest vs lits -> r : vs~Vars, lits~List Nat, r~List Nat
    match lits
        first :: rest ->
            match pick vs rest (back_level vs rest 0) []
                Some (l, others) -> first :: l :: others
                None             -> lits
        []            -> []

fn pick vs lits top before -> r : vs~Vars, lits~List Nat, top~Nat, before~List Nat, r~Option (Nat, List Nat)
    match lits
        []        -> None
        l :: rest -> if level_of vs l == top then Some (l, list.reverse before ++ rest) else pick vs rest top (l :: before)

# ── Backjumping and decisions ────────────────────────────────────────────────

# Every assignment above level `to` undone.
fn backjump st to -> r : st~State, to~Nat, r~State
    let at = if to <= st.trail.level then to else st.trail.level
    let keep = nth_start st.trail.starts (st.trail.level - at)
    let n = if keep <= st.trail.assigned then st.trail.assigned - keep else 0
    undo st n at

# The `k`-th of `starts`, counting from 1.
fn nth_start starts k -> r : starts~List Nat, k~Nat, r~Nat
    match starts
        []        -> 0
        s :: rest -> if k <= 1 then s else nth_start rest (k - 1)

# The last `n` assignments undone, then the level made `to`.
fn undo st n to -> r : st~State, n~Nat, to~Nat, r~State
    match st
        State vs tr db ss ->
            match tr.lits
                p :: rest if n > 0 ->
                    let v = var_of p
                    let unset = match vs
                        Vars vals levels reasons phases acts seen ->
                            Vars (put vals v UNSET) levels reasons (put_bool phases v (is_pos p)) acts seen
                    let assigned = if tr.assigned > 0 then tr.assigned - 1 else 0
                    undo (State unset (Trail rest assigned tr.queue tr.level tr.starts) db ss) (n - 1) to
                _ ->
                    let starts = list.drop (if to <= tr.level then tr.level - to else 0) tr.starts
                    State vs (Trail tr.lits tr.assigned [] to starts) db ss

# The unassigned variable of highest activity, from `v` on.
fn choose vs v best -> r : vs~Vars, v~Nat, v <= len vs.vals, best~Option Nat, r~Option Nat
    decreasing len vs.vals - v
    if v < len vs.vals
        if vs.vals[v] != UNSET
            choose vs (v + 1) best
        else
            match best
                Some b if get vs.acts b >= get vs.acts v -> choose vs (v + 1) best
                _ -> choose vs (v + 1) (Some v)
    else
        best

# A new level, and `v` given the value it last had (false at first).
fn decide st v -> r : st~State, v~Nat, r~State
    let phase = v < len st.vars.phases and st.vars.phases[v]
    let l = if phase then positive v else negative v
    match st
        State vs tr db ss ->
            assign (State vs (Trail tr.lits tr.assigned tr.queue (tr.level + 1) (tr.assigned :: tr.starts)) db ss) l NONE

fn bump_all acts vs by -> r : acts~Array Nat, vs~List Nat, by~Nat, r~Array Nat
    match vs
        []        -> acts
        v :: rest -> bump_all (put acts v (get acts v + by)) rest by

# ── The search ───────────────────────────────────────────────────────────────

# Conflicts before the `k`-th restart (from 0): 64 times the `k`-th term of
# the Luby sequence (1, 1, 2, 1, 1, 2, 4, …).
fn restart_after k -> r : k~Nat, r~Nat
    64 * luby (k + 1) 64

# The `i`-th term of the Luby sequence, from 1: `2^(n-1)` if `i` is
# `2^n - 1`, else the term `2^(n-1) - 1` before, for the least such `2^n - 1`
# above `i`. `fuel` bounds the recursion.
fn luby i fuel -> r : i~Nat, fuel~Nat, r~Nat
    decreasing fuel
    let size = block i 1 64
    let half = (size - 1) / 2
    if fuel == 0 or size <= i
        (size + 1) / 2
    else if half < i
        luby (i - half) (fuel - 1)
    else
        1

# The least `2^n - 1` from `size` (one such) that is at least `i`.
fn block i size fuel -> r : i~Nat, size~Nat, fuel~Nat, r~Nat
    decreasing fuel
    if size >= i or fuel == 0 then size else block i (2 * size + 1) (fuel - 1)

fn search st budget -> r : st~State, budget~Nat, r~Searched, r.left <= budget
    decreasing budget
    if budget == 0
        Searched OutOfWork 0
    else
        let p = propagate st (budget - 1)
        match p.conflict
            Some c ->
                if p.state.trail.level == 0
                    let cl = array.to_list (clause_at p.state.db c)
                    let empty = Derived p.state.db.count [] (reasons_of p.state.vars cl ++ [c])
                    Searched (Refuted (list.reverse (empty :: p.state.db.derived)) p.state.stats.learned) p.left
                else
                    let analysed = analyze p.state c p.left
                    if analysed.left == 0 or analysed.learned.lits == []
                        Searched OutOfWork 0
                    else
                        search (learn analysed.state analysed.learned) (analysed.left - 1)
            None   ->
                if p.left == 0
                    Searched OutOfWork 0
                else
                    let cost = 1 + len p.state.vars.vals
                    if cost > p.left
                        Searched OutOfWork 0
                    else
                        match choose p.state.vars 0 None
                            None   -> Searched (Satisfied (values p.state.vars 0)) (p.left - cost)
                            Some v -> search (decide p.state v) (p.left - cost)

# The learned clause added, the search gone back to its level (or to level
# 0 after enough conflicts, a restart), and its first literal assigned.
fn learn st learned -> r : st~State, learned~Learned, r~State
    let conflicts = st.stats.conflicts + 1
    let restart = conflicts >= restart_after st.stats.restarts
    let bump = st.stats.bump
    let big = bump > 1000000000
    let counted = match st
        State vs tr db _ ->
            let bumped = match vs
                Vars vals levels reasons phases acts seen ->
                    let more = bump_all acts learned.bumped bump
                    Vars vals levels reasons phases (if big then array.map (\a -> a / 2) more else more) seen
            let restarts = if restart then st.stats.restarts + 1 else st.stats.restarts
            let more_bump = if big then bump / 2 else bump + bump / 16 + 1
            let stats = Stats more_bump (if restart then 0 else conflicts) restarts (st.stats.learned + 1)
            State bumped tr db stats
    let c = counted.db.count
    let added = derive (backjump counted learned.back) learned.lits learned.hints
    let asserted = match learned.lits
        l :: _ -> assign added l c
        []     -> added
    if restart and learned.back > 0 then backjump asserted 0 else asserted

fn values vs v -> r : vs~Vars, v~Nat, v <= len vs.vals, r~List Bool
    decreasing len vs.vals - v
    if v < len vs.vals then (vs.vals[v] == TRUE) :: values vs (v + 1) else []

# ── Starting ─────────────────────────────────────────────────────────────────

# Whether `cl` has a literal and its negation.
fn tautology cl -> r : cl~List Nat, r~Bool
    match cl
        []        -> False
        l :: rest -> list.contains rest (neg l) or tautology rest

fn dedup cl seen -> r : cl~List Nat, seen~List Nat, r~List Nat
    match cl
        []        -> list.reverse seen
        l :: rest -> if list.contains seen l then dedup rest seen else dedup rest (l :: seen)

fn usable cl -> r : cl~List Nat, r~Bool
    not (tautology cl) and dedup cl [] == cl

# The given clauses added, numbered from 0; one with a literal and its
# negation is never watched, and one with a literal repeated is watched
# once derived again without (after all the given ones, `add_once`).
fn add_given db given -> r : db~Db, given~List (List Nat), r~Db
    match given
        []         -> db
        cl :: rest -> add_given (add_clause db (array.from_list cl) (usable cl)) rest

fn add_once st given k -> r : st~State, given~List (List Nat), k~Nat, r~State
    match given
        []         -> st
        cl :: rest ->
            let st2 = if not (tautology cl) and not (usable cl) then derive st (dedup cl []) [k] else st
            add_once st2 rest (k + 1)

# Each clause of one literal assigned, and an empty clause found: clause `c`
# of the state is the next looked at.
fn start_units st c budget -> r : st~State, c~Nat, budget~Nat, r~Searched, r.left <= budget
    decreasing budget
    if budget == 0
        Searched OutOfWork 0
    else if c < st.db.count
        let cl = clause_at st.db c
        if len cl == 0
            Searched (Refuted (list.reverse (Derived st.db.count [] [c] :: st.db.derived)) 0) (budget - 1)
        else if len cl == 1
            let l = cl[0]
            let vl = value st.vars l
            if vl == UNSET
                start_units (assign st l c) (c + 1) (budget - 1)
            else if vl == FALSE
                let empty = Derived st.db.count [] [reason_of st.vars l, c]
                Searched (Refuted (list.reverse (empty :: st.db.derived)) 0) (budget - 1)
            else
                start_units st (c + 1) (budget - 1)
        else
            start_units st (c + 1) (budget - 1)
    else
        search st (budget - 1)

# Whether the clauses `given` over variables `0 … vars - 1` can all be
# satisfied, within `budget`. Every literal of `given` is below `2 vars`.
export fn search_clauses vars given budget -> r : vars~Nat, given~List (List Nat), budget~Nat, r~Searched,
                                                  r.left <= budget
    let vs = (Vars (array.repeat vars UNSET) (array.repeat vars 0) (array.repeat vars NONE) (array.repeat vars False)
              (array.repeat vars 0) (array.repeat vars False))
    let db = add_given (Db (array.from_list []) 0 (array.repeat (2 * vars) []) []) given
    start_units (add_once (State vs (Trail [] 0 [] 0 []) db (Stats 1 0 0 0)) given 0) 0 budget
