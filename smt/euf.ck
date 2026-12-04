# euf.ck — equality with uninterpreted functions: an e-graph with
# congruence closure (#751, S6c), and its conclusions as `smt.cert` steps.
#
# The e-graph holds closed terms, numbered from 0 as they are added: an
# application by its head and its arguments' numbers, any other term (a
# `let`, a `lambda`) as a leaf it doesn't look into. Equal terms are in one
# class: by the equalities given (`merge`), and by congruence: `h xs…` and
# `h ys…` are merged as soon as the arguments in each place are in one
# class.
#
# **The search, not the checker.** Nothing here is proved: every
# conclusion leaves as steps (`Refl`, `Symm`, `Trans`, `Cong`) that
# `cert.checks` checks. `explain` gives them: the equalities given that two
# terms of one class rest on, and the steps whose clauses, by unit
# propagation from those equalities, derive the two terms' equality.
#
# **Explanations** follow a proof forest (Nieuwenhuis and Oliveras, "Fast
# congruence closure and extensions", 2007): each merge adds one edge
# between the two terms it was asked to merge (not their classes'
# representatives), labeled with why. The path between two terms of one
# class is their explanation; a congruence edge's arguments are explained
# in turn. An explanation spends the work it is given (a unit per pair
# explained and per step made), and explains each pair once: a pair asked
# again adds no step, or `Symm` the other way round.
#
# **Persistent.** Every operation gives a new e-graph and leaves the old
# one as it was, so a search that backtracks keeps the one it had.

module euf

import std.list
import term (Term, Head, App)
import term (Fun, Con, Is, Sel, Num, Boolean, ConstArr, EmptySeq)
import cert (Step, Refl, Symm, Trans, Cong)

# ── Maps from numbers ────────────────────────────────────────────────────────
# `std` has no map yet (#31). This one is a binary trie on the key: key 0
# at the root, then key `k + 1` in the branch `k % 2`, at `k / 2`.

export enum NatMap v : v~Type
    Empty
    Branch here zero one : here~Option v, zero~NatMap v, one~NatMap v

export fn get m k -> r : m~NatMap v, k~Nat, r~Option v
    decreasing k
    match m
        Empty                -> None
        Branch here zero one ->
            if k == 0
                here
            else if (k - 1) % 2 == 0
                get zero ((k - 1) / 2)
            else
                get one ((k - 1) / 2)

export fn put m k x -> r : m~NatMap v, k~Nat, x~v, r~NatMap v
    decreasing k
    match m
        Empty                ->
            if k == 0
                Branch (Some x) Empty Empty
            else if (k - 1) % 2 == 0
                Branch None (put Empty ((k - 1) / 2) x) Empty
            else
                Branch None Empty (put Empty ((k - 1) / 2) x)
        Branch here zero one ->
            if k == 0
                Branch (Some x) zero one
            else if (k - 1) % 2 == 0
                Branch here (put zero ((k - 1) / 2) x) one
            else
                Branch here zero (put one ((k - 1) / 2) x)

fn get_or m k d -> r : m~NatMap v, k~Nat, d~v, r~v
    match get m k
        Some x -> x
        None   -> d

# ── The e-graph ──────────────────────────────────────────────────────────────

# A term added: its head and arguments' numbers if it is an application.
record Node
    term~Term
    app~Option (Head, List Nat)

# Why two terms are equal: an equality given (its atom, `(= x y)`, as it
# was given), or congruence (two applications of one head whose arguments
# are equal).
export enum Why
    Given atom    : atom~Term
    Congruent a b : a~Nat, b~Nat

# An edge of the proof forest, to the term numbered `to`.
record Edge
    to~Nat
    why~Why

export abstract record Egraph
    # How many terms there are; they are numbered below it.
    count~Nat
    nodes~NatMap Node
    # Applications by `hash` of their head and arguments, and the leaves
    # (few: a `let` or a `lambda` as a whole): to number each term once.
    apps~NatMap (List Nat)
    leaves~List Nat
    # Each term's class, named by one of its terms, and each class's terms.
    root~NatMap Nat
    members~NatMap (List Nat)
    # Each class's uses: the applications with an argument in it.
    uses~NatMap (List Nat)
    # The heads of the terms that are an argument, by `head_key`.
    arg_heads~NatMap Bool
    # Applications by `hash` of their head and their arguments' classes:
    # to find congruent ones. Entries go stale as classes merge; a lookup
    # compares the signature again.
    sigs~NatMap (List Nat)
    forest~NatMap Edge
    # False if some operation ran out of fuel: then classes may be missing
    # merges (never wrong ones).
    complete~Bool

export fn empty -> g : g~Egraph
    Egraph 0 Empty Empty [] Empty Empty Empty Empty Empty Empty True

fn with_leaves g x -> r : g~Egraph, x~List Nat, r~Egraph
    Egraph g.count g.nodes g.apps x g.root g.members g.uses g.arg_heads g.sigs g.forest g.complete

fn with_apps g x -> r : g~Egraph, x~NatMap (List Nat), r~Egraph
    Egraph g.count g.nodes x g.leaves g.root g.members g.uses g.arg_heads g.sigs g.forest g.complete

fn with_uses g x -> r : g~Egraph, x~NatMap (List Nat), r~Egraph
    Egraph g.count g.nodes g.apps g.leaves g.root g.members x g.arg_heads g.sigs g.forest g.complete

fn with_arg_heads g x -> r : g~Egraph, x~NatMap Bool, r~Egraph, r.count == g.count
    Egraph g.count g.nodes g.apps g.leaves g.root g.members g.uses x g.sigs g.forest g.complete

fn with_sigs g x -> r : g~Egraph, x~NatMap (List Nat), r~Egraph, r.count == g.count
    Egraph g.count g.nodes g.apps g.leaves g.root g.members g.uses g.arg_heads x g.forest g.complete

fn incomplete g -> r : g~Egraph, r~Egraph, r.count == g.count
    Egraph g.count g.nodes g.apps g.leaves g.root g.members g.uses g.arg_heads g.sigs g.forest False

fn node g k -> r : g~Egraph, k~Nat, r~Option Node
    get g.nodes k

# The term numbered `k`.
export fn term_of g k -> t : g~Egraph, k~Nat, t~Term
    match node g k
        Some n -> n.term
        None   -> App (Boolean False) []

# The class of the term numbered `k`.
export fn find g k -> r : g~Egraph, k~Nat, r~Nat
    get_or g.root k k

# Whether the terms numbered `a` and `b` are in one class.
export fn equal g a b -> r : g~Egraph, a~Nat, b~Nat, r~Bool
    find g a == find g b

# How many terms there are: they are numbered from 0 below it.
export fn size g -> n : g~Egraph, n~Nat
    g.count

# How many leaves there are (terms that aren't applications: a `let` or a
# `lambda` as a whole). `add` and `lookup` compare a leaf they are given
# with each of them (`find_leaf`), at its size at most. Counting them walks
# them once.
export fn leaf_count g -> n : g~Egraph, n~Nat
    list.length g.leaves

# The terms of the class of the term numbered `k`, by number.
export fn members g k -> ks : g~Egraph, k~Nat, ks~List Nat
    get_or g.members (find g k) [k]

# The arguments' numbers of the term numbered `k`, if it is an
# application of the e-graph.
export fn args_of g k -> r : g~Egraph, k~Nat, r~Option (List Nat)
    match node g k
        Some n ->
            match n.app
                Some (_, ks) -> Some ks
                None         -> None
        None   -> None

# Whether the term numbered `k`, or one in its class, is an argument of
# an application of the e-graph (before any merge: whether it is one).
export fn is_argument g k -> r : g~Egraph, k~Nat, r~Bool
    get_or g.uses (find g k) [] != []

# Whether a term that is an argument has a head with `h`'s `head_key`.
export fn argument_head g h -> r : g~Egraph, h~Head, r~Bool
    get_or g.arg_heads (head_key h) False

# A key for each head: `head_code`, but each operation its own. Two heads
# may share one (`mix` reduces it).
export fn head_key h -> r : h~Head, r~Nat
    match h
        Prim o -> mix 11 (op_code o OPS 0)
        _      -> head_code h

let OPS = [term.Not, term.And, term.Or, term.Implies, term.Ite, term.Eq, term.Add, term.Sub, term.Neg, term.Mul, term.Div, term.Mod, term.Lt,
           term.Le, term.Gt, term.Ge, term.Select, term.Store, term.MapAdd, term.SeqLen, term.SeqNth, term.SeqUnit, term.SeqConcat,
           term.SeqExtract]

fn op_code o ops k -> r : o~term.Op, ops~List term.Op, k~Nat, r~Nat
    match ops
        []        -> k
        p :: rest -> if p == o then k else op_code o rest (k + 1)

# The number of `t`, if the e-graph has it; it adds nothing. It looks at
# each subterm of `t` once.
export fn lookup g t -> r : g~Egraph, t~Term, r~Option Nat
    match t
        App h args ->
            match lookup_all g args
                Some ks -> find_app g h ks (get_or g.apps (hash h ks) [])
                None    -> None
        _          -> find_leaf g t g.leaves

fn lookup_all g ts -> r : g~Egraph, ts~List Term, r~Option (List Nat)
    match ts
        []        -> Some []
        t :: rest ->
            match (lookup g t, lookup_all g rest)
                (Some k, Some ks) -> Some (k :: ks)
                _                 -> None

# False if some operation ran out of fuel: then some merges congruence
# calls for may be missing (never a wrong one).
export fn complete g -> r : g~Egraph, r~Bool
    g.complete

# ── Hashing ──────────────────────────────────────────────────────────────────

let BUCKETS = 1048573

fn mix h x -> r : h~Nat, x~Nat, r~Nat
    (h * 31 + x) % BUCKETS

fn head_code h -> r : h~Head, r~Nat
    match h
        Fun f      -> mix 1 f
        Con d k _  -> mix (mix 2 d) k
        Is d k     -> mix (mix 3 d) k
        Sel d k j  -> mix (mix (mix 4 d) k) j
        Num n      -> mix 5 (n % BUCKETS)
        Boolean b  -> if b then 6 else 7
        Prim _     -> 8
        ConstArr _ -> 9
        EmptySeq _ -> 10

fn hash h ks -> r : h~Head, ks~List Nat, r~Nat
    match ks
        []        -> head_code h
        k :: rest -> mix (hash h rest) k

# ── Adding terms ─────────────────────────────────────────────────────────────

# The number of `t`, added (with its subterms) if it isn't there.
export fn add g t -> r : g~Egraph, t~Term, r~(Egraph, Nat)
    match t
        App h args ->
            let (g1, ks) = add_all g args
            match find_app g1 h ks (get_or g1.apps (hash h ks) [])
                Some k -> (g1, k)
                None   -> new_app g1 t h ks
        _          ->
            match find_leaf g t g.leaves
                Some k -> (g, k)
                None   ->
                    let k = g.count
                    let g1 = with_node g k (Node t None)
                    (with_leaves g1 (k :: g1.leaves), k)

export fn add_all g ts -> r : g~Egraph, ts~List Term, r~(Egraph, List Nat)
    match ts
        []        -> (g, [])
        t :: rest ->
            let (g1, k) = add g t
            let (g2, ks) = add_all g1 rest
            (g2, k :: ks)

fn find_app g h ks cands -> r : g~Egraph, h~Head, ks~List Nat, cands~List Nat, r~Option Nat
    match cands
        []        -> None
        c :: rest ->
            match node g c
                Some n -> if n.app == Some (h, ks) then Some c else find_app g h ks rest
                None   -> find_app g h ks rest

fn find_leaf g t cands -> r : g~Egraph, t~Term, cands~List Nat, r~Option Nat
    match cands
        []        -> None
        c :: rest -> if term_of g c == t then Some c else find_leaf g t rest

# A new term numbered `k`, in a class of its own.
fn with_node g k n -> r : g~Egraph, k~Nat, n~Node, r~Egraph
    Egraph (k + 1) (put g.nodes k n) g.apps g.leaves (put g.root k k) (put g.members k [k]) g.uses g.arg_heads g.sigs g.forest g.complete

fn new_app g t h ks -> r : g~Egraph, t~Term, h~Head, ks~List Nat, r~(Egraph, Nat)
    let k = g.count
    let g1 = with_node g k (Node t (Some (h, ks)))
    let g2 = with_uses (with_apps g1 (put g1.apps (hash h ks) (k :: get_or g1.apps (hash h ks) []))) (add_uses g1.uses (classes g1 ks) k)
    let g3 = with_arg_heads g2 (argument_heads g1 ks g2.arg_heads)
    (settle g3 [k] (g3.count + 1), k)

# The heads of the terms numbered `ks` marked in `m`.
fn argument_heads g ks m -> r : g~Egraph, ks~List Nat, m~NatMap Bool, r~NatMap Bool
    match ks
        []        -> m
        k :: rest ->
            match term_of g k
                App h _ -> argument_heads g rest (put m (head_key h) True)
                _       -> argument_heads g rest m

fn classes g ks -> r : g~Egraph, ks~List Nat, r~List Nat
    match ks
        []        -> []
        k :: rest -> find g k :: classes g rest

fn add_uses uses rs k -> r : uses~NatMap (List Nat), rs~List Nat, k~Nat, r~NatMap (List Nat)
    match rs
        []        -> uses
        x :: rest -> add_uses (put uses x (k :: get_or uses x [])) rest k

# ── Merging ──────────────────────────────────────────────────────────────────

# An application's signature: its head and its arguments' classes.
fn signature g k -> r : g~Egraph, k~Nat, r~Option (Head, List Nat)
    match node g k
        Some n ->
            match n.app
                Some (h, ks) -> Some (h, classes g ks)
                None         -> None
        None   -> None

# Merge the classes of `a` and `b`, because of `why`, and everything
# congruence then merges.
export fn merge g a b why -> r : g~Egraph, a~Nat, b~Nat, why~Why, r~Egraph, size r == size g
    close g [(a, b, why)] (g.count * g.count + 1)

# A merge still to do: two terms and why they are equal.
fn close g todo fuel -> r : g~Egraph, todo~List (Nat, Nat, Why), fuel~Nat, r~Egraph, r.count == g.count
    decreasing fuel
    match todo
        []                  -> g
        (a, b, why) :: rest ->
            if fuel == 0
                incomplete g
            else if find g a == find g b
                close g rest (fuel - 1)
            else
                let (g1, more) = union g a b why
                close g1 (more ++ rest) (fuel - 1)

# The applications among `ks` whose signature another one with the same
# signature has, as merges to do; the others entered under their
# signature. `fuel` bounds the whole.
fn settle g ks fuel -> r : g~Egraph, ks~List Nat, fuel~Nat, r~Egraph, r.count == g.count
    let (g1, todo) = enter g ks
    close g1 todo fuel

fn enter g ks -> r : g~Egraph, ks~List Nat, r~(Egraph, List (Nat, Nat, Why)),
                     match r
                         (h, _) -> h.count == g.count
    match ks
        []        -> (g, [])
        k :: rest ->
            let (g1, todo) = enter g rest
            match signature g1 k
                Some (h, rs) ->
                    let key = hash h rs
                    let cands = get_or g1.sigs key []
                    match congruent g1 k (h, rs) cands
                        Some c -> (g1, (k, c, Congruent k c) :: todo)
                        None   -> (with_sigs g1 (put g1.sigs key (k :: cands)), todo)
                None         -> (g1, todo)

# Another application among `cands` with signature `s`, not in `k`'s class.
fn congruent g k s cands -> r : g~Egraph, k~Nat, s~(Head, List Nat), cands~List Nat, r~Option Nat
    match cands
        []        -> None
        c :: rest -> if c != k and signature g c == Some s and find g c != find g k then Some c else congruent g k s rest

# One merge: the smaller class joins the larger. Its terms move, the proof
# forest gets the edge `a`–`b`, and the uses of the smaller class are
# entered again under their new signatures.
fn union g a b why -> r : g~Egraph, a~Nat, b~Nat, why~Why, r~(Egraph, List (Nat, Nat, Why)),
                          match r
                              (h, _) -> h.count == g.count
    let ra = find g a
    let rb = find g b
    let ma = get_or g.members ra []
    let mb = get_or g.members rb []
    if list.length ma <= list.length mb
        join g a b ra rb ma mb why
    else
        join g b a rb ra mb ma why

# `a`'s class `ra` (terms `ma`) joins `b`'s class `rb` (terms `mb`).
fn join g a b ra rb ma mb why -> r : g~Egraph, a~Nat, b~Nat, ra~Nat, rb~Nat, ma~List Nat, mb~List Nat, why~Why,
                                     r~(Egraph, List (Nat, Nat, Why)),
                                     match r
                                         (h, _) -> h.count == g.count
                                         # If rerooting runs out of fuel (only if the forest has a cycle), the
                                         # old edge from `a` is lost: explanations through it come out short, so
                                         # the e-graph says it is incomplete.
    let (turned_around, rerooted) = match reroot g.forest a (g.count + 1)
        Some f -> (f, True)
        None   -> (g.forest, False)
    let forest = put turned_around a (Edge b why)
    let root = relabel g.root ma rb
    let ua = get_or g.uses ra []
    let ub = get_or g.uses rb []
    let members = put g.members rb (ma ++ mb)
    let uses = put g.uses rb (ua ++ ub)
    let g1 = Egraph g.count g.nodes g.apps g.leaves root members uses g.arg_heads g.sigs forest (g.complete and rerooted)
    enter g1 ua

fn relabel root ks r -> out : root~NatMap Nat, ks~List Nat, r~Nat, out~NatMap Nat
    match ks
        []        -> root
        k :: rest -> relabel (put root k r) rest r

# The proof forest with `k` the root of its tree: the edges on the path
# from `k` to the old root turned around. `None` if the path is longer than
# `fuel`.
fn reroot forest k fuel -> r : forest~NatMap Edge, k~Nat, fuel~Nat, r~Option (NatMap Edge)
    decreasing fuel
    match get forest k
        Some e ->
            if fuel == 0
                None
            else
                match reroot forest e.to (fuel - 1)
                    Some up -> Some (remove (put up e.to (Edge k e.why)) k)
                    None    -> None
        None   -> Some forest

fn remove m k -> r : m~NatMap v, k~Nat, r~NatMap v
    decreasing k
    match m
        Empty                -> Empty
        Branch here zero one ->
            if k == 0
                Branch None zero one
            else if (k - 1) % 2 == 0
                Branch here (remove zero ((k - 1) / 2)) one
            else
                Branch here zero (remove one ((k - 1) / 2))

# ── Explanations ─────────────────────────────────────────────────────────────

# How an explanation ended.
export enum Ended
    # Its steps derive every equality asked for.
    Whole
    # Its fuel ran out, or the proof forest had no path: the steps may stop
    # short, and `cert.checks` refuses what is built on them.
    Short
    # The work given ran out: the steps stop short.
    NoWork

# Why the pairs asked for are equal: the equalities given it rests on
# (`given`, as they were given), and steps whose clauses, in order, derive
# each pair's equality by unit propagation from those. `left` is the work
# not spent.
export record Explanation
    given~List Term
    steps~List Step
    ended~Ended
    left~Nat

# Whether an explanation, if there is one, spent no more than `work`, and
# made no more steps than the work it spent.
export transparent fn within r work -> b : r~Option Explanation, work~Nat, b~Bool
    match r
        Some e -> e.left <= work and list.length e.steps <= work - e.left
        None   -> True

# Whether each pair is in one class.
export transparent fn all_equal g pairs -> b : g~Egraph, pairs~List (Nat, Nat), b~Bool
    match pairs
        []             -> True
        (a, b) :: rest -> equal g a b and all_equal g rest

# An explanation being made: `done` the pairs `(a, b)` whose equality its
# steps already derive.
record State
    given~List Term
    steps~List Step
    done~List (Nat, Nat)
    ended~Ended
    left~Nat

fn going s -> r : s~State, r~Bool
    s.ended == Whole

# `n` units of work spent; none left, `NoWork`.
fn charge s n -> r : s~State, n~Nat, r~State, r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    if not (going s)
        s
    else if s.left < n
        State s.given s.steps s.done NoWork 0
    else
        State s.given s.steps s.done s.ended (s.left - n)

# `steps` made, a unit of work each.
fn made s steps -> r : s~State, steps~List Step, r~State, r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    if not (going s)
        s
    else if s.left < list.length steps
        State s.given s.steps s.done NoWork 0
    else
        have list.length_append s.steps steps
        State s.given (s.steps ++ steps) s.done s.ended (s.left - list.length steps)

fn resting s atom -> r : s~State, atom~Term, r~State, r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    State (s.given ++ [atom]) s.steps s.done s.ended s.left

fn cut s -> r : s~State, r~State, r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    if going s then State s.given s.steps s.done Short s.left else s

fn derived s a b -> r : s~State, a~Nat, b~Nat, r~State, r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    if going s then State s.given s.steps ((a, b) :: s.done) s.ended s.left else s

# `k` and the terms above it in the proof forest, `k` first, and whether
# they reach a root within `fuel`.
fn ancestors forest k fuel -> r : forest~NatMap Edge, k~Nat, fuel~Nat, r~(List Nat, Bool)
    decreasing fuel
    match get forest k
        Some e ->
            if fuel == 0
                ([k], False)
            else
                let (up, reached) = ancestors forest e.to (fuel - 1)
                (k :: up, reached)
        None   -> ([k], True)

# The edges from `k` up to `top`, as links `(from, to, why)`, and whether
# they reach it within `fuel`.
fn up_to forest k top fuel -> r : forest~NatMap Edge, k~Nat, top~Nat, fuel~Nat, r~(List (Nat, Nat, Why), Bool)
    decreasing fuel
    if k == top
        ([], True)
    else if fuel == 0
        ([], False)
    else
        match get forest k
            Some e ->
                let (links, reached) = up_to forest e.to top (fuel - 1)
                ((k, e.to, e.why) :: links, reached)
            None   -> ([], False)

fn first_in xs ys -> r : xs~List Nat, ys~List Nat, r~Option Nat
    match xs
        []        -> None
        x :: rest -> if list.contains ys x then Some x else first_in rest ys

fn turned links -> r : links~List (Nat, Nat, Why), r~List (Nat, Nat, Why)
    match links
        []                  -> []
        (a, b, why) :: rest -> turned rest ++ [(b, a, why)]

# The links of the path from `a` to `b` in the proof forest, in order, and
# whether it was found whole.
fn path g a b -> r : g~Egraph, a~Nat, b~Nat, r~(List (Nat, Nat, Why), Bool)
    let n = g.count + 1
    let (above_b, b_root) = ancestors g.forest b n
    let (above_a, a_root) = ancestors g.forest a n
    match first_in above_b above_a
        Some top ->
            let (from_a, a_ok) = up_to g.forest a top n
            let (from_b, b_ok) = up_to g.forest b top n
            (from_a ++ turned from_b, a_root and b_root and a_ok and b_ok)
        None     -> ([], False)

# Why `a` and `b` are equal, if they are in one class, within `work`.
export fn explain g a b work -> r : g~Egraph, a~Nat, b~Nat, work~Nat, r~Option Explanation,
                                    (r != None) == equal g a b, within r work
    explain_within g a b (g.count * g.count + 1) work

# Why each pair is equal, in one explanation (a pair explained once), if
# every pair is in one class, within `work`.
export fn explain_all g pairs work -> r : g~Egraph, pairs~List (Nat, Nat), work~Nat, r~Option Explanation,
                                          (r != None) == all_equal g pairs, within r work
    if all_equal g pairs
        Some (finished (each g pairs (g.count * g.count + 1) (State [] [] [] Whole work)) work)
    else
        None

# `explain`, with `fuel` for the explanation's own recursion (`explain`
# gives `count² + 1`): for the `check`s of running out.
export fn explain_within g a b fuel work -> r : g~Egraph, a~Nat, b~Nat, fuel~Nat, work~Nat, r~Option Explanation,
                                                (r != None) == equal g a b, within r work
    if find g a != find g b
        None
    else
        Some (finished (explained g a b fuel (State [] [] [] Whole work)) work)

fn finished s work -> r : s~State, work~Nat, s.left <= work, list.length s.steps + s.left <= work, r~Explanation,
                          r.left <= work, list.length r.steps <= work - r.left
    Explanation (dedup s.given []) s.steps s.ended s.left

fn dedup ts seen -> r : ts~List Term, seen~List Term, r~List Term
    match ts
        []        -> list.reverse seen
        t :: rest -> if list.contains seen t then dedup rest seen else dedup rest (t :: seen)

fn each g pairs fuel s -> r : g~Egraph, pairs~List (Nat, Nat), fuel~Nat, s~State, r~State, r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    match pairs
        []             -> s
        (a, b) :: rest -> each g rest fuel (explained g a b fuel s)

# The steps deriving `(= a b)`, after those of `s`: none if they already
# derive it, `Symm` if they derive `(= b a)`. A unit of work for the pair.
fn explained g a b fuel s -> r : g~Egraph, a~Nat, b~Nat, fuel~Nat, s~State, r~State, r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    decreasing fuel
    let ta = term_of g a
    let tb = term_of g b
    if not (going s)
        s
    else if a == b
        made s [Refl ta]
    else if list.contains s.done (a, b)
        charge s 1
    else if list.contains s.done (b, a)
        made (charge s 1) [Symm tb ta]
    else if fuel == 0
        cut s
    else
        let (links, whole) = path g a b
        let e = chain g ta links (fuel - 1) (charge s 1)
        derived (if whole then e else cut e) a b

# The links in order, each deriving `(= u v)`; after the first, `Trans`
# joins `(= first u)` and `(= u v)` into `(= first v)`.
fn chain g first links fuel s -> r : g~Egraph, first~Term, links~List (Nat, Nat, Why), fuel~Nat, s~State, r~State,
                                     r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    decreasing fuel
    match links
        []                  -> s
        (u, v, why) :: rest ->
            if not (going s)
                s
            else if fuel == 0
                cut s
            else
                let tu = term_of g u
                let tv = term_of g v
                let one = link g u v tu tv why (fuel - 1) s
                let joined = if tu == first then one else made one [Trans first tu tv]
                chain g first rest (fuel - 1) joined

# Steps deriving `(= tu tv)` for one link.
fn link g u v tu tv why fuel s -> r : g~Egraph, u~Nat, v~Nat, tu~Term, tv~Term, why~Why, fuel~Nat, s~State, r~State,
                                      r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    decreasing fuel
    match why
        Given atom    -> if atom == cert.eq tu tv then resting s atom else made (resting s atom) [Symm tv tu]
        Congruent _ _ ->
            if fuel == 0
                cut s
            else
                congruence g u v tu tv (fuel - 1) s

# Steps deriving `(= tu tv)` for two applications of one head: each pair
# of arguments that differ, then `Cong`.
fn congruence g u v tu tv fuel s -> r : g~Egraph, u~Nat, v~Nat, tu~Term, tv~Term, fuel~Nat, s~State, r~State,
                                        r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    decreasing fuel
    match (node g u, node g v)
        (Some nu, Some nv) ->
            match (nu.app, nv.app, tu, tv)
                (Some (h, ks), Some (_, ls), App _ xs, App _ ys) ->
                    if fuel == 0
                        cut s
                    else
                        made (arguments g ks ls (fuel - 1) s) [Cong h xs ys]
                _                                                -> cut s
        _                  -> cut s

# The steps deriving the equality of each pair of arguments that differ.
fn arguments g ks ls fuel s -> r : g~Egraph, ks~List Nat, ls~List Nat, fuel~Nat, s~State, r~State, r.left <= s.left, list.length r.steps + r.left <= list.length s.steps + s.left
    decreasing fuel
    match (ks, ls)
        (k :: kr, l :: lr) ->
            if not (going s)
                s
            else if fuel == 0
                cut s
            else if k == l
                arguments g kr lr (fuel - 1) s
            else
                arguments g kr lr (fuel - 1) (explained g k l (fuel - 1) s)
        _                  -> s
