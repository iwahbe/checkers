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
# in turn.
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

enum NatMap v : v~Type
    Empty
    Branch here zero one : here~Option v, zero~NatMap v, one~NatMap v

fn get m k -> r : m~NatMap v, k~Nat, r~Option v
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

fn put m k x -> r : m~NatMap v, k~Nat, x~v, r~NatMap v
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
    # Applications by `hash` of their head and their arguments' classes:
    # to find congruent ones. Entries go stale as classes merge; a lookup
    # compares the signature again.
    sigs~NatMap (List Nat)
    forest~NatMap Edge
    # False if some operation ran out of fuel: then classes may be missing
    # merges (never wrong ones).
    complete~Bool

export fn empty -> g : g~Egraph
    Egraph 0 Empty Empty [] Empty Empty Empty Empty Empty True

fn with_leaves g x -> r : g~Egraph, x~List Nat, r~Egraph
    Egraph g.count g.nodes g.apps x g.root g.members g.uses g.sigs g.forest g.complete

fn with_apps g x -> r : g~Egraph, x~NatMap (List Nat), r~Egraph
    Egraph g.count g.nodes x g.leaves g.root g.members g.uses g.sigs g.forest g.complete

fn with_uses g x -> r : g~Egraph, x~NatMap (List Nat), r~Egraph
    Egraph g.count g.nodes g.apps g.leaves g.root g.members x g.sigs g.forest g.complete

fn with_sigs g x -> r : g~Egraph, x~NatMap (List Nat), r~Egraph
    Egraph g.count g.nodes g.apps g.leaves g.root g.members g.uses x g.forest g.complete

fn incomplete g -> r : g~Egraph, r~Egraph
    Egraph g.count g.nodes g.apps g.leaves g.root g.members g.uses g.sigs g.forest False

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
    Egraph (k + 1) (put g.nodes k n) g.apps g.leaves (put g.root k k) (put g.members k [k]) g.uses g.sigs g.forest g.complete

fn new_app g t h ks -> r : g~Egraph, t~Term, h~Head, ks~List Nat, r~(Egraph, Nat)
    let k = g.count
    let g1 = with_node g k (Node t (Some (h, ks)))
    let g2 = with_uses (with_apps g1 (put g1.apps (hash h ks) (k :: get_or g1.apps (hash h ks) []))) (add_uses g1.uses (classes g1 ks) k)
    (settle g2 [k] (g2.count + 1), k)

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
export fn merge g a b why -> r : g~Egraph, a~Nat, b~Nat, why~Why, r~Egraph
    close g [(a, b, why)] (g.count * g.count + 1)

# A merge still to do: two terms and why they are equal.
fn close g todo fuel -> r : g~Egraph, todo~List (Nat, Nat, Why), fuel~Nat, r~Egraph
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
fn settle g ks fuel -> r : g~Egraph, ks~List Nat, fuel~Nat, r~Egraph
    let (g1, todo) = enter g ks
    close g1 todo fuel

fn enter g ks -> r : g~Egraph, ks~List Nat, r~(Egraph, List (Nat, Nat, Why))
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
fn union g a b why -> r : g~Egraph, a~Nat, b~Nat, why~Why, r~(Egraph, List (Nat, Nat, Why))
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
                                     r~(Egraph, List (Nat, Nat, Why))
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
    let g1 = Egraph g.count g.nodes g.apps g.leaves root members uses g.sigs forest (g.complete and rerooted)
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

# Why two terms are equal: the equalities given it rests on (`given`, as
# they were given), and steps whose clauses, in order, derive the equality
# by unit propagation from those. `complete` is false if explaining ran
# out of fuel or the proof forest had no path: then the steps may stop
# short of the equality, and `cert.checks` refuses what is built on them.
export record Explanation
    given~List Term
    steps~List Step
    complete~Bool

# What was gathered so far, cut short.
fn short given steps -> r : given~List Term, steps~List Step, r~Explanation
    Explanation given steps False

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

# Why `a` and `b` are equal, if they are in one class.
export fn explain g a b -> r : g~Egraph, a~Nat, b~Nat, r~Option Explanation, (r != None) == equal g a b
    explain_within g a b (g.count * g.count + 1)

# `explain`, with `fuel` for the explanation's own recursion (`explain`
# gives `count² + 1`): for the `check`s of running out.
export fn explain_within g a b fuel -> r : g~Egraph, a~Nat, b~Nat, fuel~Nat, r~Option Explanation,
                                           (r != None) == equal g a b
    if find g a != find g b
        None
    else
        let e = explained g a b fuel
        Some (Explanation (dedup e.given []) e.steps e.complete)

fn dedup ts seen -> r : ts~List Term, seen~List Term, r~List Term
    match ts
        []        -> list.reverse seen
        t :: rest -> if list.contains seen t then dedup rest seen else dedup rest (t :: seen)

fn explained g a b fuel -> r : g~Egraph, a~Nat, b~Nat, fuel~Nat, r~Explanation
    decreasing fuel
    let ta = term_of g a
    if a == b
        Explanation [] [Refl ta] True
    else if fuel == 0
        short [] []
    else
        let (links, whole) = path g a b
        let e = chain g ta links [] [] True (fuel - 1)
        Explanation e.given e.steps (e.complete and whole)

# The links in order, each deriving `(= u v)`; after the first, `Trans`
# joins `(= first u)` and `(= u v)` into `(= first v)`.
fn chain g first links given steps ok fuel -> r : g~Egraph, first~Term, links~List (Nat, Nat, Why), given~List Term,
                                                  steps~List Step, ok~Bool, fuel~Nat, r~Explanation
    decreasing fuel
    match links
        []                  -> Explanation given steps ok
        (u, v, why) :: rest ->
            if fuel == 0
                short given steps
            else
                let tu = term_of g u
                let tv = term_of g v
                let one = link g u v tu tv why (fuel - 1)
                let joined = if tu == first then [] else [Trans first tu tv]
                chain g first rest (given ++ one.given) (steps ++ one.steps ++ joined) (ok and one.complete) (fuel - 1)

# Steps deriving `(= tu tv)` for one link.
fn link g u v tu tv why fuel -> r : g~Egraph, u~Nat, v~Nat, tu~Term, tv~Term, why~Why, fuel~Nat, r~Explanation
    decreasing fuel
    match why
        Given atom    -> if atom == cert.eq tu tv then Explanation [atom] [] True else Explanation [atom] [Symm tv tu] True
        Congruent _ _ ->
            if fuel == 0
                short [] []
            else
                congruence g u v tu tv (fuel - 1)

# Steps deriving `(= tu tv)` for two applications of one head: each pair
# of arguments that differ, then `Cong`.
fn congruence g u v tu tv fuel -> r : g~Egraph, u~Nat, v~Nat, tu~Term, tv~Term, fuel~Nat, r~Explanation
    decreasing fuel
    match (node g u, node g v)
        (Some nu, Some nv) ->
            match (nu.app, nv.app, tu, tv)
                (Some (h, ks), Some (_, ls), App _ xs, App _ ys) ->
                    if fuel == 0
                        short [] []
                    else
                        let args = arguments g ks ls [] [] True (fuel - 1)
                        Explanation args.given (args.steps ++ [Cong h xs ys]) args.complete
                _                                                -> short [] []
        _                  -> short [] []

# The steps deriving the equality of each pair of arguments that differ.
fn arguments g ks ls given steps ok fuel -> r : g~Egraph, ks~List Nat, ls~List Nat, given~List Term, steps~List Step,
                                                ok~Bool, fuel~Nat, r~Explanation
    decreasing fuel
    match (ks, ls)
        (k :: kr, l :: lr) ->
            if fuel == 0
                short given steps
            else if k == l
                arguments g kr lr given steps ok (fuel - 1)
            else
                let e = explained g k l (fuel - 1)
                arguments g kr lr (given ++ e.given) (steps ++ e.steps) (ok and e.complete) (fuel - 1)
        _                  -> Explanation given steps ok
