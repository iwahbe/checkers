module a

import std.list

# A lemma about a function with `do` lines at `Result e` is proved as it
# is with each line written as the `match` that `bind` unfolds to.

enum Tree
    Var i      : i~Nat
    Under xs t : xs~List Tree, t~Tree
    Bind k t   : k~Int, t~Tree

fn depth env t -> r : env~List Int, t~Tree, r~Result String Int
    match t
        Var i      ->
            if i < list.length env then Ok 0 else Err "unbound"
        Under xs u ->
            if xs == []
                Err "empty"
            else
                do
                    ns <- depths env xs
                    depth (list.reverse ns ++ env) u
        Bind k u   ->
            do
                n <- depth (k :: env) u
                Ok (n + 1)

fn depths env ts -> r : env~List Int, ts~List Tree, r~Result String (List Int)
    match ts
        []        -> Ok []
        t :: rest ->
            do
                n <- depth env t
                ns <- depths env rest
                Ok (n :: ns)

fn scoped n t -> r : n~Nat, t~Tree, r~Bool
    match t
        Var i      -> i < n
        Under xs u -> all_scoped n xs and scoped (list.length xs + n) u
        Bind _ u   -> scoped (n + 1) u

fn all_scoped n ts -> r : n~Nat, ts~List Tree, r~Bool
    match ts
        []        -> True
        t :: rest -> scoped n t and all_scoped n rest

lemma depths_length env ts ns : env~List Int, ts~List Tree, ns~List Int, depths env ts == Ok ns
    ensures list.length ns == list.length ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                match depths env rest
                    Ok more -> have depths_length env rest more
                    Err _   -> auto

lemma depth_scoped env t s : env~List Int, t~Tree, s~Int, depth env t == Ok s
    ensures scoped (list.length env) t
    proof
        match t
            Var _      -> auto
            Under xs u ->
                match depths env xs
                    Ok ns ->
                        have depths_scoped env xs ns
                        have depths_length env xs ns
                        have list.length_reverse ns
                        have list.length_append (list.reverse ns) env
                        have depth_scoped (list.reverse ns ++ env) u s
                    Err _ -> auto
            Bind k u   ->
                match depth (k :: env) u
                    Ok n  -> have depth_scoped (k :: env) u n
                    Err _ -> auto

lemma depths_scoped env ts ns : env~List Int, ts~List Tree, ns~List Int, depths env ts == Ok ns
    ensures all_scoped (list.length env) ts
    proof
        match ts
            []        -> auto
            t :: rest ->
                match (depth env t, depths env rest)
                    (Ok n, Ok more) ->
                        have depth_scoped env t n
                        have depths_scoped env rest more
                    _               -> auto
