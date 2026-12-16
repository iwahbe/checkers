# A `match` whose type is inferred (a `let` without a type), where an arm
# gives it an unknown made inside a nested pattern: `None`'s type parameter
# can't depend on the arm's names, so it is solved outside the `match`
# (pruning). It was E0201 "expected `_`, found `Option ?a`".
module match_unknown

fn first r -> o : r~Result String (List Int), o~Option Int
    let x = match r
        Ok (l :: _) -> Some l
        _           -> None
    x

fn nested r -> o : r~Result String (List (List Int)), o~Option Int
    let x = match r
        Ok (l :: _) ->
            match l
                t :: _ -> Some t
                []     -> None
        _           -> None
    x

lemma first_ok_some
    ensures first (Ok [3, 4]) == Some 3
lemma first_ok_none
    ensures first (Ok []) == None
lemma nested_ok_none
    ensures nested (Ok [[], [5]]) == None
lemma nested_ok_some
    ensures nested (Ok [[5]]) == Some 5
lemma nested_err_none
    ensures nested (Err "no") == None
