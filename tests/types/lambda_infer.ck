module lambda_infer

# A lambda whose type is inferred (not checked against a function type)
# may take its parameters apart with a pattern, and its result type may be
# settled where it is applied.

fn sum p -> r : p~(Int, Int), r~Int
    (\(a, b) -> a + b) p

fn first p -> r : p~(Int, Int), r~Int
    let pick = \(a, _) -> a
    pick p

fn one x -> r : x~Int, r~Int
    let g = \q -> 1
    g x

lemma lambda_pair_applied
    ensures (\(a, b) -> a + b) (1, 2) == 3
lemma sum_pattern_lambda
    ensures sum (2, 3) == 5
lemma first_let_lambda
    ensures first (4, 5) == 4
lemma one_ignores_param
    ensures one 9 == 1

fn later x -> r : x~Int, r~Int
    let g = \z ->
        let w = z + 1
        w * 2
    let x = x + 1
    g x

lemma later_block_lambda
    ensures later 1 == 6
