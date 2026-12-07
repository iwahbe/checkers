module counterexample_two_locals

# A counterexample names two locals of one name as the facts above it do:
# `walk`'s `xs`, hidden by `split_at`'s, is `xs1`.

fn count xs -> n : Seq s, xs~s, n~Nat
    match xs
        []        -> 0
        _ :: rest -> 1 + count rest

fn walk xs -> n : xs~(ys~List Int, ys != []), n~Nat
    count xs
