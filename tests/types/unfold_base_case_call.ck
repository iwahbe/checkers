module unfold_base_case_call

fn start xs -> r : xs~List a, r~List a
    xs

fn walk xs -> r : Seq s, xs~s, r~List (Seq.Elem s)
    match xs
        []        -> start []
        x :: rest -> x :: walk rest

lemma walk_def xs : Seq s, xs~s
    ensures walk xs == match xs
        []        -> start []
        x :: rest -> x :: walk rest
