module post_param_hidden

# A local hides the parameter a postcondition names: the postcondition is
# shown naming it as the rest of the diagnostic does, `y1`.
fn pick y xs -> r : y~Nat, xs~List Nat, r~Nat, r > y
    match xs
        []        -> y + 1
        y :: rest -> y
