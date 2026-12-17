module measure_param_hidden

# A local hides the parameter the measure names: the measure is shown
# naming it as the rest of the diagnostic does, `y1`.
fn walk y xs -> r : y~Nat, xs~List Nat, r~Nat
    decreasing y
    match xs
        []        -> 0
        y :: rest -> walk y rest
