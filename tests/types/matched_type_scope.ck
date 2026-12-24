# A value a `match` names is matched again in a callee's precondition,
# where the variables of its type (`high`) aren't the callee's (`low`).
module matched_type_scope

type Any o = u~Int, match o
    Some v -> v > -1 or v < 1
    None   -> True

fn callee low o u -> r : low~Int, o~Option Int, u~Any o, r~Int, r >= u
    u

lemma below_low high p : high~Int, p~Option (Option (n~Int, n < high))
    ensures match p
        Some o -> callee -9 o 5 > 5 or o != Some 0
        None   -> True

lemma below_high high p : high~Int, p~Option (Option (n~Int, n < high))
    ensures match p
        Some o -> callee -9 o 5 >= 5 and o != Some high
        None   -> True
