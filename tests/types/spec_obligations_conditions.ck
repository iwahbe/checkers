module spec_obligations_conditions

# A precondition's or postcondition's `Nat` subtraction, division and
# indexing owe what they owe in a body.
fn pre_sub n -> r : n~Nat, n - 1 >= 0, r~Nat
    n

fn pre_div n d -> r : n~Nat, d~Nat, n / d >= 0, r~Nat
    n

fn pre_index xs i -> r : xs~Array Nat, i~Nat, xs[i] >= 0, r~Nat
    i

fn post_sub n -> r : n~Nat, r~Nat, r - 1 + 1 == r
    n

fn post_div n d -> r : n~Nat, d~Nat, r~Nat, r / d * 0 == 0
    n

# Each condition may rely on those written before it, and a postcondition
# on the preconditions.
fn pre_sub_after n -> r : n~Nat, n >= 1, n - 1 >= 0, r~Nat
    n

fn pre_index_after xs i -> r : xs~Array Nat, i~Nat, i < len xs, xs[i] >= 0, r~Nat
    i

fn post_sub_after n -> r : n~Nat, n >= 1, r~Nat, r == n - 1
    n - 1

fn post_div_after n d -> r : n~Nat, d~Nat, d > 0, r~Nat, r == n / d
    n / d
