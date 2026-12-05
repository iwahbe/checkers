# `==` compares functions taking functions at the functions of their
# parameter's type: `probe` and `zero` differ only at a function giving a
# negative number, which isn't an `Int -> Nat`. So too where the
# parameter's type mentions a value, and for a function inside a tuple.
module fun_eq_fun_domain

fn probe k -> r : k~(Int -> Nat), r~Int
    if k 0 >= 0 then 0 else 1

fn zero k -> r : k~(Int -> Nat), r~Int
    0

lemma agree
    ensures probe == zero

lemma differ
    ensures probe != zero

fn probe_above n k -> r : n~Int, k~(Int -> r~Int, r > n), r~Int
    if k 0 > n then 0 else 1

fn zero_above n k -> r : n~Int, k~(Int -> r~Int, r > n), r~Int
    0

lemma agree_above n : n~Int
    ensures probe_above n == zero_above n

lemma differ_above n : n~Int
    ensures probe_above n != zero_above n

fn probe_pair p -> r : p~(Int -> Nat, Int), r~Int
    let (k, _) = p
    if k 0 >= 0 then 0 else 1

fn zero_pair p -> r : p~(Int -> Nat, Int), r~Int
    0

lemma agree_pair
    ensures probe_pair == zero_pair

lemma differ_pair
    ensures probe_pair != zero_pair
