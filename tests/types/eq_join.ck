# `==` and `!=` compare at the join of their two sides' types, so the
# order of the sides never matters: two functions are compared on the
# smaller domain, inside a list or a tuple too.
module eq_join

fn ident x -> r : x~Nat, r~Int
    x

fn clamp_int x -> r : x~Int, r~Int
    if x > 0 then x else 0

lemma nat_first u : u~Unit
    ensures ident == clamp_int

lemma int_first u : u~Unit
    ensures clamp_int == ident

lemma ne_nat_first u : u~Unit
    ensures ident != clamp_int

lemma ne_int_first u : u~Unit
    ensures clamp_int != ident

fn ints u -> r : u~Unit, r~List (Int -> Int)
    [clamp_int]

fn nats u -> r : u~Unit, r~List (Nat -> Int)
    [ident]

lemma list_int_first u : u~Unit
    ensures ints () == nats ()

lemma tuple_int_first u : u~Unit
    ensures (clamp_int, 1) == (ident, 1)

# Both sides `Int -> Int`: compared at every `Int`.
lemma same_type u : u~Unit
    ensures clamp_int != (\x -> x)

# In compiled code too: each side is a value of the join, so neither
# side's type is imposed on the other.
type Pos = n~Int, n > 0

fn nat_int n i -> r : n~Nat, i~Int, r~Bool
    n == i and i == n

fn nat_first_list ns is -> r : ns~List Nat, is~List Int, r~Bool
    ns == is

fn pos_first_list ps ns -> r : ps~List Pos, ns~List Nat, r~Bool
    ps != ns
