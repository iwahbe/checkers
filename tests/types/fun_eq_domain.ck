# `==` compares functions at its operands' type: where they agree at every
# value of its parameter's type, inside a tuple, a datatype or a record too.
module fun_eq_domain

fn ident x -> r : x~Nat, r~Int
    x

fn id_int x -> r : x~Int, r~Int
    x

fn clamp x -> r : x~Nat, r~Int
    if x > 0 then x else 0

lemma as_nat u : u~Unit
    ensures ident == id_int

lemma as_nat_ne u : u~Unit
    ensures ident != id_int

lemma at_int u : u~Unit
    ensures id_int != (\x -> if x >= 0 then x else 0)

lemma in_option u : u~Unit
    ensures Some ident == Some clamp

lemma in_tuple u : u~Unit
    ensures (1, ident) == (1, clamp)

fn ints u -> r : u~Unit, r~List (Int -> Int)
    Cons (\x -> x) Nil

fn nats u -> r : u~Unit, r~List (Nat -> Int)
    Cons (\x -> if x >= 0 then x else 5) Nil

lemma in_list u : u~Unit
    ensures nats () == ints ()

lemma in_list_ne u : u~Unit
    ensures nats () != ints ()

record Handler
    name~String
    run~Nat -> Int

lemma in_record u : u~Unit
    ensures Handler "a" ident == Handler "a" clamp

lemma in_record_ne h : h~Handler
    ensures h != Handler h.name h.run

lemma in_array u : u~Unit
    ensures [ident] == [clamp]

lemma in_array_ne u : u~Unit
    ensures [ident] != [clamp]
