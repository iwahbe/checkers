module type_condition_built

import std.collection.list

record Tag n : n~Int
    x~Int

record V n : n~Nat
    tag~Tag n

enum E n : n~Int, n > 0
    None1
    One tag : tag~Tag n

record Several n : n~Nat
    none~Option (V n)
    tag~Tag n

fn by_argument t -> r : t~Tag (-1), r~Int
    let v = V t
    v.tag.x

fn by_enum t -> r : t~Tag 0, r~Int
    match One t
        One u -> u.x
        None1 -> 0

fn by_local n t -> r : n~Int, t~Tag n, r~Int
    (V t).tag.x

fn as_a_value ts -> r : ts~List (Tag (-1)), r~Int
    len (list.map V ts)

fn by_type_written u -> r : u~Unit, r~Int
    match the (E 0) None1
        One t -> t.x
        None1 -> 0

fn after_another t -> r : t~Tag (-1), r~Int
    (Several None t).tag.x

fn known n t -> r : n~Int, t~Tag n, n >= 0, r~Int
    (V t).tag.x

fn by_type n t -> r : n~Nat, t~Tag n, r~V n
    V t

lemma positive v : v~V n
    ensures n >= 0

lemma absurd t : t~Tag (-1)
    ensures False
    proof
        have positive (V t)
        auto
