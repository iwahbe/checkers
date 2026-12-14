module class_type_domain_refined

# A class's type at a known instance is the instance's, refinement and
# all: `Holder.Item Digits` is `Digit`, so each item is below 10.

import std.collection.list

type Digit = n~Nat, n < 10

class Holder h
    type Item
    fn items x -> r : x~h, r~List Item

record Digits
    ds~List Digit

instance Holder Digits
    type Item = Digit
    fn items x
        x.ds

fn small n -> r : n~Nat, n < 10, r~Nat
    n

fn smalls d -> r : d~Digits, r~List Nat
    list.map small (Holder.items d)

# Not every item is below 5: the message shows the item's type.
fn tiny n -> r : n~Nat, n < 5, r~Nat
    n

fn tinies d -> r : d~Digits, r~List Nat
    list.map tiny (Holder.items d)
