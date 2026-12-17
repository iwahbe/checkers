# An exported class's types are part of its interface: their class
# clauses, base types, conditions and defaults name only exported
# declarations (E0374).
module exposed_class_types

class Weigh a
    fn weight x -> n : x~a, n~Nat

record Wide
    n~Int

fn small x -> r : x~Int, r~Bool
    x < 256

export class Store s
    type Key : Weigh Key
    type Unit : u~Wide
    type Code : c~Int, small c
    type Item = Wide
    fn key x -> k : x~s, k~Key
