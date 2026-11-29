module positivity_group

# `A` holds `B`, which holds `A` to the left of an `->`.
enum A
    MkA b : b~B

enum B
    MkB f : f~(A -> Nat)

# Around three types, to the left of two `->`s.
enum C
    MkC d : d~D

enum D
    MkD e : e~E

enum E
    MkE f : f~((C -> Nat) -> Nat)

# Types that hold each other only positively are accepted.
enum Tree
    Node kids : kids~Forest

enum Forest
    Nil
    Cons t rest : t~Tree, rest~Forest

# A type to the left of an `->` that isn't of the group is fine.
enum Holder
    Stop
    Hold f k : f~(Fine -> Nat), k~Holder

enum Fine
    Fine
