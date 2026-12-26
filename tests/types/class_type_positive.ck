module class_type_positive

# A recursive type may hold itself through what an instance gives, while it is
# to the left of no `->`.

class Carrier t
    type C

record W t : Carrier t
    c~Carrier.C t

enum K
    K

instance Carrier K
    type C = List Tree

enum Tree
    Leaf
    Node w : w~W K

fn size t -> n : t~Tree, n~Int
    match t
        Leaf   -> 1
        Node w -> len w.c

# At the type itself.
enum Doc
    Text
    Styled how : how~List (Carrier.C Doc)

instance Carrier Doc
    type C = Option Doc

# At the instance's parameter.
instance Carrier (Option a)
    type C = List a

enum Many
    Empty
    More w : w~W (Option Many)

# The standard library's: a sequence's first element and its rest.
record View s : Seq s
    first~Option (Seq.Elem s)
    rest~s

enum Rose
    Rose kids : kids~View (List Rose)

# A function that takes none of the type.
instance Carrier Bool
    type C = Int -> Fun

enum Fun
    Const
    MkFun w : w~W Bool

# An instance that needs itself at a deeper type.
instance Carrier (List a) : Carrier a
    type C = Option (W (List (List a)))

enum Deep
    End
    Deeper w : w~W (List K)
