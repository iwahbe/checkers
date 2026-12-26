module class_type_positivity

# What an instance gives for a class's type is part of what a type that holds
# it holds: none may occur to the left of an `->` in itself, however the
# class's type is reached.

class Carrier t
    type C

record W t : Carrier t
    c~Carrier.C t

record Within t : Carrier t
    w~W t

record Takes a
    f~(a -> Int)

# Through a class's clause.
enum ByClause
    MkByClause w : w~W Unit

instance Carrier Unit
    type C = ByClause -> Int

# By its name, the instance given first.
instance Carrier Bool
    type C = Takes ByName

enum ByName
    MkByName c : c~Carrier.C Bool

# The `->` in the type, not in what the instance gives.
enum InType
    MkInType f : f~(Carrier.C String -> Int)

instance Carrier String
    type C = List InType

# With no other recursive type.
enum K
    K

instance Carrier K
    type C = Within K -> Int

# At the type itself.
enum Tree
    Leaf
    Node kids : kids~List (Carrier.C Tree)

instance Carrier Tree
    type C = Tree -> Int

# Between two instances.
enum K1
    K1

enum K2
    K2

instance Carrier K1
    type C = List (W K2)

instance Carrier K2
    type C = W K1 -> Int

# At the instance's own parameter.
instance Carrier (List a)
    type C = a -> Int

enum AtParam
    MkAtParam w : w~W (List AtParam)

# Learned in a `match` arm.
enum Rep t : t~Type
    IsC : t == Carrier.C K3

enum K3
    K3

instance Carrier K3
    type C = Dyn -> Int

enum Dyn
    MkDyn rep x : rep~Rep t, x~t

# A class with a clause of its own: the clause's type.
class Sub t : Carrier t
    fn sub x -> r : x~t, r~Int

record H t : Sub t
    c~Carrier.C t

enum K4
    K4

enum BySuper
    MkBySuper h : h~H K4

instance Carrier K4
    type C = BySuper -> Int

instance Sub K4
    fn sub _
        0

# The class's default.
class Taken t
    type C = Self t -> Int

record Self t : Taken t
    c~Taken.C t

enum K5
    K5

instance Taken K5
