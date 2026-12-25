module class_type_default_meets

import class_type_default_meets.lib (Positive, Small, Sorted)

# What a class asks of its type is asked of its default in the class, whether
# or not an instance takes it, and not again at an instance that does. A
# predicate about the class's functions is proved at each instance.
record Opaque
    n~Int

class Untaken s
    type Keys = List s : Ord Keys
    fn untaken x -> r : x~s, r~Keys

class Named s
    type Name = String : n~Int, n > 0
    fn name x -> r : x~s, r~Option Name

class Matched s
    type Item
    type Part = List Int : Seq Part, Seq.Elem Part == Item
    fn part x -> r : x~s, r~Part

# With the clause, the default is `Ord`; an instance needs the class's.
class Cleared s : Ord s
    type Keys = List s : Ord Keys
    fn cleared x -> r : x~s, r~Keys

instance Sorted Opaque
    fn keys x
        [x]

instance Positive Int
    fn count x
        1

instance Named Int
    fn name x
        None

instance Matched Int
    type Item = Int
    fn part x
        [x]

instance Cleared Int
    fn cleared x
        [x]

instance Cleared Opaque
    fn cleared x
        [x]

instance Small Int
    fn value s d
        d

instance Small Bool
    fn value s d
        d % 10

# A type an instance gives: at the instance.
instance Sorted Int
    type Keys = Opaque
    fn keys x
        Opaque x

instance Positive Bool
    type Count = Nat
    fn count x
        1
