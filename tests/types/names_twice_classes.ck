module names_twice_classes

# A class's parameter, or a member of a class or an instance, given twice.

class Param a a
    fn param x -> r : x~a, r~Int

instance Param Int
    fn param x
        x

fn by_param n -> r : n~Int, r~Int
    param n

class Member a
    type T
    type T
    fn give x -> r : x~a, r~T
    lemma give x : x~a
        ensures True

instance Member Int
    type T = Int
    fn give x
        x

class Header a
    fn params x x -> r : x~a, x~Int, r~Int
    fn result x -> x : x~a
    lemma stated x x : x~a
        ensures x == x

fn by_header n -> r : n~Int, r~Int
    params n

class Whole a
    type Out
    fn whole x y -> r : x~a, y~Int, r~Out
    lemma same x y : x~a, y~Int
        ensures whole x y == whole x y

instance Whole Int
    type Out = Int
    type Out = String
    fn whole x y
        "a"
    fn whole x y
        x + y
    lemma same x y
        proof
            auto
    lemma same x y
        proof
            auto

# The parameters an instance's function takes from the class.
instance Whole String
    type Out = String
    fn whole x x
        x ++ "a"
    lemma same x x
        proof
            auto
