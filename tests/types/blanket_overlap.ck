module blanket_overlap

# A blanket instance overlaps every other instance of its class, declared
# before it or after it.

class Show a
    fn show x -> s : x~a, s~String

class Named a
    fn name x -> s : x~a, s~String

record Plain
    n~Int

instance Show Plain
    fn show p
        "plain"

instance Show a : Named a
    fn show x
        name x

class Size a
    fn size_of x -> n : x~a, n~Nat

instance Size a
    fn size_of x
        0

instance Size Plain
    fn size_of p
        1
