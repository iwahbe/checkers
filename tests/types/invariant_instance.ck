module invariant_instance

# A type's invariant calls a function of the module, and the type has an
# instance of another module's class: the function's signature can't need
# that instance, so this is no cycle.

fn small n -> r : n~Int, r~Bool
    n < 10

record Digit
    n~Int, small n

instance Ord Digit
    fn le x y
        x.n <= y.n
