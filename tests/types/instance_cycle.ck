module instance_cycle

# A signature that compares `Digit`s needs `Ord Digit`, and `Digit` needs
# that signature: a cycle, though the instance is another module's class's.

record Digit
    n~Int, small n

instance Ord Digit
    fn le x y
        True

fn small n d -> r : n~Int, d~Digit, r~Bool, d <= d
    n < 10

# A type needs a constant's value, computed by a function whose body
# compares the type's values.

record Level
    v~Int, v < LIMIT

instance Ord Level
    fn le x y
        True

fn limit x -> r : x~Level, r~Int
    if x <= x then 10 else 0

let LIMIT = limit (Level 0)
