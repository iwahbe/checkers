module class_known_arg

# A class's function called with a known argument is specialized on it like
# any function (SPEC §8.9): no instance has to do anything for it, and every
# instance checks.

class Scale a
    fn scale n x -> y : n~Nat, x~a, y~a

instance Scale Int
    fn scale n x -> y
        x * n

instance Scale String
    fn scale n x -> y
        if n == 0 then "" else x ++ scale (n - 1) x

fn tripled x -> y : x~Int, y~Int
    scale 3 x

fn echoed s -> t : s~String, t~String
    scale 2 s
