module axiom_given_inside

# As `axiom_given_function`, where the values the function takes come from a
# list, or it comes in a record with one, or is given to another function.
type Pos = n~Int, n > 0

fn same x -> r : x~Pos, r~Pos
    x

fn at_first f x ys -> y : f~(a -> Pos), x~a, ys~List a, y~Pos
    match ys
        []     -> f x
        y :: _ -> f y

fn first x y -> r : x~Pos, y~Pos, r~Pos
    at_first same x [y]

# Not at `n = 0`.
lemma in_list n : n~Int
    ensures (if n > 0 then first 1 n else n) == n and n > 0

record Call a
    of~(a -> Pos)
    it~a

fn run c -> y : c~Call a, y~Pos
    c.of c.it

# Not at `n = 0`.
lemma in_record n : n~Int
    ensures (if n > 0 then run (Call same n) else n) == n and n > 0

fn at f x -> y : f~(a -> (r~Int, r > 0)), x~a, y~Int, y > 0
    f x

# Not at `n = 0`.
lemma of_a_refined_result n : n~Int
    ensures (if n > 0 then at same n else n) == n and n > 0

fn use f x -> r : f~(Pos -> Pos), x~Pos, r~Pos
    f x

fn through g f x -> y : g~((a -> Pos) -> a -> Pos), f~(a -> Pos), x~a, y~Pos
    g f x

fn used x -> r : x~Pos, r~Pos
    through use same x

# Not at `n = 0`.
lemma to_a_function n : n~Int
    ensures (if n > 0 then used n else n) == n and n > 0
