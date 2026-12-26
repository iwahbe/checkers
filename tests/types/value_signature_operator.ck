module value_signature_operator

# What runs a class's function without naming it, called or used as a value,
# brings in what its instance's signature uses: an operator, a section, a
# sequence pattern, a line of a `do` block.
record Num
    v~Int

fn apply f n -> r : f~(Num -> Num), n~Int, r~Num
    f (Num n)

fn by_add n -> r : n~Int, r~Int
    (Num n + Num 0).v

fn by_section n -> r : n~Int, r~Int
    (apply (+ Num 0) n).v

fn by_later n -> r : n~Int, r~Int
    let f = \x -> x + x
    let y = f (Num n)
    0

instance Add Num
    fn add x y -> r : x~Num, y~Num, r~Num,
                      by_add x.v == by_add x.v,
                      by_section x.v == by_section x.v,
                      by_later x.v == by_later x.v
        x

fn by_neg n -> r : n~Int, r~Int
    (-(Num n)).v

instance Neg Num
    fn neg x -> r : x~Num, r~Num, by_neg x.v == by_neg x.v
        x

fn by_le n -> r : n~Int, r~Int
    if Num n <= Num 0 then 0 else 1

instance Ord Num
    fn le x y -> r : x~Num, y~Num, r~Bool, r == (x.v <= y.v), by_le x.v == by_le x.v
        x.v <= y.v
    lemma trans x y z
    lemma total x y
    lemma antisym x y

record Two
    v~Int

fn by_pattern n -> r : n~Int, r~Int
    match Two n
        []     -> 0
        x :: _ -> x

instance Seq Two
    type Elem = Int
    fn uncons xs -> r : xs~Two, r~Option (Int, Two), r == None, by_pattern xs.v == by_pattern xs.v
        None

enum Opt a
    Non
    Som x : x~a

instance Functor Opt
    fn fmap g mx
        match mx
            Non   -> Non
            Som x -> Som (g x)

instance Applicative Opt
    fn pure x
        Som x
    fn map2 g ma mb
        match ma
            Non   -> Non
            Som x ->
                match mb
                    Non   -> Non
                    Som y -> Som (g x y)

fn by_line n -> r : n~Int, r~Opt Int
    do
        x <- Som n
        Som x

instance Monad Opt
    fn bind mx k -> r : mx~Opt a, k~(a -> Opt b), r~Opt b, by_line 0 == by_line 0
        match mx
            Non   -> Non
            Som x -> k x
