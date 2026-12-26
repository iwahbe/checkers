module kind_marks

# `f~(+Type -> Type)`: `f` only holds values of its argument, so a
# recursive type may be one.
enum Free f a : f~(+Type -> Type), a~Type
    Done x    : x~a
    More rest : rest~f (Free f a)

# `-`: it only takes them.
record Asks f a : f~(-Type -> Type), a~Type
    at~f a

record Takes a
    run~(a -> Nat)

record Pair2 a b
    left~a
    right~b

fn held x -> r : x~Free Option Nat, r~Free Option Int
    x

fn partly x -> r : x~Free (Pair2 Int) Nat, r~Free (\y -> Pair2 Int y) Int
    x

fn asks x -> r : x~Asks Takes Int, r~Asks Takes Nat
    x

# At a parameter: what its kind says.
fn widen f x -> r : f~ghost (+Type -> Type), x~f Nat, r~f Int
    x

fn narrow f x -> r : f~ghost (-Type -> Type), x~f Int, r~f Nat
    x

fn deep f x -> r : f~ghost (+Type -> Type), x~f (List (f Nat)), r~f (List (f Int))
    x

# A class clause says it: `Functor`'s parameter is `+`.
fn by_clause xs -> r : Functor f, xs~f Nat, r~f Int
    xs

fn by_monad xs -> r : Monad m, xs~m Nat, r~m Int
    xs

# So does a type it is given to.
fn by_type x y -> r : x~Free f Int, y~f Nat, r~f Int
    y

# A marked one may be given where no mark is asked.
record Any f a : f~(Type -> Type), a~Type
    of~f a

fn unmarked f x -> r : f~ghost (+Type -> Type), x~f Int, r~Any f Int
    Any x

# Through an alias, whose parameter's kind is worked out.
type Steps f = x~Free f Int

fn alias x -> r : x~Steps Option, r~Free Option Int
    x

# A type constructor of a type constructor.
record Fix g : g~(+(Type -> Type) -> Type)
    of~g List

record AtInt h : h~(Type -> Type)
    of~h Int

fn higher x -> r : x~Fix AtInt, r~List Int
    x.of.of

# A recursive type constructor, given itself.
enum Mu g a : g~(+(+Type -> Type) -> +Type -> Type), a~Type
    Roll x : x~g (Mu g) a

record Twice h a : h~(+Type -> Type), a~Type
    of~h (h a)

fn rolled x -> r : x~Mu Twice Nat, r~Mu Twice Int
    x

# Folding one at a type constructor that is known.
fn depth t -> n : t~Free List a, n~Nat
    match t
        Done _  -> 0
        More ts -> 1 + deepest ts

fn deepest ts -> n : ts~List (Free List a), n~Nat
    match ts
        []        -> 0
        t :: rest -> depth t + deepest rest
