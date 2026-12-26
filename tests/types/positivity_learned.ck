module positivity_learned

enum Is a b
    Refl : a == b

# A `match` on a field says what type `t` is: `Fun` that it takes a `Dyn`.
enum Rep t : t~Type
    Fun : t == (Dyn -> Nat)

enum Dyn
    MkDyn rep x : rep~Rep t, x~t                            # error E0354

# The equation is of another type, which mentions no type declared here.
enum ByIs
    MkByIs e f : e~Is t ByIs, f~(t -> Nat)                  # error E0354

# Through more types, held any number deep.
enum Chain a c
    Link x y : x~List (Is a b), y~(Unit -> Is b c)

enum ByChain
    MkByChain e f : e~Option (Chain t ByChain), f~(t -> Nat)  # error E0354

# A parameter used to the left of an `->` by another name.
enum Takes a
    MkTakes e f : e~Is t a, f~(t -> Nat)

enum ByTakes
    MkByTakes x : x~Takes ByTakes                           # error E0354

# What holds the field and the witness together is where the error is.
enum RepA t : t~Type
    FunA : t == (A -> Nat)

record Both t
    rep~RepA t
    x~t                                                     # error E0354

enum A
    MkA b : b~Both t

# A witness made of others: `t` may be `B -> B`.
enum RepB t : t~Type
    IsB       : t == B
    IsFun a b : a~RepB u, b~RepB v, t == (u -> v)

enum B
    MkB rep x : rep~RepB t, x~t                             # error E0354

# An equation's sides are seen with their definitions unfolded.
type TakesC = f~(C -> Nat)

enum C
    MkC t x : t~Type, x~t, t == TakesC                      # error E0354

# What is said of a type that isn't a parameter or a field can't be
# followed to where it is used: one read from a value,
record Any
    t~Type
    f~(t -> Nat)

enum ByField
    MkByField s : s~Any, s.t == ByField                     # error E0354

# one that a function type is given,
enum ByFn
    MkByFn f : f~(t~Type -> (t -> Nat), t == ByFn)          # error E0354

enum RepD t : t~Type
    IsD : t == D

enum D
    MkD f : f~(t~Type -> Rep2 t -> t -> Nat)                # error E0354

type Rep2 t = r~RepD t

# or a type constructor's argument.
enum RepE t : t~Type
    FunE : t == (E -> Nat)

enum Some r : r~(Type -> Type)
    MkSome rep x : rep~r t, x~t

enum E
    MkE s : s~Some RepE                                     # error E0354

# or a type constructor applied.
enum Applied
    MkApplied f a x : f~(Type -> Type), a~Type, x~(f a -> Nat), f a == Applied  # error E0354

# A parameter that such an equation relates to another type has no mark.
export abstract record Marked +a : a~Type                   # error E0359
    f~(t~Type -> (t -> Nat), t == a)
