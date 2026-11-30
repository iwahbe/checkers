module positivity_alias

# Strict positivity sees through definitions that stand for types: an
# alias, an alias with parameters, a function that computes a type.

type Takes = f~(ByAlias -> Nat)

enum ByAlias
    WrapAlias f : f~Takes                                   # error E0354

type Arg a = f~(a -> Nat)

enum ByParams
    WrapParams f : f~Arg ByParams                           # error E0354

# An alias of an alias.
type Again a = f~Arg a

enum Chained
    WrapChained f : f~Again Chained                         # error E0354

# Through a type of the group.
enum A
    MkA b : b~B

type TakesA = f~(A -> Nat)

enum B
    MkB f : f~TakesA                                        # error E0354

# A parameter's polarity is worked out through aliases too, so `Hide` is
# not positive in `v`.
record Hide v
    f~Arg v

enum Through
    WrapThrough x : x~Hide Through                          # error E0354

# Marks are checked the same way.
export abstract record Plus +v : v~Type
    f~Arg v                                                 # error E0359

# Fine: an alias, or a function, that gives a type holding its argument
# only positively.
type Kids a = xs~List a

enum ByKids
    LeafKids
    NodeKids kids : kids~Kids ByKids

fn forest a -> t : a~Type, t~Type
    List a

enum ByForest
    LeafForest
    NodeForest kids : kids~forest ByForest
