module universe_types

# A type that holds itself by what it is made of.

record Any
    t~Type
    x~t

# Through the argument of a type that holds a type.
enum Same a : a~Type
    MkSame t x : t~Type, x~t, t == a

enum Loop
    End
    More s : s~(Int, Same Loop)

# A type a field gives, computed.
fn held v -> t : v~Any, t~Type
    v.t

enum Tree
    Leaf
    Node v x : v~Any, x~held v

# Two that hold each other.
enum Left
    ToRight s : s~Same Right

enum Right
    Stop
    ToLeft s : s~Same Left

# What an equation says is never true is no loop: no value is made by it.
enum Never
    Now
    Later t x : t~Type, x~t, t == Never
