module universe_classes

# Through a class: a type with a base type, a function with a default, and
# an instance's function.

record Any
    t~Type
    x~t

class Based s
    type Held : h~Any
    fn held x -> r : x~s, r~Held

instance Based Any
    type Held = Any
    fn held x
        x

fn as_base x -> r : Based s, x~s, r~Any
    held x

fn by_base n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else by_base (n - 1) (Any Any (as_base v))

class Default s
    fn by_default n x v -> r : n~Int, n >= 0, x~s, v~Any, r~Any
        decreasing n
        if n == 0 then v else by_default (n - 1) x (Any Any v)

instance Default Int

class Given s
    fn by_instance n x v -> r : n~Int, n >= 0, x~s, v~Any, r~Any

instance Given Int
    fn by_instance n x v
        decreasing n
        if n == 0 then v else by_instance (n - 1) x (Any Any v)
