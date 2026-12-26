module type_eq_refinement_held

# A type that holds its parameter in one a type equation fixes is as
# invariant in it: a `Holds P` is a `Holds Q` only for the same values.

enum W t : t~Type
    IsPos : t == (n~Int, n > 0)
    Other

record Holds t : t~Type
    w~W t

record Deep t : t~Type
    hs~List (Holds t)

fn same h -> r : h~Holds (n~Int, n > 0), r~Holds (n~Int, n >= 1)
    h

fn wider h -> r : h~Holds (n~Int, n > 0), r~Holds Int
    h                                           # error E0450

fn deeper h -> r : h~Deep (n~Int, n > 0), r~Deep (n~Int, n >= 0)
    h                                           # error E0450

fn param e -> r : e~f (n~Int, n > 0), r~f (n~Int, n >= 1)
    e

fn param_narrower e -> r : e~f (n~Int, n > 0), r~f (n~Int, n > 1)
    e                                           # error E0450

export abstract record Marked +t : t~Type       # error E0359
    w~W t
