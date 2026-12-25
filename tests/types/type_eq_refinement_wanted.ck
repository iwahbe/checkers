module type_eq_refinement_wanted

# An equation asks that each side's refinements imply the other's.

enum W t : t~Type
    IsPos : t == (n~Int, n > 0)
    Other

record Same a b : a == b
    size~Int

fn needs t -> r : t~ghost Type, t == List (n~Int, n > 0), r~Int
    0

fn identical -> r : r~W (n~Int, n > 0)
    IsPos

fn equivalent -> r : r~W (n~Int, n >= 1)
    IsPos

fn narrower -> r : r~W (n~Int, n > 1)
    IsPos                                       # error E0450

fn plain -> r : r~W Int
    IsPos                                       # error E0294

fn call -> r : r~Int
    needs (List (n~Int, n >= 1)) + needs (List (n~Int, n >= 0))     # error E0450: the second

fn header -> r : r~Same (n~Int, n > 0) (n~Int, n >= 1)
    Same 0

fn header_other -> r : r~Same (n~Int, n > 0) (n~Int, n >= 0)       # error E0450
    Same 0                                                         # error E0450
