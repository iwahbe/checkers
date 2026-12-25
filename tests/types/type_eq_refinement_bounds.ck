module type_eq_refinement_bounds

# Whether two refinements hold of the same values may depend on what is
# known where they are compared.

enum G lo t : lo~Int, t~Type
    Above : t == (n~Int, n > lo)
    Other

fn any lo hi e -> r : lo~Int, hi~Int, e~G hi (n~Int, n > lo), r~Int
    match e                                     # error E0240: `lo` may be `hi`
        Other -> lo + hi

fn less lo hi e -> r : lo~Int, hi~Int, lo < hi, e~G hi (n~Int, n > lo), r~Int
    match e
        Other -> lo + hi

fn equal lo hi -> e : lo~Int, hi~Int, lo == hi, e~G hi (n~Int, n > lo)
    Above

fn unequal lo hi -> e : lo~Int, hi~Int, e~G hi (n~Int, n > lo)
    Above                                       # error E0450
