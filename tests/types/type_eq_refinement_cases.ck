module type_eq_refinement_cases

# Two types of one shape are equal where their refinements imply each
# other: a case whose constructor builds one that may be the value's must
# be covered, and one that can't be needn't.

type P = n~Int, n > 0
type Q = n~Int, n > 0

enum W t : t~Type
    IsP : t == P
    Other

fn cast e -> r : e~W P, r~W Q
    e

fn same_values e -> n : e~W Q, n~Int
    match e                                     # error E0240: `IsP`
        Other -> 0

lemma always_other e : e~W (n~Int, n >= 1)
    ensures e == Other
    proof
        match e                                 # error E0240: `IsP`
            Other -> auto

fn other_values e -> n : e~W (n~Int, n < 0), n~Int
    match e
        Other -> 0

fn unrefined e -> n : e~W Int, n~Int
    match e
        IsP   -> 1                              # warning W022
        Other -> 0

fn inside e -> n : e~(W (List Q), W (Q -> Int)), n~Int
    match e
        (Other, Other) -> 0

enum L t : t~Type
    IsList : t == List P
    IsFn   : t == (P -> List P)
    Neither

fn in_list e -> n : e~L (List Q), n~Int
    match e                                     # error E0240: `IsList`
        Neither -> 0

fn in_function e -> n : e~L (Q -> List Q), n~Int
    match e                                     # error E0240: `IsFn`
        Neither -> 0

fn in_function_other e -> n : e~L (Q -> List Int), n~Int
    match e
        Neither -> 0
