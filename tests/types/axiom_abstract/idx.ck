module axiom_abstract.idx

export abstract record Idx n : n~Int
    x ~ (x~Nat, x < n)

export fn bound n i -> r : n~Int, i~Idx n, r~Int, r >= 0, r < n
    i.x

export fn mk n x -> r : n~Int, x~(x~Nat, x < n), r~Idx n
    Idx x
