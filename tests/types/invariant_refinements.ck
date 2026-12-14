module invariant_refinements

# A parameter without a polarity mark is invariant: two refinements of it must
# match exactly, each implying the other.

export abstract record Cell v : v~Type
    item~v

export fn wider c -> d : c~Cell (n~Nat, n < 10), d~Cell (n~Nat, n < 20)
    c                                                  # error E0450: an `n < 20` needn't be `n < 10`

export fn narrower c -> d : c~Cell (n~Nat, n < 20), d~Cell (n~Nat, n < 10)
    c                                                  # error E0450: an `n < 20` needn't be `n < 10`

export fn same c -> d : c~Cell (n~Nat, n < 10), d~Cell (n~Nat, n <= 9)
    c
