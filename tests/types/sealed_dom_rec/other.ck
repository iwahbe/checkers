module sealed_dom_rec.other

export fn pick dom s -> r : dom~(List Nat -> Nat), s~Nat, r~Nat
    dom [s]
