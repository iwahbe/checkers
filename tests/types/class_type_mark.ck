module class_type_mark

# An instance may give any type, so a parameter whose class's type is held
# can't be marked.

export class Carrier t
    type C

export abstract record Holds +t : Carrier t
    c~Carrier.C t

export abstract record Takes -t : Carrier t
    f~(Carrier.C t -> Int)

export record W t : Carrier t
    c~Carrier.C t

export abstract record Deep +t : Carrier t
    w~List (W t)
