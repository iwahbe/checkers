module class_type_positivity_lib

export class Carrier t
    type C

export record W t : Carrier t
    c~Carrier.C t

export abstract record Sealed t : Carrier t
    c~Carrier.C t
