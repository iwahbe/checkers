module instance_signature_import.bare

export class Bare t
    fn bare n -> r : n~Int, r~t

export fn next n -> r : Bare t, n~Int, r~t
    Bare.bare n
