# shown.ck — Exports a function and a class.
module shown

# One.
export fn one -> n : n~Nat
    1

# A value of a type.
export class Pick a
    fn pick -> r : r~a
