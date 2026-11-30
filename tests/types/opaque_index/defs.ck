# Definitions sealed to importers: in this module `secret` is `Int` and
# `five` is 5; an importer sees neither.
module opaque_index.defs

export fn secret -> t : t~Type
    Int

export fn five -> n : n~Nat
    5

export record Wrap n : n~Nat
    value~Int

export enum Expr t : t~Type
    Lit n : n~Int, t == Int
    Fixed : t == Wrap 5
    Other
