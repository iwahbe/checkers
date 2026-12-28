module clause_in_type_lib

export class Kind s
    fn kind s -> t : s~ghost Type, t~Type

export fn kind_of s -> t : Kind s, s~ghost Type, t~Type
    kind s
