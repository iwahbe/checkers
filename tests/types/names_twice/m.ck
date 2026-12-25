module names_twice.m

# What names_twice_imported.ck uses.

export record Rec
    f~Int
    f~String

export class C a a
    fn give x -> r : x~a, r~Int

export fn both x x -> r : x~Int, r~Int
    x
