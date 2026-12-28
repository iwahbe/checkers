# An `internal` declaration is used where a module of the package that isn't
# loaded names it: in an import's list, by whatever name; after the module's
# name, in its code, a template or a comment's code; inside a type or a
# class it lists; through the types of what it names. The rest is unused.
module unloaded_importers

internal fn listed -> n : n~Nat
    1

internal fn listed_by_another_name -> n : n~Nat
    1

internal fn after_qualifier -> n : n~Nat
    1

internal fn after_another_qualifier -> n : n~Nat
    1

internal fn in_template -> n : n~Nat
    1

internal fn in_comment -> n : n~Nat
    1

internal fn in_hidden_line -> n : n~Nat
    1

internal fn another_modules_name -> n : n~Nat
    1

internal enum Listed
    InsideOne
    InsideTwo

internal enum Through
    InsideThrough

internal class Named a
    fn name x -> n : x~a, n~Nat

internal record InInterface
    field~InInterfaceOfInterface

internal enum InInterfaceOfInterface
    Reached

internal fn gives -> r : r~InInterface
    InInterface Reached

internal enum Unlisted
    Unreached

internal fn unlisted -> n : n~Nat
    1

export fn exported -> n : n~Nat
    1
