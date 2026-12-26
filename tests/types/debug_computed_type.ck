module debug_computed_type

# The sides of a false closed lemma show a value whose type a function gives
# (`pick True`), or a type constructor parameter applied, as that type says;
# and `debug` refuses a value whose field's type is another field, since types
# aren't kept when the program runs.

import std.string (debug)

fn pick b -> r : b~Bool, r~Type
    if b then String else Int

record At f : f~(Type -> Type)
    x~f String
    n~Int

record ByValue p b : p~(Bool -> Type), b~Bool
    x~p b
    c~Char

fn at s -> r : s~String, r~At List
    At [s] 1

fn by_value s -> r : s~String, r~ByValue pick True
    ByValue s c'c'

fn picked s -> r : s~String, r~pick True
    s

lemma applied
    ensures at "a" == at "b"

lemma applied_to_a_value
    ensures by_value "a" == by_value "b"

lemma given
    ensures [picked "a"] == [picked "b"]

record Any
    t~Type
    x~t

record Hidden
    t~ghost Type
    x~t

fn show_any a -> s : a~Any, s~String
    debug a                                     # error E0293

fn show_hidden a -> s : a~Hidden, s~String
    debug a                                     # error E0293
