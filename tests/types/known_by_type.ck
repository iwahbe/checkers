module known_by_type

# A call with a type parameter's type, or a `ghost` parameter, is a known
# value only where running it never looks at that: `debug` shows an empty
# `Array U8` as `b""` and any other as `[]`.

import std.collection.array
import std.collection.list
import std.string (debug)

fn measure s -> r : s~String, r~Nat
    len s

fn array_of t -> r : t~ghost Type, r~Array t
    array.concat []

lemma by_parameter t n : t~ghost Type, n~Int
    ensures measure (debug (array_of t)) == 2
    proof
        auto

# Not decided by anything.
fn unfixed u -> r : u~Unit, r~Array a
    array.concat []

lemma by_unfixed n : n~Int
    ensures measure (debug (unfixed ())) == 2
    proof
        auto

# In a record, which passes the type on to its field.
record Held a
    items~Array a

fn held t -> r : t~ghost Type, r~Held t
    Held (array_of t)

lemma in_record t n : t~ghost Type, n~Int
    ensures measure (debug (held t)) == 2
    proof
        auto

# A type a function gives.
fn either b t -> r : b~Bool, t~Type, r~Type
    if b then t else Int

fn chosen t -> r : t~ghost Type, r~Array (either True t)
    array.concat []

lemma by_function t n : t~ghost Type, n~Int
    ensures measure (debug (chosen t)) == 2
    proof
        auto

# A class's type.
fn elems s -> r : Seq s, s~ghost Type, r~Array (Seq.Elem s)
    array.concat []

lemma by_class t n : t~ghost Type, n~Int
    ensures measure (debug (elems (List t))) == 2
    proof
        auto

# Through an instance's function, given the type by the instance.
class Named a
    fn name x -> r : x~a, r~String

instance Named (Array a)
    fn name x
        debug x

fn name_of x -> r : Named a, x~a, r~String
    Named.name x

lemma by_instance t n : t~ghost Type, n~Int
    ensures measure (name_of (array_of t)) == 2
    proof
        auto

# At `U8` it is 3, so none of those holds at every type.
lemma at_bytes
    ensures measure (debug (array_of U8)) == 3
