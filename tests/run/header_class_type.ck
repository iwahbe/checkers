# A type read through a class's header, at one step or more or through a
# type's clause, is laid out and shown as the instance's type.
module header_class_type

import std.system (System, ExitCode, Success)
import std.terminal
import std.string (debug)
import std.collection.array

class Has s
    type Elem

class Mid s : Has s
    fn one x -> r : x~Has.Elem s, r~s

class Low s : Mid s
    fn two x -> r : x~Has.Elem s, r~s

class Outer s
    type Part : Low Part
    fn unused x -> r : x~s, r~s

instance Has (Array a)
    type Elem = a

instance Mid (Array a)
    fn one x
        array.from [x]

instance Low (Array a)
    fn two x
        array.from [x, x]

instance Outer (List a)
    type Part = Array a
    fn unused x
        x

fn held t x -> r : Low t, t~ghost Type, x~Has.Elem t, r~Array (Has.Elem t)
    array.from [x, x, x]

fn shown t x -> r : Low t, t~ghost Type, x~Has.Elem t, r~String
    debug (x, [x])

fn part t x -> r : Outer t, t~ghost Type, x~Has.Elem (Outer.Part t), r~(Outer.Part t, Array (Has.Elem (Outer.Part t)))
    (one x, array.from [x, x])

fn bytes -> r : r~Bytes
    held Bytes 200

export fn main args sys -> code
    do
        let System { term } = sys
        terminal.print_line (debug bytes) term
        terminal.print_line (shown Bytes 7) term
        terminal.print_line (shown (Array Bool) True) term
        terminal.print_line (debug (part (List Bool) True)) term
        terminal.print_line (debug (the Bytes (one 3 ++ two 4))) term
        pure Success
