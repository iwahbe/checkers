module instance_holds_itself

# An instance known when compiling that holds itself: `List a`'s parts are
# lists too.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.seq (len)
import std.string (format)

class Parts s
    type Part : Parts Part
    fn weight x -> n : x~s, n~Int
    fn part x -> r : x~s, r~Part

class Weigh a
    fn weigh x -> n : x~a, n~Int

instance Weigh Int
    fn weigh x
        x

instance Parts (List a) : Weigh a
    type Part = List a
    fn weight xs
        match xs
            []     -> 0
            x :: _ -> weigh x
    fn part xs
        xs

record Left a
    left~a

record Right a
    right~a

# Two instances that hold each other.
instance Parts (Left a) : Weigh a
    type Part = Right a
    fn weight x
        weigh x.left
    fn part x
        Right x.left

instance Parts (Right a) : Weigh a
    type Part = Left a
    fn weight x
        -(weigh x.right)
    fn part x
        Left x.right

partial fn walk k xs -> n : Parts s, k~Nat, xs~s, n~Int
    if k == 0
        Parts.weight xs
    else
        walk (k - 1) (Parts.part xs)

export partial fn main args sys -> r : args~List Bytes, sys~System, r~Io ExitCode
    do
        terminal.print_line format"{walk (len args) [7]} {walk (len args) (Left 7)}" sys.term
        pure Success
