module instance_grows

# An instance known when compiling whose associated type is ever larger:
# the parts of a `Box a` are a `Box (Box a)`'s.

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

record Box a
    item~a

instance Weigh (Box a) : Weigh a
    fn weigh x
        1 + Weigh.weigh x.item

instance Parts (Box a) : Weigh a
    type Part = Box (Box a)
    fn weight x
        weigh x.item
    fn part x
        Box x

record Left a
    left~a

record Right a
    right~a

instance Weigh (Left a) : Weigh a
    fn weigh x
        2 * Weigh.weigh x.left

instance Weigh (Right a) : Weigh a
    fn weigh x
        -(Weigh.weigh x.right)

# Two instances, each of whose parts are larger ones of the other's.
instance Parts (Left a) : Weigh a
    type Part = Right (Left a)
    fn weight x
        weigh x.left
    fn part x
        Right x

instance Parts (Right a) : Weigh a
    type Part = Left (Right a)
    fn weight x
        weigh x.right
    fn part x
        Left x

partial fn walk k xs -> n : Parts s, k~Nat, xs~s, n~Int
    if k == 0
        Parts.weight xs
    else
        walk (k - 1) (Parts.part xs)

export partial fn main args sys -> r : args~List Bytes, sys~System, r~Io ExitCode
    do
        terminal.print_line format"{walk (len args) (Box 7)} {walk (len args) (Left 7)}" sys.term
        pure Success
