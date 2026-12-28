# A record taken apart and rebuilt with an array field updated: the record
# is owned, so the update is in place when nothing else refers to the
# record (§14), whatever the record's size and whether its fields are taken
# by `match` or by name. A record still used after the update keeps its
# array.
module rebuilt_in_place

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.array
import std.collection.list
import std.string (debug)
import std.hint (blackbox)

record Table
    slots~Array Nat
    seen~List Nat
    count~Nat

# Taken apart by `match`, rebuilt in a pair.
fn by_match t i -> r : t~Table, i~Nat, r~(Table, Nat)
    match t
        Table slots seen count ->
            if len slots == 0
                (Table slots seen count, 0)
            else
                let k = i % len slots
                (Table (array.set slots k (slots[k] + i)) (i :: seen) (count + 1), count)

# Taken apart by its fields' names.
fn by_field t i -> r : t~Table, i~Nat, r~(Table, Nat)
    if len t.slots == 0
        (t, 0)
    else
        let k = i % len t.slots
        (Table (array.set t.slots k (t.slots[k] + i)) (i :: t.seen) (t.count + 1), t.count)

fn walk t i -> r : t~Table, i~Nat, r~Table
    decreasing i
    if i == 0
        t
    else
        let (a, _) = by_match t i
        let (b, _) = by_field a i
        walk b (i - 1)

fn show t -> s : t~Table, s~String
    debug (list.from t.slots) ++ " " ++ debug t.seen ++ " " ++ debug t.count

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let empty = Table (array.repeat (blackbox 3) 0) [] 0
        terminal.print_line (show (walk empty (blackbox 4))) sys.term
        # `kept` is used again after the update: it keeps its array.
        let kept = Table (array.repeat (blackbox 2) 0) [] 0
        let (changed, _) = by_field kept 1
        terminal.print_line (show kept ++ " " ++ show changed) sys.term
        pure Success
