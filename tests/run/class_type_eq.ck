module class_type_eq

# A type equation between a class's types: in generic code an item of a
# part is an item, at any depth. `List a`'s dictionary holds itself.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

class Bundle s
    type Item
    type Part : Bundle Part, Bundle.Item Part == Item
    fn items x -> r : x~s, r~List Item
    fn parts x -> r : x~s, r~List Part

instance Bundle (List a)
    type Item = a
    type Part = List a
    fn items x
        x
    fn parts x
        [x]

export record Pair s
    left~s
    right~s

instance Bundle (Pair s) : Bundle s
    type Item = Bundle.Item s
    type Part = s
    fn items p
        Bundle.items p.left
    fn parts p
        [p.left, p.right]

fn part_items x -> r : Bundle s, x~s, r~List (Bundle.Item s)
    match parts x
        []     -> []
        p :: _ -> items p

fn deeper x -> r : Bundle s, x~s, r~List (Bundle.Item s)
    match parts x
        []     -> []
        p :: _ -> part_items p

lemma part_items_of_list
    ensures part_items [1, 2] == [1, 2]
lemma deeper_through_pair
    ensures deeper (Pair [3] [4]) == [3]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        terminal.print_line (debug (deeper (Pair [len args] [2]))) term
        pure Success
