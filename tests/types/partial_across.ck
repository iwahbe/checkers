# A total function may not call another module's `partial` function, however
# it refers to it: qualified, imported by name, through `as`, as a function
# value, or in an instance's function (E0302). A lemma's statement may not
# call it either. A `partial` function may.
module partial_across

import std.collection.list
import partial_across.loop
import partial_across.loop (down)
import partial_across.loop as l

fn qualified n -> r : n~Int, r~Int
    loop.down n

fn by_name n -> r : n~Int, r~Int
    down n

fn by_alias n -> r : n~Int, r~Int
    l.down n

fn as_value xs -> r : xs~List Int, r~List Int
    list.map loop.down xs

class Step t
    fn step x -> r : x~t, r~t

instance Step Int
    fn step x
        loop.down x

partial fn allowed n -> r : n~Int, r~Int
    loop.down n

lemma loop_down_called
    ensures loop.down 1 == 0
