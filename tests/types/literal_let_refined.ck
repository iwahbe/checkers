# A number literal bound by `let`, whose type a later use decides, owes
# that type's refinement there: a literal is no value of a refinement
# alias it doesn't satisfy.
module literal_let_refined

import std.cown
import std.cown (Cown, Sched)
import std.io (Io)

type Pos = n~Int, n > 0

type Small = n~Int, n < 256

fn take xs -> r : xs~List Pos, r~Int
    0

fn by_list -> r : r~Int
    let xs = [0]
    take xs

fn by_list_ok -> r : r~Int
    let xs = [1, 2]
    take xs

fn by_list_result -> r : r~List Small
    let xs = [1000]
    xs

fn by_some -> r : r~Option Pos
    let o = Some 0
    o

fn by_tuple -> r : r~(Pos, Pos)
    let p = (1, 0)
    p

fn by_arith -> r : r~Int
    let xs = [1 - 1]
    take xs

fn by_let -> r : r~Int
    let x = 0
    take [x]

fn need x -> r : x~Pos, r~Int
    x

fn by_let_direct -> r : r~Int
    let x = 0
    need x

fn by_let_ok -> r : r~Int
    let x = 5
    take [x]

# An operator's operand isn't held to a refinement, nor gains it.
fn by_operand x -> r : x~Pos, r~Bool
    let y = 0
    x > y

fn by_operand_then x -> r : x~Pos, r~Bool
    let y = 0
    x > y and take [y] == 0

fn keep c -> r : c~Cown Pos, r~Unit
    ()

fn by_cown sched -> r : sched~Sched, r~Io Unit
    do
        c <- cown.new 0 sched
        pure (keep c)
