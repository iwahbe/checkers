module alias_chain

# A refinement alias of a refinement alias has the predicates of both: a
# value is checked against the base's too, wherever it is checked (a
# postcondition, a precondition, a type argument, a weakened refinement, a
# field), and the base's are shown in the use's names (`b <= 9`, not
# `n <= hi`), with a note for each alias it comes through.

type Small = n~Int, n < 10

type Mid = n~Small, n > 3

type Tiny = n~Mid, n < 6

type Upto hi = n~Int, n <= hi

type Above lo hi = n~Upto hi, lo < n

fn by_post x -> r : x~Int, x > 3, r~Mid
    x

fn takes m -> r : m~Mid, r~Int
    m

fn by_pre x -> r : x~Int, x > 3, r~Int
    takes x

fn by_arg x -> r : x~Int, x > 3, r~Option Mid
    Some x

fn by_weaken xs -> ys : xs~List (n~Int, n > 3), ys~List Mid
    xs

fn by_depth x -> r : x~Int, x > 3, r~Tiny
    x

record Held
    value~Mid

fn by_field x -> h : x~Int, x > 3, h~Held
    Held x

fn by_params x -> b : x~Int, x > 3, b~Above 3 9
    x

fn byte x -> r : x~Int, x < 5, r~U8
    x

fn from_small x -> r : x~Small, x > 3, r~Mid
    x

fn from_mid m -> r : m~Mid, r~Small
    m
