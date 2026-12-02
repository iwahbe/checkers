module blackbox

# `blackbox`'s result is never known when compiling (SPEC §8.9): staging
# keeps its call, a call that takes its result, and a call of a function
# that calls it, for run time.

import std.hint (blackbox)

fn scale n x -> y : n~comptime Nat, x~Int, y~Int
    x * n

fn twice n -> r : n~Int, r~Int
    n + n

fn hidden n -> r : n~Int, r~Int
    blackbox n

fn direct x -> r : x~Int, r~Int
    scale 2 x + blackbox 5

fn on_result x -> r : x~Int, r~Int
    scale 2 x + twice (blackbox 7)

fn by_callee x -> r : x~Int, r~Int
    scale 2 x + hidden 9
