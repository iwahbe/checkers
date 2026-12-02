# io.ck — actions: what a program does to the world outside it (SPEC §8).
module std.io

# Everything outside the program: what an action runs on. Only the runtime
# has one, so nothing runs an action while a program is compiled.
export abstract enum World

# An action that, run, may read or change the world, and gives an `a`.
# Building one does nothing: `terminal.print_line "hi" term` is the action
# of printing, and two such values are the same action. Only the runtime
# runs one: `main`'s, a behaviour's (`when`) and a fork's. Actions are
# joined with `bind`, written as a `do` block. Built in: an action is a
# function of the world.
export abstract enum Io +a

# An action to run exactly once, written `own (Io a)`: one that holds a
# resource (an open file, a function to call exactly once). It is an `Io a`
# in every other way.
enum IoOnce a

# `pure x` does nothing and gives `x`, which may be a resource; `bind act
# k` runs `act`, then the action `k` makes of what it gave. `k` is called
# exactly once, so it may hold a resource. The laws are axioms: actions are equal when they do the
# same, and the prover sees nothing of what an action does.
instance Monad Io
    fn pure x -> r : x~own a, r~Io a
        __builtin
    fn bind act k -> r : act~own (Io a), k~own (a -> Io b), r~Io b
        __builtin
    lemma left_id x k
        proof
            __builtin
    lemma right_id act
        proof
            __builtin
    lemma assoc act k h
        proof
            __builtin
