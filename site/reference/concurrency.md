# Concurrency

Values are immutable, so sharing them between threads never races, and pure code may run in parallel freely (`par`). What needs coordinating is **state** that several tasks change: a table of jobs, a log, a counter. For that, Checkers has behaviour-oriented concurrency, as in the Verona project: state lives in **cowns** (concurrent owners), and **behaviours** get exclusive access to the cowns they name. Programs built this way have no data races and no deadlocks, by construction.

There are no locks. A behaviour that waits, for input, a pipe, a child process or a future's value, is set aside, and its thread runs other behaviours meanwhile; nothing it can wait for can be waiting for it.

## Cowns

`cown.new v sched` (from `std.cown`, with the `Sched` capability) is the action of creating a `Cown a` holding `v`: each time it runs, it makes a new cown. The handle may be shared freely: copied, captured, passed to other functions. The value it holds is reachable only inside a behaviour that names the cown.

A cown can't hold a resource (E0405): a resource has one owner at a time, and passes from owner to owner through calls and the actions given to `future.fork` ([Capabilities](effects.md#resources)).

## `when`

```text
expr ::= 'when' lname '=' expr { ',' lname '=' expr } 'using' lname NL INDENT block DEDENT
```

`when x = c using sched` followed by a block is an action, an `Io Unit`, usually a line of a `do` block. Running it **schedules** a behaviour on the cown `c` and goes on at once. The behaviour runs when it holds all the cowns it names, at once; inside it, each name is bound to its cown's current value, and the block is an action that gives the cowns' new values: one value for one cown, a tuple in the order listed for several. A body that only computes the new values gives them with `pure`; one that does something is a `do` block whose last line is `pure (…)`. `when` needs the scheduler capability after `using` (E0112).

```checkers
module counter

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.cown
import std.string (format)
import std.terminal

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, sched } = sys
    do
        hits <- cown.new 0 sched
        misses <- cown.new 0 sched
        when h = hits using sched
            pure (h + 1)
        when h = hits, m = misses using sched
            do
                terminal.print_line format"hits: {h}, misses: {m}" term
                pure (h, m + 1)
        pure Success
```

A behaviour's body may use authority capabilities from around it (`term` above), and may schedule further behaviours. A resource it uses moves into it, and is no longer available outside: the `when`'s action holds it, and must be run exactly once.

**Guarantees.**

1. **No data races.** A cown's value is reachable only inside a behaviour holding that cown.
2. **No deadlocks.** A behaviour acquires all its cowns at once, so there is no order of locks to get wrong.
3. **Causal order.** Two behaviours that name a common cown run in the order they were scheduled.
4. **Each cown once.** A behaviour's cowns are different cowns, which the prover proves ([below](#distinct-cowns)).

Behaviours that share no cown may run at the same time, in either order.

### Distinct cowns

A behaviour takes each cown's value and hands back a new one for each, so it must name different cowns: with one cown named twice there would be no right value to keep. Naming two or more cowns is an obligation that they differ, `x != y` for each pair. Cowns of types that can never be equal need no proof: a `Cown Nat` is never a `Cown String`. Naming the same cown twice, `when a = c, b = c`, is an error.

A function holding cowns it is given requires them to differ, as a precondition, and its callers prove it. A `do` block's line tells the prover which cowns the action it runs gives are new: the action of a call can give only cowns it made and cowns it was given, so `c <- cown.new v sched` binds a cown different from every cown in scope, and so does a line running the action of a function that wasn't given a cown of its type.

```checkers
import std.io (Io)
import std.cown
import std.cown (Cown, Sched)

fn exchange x y sched -> u : x~Cown Nat, y~Cown Nat, x != y, sched~Sched, u~Io Unit
    when a = x, b = y using sched
        pure (b, a)

fn swap_new sched -> u : sched~Sched, u~Io Unit
    do
        c <- cown.new 1 sched
        d <- cown.new 2 sched
        exchange c d sched
```

Cowns in a list are different where the list says so: `unique cs` (from `std.collection.list`) in a precondition.

### Invariants

A cown's value type may be a refinement: a `Cown Log`, where `type Log = entries~List String, len entries <= 100`. Each behaviour must hand back a value of that type, which is an obligation ([Proofs](proofs.md)); inside the behaviour, the invariant of each cown it holds is a fact. This is how a protocol is proved: keep its state in a cown whose type is its invariant, and change it only with functions that are proved to keep it.

A cown's type never changes, even to a weaker refinement: a `Cown Nat` is never a `Cown Log`, nor the other way round. Give the type where the cown is created, in the signature of the function that creates it.

```checkers
import std.io (Io)
import std.cown
import std.cown (Cown, Sched)

type Log = entries~List String, len entries <= 100

fn new_log sched -> c : sched~Sched, c~Io (Cown Log)
    cown.new [] sched

fn add msg log sched -> u : msg~String, log~Cown Log, sched~Sched, u~Io Unit
    when l = log using sched
        pure (if len l < 100 then msg :: l else l)
```

## Futures

`std.future` runs actions in parallel and gives their results later, as a `Future a`:

| Function | Gives |
|---|---|
| `future.fork sched act`, `act~own (Io a)` | the action of scheduling `act` as a behaviour of its own; it gives a `Future a`, filled with what `act` gives |
| `future.join x` | the action of waiting for the value of a future `x`, or the values of a tuple of futures: `(Future a, Future b)` gives `(a, b)` |
| `future.ready v` | a `Future a` already filled with `v` |

`join`'s action gives the values once the futures are filled. Until then the behaviour running it waits, as one reading a pipe does: its thread runs other behaviours, and it keeps any cowns it holds. Which values `join` gives is worked out from the futures' types: `future.join (a, b, c)` with `a~Future Nat`, `b~Future String` and `c~Future Nat` is an `Io (Nat, String, Nat)`.

```checkers
module sums

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.future
import std.future (Future)

fn sum xs -> n : xs~List Nat, n~Nat
    match xs
        []        -> 0
        x :: rest -> x + sum rest

# Says which part it sums, then sums it.
fn part name xs term -> r : name~String, xs~List Nat, term~Term, r~Io Nat
    do
        terminal.print_line ("summing " ++ name) term
        pure (sum xs)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, sched } = sys
    do
        a <- future.fork sched (part "left" [1, 2, 3] term)
        b <- future.fork sched $ do
            n <- part "right" [4, 5, 6] term
            pure (n * 2)
        (x, y) <- future.join (a, b)
        pure (if x + y == 36 then Success else Failure 1)
```

The action given to `fork` is [run once](effects.md#one-shot-closures-and-actions), so it may hold a resource, which moves into the behaviour. A longer action follows `$`: `future.fork sched $ do`, followed by the block.

Only running an action is left to the behaviour; building it is done where it is written. `future.fork sched (pure (sum xs))` sums `xs` before it forks, as an argument is evaluated before the call; in `part` above, the sum comes after the line that prints, so the behaviour computes it. Pure work is made parallel with `par`.

**Still no deadlock.** A future is filled only by its own `fork`, whose action holds no cowns, and that action can only wait for futures that existed before it. So waits never form a cycle, and a `join` always ends, even in a `when` body. What waiting costs is time: while a `when` body waits, the behaviours queued on its cowns wait too.

A future may be joined any number of times, each join getting its value; a future of a resource must be joined exactly once, like any resource.

## `par`

```text
expr ::= 'par' '(' expr ',' expr { ',' expr } ')'
```

`par (e1, e2, …)` evaluates the components of a tuple of two or more (E0115) in parallel and gives the tuple. Every function is pure, so the components are too: a component may build an action, but nothing runs it there. A component may not call or mention a `partial` function, itself or through a local, E0302. For effects in parallel, fork actions with `future.fork` and wait for them with `future.join`. To the prover `par t` is just `t`, so a function using `par` keeps its proofs and can be used in specifications.

```checkers
fn fib n -> r : n~Nat, r~Nat
    if n < 2 then n else fib (n - 1) + fib (n - 2)

fn both -> r : r~(Nat, Nat)
    par (fib 20, fib 21)

lemma par_fib_pair
    ensures both == (6765, 10946)
```

## Ending the program

The process exits once `main`'s action has finished and no behaviour remains scheduled or running. The exit code is what `main`'s action gives.

## Running behaviours

Behaviours run on a pool of threads, by default one per core: a program reads the number from `CHECKERS_THREADS`, which `checkers run --threads N` sets. With one thread, behaviours run in the order they were scheduled, one at a time, so output is deterministic. `main`'s action runs as a behaviour too.

- A behaviour that waits (to read a pipe or the terminal, for a child to finish) is parked, and keeps its cowns; its thread runs other behaviours until it can go on. Nothing in the program changes for this: there is no `async`.
- Each action that writes to the terminal is atomic: lines from different behaviours never interleave within one.
- The components of `par` run on threads of their own when some are free, and on the current thread otherwise.

**Actors** are a library on top of cowns (`std.actor`): an actor is a cown holding its state, and `actor.send a f sched` is the action of scheduling `f` on it, so its messages are handled one at a time, in the order sent.
