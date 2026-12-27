# Actions and capabilities

A Checkers function is a mathematical function: called with the same arguments it gives the same result, and the prover relies on it. So no call has an effect. Reading a file, printing, starting a process or scheduling work is an **action**, a value of type `Io a` (from `std.io`): running it may do those things, and gives an `a`. Building an action does nothing, and no function runs one: the runtime runs `main`'s action, and those of the behaviours and forks the program schedules ([Concurrency](concurrency.md)).

Every action is built with a **capability**, an argument that grants the authority for it: `terminal.print_line "hi" term` needs a `Term`, `files.read path fs` an `Fs`. Code can only do what it is handed a capability for, so a function's signature says which effects it can have: a JSON parser that is never given an `Fs` can't read files.

There are two kinds of capability:

| Kind | Types | Used |
|---|---|---|
| authority | `System`, `Term`, `Fs`, `Env`, `Proc`, `Net`, `Clock`, `Sched` | any number of times, and may go unused |
| resource | `File`, `Child`, `Listener`, `Conn`, and every type that holds one | exactly once on every path |

## `main`

A program is a module that exports `main`:

```text
export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
```

The runtime calls it with the command-line arguments, each as the bytes the operating system gives (`string.from_utf8` decodes one, or gives `None` when it isn't UTF-8), and the **root capability**, `System`, and runs the action it gives; what the action gives is the exit code. Types left out of `main`'s signature are these, and types written must be these (E0366). `main` may be `partial`.

```checkers
module hello

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line "hello" sys.term
        pure Success
```

`System` (in `std.system`) is a record of the authorities:

| Field | Type | Authority over |
|---|---|---|
| `term` | `Term` | standard input, output and error |
| `fs` | `Fs` | the file system |
| `env` | `Env` | environment variables, the program's own path |
| `proc` | `Proc` | starting and stopping processes |
| `net` | `Net` | the network |
| `clock` | `Clock` | time |
| `sched` | `Sched` | creating cowns and scheduling behaviours ([Concurrency](concurrency.md)) |

A program takes what it needs with a record pattern, `let System { fs, term } = sys`, or a field, `sys.fs`, and passes on only what each function needs. `ExitCode` is `Success` (exit status 0) or `Failure n`, with `n~U8, n > 0`.

## Actions

Actions are joined by a [`do` block](expressions.md#do-blocks), whose lines run in order when its action runs. A line `x <- act` runs `act` and binds what it gives to `x`; a line `act` on its own runs it and drops what it gives; the last line is the action that gives the block's result, often `pure v`, which does nothing and gives `v`.

```checkers
import std.io (Io)
import std.terminal (Term)
import std.terminal

# Asks for a name and gives its length, or 0 at the end of the input.
fn greet term -> r : term~Term, r~Io Nat
    do
        terminal.print_line "your name?" term
        line <- terminal.read_line term
        match line
            Ok (Some name) -> pure (len name)
            _              -> pure 0
```

- A function that does something returns an action: `greet` gives an `Io Nat`, and a function whose action gives nothing of use an `Io Unit`. Calling `greet` runs nothing; a `do` block that has the line `n <- greet term` runs it when the block's action runs.
- An `if` or a `match` whose branches do something is a line of the block (here its last), and each branch is an action: a `do` block of its own, or `pure v`. An `if` or `match` that only computes a value is a `let`.
- A loop is a function whose action ends by running the action of a call of itself. One that reads until its input ends has no argument that gets smaller, so it is `partial` ([Termination](termination.md#partial)).
- The same call is the same action. Two lines `terminal.read_line term` run one action twice, and the two values they bind are two of their own, never known to be equal. All the prover knows of what an action gives is its type: a function with the result `r~Io (n~Nat, n > 0)` promises a positive number to the line that binds it.
- Lemmas with no parameters and code run at compile time may build actions but never run one: no action runs while a program is compiled ([Staging](staging.md)).
- `==` never compares actions in code that runs (E0263), as it never compares functions.

## Actions that may fail

An action that may fail gives a `Result`, and a `do` block over such actions would match on each one. `std.io` has a monad for them instead: `IoResult e a` is an action that gives an `a`, or stops with an error `e`. In a `do` block at `IoResult e`, a line that fails stops the block with its error, and the lines after it don't run.

| Function | Gives |
|---|---|
| `io.lift act` | the action `act` (an `Io a`), which doesn't fail |
| `io.from r` | `r`'s value, or its error (`r` is a `Result e a`), doing nothing |
| `io.fail err` | the action that stops with the error `err` |
| `io.catch mx h` | an `Io a` that runs `mx`, and if it stops with an error `e`, then `h e` |
| `pure x`, `fmap g mx` | `x`; `g` applied to what `mx` gives |

```checkers
import std.io (Io, IoResult)
import std.io
import std.files (IoError)
import std.terminal (Term)
import std.terminal

enum Problem
    NoInput
    Empty

# A line of input that isn't empty, or why there is none.
fn read_word term -> r : term~Term, r~IoResult Problem Bytes
    do
        line <- io.lift (terminal.read_line term)
        word <- io.from (word_of line)
        io.lift (terminal.print_line "read it" term)
        pure word

fn word_of line -> r : line~Result IoError (Option Bytes), r~Result Problem Bytes
    match line
        Ok (Some w) -> if len w > 0 then Ok w else Err Empty
        _           -> Err NoInput

# How long the word is, or 0.
fn word_length term -> r : term~Term, r~Io Nat
    io.catch (fmap (\w -> len w) (read_word term)) (\_ -> pure 0)
```

Lifts are written: a line of another monad is an error (E0235) whose `help:` names the function that converts it, `io.lift` for an `Io` line and `io.from` for a `Result` line. `IoResult`'s `Functor`, `Applicative` and `Monad` laws are proved, and at run time an `IoResult` is the action it holds: its `do` blocks compile to the same code as `Io`'s.

## Authority capabilities

An authority may be used any number of times, and dropped. An action built with one may be run any number of times, and gives only its result:

```checkers
import std.io (Io)
import std.files (Fs, IoError)
import std.files

fn both a b fs -> r : a~Bytes, b~Bytes, fs~Fs, r~Io (Result IoError (Bytes, Bytes))
    do
        x <- files.read a fs
        y <- files.read b fs
        match (x, y)
            (Ok x, Ok y) -> pure (Ok (x, y))
            (Err e, _)   -> pure (Err e)
            (_, Err e)   -> pure (Err e)
```

When the program runs, the actions of a `do` block run in the order it writes them. The prover knows nothing of what they do, so nothing can be proved about the order of effects through an authority (that a read after a write gives what was written).

A closure that captured an authority may also be called any number of times, passed to `list.map`, returned or stored; each call with the same argument is the same action. Only a closure or an action that holds a resource must be used exactly once ([One-shot closures and actions](#one-shot-closures-and-actions)).

**Attenuation.** An authority can be narrowed: `files.within dir fs` is an `Fs` that reaches only `dir` (absolute paths and `..` are refused, and so is a symbolic link that leads out of it). It does nothing itself: each operation through it finds `dir` again, and fails if it isn't there. Passing a narrowed capability bounds what a function can do.

## Resources

A **resource** is an open, stateful thing that must be released: an open `File` (a file, a pipe, or a standard stream), a `Child` process, or a socket (`Listener`, `Conn`). A resource has multiplicity 1: every variable that holds one must be used exactly once on every path that finishes. So forgetting to close a file, or to wait for a child, is a compile error.

A type is a resource if it is one of these, or holds one: a tuple, record or enum with a field of a resource type (`(Option String, File)`, `Result IoError File`), or a `Future` of one. `Option Int` is not a resource, `Option File` is.

```checkers,compile_fail,E0401
import std.io (Io)
import std.files (Fs, File)
import std.files

fn leak path fs -> r : path~Bytes, fs~Fs, r~Io Bool
    do
        opened <- files.open path fs
        match opened
            Ok f  -> pure True
            Err _ -> pure False
```

The rules, each with its error:

| Rule | Error |
|---|---|
| used exactly once: not zero times, not twice | E0401 |
| used on every path, or on none (an `if` that closes a file in one branch only) | E0402 |
| never dropped by `_`, or by a field left out of a record pattern | E0404 |
| used by a closure or an action only if it is called or run exactly once: the closure or action is a resource too ([One-shot closures and actions](#one-shot-closures-and-actions)) | E0401 |
| held across a line of a `do` block only if the block's monad is `Io` | E0401 |
| not put in a cown | E0405 |
| a field of a value holding a resource isn't read with `.f` if another field holds one: that would drop it (take it apart with `match`) | E0406 |
| an array of resources isn't indexed: that would drop the other elements (use a `List`, taken apart with `match`) | E0407 |
| not used in a `match` guard, which runs before the arm's body | E0408 |

A `do` block's line binds as a `let` does ([Expressions](expressions.md#do-blocks)): a resource it binds is used exactly once, and a line can't drop one. Specifications and proofs may mention resources freely; they use nothing.

### Threading a resource

An operation on a resource consumes it, and its action gives a fresh one with its result, `(result, resource)`, the resource last. A `do` block's line takes the pair apart, binding the result and rebinding the resource under its old name:

```checkers
import std.io (Io)
import std.files (File, IoError)
import std.files

# The first line of a file, and the file closed.
fn first_line f -> r : f~File, r~Io (Result IoError (Option Bytes))
    do
        (line, f) <- files.read_line f
        files.close f
        pure line
```

The new `f` hides the one used up by the call, so the old one can't be used again. Because each operation consumes the resource the last one gave, the operations are in sequence for the prover too. An action on an authority gives only its result: `(x, fs) <- files.read path fs` is a type error (E0201).

A resource may be held across a line of a `do` block (bound before it and used after it) only when the block's actions are `Io`'s, whose lines run the rest of the block exactly once. In a `do` block of `Result e` or `Option`, which may stop early, it is E0401 at the line.

### One-shot closures and actions

A closure (a lambda, or a function applied to some of its arguments) that uses a resource holds it, so it is a resource itself: it must be called exactly once, or the resource would be used twice or never. Its type says so, `own (a -> b)`. Everything above holds of it, and of a value that holds one (`Some k`, a record with a field of type `own (Unit -> Unit)`). Such a closure may be:

- called where it is made: `(\_ -> files.close f) ()`;
- bound with `let` and called once;
- passed to a parameter of type `own (Unit -> a)`, written `k~own (Unit -> a)`, which promises a single call ([Types](types.md#own)), or to a generic parameter declared `own`;
- returned from a function whose result is `own (Unit -> a)`, so that its caller calls it once.

Where a function type without `own` is expected (a parameter `k~(Unit -> a)`, a result, a field), it is E0401, reported at the closure: that function might call it any number of times.

An action built with a resource holds it in the same way: `files.close f` is an `own (Io (Result IoError Unit))`, an action to run exactly once, and so is a `do` block that uses `f`. It may be run by a `do` block's line, passed to a parameter `act~own (Io a)`, or returned; where an `Io a` without `own` is expected, it is E0401. The action given to `future.fork` is one-shot, so work scheduled with it can take a resource along ([Concurrency](concurrency.md#futures)).

```checkers
import std.io (Io)
import std.files (File, IoError)
import std.files

fn run act -> r : act~own (Io a), r~Io a
    act

fn close_later f -> r : f~File, r~Io (Result IoError Unit)
    run (files.close f)
```

```checkers,compile_fail,E0401
import std.io (Io)
import std.files (File, IoError)
import std.files

fn twice act -> r : act~Io a, r~Io a
    do
        act
        act

fn close_twice f -> r : f~File, r~Io (Result IoError Unit)
    twice (files.close f)
```

### Generic code and `own`

A generic function might copy or drop a value of its type parameter, so it may be given a resource only through a parameter declared `own`: `v~own a` is used exactly once ([Types](types.md#own)). Functions that could drop elements, such as taking part of a list, can't be called on a list of resources.

```checkers
fn keep x -> r : x~own a, r~a
    x
```

The same holds where no argument is a resource, but the function would get one: from an action (`act~Io a`), a function (`g~(Unit -> a)`), a field or a class's function, or through a function it gives back. The signature alone decides, never the body. Give `twice` an `act` that opens a file and it is E0401:

```checkers,compile_fail,E0401
import std.files
import std.files (File, Fs, IoError)
import std.io (Io)

fn twice act -> r : act~Io a, r~Io (a, a)
    do
        x <- act
        pure (x, x)

fn open_twice path fs -> r : path~Bytes, fs~Fs, r~Io (Result IoError File, Result IoError File)
    twice (files.open path fs)
```

A parameter `act~own (Io a)` may be given that action. So may a function that can get no `a` at all, whatever `a` is: `fn nope n -> r : n~Int, r~Option a` can only give `None`. For the same reason, `traverse (\p -> files.open p fs) paths` is refused, since `traverse` doesn't say `own` of what its function gives: write a recursive function whose types name `File`, where each one is used exactly once.

A constructor's field may have a type that the type built doesn't mention: with `enum Hidden` and `Hidden x : x~a`, nothing in the type `Hidden` says what `a` is. Such a field may be given a resource only if it is declared `own` (E0401 otherwise). Then every value of the type is a resource, and so is what a `match` takes out of it.

```checkers,compile_fail,E0401
import std.files (File)

enum Hidden
    Hidden x : x~a

fn hide f -> r : f~File, r~Hidden
    Hidden f
```

```checkers
import std.files (File)

enum Any
    Any x : x~own a

fn hold f -> r : f~File, r~Any
    Any f
```

## Files and streams

`std.files` and `std.terminal` give every byte stream as a `File`: a file opened with `files.open` or `files.create`, the standard streams (`terminal.stdin term`, `stdout`, `stderr`), and the pipes of a child process. The same operations read and write all of them, each action giving the `File` again:

| Operation | Gives |
|---|---|
| `files.read_line f` | the next line's bytes without its `\n`: `Ok None` only at the end, and an error if reading fails |
| `files.read_some n f` | at most `n` bytes, at least one unless at the end |
| `files.read_exactly n f` | `n` bytes, fewer only at the end |
| `files.read_rest f` | everything to the end |
| `files.write_line s f`, `files.write_bytes b f` | writes |
| `files.flush f` | writes out what is buffered |
| `files.close f` | consumes the file; one open for writing has what is buffered written out first, and an error doing that or closing it is the result |

`files.read path fs` and `files.write path bytes fs` read or write a whole file in one action, without a resource. `terminal.print_line`, `eprint_line`, `write` and `read_line` are shorthands on `Term`, which is not threaded: `terminal.read_line term` gives `Result IoError (Option Bytes)`, the same line, end and error as `files.read_line`.

**Paths are bytes.** A path, a name in a directory, an environment variable and a program's arguments are what the operating system has, which need not be UTF-8, so `std.files`, `std.env` and `std.proc` take and give them as `Bytes`, and nothing is decoded: `files.list` gives each `Entry`'s `name` as bytes that name its file, and `files.read` takes any of them back. A literal path is `b"data/in.txt"`; a `String` is passed as its bytes with `string.bytes s`, and `string.from_utf8 b` gives the text of bytes that are UTF-8. Text the program writes stays a `String` (`terminal.print_line`, `files.write_line`).

```checkers
import std.io (Io)
import std.files (Fs, Entry, IoError)
import std.files

# Every file of a directory, read by the name the directory gives.
fn read_all dir fs -> r : dir~Bytes, fs~Fs, r~Io (Result IoError (List Bytes))
    do
        listed <- files.list dir fs
        match listed
            Ok es -> read_each dir es fs
            Err e -> pure (Err e)

fn read_each dir es fs -> r : dir~Bytes, es~List Entry, fs~Fs, r~Io (Result IoError (List Bytes))
    match es
        []        -> pure (Ok [])
        e :: rest ->
            do
                one <- if e.dir then pure (Ok b"") else files.read (dir ++ b"/" ++ e.name) fs
                others <- read_each dir rest fs
                match (one, others)
                    (Ok x, Ok xs) -> pure (Ok (x :: xs))
                    (Err e, _)    -> pure (Err e)
                    (_, Err e)    -> pure (Err e)
```

## Processes

`std.proc` runs other programs with a `Proc`:

- `proc.exec program args p` runs a program with this program's standard streams and gives its exit code.
- `proc.run program args input p` gives it `input` on standard input and gives its exit code and everything it wrote, as an `Output`.
- `proc.spawn program args streams p` starts it and gives a `Spawned streams`: the `Child`, and for each of its three streams declared `Pipe` a `File` for this program's end. The types of those fields are computed from `streams` (`pipe_end Pipe` is `File`, any other is `Unit`), so a program gets a file exactly for each stream it piped, and must close each.
- `proc.wait child` consumes the `Child` and gives its exit code. `proc.killer child` gives a `Killer`, an ordinary value that can end the child from elsewhere.

```checkers,no_run
import std.io (Io)
import std.proc (Spawned, Streams, Pipe, Inherit, Discard)
import std.proc
import std.system (Proc)
import std.files (IoError)
import std.files

fn listing p -> r : p~Proc, r~Io (Result IoError Bytes)
    do
        spawned <- proc.spawn b"ls" [] (Streams Discard Pipe Inherit) p
        match spawned
            Ok (Spawned child () out ()) ->
                do
                    (text, out) <- files.read_rest out
                    files.close out
                    proc.wait child
                    pure text
            Err e                        -> pure (Err e)
```

## Network

`std.net` gives TCP connections with a `Net`, in the same way: a `Listener` and a `Conn` are resources, each operation gives the socket back with its result, and `close_listener` and `close` release them. Every failure is a `NetError` the program handles, running out of descriptors (`Exhausted`) included, and the socket comes back with it, still usable.

- `net.listen addr opts n` listens on a `SocketAddr` (an `Ip` and a port; port 0 asks the system for one, which `net.local` tells). `net.accept l` waits for the next connection and gives it as an `Accepted`, with the peer's address.
- `net.connect addr until n` connects, waiting up to `until`; `net.dial host port until n` resolves a name and tries its addresses in turn.
- `net.read_some max c` gives at most `max` bytes, waiting until at least one is there; empty only once the peer has finished sending. `net.write b c` writes all of `b`, waiting while the peer isn't taking it. `net.shutdown_write c` tells the peer this side has finished.
- A connection holds **deadlines**, absolute `Instant`s: `net.with_deadlines (Deadlines read write) c`. A read or write once its deadline has passed, or one that would wait past it, gives `Err TimedOut` and the connection back, still usable.
- `net.stopper l` (or `net.conn_stopper c`) gives a `Stopper`, an ordinary value: `net.stop s`, from any behaviour, ends the wait in progress with `Err Stopped`, and every later one.

A waiting `accept`, read or write parks its behaviour and holds no thread, so a server forks a behaviour for each connection and goes straight back to `accept`:

```checkers,no_run
import std.io (Io)
import std.net (Accepted, Conn, Listener)
import std.net
import std.future
import std.cown (Sched)

partial fn serve l handle sched -> r : l~Listener, handle~(Conn -> Io Unit), sched~Sched, r~Io Unit
    do
        (got, l) <- net.accept l
        match got
            Ok (Accepted conn _) ->
                do
                    _ <- future.fork sched (handle conn)
                    serve l handle sched
            Err Stopped          ->
                do
                    _ <- net.close_listener l
                    pure ()
            Err _                -> serve l handle sched
```

Addresses are data: `parse_ip b"fe80::1%3"` reads one, `display` writes it as RFC 5952 does (`2001:db8::1`), and the standard library proves that `parse_ip` reads back what `display` writes.
