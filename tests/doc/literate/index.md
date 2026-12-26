# Literate pages

Links name symbols: [std.collection.list.sort], [`list.sort`] through the hidden import
below, [Option] and [Some] from the prelude, and [`Error.pos`], a field.
[std.collection.list.merge_by] isn't exported, [nothing.here] isn't anything, and
[x, y] and [0] are only text. A definition wins: [sort].

[sort]: https://example.com/sort

```checkers
#! import std.collection.list
#! import std.json (Error)
```

A block with `main` runs, and its output follows it:

```checkers
module hello

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line "hello from a block" sys.term
        pure Success
```

A block without a `module` line gets a hidden one; `#!` lines are compiled but
not shown:

```
#! import std.collection.list
lemma list_length
    ensures len [1, 2, 3] == 3
```

```checkers,compile_fail,E0450
module wrong

fn last xs -> x : xs~Bytes, x~U8
    xs[len xs - 1]
```

Warnings: a block that compiles though it shouldn't, one that fails with
another error than it says, one with an error, and one whose `main` fails.

```checkers,compile_fail
module fine

lemma one_plus_one
    ensures 1 + 1 == 2
```

```checkers,compile_fail,E0201
module other

fn f x -> y : x~Nat, y~Nat
    x - 1
```

```checkers
module broken

fn f x -> y : x~Nat, y~Nat
    "no"
```

```checkers
module failing

import std.system (System, ExitCode, Failure)
import std.io (Io)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    pure (Failure 3)
```

```checkers,no_run
module waits

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.terminal

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        line <- terminal.read_line sys.term
        match line
            Ok (Some l) ->
                do
                    terminal.write_bytes l sys.term
                    pure Success
            _           -> pure (Failure 1)
```

```checkers,ignore
fn only a signature -> r : r~Nat
```

```sh
checkers site docs -o out
```

| Attribute | Meaning |
|---|---|
| `compile_fail` | must not compile |
| `no_run` | compiled, not run |
