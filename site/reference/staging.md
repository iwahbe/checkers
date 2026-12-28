# Staging

Part of a program runs while it is compiled. Every computation whose inputs are known when compiling is done then, in every build: a call with some of its arguments known runs the code that depends only on them, choosing branches and unrolling recursion, and what is left is ordinary run-time code. A format string, a table, a parser's grammar can be turned into code this way, with no interpretation left at run time. Nothing in the program marks what is known: it is whatever the compiler can compute.

```checkers
fn power n x -> y : n~Nat, x~Int, y~Int
    decreasing n
    if n == 0 then 1 else x * power (n - 1) x

fn cube x -> y : x~Int, y~Int
    power 3 x               # compiled as x * (x * (x * 1))

lemma cube_of_two
    ensures cube 2 == 8
```

**What is known when compiling:** a literal, a constant whose value is known, and a call of functions that always end (not `partial`) on known values; an `if` or `match` on a known value is its branch, a field of a known record is known, and so is a constructor of known fields. Pure values can be known: numbers, `Bool`, `Char`, `String`, `Bytes`, enums, records, lists, arrays and tuples of these, and functions. Compile time runs no action, so it can't read files, the clock or the environment: a known value may be an action, kept to be run when the program runs. A call of `std.hint.blackbox` is never known.

## Calls with known arguments

A function called with some arguments known gets a copy of its code with those values put in, and the code using them is computed. One copy serves every call with the same values. Each argument known only at run time is evaluated once, in order, as for any call.

Recursion on known values **unrolls** when the values show that it ends: where the function has a `decreasing` measure that the known values compute, when the measure is smaller at the next step; otherwise when the known values get smaller by `size` ([Termination](termination.md)), and none gets larger. `power 3 x` above unrolls to three multiplications. Unrolling is done by a release build (`ckc build --release`, and `ckc stage`); a development build doesn't unroll, so it compiles fast. A recursion that ends on values known only at run time doesn't unroll: a known value that changes at each step stays a value the function computes, and the function loops as written.

```checkers
fn walk k src i -> n : k~Nat, src~Bytes, i~Nat, i <= len src, n~Nat
    decreasing len src - i
    if i == len src then k else walk (k + 1) src (i + 1)

fn count src -> n : src~Bytes, n~Nat
    walk 0 src 0            # `walk` loops: it ends on `i`, which `src` decides
```

## Failures

An operation found to fail while compiling (a division by zero, say, its values known) is an error, E0273, at the operation, with the error it would give when the program runs. `ckc check` and `ckc build` (so `checkers run`) both report it. Only a program whose proofs use an `admit` can have one, since every operation that could fail is otherwise proved not to ([Execution](execution.md)).

## Proofs

A function is proved once, with its parameters unknown, so its proofs hold for every copy made for known values; copies aren't proved again.

## Types computed at compile time

A known argument may decide the type of the call. Here `go`'s list of pieces decides how many arguments it takes, and of which types: `go [Str, Text " is ", Num] ""` is a `String -> Int -> String`.

```checkers
import std.string (display)

enum Piece
    Text s : s~String
    Str
    Num

fn format_type ps -> t : ps~List Piece, t~Type
    match ps
        []             -> String
        Text _ :: rest -> format_type rest
        Str :: rest    -> String -> format_type rest
        Num :: rest    -> Int -> format_type rest

fn go ps acc -> f : ps~List Piece, acc~String, f~format_type ps
    match ps
        []             -> acc
        Text t :: rest -> go rest (acc ++ t)
        Str :: rest    -> \x -> go rest (acc ++ x)
        Num :: rest    -> \n -> go rest (acc ++ display n [])

fn greet name age -> s : name~String, age~Int, s~String
    go [Str, Text " is ", Num, Text " years old"] "" name age

lemma greet_fills_format
    ensures greet "Ada" 36 == "Ada is 36 years old"
```

The type checker computes such types by evaluating the functions in them, so those functions must be visible where the type is used: in the same module, or exported `transparent` ([Modules](modules.md#sealing)). The standard library's `string.bytes` and `utf8.encode` compute on literals there.

Where the value a type is computed from is a variable (a parameter, say), the type can't be computed, and a type mismatch says which variable it depends on. When that variable has few values (a `Bool`, an enum), `match` on it, so that in each arm it is known; when it has many (a `String`), pass a literal or a constant.

## Seeing the result

`ckc stage FILE.ck` prints each function of the file as it is compiled, with what is known computed, followed by the copies made for known arguments, each named by its function and the values put in (`power[n = 2]`).
