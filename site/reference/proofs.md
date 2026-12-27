# Proofs

The compiler proves a program's conditions before it runs: every index in bounds, every `Nat` subtraction non-negative, every divisor non-zero, every precondition at every call, every postcondition, every invariant. Each such condition is an **obligation**. The compiler hands it to the Z3 theorem prover, together with the facts known where it arises; a program with an obligation that can't be proved doesn't compile. Where Z3 needs help, the program says what to use: a fact (`have`), or a lemma proved separately.

## Obligations

| Obligation | Where it arises | What must hold |
|---|---|---|
| precondition | each call of a function with preconditions | the preconditions, with the arguments in place of the parameters |
| postcondition | each value a function body can return | the postconditions, with that value as the result |
| invariant | each constructor application | the constructor's predicates, and its fields' refinements |
| refinement | a value used where a refined type is expected (a `U8`, `Big`, an element of a `List Small`) | the refinement's predicates, of the value |
| weakened refinement | a value of a refined type used at a weaker one inside another type ([Types](types.md#refinements-inside-types)) | the found predicates imply the expected ones |
| function value | a function passed where a refined function type is expected | the expected precondition implies the function's, and its postcondition the expected one |
| `Nat` subtraction | `a - b` on `Nat`s | `a >= b` |
| division | `a / b`, `a % b` | `b != 0` |
| index | `a[i]` | `i < len a` |
| termination | each recursive call ([Termination](termination.md)) | the measure gets smaller |
| case left out | each case a `match` doesn't handle ([Patterns](patterns.md#which-cases-a-match-covers)) | the case can't occur |
| cown invariant | each value a behaviour hands back to a cown of a refined type ([Concurrency](concurrency.md#invariants)) | the refinement |
| lemma | a lemma without a proof (but one with no parameters that runs), or `auto` in a proof | its conclusion, or the goal |
| `have e` | a `have` of a `Bool` | `e` |
| a proof for another | a proof of `P` where a proof of `Q` is wanted | `P` implies `Q` |

A lemma with no parameters is not proved but run ([Lemmas with no parameters](#lemmas-with-no-parameters)).

Each obligation is reported at its own place. When one fails, E0450 shows what couldn't be proved, the facts it was proved from, and, when Z3 finds one, a **counterexample**: values of the variables that satisfy every fact and break the obligation.

```checkers,compile_fail,E0450
fn last xs -> x : xs~Bytes, x~U8
    xs[len xs - 1]
```

## Facts in scope

At each point of a function, the prover may assume:

- the function's **preconditions**;
- each variable's **type**: `n >= 0` for a `Nat`, `n < 256` for a `U8`, the predicates of any refinement, and the invariants of a value's constructor, with its type's value parameters filled in;
- the **definition** of each `let`-bound variable;
- the **path conditions**: the condition of each enclosing `if` (true in its `then`, false in its `else`), the left operand of an enclosing `and`, `or` or `implies` when the right one is evaluated, and in a `match` arm the equation of the arm's pattern (`xs == y :: rest`), the invariants of the constructor matched, the guard, and the failure of the earlier arms;
- each fact added with `have`, and the conclusion of each lemma brought in with `have`;
- the **postconditions** of every function called in the obligation or in these facts, at the arguments it is called with. This includes a recursive call of the function being checked, which is how a recursive function proves its own postcondition ([Induction](#induction)).

```checkers
fn max_of xs -> m : xs~List Int, xs != [], m~Int
    match xs
        [x]       -> x
        x :: rest -> if x > max_of rest then x else max_of rest
```

## What the prover knows

**Functions of the same module** are known by their definitions: Z3 unfolds a function's body where a proof needs it, so a postcondition can be proved by computing. A recursive definition is unfolded only where its recursion is known to end.

**Functions of other modules** are sealed ([Modules](modules.md#sealing)): Z3 knows only their postconditions. A library therefore exports, as postconditions and lemmas, the facts its users need. A function exported `transparent` is known by its definition everywhere. A call of another module's function whose value is known at compile time (`count 7 (array.repeat 256 7)`) is known by that value, as a fact: the call's value, never the function's body.

**Actions** are values the prover knows nothing about but their types ([Actions](effects.md#actions)). Every call is a function of its arguments, so the same call is the same action wherever it is written; what running it gives is the variable a `do` block's line binds, a value of its own, known only by the refinements of the action's type. Two lines read from the terminal, or two new cowns, are never known to be equal. `pure` and `bind` obey the monad laws, which the prover takes as axioms.

**Constants** are known by their value. A constant array's length and elements are known as facts.

**Values.** Numbers are Z3's integers; `String`s are sequences of their characters, so `len` and `++` are exact, and `s.bytes` is a function of them that Z3 knows as UTF-8; `Array`s and `Bytes` are sequences; enums, records, lists and tuples are datatypes; function values are functions Z3 can apply, and a lambda is known by its body.

**Outside what Z3 handles**: what behaviours and futures do (`when`, `fork`, `join`) and polymorphic function values. An obligation that needs one is E0451; state what is needed as a lemma instead.

Z3 is limited by an amount of work, not by time, so whether an obligation is proved doesn't depend on the machine; and its answers are cached, so checking unchanged code again is fast.

## `have`

```text
stmt ::= 'have' expr
       | 'have' lname '~' type
```

`have` takes a constraint and makes it a fact, in a function body or a proof. It has no effect when the program runs.

- **`have e`**, `e` a `Bool` (`have n < 19`, `have sorted xs`): `e` is an obligation, proved from the facts so far, and then a fact.
- **`have l a b`**, `l` a lemma applied to all its arguments (E0454 otherwise): the lemma's preconditions at those arguments are obligations, and its conclusion at them is a fact.
- **`have p`**, `p` any other proof (a variable that holds one, `f a` where `f` is a lemma held in a variable): what it proves is a fact.
- **`have x~T`**, `x` a variable in scope: `x` is checked against `T`. What is still unknown of `x`'s type is settled by it, a different type is E0201, and a refinement it adds is an obligation and then facts.

`have x~T` is how a `let`'s type is given. A number literal's type is decided only at the end of its declaration, so a later `have` is in time: here it makes `y - 7` an `Int` subtraction, where a `Nat` one couldn't be proved.

```checkers
type Percent = n~Nat, n <= 100

fn below x -> r : x~Int, r~Int
    let y = 5
    have y~Int
    y - 7 + x

fn double p -> q : p~Nat, p <= 50, q~Percent
    let d = p * 2
    have d~Percent
    d
```

`have` is how a proof points Z3 at what it needs: Z3 isn't given every lemma, only those a `have` names.

```checkers
import std.collection.list (perm, perm_middle)

# `perm_middle`, a lemma of `std.collection.list`: moving an element to the front gives
# a permutation.
fn moved xs y ys -> b : xs~List Int, y~Int, ys~List Int, b~Bool, b
    have perm_middle xs y ys
    perm (xs ++ (y :: ys)) (y :: (xs ++ ys))
```

## Lemmas

```text
lemma ::= 'lemma' lname { lname } [ ':' constraints ] NL INDENT
          { 'let' pattern '=' expr NL } 'ensures' expr NL
          [ 'proof' NL INDENT [ 'decreasing' expr NL ] block DEDENT ] DEDENT
```

A lemma states a fact for all values of its parameters that satisfy its preconditions: its conclusion follows `ensures`. `let` lines before `ensures` name parts of the statement. Without a `proof`, Z3 proves the conclusion from the preconditions. A lemma is used with `have`, and is erased: it never runs.

```checkers
fn double n -> m : n~Nat, m~Nat
    n + n

lemma double_even n : n~Nat
    ensures double n % 2 == 0
```

### Lemmas with no parameters

A lemma with no parameters states a fact about values the compiler knows. When its statement can run, it is decided by running it when the module is compiled, never by the prover: it holds if it gives `True`. If it gives `False`, the program doesn't compile (E0260), and the error shows the two sides of a comparison:

```checkers,compile_fail,E0260
fn double x -> y : x~Int, y~Int
    x + x

lemma doubles_two
    ensures double 2 == 5
```

```text
error[E0260]: lemma `doubles_two` is false
 --> doubles.ck:5:13
  |
5 |     ensures double 2 == 5
  |             ^^^^^^^^^^^^^ evaluates to `False`
  = note: left side:  `4`
  = note: right side: `5`
```

A run-time error while running it, such as a division by zero, is E0261. Running it gets no capabilities and runs no action, so it can't have effects; it runs only code whose obligations are proved, and calls only functions that end. Such a lemma takes no `proof`: one written for it would never be used, and is an error (E0377).

A type nothing in the statement fixes may be any type, and the statement must hold whatever it is. `len (array.concat []) == 0` does, and `debug (array.concat []) == "[]"` too. Where running the statement would show or measure (`size`) a value by such a type, running it decides nothing: it is proved instead, and is an error (E0450) if it can't be. To fix a type, write it with `the`:

```checkers
module shown

import std.collection.array
import std.string (debug)

lemma no_elements
    ensures len (array.concat []) == 0

lemma shown_at_int
    ensures debug (the (Array Int) (array.concat [])) == "[]"
```

Where nothing fixes a type, running the statement may not decide it, so there a `proof` may be written, and is used.

A statement that can't run is proved, as any lemma's is: one with a `forall`, one comparing functions with `==`, or one reading a `ghost` field, which doesn't exist when the program runs.

```checkers
lemma all_naturals
    ensures forall n : n~Nat, n + 1 > 0
```

**Proofs.** A `proof` block is code that is checked but never run: its statements are `have`s and `let`s, and `match` and `if` split the proof into cases, each proved separately. The block's last line, in each case, is `auto` (prove the goal from the facts), `admit` (assume it, without a proof), a `have`, after which the goal is proved as by `auto`, or a proof of the goal, such as a lemma's call.

A proof is a value, and its type says what it proves: a call of a lemma that ensures `n + 0 == n` is a `Proof (n + 0 == n)`. Messages show the type, but a program can't write it. A proof passes for a proof of anything that what it proves implies, with the facts in scope (E0450 otherwise). A value of another type, such as `()`, proves nothing, and is a type mismatch (E0201).

```checkers
lemma positive n : n~Nat, n > 0
    ensures n >= 1

lemma weaker n : n~Nat, n > 5
    ensures n > 0
    proof
        positive n
```

A proof can be held in a `let` or in another value, and passed to a generic function. A lemma without its arguments is a function that gives a proof. What a proof says is a fact only after `have`, and nothing but `auto`, `admit` and a lemma's call makes one. In a program that runs, a proof is erased: a lemma's arguments are never evaluated.

### Induction

A lemma that uses itself is a proof by induction: the recursive `have` gives the conclusion for a smaller argument. Like a recursive function it must terminate, so the argument must be structurally smaller, or a measure, given with `decreasing` or guessed, must get smaller ([Termination](termination.md#lemmas)).

```checkers
fn sum xs -> n : xs~List Nat, n~Nat
    match xs
        []        -> 0
        x :: rest -> x + sum rest

lemma sum_append xs ys : xs~List Nat, ys~List Nat
    ensures sum (xs ++ ys) == sum xs + sum ys
    proof
        match xs
            []        -> auto
            _ :: rest -> have sum_append rest ys
```

A recursive function proves its postcondition the same way: each recursive call may assume the postcondition for its arguments.

## `forall`

```text
constraint ::= lname ':' expr
expr       ::= 'forall' lname { lname } ':' constraints
```

A precondition may be named, `name: e`, and then a named precondition may state something of all values: `forall x y : x~a, y~a, le x y or le y x`. Its clauses are typings for its variables, then the predicates that follow and mention one of them; the last is its conclusion. A predicate that mentions none of them ends the `forall`, so one that comes right after the typings is an error (E0126): write it into the conclusion, `p implies …`, or make it a precondition of its own. A `forall` may appear only in a named precondition, a function's postcondition or a lemma's `ensures` (E0289), in a positive place: the whole condition, a side of `and` or `or`, the right side of `implies`, or another `forall`'s conclusion.

- **At a call**, a precondition's is an obligation, proved for fresh, arbitrary values of its variables.
- **In the body**, a precondition's is not given to Z3 as it stands. `have name a b` gives what it says of the values `a`, `b`, filled in for its variables left to right (E0290 if the count doesn't match).
- **A lemma** may conclude a `forall`. In its `proof` the variables are in scope by name and the premises are facts. `have l x` with the lemma's own arguments brings the `forall` into scope; adding values for its variables fills them in.

```checkers
fn max_by le x y -> r : le~(a -> a -> Bool), x~a, y~a,
                        total: forall p q : p~a, q~a, le p q or le q p,
                        r~a, le x r, le y r
    have total x y
    have total x x
    have total y y
    if le x y then y else x

lemma max_by_picks_larger
    ensures max_by (\a b -> a <= b) 3 5 == 5
```

A function may also promise a `forall`, in a postcondition. It is proved as a lemma's is, and a caller has it with nothing written, at each value it reads the result at:

```checkers
import std.collection.array

fn clear xs i -> r : xs~Array Int, i~Nat, i < len xs, r~Array Int, len r == len xs,
                     r[i] == 0, forall j : j~Nat, j < len xs, j != i, r[j] == xs[j]
    array.set xs i 0

lemma keeps_the_others xs : xs~Array Int, len xs > 5
    ensures (clear xs 2)[4] == xs[4]
```

- **A read** is an index, a call or a field that has both the result and the variable: `r[j]`, `lookup j r`. One at something computed from the variable, `r[j - 1]`, isn't, though the statement may have those too: `r[j] == r[j - 1] + 1` is used wherever a caller reads `r[j]`.
- **Each variable needs a read** (E0289): no caller could use `forall j : j~Nat, j < n, r > j`. State that as a lemma.
- **A function given as an argument** is known by its type there, which leaves out the `forall`s it promises. A test can't promise one (E0381).

## What proofs rest on

A program's proofs are Z3's and those of evaluating closed values (each lemma with no parameters that runs, and each fact about values known at compile time). Beyond them, they rest on two kinds of fact taken without a proof:

- **`admit`** assumes a goal without proof. It is allowed while developing; `checkers build --release` refuses a program that relies on one (E0455).
- **Axioms** are lemmas of the standard library whose proof is `__builtin`: facts about functions implemented in the runtime, trusted like that code.

What the compiler trusts is its own parts: the parser and type checker, the translation of obligations for Z3, Z3, the code generator and runtime, and the standard library's axioms and builtins.
