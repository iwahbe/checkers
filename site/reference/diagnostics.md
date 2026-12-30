# Diagnostics

Every error and warning the compiler reports has a code. Errors stop a program from being run or built; warnings don't (`--deny-warnings` makes them errors). A diagnostic points at the code it is about, and most say what to do in a `help:` line.

Codes are never reused: a code whose rule is withdrawn is retired, not given a new meaning.

**Checking past errors.** An error doesn't stop the check. After a syntax error, every declaration that could be parsed is still checked; a function whose body couldn't be parsed keeps its signature, so its callers are checked against it. A declaration with errors gets no proofs, and an obligation or lemma with no parameters that mentions one is set aside rather than reported, since it would only repeat the error. Everything else is proved and run, so one mistake doesn't hide the rest.

**Unknown types in messages.** A type the checker hasn't worked out is shown as `_`, or, when it stands for a function's type parameter, as that parameter's name after `?` (`List ?a`), with a note saying whose parameter it is.

## Lexical structure and layout

| Code | Meaning |
|---|---|
| `E0001` | a malformed token: a tab in indentation, an unterminated literal, a bad escape, an invalid number, an unexpected character |
| `E0002` | the file's first line is indented |
| `E0003` | a line returns to an indentation no enclosing block used |
| `E0004` | a bracket is never closed (found at a line that starts a declaration or statement) |
| `E0005` | a `}` in a template that closes no hole (write `}}`) |
| `E0006` | a template's hole still open at the end of the line |

## Syntax

| Code | Meaning |
|---|---|
| `E0100` | the parser expected something else here |
| `E0101` | the file doesn't start with `module name` |
| `E0102` | an indented block where none can start |
| `E0103` | an import after a declaration |
| `E0104` | `export abstract` on something other than an `enum` or `record` |
| `E0105` | `export transparent` on something other than a `fn`, or `transparent` on a class's function without a default |
| `E0106` | a type alias whose first constraint isn't a typing such as `n~Nat` |
| `E0108` | a multi-line `if` without `else` |
| `E0109` | chained comparisons, `a < b < c` |
| `E0110` | `_` outside a pattern |
| `E0112` | `when` without `using` and a scheduler |
| `E0115` | `par` without a tuple of two or more |
| `E0120` | `export` or `internal` on an instance |
| `E0121` | a class's lemma with a proof, or an instance's lemma with a statement |
| `E0122` | a keyword where a name belongs |
| `E0123` | `ghost`, or `own` other than on a function type's parameter, written inside a type |
| `E0124` | a class's type with parameters (`type Elem b`) |
| `E0125` | a block (`match`, `when`, `do`, a multi-line `if`, `let`) inside brackets, where lines continue |
| `E0126` | a `forall` clause that mentions none of its variables, before any clause but their types, so the `forall` would have no conclusion |
| `E0127` | `<-` outside a `do` block |
| `E0128` | a `do` block that ends with a bind |
| `E0129` | a declaration both `export` and `internal` |
| `E0130` | a `test` without a result (`-> r`) |
| `E0131` | a `test` written `export` or `internal`: no code can call a test |
| `E0132` | an import with both a list and `as` after it: a list brings no qualifier to rename |
| `E0133` | a name given to an import with `as` that isn't capitalised as the name is |

## Names and types

| Code | Meaning |
|---|---|
| `E0201` | a type mismatch |
| `E0202` | a value where a type is expected |
| `E0203` | a parameter's type can't be inferred; give it a constraint |
| `E0204` | an unknown name |
| `E0205` | too many arguments: applying something that isn't a function |
| `E0206` | a module, class or type has no export, member or constructor of that name |
| `E0207` | a record has no field of that name, or the value isn't a record |
| `E0208` | a literal in a standard-library module whose type's module that module doesn't import (never reported outside the standard library) |
| `E0210` | an operator applied to a type it doesn't work on |
| `E0212` | `auto` or `admit` outside a proof |
| `E0213` | a module used as a value |
| `E0214` | `len` not applied to an argument |
| `E0215` | a line whose value would be thrown away (only a `Unit` may stand alone; an action is run by a `do` block's line) |
| `E0220` | no standard-library module of that name |
| `E0221` | an import list names something the module doesn't export |
| `E0222` | an import cycle |
| `E0223` | a file's `module` line doesn't match its path |
| `E0225` | a declaration's head depends on itself |
| `E0226` | two imports with the same qualifier |
| `E0227` | an import from a package that isn't a declared dependency |
| `E0228` | two imports that bring in one name for different declarations |
| `E0235` | a `do` block's line that isn't a computation of the block's monad, or a `do` block where no computation is expected |
| `E0236` | a type that holds types would have to hold itself |
| `E0240` | a `match`, or a pattern, doesn't cover a case that can occur |
| `E0241` | a constructor of another type in a pattern |
| `E0242` | a constructor pattern with the wrong number of fields |
| `E0243` | a record pattern names a field the record doesn't have |
| `E0244` | an unknown constructor in a pattern |
| `E0246` | a tuple pattern of the wrong size |
| `E0247` | building, matching or reading the fields of an abstract type outside its module |
| `E0248` | a `match` on a type other than a list that takes it apart both with `[]` or `::` and with its constructors |
| `E0260` | a lemma with no parameters is false: running it gave `False` |
| `E0261` | a lemma with no parameters stopped with a run-time error while running |
| `E0262` | a value inside a type would have to be of a class's type of its own (`List Int` as `List (Encoding.Unit s)`) |
| `E0263` | `==` or `!=` on values that may not compare: functions, values that may contain them, a type without `Eq` |
| `E0273` | an operation that fails when it runs, its values known when compiling (possible only in a program that relies on an `admit`) |
| `E0280` | an instance of something that isn't a class |
| `E0281` | an instance for a type that isn't a type constructor applied to distinct variables |
| `E0282` | an instance outside the package of its class and of its types (or with a type variable before its package's type) |
| `E0283` | two instances of a class that can match the same types |
| `E0284` | no instance of a class for a type |
| `E0285` | which instance to use can't be decided: the type isn't known there |
| `E0286` | an instance for a type of the wrong kind |
| `E0287` | a class used as a value |
| `E0289` | `forall` outside a named precondition, a postcondition or a lemma's `ensures`, or in a negative place; one in a postcondition with a variable that nothing reads the result at |
| `E0290` | `have` with the wrong number of values for a `forall`'s variables |
| `E0291` | a class's type (`C.Name`) without the types it is for |
| `E0292` | an instance without a type for each of its class's parameters |
| `E0293` | a value shown by a type that isn't known when the program is compiled (it depends on a value known only when the program runs, or holds a field computed from a ghost field) |
| `E0294` | a type equation a use doesn't meet (`first_byte` needs `Seq.Elem s == U8`, but `s` is `String`), a constructor that builds another type than expected, or a type written with arguments its header's equation doesn't hold of |
| `E0295` | a type equation that makes a type contain itself (`t == List t`) |
| `E0296` | a type equation that mentions the result: it can only be assumed, not promised |
| `E0297` | an import of a module that gives the importing module nothing: no declaration it can see, and no instance |
| `E0299` | two re-exports of one name that are different declarations |

## Termination

| Code | Meaning |
|---|---|
| `E0301` | no measure shows the recursion ends |
| `E0302` | a function that isn't `partial`, a type, a proof or a `par` component calls a `partial` one |
| `E0303` | a function with `decreasing` used as a value in its own recursion |
| `E0304` | functions that call each other where a part of one's measure is a size and the same part of another's a number |

## Declarations

| Code | Meaning |
|---|---|
| `E0350` | a name declared twice in a module or class, or declared by a module that re-exports it |
| `E0351` | a type alias constraint after the first that isn't a predicate |
| `E0352` | a constructor field without a type |
| `E0353` | a constructor's constraint gives a type to a name that isn't its field |
| `E0354` | a type occurring negatively in its own constructors, or a recursive type as the argument of a type constructor parameter whose kind isn't marked `+` |
| `E0355` | a constraint gives a type to a name that isn't a parameter or the result (a type's header: one of its parameters) |
| `E0356` | `__builtin` or `__resource` outside the standard library |
| `E0357` | a lemma's `let` binding more than a name |
| `E0358` | `own` on a type that can't be a resource |
| `E0359` | an abstract type's polarity mark contradicted by its fields |
| `E0360` | a polarity mark on a type that isn't abstract, or on a function type that isn't a kind |
| `E0361` | a standard-library builtin the runtime doesn't implement |
| `E0362` | a class function without a type for each parameter and its result |
| `E0363` | an instance member the class doesn't have |
| `E0364` | an instance missing one of the class's functions or types that the class gives no default for |
| `E0365` | an instance member with other parameters than the class's, or a signature of its own whose types aren't the class's, up to refinement |
| `E0366` | `main`'s signature isn't `args~List Bytes, sys~System, code~Io ExitCode` |
| `E0367` | a recursive type has no values: every constructor needs a value of the type |
| `E0368` | a function or lemma of a class whose parameters' types don't mention one of the class's parameters, and which doesn't take it explicitly (`t~ghost Type`, `f~ghost (Type -> Type)` for a type constructor) |
| `E0369` | a class's function or lemma with a parameter, or a result, named like the class's parameter (except a `ghost` parameter at a kind, `ghost Type` or `ghost (Type -> Type)`, which is the class's parameter passed explicitly) |
| `E0370` | a constraint on a class's type that isn't a clause of the type itself (`Ord Item`) or a predicate on one named value of it (`u~Unit, …`) |
| `E0371` | an instance function's own signature that doesn't refine the class's: a precondition the class's don't imply, or a postcondition of the class's it doesn't promise |
| `E0372` | typings of one name that don't combine: their base types differ (`x~Int, x~Bool`), or one has a refinement inside it and they aren't the same type (`xs~List Int, xs~List Nat`) |
| `E0373` | a class clause in a type's header whose types mention none of the type's parameters (`record Box a : Ord Int`) |
| `E0374` | a declaration's interface names a declaration less visible than it: an `export fn` whose signature names a private type, a precondition calling a private function, an exported record's field of an `internal` type; an `internal` declaration re-exported to every importer whose signature names another that isn't exported |
| `E0375` | a class that holds itself through the clauses on its parameters (`class Left a : Right a` with `class Right a : Left a`, or `class Selfish a : Selfish a`) |
| `E0376` | a class's function or lemma taking the class's parameter at another kind than its own: as a `ghost Type` when the class applies it to types (`f` in `f a`), so it isn't a `Type`, or a `Type` as `ghost (Type -> Type)` |
| `E0377` | a `proof` on a lemma with no parameters that is run: it would never be used |
| `E0378` | a test's input whose values a run can't make: an abstract type, a function, a type parameter, a `ghost` input or field, a constructor with a type equation, or a type holding one of these |
| `E0379` | a test's precondition that can't run (`forall`) |
| `E0380` | a test that states nothing of its result: no postcondition, and no refinement of its result's type |
| `E0381` | a test's postcondition with a `forall`; a refinement in a test's result type that no run can check: inside a function type or an abstract type, of a `ghost` value, or with `forall`; also where a field of the type puts it there (`Fun Nat`, with a field `f~(Int -> a)`) |
| `E0382` | a type constructor that doesn't keep a mark of the kind it is given for: `Takes`, with a field `run~(a -> Nat)`, for `f~(+Type -> Type)` |

## Usage: resources and `ghost`

| Code | Meaning |
|---|---|
| `E0401` | a resource used zero times or more than once, captured by a closure or an action that may be used more than once, held across a `do` block's line outside `Io`, given to a constructor's field whose type the type built doesn't mention, given to a type parameter that no `own` parameter mentions, or given by an instance for a class's type |
| `E0402` | a resource used on some paths and not others |
| `E0403` | a `ghost` value used in code that runs |
| `E0404` | a resource dropped by `_` or by a record pattern |
| `E0405` | a resource put in a cown |
| `E0406` | reading a field would drop a resource in another field |
| `E0407` | indexing an array of resources |
| `E0408` | a `match` guard that uses a resource |
| `E0410` | `ghost` or `own` where it does nothing: on a type's parameter, a function's result, a lemma's parameter that takes no type, or an alias's binder |

## Proofs

| Code | Meaning |
|---|---|
| `E0450` | an obligation that couldn't be proved, with a counterexample when there is one |
| `E0451` | an obligation outside what the prover handles |
| `E0454` | `have` of a lemma without all its arguments |
| `E0455` | a release build of a program that relies on an `admit` |
| `E0456` | a class used at a refinement alias, whose instance (the type the alias stands for) isn't shown to give values of the alias: a result, or a value it passes to a function parameter |
| `E0457` | conditions that can never all hold: a function's or lemma's preconditions, a type's conditions on its parameters, a constructor's invariants, an alias's predicates, the predicates on a class's type |
| `E0459` | a proof, or a branch of one, that ends in a value, which proves nothing |

## Warnings

| Code | Meaning |
|---|---|
| `W001` | a type or constructor name that isn't `UpperCamelCase` |
| `W002` | a function, variable, field or module name that isn't `lower_snake_case` |
| `W003` | a constant name that isn't `SCREAMING_SNAKE_CASE` |
| `W010` | `own` on a type that is a resource anyway |
| `W011` | a `match` on `Seq.uncons xs` that `match xs` with `[]` and `x :: rest` can write |
| `W020` | a declaration nothing reachable uses |
| `W021` | a `match` arm earlier arms already cover |
| `W022` | an arm or branch no value reaches: the facts there contradict each other |
| `W023` | a constructor nothing reachable builds |
| `W024` | a field nothing reachable reads |
| `W025` | an `instance Eq` for a type that isn't abstract: its fields already give it `Eq` |
| `W030` | a documentation link that names nothing |
| `W031` | a documentation link to something that isn't exported |
| `W032` | a diagnostic in a documentation code block |
| `W033` | a `compile_fail` block that compiles, or fails with another error |
| `W034` | a documentation block whose `main` doesn't exit with `Success` |

`W020` to `W024` aren't reported for the standard library or a package's dependencies. What counts as reachable: from `main` in a program; from the exports in a library; and, in both, from every lemma and instance. A module with neither `main` nor exports has every declaration counted as used.
