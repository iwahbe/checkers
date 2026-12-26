# Modules and packages

## Modules

A file is a module. It starts with a `module` line naming it, then its imports, then its declarations:

```text
file   ::= 'module' qname NL { import NL } { decl }
qname  ::= lname { '.' lname }
```

```checkers
module geometry.area

import std.collection.list

export fn total xs -> n : xs~List Nat, n~Nat
    sum xs

fn sum xs -> n : xs~List Nat, n~Nat
    match xs
        []        -> 0
        x :: rest -> x + sum rest

lemma total_sums_list
    ensures total [1, 2, 3] == len [0, 0, 0, 0, 0, 0]
```

A file without a `module` line is error E0101; an import after a declaration is E0103. A module name is lowercase, its parts separated by `.`. Inside a program, the module `a.b` is the file `a/b.ck` below the program's root directory, and that file must declare `module a.b` (E0223). The root is the directory the module names are relative to: for the file `tools/ck/syntax.ck` declaring `module ck.syntax`, it is `tools/`.

## Imports

```text
import ::= [ 'export' | 'internal' ] 'import' qname [ 'as' lname | '(' [ item { ',' item } ] ')' ]
item   ::= name [ 'as' name ]
```

An import brings in one of two things. Without a list, it brings a **qualifier**, through which the module's exported names are used: the last part of the module's name, or the name after `as`. With a list, it brings exactly the names in the list, each by its own name or the one after `as`, and no qualifier. A module that wants both writes two lines.

```checkers
import std.collection.list                        # list.map
import std.string as str                          # str.concat
import std.files                                  # files.read
import std.files (Fs, IoError as FileError)       # Fs, and IoError by the name FileError

fn count xs -> n : xs~List String, n~Nat
    len xs

lemma str_concat_joins
    ensures str.concat ["a", "b"] == "ab"
```

**Where a module comes from** is decided by the first part of its name:

1. `std`: the standard library (`import std.collection.list`);
2. the name of a dependency of the package ([Packages](#packages)): that package's module;
3. otherwise a module of this program or package, from its file.

An unknown standard-library module is E0220; a package that isn't a declared dependency is E0227; a module that imports itself, directly or through others, is E0222. Two imports with the same qualifier are E0226; give one of them `as`. Two imports that bring in one name for different declarations are E0228, whichever comes first: give one of them another name with `as`, or use it through its module's name. One declaration imported twice, by two lines or through a module that re-exports it, is no clash.

**Constructors and class members are listed like any other name.** `import std.system (ExitCode)` brings in the type `ExitCode` and none of its constructors, and a class listed brings none of its functions. A dot reaches inside a name, so the type or the class is usually enough: `ExitCode.Success` is a type's constructor, `Display.display` a class's function, and `system.ExitCode.Success` the first through its module. To write a constructor by itself, list it: `import std.system (ExitCode, Success)`. In a pattern no import is needed: a constructor is found by the type of the value it matches. A record's constructor and its type are one name: one entry in a list brings both, and a record is written by that name alone (`Point 1`, `shapes.Point 1`), never as `Point.Point`. Through a dot a name means what it means alone: where a type is expected `shapes.Point` is the type, as `Point` is. A record's fields are always reached with `.field`, so they are never imported.

```checkers
module shape

export enum Shape
    Circle r : r~Nat
    Square w : w~Nat

export transparent fn area s -> n : s~Shape, n~Nat
    match s
        Circle r -> 3 * r * r
        Square w -> w * w
```

```checkers
module drawing

import shape (Shape, Circle, area as area_of)

lemma listed_by_itself
    ensures area_of (Circle 1) == 3

lemma through_its_type
    ensures area_of (Shape.Square 2) == 4
```

```checkers,compile_fail,E0204
module outline

import shape (Shape)

fn unit -> s : s~Shape
    Circle 1
```

The name after `as` is capitalised as the name it replaces is (E0133). A list with `as` after it (`import shape (Shape) as s`) is E0132, since a list brings no qualifier to rename.

**The prelude** is imported into every module without being named: `Int`, `Nat`, `Bool`, `String`, `List`, `Option`, `Result`, the classes `Ord` and `Functor`, and the rest listed in [Types](types.md#the-prelude) and [Classes](classes.md#the-prelude-s-classes). It is what the module `std.prelude` re-exports (`export import`), each name imported as `import std.prelude (Int, …)` would import it, but with no `prelude.` qualifier. The standard library's own modules have no prelude: each imports what it uses, such as `import std.core (List, Option)`.

**Resolving a name.** An unqualified name is looked up in the enclosing scopes (parameters, `let`s, pattern variables), then among the module's own declarations, then among the names its imports bring in unqualified, then in the prelude (a name a module imports itself is that, not the prelude's, so `import std.time (Unit)` makes `Unit` mean a unit of time). A module's own declaration may have the same name as an imported one, and then hides it. A qualified name `q.n` names the export `n` of the module imported as `q`; asking for one it doesn't export is E0206, and naming in an import list one it doesn't export is E0221. Both say so when the module declares the name without exporting it, and within one package suggest marking it `internal` ([Package-internal declarations](#package-internal-declarations)).

## Exports

A declaration is visible outside its module only if it is exported:

```text
decl ::= [ ( 'export' | 'internal' ) [ 'abstract' | 'transparent' ] ] decl_body | check | instance
```

What an importer sees depends on the declaration:

| Declaration | Visible to importers |
|---|---|
| `export fn` | its name and signature: parameters, types, preconditions and postconditions |
| `export transparent fn` | its signature and its body |
| `export enum`, `export record` | the type, its constructors, fields and invariants |
| `export abstract enum`, `export abstract record` | the type's name and parameters only |
| `export type` (an alias), `export let` (a constant) | its definition |
| `export lemma` | its statement, not its proof |
| `export class` | the class and its members |
| `instance` | an instance is never exported (E0120): it is in effect wherever its module is loaded ([Classes](classes.md#coherence)) |

`abstract` applies only to `enum` and `record` (E0104), and `transparent` only to `fn` (E0105). `internal` in place of `export` shows a declaration to its own package only ([Package-internal declarations](#package-internal-declarations)).

### Package-internal declarations

A declaration marked `internal` is visible to the other modules of its package as an `export` declaration is to every importer: they name it through an import (`import shapes.geometry (twice)`, `geometry.twice`), and the table above holds for it. It takes the same modifiers: `internal abstract record`, `internal transparent fn`. Its body is sealed, as an export's is, unless it is `internal transparent`.

Outside its package it is private: another package that names it gets an unknown name, with a note that it is internal to its package. So a package can share a helper among its own modules without making it part of its interface: it isn't documented, and it needn't be kept stable for other packages.

```checkers
module shapes.geometry

internal fn twice x -> y : x~Int, y~Int, y == x + x
    x + x

export fn perimeter w h -> p : w~Int, h~Int, p~Int
    twice w + twice h
```

A program is a package too: its modules are one package, so `internal` shares a declaration among them. A declaration is either `export` or `internal`, never both (E0129). The program's `main` is `export`.

Nothing outside the package uses an `internal` declaration, so the warning about unused code (W020) reports one that nothing in the package uses.

A module whose declarations are all `internal` (or private) gives another package nothing: importing it from there is E0297, with a note that the module is internal to its package, and it is left out wherever modules are listed for other packages (the standard library's modules in E0220's message, import completion, the package's documentation). Its own package imports it as any other module. Importing a module that gives the importing module nothing at all, neither a declaration it can see nor an instance, is E0297 in a package's own modules too.

### Re-exports

`export import m (x, y)` imports as `import m (x, y)` does, and also exports `x` and `y` from the module: whoever imports it gets them as it gets the module's own exports, by name or through its qualifier. `x as y` in the list exports `y`. The list brings and exports exactly its names: a type re-exported gives its constructors through it (`Shape.Circle`), and by themselves only if the list has them. A module that gathers a package's interface from several modules re-exports from each:

```checkers
module circle

export record Circle
    r~Nat

export fn area c -> n : c~Circle, n~Nat, n == 3 * c.r * c.r
    3 * c.r * c.r
```

```checkers
module square

export fn side_area s -> n : s~Nat, n~Nat
    s * s
```

```checkers
module shapes

export import circle (Circle, area)
export import square (side_area)
```

```checkers
module uses_shapes

import shapes (Circle, area)
import shapes

lemma circle_area_imported
    ensures area (Circle 2) == 12
lemma side_area_qualified
    ensures shapes.side_area 3 == 9
```

A re-export is the declaration itself, not a copy: it is sealed or `transparent` as declared, a type comes with its constructors, and importing it from both `circle` and `shapes` imports one declaration. `internal import` re-exports to the package's own modules only.

A module re-exports only what it could import (E0221 otherwise). Re-exporting a declaration that is `internal` to the package exports it from the re-exporting module, and only from it: another package reaches it through that module, and its own module keeps it `internal`. Everything its signature names must then be exported too, by its own module or by a re-export of the same module (E0374).

Without a list, `export import m` re-exports everything `m` exports; like `import m`, it brings no name in unqualified. Two re-exports of one name that are different declarations are E0299, and a module that declares a name it re-exports is E0350.

### Sealing

An exported function's body is **sealed**: outside its module, the function is known only by its signature. Type checking never looks inside it, and the prover treats it as an unknown function about which it knows only the postconditions ([Proofs](proofs.md#what-the-prover-knows)). So a library has to export, as postconditions and lemmas, every fact its users need: a sort exports that its result is sorted and a permutation, not its algorithm.

```checkers
module counting

export fn triple x -> y : x~Int, y~Int, y == 3 * x
    3 * x

export fn quadruple x -> y : x~Int, y~Int
    4 * x
```

```checkers,compile_fail,E0450
module uses_counting

import counting

# `triple`'s postcondition says what it returns; `quadruple`'s says nothing,
# so the second lemma can't be proved here.
lemma triple_is_three_times x : x~Int
    ensures counting.triple x == 3 * x

lemma quadruple_is_four_times x : x~Int
    ensures counting.quadruple x == 4 * x
```

A call whose value is known at compile time ([Staging](staging.md)), `counting.quadruple 2` say, is the exception: the prover is given its value, `counting.quadruple 2 == 8`, though still not the function's body.

`export transparent` unseals a function: its body is visible to type checking and to the prover everywhere, and so is every private function it calls. Its body becomes part of the module's interface. It is meant for small definitions that specifications are written in terms of, and for functions that compute types ([Staging](staging.md)).

Type aliases and constants are always transparent: they are part of the types.

### Abstract types

An abstract type's constructors and fields are private to its module: another module can't build a value of it, match on it, or read its fields (E0247). Only the functions its module exports can. This is how a module keeps an invariant that no constructor states, or decides every way a value is made and used.

```checkers
module token

export abstract record Token
    id~Nat

export fn first -> t : t~Token
    Token 0

export fn next t -> u : t~Token, u~Token
    Token (t.id + 1)
```

```checkers,compile_fail,E0247
module forge

import token (Token)

fn fake -> t : t~Token
    Token 42
```

**Polarity.** Because importers can't see an abstract type's fields, they can't tell how it uses its type parameters. Its declaration states it, with a mark on each parameter:

- `+a`: `a` occurs only in positive places (never to the left of a `->`). The type is covariant in `a` and may hold the type being defined, so `Json` can contain a `Map String Json`.
- `-a`: `a` occurs only in negative places. The type is contravariant in `a`.
- no mark: no promise; the type is invariant in `a`.

The module checks each mark against the fields (E0359). In a declaration's header, marks are allowed only on abstract types (E0360): any other type's variance is worked out from its constructors. A type constructor parameter's kind takes them too ([Types](types.md#type-parameters)). Variance decides when a value with a refined type argument may be used at a weaker one ([Types](types.md#refinements-inside-types)).

```checkers
module boxes

export abstract record Box +a
    item~a

export fn wrap x -> b : x~a, b~Box a
    Box x
```

## Packages

A package is a directory with a manifest, `checkers.json`, and its modules: the file `a/b.ck` in it is the module `a.b`.

```json
{
  "name": "parser_tools",
  "version": "0.3.1",
  "toolchain": "0.1.0",
  "dependencies": {
    "json_schema": { "git": "https://github.com/example/json_schema", "version": "1.2.0" },
    "shared": { "path": "../shared" }
  }
}
```

| Field | Required | Meaning |
|---|---|---|
| `name` | yes | lowercase letters, digits and `_`, starting with a letter; not `std` |
| `version` | yes | `MAJOR.MINOR.PATCH` |
| `toolchain` | yes | the oldest version of the compiler this package works with |
| `dependencies` | no | each name maps to a git repository and the oldest version that works (a tag `vMAJOR.MINOR.PATCH`), or to a directory relative to this manifest |

An unknown field, a missing required one or a malformed value is an error at its line and column in the manifest. A dependency's name must be the `name` in its own manifest.

**Names.** A package's own modules are named, declared and imported by their path in the package (`module validate`, `import validate`). Another package imports them with the package's name first: `import json_schema.validate`, used as `validate.check`.

**Versions.** The build uses, for each dependency, the highest of the versions that the packages in the build ask for (minimal version selection, as in Go): a release upstream changes nothing until a manifest asks for it. Two major versions of one package in one build are an error. `checkers.lock`, written by the build tool, records each dependency's exact commit, so a build is reproducible.

**Checking.** A dependency's proofs are checked with the program, like the program's own; there is no way to use a dependency unchecked. A dependency runs no code while the program is built (there are no build scripts, and compile-time code is pure, [Staging](staging.md)), and it has no effects at run time except through the capabilities its callers pass it ([Capabilities](effects.md)).
