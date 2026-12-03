# Checkers — Language Specification

**Version:** 0.1 (draft) · **Last updated:** 11/05/2026 (rev. 2) · **File extension:** `.ck`

This document is the single source of truth for Checkers. Implementation follows the spec, never the other way around. Everything in it is decided: a pull request's decisions are accepted when Ian merges it.

---

## 0. Decisions

A GitHub issue with the label `proposal` records each language decision. Earlier decisions are archived in individual [closed issues](https://github.com/iwahbe/checkers/issues?q=is%3Aissue%20is%3Aclosed%20%22Historical%20decision%20record%22%20in%3Abody), with their original text, dates, and statuses; entries that were entirely proposed or deferred were omitted. Closing a historical record archives it; it does not newly accept, reject, or implement any proposal. Its original status is recorded in its body; the workflow below applies to new decisions.

| State | Issue | Labels |
|-------|-------|--------|
| Proposed | open | `proposal` |
| Deferred | open | `proposal`, `deferred` |
| Accepted | open | `proposal`, `accepted` |
| Implemented | closed as completed | `proposal`, `accepted` |
| Declined | closed as not planned | `proposal` |
| Superseded | closed as completed | `proposal`, `accepted`, `superseded` |

- Only Ian adds `accepted` or declines a proposal.
- A decision a pull request makes is accepted when Ian merges it. Nothing merged is marked proposed: the pull request's description lists the choices still open, and Ian reviews them before merging.
- A pull request that implements a decision puts the rule in the numbered sections of this document. The issue holds the reason for the rule.
- The pull request that completes a decision says `Closes #N`. An earlier pull request for the same decision says `Part of #N`. CI rejects `Closes #N` for a proposal without `accepted`.
- To change a decision, open a new issue and add `superseded` to the old issue. Do not reopen the old issue.
- Cite a decision by its GitHub issue number, `#N`. Nothing a Checkers user reads cites a decision.

---

## 1. Architecture

```
 .ck source
    │ parse
    ▼
 Surface AST ──elaborate──▶ Core terms (QTT)
    │  (constraints → Π/Σ/refinements,          │
    │   implicit args, pattern matching          │ prover obligations ──▶ Z3 (trusted, #495)
    │   → recursors, unification)                ▼
    │                                     Erasure (drop all 0-multiplicity content)
    │                                            ▼
    │                                     Runtime IR ──▶ Cranelift (M8, #555): in memory for `run`,
    │                                                    `check` and staging; executables for `build`
```

**What is trusted (#618).** There is no kernel that checks the elaborator's work again, so every part that decides whether a program is accepted is trusted: a bug in any of them can accept a wrong program.

- The **parser and elaborator**: names and types, refinements and their variance, pattern matching and exhaustiveness, usage (`own`/`ghost`, §2), termination (§5.3), and the obligations they hand the prover (`src/syntax`, `src/elab`, `src/usage.rs`, `src/core.rs`).
- The **translation to SMT-LIB** (`src/verify/smt.rs`) and **Z3** (#495), which proves the obligations.
- The **code generator and runtime** (`src/native`, `rt`, the Rust compiler): they run programs, and they also prove facts by evaluation (a `check`, an obligation or a lemma about closed values).
- The standard library's **axioms** (#552) and its **builtins' signatures** (their conditions are facts about Rust code); `check`s and Rust tests compare them with the code on samples.

Beyond these, a program's proofs rest only on its `admit`s (§7.4). A kernel that checks core terms independently is later work.

---

## 2. Multiplicities

Every binder carries a multiplicity ρ ∈ {0, 1, ω}:

| ρ | Meaning | Checkers use |
|---|---------|--------------|
| 0 | Erased. May appear only in types and proofs; never exists at runtime. | Proofs, type arguments, ghost values |
| 1 | Linear. Used exactly once at runtime. | Resources (open files, child processes), closures and actions that hold one (§8.4) |
| ω | Unrestricted. | Ordinary immutable values |

Arithmetic (ordered semiring, as in Idris 2):

```
 +  | 0  1  ω        ·  | 0  1  ω
 ---+---------       ---+---------
 0  | 0  1  ω        0  | 0  0  0
 1  | 1  ω  ω        1  | 0  1  ω
 ω  | ω  ω  ω        ω  | 0  ω  ω
```

Order: 0 ≤ ω and 1 ≤ ω (0 and 1 are incomparable). A variable available at ω may be used as 0 or 1 (sub-usaging); a variable available at 1 may **not** be used as ω.

A `ghost` field is a binder of multiplicity 0 too, and so is a pattern's name for its value: reading it (`r.g`), naming it in a pattern (`R _ g`, `let R { g } = r`) and testing it in a pattern (`R _ 0`) use it as any ghost value is used, which only a type, a constraint, a proof or a `ghost` argument or field may do. Anywhere else it is E0403, at the read, the use of the name or the pattern that tests it.

---

## 3. Core syntax

```
ρ, π ∈ {0, 1, ω}                         multiplicities
ℓ    ∈ ℕ (+ level variables, later)       universe levels

t, A, B ::= x                             variable
          | c                             global constant (definition, inductive, constructor, recursor)
          | Type ℓ                        universe of types
          | Holds φ                       φ : Bool holds; erased (#596)
          | (x :π A) → B                  dependent function type
          | λ x. t                        abstraction
          | t u                           application
          | (x :π A) × B                  dependent pair type
          | (t, u)                        pair
          | let (x, y) :ρ = t in u        pair elimination
          | let x :ρ A = t in u           local definition
          | smt_trusted φ                 SMT-discharged proof of φ (§7.2; kernel-visible axiom instance)
```

Inductive families, records, and the integer/string literals are introduced by **declarations** (§5), not term formers.

---

## 4. Typing rules

Contexts: `Γ ::= · | Γ, x :ρ A`. `0Γ` sets every multiplicity in Γ to 0. `Γ₁ + Γ₂` and `πΓ` are pointwise and defined only when `0Γ₁ = 0Γ₂` (same variables and types).

Judgment: `Γ ⊢ t :σ A` with σ ∈ {0, 1}. σ = 1 checks `t` as a runtime term (usage counts); σ = 0 checks it as type-level/erased (usage ignored). The rules are those of Atkey 2018 §2; the essential ones:

```
                    ──────────────────────────────── VAR
                    0Γ, x :σ A, 0Γ' ⊢ x :σ A

  0Γ ⊢ A :0 Type ℓ₁     0Γ, x :0 A ⊢ B :0 Type ℓ₂
  ──────────────────────────────────────────────── PI
       0Γ ⊢ (x :π A) → B :0 Type (max ℓ₁ ℓ₂)

           Γ, x :(σ·π) A ⊢ t :σ B
  ──────────────────────────────────────── LAM
       Γ ⊢ λ x. t :σ (x :π A) → B

  Γ₁ ⊢ f :σ (x :π A) → B     Γ₂ ⊢ a :σ' A     σ' = 0 ⇔ (π = 0 ∨ σ = 0)
  ──────────────────────────────────────────────────────────────────── APP
                Γ₁ + π·Γ₂ ⊢ f a :σ B[a/x]

       Γ ⊢ t :σ A     0Γ ⊢ A ≡ B
  ────────────────────────────────── CONV
            Γ ⊢ t :σ B

       Γ ⊢ t :σ A     Γ ≤ Γ'
  ────────────────────────────── SUB (sub-usaging, pointwise ≤ from §2)
            Γ' ⊢ t :σ A
```

Σ, let, and equality follow the same pattern (Atkey 2018 §2 for Σ/⊗). Universes are cumulative and predicative: `Type ℓ : Type (ℓ+1)`. `Holds φ : Type 0` for `φ : Bool` (#596).

**A call checked against a type.** Where a call (a function's or a constructor's) is checked against a type, and its result type doesn't depend on its explicit arguments, the result type is unified with the expected type before any argument is checked: the expected type decides the type parameters and indices it fixes, and each argument is then checked against its parameter's type with them in place. So with `enum Box i : i~ghost Index` and `Wrap x : x~At i.key`, `Wrap x` checked against `Box i` checks `x` against `At i.key`, a field of the index the expected type gives (an index is never found from one of its fields). Where the expected type disagrees with an argument, the error is at that argument: `Some x` against `Option Int`, with `x` a `String`, is E0201 at `x`, which is no `Int`.

**Proof binders are erased automatically:** any binder of type `Holds φ` is forced to multiplicity 0. Users never write multiplicities on proofs.

**Erasure theorem (inherited from QTT):** a term checked at σ = 1 can be run with every 0-annotated subterm deleted. This is what makes proofs cost nothing at runtime.

---

## 5. Declarations

### 5.1 Definitions
Order in the file doesn't matter: declarations are checked in dependency order, and a declaration may use any other that doesn't depend on it (#557).
```
def f :ρ A = t              transparent: unfolds during conversion
opaque def f :ρ A = t       opaque: never unfolds outside its own module (§6)
```

### 5.2 Inductive families
Strict positivity is required: a type may not occur to the left of an `->` in a field of its own constructors, however many `->`s it is to the left of (#670); a field type computed by an `if` or a `match` is checked in each of its arms (#665). Types declared together that hold each other, through fields of their constructors, are one group, and the rule covers the group: no type of it may occur to the left of an `->` in a field of any of the group's constructors (E0354 for `enum A` holding `b~B` and `enum B` holding `f~(A -> Nat)`, #823). A field's type is checked as a `match` arm on its constructor sees it, with the equations of the constructor and of its type put in (§9.3): in `MkBad t f : t~Type, f~(t -> Int), t == Bad`, `f` takes a `Bad` (E0354, #827); so is a parameter's polarity (`MkBox t f : t~Type, f~(t -> Int), t == a` uses `a` to the left of an `->`). An alias stands for its definition, so a field's type is checked, and a parameter's polarity worked out, with each definition in it that gives a type unfolded: `Wrap f : f~Takes` with `type Takes = f~(Bad -> Nat)` is E0354, and `kids~Kids Good` with `type Kids a = xs~List a` is accepted (#864). A recursive function giving a type, stuck on a variable, is not unfolded again inside its own unfolding; there it is taken as possibly using its arguments negatively. Where a recursive type is an argument of an abstract type whose parameter has no polarity mark, a `note:` says so; the `help:` that the abstract type's module can mark it `+` is given only where the error is in that type's own package, since only that package can change the module (as for private names, §6 rule 7). A recursive type must have a value: at least one constructor must not need a value of the type first (E0367, #666). Each inductive `D` generates constructors and one recursor `D.rec` (dependent eliminator) with ι-reduction. Example (`Vec`):
```
inductive Vec (A : Type ℓ) : Nat → Type ℓ
  | nil  : Vec A 0
  | cons : (n :0 Nat) → A → Vec A n → Vec A (n + 1)
```

**Dependent `match` (#565).** When the value matched is a variable that the expected type mentions, each arm is checked against the type with the variable replaced by that arm's constructor. So `fn go ps acc -> f : …, f~format_type ps` can return a `String` in the `[]` arm and a lambda in the `Str :: rest` arm. The types of the variables in scope that mention it are refined the same way (#664): in the `One` arm of `match s`, `x~futures s a` is a `Future a`; a variable whose refined type holds no resource may there be used freely. Types that still contain an unknown (`_`) are not refined.

**Families indexed by types (#209).** A constructor's type equation (§9.3) fixes its type's parameter for its values: `Lit n : n~Int, t == Int` builds only an `Expr Int`.

```checkers
enum Expr t : t~Type
    Lit n    : n~Int, t == Int
    IsZero x : x~Expr Int, t == Bool
    If c x y : c~Expr Bool, x~Expr t, y~Expr t

fn eval e -> r : e~Expr t, r~t
    match e
        Lit n    -> n                       # here `t` is `Int`
        IsZero x -> eval x == 0             # here `t` is `Bool`
        If c x y -> if eval c then eval x else eval y
```

In the arm for such a constructor its equations are assumed (§9.3), so the arm may return an `Int` where a `t` is expected. Where the value's type already fixes the parameter to a type the equation contradicts (`IsZero` when matching an `Expr Int`), the case can't occur: decided by the types' forms, not the prover, it needn't be covered, and an arm written for it is W022, "this arm never runs: `IsZero` builds an `Expr Bool`, and this is an `Expr Int`". Two types contradict only where they are known to differ: where both have a known form at some part and the forms differ (two type constructors, tuples of different lengths, a tuple and a function type, two literals or constructors in an index, `Expr Int` and `Expr (List a)`, whatever `a` is). A part whose form isn't known may be any type or value: a type parameter, a class's type at a dictionary, a sealed or `partial` definition's call (§6: outside its module, `secret` in `Expr secret` is a constant no type is known to differ from, though its body is `Int`). So `Lit` must be covered when matching an `Expr secret`, and `Fixed`, built as an `Expr (Wrap 5)`, when matching an `Expr (Wrap five)`. A case the types don't rule out must be covered (E0240). So that a value's type is the one it was built with, a parameter that a constructor's equation mentions, at any depth, is invariant (§7.5, as one the type's own equation mentions is): an `Expr Nat` is no `Expr Int` (E0262), and an abstract type can't mark such a parameter `+` or `-` (E0359).

**Constructors in patterns.** A constructor's name in a pattern means a constructor of the type of the value it matches, at any depth, whether or not that type or the constructor is imported: with only `Drawn` and `Filled` imported, `Filled (Square _)` takes apart a `Drawn` whose field is a `Shape`. Where that type isn't known yet, the name is looked up among the names in scope. A constructor of that type is meant even where another type's constructor by the same name is in scope. An abstract type of another module has no constructors to name (E0247, §6). Building a value still needs the constructor in scope.

**Cases that can't occur (#633).** A `match` need not cover a case the facts in scope rule out: each case left out is an obligation that it can't occur (§7.1), and E0240 if the prover can't show it. In a specification every case must be covered.

**Arms that never match.** An arm the arms above already cover, and an alternative of a `|` pattern that the arms above cover, is checked as if it were the only arm: its pattern against the type of the value matched, its guard and body against theirs. Then the arm is W021. No value reaches it, so it never runs: what it would have to prove holds, and its calls are not recursion (§5.3).

```checkers
fn head xs -> r : xs~List Int, xs != [], r~Int
    match xs
        x :: _ -> x
```

### 5.3 Recursion and totality
All code that may appear in types or proofs must be **total**:
- **Structural recursion** is compiled to recursors (#498). It is checked by **size change** (#109): each call relates each of the callee's parameters to the caller's, as a strict part of one (bound by matching on it, `<`), the parameter itself passed on unchanged (`=`), or neither. A group of functions that call each other is structural when every cycle of calls, composed, makes some parameter strictly smaller: composing `<` with `<` or `=` gives `<`, `=` with `=` gives `=`, and every composed cycle from a function back to itself that composes to itself has a `<` from a parameter to the same parameter (Lee, Jones and Ben-Amram, *The size-change principle for program termination*, POPL 2001). So a helper may pass its parameter on as it is (`walk t` → `through kids` → `walk_all kids` → `walk t2`, with `kids` a part of `t` and `t2` of `kids`), arguments may change places (`swap a b` → `swap b p`, `p` a part of `a`), and the order may be lexicographic (`lex a q`, `lex p b`). When no measure is written or guessed and a cycle isn't smaller, E0301 points at the call where the cycle loses what it recursed on (#124): first one that passes on no parameter and no part of one, then one that passes no strict part; a call passing a parameter on unchanged keeps it. It names the cycle. When a measure was guessed and none was shown smaller (#641), E0301 points, for the measure left unproved at the fewest calls, at the first unproved call in that same order.
- **Well-founded recursion** via a measure (required for merge sort, quicksort, etc.). The termination measure is a proof obligation like any other, so it goes to Z3 (#539). In the kernel this corresponds to recursion on the accessibility predicate `Acc` of `<` on `Nat` (lexicographic for tuples).
- **Guessed measures (#641):** with no `decreasing`, a function whose recursion isn't structural gets a measure guessed from its parameters' sizes and the distances its guards bound (`i < len src` gives `len src - i`), alone or in pairs, and checked by the prover; E0301 names those tried if none works. A parameter taken apart by sequence patterns (§9.8, #169) has `Seq.size` of it among them, so a function recursing on the rest of a `::` needs no `decreasing`.
- **Every call (#846).** A recursive call counts wherever it is written in a body: in code, in a type (`have x~(k~Nat, k == f n)`), in a proof. A use also brings in the conditions of what it uses, at its arguments: a called function's signature, a refinement alias's predicates, a type's conditions on its parameters, a constructor's invariants, and in turn the conditions of what those use. The prover assumes the postcondition of each call in them at the use (§7.1), so each is a call made there: in `walk`'s body, `have same n == n`, with `same`'s signature promising `r == walk n`, calls `walk n`. An argument that is a local is that local, however its value was made (a `let`'s, a part a pattern takes apart, `let (a1, n) = walk a t`, and a field of either, `a1.count`): the calls that made it are checked where they are written, not again where the local is used, so a condition naming the parameter `a1` is given brings in no call of `walk`. Each must make the measure smaller like any other recursive call (structurally, or by a written or guessed measure); E0450 or E0301 at the use says so, with a note naming what the call comes from (``the signature of `same` calls `walk n` here``). In a `match` in a condition, a call in an arm is checked under that arm's path condition, its fields being the scrutinee's, as for a `match` in a body: in `match xs` with the arm `y :: rest -> walk y rest == n`, `walk y rest` is checked given `xs == y :: rest`. A call on a lambda's parameter in a condition (`list.all (\x -> walk x xs == n) xs`) can't be compared with a `decreasing` measure: E0303.
- **Surface form:** `decreasing e` on the first line of a function body gives the measure. `e` is a `nat` or a tuple of `nat`s, compared lexicographically. Mutually recursive functions share one measure space; each call must strictly decrease it (worked example: `value`/`array`/`elements` in `stdlib/json.ck`). So the measures in one group of functions (or lemmas) that call each other must have the same number of parts: measures of different lengths can't be compared, and E0304 points at the first measure in the group whose length differs from the first one's. Guessed measures (below) follow the same rule: a group's guess gives every member a measure of one length.
- **Lemmas (#76, #104).** A lemma that uses itself (`have l …` in its proof) is a proof by induction and must terminate the same way: structurally, by a measure written as `decreasing e` on the first line of its `proof` (the measure is part of the proof; it may use the lemma's `let`s), or by one guessed as for a function. At each recursive `have`, the measure at its arguments must be smaller, given the facts there. An induction on a position (`decreasing len src - i`) follows a parser's own recursion. An instance's lemma gives its measure the same way, in its proof; a class's lemma, a statement only, has none.
- **Through signatures (#833, #846).** A signature uses the functions it names: a function's pre- and postconditions are facts wherever it is called, and in its own proof. They are checked where the function is used, by the rule above: a use of `g` in `f`'s body brings in the calls `g`'s signature makes, at the use's arguments, as calls by `f` there, checked against `f`'s measure (written or guessed, given the facts at the use) or structurally. A function whose body calls `g`, where `g`'s postcondition names it back (`r == f x`), so calls `f x` at that use: unless it is smaller, E0301, or E0450 for a `decreasing` measure, there. A signature's uses are not calls of its own function: its own conditions are facts in its proof, but every use that makes its postcondition a fact elsewhere is checked where it is, so each step of an induction is smaller at the arguments it is used at (`zero n`, whose postcondition names `by_measure (n - 1)`, may be called from `by_measure n`).
- **Recursion through containers (#102).** A function value passed to a callee counts as called only with strict parts of the caller's parameter when the callee calls its function argument only with strict parts of another argument, and that argument is a parameter of the function being checked or a strict part of one. Where the callee's body is visible, as for anything else (§6: the same module, or exported `transparent`), its body shows it; across a module boundary, from a sealed function, only its signature does, so changing a sealed body never breaks an importer.
  - **From a body.** Explicit parameter `p` of `f` is called only with strict parts of parameter `e` when every use of `p` in `f`'s body that can run (not in a specification or proof) is either a call whose first argument is a strict part of `e` (a variable bound by matching on `e`), or `p` passed whole as an argument to a function that promises it in turn, with `e` or a strict part of it as the argument it promises about. Any other use (returned, stored, passed to a local function, called with anything else) promises nothing. Functions may pass their parameters to themselves or each other: the promises are the largest set that holds together. A parameter never used is never called, so it promises everything.
  - **From a signature.** A parameter of type `(x~A -> …, m … e … x …)` promises it for `e` when `m` is a **membership**: a predicate whose body shows it is `True` only where `x` equals (`==`, which compares structure) a strict part of `e`. A value equal to a part has the same structure, so it is just as small. A body shows it when every way to `True` passes through `y == x` with `y` a strict part of `e` (bound by matching on `e`, or a field of it), or through a membership (itself, recursively, or another) of `x` in `e` or a strict part of it; `False` never does, and anything else breaks it. `m`'s body must be visible, as for proofs (§6): a membership that is sealed doesn't count outside its module. `std.list.contains` is one, and a program's own containers have theirs (`holds t x` over a tree). `std.list`'s `all`, `any` and `map`, all `transparent`, make the promise with `contains` in their signatures (§16.3); so may a program's own functions. The function making the promise proves it keeps it: each call of its function parameter obliges the predicate there (#580), and passing the parameter on obliges the implication between the two refinements (#579).
  - **The function value** may be a bare name (`list.all walk kids`: the call `walk x`), a partial application (`list.map (by k) kids`: `by k x`, its first remaining parameter, #578), or a lambda (its parameter is the strict part).
  - **When it fails,** E0301 points at the function value passed and its help says why the function it is passed to isn't known to call it only with parts: its body uses the parameter another way; its body is sealed and its signature makes no promise (with an example precondition); its precondition's predicate isn't a membership; or that predicate is sealed.

  ```
  fn every xs p -> r : xs~List a, p~(a -> Bool), r~Bool
      match xs
          []        -> True
          x :: rest -> p x and every rest p

  fn walk t -> r : t~Tree, r~Bool
      match t
          Leaf      -> True
          Many kids -> list.all walk kids and every kids walk
  ```

  `list.all` promises it in its signature; `every`, in the same module, shows it in its body. An importer of `every` would need it exported `transparent`, or the promise in its signature.
- Non-terminating code (server loops, actor bodies) is marked `partial` and lives in the `Div` effect (§8). `partial` code may never appear in a type or proof. Only a `partial` function's code may call a `partial` function or refer to it (as a function value too), whatever module or package declares it (E0302): a total function may not, nor may a signature (a `partial` function's own too: its conditions are proof obligations), a type, a lemma, a `have`, an argument to a `ghost` parameter (none of them run: they are for proofs), or a constant's value (computed while compiling, §8.9, and used by total functions). Nor may a `check` call it, directly or through the functions it reaches (E0302): a `check` runs at compile time, so it runs only code proved to terminate (§13).

---

## 6. Modules and sealed interfaces

A module is a file. Its interface is the set of names marked `export` together with their **types only**.

Rules:
1. An exported definition is **sealed**: outside the module it behaves as an opaque constant. Its type is visible; its body never unfolds during conversion. This is enforced in the core (δ-reduction is blocked by module), not by name hiding, so "seeing past the interface" is impossible by construction.
2. **What an export shows:**
   | Declaration | Visible to importers |
   |---|---|
   | `export fn` | name + full constraint list (pre- and postconditions are the contract) |
   | `export enum` / `export record` | type, constructors, fields, invariants |
   | `export abstract enum/record T a +b` | the type constructor and its parameter polarities only (#511): importers can't build one, match on it or read its fields (E0247, #637); only the functions its module exports can |
   | `export lemma` | statement only |
   | `export transparent fn` | everything, including the body (it unfolds in conversion and in the solver) |
   | an instance's `fn` | its signature: its own (§9.8), or else the class's at the instance's type (#249) |
   | an instance's `transparent fn` | everything, including the body, as for `export transparent fn` |
   | a class's default an instance takes | its signature, the class's at the instance's type, also in the instance's module; its body too where it is `transparent fn` in the class (#338) |
3. **Proofs are part of the interface.** Because bodies are sealed, a library must export the lemmas and postconditions its users need. A sorting module exports `sort` *and* `sort_sorted`, `sort_perm`. This is how libraries "ship with proofs."
4. `export transparent`: use sparingly; the body becomes part of the stable interface. Typical use: small definitional helpers that specifications are written in terms of (`list.keys`, `len`). The functions a transparent body calls that the module doesn't export are visible with it, or it would say nothing; so are those a `transparent` instance function calls. An exported function such a body calls stays sealed: importers see its signature only. An instance's dictionary is visible wherever the instance is used (which function a class's function is, at a known instance), but an instance's function is sealed like any other unless marked `transparent` (#249).

5. **Files (#548).** `import a.b` finds the standard-library module `a.b`, or else the file `a/b.ck` beside the file being checked; that file declares `module a.b`. Checking a program checks every module it imports, including their proofs.
6. **What sealing means for proofs (#537).** In an importer's queries a sealed function is uninterpreted: the importer knows exactly its postconditions and the lemmas it brings in with `have`, nothing about its body. A fact the library does not export cannot be proven outside it; the library has to export a lemma (rule 3).
7. **Using a private name (#319).** A name a module declares without exporting is an unknown name to its importers (E0204; E0206 for `m.name`, E0221 in an import list). The diagnostic suggests changing the declaring module only when it is in the same package as the module using the name (the program's own modules are one package; `std` is one; each dependency is one, §16.4). Within one package, a `help:` says to mark the name `export` there; for a constructor of an `export abstract` type, which has no `export` of its own (it is visible exactly when its type is exported and not `abstract`), it says to drop `abstract`; for a constructor of a type that isn't exported, it says to mark the type `export`. For another package's name a `note:` says only that it is private (`` `Reading` is private to `std.time` ``), or, for a constructor of an abstract type, that the type's values come only from the module's functions. Every diagnostic that names a private declaration follows this rule.
8. **Same-named declarations in a diagnostic (#361).** A diagnostic names a type, class, constructor, alias or function as declared (`T`), unless it names two different declarations of that name from different modules, at any depth (`List T` and `List T`) and anywhere in it (message, label, notes, `help:`). Then each of those is shown as the module the diagnostic is in refers to it: unqualified if that name is it there; else through the qualifier of an import of its module (`b.T`, the shortest if there are several); else, if the module isn't imported, by the module's full name (`same_name.a.T`). If two would still read alike, they are shown by their modules' full names. When one of them is shown unqualified because an import brings it in, a `help:` says where each comes from (`` `T` here is from module `same_name.a`, imported unqualified; `b.T` is from module `same_name.b` ``); a `note:` if the diagnostic has a `help:` already. A record's constructor and its type, from one module, are one name. A local's type on hover, and the types completion shows, follow the same rule within their own text. Two different locals of the same name in one diagnostic, one hiding the other (a lambda's `a` inside a function's type parameter `a`): the one the name means there is shown as `a`, each one it hides with a number (`a1`) that is neither another name in the diagnostic nor a name in scope there (a local or type parameter, or a name the module declares or imports), and a `note:` says where each is bound (`` `a1` is the `a` bound on line 5, hidden here by the `a` bound on line 6 ``). Two different unknowns of one name in one diagnostic (`?a` for the type parameter `a` of `nothing`, at each of two uses of `nothing`): the first, in reading order, is shown as `?a`, each other one with a number (`?a1`) that is no other unknown's name in the diagnostic. Where a function is used more than once among the unknowns a `note:` explains, it says at which use each one is, by its line, and by its column too where another of those uses is on that line (`` `?a` is `nothing`'s type parameter `a` at its use on line 7, column 6; `?a1` is `nothing`'s type parameter `a` at its use on line 7, column 18 ``). Not yet: values in a counterexample, which the prover gives by their constructors' names alone.
9. **Another package's private declarations in a diagnostic (#707).** A diagnostic never names a declaration that a module of another package (`std`, or a dependency, §16.4) keeps private: a function, lemma, type, class, alias or constructor its module declares without exporting. The program's own private declarations may be named, and so may a package's own in its own diagnostics. Where the user names such a declaration (`string_le`, `list.reverse_onto`, `import std.list (reverse_onto)`), the diagnostic says it is private (rule 7). Elsewhere it speaks of what the user wrote instead:
   - **The prover's limit** (§7.2). Where a goal depends on a function the prover can't see into, a `note:` names it (`` `since` is sealed in `std.time` ``). Where that function is another package's private one, reached through a class's function at an instance whose function is `transparent` (`<=` on `String`), the note names what the user called and the module, not the private function: `` `<=`, `<`, `>=` and `>` on `String` use a private function of `std.prelude`, built into it: that function's signature promises nothing of its result but its type, so here the prover knows only that, the values of its calls known at compile time, and the lemmas you bring in with `have` ``.
   - **A counterexample** (§7.2) shows no value of another package's private constructor (a value of an abstract type, such as a `std.time.Instant`): such a value is `…` inside another value, and a variable whose whole value it is isn't listed, except that variables with the same such value are shown equal (`a = b`), as for cowns.
   - **A type or term** shown in a message (after a `transparent` function's body was unfolded) shows such a declaration as `…`.
   - **A runtime error** (§13.3, and a `check`'s, E0261) in such a function's code names the function the program can refer to whose code called that private code, or made the function value it was called through, however deep the private code goes: ``runtime error in `to_html`: …`` for a failure in a private helper of `std.markdown` that `markdown.to_html` called, and ``runtime error in `every`: …`` where `every` passes `list.map` a private function of its package that fails. That is decided by where the call or the function value is written, never by how the program is optimized (whether `list.map` is specialized for the function it is given, §14). A private constant's own code, computed once whoever uses it first, names no function, as code of no function (a `check`'s own) doesn't: `runtime error: …`. This is decided when the program is compiled, where privacy is known, so it costs nothing at run time: a private function reached from several such functions is compiled once for each.

Background: Rossberg, Russo & Dreyer, *F-ing Modules* (JFP 2014) for sealing; Gratzer, Sterling et al., *Controlling Unfolding in Type Theory* for why sealing must live in conversion in a dependent setting.

---

## 7. Theorem prover

### 7.1 Obligations
Elaboration produces obligations `Γ ⊢ φ` with `φ : Bool`. Sources, each reported at its own span:

| Obligation | Where | Goal |
|---|---|---|
| precondition | every call of a function with predicates over its parameters (including refinement-alias parameter types such as `b~U8`) | the predicates, with the arguments substituted |
| postcondition | the end of a function body | the predicates mentioning the result, with the body substituted |
| constructor invariant (#505) | every constructor application | the constructor's predicates, including refinement-alias field types; a constructor used as a value or applied to only some of its fields is a function whose preconditions are its predicates (#816): those about the fields given are owed there, the others where it is passed or called |
| type parameter condition (#136) | every application of a type whose parameters have predicates (`Ordered 5 1` for `record Ordered lo hi : lo~Nat, hi~Nat, lo <= hi`), wherever it is written: a parameter, the result, a field | the type's predicates, with the arguments substituted |
| weakened refinement (#575) | a value whose refinement is replaced by a weaker one in a covariant position (`List (n~Int, n >= 6)` as `List (n~Int, n >= 5)`) | for any `n`: the found predicates imply the expected ones |
| call of a function-typed value (#580) | `f a` where `f`'s type has preconditions, whatever expression `f` is: a name inside it (an `if`'s branch, a lambda's result) is a value with its refined function type (#814) | the preconditions at `a`; afterwards its postconditions at `a` and `f a` are facts. A value of an `if` or `match` choosing between functions has their join's type (§7.5): the call owes each branch's preconditions under that branch's path condition, and gets the disjunction of their postconditions, each under its path condition |
| function passed as a value (#579) | a named function, partial application or lambda passed where a function type is expected | for any argument: the expected precondition implies the function's own; with it, the function's postcondition implies the expected one |
| refined type argument (#554) | a value checked against a refinement alias that the call or constructor it is passed to doesn't already check: one that comes from a type argument (`n` in `n :: xs : List Small`, `Some n : Option U8`, a list literal's elements, a tuple's components, a lambda's result). A number literal, or arithmetic on number literals, whose type a later use decides owes it there, where it is written: `let xs = [0]`, then `xs` passed as a `List Pos`, is `0`'s obligation `0 > 0`, and `let xs = [1 - 1]` asks the same of every value of `1 - 1`'s range. Not for a value whose type is already that alias at the same arguments (an `Above 0` checked against `Above 10` needs `Above 10`'s predicates, inside `Some` as anywhere), and not for an operand of an arithmetic or comparison operator (`10` in `x < 10` with `x~Small`). Such an operand, or an argument whose call checks the alias, whose type isn't decided yet takes on the alias only if every number literal it stands for is one of the alias's values, else the alias's base type: after `let y = 300` and `x < y` with `x~Small`, `y` is an `Int`, and passed as a `Small` owes `y < 256` there | the alias's predicates, with the value substituted |
| distinct cowns (§8.5) | a `when` naming cowns `c1, …, cn`, n ≥ 2 | `ci != cj` for each pair whose types don't differ for every instantiation |
| `Nat` subtraction (#500) | `a - b` on `Nat` | `a >= b` |
| division | `a / b`, `a % b` | `b != 0` |
| index | `src[i]` | `i < len src` |
| lemma | a `lemma` without a proof, or `auto` in a proof | its `ensures`, or the current goal |
| `have e` (#547) | a `have` of a `Bool` | `e` |
| case left out (#633) | each case a `match` (outside a specification) does not cover | the case can't occur: `False` from the facts there; E0240 if not proved |
| `check` | `check e` | evaluated (#532), no solver |
| conditions that can hold (#311) | each declaration's conditions, together: a function's or lemma's preconditions, a type's conditions on its parameters, a constructor's invariants (with its type's conditions), an alias's predicates, the predicates on a class's type | `False` from them alone; E0457 if it is *proved* |

A refinement alias's predicates, wherever they are obliged or assumed (here and in §7.3), include those of the type it refines, transitively, the base's first: `type Mid = n~Small, n > 3` has `Small`'s `n < 10` too, and `U8`'s are `Nat`'s `n >= 0` and its own `n < 256`.

Inside types and specifications only two obligations are made: a called function's precondition (M17) and a type's parameter conditions (#136). Each predicate may rely on those written before it. A call in a typing (a function's result or parameter, a record's or constructor's field) may rely on every condition of the declaration, wherever it is written, as a type's parameter conditions do: in `k~Int, r~Box (grow 1 k), k > 0`, `grow`'s precondition `k > 0` holds. A type written in a function type's result is applied to every argument of the function: in `g~(n~Nat -> Box (n + 1))`, `Box`'s conditions must hold for every `n`, given what `n`'s type says (`n >= 0`), the function type's own preconditions (`(n~Int -> Box n, n > 0)`), and the declaration's conditions. A condition can't justify a call it depends on: a condition with calls of its own depends on what those calls rely on, so where conditions would justify each other's calls, directly or through other conditions (`a~(x~Int, pos k > 0), b~(y~Int, pos k > 0)`), neither is a fact for the other, and the calls are E0450 unless something else justifies them.

**Conditions that can never all hold (#311)** are an error, E0457, at the declaration's name: a function no call could be made of (`fn never x : x~Int, x < 3, x > 5`, whose body would be checked under false facts), a lemma never usable, a type never applicable, a constructor never built, an alias or a class's type with no values. A literal `False` is no exception. The prover asks once per declaration, with its parameters (or fields) free and the conditions' functions uninterpreted, whether the conditions, with what their types say, prove `False`; Z3's unsat core names the conditions the label quotes ("`x < 3` and `x > 5` can't both hold"). Where Z3 gives up (its work limit is small, #602), nothing is reported. A type's constructors aren't reported when its conditions on its parameters are; an instance's function is asked about only where it has a signature of its own, and the class's where the class declares it. Postconditions aren't asked about: a body that can't meet them already fails to prove them (E0450).

Γ, the **facts in scope**, contains: the preconditions of the enclosing function; the definitions of `let`-bound variables; `n >= 0` for every `Nat`; **path conditions**, namely the guards of enclosing `if`s (true in `then`, false in `else`), the left operand of a short-circuiting `and`/`or`/`implies`, the constructor equation of the current `match` arm (`xs == y :: rest`) together with that constructor's invariants, the literal of a literal arm or the negations of the others in its `_` arm, and an arm's guard; in the rest of a `do` block after a line, the conditions under which the line's `bind` calls the rest, and what it gives it (§9.2); the `ensures` of every lemma brought in with `have`, at its arguments, and every `have` fact (#547); and the postcondition of every function applied in the goal or the facts (#538), and of every function applied in the body of a reflected definition (outside a lambda), wherever the prover unfolds that body (#343): `len (one x) == 1` is proved where `one x` is `array.from_list [x]`, as it is where `array.from_list [x]` is written, and so is `len empty.xs == 0` where `empty`, a constant, is `Box (array.from_list []) 0` (#408): a field read, a tuple's component or a `match` that takes the call's result out of the body changes nothing. Each such postcondition holds where the callee's preconditions do, its arguments of `Nat` and refined types included, so it is true of every argument the solver tries, reached by the body or not. A callee's `forall` precondition (§9.9) is no such guard: its postcondition holds where the call is reached, under the conditions of the `if`s and `match` arms around it in the goal, the fact or the body, and in a body where the definition's parameters are of their types and its preconditions hold. A body is reached where a call of its function is, so the calls in the body of a function with a `forall` precondition are reached at each call of it that is: their postconditions hold at that call's arguments, under its conditions. And Γ contains the value of every call in the goal or the facts that is known at compile time (§8.9) and is a number: `array.count 7 (array.repeat 256 7) == 256`. That is the call's value, not its function's body: a sealed function (§6) stays uninterpreted. Each fact is the proposition it states, its calls left as calls, never the truth value the type checker computes for it (#992): `have walk c 10000 == 10000` is proved by computing it, and then gives the prover the equation, where computed it would be `True`, which says nothing; so do preconditions, path conditions, refinements and invariants.

**Every call is a function of its arguments (#1008).** No call has an effect: a builtin with an effect returns an action (§8), and only the runtime runs one. So the same call, wherever it is written (a `let`, an argument, a function's result, through a function parameter, a field or a closure), is the same value: `terminal.read_line term == terminal.read_line term` holds, as the same action written twice. What running an action gives is the variable a `do` block's line binds (`line <- terminal.read_line term`, §9.2): a value of its own, known by the action's type and nothing else, so two lines read are never known to be equal. An action's type is `Io a` with `a` refined as its function promises (`r~Io (n~Nat, n > 0)`), and `Io` is covariant, so the variable a line binds has that refined type.

**New cowns from actions.** There are no globals, and making a cown needs a `Sched`, so the action a call makes can give only cowns it made and cowns it can reach: those in the call's arguments. A value can reach a cown of type `Cown t` when its type can contain a `Cown u` with `u` not different from `t` for every instantiation (`Cown t` itself, `List (Cown t)`, a record or constructor with such a field, `Future (Cown t)`); a value of a function type or a type variable can reach every cown. So where a `do` block's line binds what the action of a call of a named function `f a1 … ak` gives (`x <- f a1 … ak`), Γ has: each cown in `x` of a type the call can't reach differs from every cown of that type in the values in scope at the line. It holds because the rest of the block is built before the action runs, so every cown it mentions existed before. For a cown `k`, that is `x != k`; for a list `ks` of cowns, `not (contains ks x)`; parts of a tuple or record are looked into, on both sides. `x <- cown.new v sched` binds a cown that reaches none, so it is new; after `y <- pick c sched`, given `c`, `y` may be `c`, so all that is known of it is what `pick`'s type says (`r~Io (d~Cown t, d != c)`). An action given as a value (`act~Io (Cown t)`), or a call of a local function, gives only what its type says.

### 7.2 Discharge pipeline
Tried in order; first success wins:
1. **Compute:** a `check` is evaluated at compile time (#532).
2. **SMT:** translate Γ and ¬φ to SMT-LIB and ask the linked-in Z3 (§7.3, #542). On `unsat`, φ is proven. First the full query with a small work limit (#639), whose answer is final when Z3 gives one: `unsat` proves φ, `sat` is a real counterexample. Where Z3 gives up, weaker queries, since `unsat` from a weaker query is still a proof (M12): (a) every reflected definition uninterpreted, fast when the facts in scope (`have`) already suffice; (b) only the definitions the goal mentions, so Z3 doesn't unfold functions whose results the facts give; (c) only the definitions the facts in scope mention, so Z3 unfolds the premises but not the goal's functions: when the negated goal rules out the result of a recursive function's base case, Z3 unfolds that function without end, each step forced without a case split, and never makes the case split the premises need (`run xs == Ok ()` proves `scan xs == Ok ()` where `run` is a `do` block running `scan xs` then `Ok ()`); with them, the definitions they reach that can't recurse, which Z3 unfolds only finitely (the copy of a reflected function made for a closed lambda it is given, §7.3); (d) every definition, without the quantified postconditions of other functions (those of calls in bodies too); each with the small work limit, then those Z3 gave up on again with a larger one (#602), since giving up on one only means trying the next. Then (e) the full query with the full limit; if Z3 gives up on it, a counterexample from (d) with the full limit is shown. The postconditions of calls in reflected bodies (§7.1) are given last, since most goals need none of them and they make Z3 search more: the steps above ask the query without them, where `unsat` still proves φ, and where the query has some, `sat` or giving up is not final (a model may break them); then the query with them, with the small limit and then the full one, decides. Z3's answers are cached (#591), on disk and within one process, each found by its whole query: a hash of the query only picks where to look, so an answer is reused only for exactly the query it answers. `CHECKERS_CACHE_STATS=1` prints, on standard error, how many of the answers asked for came from the cache (`cache: 4 of 230 Z3 answers reused`) and, where modules are remembered (below), how many of the program's modules were verified before (`cache: 12 of 12 modules verified before`).
3. **User proof:** a `lemma`'s `proof` block (#507, #547), or `have` facts added before the obligation arises. A lemma's statement (its `let`s and `ensures`) is one statement: what its proof proves is what `have` gives, at each use, with the arguments put in. So a type nothing in the statement fixes, which may be any type (§8.5), is the same type in both: in `ensures list.length (list.map (\v -> Ok v) vs) == list.length vs`, the error type of `Ok v` is one type, and the proof by induction with `have` on `rest` goes through.

**Remembered modules (#628).** A module whose proofs and `check`s all passed, in a check with no errors, is remembered in `.checkers/modules/` beside the checked file, and not proved or checked again while its key is unchanged. Its key covers everything its proofs and `check`s can depend on: its name and text; the text of every program or dependency module it depends on, directly or through others, where a module depends on the modules it imports and on the module of every instance its checking chose (an instance is found wherever its module is loaded, §9.8, so it may come from a module not imported; its signature, transparency and body are that module's text); all of the standard library's text; the Z3 release; and the `ckc` executable. A key is formed only once the module and every module it depends on are loaded, so that it names all of them: a module may be proved while the program is still being loaded (its functions run at compile time, §8.9), before every import of the modules above it is known. The key is found by its whole text, as Z3's answers are: a digest only finds where a module is remembered, and each text the key stands for (the module's, each module's it depends on, the standard library's, and the key's own) is kept once in `.checkers/modules/`, never replaced, and compared with the check's own, so a module is taken as verified only under exactly the key it was verified with, and texts whose digests are equal never share one. Within one process too, a module verified is found again only by exactly its key. `--no-cache` and `CHECKERS_NO_CACHE=1` turn it off.

On failure (#540), the error shows the obligation, the facts in scope, and Z3's counterexample when one exists. A counterexample satisfies every fact in scope. A `forall` fact is not given to Z3 (§9.9), so where there is one, the counterexample is checked against it: the query is asked again with the `forall` facts given quantified (each variable over its type: a `Nat` is non-negative and a refinement's predicates hold), first with the counterexample's values fixed, then free. A model of it is shown; otherwise a note says there is no counterexample, because Z3's breaks a `forall` in scope or could not be checked against it (#77). A counterexample is a value of each variable's type, elements included: an element the goal indexes satisfies its type's refinement (§7.3), but one only a reflected body reaches (`xs[i]` in a function generic in `a`, at `Bytes`) need not, so where an array's elements are refined (`U8`) the counterexample is checked against that at every index, of every array the query has (a local, a part, a field, a call's result), and proofs never are, since the quantified facts make Z3 search more (#692): the query is asked again with them, first with the counterexample's values fixed; then with each array as long as it is in Z3's counterexample and the facts given at each of its indices, without a quantifier and without the postconditions of calls in reflected bodies (a model that breaks those with its values fixed is not shown, as where Z3 gives up on the full query); then free. The first model is shown; without one, a note says there is no counterexample, because the one Z3 found holds array elements that are not values of their type and it found none that are. Where the goal depends on a function the prover can't see into (one sealed in another module, or built in), a note names the first such function and says what the prover knows of it, which is what its calls are translated to: where its signature has postconditions, only those, the values of its calls known at compile time, and the lemmas brought in with `have`; where it has none, only its type, those values and those lemmas. A builtin the prover gives a meaning of its own (`string.bytes` and `utf8.encode`, a string's UTF-8 bytes; `bytes.matches_at`; `array.set`; `bag.of`, `bag.count` and `bag.sum`; a sequence pattern's rest) is seen into, as a reflected definition is, and is never named so. Such a function is found in the goal, and in the bodies of the `transparent` instance functions of other modules that the goal's class functions at known instances are. When it is another package's private function, the note names what the goal called instead (§6 rule 9).

### 7.3 SMT fragment (v0.1)
Decidable fragment, following Liquid Haskell: quantifier-free linear integer arithmetic, booleans, equality, datatypes, arrays and uninterpreted functions. Mapping:

| Checkers | SMT-LIB |
|----------|---------|
| `Int`, `Nat`, `U8`, … | `Int`, with `n >= 0` for `Nat` and the alias's predicates for refinements |
| `Bool` | `Bool` |
| `==`, `!=`, `<`, `<=`, `+`, `-`, `*`, `/`, `%` | native (`div`, `mod`: Euclidean, like Checkers) |
| `Array a` (and `Bytes`, `Array U8`) | `(Seq S)` for `a`'s sort `S`; `len`, `a[i]`, `++` native; each `a[i]` is known to satisfy the element type's refinement (`< 256` for `U8`) (#624); a counterexample's elements do too, wherever Z3 reaches them (in a reflected body, generic code at `U8`; §7.2, #692); an element of `a ++ b` is known to be `a`'s or `b`'s by where its index falls, so the proof doesn't depend on Z3 solving the sequence equation it would otherwise make of that element (#481), and likewise an element of a `seq.extract` is the source's at its offset and the element of a `seq.unit` is its value; what a sequence pattern leaves (`array_rest`, §9.8) is `seq.extract` from the second element, as the runtime's slice is (#232); `array.set xs i x` is the elements of `xs` before `i`, then `x`, then those after it (`seq.extract`, `seq.unit`, `seq.++`), so its length and every element are known: element `i` is `x` and every other is `xs`'s (#1000) |
| `String` | its UTF-8 bytes, `(Seq Int)` (#546): `len` (bytes, not characters), `++` and `utf8.encode` native; `s.bytes`, `String b` and a `match` on its constructor are the bytes themselves (#170). Every string's bytes satisfy `valid_utf8`, which is uninterpreted, and each byte or string literal in a query comes with whether it is UTF-8, so `string.bytes s != b"\x80"` is proved |
| `Bag` (#553) | `(Array Int Int)` |
| enums, records, `List`, `Option`, `Result`, tuples | `declare-datatypes`, with type parameters (value parameters are dropped from the sort); a value's constructor invariants are assumed, with the value parameters of its type filled in (`e~Error src` gives `e.pos <= len src`); a value has what its type says of its parts, one rule for tuples and datatypes (#156): a tuple's parts and a datatype's fields at refined types, or `Nat`, have their predicates, nested (`t~(Bool, (s~Nat, s > 3))` gives `s > 3` of its second part, and `p~Option (Pair Bool (s~Nat, s > 3))` of `p`'s `snd` where `p` is a `Some`), a field's type taking the type's arguments, types and values, and the fields before it, a constructor's fields and invariants under its tester; this holds of a local however a pattern takes it apart, of a field read, of an array element, and of a call's result where the callee's preconditions hold, the callee recursive or not: its parts and fields, and itself where its type comes from a type argument (`same d`, for `fn same x -> r : x~a, r~a` and `d~Digit`, is a `Digit`, sealed or not, #916); a value is looked into two datatypes deep and not again at its own type (a list's tail), a value deeper having its facts where the program names it (a pattern, a field read), an abstract type is not looked into, and a sealed function's result has what its signature says, not its body; a type whose values reach it again only through an array or a function (`Cells cells : cells~Array Grid`, `FromEmpty f : f~(Empty -> Absurd)`), which Z3 would refuse as not well-founded, gets one more constructor without fields that no program builds, and every value the query names (a parameter, a field, an array element) is known not to be it |
| type variables, abstract types | uninterpreted sorts; a type parameter's sort with a membership predicate (below) |
| a parameter of function type | an uninterpreted function; if its type is refined, its postconditions hold at every application where its preconditions do (a pattern-guarded axiom, #630) |
| a function value (#630) | Z3's `(Array A B)`, curried (`Int -> Int -> Int` is `(Array Int (Array Int Int))`); applying it is `select`; applying an `if` or `match` that chooses the function applies, in each arm, the function that arm chooses, so `(if c then \y -> y + 1 else f) x` is `if c then x + 1 else f x`, a lambda applied where it is written; a lambda, even one using local variables, is Z3's `lambda`, also where it is given to a function parameter inside a reflected body (`body xs (\ys -> fix body ys)`, #231), except where it is given to a reflected function that can't recurse and has no postcondition, a class's function at a known instance included: that call is the function's body with the lambda put in, and the lambda's body where that body calls it, so `bind (walks n xs) (\ks -> walk ks u)` at `Result e` is `match walks n xs` with `Ok ks -> walk ks u` and `Err e -> Err e`, as a `do` block's line is (§9.2); and a named function, a partial application or a function parameter used as a value (passed, held in a field, chosen by an `if` or `match`) is one applying it, where the calls it makes have their callees' postconditions for every argument, whatever else they are given (`above (k + 1)`, a lambda, #946), so a call of the value has them as a call written out does (#900); a known function argument (a named function, a lambda without free variables) still picks a specialized instance of a reflected function (#551), while a function Z3 can't see into (sealed, a builtin) takes it as a value, so a call in a body and the same call in a lemma are one term (#231); a lambda's variables, and a `forall`'s, are named by how deeply binders nest around their uses inside it, not by what it is inside or what else is inside it, so one lambda is written the same everywhere in a query (`list.map (shift (list.map (shift ks) ks)) ys` and `list.map (shift ks) ks` alone, #412), and as Z3 writes it when it puts a value for a variable of a reflected body (`walk`'s `list.map (walk xs) ts` at `xs = list.map (shift ks) ks`, #713) |
| function `f` defined in this module, or imported `transparent` | **reflected** (#506) as `define-fun-rec`, instantiated per type; Z3 unfolds the definition where needed |
| other imported functions, builtins | uninterpreted, plus their postconditions, and the values of their calls known at compile time (§7.1, §8.9) |
| `Io a` (§8) | an uninterpreted sort; `pure`, `bind` and the builtins with effects are uninterpreted functions, and `Io`'s three monad laws axioms (§8.1) |
| `match`, `if`, `let` | `ite` on testers, `let` |

A sequence pattern (§9.8) is the `match` on `Seq.uncons`'s result it stands for: at a known instance its functions are the instance's (the prelude's `Seq` instances for lists, arrays and strings are `transparent`, so their bodies are visible everywhere), and at a clause `Seq s` `uncons` and `size` are uninterpreted, with `uncons`'s postcondition at each call.

A generic function is a function of each instance: of its type arguments' sorts, and, at a type parameter whose descriptor it is given (§9.11: `debug`, and every function that shows values of the parameter), of that type's descriptor too, since types of one sort can show differently (#847). `debug` at `String` and at `Bytes`, both `(Seq Int)`, are two functions, so `debug s == debug (string.bytes s)` is not proved; `debug` at `Nat` and at `Int`, which show alike, are one. A call at a type whose descriptor depends on something the prover doesn't name (a value it is computed from, a dictionary passed as a value) is outside the fragment (E0451).

Effects (`when`, `fork`, `join`) and functions of types (polymorphic function values) are outside the fragment (E0451); prove facts about them with a lemma.

A type computed by a function (`pick b`, for `fn pick b -> t : b~Bool, t~Type`) has the sort of the type it computes wherever its arguments are known at compile time (§8.9): written closed (`Array (pick True)` is `(Seq Int)`, as `Array U8` is, with its elements' refinement), and in a call's parameter and result types, where the call's arguments that are closed terms are put in first (`thrice True n` of `thrice b x -> r : b~Bool, x~pick b, r~Array (pick b)` is an `Array U8`), in an array's elements, a type's arguments, a tuple's parts and a function's parameters and results alike. A type computed from a value known only when the program runs (`Array (pick b)` for a parameter `b`) has no sort, so an obligation about a value of it is outside the fragment (E0451, "a type computed from a value the prover can't see").

Z3 sees more values than the program can build: `Option Nat` is `Option Int` to it, and neither a record's invariant nor a function's precondition is part of a sort. So a fact about all values of a type is assumed only where it holds for all of Z3's values too. A `Nat` result of `f` is assumed `>= 0`:
- at each call in the query, under `f`'s precondition, like a postcondition (for a class's function, the class's precondition, at a known instance too, §9.8);
- for every argument, including in terms Z3 creates by unfolding definitions, only if that holds for every solver value: `f` is not reflected (then it is free), or `f` has no precondition, recurses only structurally, and its body is built from non-negative parts (`0`, `1 + length rest`, other such functions). `max_of`'s `if x > m then x else m` is not such a body, so `max_of xs >= 0` is known only where `max_of xs` appears in the query; `have max_of xs >= 0` puts it there.

**Function equality (#1069).** Two function values are equal when they agree at every value of their parameter's type that meets its preconditions, the function's *domain*: a `Nat -> Int` is compared at every `Nat`. So `fn ident x -> r : x~Nat, r~Int` (`x`) and `fn clamp` (`if x > 0 then x else 0`), which agree at every `Nat`, are equal: `ident == clamp` follows from `forall x : x~Nat, ident x == clamp x` by `funext` (§9.8), and `ident != clamp` is not proved. No program observes it, since `==` never compares functions in compiled code (#614). `==` and `!=` compare at the join of their two sides' types (§7.5), whatever order the sides are written in: a function type's join has the smaller domain, so `ident == id_int` and `id_int == ident`, for `fn id_int x -> r : x~Int, r~Int` (`x`), both compare two `Nat -> Int`s and are true, and so are `nats == ints` and `ints == nats` for a `List (Nat -> Int)` and a `List (Int -> Int)` whose functions agree at every `Nat`, and `Some ident == Some clamp`. The prover writes a function value as Z3's array over its parameter's sort, which has more values than the domain, so at a comparison it *restricts* each side to the type compared at: a function `k` is `lambda x. ite(D x, k x, d)`, where `D` is what a value of the parameter's type satisfies (its refinement, its membership, below; for a curried function, each parameter's, and the result restricted too) and `d` a value of the result's sort, the same in every query; a tuple's parts and a datatype's fields are restricted alike, a datatype's value by a function of its type, defined by an axiom at its applications, so a list is restricted however long. Two restricted functions are equal exactly when they agree on the domain, which array extensionality decides. A function given to a function Z3 can't see into (uninterpreted, or a class's at a dictionary Z3 can't see into) is restricted to the parameter's type too, so functions equal there give equal results (`bind_ext`). Everywhere else a function value is Z3's array as it is: the prover observes it only by applying it to values of its parameter's type and by comparisons, which restrict it. A comparison of values holding functions of a type the prover can't take apart (one computed from a value) is outside the fragment (E0451).

**A type parameter's values (#1069).** In a generic proof, a type parameter is an uninterpreted sort whose values are only those of its members, a predicate of which the prover knows only that it holds of the values the program has: a parameter, a local, a pattern's variable, a field, a call's result, whose type is the parameter. A value of a datatype is a member of its type when its constructor's invariants hold and its fields are members of their types, however deep: a `List a` all of whose elements are members of `a`, a `List Nat` all of whose elements are non-negative. The prover states this as facts at the terms a query has, never as a definition it unfolds: a member's fields have what their types say, a field's own membership where the field is read; and a value a constructor builds of members, meeting its invariants, is a member. Of the values the program has, membership is assumed, as the parameter's is, in a query where it guards a fact (#1089). Every fact quantified over a type holds of its members only: a refined function parameter's promise, a `forall` premise, the postconditions a function value's calls have for every argument. So a value Z3 makes up, of which none of them is known, gets nothing from them; array extensionality's witness of two functions that differ is one. At an instance `a = T`, a member of `a` is a value of `T` (any value of its sort where `T` has no refinement), so a generic proof holds at every instance. With `fn at k x -> r : k~(a -> b), x~a, r~b` (`k x`),

```checkers
lemma from_promise h k : h~(a -> b), k~(x~a -> (r~b, r == h x))
    ensures at k == at h
```

is proved, and so is `ensures forall x : x~a, at k x == at h x`: `at k` and `at h` agree at every member of `a`, and functions of `a` are compared there (above). At `a = Nat`, where `ident` and `clamp` keep the promise, it says they are equal as `Nat -> Int`s, which they are, though they differ at `-1`. Equally `k~(x~List a -> (r~b, r == h x))` says nothing of a list holding a value Z3 makes up, nor `k~(x~List Nat -> (r~Int, r == h x))` of a list holding `-1`, nor a promise over a record of one whose invariant fails, and none of them is needed: such a value is outside the domain, where the two functions are not compared. An array's elements are not yet part of its membership (#1085). An array is a member of its type when its elements are members of theirs, every one: `Array U8` all below 256, `Array a` all members of `a`; a string, when its bytes are (#1085). As for a datatype, these are facts at the terms a query has: a member's element has what its type says where it is read (`xs[i]`), and an array built of members is a member where whether it is one is asked: a unit, `xs ++ ys`, a slice (a sequence pattern's rest), the empty array. So `k~(x~Array U8 -> (r~Int, r == h x))` says nothing of a sequence holding `300`, which is outside the domain, where `at k` and `at h` are not compared: `at k == at h` is proved, and so is `ensures forall x : x~Array U8, at k x == at h x`. A query Z3 is asked without the quantified facts a membership predicate guards (a weaker query, above) leaves out the predicate, and the facts that values are members, too.

A type equation (#209) is never given to the prover, as a fact or a goal: types are written with their representatives first (§9.3), so the two sides of an equation have one sort, and a value of a refined representative brings its refinement (under `Seq.Elem s == U8`, each element is below 256). So that a class's type can have its representative's sort, a dictionary's datatype takes its class's types' sorts as parameters after its type parameters' (`(Seq s E)`, `E` the sort of `Seq.Elem s`): under `Seq.Elem s == U8` the dictionary's functions' fields have `Int` elements.

Code with a type error never reaches Z3: every term is translated with its sort, and a term whose parts don't have the sorts its place needs (an operator the type checker rejected, such as `<` on a record) is code with a type error, as an elaborated error is. A fact or condition containing one is left out of every query (whether the conditions can all hold, E0457, and whether a branch can run, too); an obligation whose goal contains one is not asked, and the type error is its only diagnostic (were no type error reported, which would be a checkers bug, it is reported outside the fragment, E0451). If Z3 rejects a query, which is a checkers bug, the obligation is reported unproven, never proven. A definition recursing by `decreasing` is given to Z3 only where its recursion ends: `f x = if D then body else f#outside x`, where `D` is its `Nat` parameters being non-negative and, if its termination depends on them, its preconditions; elsewhere its value is unknown, so an equation such as `half 0 = 1 + half 0` (no solution) never reaches Z3. Z3 unfolds a recursive definition one case at a time, as the search needs it, where it can split the body into cases: at an `if` or `match` whose condition calls no reflected function. A recursive definition with no such condition would be one case, unfolded at every application, including those its unfolding makes, without end, so that whether a goal near it is proved depends on the order of the facts and how they are written: one recursing over a sequence pattern (`match xs` with `x :: rest`, the `match` on `uncons xs`), or on `if is_digit c`. In such a definition, a condition that calls only reflected functions that don't recurse calls them as Z3 expands them in place, so Z3 splits there (#355). A recursive call under a condition Z3 can't split (one calling a reflected function that recurses) is unfolded whenever the conditions above it hold of the call's own arguments, so where they hold of them as soon as of the parameters (there are none, or they name only parameters the call passes unchanged, as a `decreasing` definition's `D` does when the recursion keeps its `Nat` parameters), Z3 would unfold the call, and each call it makes, without end. There the condition is passed to a reflected definition of its own as a `Bool` parameter, which Z3 splits on, so each unfolding waits for the search to decide the condition (#409). Calls in specifications must meet their callees' preconditions, as calls in bodies do, so a specification can't name a value no program computes. Each condition may rely on those written before it, as facts: in a function's signature, a constructor's list, and a record's fields, where the conditions of the fields before it come first (#108); a call in a typing, on every condition that doesn't depend on it (§7.1).

**Names.** A query names each of the program's symbols (functions, constants, locals, datatypes, constructors, fields, sorts) by its name (qualified by its module, for a declaration) after a `#`, quoted: a function `unit` in module `seq` is `|#seq.unit|`, and the prelude's `Some` is `|#std.prelude.Some|`, its tester `|is-#std.prelude.Some|`. Z3's names are SMT-LIB simple symbols, which never have a `#`, so a program's names never meet Z3's (#431).

**Equal arrays** (#75). Z3 doesn't conclude that two sequences are equal from their elements, so an obligation whose goal is `xs == ys` on arrays (`Bytes` too) is also proved by `len xs == len ys` and `xs[w] == ys[w]` at a fresh index `w`, where `0 <= w < len xs`. A `forall` in scope over one variable of type `Nat` or `Int` is given at `w` (as at a `forall` goal, §9.9; not one over a refinement of them, which may not hold at `w`), so a lemma whose `ensures` is `forall k : k~Nat, k < len xs, xs[k] == ys[k]`, brought in with `have`, proves `xs == ys`. Only a goal that is the equality itself: for one inside `and`, `if` or another expression, `array.ext` and `bytes.ext` state the rule as lemmas.

Lemmas are not added automatically; `have` brings one in.

### 7.4 Assumptions (#495)
Beyond the parts of the compiler that are trusted (§1), a program's proofs rest on two kinds of fact accepted without a proof. An **axiom** (#552) is a standard-library lemma whose proof is `__builtin`: a fact about a function implemented in the runtime, trusted like that code, or one true of the prover's model that no proof can reach (`std.monad.funext`, function extensionality, §9.8, at types whose values are all of their representation's, §7.3). Only the standard library declares one (E0356), so which axioms there are is a property of the standard library, found in `stdlib/` by their `__builtin` proofs, not of a program. An **`admit`** (#507) is an unproven assumption. No command lists what a program's proofs rest on: there is no trust ledger, and no `checkers trust` (#423).

Development builds allow an `admit`; `checkers build --release` (M18, #604) refuses a program that relies on one anywhere in what it loads (its own modules, its dependencies and the standard library), with error E0455 at each `admit` and exit status 1. Axioms (#552) are allowed. For now `--release` does nothing else.

A program is proved before it runs: `checkers run` and `checkers build` run or build only a program with no errors (exit status 2 otherwise), and there is no way to run one whose obligations aren't all proved (`--unverified` is gone, #380). An `admit`'s fact is assumed, not proved, so native code keeps the run-time checks of §13.3 in a program that relies on one.

### 7.5 Refined types inside types (M10, #576, #575, #580, #579, #578, #583)

#554 made a refinement inside a type mean what it says, for refinements written as aliases. M10 lets them be written in place, puts predicates on function types, and compares refinements by implication.

```
type Big = n~Int, n >= 5

fn at_least k x -> y : k~Int, x~Int, x >= k, y~Int, y >= 0
    x - k

# #576: an inline refinement; the same type as `List Big` (#575).
fn shift xs -> ys : xs~List (n~Int, n >= 5), ys~List (m~Int, m >= 0)
    list.map (at_least 5) xs          # #578: allowed; #579: `n >= 5 ⇒ n >= 5`

# #580: the call obliges `x >= 5`; its result is known to be `>= 0`.
fn apply f x -> r : f~(x~Int -> y~Int, x >= 5, y >= 0), x~Big, r~Int, r >= 0
    f x
```

Failures:

```
fn too_strict xs -> ys : xs~List Big, ys~List Int
    list.map (at_least 7) xs
```

```
error[E0450]: cannot prove that `at_least 7` can be called here
 --> example.ck:2:14
  |
2 |     list.map (at_least 7) xs
  |              ^^^^^^^^^^^^ `list.map` may call this with any `Big`
  = note: it needs `x >= 7`
  = note: counterexample: x = 5
  = help: pass a function that accepts every `Big`
```

**How it is checked.** An inline refinement is an anonymous alias, so #554's machinery applies unchanged: obligations where a value is built, variance through type arguments. What changes is the comparison of two refinements in one position: by implication for any value (#575), proven by Z3, where #554 asked for the same alias. One alias at different arguments is two refinements, compared by their predicates with the arguments put in, at the top and at any depth (#450): for `type Above lo = n~Int, n > lo`, `Some x` with `x~Above 0` is no `Option (Above 10)` without a proof of `x > 10`. A type's own declaration gives the variance of its parameters (covariant where strictly positive, as tuples' parts are, and mentioned by no type equation of the type, its header's or a constructor's: equal types are identical (§9.3), and a constructor's equation fixes the parameter for its values (§5.2), so such a parameter is invariant; `record Same a b : a == b` holding no `a`, a `Same Nat Nat` is still no `Same Int Nat`), from where it is declared on, so `Pair Nat (j~Nat, i < j)` is a `Pair Nat (j~Nat, i <= j)` in its own module too (#156); an abstract type's marks are what importers and the rest of its module see (#511). A type constructor parameter (`m` in `m Int`, §9.8) has no declaration, so nothing gives its parameters a variance: its arguments are invariant, at any depth, as are those of a definition applied to types that isn't unfolded (#1006). A `m (n~Int, n >= 5)` is no `m Int`, since `m` may take its argument as input (`record Takes x` with a field `f~(x -> Nat)`), and a `m Int` is no `m (n~Int, n >= 5)` (E0262 for both, with a `note:` that nothing says how `m` uses its argument); an `if` whose branches are a `m Even` and a `m Odd` has the first branch's type, and a value of type `m a` decides `a` exactly, as a `Cell a` does (below). In an invariant position two refinements must match: each must imply the other, for any value, and each way that can't be proved is E0450, saying which refinement the value holds and which is expected (for `c~Cell (n~Nat, n < 10)` where a `Cell (n~Nat, n < 20)` is expected, "cannot prove that every `(n~Nat, n < 20)` is a `(n~Nat, n < 10)`", as `c` holds `(n~Nat, n < 10)` values where exactly `(n~Nat, n < 20)` values are expected). Where a parameter without a mark makes two types differ (E0262, or such an E0450), a `note:` says it has no polarity mark; the `help:` that its module can mark it `+` is given only where the error is in the type's own package, since only that package can change the module (as for private names, §6 rule 7). Two tuple types are compared part by part, grouped as they are unified (#673): `(a, (b, c))` is `(a, b, c)`, so regrouping keeps every part's refinement to check, and a `List (Int, (Int, Int))` is no more a `List (Int, Nat, Int)` than a `List (Int, Int, Int)` is (E0262, #455). For function types the comparison runs both ways (#579): preconditions contravariantly, postconditions covariantly. A function type's type equations (§9.3) are compared where its preconditions are, but as types are, not by the prover: each equation of the parameter that must be implied follows from those of the other side's, equal meaning identical, so they are never weakened as a predicate is; in an invariant position, both ways. All of these are about one value or one argument at a time, so they need no induction.

**The type of an `if` or `match` (#889).** Where nothing gives an `if`'s or `match`'s type (`let f = if c then g else h`, `(if c then g else h) x`, a block's last expression), it is the join of its branches' types; as a `do` block's line (`j <- if c then a else b`, §9.2) it is a computation of the block's monad, and what it gives is the join of what its branches give: the least type holding every branch's value, at any depth. No branch's type decides another's, so the order of the branches never decides whether a program checks; a lambda branch's parameters take an earlier branch's parameter types without their refinements. Each branch's part of the join is under its **condition**: the branch's path condition (§7.1), as far as it is about values in scope at the `if` (`c`, `not (c)`; for a `match` arm, the literal it matches, the others' negations in a `_` arm, and its guard). An arm's equation (`k == Some x`) binds the pattern's names, so outside the arm it says only which constructor `k` is: `k != None` where every other constructor has no fields (`xs != []`), else a `match` on `k`; a branch with no condition that can be said has none. A refinement joins by the disjunction of the branches' predicates, each under its condition: for `type Even = n~Int, n % 2 == 0` and `type Odd = n~Int, n % 2 == 1`, `if c then e else o` is a `(n~Int, c and n % 2 == 0 or not (c) and n % 2 == 1)`, so `fn pick c e o -> r : c~Bool, e~Even, o~Odd, r~Int, c implies r % 2 == 0` proves from the type alone; a branch with neither a refinement nor a condition leaves none (an `Even` and an `Int` give, under `if c`, a `(n~Int, c and n % 2 == 0 or not (c))`, and without conditions an `Int`). Numbers join by the hull of their ranges (#616), with each branch's range, under its condition, where it says more than the hull: for `a~(n~Nat, n <= 4)` and `b~(n~Nat, 3 <= n, n <= 8)`, `if c then a else b` is a `(n~Nat, n <= 8, c and n <= 4 or not (c) and 3 <= n and n <= 8)`; without conditions, ranges whose union is the hull give just the hull, and two with a gap between them each their own (`(n~Nat, n <= 8, n <= 1 or 7 <= n and n <= 8)`). A type constructor's arguments join where it is covariant in them (`List Even` and `List Odd` give a `List (n~Int, c and n % 2 == 0 or not (c) and n % 2 == 1)`), meet where it is contravariant (below), and where it is invariant they join only if they are the same: otherwise the value has the first branch's type, and each other branch is checked against it as against an expected type (`if c then a else b` for `a~Cown Even` and `b~Cown Odd` is E0450, "cannot prove that every `Odd` is a `Even`"). A function type joins as a function that may be any of the branches': it takes what every branch's function takes and gives what any of them gives. Its parameter is the meet: each branch's preconditions, each implied by its condition (`c implies x > 3`), as they are where it has none; its result is the join: the disjunction of the postconditions, each under its condition. A call of it owes those preconditions (§7.1): with `fn f x -> r : x~Int, x > 3, r~Int` and `fn g x -> r : x~Int, x < 6, r~Int`, `(if c then f else g) 5` is accepted, and `(if c then f else g) 2` is E0450 (`c implies x > 3`), as is `… 7` (`not (c) implies x < 6`); where `not c` is known, `… 2` is accepted.

**The type `==` compares at.** `==` and `!=` take two values of one type, as `fn eq x y -> r : x~a, y~a, r~Bool` would, and their two sides decide it as two arguments decide a type parameter (below): neither side decides the other's, and the type compared at is their join. So `x == y` and `y == x` are both typed, or neither, and mean the same: for `n` a `Nat` and `i` an `Int`, `n == i` compares two `Int`s, as `i == n` does (numbers compare by value, whatever their ranges); for `s` a `Sorted` (`type Sorted = xs~List Int, sorted xs`) and `xs` a `List Int`, `s == xs` compares two `List Int`s; a refinement of one side is never asked of the other, so `bs == [300]`, for `bs` a `List U8`, compares two `List Int`s (and is `False`); for functions, the join's parameter is the meet of theirs, so `ident == clamp_int` and `clamp_int == ident`, with `ident` a `Nat -> Int` and `clamp_int` an `Int -> Int`, both compare at `Nat -> Int`, which matters to the prover alone (§7.3: compiled code never compares functions). An empty list says nothing of the join's element type (nor does it in an `if`'s branch): `cs == []`, for `cs` a `List Char`, compares two `List Char`s. Where the two types have no join (`Cown Nat` and `Cown Int`, `Cown` being invariant; `a` and `Int`; `Int` and `String`), the right side is reported against the left side's type; where only the left side is a number literal, the left against the right's (`1 == s`, for `s` a `String`: "this is a number, not a `String`").

**Several values deciding one type parameter.** Where a call's type parameter is decided by two or more of its arguments (`pick m n` for `fn pick x y -> r : x~a, y~a, r~a`, or `push m ns` for `x~a, xs~List a`), or a list literal's element type by its elements, no value decides it before the others: each is checked against a type of its own, and the parameter is their join. Only an expected type of the call that fixes it decides it first (§4): `pick m "four"` where a `String` is wanted is E0201 at `m`. Numbers join by the hull of their ranges (as the branches of an `if` do, #616): for `m` a `(n~Nat, 1 <= n, n <= 4)` and `n` a `Nat`, `pick m n` and `pick n m` are both `Nat`, `[m, n]` and `[n, m]` both `List Nat`, and for `k` a `(n~Nat, 5 <= n, n <= 8)`, `pick m k` is a `(n~Nat, 1 <= n, n <= 8)`. A literal, or another value known at compile time (§8.9), whose type nothing else gives is its own range (`pick m 100` is a `(n~Nat, 1 <= n, n <= 100)`). Values of the same type join to it (two `Small`s give a `Small`); other types join as an `if`'s branches do (above), without path conditions: a type constructor's arguments by its variance (`List (n~Nat, 1 <= n, n <= 4)` and `List Nat` give `List Nat`), other refinements by the disjunction of their predicates (a `NonEmpty` and a `String` give a `String`, an `Even` and an `Odd` a `(n~Int, n % 2 == 0 or n % 2 == 1)`). A value whose type holds the parameter in an invariant position (a type parameter whose variance is invariant, below, at any depth: `c~Cell a`, `cs~List (Cell a)`) decides it exactly, as an expected type does: no join widens it, since that value would no longer fit. For `take c x -> r : c~Cell a, x~a, r~Int` and `cell_nat` a `Cell Nat`, `take cell_nat (-5)` and `take_late (-5) cell_nat` (its parameters swapped) both make `a` a `Nat`, and the error is at `-5` (E0450, "cannot prove that `(-5)` is a `Nat`"); where two such values disagree, the first decides. Each value is then checked against the join as against any expected type, so the order of the arguments never decides whether a call checks. A type parameter that a parameter's function type mentions (`f~(x~a -> b)`) is still decided by the arguments in order, since a join could ask a function to accept more than it does.

A function type's precondition may mention a parameter of the enclosing function given after it, as `list.contains xs x` does in `fn all p xs -> r : p~(x~a -> Bool, list.contains xs x), xs~List a, r~Bool` (§9.3, #102). The function promises to call `p` only with elements of `xs`, and callers may pass a function that only accepts those.

**What stays out.** Gaining a refinement through a type argument of an existing value (`List Int` as `List Big`) still needs a proof about every element: still E0262, until the prover supports induction for it (#554). Function types in types (a list of refined functions) follow the same rules through variance.

---

## 8. Effects, capabilities, and concurrency

Decisions #531, #518, #516, #529, #517, #519, #525, #522, #527, #1008. Worked examples: `examples/wc.ck` (a CLI tool using authority capabilities), `examples/copy.ck` (linear resources), `examples/log.ck` (cowns and `when`), `examples/parallel.ck` (`par`, `fork`, `join`).

### 8.1 Actions (#1008)

Every Checkers function is a mathematical function: the prover relies on `f x == f x`, whatever `f` is. So no call performs an effect. A builtin that reads or changes the world outside the program, the clock or the scheduler returns an **action**, a value of type `Io a`: running it may do those things and gives an `a`. Building an action does nothing; only the runtime runs one: `main`'s (§8.2), a behaviour's (`when`, §8.5) and a fork's (§8.6). There is no function from `Io a` to `a`.

```
export abstract enum Io +a          # std.io, built in
instance Monad Io                   # pure, bind (§9.8), with its laws as axioms
```

Actions are joined with `std.monad`'s `bind`, written as a `do` block (§9.2):

```
fn greet term -> r : term~Term, r~Io Nat
    do
        terminal.print_line "your name?" term
        line <- terminal.read_line term
        match line
            Ok (Some name) -> pure (len name)
            _              -> pure 0
```

- `pure x` is the action that does nothing and gives `x`; `bind act k` runs `act`, then the action `k` makes of what it gave. `bind` takes its continuation `k~own (a -> Io b)`, called exactly once, and its action `act~own (Io a)`: either may hold a resource (§8.4).
- **To the prover `Io` is an abstract sort** (§7.3): `pure`, `bind` and the builtins are uninterpreted, and the monad laws (`left_id`, `right_id`, `Monad.assoc`) are axioms, true of actions compared by what they do. Nothing says that two actions differ. A builtin's promise about its result is the refinement of its action's result type (`r~Io (n~Nat, n > 0)`), which the variable a `do` block's line binds has (§7.1).
- **Every builtin with an effect returns `Io`**, as `tests/std.rs` checks against the runtime's list of them: `std.terminal`'s, `std.files`'s but `within` and `describe`, which touch nothing outside the program (`within` only restricts what later operations may reach), `std.proc`'s, `std.env`'s, `cown.new`, `future.fork` and `future.join`, and `std.time`'s `now` and `sleep`. In native code such a builtin takes one more argument, the world, which only the runtime has (§14).
- **Loops are `partial`.** A function that builds an action by recursion that isn't structural (a server reading requests until its input ends) is `partial fn`, and so is everything that refers to it, up to `main` (§5.3). `partial` keeps its meaning: never in types or proofs, never run when compiling.
- **Compile time runs no action** (§8.9): staging, `check`, known values and folding may build actions, and keep them as static data, but nothing then has a world to run one on.
- **`==` never compares actions** in compiled code, as for functions (#614): `act == act` is true to the prover and would be false at run time between two closures. No descriptor shows an action (§9.11).

**Actions that may fail** (#1008). `std.io` declares `IoResult e a`, an action giving `Result e a`, as a monad of its own (Haskell's `ExceptT e Io`): in a `do` block at `IoResult e`, a line that fails stops the block with its error, and a line's value is what an `Ok` held.

```
export record IoResult e a           # std.io, library code
    run~Io (Result e a)
instance Monad (IoResult e)          # pure x gives Ok x; bind stops at an Err
instance Functor (IoResult e)        # fmap maps an Ok's value
export fn lift act -> r : act~Io a, r~IoResult e a              # an action that doesn't fail
export fn from r -> m : r~Result e a, m~IoResult e a            # a result, doing nothing
export fn fail err -> r : err~e, r~IoResult e a                 # stopping with err
export fn catch mx h -> r : mx~IoResult e a, h~(e -> Io a), r~Io a
```

`catch mx h` runs `mx`, and if it stops with an error `e`, then `h e`. Lifts are explicit: a line of another monad in a `do` block at `IoResult e` is E0235 (§9.2), whose `help:` names `io.lift` for an `Io` line and `io.from` for a `Result` line. Both instances' laws are proved, from `Io`'s and `funext` (§9.8); `std.io` also gives `Io` a `Functor` instance (`fmap g act` binds `act` to `pure (g x)`), its laws proved the same way. `IoResult` is a one-field record, so at run time it is its action (§13.1).

**Capabilities** stay, as authority only. A builtin with an effect takes one: `terminal.read_line term` a `Term`, `files.read path fs` an `Fs`. Code can only touch what it is handed: a JSON library that never receives an `Fs` cannot read files, and its type proves it. Capabilities come in two kinds (#518):

| Kind | Examples | Surface behaviour |
|---|---|---|
| **Authority** | `System`, `Term`, `Fs`, `Env`, `Proc`, `Net`, `Clock`, `Sched` | copied on use, dropped when unused; written without `own` |
| **Resource** | `File`, `Child` | linear by type (#533): used exactly once, threaded through the actions that use it, closed explicitly; `own` may be written |

### 8.2 The root capability and `main` (#531, #517)

```
export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
```

`main` may also be a constant whose value has this type: `export let main = go` (#668). `main` can't have a precondition, because the runtime proves nothing about its arguments (E0366). A type left out of `main`'s signature is this one; a type written that differs is E0366.

The runtime calls `main` with the command-line arguments, as bytes (§13.4), and the root capability, and runs the action it gives; the action's result is the exit code. `System` is a prelude record of authority capabilities:

| Field | Type | Authority |
|---|---|---|
| `term` | `Term` | stdin, stdout, stderr (each also as a `File`, #611), terminal modes |
| `fs` | `Fs` | the file system |
| `env` | `Env` | environment variables, working directory |
| `proc` | `Proc` | spawning and signalling processes |
| `net` | `Net` | sockets |
| `clock` | `Clock` | time, sleeping |
| `sched` | `Sched` | creating cowns and scheduling behaviours (§8.5) |

A program takes what it needs with a record pattern, `let System { fs, term } = sys`, or a field, `sys.fs`. Capabilities can be **attenuated**: `files.within dir fs` is an `Fs` confined to `dir`: a restriction on what operations through it may reach, which touches nothing itself and never fails. Passing only an attenuated capability to a function bounds what it can do.

`ExitCode` is an enum: `Success`, `Failure n` with `n~U8, n > 0`.

**Time (#313).** `std.time` reads the clock with a `Clock`:

```checkers
export abstract enum Instant          # a reading of the monotonic clock
export record Duration                # never negative
    ns~Nat

export fn now c -> t : c~Clock, t~Io Instant
export fn since later earlier -> d : later~Instant, earlier~Instant, d~Duration
export fn add t d -> u : t~Instant, d~Duration, u~Instant
export fn sleep c d -> r : c~Clock, d~Duration, r~Io ()
```

- An `Instant` is opaque: no number can be taken out of it, only the `Duration` between two (`since`), and it compares with `<`, `<=` and `==`. It is not the time of day (a wall-clock type will be another, `Timestamp`). The clock counts while the machine is suspended: `CLOCK_BOOTTIME` on Linux, `CLOCK_MONOTONIC_RAW` on macOS (`mach_continuous_time`, unlike `CLOCK_UPTIME_RAW`, which stops; Apple's `clock_gettime(3)` and Libc's `clock_gettime.c`).
- `since later earlier` is zero when `earlier` is after `later`, as Rust's `Instant::duration_since` is: the order of two readings can't be proved.
- Durations add and compare (`+`, `<`, `<=`, `==`). Each is written with its unit: `Duration ns`, `millis n`, `secs n`; a bare number is not a duration.
- `now c` is the action of reading the clock; `sleep c d` the action of waiting for `d` at least, by the same clock. A sleeping behaviour holds no thread: it is a timer in the poller (§13.8).
- Compile-time code runs no action, so it can't read the time (§8.9).

### 8.3 Authority capabilities: copied on use (#518)

An authority capability can be used any number of times, and an action built with one can be run any number of times:

```
contents <- files.read path fs
listing <- files.list dir fs
terminal.print_line "done" term
```

**Closures and actions.** An authority, a closure that captured one (a lambda, or a function applied to some of its arguments) and an action built with one may be used any number of times: `let g = \u -> files.read p fs` may be called twice, passed to `list.map`, returned or stored, and the enclosing code keeps using `fs`. Each call of `g` with the same argument is the same action; running it twice reads the file twice. Only a closure or an action that holds a resource must be used exactly once (§8.4).

**What it costs.**
1. *No proven ordering between actions on one authority.* At runtime, the actions of a `do` block run in order. The prover knows nothing of what they do, so "a read after a write returns what was written" is not provable through `Fs`. Orderings that need proofs go through resources (§8.4).
2. *Concurrent behaviours can race on the operating system* (two forks writing one file), as in any language.

### 8.4 Resources: linear, threaded through actions (#516, #658, #1008)

A resource is an open, stateful thing that must be released: an open `File`, a `Child` process. It has multiplicity 1, implied by its type (#533), and must be consumed exactly once, as must any value that contains one. A generic function accepts a resource only through an `own` parameter (`v~own a`, #545). A `match` on a name that holds one consumes it in each arm on its own, whatever the other arms do: an arm takes it apart (its patterns' names are its parts) or uses it whole (a name the arm binds to the whole value, or the name matched on), not both. In `match ks` with arms `[a, b] -> both a b` and `other -> all other`, each path uses `ks` once (#1031). A resource used on some paths and not on others is E0402, at its name, with a label at each arm of the `match` (or branch of the `if`) that doesn't use it: "`skips` doesn't call `k` here" (#1055). Forgetting to `close` a file or `wait` for a child is a compile error, which proves, for free, that the shell reaps every child it spawns.

Operations on a resource consume it and give a fresh one together with their result, `(result, resource)`, with the resource last. A `do` block's line takes the pair apart and rebinds the resource's name:

```
(line, f) <- files.read_line f        # Io (Result IoError (Option Bytes), File)
(_, f) <- files.write_bytes b f
closed <- files.close f               # Io (Result IoError Unit)
```

Because each operation consumes the previous token, the prover sees the operations in sequence; this is where ordering proofs about effects (§8.8) live.

Resources are created by actions with authorities, e.g. `files.open path fs` gives a `Result IoError File`.

**Actions that hold a resource (#1008).** A call giving an action, given a resource (or a closure or action that holds one, itself or inside an argument), makes an action that holds it: `files.close f` is an `own (Io (Result IoError Unit))`, an action to run exactly once. An action is a function of the world, so the call is a partial application, and the rules for closures below hold of it by its type: it is used, by being run, exactly once; a value that holds one is a resource; an `Io a` may be given where an `own (Io a)` is expected, and an `own (Io a)` where an `Io a` is, nowhere (E0401: "this is `own (Io Unit)`: an action to run exactly once"). A function or a lambda whose result is an action may return one that holds what it is given or holds, as may a `do` block's last line, its only line too: its caller's call holds that in turn. So a lambda's type gives its result as `Io a` even where its body's action holds what the lambda captures (`\_ -> close file` is an `own (Unit -> Io Unit)`), and a function whose result is an `own (Io b)` may be given where one whose result is an `Io b` is expected: a call of either holds what the function and its arguments hold. `own` on a parameter, a result or a field of an action type is that type (`act~own (Io a)`), as on a function type. A `when` whose body uses a resource moves it into the behaviour: its action holds it.

**Resources across a `do` block's line.** A resource may be live across a line of a `do` block (used by a later line) only where the block's monad is known and its `bind` takes its continuation `own`, so runs the rest of the block exactly once: `Io`. Elsewhere (`Result e`, `Option`, a monad variable `m`) it is E0401 at the line, naming the resource and the monad: "`f` is held across this line, but the `do` block's monad, `Result String`, may not run the rest of the block exactly once". `Io`'s `pure` takes its value `own` (§9.8), so a block may give a resource back: `pure (line, f)`. `Monad`'s doesn't: through the class, or at another instance, `pure` may copy its value, and a type wrapping an action (`record Job a` with a field `run~Io a`) may be an instance, its `pure x` an action that holds no resource.

**Closures that hold a resource (#658, #471, #720).** A closure that uses a resource or an `own` value (a lambda, or a function applied to some of its arguments) is a resource. Its type says so: `own (a -> b)`, a function to call exactly once. The checker infers it (`let k = \_ -> close file` gives `k` the type `own (Unit -> Unit)`, and `close_with file`, for `fn close_with f n`, is an `own (Int -> Unit)`), and everything the rules for resources say holds of it, by its type:

- It is used, by being called, exactly once: called where it is made, bound with `let` and called once, passed on, or returned. A value that holds one is a resource too (`Some k` is an `Option (own (Unit -> Unit))`, `(k, 1)` a `(own (Unit -> Unit), Int)`), and so is what a `match` or `let` takes out of it. A pattern or `let _ =` that discards one is E0404; reading another field of a record that holds one is E0406. A generic function takes one through an `own` parameter, like any resource (`id k`, for `x~own a`, is an `own (Unit -> Unit)`).
- `own (a -> b -> c)` is a function of two parameters, called once: given its first argument, it is an `own (b -> c)`. `own` written on a type that isn't a function type (`own Int`, `own a`) is E0358.
- A function that may be called any number of times may be given where an `own (a -> b)` is expected. A function to call exactly once can't be given where a function type without `own` is (`a -> b`), wherever in the type: itself, a function's result (`opener`, an `Fs -> own (Int -> Unit)`, where an `Fs -> Int -> Unit` is expected) or a type argument (an `Option (own (Int -> Unit))` where an `Option (Int -> Unit)` is). As an argument, a function's result, a constructor's field or a value of a declared type, it is E0401, reported at it, with help to declare that parameter, result or field with `own` where it is needed, as declared (a generic one over its type's or function's parameters: `run~own (Unit -> a)` of `record Later a`). A parameter or field whose type as declared has no function type there (`Some`'s `x~a`, a generic function's `x~own a`) takes any type: the type expected of the call decided its type parameter, so the call (`Some k`, an `Option (own (Unit -> Unit))`) is what doesn't fit, and it is reported in turn, at that type: a function's declared result (help: declare the result `r~Option (own (Unit -> Unit))`), a parameter's or a field's type. So is a tuple or a list whose item doesn't fit (`(k, 1)`, `[k]`), and a lambda whose result doesn't (`\_ -> Some k`, help: `r~own (Unit -> Option (own (Unit -> Unit)))`). A branch of an `if` or `match`, or a block's result, is where the `if`, `match` or block is.
- The branches of an `if` or `match` whose type is inferred share it with `own` wherever one of them has it, at any depth, whichever branch comes first: in `if c then (\_ -> ()) else k`, with `k~own (Unit -> Unit)`, the value is an `own (Unit -> Unit)`, and in `if c then (\_ -> (), True) else (k, False)` an `(own (Unit -> Unit), Bool)`. So do a list's elements, and the branches of a `do` block's line (`j <- if c then a else b`), where the line is an action that holds a resource if any branch is one.
- On a parameter, a result or a field whose type is a function type, `own` is that type: `f~own (Unit -> a)` is a parameter of type `own (Unit -> a)`, which takes a closure that uses a resource and calls it exactly once; a result `k~own (Unit -> Unit)` may be one, and its caller calls it exactly once; a field `run~own (Unit -> Unit)` holds one, which makes its record a resource.
- In a function's body, a type variable that an `own` parameter's type mentions (`a` of `x~own a`) may be a resource, so a value whose type mentions it is used exactly once there: `let p = Some x` is. Not what a parameter declared without `own` holds: its callers give it no resource, so a name that a `match` on it, or a `let` of its field, binds is used as any value is (`Id x -> k x` in `match mx`, for `mx~Id a` and `k~own (a -> Id b)`), unless its type is a resource itself (`File`).

**Streams (#611).** Every byte stream is a `File`: an open file, the standard streams (`terminal.stdin term`), and the pipes of a child process. The same operations read and write all of them:

```
input <- terminal.stdin term
(header, input) <- files.read_line input       # Content-Length: 52
(body, input) <- files.read_exactly 52 input   # (Result IoError Bytes, File)
files.close input

spawned <- proc.spawn b"ckc" [b"check", b"--json", path] (Streams Discard Pipe Inherit) p
match spawned
    Ok (Spawned child () out ()) ->            # out~File: only stdout is piped
        do
            (text, out) <- files.read_rest out # (Result IoError Bytes, File)
            files.close out
            code <- proc.wait child            # consumes the Child: Result IoError Nat
            …
    Err e                        -> …
```

`std.terminal`'s `read_line`, `read_all`, `print_line`, `eprint_line`, `write` and `write_bytes` read and write the standard streams through `Term` itself, an authority, so no `File` is threaded: `terminal.read_line term` gives `Result IoError (Option Bytes)`, the same line, end and error as `files.read_line` on `terminal.stdin term` (§13.4).

The fields of `Spawned ss` have types computed from `ss`:

```
fn pipe_end s -> t : s~Stream, t~Type
    match s
        Pipe -> File
        _    -> Unit

record Spawned ss : ss~Streams
    child~Child
    stdin~pipe_end ss.stdin
    stdout~pipe_end ss.stdout
    stderr~pipe_end ss.stderr
```

So a program gets a `File` for each stream it piped and nothing to handle for the others, and the checker makes it close each one.

`proc.run b"ckc" args input p` does the same in one call and returns `Output { code, stdout, stderr }`.

### 8.5 Concurrency: cowns and `when` (#529)

Data is immutable, so sharing it never races; parallel evaluation of pure code is always safe (`par`, §8.6). What needs coordination is a **resource or state shared by several concurrent tasks**: a table of running jobs, the terminal. For that, Checkers adopts Verona's *behaviour-oriented concurrency* (Cheeseman et al., OOPSLA 2023):

- A **cown** (concurrent owner) wraps a value. `c <- cown.new v sched` creates a `Cown a`. The cown handle may be freely shared; its *contents* are owned by the cown, and it can't hold a resource (E0405 at the call that puts it there, #643 k): its handle can be shared, so nothing would make sure what it held was closed. A resource stays with one owner, passed on through calls and the closures given to `future.fork` and `future.join`; a cown holds the rest of the state.
- A **behaviour** gets exclusive access to one or more cowns:

  ```
  when l = log, n = total using sched
      do
          terminal.print_line format"{len l}" term
          pure (l, n + 1)
  ```

  `when` is an action of type `Io ()`: running it *schedules* the body, which runs once it holds all the listed cowns at once. Inside, `l` and `n` are the current contents, with full ownership, and the body is an action giving the new contents, `Io` of them (a tuple, in the order listed; a single value for one cown). The `when`'s action reports only that the body has been scheduled, not that it has finished. The body may use authority capabilities from the enclosing scope (here `term`) and may schedule further behaviours with `sched`.

Guarantees, by construction:
1. **No data races.** Contents are only reachable inside a behaviour holding that cown.
2. **No deadlock.** All of a behaviour's cowns are acquired atomically; there are no locks to order.
3. **Causal order.** Two behaviours that share a cown run in the order they were scheduled.
4. **Each cown once.** A `when`'s cowns are distinct, proved like its invariant (below). Its body takes each cown's contents and hands back new contents for each, which only makes sense for different cowns: with one cown named twice there would be no right value to keep.

**Invariants.** A cown's content type can be a refinement (`type Log = entries~List String, len entries <= 100`). Every behaviour must return contents of that type, so it must re-establish the invariant: this is the lock-invariant rule of concurrent separation logic, enforced by ordinary type checking. Concretely, the prover checks two obligations (E0450): every value a `when` body's action gives satisfies the refinement, as a value of the body's type `Io Log` (`pure (append "x" l)` owes `len … <= 100`, a refined type argument, §7.1), and so does the value given to `cown.new` when the expected type is `Io (Cown Log)` (#554). Inside the body, the invariant of each cown held is a fact. A cown's type must match exactly (#554): a `Cown Nat` is never a `Cown Log`, so give the type where the cown is created, in the signature of the function that creates it (`fn new_log sched -> c : sched~Sched, c~Io (Cown Log)`).

**Distinct cowns.** A `when` naming two or more cowns has a third obligation (E0450): they are pairwise distinct, `ci != cj` for each pair (`==` on cowns is equality of the cown, not of its contents). Cowns whose types differ for every instantiation need no proof, since `Cown a` is invariant: a `Cown ()` is never a `Cown Shared`, nor a `Cown (List a)` a `Cown Nat`; a `Cown a` and a `Cown Nat` may be the same cown. A function whose `when` holds cowns it is given requires them to differ, as an ordinary precondition (`fn exchange x y sched : x~Cown Nat, y~Cown Nat, x != y, sched~Sched`), and its callers prove it, usually from what a `do` block's line knows of the cowns an action gives (§7.1): `c <- cown.new v sched` binds a cown different from every cown in scope. Cowns in a data structure are distinct where the structure says so, with `std.list`'s `unique` in a precondition or an invariant. Naming the same cown twice (`when a = c, b = c`) is always an error. None of this depends on the order types are inferred in: it is decided once the module's types are known, so a cown made by `c <- cown.new [] sched`, whose element type a later line gives, is as new as one made by `c <- cown.new [""] sched`, and a content type nothing in the program gives (`cown.new None sched`) may be any type: a `when` holding two cowns with such types holds two cowns of one type, which must differ, and a new one differs from the others.

**Results.** `when` is asynchronous: running it schedules the body and continues immediately, so the body's only outputs are the new contents of its cowns. A later behaviour on the same cowns sees them. To compute values in parallel and combine them, use §8.6.

**Actors** are a library on top: an actor is a cown holding its state, and sending a message (a function from the old state to the new one) is the action of scheduling a `when` on it. Session-typed channels (Neykova & Yoshida) can be layered the same way later.

### 8.6 Parallelism and fork/join (#525, #522)

Nothing ever blocks waiting for another task, except to join a future its own fork fills; this is what keeps deadlock impossible. Parallel work comes in two forms.

**Pure: `par`.**

```
let (l, r) = par (sort left, sort right)
let (a, b, c) = par (f x, g y, h z)
```

`par` takes a tuple literal with two or more components, evaluates them in parallel (work-stealing tasks), and returns the tuple. Every function is pure, so the components are too: they may build actions, which runs none. A component may not mention a `partial` function (called or as a value), E0302: itself, or through a local it mentions whose value may hold a function (a closure that captured one, a `let` defined as one), and theirs, whether or not evaluating it would reach it, reported at the component. A local whose value can't hold a function is a value already computed (`let r = spin n`) and holds none. To the prover `par t` is `t`, so a parallel `sort` keeps its proof, stays a pure function, and can be used in types.

**Effectful: `fork` and `join` (#658, #662).** Functions of `std.future`, both returning actions:

```
a <- future.fork sched (files.read b"a.txt" fs)
b <- future.fork sched (files.read b"b.txt" fs)
(x, y) <- future.join (a, b)
combine x y
```

- `future.fork sched act`, `act~own (Io t)`, is the action of scheduling `act` as a behaviour, giving a `Future t`.
- `future.join x`, `x~own futures ts`, is the action of waiting for `values ts`: the value of a future, or the values of a tuple of futures (`futures (Then a (Last b)) = (Future a, Future b)`, `values` the same without `Future`; `ts` is worked out from `x`'s type, #659). If a future isn't filled yet, the behaviour parks until it is (§13.8), keeping its cowns. Each join gets the future's value, so a future may be joined more than once (#656 m); a future of a resource must be joined exactly once (#643 l). Waiting is an action: a forked action may wait forever on input, while pure code always returns, so a `par` component can't join a future.
- The action `fork` runs may hold resources (§8.4), which move into the behaviour.
- A future is filled only by its own `fork`, whose action holds no cowns. Such an action can wait only for futures that existed before it, so waits form no cycle: a `join` always ends, even in a `when` body (#662 c).
- Behaviour bodies may use authority capabilities from the enclosing scope and may fork, join and `when` further.
- A resource used inside a `when` body, or an action given to `fork`, **moves** into the behaviour and is no longer available outside it. Two concurrent branches therefore can never share an open `File`.

**Ending the program.** The process exits once no scheduled work remains. The exit code is what `main`'s action gives.

### 8.7 Other effects

- **Non-termination:** `partial fn` (§5.3). A `partial` function cannot appear in types or proofs.
- **Errors:** `Result`, joined in `do` blocks (#508, #1008). No exceptions.
- **Algebraic effect handlers** (Koka, Effekt): not planned. Actions and `Result` cover the needs so far, and handlers complicate the prover.

### 8.8 Proofs about effectful code (later)

Capabilities and cown contents correspond to separation-logic resources (Iris, F\*'s Pulse). M3–M5 prove pure code. **A protocol is proved as a pure state machine (#574):** keep its state in a cown whose content type is a refinement (the protocol's invariant, §8.5), and make every behaviour apply a pure, verified transition function; the cown invariant obligations then prove the protocol at every step. Specifications over capability state itself (e.g. "after `files.write p b fs`, `files.read p fs'` returns `b`") are not scheduled.

### 8.9 Staging (M6, #501, #541, #549, #558, #560, #565, #570)

Underneath is Two-Level Type Theory (Kovács 2022): a compile-time stage and a runtime stage, with `Code a` (Kovács's ⇑a) for compile-time values that *are* runtime code, `quote e : Code a` for `e : a`, and `splice c : a` for `c : Code a`. Staging evaluates the compile-time stage away; the result is always a well-typed runtime program with no `quote`/`splice` left (Kovács §2.1.3, §5). The surface keeps all of that implicit in the common case:

```
# `n` is known at compile time; `x` is not.
fn power n x -> y : n~comptime Nat, x~Int, y~Int
    decreasing n
    if n == 0 then 1 else x * power (n - 1) x

fn cube x -> y : x~Int, y~Int
    power 3 x               # staged to: x * (x * (x * 1))
```

- **`comptime` binders (#541).** `x~comptime T` marks a compile-time parameter, like `ghost` and `own`. Every call must supply a value known at compile time (below). Inside the body, code that depends only on compile-time values runs at compile time: `if`/`match` on them pick a branch, and recursion on them unrolls. Everything else becomes runtime code.
- **Known values.** A value is *known at compile time* when it is a literal, a named constant (`let`) whose value is known, a `comptime` parameter, or a call of total functions (not `partial`, §5.3) on known values (`math.pow 2 32`), whether those functions are sealed (§6) or not. Every context that expects a constant accepts one, with the same meaning as the number written out: a `comptime` argument; a bound in a refinement (`n~Nat, n < math.pow 2 32` is a `U32`'s range); an operand whose value gives an arithmetic result's range (#616), and so a range type, an array's layout and the bounds native code uses (§14); a `Nat` by construction (#609 c); and a constant in compiled code, which is its value rather than a load of it. The value is computed at compile time: by the type checker's evaluation where that reaches it within its steps (as for types that compute, below), else by running the code as staging does. Checking, proving and running at compile time are layered, so that a function is never called on values it doesn't accept: a function runs at compile time only once its module is checked and *proved*, with no errors (an imported module is proved the first time one of its functions would run, and once per program: the proofs phase uses those proofs), and a function of the module being checked once it is proved, on demand (below); and each total function it reaches then ends on arguments its preconditions accept (§5.3). A sealed function's *value* is used, in types and in proofs too: the prover is given the value of each such call in an obligation (§7.1), though never its function's body (§6); as everywhere, only where the functions it reaches are proved, so for a call of the module's own functions only once they are (below). The calls written in the value itself are the program's own, so their preconditions are obligations of the program; the value is closed, so they are too, and each is decided first, by computing it the same way. Where each holds, the call runs; where one doesn't, or isn't known (`half 0` where `half` requires `x >= 1`, which may never end), the value isn't known, nothing runs, and the obligation's error is reported as usual. Inside a proved function's body, every call was already proved to meet its preconditions. A computation that fails, or that can't run yet, gives a value that isn't known: never an error, and never a wrong bound. Types and proofs compute a value to completion, however long it takes, in every build, so whether a program checks never depends on the build; only a constant that code generation alone wants is computed, in a development build, within ten million function calls and loop iterations (a count, so the same on every machine), and is otherwise loaded at run time; `--release` computes it to completion too. Each value is computed once per function and arguments.
- **Known values in their own module.** A module's own functions give known values within the module too, once they are proved, by the same rules: a function runs at compile time only once it is proved, whichever module it is in, and only on values within its preconditions; and the prover is given the values of its calls. Within a module, functions are proved in dependency order, on demand: a value that needs a function of the module first proves that function's recursive group (§5.3) and every function it reaches, their termination and their obligations, and then runs it. Each obligation is proved once: the proofs phase uses that proof rather than asking again. This holds whether the module is the one checked or one it imports, so a module's proofs succeed or fail the same either way. So the module's own constants (`let N = f 3`), bounds, layouts and types see the value, as they see an imported module's. Declarations are checked in an order that makes this possible (#557): a constant or signature whose value needs a function comes after the bodies that function reaches, and a body after the bodies of the functions it calls, except where recursion between them makes that impossible. A value whose computation reaches a body not checked yet is not known: one that needs, through the functions it calls, the declaration being checked (`let N = f 3` where a function `f` calls uses `N`); or one whose function's obligations wait for the module's instances (a call through a class whose dictionary is settled only once every body is checked), which is proved with the module. A function with an error (in its types, its termination or a proof) gives no known values, and its errors are reported once, where they are.
- **Everything known is computed when compiling.** Two guarantees about every compiled program, checked by tests rather than left to the optimizer:
  1. *Maximal partial evaluation.* Every computation whose inputs are known is done when the program is compiled. What is known: a literal; a constant; a call of a total function on known arguments, sealed or not; an `if` or `match` on a known value, which is its branch; a field of a known record; a constructor applied to known fields. Known parts of code with unknown parts are replaced by their values wherever they are (in functions, closures, `match` arms), not only where a constant is expected. A function called with some arguments known is *specialized* on them: one copy per function and known arguments, shared by every such call, as `comptime` expansion makes; where the known arguments change at each recursive step, the call stays a call of the function. That is never an error. An action may be known (it is a value, a closure), but nothing runs it when compiling: no world exists then (§8.1). A value whose computation fails is not known: it is computed when the program runs, as written, and its runtime error stays the program's, at the same point.
  2. *Computed once, kept, and fully baked.* Each known value is computed once per definition and known arguments in a compilation, for every use (types, layouts and bounds while checking, staging, native code), and every known value, whichever part of the compiler computes it, is kept across builds in `.checkers/known/` beside the checked file, as Z3's answers are (#591): a value the type checker's own evaluation gives (a type that computes, below; a bound), a value native code computes for the type checker (a constant, a bound, a layout), and a value folding computes in native code (an operation on static data alone, §14). A value holding a lambda's closure is kept with the lambda's code: its erased code (§13.1), which every program compiles alike, written with the definitions, constructors and static data it refers to named. It is kept under a digest of the term computed, its type, the `ckc` executable, and every definition and type the computation can reach (their types and bodies, sealed bodies too, and whether each is sealed; a type's parameters and constructors; and what a builtin's code in the runtime reads: `debug` shows a value by the type its descriptor names by number, so it reaches every type, each by its number, and every hand-written `Debug` instance, §9.11), each named by its module and name, so editing a function computes again the values that can run it and no others. The digest only finds a value: each text a digest in the key stands for (the key's own, each definition's and type's, each known value's and static data's inside them) is kept once in `.checkers/known/`, never replaced, and compared with the build's own, so a value is reused only for exactly what it was computed from, and texts whose digests are equal never share one. A call of a specialized copy (§14), which has no definition of its own, is named by the definition it copies and the known arguments put into it. Only values are kept: an operation folding keeps to run is looked at again in each build. `--no-cache` and `CHECKERS_NO_CACHE=1` turn that off, and `CHECKERS_KNOWN_TRACE=1` prints each value computed rather than reused. The type checker's evaluation computes a value only as far as a type needs it (*Types compute*, below): what it keeps is a closed call's value to its outermost constructor, type or function, with the calls inside it left to compute when they are needed, each kept in turn. It keeps only a value whose computation unfolds a thousand definitions or more: one that takes fewer is computed again, since looking a value up takes as long as about five hundred unfoldings. A value read back counts against the type checker's steps as computing it did, so whether a program checks never depends on what is kept. A known value of any type (numbers, big ones too; strings; bytes; arrays with their layout; lists; records; enums; tuples; closures of known functions, and lambdas' closures with the values they captured; type descriptors) is compiled as finished static data, an immortal object (§14) laid out as the runtime expects: nothing is computed, allocated or initialised for it when the program starts or first uses it, and identical values are one object.

  The guarantee is checked: a pass over the first-order code (§14) reports, as a compiler bug, any operation left to run whose operands are all static data and whose result would be (a builtin's call, an arithmetic primitive, a call of a total function, named or known). The golden tests run every program in `examples/`, `bench/`, `tools/` and `tests/run/` with it on, and `CHECKERS_NATIVE_DUMP=1` marks such calls. **Code size:** specialization has no limit of its own beyond those of §14's copies (an argument put in is at most 64 nodes, copies at most 16 deep, at most 4096 per program); speed is preferred. **Every mode:** `ckc run`, `check`s and `ckc build` all do this, so the guarantee doesn't depend on how the program is built. **Depth.** A known value of any size takes the same stack, wherever it is used: the compiler keeps it as a graph of its parts (each part once), which the type checker and staging take apart one level at a time where a `match` or a field looks at it, and which native code lays out as static data, each value once in the program. So a value a million constructors deep is a compile-time argument, a `match`'s subject and static data like any other. A proof doesn't see a known constructor or tuple's value: an obligation that mentions one has its value left out. **How native code does it.** Each function's code, once small functions are inlined and calls specialized (§14), is folded from the inside out: an operation on static data alone is computed when compiling and replaced by its value, as static data. That covers a primitive; a field or component; a `match` on a constructor, which is its arm; a constructor of static fields; a `let` of static data, which is its value; and a call of a total function, or of a builtin, with all its arguments (a builtin with an effect takes the world too, which is never static data, so its call is never computed), whether the function is named or is a value known when compiling (a definition's function given some of its arguments, which may be a lambda's closure). The compiler computes primitives on numbers itself; a call runs as compile-time evaluation runs code (§14), once per function and arguments in a compilation. Its value may be a function: a definition's or constructor's function, one given some of its arguments, or a lambda's closure, which is its code with the values it captured put in, as for constants below (`pick` returning `adder 1` returns `\x -> x + 1`, static data). An operation whose computation fails, or whose value has no static form yet, is *kept*, with the reason. Code compiled to run at compile time (`check`s, staging, known values) isn't folded, since it is being computed already. A call of `std.hint.blackbox` (§16.3) is never known when compiling: not computed by the type checker, staging or folding, and never specialized on; its result is the value given it, which the prover knows, so a test or benchmark measures the code that runs on it. `CHECKERS_RESIDUAL_CHECK=1` turns the check on: as each function's code is made first-order, an operation on static data alone that wasn't kept is reported as a compiler bug, and the program doesn't run. `CHECKERS_NATIVE_DUMP=1` lists each operation kept, and why. A function called with a literal or a known value among its arguments is specialized on them (§14, *Specialization*), within the same bounds as copies made for dictionaries and functions, and so is one called with an argument that becomes known only once other code is folded (`scale (list.length [1, 2, 3]) x` calls the copy `scale 3 x` calls). **Constants.** Every constant the program reaches from `main` whose value is known is compiled as that value, static data: numbers, strings, bytes, arrays (packed by their element type), lists, records, enums, tuples, a type descriptor a value holds, functions of definitions and constructors, given some of their arguments or none, and lambdas' closures. A lambda's closure is its code with the values it captured put in (`adder 2`, for `fn adder n` returning `\x -> x + m` after `let m = n * n`, is `\x -> x + 4`): a function of the program with nothing captured, whose closure is static data, and which the compiler shows as that code (§9.11). It is one function, and its closure one object, wherever that value is: a constant's, a folded call's in a function's code, and the same lambda written in a function's code with nothing captured, however differently the code around each was inlined, specialized or folded. Nothing computes, allocates or checks it when the program runs. A constant whose value isn't known (it fails) is computed on first use, as before. **Not yet:** today known values are numbers, booleans, characters and strings found where a constant is expected (above), constants (as just said), values staging computes (of any type that has terms: numbers, strings, bytes, constructors, tuples), and the static data of §14 (literals, numbers past a word among them, definitions' closures, constructors of literals).
- **Stage inference (#549).** The elaborator inserts `quote` and `splice` itself, by Kovács's coercive subtyping (`a ≤ Code a` and back, §2.3.2): `Code`, `quote` and `splice` are written only by code that builds code explicitly (a generator returning `Code (Int -> Int)`). A runtime value never becomes a compile-time one; asking for one is an error with the value's span. **Not yet implemented:** M6 delivers the implicit form only; writing `Code`, `quote` and `splice` comes later. Until then a compile-time function's runtime parameters play the role of `Code` values: they are passed as code, and expansion inserts them.
- **Proofs (#558).** Obligations of a function with `comptime` parameters are proven once, with those parameters symbolic, so they hold for every specialization; staged output is not re-proven. Compile-time recursion obeys the termination rules of §5.3 (no `partial`), so staging always ends.
- **What exists at compile time (#560).** Pure code over `Nat`, `Int`, `Bool`, `Char`, `String`, `Bytes`, enums, records, lists and tuples of these, types, functions and actions. Compile time runs no action, by construction (§8.1): running one needs the world, which only the runtime has, so compile time can't read files or the clock, with no list of builtins that are never computed.
- **Errors.** E0270: an argument for a `comptime` parameter depends on a runtime value. E0271: a compile-time function used other than in a complete call (passed as a value, or partly applied); wrap it in a lambda. E0272: `comptime` on a `partial` function or a lemma. E0273: compile-time evaluation failed (a computation staging needs stopped with a runtime error), reported at the call in the function's own body that failed.
- **Types compute.** A `comptime` argument's type may be computed from it (`format_type (pieces (string.bytes s) 0 [])`). The type checker evaluates such types by unfolding definitions, and only where a type needs a value: reading a field or a tuple's component of a call's result doesn't run the call until a type needs the value read (a later field's type that depends on it). Each step of such an evaluation takes the same time, however large the values built so far. The standard-library primitives `string.bytes` and `utf8.encode` compute on literals there. A function that computes a type is proved first, its termination (§5.3) too, as any function that runs at compile time is: on demand, once its body is checked. Once proved, it computes types to completion, however many steps it takes. One that isn't proved yet is evaluated within the type checker's steps, as a function whose value is known is. So one that never ends (`fn grow n -> r : n~Nat, r~Type` defined as `grow (n + 1)`) is rejected by the termination check, and checking ends (#711). Functions that compute types must be visible where they are used: exported `transparent` (#537) if they are used from another module.
- **Expansion.** A function with `comptime` parameters is a compile-time function: every call is expanded in place (that is what makes `if n == 0` decidable there). When an expansion reaches a call of the same function with the same compile-time arguments (recursion on runtime values, like `count c src (i + 1)`), it becomes one generated runtime function for those arguments, `count[10]`, and both calls call it (#570). Compile-time arguments that change at every step would need unboundedly many functions: E0273. Its runtime arguments are `let`-bound first unless they are variables, so each is evaluated exactly once, in order (#536). Known computations in the expanded code run at compile time; anything that fails there (a runtime error) is left for run time, unless staging needs its value (a `comptime` argument, a `match` it must decide), which is E0273.
- **Output.** Staging runs after checking and before erasure (§13.1). `checkers stage FILE.ck` prints each staged definition; `CHECKERS_DUMP=1` shows them too. Golden tests in `tests/stage/` pin staged code.

Worked example: `examples/format.ck`, a typed `fmt` whose format string is `comptime`. `fmt "{} is {n} years old"` has type `String -> Int -> String`, computed at compile time (`{}` takes a `String`, `{n}` an `Int`), and stages to

```
fn greet name age =
    let acc = "" ++ name
    let acc1 = acc ++ " is "
    let acc2 = acc1 ++ (display age [])
    let acc3 = acc2 ++ " years old"
    acc3
```

with no format string left to parse at run time (`display` is `std.string`'s, §9.11). A bad placeholder is a compile-time error: its type is `BadPlaceholder`, so `fmt "{x}" name` reports too many arguments for a `BadPlaceholder`, and `fmt`'s precondition `valid (string.bytes s) 0` catches the rest.

---

## 9. Surface language

The worked example for this section is `std.json` (`stdlib/json.ck`; `examples/json.ck` uses it): an RFC 8259 parser and renderer whose bounds checks, termination, error positions, and object-key uniqueness are proven, plus a round-trip theorem. Decisions: #502, #503, #504, #505, #506, #507, #508, #511, #510, #513, #509, #512, #514, #526, #515.

### 9.1 Lexical structure

**Logical lines (#515).** Source is split into logical lines, Python-style. A physical newline does **not** end a logical line when:
1. it is inside `(…)`, `[…]`, or `{…}`;
2. the line's last token is `,` or a binary operator (`+ - * / % ++ :: == != < <= > >= and or implies $ .` and the type operator `->` **inside brackets only**); or
3. the next line's first token is a binary operator from that list, or `:`. A sign is not a binary operator (#657): a line starting with `-1` starts a new logical line, at any indentation (a block's first line, a `match` arm `-1 -> …`), and one starting with `- b` continues.

A trailing `->` or `=` outside brackets does **not** continue the line; it opens a block (a match arm body, a multi-line `let`). Indentation uses spaces only; a tab in leading whitespace is an error. When a logical line is followed by a more-indented line, the lexer emits `INDENT`; on return to an enclosing level it emits matching `DEDENT`s (an inconsistent dedent is an error). A block indented past the continuation line that opens it (a `match` among a signature's constraints) belongs to that line: its lines are laid out from that line's column, and a line that returns from it to a column between the logical line's own and the block's opens the logical line's next block (`NEWLINE INDENT`: the function's body):

```checkers
fn pick o -> r : o~Option Int, r~Int,
                 match o
                     None   -> r == 0
                     Some x -> r == x
    match o
        None   -> 0
        Some x -> x
```

Blank and comment-only lines are ignored for layout.

**No block inside brackets.** Inside brackets lines continue, so no block can start there: a `match`, a `when`, a multi-line `if` (one without `then`) and a `let` (a block's statement, as in a lambda's block body) inside `(…)`, `[…]`, `{…}` or a template's hole are E0125, reported at the keyword. Bind the value first, on a line of its own (`let x = match …`), or write an `if` on one line (`if c then a else b`).

**Comments:** `#` to end of line.

**Identifiers:**
- `lname` — `[a-z_][A-Za-z0-9_]*`: values, functions, parameters, fields, modules, type variables.
- `Uname` — `[A-Z][A-Za-z0-9_]*`: types, type constructors, data constructors, and constants (`SCREAMING_SNAKE_CASE` is a `Uname` too; #514 says which spelling belongs where).

**Literals (#509, #512):**
| Form | Type | Example |
|---|---|---|
| integer | `Int`/`Nat`/`U8`… by expected type | `42`, `0x20`, `1_000` |
| `'…'` | `U8` | `'"'`, `'\n'`, `'\\'`, `'\''`, `'\x7f'` |
| `c'…'` | `Char` | `c'é'`, `c'\u{1F600}'` |
| `"…"` | `String` (UTF-8) | `"'"`, `"a\u{e9}"`, escapes `\" \\ \n \r \t \0 \u{…}` |
| `b"…"` | `Bytes` | `b"null"`, escapes as strings plus `\xNN` |
| `tag"…"` | its formatter's `Result` (§9.10) | `page"<p>{name}</p>"` |

A literal is on one line: the escapes are only those listed, and a `\` at the end of a line escapes nothing, so a literal still open at the end of its line is unterminated (E0001), and the next line is lexed afresh.

**Keywords:** `module import as export abstract transparent fn enum record type let lemma ensures proof have auto admit check match if then else and or implies decreasing partial ghost own comptime when using par do`. `not` is an ordinary prelude function.

**`<-` (#1008)** is one token, a `do` block's bind (§9.2), wherever it is written: `x<-1` and `x <- 1` are both a bind, and `x < -1` a comparison.

**Glued vs spaced (#526):** `.` and `[` with no whitespace before them, directly after an identifier, `)` or `]`, are field/module access and indexing. With whitespace before them they are composition and a list literal. **A sign (#657):** a `-` with white space, the start of the file, `(`, `[`, `{` or `,` before it, and glued to what follows (not white space, a closing bracket or `,`), is a sign: `-1`, `f -x`, `[1, -2]`. Every other `-` is subtraction: `a - b`, `a-b`, `- b`. A `-` where no operand comes before it (`2 * - 1`, `(- x)`) still negates.

### 9.2 Grammar (EBNF)

`NL`, `INDENT`, `DEDENT` come from §9.1. `{x}` is zero or more, `[x]` optional. `lname`, `Uname` from §9.1.

```
file        ::= 'module' qname NL { import NL } { decl }
import      ::= 'import' qname [ '(' name { ',' name } ')' ] [ 'as' lname ]
qname       ::= lname { '.' lname }                          -- glued dots
name        ::= lname | Uname

decl        ::= [ 'export' [ 'abstract' | 'transparent' ] ] decl_body | check
decl_body   ::= fn | enum | record | alias | lemma | const
fn          ::= [ 'partial' ] 'fn' lname { lname } [ '->' lname ] [ ':' constraints ] NL
                INDENT [ 'decreasing' expr NL ] block DEDENT
enum        ::= 'enum' Uname { param } [ ':' constraints ] NL INDENT { ctor NL } DEDENT
ctor        ::= Uname { lname } [ ':' constraints ]
record      ::= 'record' Uname { param } [ ':' constraints ] NL INDENT { field NL } DEDENT
field       ::= lname '~' [ 'ghost' ] expr { ',' expr }      -- the field's own constraint list
param       ::= [ '+' | '-' ] lname                          -- polarity only on abstract types (#511, E0360)
alias       ::= 'type' Uname { lname } '=' constraints NL    -- first constraint must be `x~T`; parameters typed by use (#655)
lemma       ::= 'lemma' lname { lname } [ ':' constraints ] NL INDENT
                { 'let' pattern '=' expr NL } 'ensures' expr NL
                [ 'proof' NL INDENT [ 'decreasing' expr NL ] block DEDENT ] DEDENT
const       ::= 'let' Uname '=' expr NL                      -- compile-time constant
check       ::= 'check' expr NL                              -- compile error unless true

constraints ::= constraint { ',' constraint }
constraint  ::= lname '~' [ 'ghost' | 'own' | 'comptime' ] expr  -- typing; in a type, '(' constraints ')' is a refinement and
                                                                --   '(' [lname '~' ['own']] expr '->' [lname '~'] expr { ',' expr } ')' a refined function type (#576, #672 b)
              | expr                                         -- predicate (a Bool expression)

block       ::= { stmt NL } expr NL
stmt        ::= 'let' pattern '=' ( expr | NL INDENT block DEDENT )
              | 'have' expr                                  -- lemma application; adds its conclusion
              | 'have' lname '~' type                        -- a typing (#660)
              | expr                                         -- #527: must have type Unit (in a `do` block, any action)
expr        ::= 'when' lname '=' expr { ',' lname '=' expr } 'using' lname NL
                INDENT block DEDENT                          -- an action, `Io ()`: running it schedules a behaviour (§8.5)
              | 'if' expr 'then' expr 'else' expr
              | 'if' expr NL INDENT block DEDENT
                'else' ( 'if' … | NL INDENT block DEDENT )   -- `else if` chains; `else` is required
              | 'match' expr NL INDENT { arm } DEDENT
              | '\' apat { apat } '->' ( expr | NL INDENT block DEDENT )   -- lambda; block body only outside brackets
              | 'do' NL INDENT doblock DEDENT                -- #1008: lines joined by `Monad`'s `bind`
              | 'par' '(' expr ',' expr { ',' expr } ')'     -- #522
              | 'auto' | 'admit'                             -- proof blocks only
              | opexpr                                       -- precedence climbing over §9.4
doblock     ::= { dostmt NL } expr NL                       -- the last line: the block's value, `m a`
dostmt      ::= pattern '<-' ( expr | NL INDENT block DEDENT )  -- binds the computation's result
              | 'let' pattern '=' ( expr | NL INDENT block DEDENT )  -- a value, as in any block
              | 'have' expr | 'have' lname '~' expr
              | expr                                         -- a computation whose result is thrown away
arm         ::= pattern [ 'if' expr ] '->' ( expr NL | NL INDENT block DEDENT )
app         ::= postfix { postfix }                          -- juxtaposition, left-assoc (#502)
postfix     ::= atom { '.' lname | '[' expr ']' | template } -- glued only (#526)
template    ::= '"' { text | '{{' | '}}' | hole } '"'        -- glued to a lower-case name (§9.10)
hole        ::= '{' [ expr ] [ '|' expr { ',' expr } ] '}'
atom        ::= lname | Uname | literal
              | '(' ')' | '(' expr ')' | '(' expr ',' expr { ',' expr } ')'
              | '(' op ')' | '(' op expr ')' | '(' expr op ')'    -- operator sections
              | '[' [ expr { ',' expr } ] ']'
pattern     ::= cpat { '|' cpat }                            -- or-patterns
cpat        ::= apat '::' cpat | Uname { apat } | Uname '{' fieldpat { ',' fieldpat } '}' | apat
fieldpat    ::= lname [ '=' pattern ]                        -- #519
apat        ::= '_' | lname | literal | Uname
              | '(' pattern ')' | '(' pattern ',' pattern { ',' pattern } ')'
              | '[' [ pattern { ',' pattern } ] ']'
```

`if`, `match` and lambdas extend as far right as possible; as an argument they need parentheses or `$` (`map (\x -> x + 1) xs`, `f $ \x -> …`). A `match`, a `do` block, a multi-line `if` and a lambda whose body is a block can't be in parentheses (§9.1): as an argument they follow `$`.

**`do` blocks (#1008)** join computations of a monad, any instance of `std.monad`'s `Monad` (§9.8): `Option`, `List`, `Result e`, a program's own, or a type variable `m` with the clause `Monad m`. Each line but the last is one of:

- `pat <- e`: `e` is a computation `m a`, and `pat` (a pattern a `let` could take, so one that can't fail) binds its result, of type `a` with its refinements, in the rest of the block: the line and the rest are `bind e (\pat -> rest)`;
- a bare `e`: a computation `m a` whose result, of any type, is thrown away: `bind e (\_ -> rest)`;
- `let pat = e` and `have`: as in any block, a value and a fact; they bind nothing of the monad.

The last line is the block's value, a computation `m b`, and so is the block. `bind` is always `std.monad`'s, whatever a module names `bind`. The monad is the block's type's (`r~Result String Nat` gives `Result String`), else its first line's. Every line is a computation of that one monad: a line of another is E0235 at the line, naming both monads ("this line is a computation of `Option`, but the `do` block's monad is `Result String`"), with a `help:` naming the functions that convert it where there are any: those that the module declaring the block's monad's type exports, or else the line's, of one explicit parameter and the type `L … a -> B … a` for every `a` (`io.lift` for an `Io` line in a block at `IoResult e`, `io.from` for a `Result e` line; there is no conversion written by the compiler, §8.1), and a line that is no computation (`x <- n + 1`) is E0235 with a `help:` to bind a plain value with `let`. A `do` block where a type that is no computation is expected (`Int`) is E0235 at `do`. A `<-` outside a `do` block's lines is E0127, with a `help:` to write `do` before the block; a block's last line can't be a bind (E0128): it would bind nothing used. A `do` block's lines are proved as the code their `bind`s unfold to, at an instance whose `bind` the prover sees (one of the module's own, or `transparent`: `Option`, `Result e`, `List`): `bind`'s body with the line and the rest of the block put in. So the rest is checked where that body calls it: its facts in scope (§7.1) have the conditions of the `match` arms and `if`s around the call, and that what the rest binds is the value the call gives it. `Result e`'s `bind mx k` is `match mx` with `Ok x -> k x` and `Err e -> Err e`, so after the line `y <- positive x` the rest has `positive x == Ok y`, as the arm `Ok y ->` of `match positive x` has, and after a line `positive x` that binds nothing, that `positive x` is an `Ok`: in `fn pred x -> r : x~Int, r~Result String Nat` whose body is `do` with the lines `positive x` and `Ok (x - 1)`, `x - 1` is a `Nat` where `positive x` is `Ok ()` only for `x > 0`. At `Option`, the rest of `y <- above x` has `above x == Some y`. A constructor with other fields gives them as `_` (`som x == Som y _` where `bind`'s arm is `Som x _ -> k x`), and where `bind` calls the rest from more than one arm, the arms' equations are joined by `or` (`two x == A y _ or two x == B _ y` for the arms `A x _ -> k x` and `B _ x -> k x`); so the facts in scope show them. Where `bind` passes the rest on (`List`'s, to `flat_map`), or calls it inside a function (a state monad's `\s -> …`), the code it unfolds to says nothing of the line where the rest is, and neither does the prover. To the solver a line is that code too (§7.3): a proof about a function written with `do` lines holds as it does of the same function with each line written as the `match` its `bind` is. At an instance whose `bind` the prover doesn't see (`Io`'s, a builtin; a monad variable `m`), the rest knows only what the line's type says of what it binds. `do` adds no rule of its own. A function's postcondition is proved of the whole block's value.

```checkers
fn digit c -> r : c~U8, r~Result String (n~Nat, n < 10)
    if c >= '0' and c <= '9' then Ok (c - '0') else Err "not a digit"

fn two a b -> r : a~U8, b~U8, r~Result String Nat,
                  match r
                      Ok n  -> n < 100
                      Err _ -> True
    do
        x <- digit a
        y <- digit b
        pure (10 * x + y)
```

### 9.3 Constraints: the one place types appear (#503)

| Form | Meaning | Core |
|---|---|---|
| `x~T` | `x` has type `T` | `(x :ω T)` |
| `x~ghost T` | exists only for types/proofs | `(x :0 T)` |
| `x~own T` | used exactly once; implied for resources (#533), written on generic parameters that may receive one (#545); on a function type, the type `own (a -> b)` of a function to call exactly once (§8.4) | `(x :1 T)` |
| predicate over inputs only | precondition | refinement on the inputs |
| predicate mentioning the result name | postcondition | return type `{r : R \| P}` |
| predicate in a constructor/field list | invariant (#505) | `Holds` field, erased |
| predicate over a type's parameters (`record Ordered lo hi : lo~Nat, hi~Nat, lo <= hi`) | condition on the type (#136): an obligation wherever the type is applied (§7.1), a fact in its fields; so is a refinement in a type parameter's typing (`lo~Nat` is `lo >= 0`, #312) | erased |
| class clause in a type's header (`record Packed s : Seq s`) | condition on the type (#385): found wherever the type is applied, an implied clause of every function whose signature mentions the type, given in its fields | the callers' dictionaries; none in values |
| `A == B` between two types (`t == Int`, `Seq.Elem s == U8`) | type equation (#209): solved by unification at each use, assumed in the body or `match` arm; never seen by the prover | erased |
| free `lname` in a type position, not in scope (`a` in `xs~List a`) | implicit type parameter (#504); a name used as a qualifier (`future` in `future.Future`) is never auto-bound | `{a :0 Type}` |

A constraint is only required where inference fails; `fn is_ws b : b~U8` infers its `Bool` result.

A typing gives a type only to a name the header declares: a parameter, the result, a constructor's field. Any other name (`record Box : missing~Int`) is an error (E0355; E0353 in a constructor), and its type's names are still resolved.

**Several typings of one name combine.** `x~Int, x~Nat` means `x` is an `Int` that is also a `Nat`, as `x~Int, x >= 0` does with a predicate, for a parameter, the result, a field or a type's parameter. Each typing's refinement is a condition on the name, as the first's is (a precondition, a postcondition, an invariant, a condition on the type), in any order. The typings must have one base type: `x~Int, x~Bool` is E0372, at the second. A refinement inside a type (`xs~List Int, xs~List Nat`) doesn't combine: typings of a name one of which has one must be the same type (E0372). Every typing's names are resolved.

**Type equations (#209).** A constraint `A == B` whose two sides are types is a *type equation*. Either side may mention type parameters (including ones passed explicitly, `t~ghost Type`), a class's types (`Seq.Elem s`) and type constructors; `==` between a type and a value is E0201. Whether a side is a type is decided by what it is, not by how it is written: with `p~(Int, Int)`, `p == (1, 2)` compares values (a precondition, §13.2), while `t == (Int, Bool)` is an equation, a tuple of types being a type. Equal means identical, refinements included: `U8 == Int` doesn't hold, as a `List Int` isn't a `List U8`; the two sides are compared after evaluation, as types are.

- **Where.** In a function's or lemma's constraints (a precondition), in a class's function's signature, in a constructor's constraints (a record's field list is its constructor's), in a refined function type's (`f~(t~Type -> r~t, t == Int)`), about its parameter, and in a type's header, as a condition on the type (`record Same a b : a == b`), as a type parameter's refinement is. One that mentions the result is E0296, "a type equation can only be assumed, not promised", with the `help:` to state it as a constraint on a parameter. Not in an instance's context (§9.8).
- **A type's equation** is wanted wherever the type is written with arguments (`r~Same Int Bool` is E0294, "`Same` needs `a == b`, but here `a` is `Int` and `b` is `Bool`") and wherever a value of it is built, and holds in its constructors' fields. It is assumed wherever a parameter's type has the type, at any depth: in `fn f ps : ps~List (Same a b)`, `a` is `b` without an equation of `f`'s own. So each call is asked it, at the call's type arguments, as if `f` had written it (an argument needn't hold a value of the type: `[]`, `None`): with `fn cast ps x -> r : ps~List (Same a b), x~a, r~b`, `cast [] "abc"` where an `Int` is expected is E0294, "`Same` needs `a == b`, but here `a` is `String` and `b` is `Int`". In a signature (a function's, a lemma's, a class's function's) only the result's type asks it, with the parameters' types' equations and the signature's own known: in `class C t` with `fn f ps x -> r : ps~List (Same t b), x~t, r~b`, `Same t b` is not asked where the class is declared; it holds in each instance's function's body, and each call through the class is asked it (#899).
- **Checked at each use (wanted).** At a call or a construction the equations, at the use's type arguments, are unified with each other, as the rest of the signature is: an unknown on either side is solved (`first_byte []` gives the list `U8` elements, as `Seq.Elem (List a)` is `a`). Whatever the arity: a constructor without fields (`IsInt`) or a function without parameters is asked them where it is named, and a name used as a value or partly applied (`apply IsPair 1`) is asked those about the arguments it is given. One that can't be decided yet (a class's type at a type not known yet) waits as a class's clause does, and is E0285 if the type never becomes known. One that fails is E0294 at the use, naming the equation and the types it compared: "`first_byte` needs `Seq.Elem s == U8`, but here `s` is `String`, whose `Seq.Elem` is `Char`"; a constructor's names the type it builds: "`IsZero` builds an `Expr Bool`, but an `Expr Int` is expected here".
- **In a function type (#865).** The equations about an argument a function used as a value is not given yet stay in its type, as its preconditions do (#579): each parameter of the function type carries those whose last parameter named is it, with the arguments given put in, and a parameter's type's equations (`ps~List (Same t Int)`) at the last parameter their arguments mention. With `fn zero t -> r : t~ghost Type, t == Int, r~t`, `let g = zero` gives `g` the type `ghost (t~Type, t == Int) -> t`; `g Int` checks and `g Bool` is E0294 at the call, "`g` needs `t == Int`, but here `t` is `Bool`". With `fn same a b -> r : a~Type, b~Type, a == b, r~Int`, `let h = same Int` gives `h` the type `(b~Type, Int == b) -> Int`, and `h Bool` is "`h` needs `a == b`, but here `a` is `Int` and `b` is `Bool`". So does a value of a refined function type written with an equation: a call of `f~(t~Type -> r~t, t == Int)` is asked it at its argument, and a lambda checked against the type is checked with it assumed in its body (`\t -> 1` returns a `t`). Two function types are compared as their preconditions are (§7.5): each equation the found type's parameter carries must follow from the expected type's, by unification modulo those (equal types are identical), never by the prover; so a function that needs an equation is no function that may be called with any type: with `fn any f -> r : f~(t~Type -> Int), r~Int`, `any (same Int)` is E0294, "`same Int` needs `Int == b`, but `any` may call it with any `b`".
- **Occurs check.** An equation that makes a type contain itself (`t == List t`) is E0295 where it is written: "`t == List t` can't hold: `t` would contain itself".
- **Assumed in the body (given).** In the function's body, or a `match` arm (§5.2), its equations hold. Where one side is a type parameter that is rigid there (`t == Int`), the other replaces it in the expected type and in the types of the variables in scope: `fn zero t -> r : t~ghost Type, t == Int, r~t` can return `0`. Otherwise (`Seq.Elem s == U8`), types are compared modulo the scope's equations, by congruence over the stuck types (a class's type at a dictionary in scope, a type parameter): from `Seq.Elem s == t` and `t == U8`, `Option (Seq.Elem s, s)` is `Option (U8, s)`. Each class of equal types has a representative: a type without stuck parts (nor a call that doesn't unfold, a sealed definition's) if there is one (`U8`), else the first written. A type with a representative is seen as it wherever the checker looks at a type (`x < 256` of an element), and is written as it before it reaches the prover.
- **Contradictory equations** (`t == Int` and `t == Bool`; `Seq.Elem s == U8` and `Seq.Elem s == Char`) can't all hold, where two types in a class are known to differ (§5.2; `t == secret` and `t == Int` don't contradict where `secret` is sealed): in a `match` arm, W022 for the arm; in a function's own constraints, W022 for its body, "this body never runs: `t == Int` and `t == Bool` contradict each other", and every call of it is E0294.
- **The prover never sees an equation**, and at run time equations are erased (§7.3, §14): a type's layout and descriptor come from its representative, so an `Array (Seq.Elem s)` under `Seq.Elem s == U8` is packed.

**Refinements may mention later parameters (#102).** A predicate in a parameter's type, at any depth (a function-typed parameter's precondition, an element type's refinement), may mention any parameter of the function, earlier or later: `fn all p xs -> r : p~(x~a -> Bool, list.contains xs x), xs~List a, r~Bool`. Only the predicates may: the rest of the type may mention only earlier parameters (a later one is E0204). The parameter's type without those predicates is its type in the function's core type (§3); with them, it is its type in the body and at a call:

- In the body, the parameter has its full type, so calling `p y` obliges `list.contains xs y` (#580).
- At a call with every argument the predicates mention, those arguments are checked first, then this one against its full type with them put in (`list.all walk kids` checks `kids`, then `walk` against `(x~Tree -> Bool, list.contains kids x)`). A function argument with no precondition is accepted (#579).
- At a partial application without one of them (`list.all p`), or where a later parameter's type depends on this one, the argument is checked against its type without the predicates, which asks more of it: it must accept any value of its base type.
- The function used as a value (#579) has its core type, the parameter's type without the predicates.

| Surface | Core (§3, §5) |
|---|---|
| `fn f x y -> r : x~A, p x, y~B, r~R, q x y r` | `def f : (x :ω A) → (_ :0 Holds (p x)) → (y :ω B) → {r : R \| q x y r}` |
| `enum Option a : a~Type` + `None` / `Some x : x~a` | inductive `Option (a : Type)` with two constructors |
| `Obj fields : fields~List (String, Json), unique (keys fields)` | constructor `Obj : (fields :ω …) → (_ :0 unique (keys fields)) → Json` |
| `record R p : p~T` + fields | single-constructor inductive + projections `r.field`; the constructor is named `R` too, and where a type is expected (an argument for `t~ghost Type`, a type's argument), `R` and `R a` are the type, not the constructor |
| `type Hex16 = n~Nat, n < 0x10000` | `def Hex16 := {n : Nat \| n < 0x10000}` (transparent) |
| `lemma l xs : C` / `ensures φ` / `proof …` | `def l : (xs …) → (_ :0 Holds C) → Holds φ`, `φ : Bool`, all erased |
| `do` / `x <- e` / rest (#1008) | `bind e (\x -> rest)`, `std.monad`'s `bind` at the block's monad |
| `do` / `e` / rest | `bind e (\_ -> rest)` |

### 9.4 Operators (high to low precedence)

| Level | Operators | Assoc. |
|---|---|---|
| 11 | glued `.field`, `.name`, `[i]` | left |
| 10 | application (juxtaposition) | left |
| 9 | `.` (spaced: composition) | right |
| 8 | unary `-` | prefix |
| 7 | `*` `/` `%` | left |
| 6 | `+` `-` `++` | left |
| 5 | `::` | right |
| 4 | `==` `!=` `<` `<=` `>` `>=` | none |
| 3 | `and` | right, short-circuit |
| 2 | `or` | right, short-circuit |
| 1 | `implies` | right |
| 0.5 | `->` (function type: `f~(a -> b)`) | right |
| 0 | `$` | right |

Every binary operator `op` is also the function `(op)`, curried. Inside a match guard `->` ends the guard, so a function type there needs parentheses. `f -1` applies `f` to `-1`, the `-` being a sign (#657); `f - 1` and `f-1` subtract. A sign negates the argument it is glued to (`f -x.y` is `f (-(x.y))`); at the start of an expression it negates the application after it (`-f x` is `-(f x)`). In patterns `-1` is a literal (`Num -1 -> …`). `a[i]` requires `i < len a`; `/` and `%` require a non-zero divisor. `==` follows #513.

### 9.5 Compound types and containers (prelude)

All prelude types are immutable.

| Type | Kind | Notes |
|---|---|---|
| `Type` | universes; declared in the prelude (#620) | #596 |
| `Bool`, `Unit` (`()`) | enum | |
| `Int` | builtin | arbitrary precision (#500) |
| `Nat` | refinement of `Int`: `n~Int, n >= 0` (#609) | arbitrary precision |
| `U8`, `U16`, `U32`, `U64`, `I8` … `I64` | refinement aliases of `Int`/`Nat` | #500 |
| `Char` | refinement of `Nat` | Unicode scalar value (no surrogates) |
| `(a, b, …)` | tuple | core Σ type; taken apart with patterns (`let (a, b) = p`) |
| `Option a` | enum | `None`, `Some x` |
| `Result e a` | enum | `Ok x`, `Err x`; the error first (`Result IoError Bytes`), so `Result e` is a type constructor of one parameter for a class's instance (§9.8, #1008): `Monad (Result e)`, whose `do` blocks stop at the first `Err` and pass an `Ok`'s value on, and `Functor (Result e)`, which maps the value |
| `List a` | enum | `[]`, `x :: xs`, `[1, 2]` |
| `Bytes` | `Array U8` (#624) | `b"…"`; packed, one byte per element |
| `String` | record (#170): `bytes~Bytes, valid_utf8 bytes` | valid UTF-8 (#512); stored as its bytes (§14), so `s.bytes` and `string.bytes s` cost nothing; `String b` needs `valid_utf8 b`. Where a type is expected, `String` is the type, not its constructor |
| `Array a` | builtin (#624) | O(1) `len` and index; `std.array`; arrays of fixed-width numbers packed |
| `Map k +v`, `Set k` | abstract, sealed modules | ordered by `Ord k`; export lemmas such as `lookup_insert` |

User-defined compound types are `enum` (sums, including recursive and indexed families) and `record` (products). Indexed families use equality constraints:

```
enum Vec a n : a~Type, n~Nat
    Nil          : n == 0
    Cons x xs    : x~a, xs~Vec a m, n == m + 1      # m auto-bound and erased (#504)
```

### 9.6 Target programs
- M3: `fn sort xs -> ys : xs~List Int, sorted ys, perm xs ys` (insertion sort).
- M5: `examples/json.ck` checks, with only its two `admit`s.

### 9.7 Naming warnings (#514)

| Code | Rule | Applies to |
|---|---|---|
| W001 | must be `UpperCamelCase` | `enum`, `record`, `type` names; constructors |
| W002 | must be `lower_snake_case` | functions, lemmas, parameters, `let`/pattern variables, fields, module names, import aliases |
| W003 | must be `SCREAMING_SNAKE_CASE` | top-level `let` constants |

A name with a leading `_` is checked without it. Warnings never stop compilation; `--deny-warnings` turns them into errors.

Other warnings:

| Code | Rule |
|---|---|
| W010 | `own` on a type that is already linear (#545) |
| W011 | a `match` on `Seq.uncons e` that sequence patterns on `e` can write (§9.8, #269) |
| W020 | a declaration nothing used reaches (#633) |
| W021 | a `match` arm that earlier arms already cover (#633) |
| W022 | a branch that never runs: the facts there contradict each other (#633) |
| W023 | a constructor nothing used builds (#633) |
| W024 | a record field nothing used reads (#633) |
| W030 | a documentation link (`[name]`) that names no symbol in scope (#642 c) |
| W031 | a documentation link to a symbol that isn't exported (#642 c) |
| W032 | a code block in documentation that doesn't compile cleanly: each of its diagnostics, at its place, and each of its imports' at the block's fence (#642 d); not those of the module whose doc comment holds the block, which it imports directly or through other imports, since they are reported at their own places (#704) |
| W033 | a `compile_fail` block that compiles, or fails with another error than it names (#642 d) |
| W034 | a code block whose `main` doesn't exit with `Success` (`checkers doc` and `checkers site`, #642 d) |

Used means reached, through any reference, from the roots: `main` and the exports of every module of the program, with an exported type's constructors and fields; every declaration of a root module with neither `main` nor an export; and always every `check`, lemma and instance (#633, #95). A program can also be a library: what its modules export counts as used, whether or not `main` uses it. The standard library and dependencies are not reported, and none of these is reported while there is an error in the names and types phase (a name that failed to resolve would look unused).

### 9.8 Classes and instances (#615, M23–M25)

```checkers
class Ord a
    fn le x y -> r : x~a, y~a, r~Bool
    lemma trans x y z : x~a, y~a, z~a, le x y, le y z
        ensures le x z

instance Ord (List a) : Ord a
    fn le xs ys
        …
    lemma trans xs ys zs
        proof
            …

fn larger x y -> r : Ord a, x~a, y~a, r~a, le x r and le y r
```

- **A class** lists functions (a signature, with a type for each parameter and the result, E0362; a parameter may be `own` or `ghost`, as in any signature, and its field in the dictionary takes it the same way; a type may mention the parameters, as in any signature, `r~Box n` in `fn f n x -> r : n~Int, x~a, r~Box n`, and the field's type depends on them as the function's does, so a call's type is the result's at its arguments, through an instance or a clause) and lemmas (a statement). A class `C`'s function `f` is named `C.f` where `C` is in scope (declared in the module, in the prelude, or imported: `import m (C)`), and `m.C.f` through its module's qualifier ("A class through its module", below); `f` where `f` itself is: declared in the module or the prelude (`le 1 2`, `size [1, 2]`), or imported by name (`import m (f)`, which needs no import of `C`); and `m.f` through its module's qualifier (`import m`). Each is the same function, however it is named. Importing `C` brings in only `C`: after `import m (C)` a bare `f` is not in scope (E0204, or E0213 where `f` is also the name of the module `m`, as `parse` is in `std.parse`), and the error's `help:` names the shortest spelling that is: `C.f`, `q.f` or `q.C.f`, for a class in scope with a function `f` (the first in alphabetical order, among equally short ones). A member's parameter of type `ghost Type` with the name of the class's parameter *is* that parameter, passed explicitly (#161): `fn try_from x t -> r : x~s, t~ghost Type, r~Option t` is used as `try_from "123" Int`. The dictionary doesn't hold it (it is erased, and the dictionary is already for that type): its field takes it as a `ghost` parameter, as the class's function does. In an instance the member writes it like any other parameter (E0365), and there it is the instance's type, `ghost` as in the class: passing it, or a type built from the instance's type variables, on to a `ghost` parameter (`C.f x a` in `instance C (List a) : C a`) uses nothing at run time, and any other use is E0403, at the use. The instance's function takes it too, with the class's signature's shape, so a recursive call passes it on as the class's function would (`count rest a`), and so does a call of another member of the instance; what is passed must be the instance's type (E0294 otherwise: "`Count Ones.count` needs `a == Ones`, but here `a` is `Int`"). Any other parameter (or result) can't have the name of the class's parameter, which its signature already uses (E0369). A function may have class clauses of its own (`fn weigh by xs -> n : Seq s, by~w, xs~s, n~Int`): its field in the dictionary takes their dictionaries as implicit parameters, so each call passes them, found where it is called, and an instance's function has them as any function with a clause does; the instance needs no context for them (#189). A lemma that follows from them is written outside the class, as an ordinary lemma with the clause `C a`.
- **An instance** gives each function a body, or takes the class's default (below; E0364 if one without a default is missing, E0365 if its parameters don't match, E0363 for one the class doesn't have) and may give each lemma a proof, whose first line may be `decreasing e` (§5.3); without one, Z3 proves it. A function's signature is the class's, at its type, unless it writes one of its own (below); a lemma's statement is always the class's. An `own` in the class's signature is judged where the class declares it, at the class's parameter, never at an instance's type: in `class Wrap m` with `fn unwrap mx -> r : mx~own m a, r~a`, `own` is what lets a type holding a resource be an instance (`instance Wrap Once` for `record Once a` with a field `step~own (Unit -> a)`), so it is not implied there (W010); nor is `own` in `fn count mx -> r : mx~own m Int, r~Int` useless (E0358): `m Int` is generic, as a type parameter is, since `m` may be a type holding a resource, and at `Option`, where `Option Int` holds none, the `own` is still the class's. An `own` in an instance's own signature is the instance's, judged there. Inside an instance a member's name is the instance's own (recursion on the type is ordinary recursion, checked for termination); the class's function at another type is `C.f`. Using the class's function at the instance's own type from inside it is recursion through the dictionary, which can't be checked (E0301). A class its functions use at the instance's variables is the instance's context (`instance Ord (List a) : Ord a`); without it, E0284's `help:` says to add it there (#189).
- **Defaults (#338).** A class's function may have a body after its signature, as any function does: its *default*, which an instance takes by leaving the function out. A class's lemma has no proof (E0121): each instance proves it, or Z3 does.

  ```checkers
  class Shape s
      fn sides x -> n : x~s, n~Nat
      fn is_polygon x -> b : x~s, b~Bool
          sides x >= 3

  instance Shape Square                 # takes `is_polygon`
      fn sides x
          4

  instance Shape Line                   # overrides it
      fn sides x
          1
      fn is_polygon x
          False
  ```

  - **Checked once, in the class**, as generic code with the clause `C a` (`C a b` for a class of several types) and the function's own clauses. It may call the class's functions, itself included; at the class's parameter a call goes through the dictionary, so at an instance it is that instance's function, written there or a default. Its postconditions, and the preconditions of what it calls, are proved there from the class's signatures alone. Each instance's function satisfies its class's signature (a signature of its own refines it), so they hold at every instance and are not proved again at one.
  - **Taken or overridden.** An instance that leaves the function out takes the default; one that writes it overrides the default, with a signature of its own if it wants one, as for any function. An override can't call the default it replaces: the default has no name of its own.
  - **Termination is checked at each instance.** Inside the class a call through the dictionary can't be checked, so an instance compiles each default it takes as if it were written there: a call of a class's function at the class's parameter (where the class's check finds the default's own clause as its dictionary) is a call of the instance's own function, however it is written, `f` or `C.f`, and one at another type goes through the dictionary found there, however it is written. The defaults it takes and the functions it writes form one call graph (§5.3). A default recursing on a smaller value (`size` calling `size rest`) is ordinary recursion at an instance that takes it, its measure guessed there or given by `decreasing e` on the default's first line. Defaults that call each other in a cycle, at an instance that takes them all (`eq` from `ne` and `ne` from `eq`), are E0301 at the instance's header, naming the cycle, with a `help:` naming the functions to give. Haskell allows such cycles, and they loop at run time. A call at another type whose dictionary needs the instance's own (`size [x]` at `instance Size (List a) : Size a`) is recursion through the dictionary, E0301 at the instance's header. Any other error in a default at an instance is reported at the instance's header too. Messages name a default as the default of `C.f`: "cannot prove …, the postcondition of the default of `Sized.is_empty`".
  - **Sealed as an instance's function, from the class's module.** Outside the class's module, an instance's function that is a default is known by its signature, the class's at the instance's type, also in the instance's module: changing a default never breaks a proof elsewhere. `transparent fn` in the class makes its body visible to importers, at every instance that takes it. `transparent` on a class's function without a default is E0105.
  - **At run time** the instance's dictionary holds the default compiled at the instance's type, so the direct call at a known instance and specialization by dictionary (§14) work as for any instance's function.

- **A signature of its own (#225).** An instance's function may write an ordinary signature, to promise more than its class, or require less, where the instance is known:

  ```checkers
  class Size a
      fn size x -> n : x~a, n~Int

  instance Size (List a)
      fn size xs -> n : xs~List a, n~Int, n >= 0
          match xs
              []        -> 0
              _ :: rest -> 1 + size rest

  fn known xs -> r : xs~List Int, r~Int, r >= 0
      Size.size xs                # the instance's postcondition
  ```

  - **Its shape is the class's.** The same parameters, in order, each `own` or `ghost` as in the class, a parameter for the class's `t~ghost Type` one (#161) written `t~ghost Type` (where it is the instance's type, as in the body; E0365 for another type), and the class's class clauses; the types are the class's at the instance's type, up to refinement: `n~Nat` for the class's `n~Int` is allowed (`Nat` is `Int` refined), `n~Bool` is E0365, at the type, with the class's declaration as a note. The names are the instance's own. Its context is the instance's, written in its header; a clause of the context written in the signature too is the same clause. A class's type (`Options`) is the instance's, as in the class's signature at the instance. One difference in `own` is allowed: an instance may add `own` to a parameter the class takes without it (`k~own (a -> m b)` for the class's `k~(a -> m b)`, `act~own (Io a)` for `mx~m a`, in `Io`'s `bind`, and `x~own a` for `x~a` in `Io`'s `pure`). Where such a function is called at an instance known once its arguments are checked (`bind act k` at `Io`, or a `do` block's line), its arguments are given as the instance's parameters: a resource may be given to one. It asks less of callers, since any value may be given where one used exactly once is expected (§8.4); the instance's body uses it exactly once (E0401 otherwise, as for any `own` parameter). Through the class (`Monad.pure x` where the monad is a type parameter) the class's signature holds: a resource may not be given. `own` added anywhere else (inside a parameter's type, the result) is E0365, as is `own` the class has and the instance doesn't.
  - **It refines the class's**, checked by the prover as a refined function type is (§7.5): preconditions contravariant, postconditions covariant. For any values of the class's parameter types, the class's preconditions imply each of the instance's (E0371 at the instance's precondition otherwise: a call through the class needn't establish it). A type equation is a precondition too (§9.3), compared without the prover: the instance's must follow from the class's at the instance's type, equal types being equal, as a call's are solved (`b == Int` in `fn f x y -> r : x~Int, y~b, r~b, b == Int` for the class's `fn f x y -> r : x~a, y~b, r~b` is E0371 at the equation, since a generic caller may pass a `String`; for the class's `b == a`, `Int == b` is allowed); and where the class's preconditions hold, the instance's preconditions and postconditions imply each of the class's postconditions, a refinement of the result's type included (E0371 at the instance's signature otherwise, naming the class's condition; `n~Int` for the class's `n~Nat` doesn't promise `n >= 0`). Refinements inside the types are compared too, as §7.5 compares them, at any depth (a type argument by its variance, a tuple's part, a function type's parameter and result): a parameter's type in the class must imply the instance's, and the result's type in the instance must imply the class's, where the class's preconditions hold. Where both have a refinement in the same place, the prover shows the implication (E0371 at the instance's type otherwise, with what it needs and a counterexample: `r~(Int, (n~Int, n > 1))` for the class's `(Int, (n~Int, n > 2))`). Where only the type that must be implied has one, no proof can give it, because a refinement inside a type is never gained from an existing value: E0371 without the prover (`r~Option Int` for the class's `r~Option Nat`; `xs~List Nat` for the class's `xs~List Int`, which a caller through the class may pass `[-7]`; `f~(Nat -> Nat)` for the class's `f~(Nat -> Int)`). As in §7.5, a function type's own parameter is the exception: there the comparison is an obligation for any value, so `f~(Int -> Nat)` for the class's `f~(Nat -> Nat)` is E0371 with the counterexample `-1`. Each E0371 has the class's declaration as a note, and a counterexample when there is one. A signature identical to the class's is allowed, with no warning.
  - **The body is checked against it**, so the stronger promise is proved once, where the instance is (E0450 at the instance's postcondition).
  - **At a known instance** (the call's dictionary is that instance's, as for the direct call, §14, and in the prover), a call checks the instance's preconditions instead of the class's and assumes its postconditions, and the class's where the class's preconditions hold. The call's type is the instance's result type at its arguments (#289): with `fn pos w x -> r : w~a, x~Int, x > 0, r~Nat` in the class and `fn pos w x -> r : w~Box, x~Int, r~Int, x > 0 implies r >= 0` in the instance, `pos b (-5)` is an `Int`, accepted where an `Int` is needed and E0450 where a `Nat` is (at that use: "cannot prove `r >= 0`, the postcondition of …"), and `pos b 5` is a `Nat` there, from the instance's postcondition; with the instance's `r~Nat` instead, both are `Nat`s. A call whose instance isn't known where it is written (`\w -> pos w (-5)`, the type of `w` known only from a later use) has the class's result type, which the class promises only where its preconditions hold: so where the instance's result type lacks a refinement the class's has (`r~Int` for the class's `r~Nat`, or one inside it), the call must have it, from the class's preconditions holding at the call or else from the instance's signature at its arguments (E0450 at the call otherwise, "cannot prove that `pos w (-5)` is a `Nat`"; under a recursive type, only the class's preconditions will do). Its body is visible to the prover as any instance function's is: in its module, or everywhere if it is `transparent` (below). Whether a dictionary is known is decided once the module's bodies are checked, so it doesn't matter where the instance is declared. A partial application of the class's function, or the class's function as a value, at a known instance has that instance's signature as a refined function type (§7.5, #252): `count 0` at `List Int`, with `fn count k xs -> n : k~Int, xs~List a, n~Int, n >= k`, is `(xs~List Int -> n~Int, n >= 0)`. Its result type is the instance's too: with the instance's `r~Int, x > 0 implies r >= 0` for the class's `x > 0, r~Nat`, `let f = pos b` gives `f (-5)` as an `Int` (E0450 where a `Nat` is needed) and `f 5` as a `Nat`, from the instance's postcondition. Its preconditions about the arguments given are checked where it is written; passed as an argument, it is compared with the parameter's type as any function is (preconditions contravariantly, postconditions covariantly); called, its preconditions are obliged and its postconditions are facts there. A value checked against a type is compared once the instances its types choose are found; one whose instance isn't known where it is written (`let f = count 0`, its type known only from a later call) has the class's signature for the parameters it still takes, and each call of it is a call of the class's function, with the instance's postconditions. Through a clause's dictionary, the class's signature.
  - **Generic code** (a dictionary from a clause, or an instance's context) sees only the class's signature: adding a signature to an instance never changes what a generic caller may assume or must establish.
  - **Lemmas** are unchanged: their statements are the class's at the instance; a proof may use the instance's stronger postconditions.
  - **At run time** nothing changes: the dictionary holds the instance's function, which a known call calls directly.

- **Sealed by default (#249).** An instance's function is sealed outside its module, as any function is (§6): an importer's proofs know its signature (its own, or the class's at the instance's type) and not its body. `transparent fn` in an instance makes the body visible to importers, with the functions it calls that its module doesn't export, as `export transparent fn` does; `transparent` on an instance's type or lemma is E0105. In its own module an instance's function is visible without the modifier. Its dictionary is always visible, so a known instance is always known; only what its functions do is sealed. Run time is unchanged: the direct call and specialization still call the instance's function. Where an importer's proof needs what a body does, prefer a signature of the instance's own (above) to `transparent`, unless the body is the natural specification (`le x y` is `x <= y`). In the standard library, these are `transparent`: the prelude's `Ord`, `Add`, `Sub`, `Mul`, `Neg`, `Monoid`, `Functor`, `Monad` and `Seq` instances, `Functor Array`, `Token Int Int`, and `std.json`'s `Token` and `Seq Tokens` instances.

- **Coherence.** An instance is for a type constructor applied to distinct variables (E0281), of the class's kind (E0286). A tuple type `(a, b)` counts, and so does `()` (its constructor takes no parameters, as `Bool`'s doesn't), written `()` or `Unit`; any other alias is E0281; its context is classes of those variables. A tuple's type constructor is the pair (#673): `instance C (a, b)` covers every tuple of two or more parts, `b` being the rest, so `(1, 2, 3)` uses it with `b` as `(Int, Int)`; an instance for `(a, b, c)`, which is `(a, (b, c))`, is E0281 (#130). It is declared in the package of the class or of the type (Rust's orphan rule, E0282). No two instances of a class have the same type constructor (E0283). An instance is visible wherever its module is loaded.
- **Using a class.** A clause `C t` in a signature is an implicit parameter, the dictionary. `t` may be a parameter `t~ghost Type` passed explicitly (#161): the dictionary is then an implicit parameter right after `t`, found once the type passed is known. A partial application that hasn't reached `t` has the clause in its type, `(t~ghost Type) -> {Parse t} -> Option t`, as any function taking a `ghost Type` does with what follows it. Each use of a function with such a parameter finds it once the types are known: a dictionary in scope (a clause of the enclosing function) for that class and type, or the instance for the type's constructor, with its context found the same way, however deeply the type nests (E0284 if there is none, E0285 if the type isn't known). A request that needs itself again, or a request grown from it (whose types embed the earlier request's), has none: finding it would never end (#681). Only instances build dictionaries (E0287).
- **A class through its module.** A class another module exports is named through that module's qualifier, `m.C`, as a type is (`files.File`, §16.2), and `m.C` is the class wherever `C` may be written: `parse.Parsable.parse` is its function (`m.C.l` a lemma, for `have`), `parse.Parsable.Error a t` its type, `parse.Parsable Int Int` a clause, and `instance sized.Sized (Box a) : sized.Sized a` an instance of it whose context is it too. A class, its functions and its types behave the same however they are named: in their own module, imported unqualified, or through the qualifier. `m.C` as a value is E0287 and `m.C.Name` without its types E0291, as `C` is; an `m.C` the module doesn't export is E0206, as for any `m.name`. A local named `m` hides the qualifier.
- **A type's class clause (#385).** A type's header may have class clauses among its constraints (`record`, `enum`), about its parameters, followed by equations and predicates that use them, as a function's constraints are: `record Packed s : Seq s, Seq.Elem s == U8`. Each is a condition on the type, as the header's refinements and equations are: **The user never restates a type's header clauses:** wherever the type is mentioned (a function's signature, a class's function, an instance's head, an instance's function), they are implied.
  - **Checked (wanted)** wherever the type is written with arguments (a signature, a field, a type argument) and wherever a value of it is built: the dictionary is found as a function's clause's is, a dictionary in scope or an instance (E0284 if there is none, E0285 if the type isn't known). `Packed (List U8)` checks; `p~Packed Int` is E0284, "no instance of `Seq` for `Int`".
  - **Assumed (given)** wherever the type is mentioned and its dictionary can't be found there (it is at a type parameter, `Packed s`): it is an *implied clause*, as if written. In a function whose signature mentions the type at any depth (a parameter's type, the result's, inside `List (Packed s)`), it is an implicit parameter right before the first parameter whose type needs it (the result: after the last parameter). The body uses the dictionary, and the header's equations and predicates hold there: `fn first p -> r : p~Packed s, r~Option U8` may take `p.bytes` apart as a `Seq` of `U8`. Each caller finds it as for a written clause, and can, since writing `Packed t` at its own types was already checked. A clause written too, or a dictionary in scope, is the same clause.
  - **Inside the type**, its fields and constructors are checked with the clause given: `items~s, Seq.size items > 0` is a field and its invariant.
  - **Values carry no dictionary**, so layout and run time are unchanged: the dictionary is an implicit argument of the type, which the type's written form never shows (`Packed s`), found where the type is written. By coherence (one instance per class and types) the dictionary is fixed by the type's other arguments, so two types that differ only in where their dictionaries were found (a clause's, an instance's) are the same type.
  - **An instance** whose head mentions the type (`instance Sized (Packed s)`) has its clauses implied in its context, after the written context: wherever the instance is used, they are found as its context is, at the types asked for. Its functions have them too, as implied clauses of their signatures, whether they take the class's signature or write their own.
  - **A class's function** whose signature mentions the type (`fn measure p -> n : p~Packed t, n~Nat` in `class Measure t`) has them as any function does: implicit parameters of the function and of its field in the dictionary, after its own type variables and clauses, so each call passes them, found where it is called. An instance's function whose types find the dictionary (`Packed (List a)`, at `instance Measure (List a)`) takes it from the field's parameter.
  - A class clause whose types mention none of the type's parameters is E0373: it says nothing about the type. A type's class clause isn't E0287.
- **At a refinement alias** (#226). A class used at a refinement alias `T` of a type `B` (`Make Nat`) runs `B`'s instance (`Make Int`'s), which is valid only where that instance gives `T`'s values: E0456 at the use otherwise, whose `help:` suggests using `B` instead. An instance for an alias itself is E0281, whose `help:` says this. Only a value of the class's type the instance *gives* needs it; a value it is given needs nothing, as a `T` is a `B`.
  - **Results.** At a call of the class's function whose dictionary is that instance's (`make (-1)`, or `Read.read 5 Nat` passing the type explicitly), each value of the class's type in the result (the result itself, or one inside it: `Some`'s, a tuple's part, a field) must be a `T`, from what the prover knows at that call: the instance's signature at the call's arguments (§9.8's "A signature of its own") and its body where that is visible (in the instance's module, or where it is `transparent`, below). So `make (-1)` at `Nat` is E0456, "cannot prove that `make (-1)` is a `Nat` (`(make (-1)) >= 0`)", unless `Make Int`'s `make` promises `r >= 0`; with `Some v -> v == x`, `Read.read 5 Nat` gives a `Nat` and `Read.read (-1) Nat` doesn't. A part of the result a finite walk doesn't reach, one under a recursive type (`List t`, `Tree t`, the whole of it) or a function (`Int -> t`, `Option (Int -> t)`), is checked as one, from the instance's signature: its type for the part, at the call's arguments, must imply the class's at `T`, as a refined type does (§7.5; for a function, #579's comparison): `r~Tree Nat` for `Tree t`, `r~(x~Int -> y~Int, y >= 0)` for `Int -> t`. A list may instead be promised element by element with `std.list.all`: for `List t` the obligation is `list.all (\n -> n >= 0) (several 3)` (each element's predicates at `T`, joined by `and`), which `list.all (\x -> x >= 0) r` in the signature gives (the prover compares the two functions by what they return; `all` is `transparent`, so the instance's body proves it from `all`'s). Otherwise the use is E0456, "cannot prove that `several 3` has type `List Nat`", whose `help:` names both promises. Another recursive type has no such predicate: only its type promises it.
  - **As a value** (#252). The class's function used as a value or partially applied is checked where the value is finally used: compared with the function type expected there (`list.map make xs` at `List Nat`: wherever `list.map` may call it, the instance's postcondition makes its result a `Nat`; `list.map make [-1]` is E0450 there), or, for a local defined as one (`let f = make`), at each call of it as at a call of the class's function (`f 5` at `Nat` is accepted when `make` promises `u >= 0 implies r >= 0`). Compared with a type, it has the instance's signature (§9.8's "A signature of its own") where that instance's function has one of its own; otherwise, and where it is used other than as a call or against a type, it is checked through the dictionary.
  - **Through the dictionary.** Anywhere else the dictionary goes (to a function with the clause `C a`, a value checked as above, an instance's context such as `Make (List a) : Make a` at `List Nat`), generic code may call any of the class's functions with any arguments its signature allows at `T`: for each of them, wherever the class's preconditions hold, with its parameters of the class's type `T`s, its result's values of the class's type must be `T`s. So `larger x y`, of two `Nat`s, is a `Nat`: `Ord`'s functions give no value of the class's type; `made 1`, with `fn made u -> r : Make t, u~Int, r~t`, is E0456 unless `Make Int`'s `make` promises `r >= 0` for every `u`.
  - **Function parameters.** A parameter of a function type that takes the class's type (`f~(t -> Bool)`) is called by the instance with values it gives, and one that takes a function giving it (`f~((Int -> t) -> Bool)`) is given such a function by the instance. The class's type for the parameter at `T` must imply the instance's own type for it, as a refined function type does (§7.5: preconditions contravariant, postconditions covariant), at any depth, with a refinement written as an alias or inline: `f~(Nat -> Bool)` and `f~(x~Int -> Bool, x >= 0)` take only `T`s; `f~((x~Int -> y~Int, y >= 0) -> Bool)` is given only functions whose results are `T`s. Else the use is E0456, at a call as through the dictionary.
  - A refinement alias inside a type argument (`U8` in `Seq (Array U8)`) is the instance's variable, which it is generic in: nothing is checked, unless the instance's context uses the class at it (`Make (List a) : Make a`), where it is checked as above.
  - The instance's body counts only where the prover sees it: outside the instance's module, a sealed instance function (the default) is known by its signature alone, so `make 5` at `Nat` with `make u = u` and no signature is E0456 there, and accepted if `make` is `transparent`.
- **At run time** a dictionary is a record of the class's functions, passed as an argument; lemmas are erased.
- **In the prover** a class's function reading an unknown dictionary is a field of it, uninterpreted; with a known instance's dictionary it is that instance's function: inside the instance's module its body is visible, as any function's is; outside it, the function is sealed (§6): the prover knows its signature (its own, or the class's at the instance's type) and its body only if it is marked `transparent` (#249). A class's lemma is assumed for every dictionary, as each instance proves it; it is used with `have C.l …` (or `have l …`).
- **Termination.** Using an instance of the same module is a call of the function building its dictionary, which calls its functions and lemmas, so recursion through a dictionary is found like any other.

**Operators (M24).** On numbers, `+ - *`, negation and comparisons are built in, as before. On a type with an instance of the prelude's `Add`, `Sub`, `Mul`, `Neg` or `Ord` (or a type parameter with such a clause), `x + y` is `add x y`, `-x` is `neg x`, `x <= y` is `le x y`, `x >= y` is `le y x`, `x < y` is `not (le y x)` and `x > y` is `not (le x y)`. Which one an operator is waits, as a class's function's dictionary does, until its operands' type is known: in `let f = \p -> p + p` followed by `f v`, `+` is `add` if `v`'s type has an `Add` instance, built-in addition if it is a number. An operand type never known is a number's, as a literal's is (`Int` for negation's, `Nat` for the others). With no instance, the error is as for numbers (E0210). `Monoid` adds `zero` and the lemmas `assoc`, `zero_add`, `add_zero` (stated with `+`, so each needs `Add a`). `Int` has instances of all of these, so generic code works at numbers.

**Classes over type constructors (M25).** A class's parameter is a type constructor when its members apply it to arguments: in `class Functor f`, `xs~f a` makes `f` of kind `Type -> Type`. An instance is then for a type constructor short of that many parameters (`instance Functor List`, `instance Functor (Pair k)`; E0286 otherwise). A class's function may have type variables of its own (`a`, `b` in `fmap`), each an implicit parameter of its field in the dictionary. Any auto-bound type parameter applied to arguments is a type constructor in the same way (#504). `f a` is matched against `List Int` with `f` as `List` and `a` as `Int`. A recursive type may not be the argument of a type constructor parameter (E0354): `f` could use it to the left of an `->`. In the prover, at a type constructor parameter, `fmap` is a function Z3 knows nothing about but what `have Functor.fmap_id xs` and `have Functor.fmap_comp g h xs` give.

```checkers
class Functor f
    fn fmap g xs -> ys : g~(a -> b), xs~f a, ys~f b
    lemma fmap_id xs : xs~f a
        ensures fmap (\x -> x) xs == xs
    lemma fmap_comp g h xs : g~(b -> c), h~(a -> b), xs~f a
        ensures fmap (\x -> g (h x)) xs == fmap g (fmap h xs)

fn doubled xs -> ys : Functor f, xs~f Int, ys~f Int
    fmap (\x -> x * 2) xs
```

**A class's types (#133).** A class may declare a type, `type Name`, that each instance gives: it names a type that depends on the class's parameter. Inside the class, its functions and lemmas use it by its bare name, anywhere a type may appear (a precondition's predicate too). It takes no parameters of its own (E0124). `type Name = T` gives it a default, taken by each instance that doesn't give the type. A default may use the class's parameters, which at each instance are the instance's types: with `type Items = List a` in `class Wrapped a`, `Wrapped.Items Int` is `List Int` and `Wrapped.Items (Box b)` is `List (Box b)`, unless those instances give `Items` themselves.

```checkers
class Display a
    type Options = NoOptions
    fn display x os -> s : x~a, os~List Options, s~String

enum NoOptions                        # no constructors: the only list of them is `[]`

instance Display Money
    type Options = MoneyOption
    fn display m os
        …

instance Display Int                  # its `Options` is `NoOptions`
    fn display x os
        …

instance Display (Pair a) : Display a
    type Options = Display.Options a  # may use its context's types
    …
```

- **An instance** gives it with `type Name = T`, or leaves it out to take the default; with no default, leaving it out is E0364, and giving a type the class doesn't have is E0363. In the instance's signatures, `Name` is that type. A class's function used in them (in a precondition, say) finds its instance from its arguments, as anywhere; where they don't tell (`valid os`, `os` a list of options), it is the instance's own (#146).
- **Using it.** Outside the class it is `C.Name t` (`Display.Options Money`; `C.Name` alone is E0291). At a type whose instance is known it **is** the instance's type, both when types are compared and in the prover: `display price [Cents]` checks, and a `match` on `Cents` with it. Its refinement comes with it: `Seq.Elem (Array U8)` is `U8`, so the first element `Seq.uncons` gives is known to be `< 256`, as in a `x :: rest` pattern. At a type parameter `a` with the clause `C a`, it is a type of its own, equal only to itself, even when the class gives a default (an instance may give another type; a base type, below, makes it a subtype of another): generic code can pass `[]`, or values it was given at that type, and what its constraints (below) allow, and nothing else. Without a clause for `a` it is E0284, as for a class's function.
- **It doesn't determine the class's type.** `Int` and another type may both have `NoOptions`. So comparing `C.Name a`, while `a` isn't known yet, with another type neither fails nor guesses: it waits until `a` is known (from another argument, or a later use of the same value), and is then compared again; if `a` is never known, the use is E0285. `(\v -> display v [Cents]) (Money 1250)` checks.
- **In core** the dictionary is a record whose fields may depend on earlier fields: its types first (`$Options~ghost Type`), then the dictionaries of their clauses (below), then its functions, whose types use them. `C.Name t` is a definition reading that field of the dictionary found for `t` (Lean's classes, structures with fields of type `Type`, work so).
- **At run time** the type is erased, but the dictionary keeps its layout word (#624), as a type argument's slot does, so generic code lays out an array of `C.Name a` as the instance's type is laid out.
- **In the prover** a known instance's type is that type. At a dictionary in scope for `t`, it is a sort of its own applied to `t`'s sort (`Display.Options a`): one instance per type, so two uses at the same type are the same sort.
- **Cycles and positivity.** An instance's type defined through itself, directly or through other instances (`type Options = Display.Options Money` in `Money`'s instance), is E0225, as for a type alias. A recursive type may not hold a class's type at itself (`kids~List (Display.Options Tree)` in `Tree`, E0354): what the instance gives isn't known while the type is checked, so it is taken as possibly negative.
- **`==`** (#614 b) treats `C.Name a` as it treats a type parameter. **Coherence** is unchanged: one instance per type constructor, so `Display.Options Money` has one meaning wherever `Money`'s instance is loaded.

**Constraints on a class's types (#176).** After `type Name`, or a default `type Name = T`, come the constraints a signature takes, about `Name`: class clauses, and predicates on a value of it.

```checkers
class Seq s
    type Elem : Ord Elem                       # its values have an order
    fn uncons xs -> r : xs~s, r~Option (Elem, s)

class Encoding s
    type Unit : u~Unit, code s u < 256         # every value's code is below 256
    fn code s u -> n : s~ghost Type, u~Unit, n~Nat
    fn units x -> us : x~s, us~List Unit
```

- **A clause** is a class of the type itself, `D Name` (E0370 otherwise). Each instance's type must have it: the dictionary is found at the instance's `type Name = T` (at its header for a default, with the class's parameters as the instance's types), as any clause is (E0284 if there is none, `help:` naming the context to add). In generic code with the clause `C a`, `C.Name a` has it: the dictionary is a field of `C a`'s, so `le x y`, `x <= y` and passing values to a function with the clause `D b` work. A clause on a class's type in a signature (`Add (Seq.Elem s)`) is an ordinary clause: an implicit parameter, found once `s` is known.
- **A predicate** names a value of the type first, `u~Unit` (E0370 if it doesn't, or if a second name is given), and may use the class's functions. A class's type is a type of its own (above), so without a base type (below) a predicate reaches its values through them: `u < 256` is E0210, whose `help:` shows both ways to say it, a base type (`u~Int, u < 256`) or a class's function (`code s u < 256`). A function used there whose arguments don't tell the instance takes the class's parameter explicitly (`s~ghost Type`, #161), since `C.Name a` doesn't determine `a`.
- **A base type** (#360) is given by naming the value with another type, `type Unit : u~Int, u < 256`. Typings of the one name combine, as a parameter's do (§9.3): `u~Unit, u~Int` says the same, `u~Int, u~Nat` is an `Int` that is also a `Nat`, and typings without one base type are E0372 (`u~Int, u~Bool`). A base type may name the class's parameters and its other types (`type Run : r~List Unit`, `type Part : p~List s`). Every instance's type is then a refinement of the base satisfying the predicates, and `C.Name a`, in the class and in generic code with the clause `C a`, is a subtype of the refined base at `a` (`(u~Int, u < 256)`, `List (C.Unit a)`, `List a`):
  - **Its values are the base's.** They may be used wherever the base is expected (passed, returned, kept in a `List Int`, as a function's result where an `Int`-giving function is expected), and an operator on them is the base's (`one x + 1` is an `Int`, `u < 256` compares `Int`s). Each value satisfies the predicates and the base's own refinement: the prover assumes them, as for predicates through class functions, and in the prover the type has the base's sort.
  - **Not the other way.** A value of the base isn't a `C.Name a` (any instance may give a narrower type): `3` or an `Int` where a `C.Name a` is expected is E0201, at the top of a type or inside one (E0262: `List Int` as `List (C.Name a)`, or a function taking `C.Name a` where one taking any `Int` is expected). `C.Name a` and `C.Name b` stay different types.
  - **Checked at each instance** (and at each instance that takes a default), against the base with the instance's types put in (its types for the class's parameters, its definitions for the class's types): the instance's type must be the base, up to a refinement at its top, or E0201 at its `type Name = T`, "`Encoding.Unit` must be `Int`, or a refinement of it, but `String` is not" (a refinement inside the base can't be dropped: `List Int` for `List U8` is E0201 too); its values must satisfy each base type's own refinement (`u~Nat` refuses `type Unit = Int`) and the predicates, each a proof as above (E0450, with a counterexample). Where the base fails, the predicates aren't checked.
  - **Cycles.** A base type that reaches its own type, directly or through the class's other types' base types (`type A : a~List B`, `type B : b~List A`), is E0370.
  - A class's function through which a predicate is stated works as before, with or without a base type.
- **Checked at each instance.** Every predicate holds of every value of the type the instance gives, or takes as the default: a proof by Z3, with the instance's functions. `type Unit = U8`, with `code` its value, proves `code s u < 256`; `type Unit = Nat` is E0450 at `type Unit = Nat`, "cannot prove that every `Nat` satisfies `code s u < 256`, as `Encoding.Unit` requires", with a counterexample (`u = 256`). A default is checked at each instance that takes it (reported at its header), at that instance's types, since its predicates are about that instance's functions: `type Run = List s : r~Run, size s r < 3` at `instance Short Raw` is about `List Raw`.
- **Assumed in generic code.** With the clause `C a` in scope, every value of `C.Name a` satisfies the predicates: the prover assumes them of each such value, a parameter, a local, a field, an element, a call's result, as it assumes a refinement alias's (§7.3). At a known instance, `C.Name t` is the instance's type, whose own refinement implies them.
- **At run time** a clause's dictionary is a field of the class's dictionary; predicates are erased.

**Classes of several types (#145).** A class may take several type parameters, `class Hole s h`, when what is allowed is a property of the types together: which hole types a formatter accepts.

```checkers
class Hole s h
    fn hole tag x -> r : tag~s, x~h, r~String

instance Hole Format a : Display a    # any type with a display
instance Hole Page String             # only strings
instance Hole Plain String
instance Hole Plain Int               # strings and ints, nothing else
```

- **Declaring.** Each function and lemma mentions every parameter of the class in its parameters' types, or takes it explicitly as `t~ghost Type` (above), as `class TryFrom s t` with `fn try_from x t -> r : x~s, t~ghost Type, r~Option t` does (E0368 otherwise, at the member, naming the parameter): otherwise a use couldn't tell which instance it means. A parameter that appears only in a type equation whose other side is fixed by the parameters mentioned counts as mentioned (#209): with `fn count xs a -> r : Seq s, Seq.Elem s == t, xs~s, a~ghost Type, r~Nat` in `class Count a t`, a use finds `t` from `xs`'s type, then the instance for `a` and that `t`. Each parameter's kind comes from how the members use it, as for one parameter (M25).
- **An instance** gives a type for each parameter (E0292 otherwise). Each is a type constructor applied to distinct type variables (E0281), or a bare type variable, except the first, which can't be (E0281); the variables are distinct across all the types (E0281). Its context is classes of those variables. With one parameter, `instance Ord List a` is E0292 too (`instance Ord (List a)` is meant).
- **Coherence.** An instance is declared in the package of the class, or in the package of the type constructor of one of its types, provided no type before it is a bare variable (E0282, labelled at the variable when one comes first): Rust's orphan rule ([RFC 2451](https://rust-lang.github.io/rfcs/2451-re-rebalancing-coherence.html)). So `instance Hole Format Money` may be in `Money`'s package though `Hole` and `Format` are foreign there; `instance Rel Format a Money` may not, since the bare `a` comes first (it may be in `Format`'s). This is coherent across packages: of two overlapping instances in different packages, allowed by their types at positions i and j, i = j can't overlap (types of different packages at the same position); if i < j, the second has at position i the first's type (a bare variable there is forbidden), so its package depends on the first's and sees its instance, and the overlap is found there; j < i likewise. An instance in the class's package is seen by every package that can use the class. Two instances whose types can match the same types are E0283: at each position the same type constructor, or a variable in either (`Hole Format a` and `Hole Format String` overlap; `Hole Format a` and `Hole Page String` don't).
- **Using a class.** A clause `Hole s h` is an implicit parameter, the dictionary, as for one parameter. An instance is chosen once the use's types are known wherever the instance names a type constructor; where it has a bare variable, that type need not be known yet. With `instance Hole Format a : Display a`, a use at `Format` with the hole's type not yet known chooses it at once, and its `Display a` waits for `a`. With `instance Hole Page String`, the use waits until the hole's type is known, even though it is `Page`'s only instance; with `Hole Plain String` and `Hole Plain Int`, the same. An instance is never chosen because the others have been ruled out: instances are registered as their modules are checked, so the set visible at a use depends on what has been loaded, and choosing "the only one left" would give a use different meanings in different module orders. E0284 if no instance can match; E0285 if the types an instance needs never become known (its label names the instances that could match, when there are several). A dictionary in scope is used for exactly its types: a use whose unknown types it could match waits for them.
- **A class's types** are given by each instance; outside the class, `Hole.Options s h`, a type for each parameter (E0291 with fewer). In the prover, at a dictionary in scope, it is a sort of its own applied to the sorts of all the types.
- Everything else is as for one parameter: the dictionary is a record of the class's functions; a known instance's functions are visible to the prover and an unknown dictionary's fields are uninterpreted; a class's lemma is assumed for every dictionary; termination through dictionaries is found the same way. A class with one parameter is unchanged.

**Sequences (#169).** The prelude's class `Seq` lets the patterns `[]`, `x :: rest` and `[p1, …, pn]` take apart any type with an instance, as `Add` lets `+` work on any type with one: a function written once works on lists, arrays (`Bytes` too) and strings.

```checkers
export class Seq s
    type Elem
    fn size xs -> n : xs~s, n~Nat
    fn uncons xs -> r : xs~s, r~Option (Elem, s),
                        match r
                            None           -> size xs == 0
                            Some (_, rest) -> size rest < size xs

fn count xs -> n : Seq s, xs~s, n~Nat
    match xs
        []        -> 0
        _ :: rest -> 1 + count rest
```

- **Instances.** `List a` (`Elem` is `a`; `size` is the length), `Array a` (`Elem` is `a`, so a `Bytes`' is `U8`; `size` is `len`) and `String` (`Elem` is `Char`; `size` is the number of bytes, which `uncons` makes smaller by a whole character). All three are in the prelude, so a `match` needs no import.
- **Patterns.** On a value whose type is not `List` and has a `Seq` instance, or is a type parameter with a clause `Seq s` in scope, `[]` matches where `Seq.uncons xs` is `None`, `p :: q` where it is `Some (x, rest)` with `p` matching `x` and `q` matching `rest`, and `[p1, …, pn]` is `p1 :: … :: pn :: []`. A nested pattern takes `rest` apart with another `uncons`. `uncons` is called once for each value taken apart, however many arms test it. On `List a` a `match` is built in, unchanged (its constructors and these patterns mix, its proofs and memory reuse are as before), as numbers keep their built-in `+`; so is a `match` on a value whose type isn't known yet. A `let` or a lambda's parameter takes a sequence apart the same way.
- **Mixing** these patterns with the type's own constructors in one `match` (`String b` and `[]` on a string) is E0248. A type with no instance and no clause is E0241, as before.
- **With literals.** A type with literals (`String`, `Bytes`) may be matched with these patterns and literals (`"abc"`, `b"ab"`) in one `match`, in any order. The arms are tried in order, as always: a literal matches where the value equals it, a sequence pattern as above. `uncons` is called where an arm with a sequence pattern is tried, at most once on any path. A pattern of another type (a tuple, `()`) is a type error at it.
- **Exhaustiveness** is that of a `match` on `Option`: `[]` and `_ :: _` cover everything. A missing case is shown as a pattern of the sequence (`[]`, `_ :: []`).
- **Written as patterns (W011, #269).** A `match` on `Seq.uncons e` (however `uncons` is named) whose every arm is `None`, `Some (p, q)`, `Some _`, `_`, or `|` of these, is a warning: it is the `match e` with `[]`, `p :: q` and `_ :: _` in their places, and the `help:` gives those arms. Not warned: an arm that binds the `Option` or the pair (`r`, `Some pair`), a `let`'s or a lambda's pattern, a `match` whose sequence's type isn't known yet (there `[]` and `::` would be a list's), and the standard library and dependencies.
- **Termination (§5.3).** `uncons`'s postcondition is a fact after each of its calls, as for any call (#538), so in a `::` arm `Seq.size rest < Seq.size xs` is known; guessed measures try `Seq.size` of a parameter taken apart so. Each instance proves the postcondition in its `uncons`.
- **In the prover (§7.3)** the patterns are the `match` on `uncons`'s result they stand for.
- **At run time** `uncons` on an array takes constant time: the rest is a slice sharing the array's storage (§14). On a string it is written in Checkers from two builtins on a non-empty string, `string_first` (the first character, decoded) and `string_rest` (the rest of the bytes, a slice sharing them): `if len s.bytes == 0 then None else Some (string_first s, string_rest s)`.
- **Building values** is not part of this: `[]`, `x :: xs` and list literals build lists.

The prelude declares `Ord` (`le`; `trans`, `total`, `antisym`) and the lemma `refl`, with instances for `Int` (so `Nat`, `Char` and the fixed-width numbers), `Bool` (`False` first), `String` (by bytes, which is by scalar values; a builtin with three axioms), `List a` (lexicographic) and `Option a` (`None` first); `Functor`, with instances for `List`, `Option` and `Result e` (`std.array` has `Array`'s, `std.io` `Io`'s and `IoResult e`'s); `Monad` (from `std.monad`, below); and `Seq` (`Elem`, `size`, `uncons`), with instances for `List a`, `Array a` and `String`.

**Monads.** `std.monad` declares the class `Monad m`: `pure x` (a computation giving `x`; `Io`'s takes `x~own a`, so at `Io` it may be a resource, §9.8) and `bind mx k` (`mx`, then `k` with what it gave), and the three monad laws as class lemmas each instance proves: `left_id` (`bind (pure x) k == k x`), `right_id` (`bind mx (\x -> pure x) == mx`) and `assoc` (`bind (bind mx k) h == bind mx (\x -> bind (k x) h)`). Its exports are in the prelude: every module has `Monad`, `pure`, `bind`, `funext` and `bind_ext` without an import, and `import std.monad` names them `monad.pure`, `monad.Monad.left_id`. A name both `std.prelude` and `std.monad` export is `std.prelude`'s: a bare `assoc` is `Monoid`'s law, and `Monad.assoc` the monad's. Classes have no superclasses, so `Monad` doesn't require `Functor`. Its instances: `Io` (§8.1, in `std.io`; its laws are axioms), `IoResult e` (§8.1, in `std.io`; its laws proved from `Io`'s, with `bind_ext`), `Option` (`None` stops; `Some x` passes `x` on), `Result e` (`Err e` stops with its error; `Ok x` passes `x` on) and `List` (`bind xs k` appends the lists `k` gives for each element, in order), with their laws proved. `funext` is an axiom (§7.4): functions equal at every argument are equal (`same: forall x : x~a, k1 x == k2 x` gives `k1 == k2`). It is true in the prover's model, where functions are compared at the values of their parameter's type (§7.3), but no proof can show it, since a `forall` reaches the prover only through `have`; `bind_ext` follows from it at any monad (`bind mx k1 == bind mx k2` for continuations equal at every value), which a proof about a monad whose `bind` is sealed needs. Both hold at every `a`: at a refined `a` (`Nat`), `same` covers every value the functions are compared at.

### 9.9 Named preconditions and `forall` (#632, M23)

`name: p` names a precondition. `forall x y : x~a, y~a, c1, …, cn` holds of all values of its variables: its clauses are the ones that follow and mention a variable (parenthesize to end it sooner), the last its conclusion. A clause that mentions none of them, before any clause but its variables' types, would end it with no conclusion (E0126). It may appear only in a named precondition or a lemma's `ensures` (E0289), in a positive place: the precondition itself, under `and` or `or`, after `implies`, inside another `forall`'s conclusion (E0289 otherwise).

- Its variables range over their types wherever the prover proves or uses it: a `Nat` is non-negative and a refinement's predicates hold.
- **At a call** it is an obligation, proved with fresh values for its variables, which are known to be in their types. A `forall` precondition of the calling function whose variables have the same representation (`Nat`, `Int` and refinements of `Int` share one) is given at those values where they are in its own variables' types, so a function passes its own hypothesis on: one over `Nat` meets one over a refinement of `Nat`, not the other way round.
- **In the body** it is not given to Z3. `have name a b …` fills in the variables of its `forall`s, left to right, and gives the rest as a fact (E0290 if the count doesn't match).
- A `forall` precondition guards nothing: a call's postconditions are assumed where the call is reached instead, since it is proved there (§7.1): `if k == 0 then f k else 5` gives `f k`'s postcondition where `k == 0`, not in the `else` branch. A function passing its own `forall` on to `f` gives `f`'s postcondition at each call of it that is reached.
- **A lemma's `ensures`** may be a `forall` (#635). Its `proof` has the variables in scope by name and the premises as facts. `have l a b` with the lemma's arguments brings the `forall` into scope, given at fresh values as a precondition is; `have l a b x y` also fills in its variables. A value after the lemma's arguments that no variable of its conclusion's `forall`s takes is E0290, as one after a named precondition's is.
- **Under `and` or `or`, or after `implies`** (#912), a `forall` is proved and used the same way. In a goal each is proved at fresh values of its own, and every `forall` in scope is given at them. A fact with one in it gives the rest of what it says: `have l a b` of a lemma that ensures `a and (forall …)` makes `a` a fact, and `have l a b x` fills in the `forall`'s variables.

```checkers
lemma total_by key : Ord k, key~(a -> k)
    ensures forall x y : x~a, y~a, le (key x) (key y) or le (key y) (key x)
    proof
        have total (key x) (key y)
```

### 9.10 Templates (#132)

A string literal glued to a lower-case name before it is a **template**: `tag"text {e} text"`. The name is the *tag*, a function in scope: a qualified one (`app.page"…"`) and a partial application bound to a name (`let q = sql conn`, then `q"…"`) are tags too. A string not glued to a name is unchanged, as is one glued to a keyword (`then"a"`).

- Inside the quotes, text is as in a string, with its escapes; `{{` and `}}` are `{` and `}`. `{…}` is a **hole**; a `}` that closes none is E0005.
- A hole is `{e}`, the expression `e`; `{e | o1, o2}`, `e` with the options `o1`, `o2`; `{}`, a new parameter of the template; or `{| o1, o2}`, a new parameter with options. `e` and the options are expressions, checked in the template's scope, each with its span inside the literal.
- A hole ends at the `}` that closes it; it may hold brackets, strings and templates (`{f "a"}`). `|` splits it only outside brackets. A hole still open at the end of the line is E0006. A `:` in one is E0100 (it is no part of an expression), and so is a `#` (E0001: a comment would never let the hole close).
- The options are the inside of a list, as a direct call writes it: `{x | Precision 20, Padding 20}` passes `[Precision 20, Padding 20]`. `{x |}` is E0100.

**Formatters.** `std.string` declares the classes a template is built through, and `NoOptions`, an enum with no constructors. A template needs no import: `std.string` is loaded for a module that has one (its tag is a name like any other: `std.string`'s own, `format`, is imported, §9.11). A formatter's instances name the classes, so its module imports them, `import std.string (Template, Hole)`; their functions are names only where imported.

```checkers
export class Template s
    type Result
    fn text st str -> r : st~s, str~String, r~s
    fn finish st -> r : st~s, r~Result

export class Hole s h
    type Options = NoOptions
    fn hole st x os -> r : st~s, x~h, os~List Options, r~s
```

A tag is applied to the number of bytes of the template's text (its escapes read, `{{` one byte) and its number of holes, and gives the first state. A hole's options are `Hole.Options` of the state's type and the value's, so each value type a formatter takes may have options of its own.

**Meaning.** `tag"a{x}b{y | o}c"` is

```checkers
Template.finish (Template.text (Hole.hole (Template.text (Hole.hole (Template.text (tag 3 2) "a") x []) "b") y [o]) "c")
```

with `std.string`'s functions, whether or not the module imports them, and whatever its own names mean. Empty text pieces are left out. With positional holes it is a lambda taking them in order: `tag"{}, {}"` is `\a0 a1 -> Template.finish …`, so a positional hole's type comes from where the template is used, as a lambda parameter's does (`page"<li>{}</li>" name`).

- Each call is an ordinary use of a class (§9.8), at a span inside the template. `hole`'s instance is found at the hole's value (at the hole, for a positional one): a value of a type no instance takes is E0284 there ("no instance of `Hole` for `Page` and `Nat`"), and one whose type never becomes known is E0285 there. `text`'s and `finish`'s are found at the tag. An option of the wrong type, and an obligation inside a hole, are reported at the option or the expression.
- **The tag first.** The tag's first state, `tag n k`, is checked before anything else. If that fails (`tag` is unknown, or isn't a function of two numbers), or its type can't have a `Template` instance (it has none, or it is a type parameter without the clause `Template s`), that is the template's only error, at the tag (E0284 for a missing instance: "no instance of `Template` for `Int`: `count` isn't a template's tag"); the holes and options are not checked. A type not yet known waits, as for any use of a class.
- In the prover a template is its calls: what is known of the result comes from the instances' functions, as for any code.

### 9.11 Showing values (#126)

There is no built-in `format`: `std.string` shows values through two classes, and its `format` is a template's tag (§9.10) built on one of them. None of these is in the prelude; a module imports them, `import std.string (format, display, debug)`.

```checkers
export class Display a
    type Options = NoOptions
    fn display x os -> s : x~a, os~List Options, s~String

export class Debug a
    fn debug x -> s : x~a, s~String
```

**`Display`: for users, with options of the type's own.** `display x []` shows `x` without options. An instance chooses its options' type, or leaves it out for `NoOptions`. Options are typed, so an option a type doesn't take is a type error at the option, and every list of a type's options is accepted: where two conflict, the later one wins. No instance is derived: a type shows for users only as its author writes it, in the module that declares the type (§9.8's coherence). At a type parameter, `display` needs the clause `Display a` (E0284 without it); generic code can pass only `[]` or options it was given. There are no instances for containers (`List`, `Option`, `Result`, tuples, `Array`), not even conditional ones, and none for `Unit`. Padding is not an option: a program pads with ordinary functions.

| Type | Options | Shows |
|-|-|-|
| `Int` (so `Nat`, the fixed-width types and `Char`, which are refinements of it) | `IntOption`: `Hex`, `Binary`, `Octal` (after `0x`, `0b`, `0o`, lower case), `Plus` (a `+` before a non-negative number), `Digits n` (at least `n` digits, zeros before them and after the sign and prefix) | decimal; without options, `Parsable.parse` reads it back, and a number that isn't negative starts with a digit, and with `0` only when it is `0`, as the instance's own signature promises (§9.8) |
| `String` | `StringOption`: `Quoted` (as `debug` shows it), `Take n` (the first `n` scalar values, then quoted if asked) | the string itself |
| `Bool` | `NoOptions` | `True`, `False` |
| `Duration` (`std.time`) | `Unit`: `Nanos` (`ns`), `Micros` (`µs`), `Millis` (`ms`), `Seconds` (`s`), `Minutes` (`m`), `Hours` (`h`) | without units, as Rust's `Debug` shows it: in the largest of `ns`, `µs`, `ms`, `s` in which it is at least 1, as an exact decimal with no zeros at its end (`1.5s`, `250ms`, `1.000000001s`; zero is `0ns`). With units, the units given, as a set, split the duration: each has a whole count but the smallest, which has the rest as a decimal with no zeros at its end. Then each unit of the list, in the list's order, repeats included, shows its part and its symbol, even a zero one: 63 s with `[Minutes, Seconds, Minutes]` is `1m3s1m`, with `[Seconds, Minutes]` `3s1m`; 3.5 s with `[Hours, Minutes, Seconds]` is `0h0m3.5s`; 1.5 s with `[Millis]` is `1500ms`. Nothing checks the units' order. A rest in minutes or hours that no decimal writes exactly is cut off at 11 or 13 places, where a nanosecond is still more than the last place (`100s` with `[Minutes]` is `1.66666666666m`) |
| `Decimal` (`std.decimal`) | `DecimalOption`: `decimal.Plus`, `Places n` (rounded to `n` digits after the point, half away from zero, never with an exponent) | as `decimal.render` writes it |

The instances for `Int`, `String` and `Bool` are in `std.string`, beside the class; `Decimal`'s is in `std.decimal`, `Duration`'s in `std.time`. `std.decimal`'s `Plus` is written `decimal.Plus` where `std.string`'s is also in scope.

**`Debug`: Checkers source, for every type.** Every type has a derived instance that writes a value as source: `Some (Ok 1)`, `[1, 2]`, `(1, "a")`, `b"…"`. Strings are quoted at every level, the top included (`debug "a"` is `"a"` with the quotes); functions and capabilities are `<function>`, `<Term>` and so on, so a failed `check`, a counterexample and generic code can always show a value. `debug x` needs no clause at a type parameter.

- **By type (#170).** A value is shown as its type says, not only as it is stored, at every level: a type stored as its one field (§14) shows its constructor (`Meters 3`), at the end of a tuple too, where a field that is a tuple is laid out in place (`(1, Pair (2, 3))` is stored as `(1, 2, 3)` and shown as `(1, Pair (2, 3))`); a `String` and a `Bytes` are both bytes, and show as `"…"` and `b"…"`; an `Array U8` shows as `b"…"` and an `Array U32` as `[…]`. At run time `debug` is given its type's descriptor (§14), and so is every function that shows values of its type parameter, with `debug` or through a function it calls with that parameter: generic code shows values as code at a known type does. So does everywhere else a type comes from: a class's type kept in a dictionary (§9.8), a type constructor parameter applied (`f String`, M25), a field whose type is computed from earlier fields (`v~(if is_text then String else Int)`) or from a value its type is applied to (`ByParam True`), and a `Bag`'s elements. A `Bag` shows as `<Bag {…}>`, its values in value order (§13.2), each as many times as it is there: `bag.of [10, 9, 10]` shows as `<Bag {9, 10, 10}>`, whatever order they were put in and however each is stored.
- **A type not known when the program is compiled is an error (E0293).** Where such a function is given a type that depends on a value known only when the program runs, there is no descriptor to give: `` `show` shows values of type `a`, so `a` must be known when the program is compiled``. The label names the type and what it depends on: a variable (`if b then U8 else Int`, `ByParam b` where the field's type is computed from `b`), or a field whose type is computed from something not kept when the program runs (a ghost field). Through other functions, as for `==` (#614 b): `(through \`debug\`)`.
- **Functions when compiling.** What the compiler prints (staged code, messages, hover text) shows a function known when compiling as code: a definition's or a constructor's by its name, with the arguments it was given (`add 1`), and a lambda's closure as the lambda's code with the values it captured put in (`adder 2`, for `fn adder n` returning `\x -> x + m` after `let m = n * n`, is `\x -> x + 4`; its parameters are named `x`, `y`, `z`, `w`, `x1`, … in order). At run time `debug` shows every function as `<function>`, and every action as `<action>` (§8.1): what it would do is never shown.
- **`String`** is shown by `std.string`'s `instance Debug String`, written in Checkers: in quotes, with `"`, `\`, newline (`\n`), carriage return (`\r`), tab (`\t`), NUL (`\0`) and the other control characters (`\u{…}`) escaped. Nothing else about strings is special to `debug`.
- A type's own module may write `instance Debug T` to replace the derived one, and so may the class's module, `std.string` (which is how the prelude's `String` has its own). Elsewhere it is E0282 (another package, §9.8's orphan rule) or E0283 (another module of `T`'s package: it overlaps the derived instance). It takes no context (E0281): `debug` needs no clause at a type parameter, so a context would add nothing. Its function is given the descriptors of `T`'s arguments, so it may show values of them with `debug`.
- It is found at run time through the value's type: wherever a `T` is shown, inside other values and through generic code. So it is when compiling: a `check`, staging, folding and a value known at compile time (§8.9) show a `T` as the program does when it runs, and a known value that shows one is computed once the instance is proved, as with any function it calls. In argument position its text is put in parentheses if it has a space outside brackets and quotes, as a constructor's fields are.
- `Debug` takes no options, and templates treat it like any function: `format"{debug x}"`, or `format"{}" (debug x)`.
- The runtime's printer is the derived instance, and the text of a failed `check` (§13.3) and of a counterexample, at every level, whatever a type's own `Debug` says: two different values never look the same there. The standard library's own instances (`String`'s) are used there too. A failed `check` writes a `String` as a string literal, with the same escapes, as it writes a `Char` as `c'a'`: its module may not load `std.string`.

**`format`.** `std.string`'s template tag:

```checkers
export record Format
    parts~List String                 # the last first

export fn format n k -> f : n~Nat, k~Nat, f~Format
    Format []

instance Template Format
    type Result = String
    fn text f str
        Format (str :: f.parts)
    fn finish f
        concat (list.reverse f.parts)

instance Hole Format a : Display a
    type Options = Display.Options a
    fn hole f x os
        Format (display x os :: f.parts)
```

```checkers
format"{name} is {age}"               # Ada is 36
format"{n | Hex, Digits 4}"           # 0x00ff
format"{| Quoted}" name               # "Ada"
format"{debug point}"                 # Point 1 2
format"{point}"                       # error at `point`: no `Display` instance for `Point`
```

- It accepts any type with a display, through one instance over all of them; a hole's options are its value's type's own, and an error in a hole is at the hole (E0284 for a value with no `Display`, a type error at an option of another type).
- It is imported like any other `std.string` name: `import std.string (format)` for `format"…"`, or `import std.string` for `string.format"…"`. Without an import it is an unknown name (E0204). The compiler knows nothing special about it: an unknown name that a standard-library module exports gets a `help:` naming the import (`add \`import std.string (format)\``), whatever the name.
- `format x`, a call of a tag on a value, is an ordinary type error, as for any function of two numbers. Where a function whose result has a `Template` instance is called outside a template, a type error at the call or at its first argument gets a `help:` saying the function is a tag: ``write `format"…{x}…"` to put `x` in a template``.

---

## 10. Milestones

Reordered (#520) so that Checkers can run CLI tools before the prover exists.

| # | Deliverable | Done when |
|---|-------------|-----------|
| M0 | Rust workspace; lexer with layout (§9.1); parser for §9.2; naming warnings (§9.7); source-span diagnostics; `checkers parse` / `checkers check` | `examples/json.ck` and every spec example parse; golden tests for errors and warnings |
| M1 | Type checker: modules and imports, dependent types with implicit arguments (bidirectional elaboration, pattern unification), enums/records (strict positivity), `match` → case trees with exhaustiveness (#498), structural termination, `own`/`ghost` usage (QTT, §4), operators (#528), effect forms (§8) typed. **Not yet:** predicates are type-checked as `Bool` and recorded, but proven only in M3; `decreasing` measures are recorded and checked in M5; proof blocks and `check` evaluation come with M3 and M2; linearity of resources inferred from their *type* (not just `own` binders) comes with M2. | `Vec`, `List`, `Nat` programs type-check; all `examples/` type-check; golden contract tests in `tests/types/`, including rejected programs |
| M2 | Erasure and interpreter (§13), standard library builtins, capabilities and `main` (§8.2–8.4: `Term`, `Fs`, exit codes), `checkers run`, `check` evaluation (#532), resource linearity by type (#533), single-threaded behaviour scheduler (#534). **Not yet:** `Env`, `Proc`, `Net`, `Clock` operations. | `examples/wc.ck` and `examples/copy.ck` run; golden run tests in `tests/run/` |
| M3 | Obligations with facts in scope (§7.1), Z3 pipeline (§7.2, #542), refinement aliases, pre/postconditions, constructor invariants, lemmas and proofs (#547), `Bag` and `perm` (#553), trust ledger, `checkers trust` (both removed since, #423) | verified insertion sort (`examples/sort.ck`); `examples/wc.ck` verifies |
| M4 | Module files (#548), sealing in conversion and in the prover (#537), exported lemmas, multi-module checking, transitive trust ledger (removed since, #423) | `examples/resort.ck` uses `sort` from `examples/sort.ck` through its exported lemma only |
| M5 | Well-founded recursion, lexicographic `decreasing` | verified merge sort; `examples/json.ck` checks (done 11/06/2026: its two `admit`s, `string_render` and `members_render`, and the axioms `decimal.render_starts` and `decimal.scan_json_render` are the trust ledger) |
| M6 | Two-level staging (`comptime`, §8.9, #541, #549, #558, #560, #565) | `examples/format.ck` checks, runs and stages; `checkers stage`; golden tests in `tests/stage/` (done 11/06/2026) |
| M7 | Multi-threaded scheduler for cowns, `when`, `fork`/`join` and `par` (single-threaded since M2, #534); actor library | `examples/log.ck` and `examples/parallel.ck` run; stress tests show no races or deadlocks (done 11/06/2026) |
| M8 | Cranelift backend (§14, #569, #573, #567, #564, #568, #563): closure conversion, word representation, reference counting, tail calls, `checkers build`, lock-free scheduler | every `tests/run/` and `tests/stress/` case gives the same output natively (done); `wc.ck` at least 20× faster than the interpreter (done: 45×); ~~the fork/join tree of §13.7 no slower on 2 threads than on 1~~ replaced by #571: the tree with about 5 µs of work per leaf is faster on 2 threads (done: 1.35×) (done 11/06/2026) |
| ~~M9~~ | ~~Capstone: interactive shell~~ removed (#574): the shell is not part of this repository | — |
| M10 | Refined function types (#543, §7.5, #576, #575, #580, #579, #578, #583): refinements written inside types, predicates in function types, refinements compared by implication, preconditions checked and postconditions known at calls of function-typed values, partial applications everywhere (lifts #550, retires E0453) | `list.map (at_least 5) xs` checks when `xs~List (n~Int, n >= 5)`; every case in `tests/types/refined_fn_types.ck` gives the output marked there (done 11/06/2026) |
| M11 | The build tool and the formatter (#582, #584, #585, #588, #586, #587, #592, #589, §15.1–15.4): `ckc` (the renamed compiler); the M11 standard library additions; `checkers` written in Checkers, passing compiler commands to `ckc`; `checkers fmt [--check] [PATH]...` and `checkers fmt -`; the golden tests build `checkers` with `ckc` once and use it | `checkers fmt --check` passes on every `.ck` file in the repository (after one reformatting commit, if needed, whose diff Ian reviews); for each of them, formatting is a fixed point and `ckc parse` gives the same output before and after; every case in `tests/fmt/` gives its `.out`; `checkers check`, `run` and `build` behave as `ckc`'s (done 11/10/2026; `tests/parse/` and `tests/check/` keep their unformatted inputs, §15.4) |
| M12 | Faster checking (#591, #602, #612): measurements (11/10/2026, release build, 2 cores): `ckc check examples/json.ck` takes 15 s, of which elaboration 27 ms, `check`s 61 ms, proving 15.2 s; two of its 364 queries (the `have` steps at lines 354 and 393 of the round-trip proof) take 4–10 s each, against a 10 s timeout, so the result depends on load (the vendored Z3 sometimes gives up); the other 362 take 1.3 s together. `tools/checkers.ck`: 0.28 s to check, 0.56 s to build. Work: the proof cache (#591); `rlimit` (#602); the two slow queries made fast, by giving Z3 less to search (only the facts the goal needs) or by splitting the proof steps | `ckc check examples/json.ck` under 2 s from scratch and under 0.3 s again with nothing changed or after a one-line change to a function the proofs don't use; every obligation in the repository proved with the same answer on every run and machine (vendored and pip Z3 alike) (done 11/10/2026: 1.2 s from scratch, 0.21 s again, 0.22 s after a one-line change to `parse`; the work limit is 6 000 000 for the full query and 1 000 000 for the weaker ones, from measurements over the repository; the same answers with the vendored and pip Z3) |
| M13 | The standard library restructured (#600, #603, #613, §16.1–16.3), kept small: `std.` names and last-component qualifiers (#613); the standard library read from disk as the package `std` (#603), its proofs checked with programs; builtins one Rust file per module; `ckc trust` lists the builtins a program relies on (removed since, #423); `std.json` from `examples/json.ck` (the manifest needs it) | every standard-library module is imported as `std.…` in `examples/`, `tools/`, `stdlib/` and the tests; every builtin is in the §16.3 table; `std.json` checks with its proofs (done 11/10/2026: `CHECKERS_STD`, `../lib/checkers/std` or the source tree's `stdlib/`; builtins in `rt/src/builtins/<module>.rs`; E0223 and E0361 for a broken standard library; `examples/json.ck` now reads JSON on standard input with `std.json`; checking `examples/json.ck` proves the 325 obligations of `std.json` and those of `std.list` too: 1.8 s from scratch, 0.21 s again (release build, 2 cores); output choices in #595) |
| M14 | Packages (#597, #598, #594, #608, §16.4): `checkers.json`, `checkers.lock`, `--package`, `checkers build` / `check` / `run` for a package, `git` and path dependencies, minimal version selection | a package depending on a git package and a path package builds, its `trust` ledger lists both (removed since, #423), and changing a dependency's version in `checkers.json` rebuilds with the new one (done 11/11/2026: `tests/packages.rs` builds a package with a path dependency that has a git dependency, from local repositories; checks its ledger, an upgrade through `checkers.json`, a moved tag, two major versions, an undeclared import and manifest errors; choices in #608) |
| M15 | Streams and processes (#611, §8.4): `File` for every file (open files, pipes, the standard streams); `read_some`, `read_exactly`, `read_rest`, `write_bytes`; `terminal.stdin`/`stdout`/`stderr`; `proc.run`, `proc.spawn` with `Spawned ss`, `proc.wait`; first, the resource check fixed for types that depend on values not known where they are used, and E0401 showing the computed type | every example, tool and test that reads or writes a stream uses the new operations where they fit; golden tests for the resource-check fix and each new operation; `tests/run/` cases for `proc.run` and `proc.spawn` (done 11/11/2026: the resource check now computes field types from known arguments and treats a type that depends on an unknown value as a resource (`tests/types/resource_computed`); a resource used up inside an argument is used once, since arguments are evaluated before the call, while what can be part of the argument's value is still scaled (`tests/types/resources_nested`); E0401 points at the name in a pattern; a variable hiding a module gets a `help:`; `examples/copy.ck` copies bytes exactly in 64 KiB blocks and `examples/wc.ck` streams its input (9.7 MB in 0.54 s, matching the system `wc`); the build tool reads git's output with `proc.run`, so git's own messages no longer reach the terminal; `tests/run/streams`, `streams_misuse`, `processes`) |
| M16 | Blocking operations free the thread (#607, §13.8): a stack per behaviour, a poller, a thread pool for calls that can't be polled | the done-when list of §13.8 (done 11/11/2026, Linux x86-64: `tests/run/waits.ck`, four readers waiting on `cat` children for a writer scheduled after them, finishes on 1, 2, 3 and 8 threads (`tests/parking.rs`); a behaviour reading standard input lets another print on one thread; `tests/stress/` passes; `bench/behaviours.ck` on one thread 63.7 ms minimum, 74.6 ms median over 25 runs, against 59.3 and 67.9 before (+7%, +10%), on two threads within noise; a behaviour recurses a million deep; choices in §13.8) |
| M17 | Reflected definitions sound for every recursion (§7.3's known gap): a definition recursing by `decreasing` is given to Z3 only where its recursion ends, with typing predicates and fuel as Dafny and F\* do | (#604) first, a test in which today's encoding lets Z3 prove something false from such a definition, which then fails with the expected message; every example, tool and `std` module still proves; proving time measured before and after; if no such test can be found, the encoding stays and §7.3 records what was tried (done 11/11/2026: no false proof found; the gap shown with a quantified axiom, and a hang found and removed; guarded definitions and checked specifications; `tests/types/reflect_domain`, `spec_preconditions`; proving time 8.7 s → 7.6 s) |
| M18 | No `admit`s in what ships, and release builds that refuse them (§7.4): `std.json`'s two `admit`s (`string_render`, `members_render`) proven; `ckc build --release` (and `checkers build --release`) rejects a program that relies on an `admit` anywhere in what it loads, naming each (axioms stay allowed, #552); for now that is all `--release` does (#604) | `ckc trust examples/json.ck` lists no `admit` (`ckc trust` removed since, #423); a golden test of `--release` rejecting a program with an `admit`; every example builds with `--release` (done 11/11/2026: both lemmas proven, from six axioms about characters and strings and `chars`; `tests/tool/commands` builds `tests/tool/admitted.ck` with `--release` and gets E0455; every example with a `main` builds with `--release`; proving the examples, tools and standard library without the cache 7.1 s → 13.1 s, because the three programs that load `std.json` each re-prove its new lemmas, #594) |
| M19 | `checkers lsp` (#601, §15.5): diagnostics on every change (types first, then proofs), hover, go to definition, semantic highlighting, formatting, document symbols | the scripted sessions in `tests/lsp/` (requests in, expected responses out) pass; type errors reach the client in under 100 ms on `tools/checkers.ck` (measured); Ian confirms it works in Emacs with Eglot (done 11/15/2026: Ian confirmed it works in Eglot) |
| M20 | Checking past errors and `Nat` as a refinement of `Int` (#609, #599), `main` on a fiber (#610) | `Int` and `Nat` mix and convert as #609 says, with golden tests; proving time measured before and after; a file with a syntax error and a type error still gets the other declarations' type errors, proofs and `check`s (golden tests in `tests/types/`, `tests/json/`, `tests/lsp/`); a program reading standard input in a loop in `main` runs its behaviours on one thread (`tests/run/`) (done 11/11/2026: `tests/types/nat_int`; checking every example, the tool and `std` with no cache about 31 s before and after, the tool's 347 obligations unchanged; `tests/types/past_errors`, `tests/json/past_errors`, `tests/lsp/past_errors`; `tests/run/main_waits`) |
| M21 | Arrays (#624, §9.5): `Array a` in the prelude, `Bytes` as `Array U8`, `std.array`, packed layouts for every fixed width, layout arguments for generic code, the prover's `(Seq S)` | every existing test, example and tool gives the same output with `Bytes = Array U8`; `tests/run/` cases for each packed width (signed, unsigned, `U64` beyond 63 bits), for generic code creating arrays of `U8` (packed, printed as `b"…"`), for `set` in place and copied, and for an `Array U8` used as an `Array U32`; `tests/types/` for indexing and `==` on arrays; proofs about `std.array`'s postconditions; `examples/wc.ck` as fast as before | done (11/13/2026): `tests/run/arrays` (every width at its edges, `U64` and `I64` past 63 bits, `Bool`, `Char`, generic `map` to `U8` packed and printed as bytes, `set` on a shared array copying and on an unshared one in place, an `Array U8` used as an `Array U32` widened by `set`), `tests/types/arrays` (an `Int` element isn't a `U8`, with the counterexample `array.from_list [256]`; `==` on an array of functions, E0263; out of bounds), `std.array`'s own `check`s, layout unit tests in `rt/src/array.rs`. Indexing an `Array U8` stays inline, checking the object's kind as all indexing does (an `Array U8` may be stored as words, §14 *Arrays*); `len` of a string, bytes or array is now inline too, so `examples/wc.ck` is about 3% faster than before |
| M22 | Function values in proofs (#630): function types as uninterpreted sorts with `apply`, defining equations for named functions, partial applications and lambdas | `std.string.concat_map_chars` proved instead of `__builtin`; a lemma about `list.map f` for any `f` proved; a call of an unknown function value's postcondition used in a proof (#580); `tests/types/` cases for each; proving time measured before and after (done 11/13/2026: `tests/types/fn_values` (a lemma about `map f` for any `f`, used at a parameter; `map` of a lambda using a local; a partial application of a parameter; an unknown function's postcondition through `map`; a function in a record; one that can't be proved); `concat_map_chars` proved from the axiom `concat_join` (#630 e); `tests/types/prove`'s example outside the fragment is now a function of a type; checking the examples and tools without the cache 17.3 s before and after) |
| M23 | Classes and sorting (#615, #632, #625): `class`, `instance`, class clauses in signatures, class lemmas as obligations, coherence (orphan rule, no overlap), records of functions at run time; named `forall` hypotheses; `Ord` in the prelude; generic `Bag a` and `perm`; `sort`, `sort_as`, `sort_by` for `List` and `Array` | `list.sort` and `array.sort` proved sorted and permutations for any `Ord a`, and used at `Int` and `String`; `sort_by (\x y -> x >= y)` checks with nothing more written; an instance missing a lemma, a false instance lemma, an orphan and an overlapping instance each give a precise error (`tests/types/`); `examples/sort.ck` uses the generic sort (done 11/13/2026: `std.sort`'s `sort`, `sort_as`, `sort_by` and `std.array`'s proved, #625 g–i; `tests/run/sorting` sorts numbers, strings, booleans and a record with its own instance, by key and by comparison, lists and arrays; `tests/types/classes`, `class_errors`, `class_lemma_fails`, `forall`; `examples/sort.ck` sorts any `Ord a`; the tour's "Classes and sorting"; a program loading only the prelude proves its 44 obligations in about 0.2 s, `std.sort` in about 1.5 s) |
| M24 | Operators as class methods (#615 c, k): `+ - *`, negation and comparisons for types other than known numbers; algebraic classes with lemmas (`Semigroup`, `Monoid`) | a user type with `+` and `<=` through instances, its lemmas used in a proof; every existing test gives the same output (numbers unchanged); proving time unchanged (done 11/13/2026: the prelude's `Add`, `Sub`, `Mul`, `Neg`, `Monoid` and their `Int` instances, §9.8; `Semigroup` isn't separate: `Monoid`'s `assoc` is it; `tests/types/operators` (a vector type with `+`, `-`, negation and `Monoid`, a generic sum and a lemma using `add_zero`, comparisons of strings, lists and a record); every other test's output unchanged but the prelude's count in `checkers trust` (44 → 47 proofs, about 0.25 s)) |
| M25 | Classes over higher kinds (#615 c): parameters like `f~(Type -> Type)`, first-order unification of `f a`, variance; `Functor` with its identity and composition lemmas | `Functor` instances for `List`, `Option` and `Array`, their lemmas proved; a function generic over any `Functor` checks and runs (done 11/13/2026: §9.8, #615 (s)–(y); `tests/types/functor` (a program's own instances, for `Box` and for `Pair k`, one whose lemma fails, lemmas proved at any `Functor` and not without `have`, E0286, a type mismatch at `f a`, E0354 through a type constructor parameter), `tests/run/functor` (`doubled` at `List`, `Option`, `Array` and a record of the program's own); the prelude's count in `checkers trust` 47 → 53 proofs, its time unchanged (about 0.25 s), `std.list` 0.1 s more for `map_id` and `map_comp`; variance is the positivity rule (v), not marks on a type constructor's parameters) |
| M26 | Completion (#626): the cursor token, the parser's record of the place, the checker's of the scope; recovery in a body, after a trailing `.`, and of an unclosed bracket (#626 e); `ckc complete`; `completionProvider` with `.` as trigger character | the cases in `tests/complete/` give their lists; a completion request answers within 100 ms on `tools/checkers.ck`; the recovery cases keep the rest of the file checked (done 11/14/2026: `tests/complete/` (statements, arguments, members, types, conditions, declarations, proofs, patterns, imports), `tests/lsp/complete`, `tests/types/recovery`; measured: a completion request on `tools/checkers.ck` 60 ms (only the body the cursor is in is checked, and other modules' signatures; its types phase took 224 ms on the same 2-core machine, so #601 j's 100 ms no longer held for diagnostics there; after the profiling of 11/14/2026 (a refinement check that copied the context for every expression, arguments evaluated at every call for preconditions and measures most functions don't have, the context copied by every evaluation, and mimalloc for glibc's allocator, a third of the instructions) 125 ms, the whole check with Z3's answers cached 770 → 499 ms; of what is left, elaborating the standard library is about 45 ms, its lemmas' proofs about 20 of them)) |
| M27 | Literate documentation (#642, #640): `std.markdown` (CommonMark 0.31.2, ported from commonmark.js), `std.html`, the Unicode tables in `std.char` and `std.string`; links to symbols and compiled, run code blocks in doc comments, packages' `README.md`s and the site; their warnings (W030–W034) from `checkers doc`, `checkers site` and, for doc comments, `ckc check`; the language server in doc comments' code blocks | all 652 CommonMark examples pass; `std`'s documentation and the site build with no warnings; the site's and README's code checked through it (done 11/15/2026: `tests/run/commonmark`, 652 of 652; `tests/doc/literate`, `tests/types/doc_links`, `tests/json/doc_blocks`, `tests/complete/doc`; the golden tests build the site, the README and `std`'s documentation and require no warnings, #642 h–k) |


**Later** (noted, not scheduled):

- Regular expressions in `std`, working well at compile time too (staging, §8.9): a pattern known at compile time compiled then, as `fmt`'s format string is (Ian, 11/15/2026).
- User-defined resources (#643 a–c): a type declared as one (`resource record`, `resource enum`) follows #533's rules (used exactly once, never dropped by `_`, passed to generic code only as `own`) though it holds no runtime resource: a transaction to commit or roll back, a lock guard, a protocol's state that must reach its end (Ian, 11/15/2026).
- Borrowing a resource (#643 d, e, deferred: wants regions or lifetimes, not only borrows for one call): an operation that uses a resource without taking it (reading a `File`, a `TempDir`'s path), so the caller keeps it and the take-and-give-back pattern (`let (result, resource) = …`, #516) is unnecessary; only closing consumes it (Ian, 11/15/2026).
- Standard output and error as open files the program owns (Ian, 11/16/2026), not reached through `Term`: a program could close them (#643 k). Then writing to one from many behaviours, and to any file the program opened, by a copyable writer that only appends while the `File` stays with its owner. `std.terminal.stdin`/`stdout`/`stderr` give the stream's own `File`, not a handle of their own whose `close` leaves the stream open (§8.4, #611): closing it closes the stream, which is the point (Ian, 11/17/2026).
- ~~Remove `std.terminal.describe`: it only calls `files.describe` (Ian, 11/17/2026).~~ Done (11/17/2026): `examples/json.ck` and `wc.ck` call `files.describe`.
- ~~The site's header: a star counter for the repository at the top right, in place of the "Source" link (Ian, 11/17/2026).~~ Done (11/17/2026): a "★ Star" button at the right of the top bar links the repository; a script fills in the count from GitHub's API (`stargazers_count`, unauthenticated, kept an hour in `localStorage` since the API allows 60 requests an hour), and without it the button shows "Star" alone. On a docs page the version menu sits beside it.
- ~~Revisit `<-` and `let` (§8.4, #516): if one form can do what both do, keep `let` only (Ian, 11/17/2026).~~ Done (11/17/2026, #658): `let` only; `fork` and `join` are functions taking one-shot closures.
- Revisit `when` as a function of `std.cown` taking a one-shot closure, as `fork` and `join` became (#658 d) (Ian, 11/17/2026).
- ~~`let` with a refutable pattern wherever a one-branch `match` would do: `let x :: _ = l` where the facts in scope rule out the other cases (`l~List a, len l > 0`), proved as a `match`'s exhaustiveness is (#633) (Ian, 11/17/2026).~~ Already so: a `let`'s (and a lambda parameter's) pattern is a one-arm `match` (#633 e); found writing the Reference, with E0240 now naming the pattern (#656 i). Test: `tests/types/let_refutable`.

---

## 11. References

- Atkey, *Syntax and Semantics of Quantitative Type Theory*, LICS 2018. https://strathprints.strath.ac.uk/64031
- Brady, *Idris 2: Quantitative Type Theory in Practice*, ECOOP 2021. https://arxiv.org/abs/2104.00480
- Kovács, *Staged Compilation with Two-Level Type Theory*, ICFP 2022. https://arxiv.org/abs/2209.09729
- Kovács, *elaboration-zoo*. https://github.com/AndrasKovacs/elaboration-zoo
- de Moura & Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE 2021. https://lean-lang.org/papers/lean4.pdf
- F*. https://fstar-lang.org/
- Vazou et al., *Refinement Types for Haskell*, ICFP 2014. https://goto.ucsd.edu/~rjhala/papers/refinement_types_for_haskell.html
- Rossberg, Russo & Dreyer, *F-ing Modules*, JFP 2014. https://people.mpi-sws.org/~rossberg/publications.html
- *Controlling Unfolding in Type Theory*. https://arxiv.org/pdf/2210.05420v2
- Agda opaque definitions. https://agda.readthedocs.io/en/stable/language/opaque-definitions.html
- Pony papers. https://www.ponylang.io/learn/papers/
- Neykova & Yoshida, *Multiparty Session Actors*, LMCS 2017. https://lmcs.episciences.org/3227
- Iris. https://iris-project.org/
- Cheeseman et al., *When Concurrency Matters: Behaviour-Oriented Concurrency*, OOPSLA 2023. https://2023.splashcon.org/details/splash-2023-oopsla/86/When-Concurrency-Matters-Behaviour-Oriented-Concurrency
- Borretti, *How Capabilities Work in Austral*. https://borretti.me/article/how-capabilities-work-austral
- Pulse (F\*), concurrent separation logic. https://fstar-lang.org/tutorial/book/pulse/pulse.html
- Vazou et al., *Refinement Reflection: Complete Verification with SMT*, POPL 2018. https://arxiv.org/abs/1711.03842
- RFC 8259, *The JavaScript Object Notation (JSON) Data Interchange Format*. https://www.rfc-editor.org/rfc/rfc8259

---

## 12. Development workflow (#523)

- `tests/` holds golden tests: each `NAME.ck` has a `NAME.out` with the exact expected compiler output (diagnostics or program output). `cargo test` runs them all. Tests of the compiler use `ckc` directly, never `checkers`: the cases in `tests/parse/`, `tests/check/`, `tests/types/` and `tests/stage/` call `ckc`'s own code in the test process, and the others start this build's `ckc` binary.
  - `tests/parse/`: syntax tree (as `ckc parse` prints it) plus parse and lint diagnostics.
  - `tests/check/`: parse and lint diagnostics only.
  - `tests/types/`: the full report, including type checking and proofs (as `ckc check` gives it). These are the checker's contract: one file per rule area (mismatches, exhaustiveness, termination, usage, positivity, effects, modules, resources, `own`, proofs), with an accepted-programs file that must stay clean.
  - `tests/stage/`: the staged code `ckc stage` prints, or the report if checking fails (§8.9).
  - `tests/run/`: `ckc run --threads 1` (§13.6); `tests/stress/`: `ckc run --threads 8`, then one executable from `ckc build` (§13.5).
  - `tests/json/`: `ckc check --json`; `tests/complete/`: `ckc complete` (§15.5).
  - Tests of the tools written in Checkers use `checkers`, built from `tools/checkers.ck` with `ckc build`: `tests/fmt/` (`checkers fmt -`, §15.4), `tests/tool/` (`checkers` commands; a line starting `ckc ` runs this build's `ckc`), `tests/doc/` (`checkers doc` and `checkers site`, after `ckc doc` on each file, §15.6) and `tests/lsp/` (`checkers lsp`, §15.5).
  - The prover tests need Z3 (#542).
- A report from Ian is "found X, expected Y" with a `.ck` snippet. It is added as a failing golden test first, then fixed. If Y changes the language, this spec is updated before the code.
- **Past errors (#599).** Every declaration the parser recovers is type-checked; a function whose body fails to parse keeps its header, so its uses see its signature. A declaration has errors if one of its diagnostics is an error. Set aside, and not reported: the obligations inside a declaration with errors, the obligations and `check`s that mention one (or a definition or type using one, transitively), and the `check`s written with errors. A `check` also runs only proved code: its own obligations and those of every function and constant it reaches hold, their termination too (a measure, written or guessed, §5.3), and none of them is `partial` (E0302). One reaching an obligation that isn't proved is set aside, and the proofs report the obligation. Everything else is proven and run. A program with errors is still never run or built.
- **Errors that follow from an error.** An expression that fails to check (an unknown name, a module name used as a value) has an error's type, which matches any type and decides none. What the checker would learn from it stays unknown because of that error, and nothing that depends on such an unknown, or on a type with the error in it, is reported. So `walk nothing`, with `walk` taking `Seq s` and `nothing` undefined, is only E0204 at `nothing`; a mismatch, or a missing dictionary, involving an unknown already in a reported mismatch or missing dictionary isn't reported either, whatever the instance search found: in `fn nested x -> r : Wrap m, x~a, r~Bool` (`class Wrap m` with `fn wrap x -> r : x~a, r~m a`), `wrap (wrap x)` is one mismatch, the outer call's `?m ?a` against `Bool`, and no error about the inner call's `Wrap`, whose type constructor is left as whatever the outer `?a` turns out to be.
- **Positions (#708).** Every diagnostic points at the source it is about. Core terms keep the span of each call and field read they came from, so checks that run after type checking (usage, §2 and §8.4; staging, §8.9) report a call at the call: passing the result of a function whose result is declared `own` to a parameter that isn't (E0401), returning it from a function whose result isn't (E0401), putting a resource in a cown (E0405), and a compile-time evaluation that fails (E0273, at the innermost call of the function's own body that failed). A position never changes what a program means: terms equal but for their positions are the same term to unification, the prover and the caches of §7 and §8.9, so moving code reuses every answer and known value kept.
- **Types in messages (#1059, #1072).** A diagnostic shows a type as the program wrote it, wherever the type checker has it as written: an alias by its name and arguments, at any depth (`Nat`, not `Int`; `Bytes`, not `Array U8`; `Pairs Int`, not `List (Int, Int)`), whether it is the type expected, the type found, or a value's type in a pattern, an operator or a `do` block. A type a function computes is shown as what it computes to (`BadPlaceholder`, not the call that gives it), and as an alias's name where it computes to one; a type the type checker had to unfold to compare is shown as written where it was named. Where a `String` is given and `Bytes` is wanted (E0201), a `help:` says how to get its bytes: a string literal is written as bytes (`` write it as bytes: `b"a.txt"` ``), as a string literal never checks as `Bytes`; any other string is given by `string.bytes` (`` `string.bytes s` gives its bytes ``, followed by `` , with `import std.string` `` where the module doesn't import it).
- `UPDATE_GOLDEN=1 cargo test` rewrites `.out` files; every rewritten file is reviewed in the diff before committing.

---

## 13. Execution (M2; native since M8)

`checkers run FILE.ck [ARG…]` (#535) runs a program. Since #555 all evaluation is native code (§14): running programs, `check` declarations during `checkers check` (#532), and compile-time evaluation in staging (§8.9). Until then an interpreter (M2–M8) did it; this section describes the semantics, which native code keeps.

### 13.1 Erasure

Before running, the checked program is staged (§8.9): calls of compile-time functions are expanded, and what they compute at compile time is replaced by its value. Then it is erased: types, type arguments, implicit arguments, `ghost` parameters and fields, refinement predicates, `ensures` clauses and proofs disappear. What remains is an untyped functional program over numbers, strings, bytes, constructors, tuples, closures and capabilities.

### 13.2 Evaluation (#536)

- Strict and call-by-value. A call evaluates its arguments left to right, then the body.
- A block runs its lines in order. Effects happen only when the runtime runs an action (§8.1); a `do` block at `Io` runs its lines' actions in order.
- `and`, `or`, `implies` and `if` evaluate only the operands they need.
- `Nat` and `Int` are arbitrary-precision (#500). `/` and `%` are Euclidean (the remainder is never negative), matching the prover's integers.
- A tail call does not grow the stack, so a loop written as tail recursion (`count_from` in `wc.ck`) runs in constant stack space.
- `==` compares values structurally. Comparing functions, actions, capabilities, cowns, futures, files or process handles, or values containing them, however deep, is a type error (#614). A type can contain infinitely many types (`Nest a` with a field of type `Nest (Option a)`); it compares when none of them contains one. Where those types are computed from the type's arguments (`Count n` with a field of type `pick n` and one of type `Count (n + 1)`), whether one contains a function can't be known, and comparing is a type error too (#681). So is comparing a type computed from a value: a parameter's type computed from another parameter (`x~pick b`, with `pick b` either `Nat -> Nat` or `Nat`), a field's type computed from an earlier field (`v~pick b`, or `v~t` after `t~ghost Type`), or a type holding either; a field's type whose type constructor is known (`v~Counted n`) compares as that type does. A type a function's callers decide compares as a type parameter does, by each use (#614 b): a type parameter, one applied (`f Int`, with `f~(Type -> Type)`), a class's type at one (`C.Name a`). An instance's function compares its instance's type variables as a generic function compares its type parameters: each use of the instance (a call of its function, or its dictionary passed to a class clause) must give types that compare, and generic code passing its own type parameter on inherits the requirement. Comparing a value with a ghost field, or containing one, however deep (through a type parameter too, as for functions), is a type error as well (#818): the prover's `==` compares every field, and a ghost field isn't kept when the program runs (§13.1), so the run couldn't compare it. A ghost field is a field of multiplicity 0, written `ghost` or auto-bound (`m` in `xs~Vec a m`), whose value isn't a type: a field of type `Type` (or `Type -> Type`) doesn't count, since the prover keeps none either. `==` in ghost code (types, `ensures`, proofs) compares ghost fields.
- A `Bag` (`std.bag`) counts its values by `==`, as the prover's does (§7.3): `bag.count x b` is how many of `b`'s values equal `x`, however each is stored (an `Array U8` used as an `Array Nat` is bytes, and equals the array of words with the same elements). `bag.of`, `bag.count` and `bag.sum` compare values of their element type, so it must compare: as for a function whose body compares values of its type parameter, giving them a type that doesn't is E0264 (#828). A bag is shown with its values in order, each as many times as it is there: numbers by value, constructors in the order their type declares them and then by their fields, tuples by their components, arrays, strings and bytes element by element (one that begins the other first), bags value by value.
- `len` of a `String` is its length in bytes (UTF-8, #512).

### 13.3 Runtime checks

Every obligation is proved before a program runs (§7.4), so in a program that checks without errors no guarded operation can fail, and native code compiles none of these checks: a guarded operation whose obligation is proved is the operation alone. The checks are compiled only where an obligation may rest on an `admit`, a fact the program assumes without a proof (§7.4), and in compile-time evaluation (`check`s and staging, §14), which runs before or regardless of proofs and reports a failed check as E0261 or E0273. "May rest on an `admit`" is decided for the whole program: a program that relies on an `admit`, anywhere in what it loads (which `--release` refuses), keeps every check below, since an assumed fact can reach any obligation's proof through a precondition or a postcondition; telling which obligations rest on it would need each proof's dependencies. Such a program's native code doesn't use the bounds signatures give either (§14). The checks, where they are compiled, stop the program if one fails:

| Operation | Checked condition |
|---|---|
| `a - b` on `Nat` | `a >= b` |
| `a / b`, `a % b` | `b != 0` |
| `src[i]` | `i < len src` |
| `main` returns `Failure n` | `1 <= n <= 255` |
| `when` naming two or more cowns (§8.5) | they are distinct: ``runtime error in `f`: `when` names the same cown twice`` |
| a `match` reaching a case its arms leave out (one the prover ruled out) | always fails: ``no arm of a `match` matches this value`` |

A failure prints a runtime error that names the failing operation and the function it occurred in, and exits with code 70. It never names another package's private function (§6 rule 9). Where the checks aren't compiled, the runtime's own code for an operation (on a number too large for a word, on an array, reading `main`'s exit code) still tests what it must to stay memory-safe; in a program with every obligation proved that test never fails. Other refinements (a computed `U8` staying below 256, a postcondition) are not checked at run time; the prover proves them.

**Out of memory (#667).** Nothing is proved about memory, so a verified program can still run out of it. An allocation that cannot be made, whatever the size (more than the machine has, more than one allocation can be, or an array of a number of elements no machine word holds), ends the program with `checkers runtime: out of memory` and exit code 70. Nothing is written outside what was allocated. Where the operating system grants memory it does not have (Linux's overcommit), it may instead stop the program itself when that memory is used.

**Counts no machine word holds (#661).** A count or position given to an operation that doesn't allocate it, and that no precondition bounds, never fails for being large: the operation does what it would with the largest count a machine word holds, which is more than any file or byte string has. `files.read_exactly n f` with such an `n` reads to the end of the file, `files.read_some n f` what is ready, and `bytes.matches_at src i word` with such an `i` is `false`.

**Stack overflow.** Nothing is proved about stack depth either, so a verified program can recurse deeper than its stack (256 MiB, §13.8) holds. A call that goes past the end of the stack ends the program with `checkers runtime: stack overflow` on standard error and exit code 70, whichever stack it runs on: a behaviour's (`main`'s too) or a `par` component's thread. Nothing else is written: output a program has written but not yet flushed is lost, since nothing that takes a lock can run once the stack is gone. Any other memory fault is not reported as an overflow. In a `check` (§14, "Compile-time evaluation"), running out of stack is a runtime error of that `check` (E0261), and in staging of the value being computed (E0273); checking goes on.

**Stack the runtime uses.** Only a program's own calls take stack in proportion to its values. What the runtime does to a value itself takes stack independent of the value's size and shape: comparing it with `==`, showing it with `debug`'s derived form (a type's own `debug` is a call of the program's), and freeing it when its last reference goes. A list of ten million elements is compared, shown and freed as one of ten is, as building it takes constant stack (§14, "Recursion made tail recursion"); so is a value nested ten million deep through any field, not only the last (a `Snoc` list, a tree built leaning left). What is left to visit is kept on the heap, in proportion to the value's depth.

### 13.4 `main` and the root capability

`main` receives the command-line arguments after the file name, as `List Bytes`: each argument's bytes as the operating system gives them, however the program is run (`ckc run`, `checkers run`, or the executable `ckc build` writes). The runtime doesn't assume they are UTF-8 and never changes them; a program that wants text decodes them itself, `string.from_utf8 b` giving `Some` the argument `b` as a `String`, or `None` when it isn't UTF-8, for the program to report. It also receives the root `System` (§8.2), and gives the action the runtime runs; what it gives is the exit code. `term` reads standard input and writes standard output and error; `fs` is the process's file system with relative paths resolved against the current directory, and `files.within dir fs` confines it to `dir` (absolute paths and `..` are then refused). A symbolic link that stays inside `dir`, relative or absolute, may be followed; any path whose resolution leaves `dir` is refused, whether through `..`, a link or a link to a link, and for every operation (reading, writing, opening, creating, listing, creating directories), and for `dir` itself under a `within` of a confined `Fs`. The check is the resolution itself, with nothing checked before a file is opened that could change before it is: each path is resolved beneath `dir`, held open, one component at a time, no link followed but by the runtime. An absolute link's target is walked from `/` the same way, opening nothing but directories on the way, and is followed only if it reaches `dir` itself (the same directory, whatever the path) and then stays beneath it. `within` touches nothing and holds nothing: its `Fs` names `dir` as a path in `fs`, and each operation through it resolves `dir` again, beneath `fs` as just described, then its own path beneath that, holding each directory open only while the operation runs. So a confined `Fs` reaches whatever directory is at `dir` when each operation runs, and which one never depends on when pure code is evaluated. Confining to a path that isn't there, or isn't a directory, is not an error: an operation through it fails, as any operation can, with the reason `dir` can't be reached (it isn't there, isn't a directory, or leads out of `fs`). `clock` reads the monotonic clock and sleeps (`std.time`, §8.2). Operations on `net` are not implemented yet.

**What the operating system gives and takes is bytes.** Every standard-library function that passes a name, a path or a value to the operating system takes it as `Bytes`, and every one that gets one from it gives `Bytes`, as the operating system has them: `main`'s arguments; a path in `std.files` (`read`, `write`, `open`, `create`, `create_dirs`, `list`, `within`) and the name of each `Entry` that `files.list` gives; an environment variable's name and value, and the executable's path (`env.get`, `env.executable`); a program and its arguments (`proc.exec`, `proc.run`, `proc.spawn`). The runtime never decodes them, never replaces a byte, and never gives `None` or an error in place of a value it has, so a name `files.list` gives names its file, and an argument a program was given can be passed on as it is. A program that wants text decodes with `string.from_utf8`, and writes a `String` where bytes are wanted with `string.bytes`; a literal path is written `b"…"`. Text the program writes (`terminal.print_line`, `files.write_line`) stays `String`: it is the program's own, and its bytes are written as they are. A name the operating system can't hold (with a zero byte; an environment variable's name that is empty or has `=`) is an error from the call that passes it (`files.read b"a\x00"` gives `Err`), or not set (`env.get`).

`IoError` values describe the operating-system error, as in `No such file or directory`. `terminal.read_line term` and `files.read_line` return a line's bytes as they are, without its `\n`; nothing is decoded.

No error of reading a `File`, or of finishing one open for writing, is lost. `files.read_line f`'s action gives `(Ok (Some line), f)` for a line, `(Ok None, f)` only at the end, and `(Err e, f)` when reading fails, the file given back each time for the program to close. `terminal.read_line term` reads standard input the same way, giving `Ok (Some line)`, `Ok None` only at the end, and `Err e` when reading fails; `Term` is an authority, not a resource (§8.1), so nothing is given back. `files.close f` consumes the file, and its action gives `Result IoError Unit`. For a file or pipe open for writing it writes out what is buffered, then closes the descriptor, and gives the first error of the two: an error the operating system reports only when a file is closed (as a network file system may) is reported too. Closing standard output's `File` closes the handle, not the stream: it writes out the stream's buffer and gives that error. Closing a file open for reading, standard input or standard error gives `Ok ()`.

### 13.5 Behaviours (#534; M7: #561, #566, #559, #562, #572)

Running `when`, `fork` and `join`'s actions schedules behaviours on a single FIFO queue that runs after `main`'s action has run. The process exits when the queue is empty. `main`'s action runs as a behaviour too (#610): its waits park it like any behaviour's.

**M7.** Behaviours run on a pool of worker threads:

- **Scheduling (#561).** Verona's algorithm (Cheeseman et al. 2023, §4): scheduling a behaviour appends it, in one atomic step, to the queue of every cown it names (a `fork` names a fresh future; a `join` names the futures it waits for). It runs when it is first in all of its queues, and on finishing it leaves them, which may make the next behaviours runnable. This gives causal order and freedom from deadlock by construction: nothing waits while holding a cown. Behaviours start as soon as they are runnable, while `main` is still running. The process exits when `main` has returned and no behaviour is queued or running.
- **Threads (#566).** `checkers run --threads N` (default: the number of cores) runs behaviours on N threads: N − 1 workers from the start, and the main thread too once `main` returns. `--threads 1` is the M2 scheduler exactly: one FIFO queue after `main` returns, so output is deterministic. An executable written by `checkers build` takes its thread count from the environment variable `CHECKERS_THREADS` (default: the number of cores). Golden run tests use `--threads 1`; stress tests (`tests/stress/`) run each program 10 times on 8 threads in fresh processes: once through `ckc run --threads 8`, then from one executable built with `ckc build` (with `CHECKERS_THREADS=8`). They compare output lines sorted (#559 allows any order between behaviours that share no cown), and fail if any two runs differ.
- **Output (#559).** Each `terminal` call is atomic: lines from behaviours that share no cown may come in any order, but never interleave within a call.
- **`par` (#562).** The components of `par (e1, …, en)` run on threads of their own, at most N − 1 at a time across the program; when none is free, the remaining components run on the current thread. The result is the same tuple either way.
- **Actors (#572).** `stdlib/actor.ck`: an `Actor s` is a cown holding state `s`, made by the action `actor.new init sched`; `actor.send a f sched` (with `f~(s -> s)`) is the action `when x = a using sched: pure (f x)`, so messages to one actor are handled one at a time, in the order sent. State invariants are refinement types on `s`, as for any cown (§8.5).

Cown invariants (§8.5) need no runtime support: inside `when l = log`, `l` has the cown's content type, so a refinement such as `len l <= 100` is a fact the prover uses (`examples/log.ck`).

### 13.6 Run tests

A run test is `tests/run/NAME.args`: its first line is the program to run (relative to `tests/run/`, so `../../examples/wc.ck` runs an example), and each further line is one argument. `cargo test` runs it with this build's `ckc` binary (`ckc run --threads 1 PROGRAM ARG...`), the working directory `tests/run/`, standard input from `NAME.in` (empty if absent) and the environment variables `NAME.env` sets (a `VAR=value` on each line; `CHECKERS_RC_CHECK=1` shows how many objects a program keeps), and compares standard output, standard error and the exit code with `NAME.out`. Every `.ck` file directly in `tests/run/` is a program some `.args` runs (its first line): a module the programs import goes in a subdirectory (`tests/run/known/`), and `cargo test` fails for a file no case runs, naming it. The same holds for stress tests in `tests/stress/` (§13.5).

### 13.7 Performance

Native code (§14) is about 45× faster than the M2–M8 interpreter it replaced (#555): `wc.ck` counts a 12.7 MB file in 0.73 s, against 32.7 s (release builds, one thread, checking and compiling included); arithmetic-heavy code about 10×. Compiling costs a few milliseconds per program, also for `check` declarations and staging.

On several threads, `fib 30` written with `par` runs about 1.5× faster on 2 cores than on 1. Behaviours pay for coordination between cores, about 1.5 µs each when one thread creates them and another runs them: a fork/join tree of 65 536 behaviours that each add two numbers runs in 0.14 s on 2 threads against 0.05 s on 1 (where the FIFO queue needs no synchronisation). With about 5 µs of work per leaf the same tree is 1.35× faster on 2 threads, and with about 17 µs 1.6× faster.

### 13.8 Blocking operations (M16, #607)

Today a behaviour that waits for input, for a child or for a pipe to drain holds its thread: with `--threads N`, N waiting behaviours stop the program. From M16 a wait parks the behaviour instead, and the thread runs others, as goroutines in Go and fibers in Eio do. Programs don't change.

- **Platforms (#604, #619).** Linux on x86-64 and macOS on ARM64.
- **Stacks.** Each behaviour runs on a stack of its own, so it can be suspended in the middle of a call. Stacks come from a pool and are reserved, not committed: address space for the deep recursion #564 allows (256 MiB), memory only for the pages a behaviour touches, a protected guard region (64 KiB) below. Touching it is a stack overflow (§13.3): a handler for the fault, on a signal stack of each thread's own, tells it from any other fault by its address, writes the message and exits; any other fault goes on as it would have. Switching stacks saves and restores the callee-saved registers, a few nanoseconds; M16 measures it against the 1.5 µs a behaviour already costs (§13.7).
- **Waiting.** Pipes, terminals and (later) sockets are non-blocking; a read or write that would block registers the descriptor with a poller (`epoll` on Linux, `kqueue` on macOS, #619) and parks the behaviour, and a poller wakes it when the descriptor is ready. Reading a regular file and `waitpid` can't be polled; they run on a separate pool of threads while the behaviour is parked (Go's hand-off; `io_uring` may replace this on Linux later). `clock.sleep` is a timer in the poller.
- **What stays the same.** A parked behaviour keeps its cowns: behaviours waiting for those cowns still wait, in the order they were scheduled, so causal order and freedom from deadlock hold (§8.5). Terminal calls stay atomic (#559). With `--threads 1` the order in which parked behaviours resume follows the order their input arrives, so golden run tests stay deterministic when only one behaviour reads at a time.
- **Done when** (M16): with `--threads 2`, a program whose behaviours wait on more pipes than it has threads finishes; the language server's reader keeps no thread while it waits; `tests/stress/` passes; the cost of a behaviour that doesn't block stays within 10% of today's.
- **As built**: `rt/src/fiber.rs` (stacks, the switch, `park`, `blocking`, a lock that parks), `rt/src/poll.rs` (`epoll`, non-blocking pipe ends), `rt/src/blocking.rs` (the blocking pool). A finished fiber waits for its next body, and each worker keeps up to 64, so a behaviour that doesn't wait costs one round trip onto a reused stack, 41 ns.

## 14. Native code (M8, #569, #573, #567, #564, #568, #563)

`checkers run` compiles the program to native code in memory and runs it; `checkers build FILE.ck -o PROGRAM` writes an executable. Code is in `src/native/`, the runtime in the `checkers_rt` crate (`rt/`).

**Pipeline (#569).**

```
staged, erased code (src/run/ir.rs)
  │ small functions inlined; `match`es on their results resolved (inline.rs)
  │ closure conversion (lower.rs): every lambda becomes a function taking its closure and arguments
  │ recursion made tail recursion (tailrec.rs); results returned as their parts (unbox.rs)
  │ reference counting (rc.rs): dup, drop and reuse inserted (#567)
  ▼
first-order code ──codegen.rs──▶ Cranelift IR ──┬──▶ in memory (JIT): `checkers run`
                                                └──▶ object file + libcheckers_rt.a ──cc──▶ `checkers build`
```

**Parameters (#674).** The language has no limit on the parameters of a function or the fields of a constructor. A native function takes at most 64 parameters. Closure conversion curries a wider function: the function takes the first 64 parameters and returns a closure that takes the next ones, up to 64 at a time.

**Values (#573).** A value is one 64-bit word: `2n + 1` for an integer `n` that fits in 63 bits; `0` for an erased value; `8k + 2` for constructor `k` without fields; `8k + 4` for unit and the capabilities; otherwise a pointer to a heap object. An object is a header (reference count; kind, field count and constructor or arity) followed by its words. Closures hold a code pointer and their free variables; a partial application holds the function and the arguments so far. Bytes hold their bytes, and a string is stored as its bytes (#170). A number that doesn't fit in a word but fits in 128 bits is an object holding it in two words; larger numbers, decimals, bags, files, cowns and futures are Rust values behind an object, except a larger number that is static data, an object holding its magnitude's 64-bit words with its sign in the header. Literals (numbers past a word too), the closures of definitions, the closure of a lambda that captures nothing (wherever it is written: a function's code allocates nothing for it), and constants whose values are known (§8.9) are static data that is never freed, laid out with no recursion over their depth; equal static values are one object in the program. Every computation whose inputs are known when the program is compiled is done then, and its value is static data too (§8.9 states these guarantees, and what isn't done yet). A constructor or tuple whose fields are static data, definitions' and constructors' functions, or the closures of functions without free variables (a closed lambda, or a lambda whose closure is known when compiling, compiled as a function with the values it captured put in, §8.9) is static data too; so the table of hand-written `Debug` instances (§9.11) is, handed to the runtime as data, with nothing run to build it. Addition, subtraction, multiplication, negation, division, remainder and comparisons of small integers, equality of small integers, indexing bytes and arrays of words, and calls of closures of the right arity are inline. Where those operations, equality too, aren't on small integers or overflow a word, they are on 128 bits in compiled code: in a function the program has for each operation, called where the runtime would be, which tests an operand that isn't a small integer for being a two-word object, does the operation on 128 bits, and gives a small integer if the result fits in a word, else a new two-word object (allocating it is its only call). Only numbers past 128 bits, a result past them, division by zero and equality of other values go on to the runtime. A `/` and a `%` of the same operands in one function divide once: whichever comes first gives the other's result too, when that is a small integer. Every integer that fits in a word is a small integer, never an object (the runtime keeps it so, and so does compiled code). An inline operation on small integers is one instruction that reports overflow, and goes to 128 bits only when it overflows. An operand known to be a small integer is not tested again, and its reference count is not touched: a constant, the operands of an operation on the path where it was inline, `x` where `x == 3` holds (equality with a small integer is equality of words), a remainder by a small integer, a length. A `match` on a comparison branches on it, without building its `Bool`; so does a `match` on a `let` whose value is one of several comparisons or constructors without fields (`a and b and c`, an `if` giving `True` or `False`): each comparison or constructor goes straight to the arm it selects, and an arm reached from one place only is emitted there. Where a comparison holds, or doesn't, its operands have the bounds that gives them (where `i < len xs` holds, `i` is less than a length, so `i + 1` fits in a word); a length is between 0 and the largest small integer, and a byte read from bytes between 0 and 255. These are facts in every program, proved or not. A parameter whose signature bounds it by constants (`x~U8`, or `0 <= x` and `x < 1000` among the preconditions; any value known at compile time is a constant there, §8.9) has those bounds where the function's code is, in a copy of it and in a loop it became; a constant is its own bounds (a named constant whose value is known is compiled as that value, §8.9), and an operation's result has the bounds its operands' give it (the arithmetic of #616). Where the bounds show the operands and the result to be small integers, the operation is its instruction alone, with no test, overflow check or runtime path, so no `drop`s either (`a + b` on `U8`s is one `add`); a division whose divisor's bounds exclude 0 has no zero test, and a `Nat` subtraction whose bounds show `a >= b` no check. It changes no result. The bounds are facts only once every obligation is proved, so they are used only then: not in a `check` or staging, which run before proving, nor in a program that relies on an `admit`, where §13.3's checks stay. **Not yet:** bounds from a function's result type, a field's or a `let`'s type, or, in code inlined from a function, from its parameters' types (the caller's own bounds apply there).

**One-field types (#170).** A type with one constructor whose fields keep exactly one value at run time (ghost and implicit fields of multiplicity 0 don't count; a class's type kept in a dictionary does) is stored as that value, with no object around it: `record Meters` with `m~Int` is an integer, `String` is its bytes, a class's dictionary with one function is that function. Building one, reading its field and matching on it cost nothing. `==` and reference counting are unchanged, since such a value is equal to another exactly when their fields are; so is the prover (§7.3), which still sees a datatype (and, for `String`, its bytes). Every such type is stored so: nothing marks it.

**Arrays (#624).** An array object's header gives its length and how its elements are stored: one word each, or packed at 1, 2, 4 or 8 bytes, signed or not. Reading goes by the header. Code that creates an array from elements lays it out for its element type (a range type's layout is the narrowest that holds it, #616, whether its bounds were written as literals or as other values known at compile time, §8.9): every type argument is passed as its layout's word, in the argument slot it already had (until now `0`), so a generic function knows the layout of each of its type parameters and passes it on. `++`, `set` and slicing keep their arrays' layouts (#624 f). Where an array's type changes, the array doesn't: an `Array U8` used as an `Array U32`, an array of a refinement used as one of a weaker one (§7.5: an `Array Half`, `type Half = n~Nat, n * 2 < 512`, a word per element as `Half` has no constant bounds, used as an `Array U8`), and an array made where its element type is computed from a value not known there (`array.repeat 3 x` at `Array (pick b)`, a word per element) and used where that type is known (`Array (pick True)`, an `Array U8`) keep the layout they were made with, so an array's layout need not be the one its type gives. Everything that reads an array goes by its header: indexing, an `Array U8`'s too, `len`, `==`, `debug` (an `Array U8` shows as `b"…"` however it is stored, §9.11), and the builtins taking `Bytes`, which read the elements of one stored another way (`string.from_utf8` of one gives a string of its bytes). A function that calls itself in tail position (a loop) and passes a parameter on unchanged reads that parameter's header once, on entry, if it takes the length of it or indexes it: whether it is bytes or an array, its length and where its elements are. While a value is referred to, its header doesn't change (§14 *Memory*: what updates an array in place owns it, and the loop still holds it), so each step of the loop takes them from registers rather than memory.

**Slices (#169).** Slicing an array (`array.slice`, `array.take`, `array.drop`, `bytes.slice`, `uncons`'s rest) takes constant time: the slice is an object holding its length, a pointer to its first element and a reference to the array whose storage it shares (an array made any other way holds its elements after its length). A slice of a slice refers to the first array. So does a string's `uncons`, whose rest is a slice of its bytes. The shared array is freed with its last slice, so a short slice keeps a long array alive; `set` updates in place only an array that is not a slice and has no other reference. Reading an element, `len`, `==` and every builtin go through the pointer, so a slice and a copy behave the same; byte indexing stays inline.

**Type descriptors (#170).** A type argument's word is its layout (an integer whose low four bits are the layout's code) or, where values of the type are shown (§9.11), its *descriptor*: an integer tag `(n + 1) · 16 + layout` naming type `n` of the program, for a type without arguments, or a tuple of its arguments' descriptors followed by its tag. Tuple types have a tag of their own. The layout is read from either in the same way, so arrays don't care which they are given. A descriptor of a known type is static data; one built from a type parameter's (`List a` in generic code) is built where it is passed. Only the type parameters of functions that show values of them get descriptors (`debug`; every function that passes its own type parameter to one; an instance whose class's types, kept in its dictionary, are built from its own; each closed over each module's uses of generic functions and dictionaries, as for #614 b); every other type argument stays its layout, so code that shows nothing pays nothing. A class's type is kept in its dictionary as a descriptor. A type constructor parameter applied (`f a`) is described when the program runs, by adding `a`'s descriptor to `f`'s. A value argument of a type that its fields' types are computed from (`ByParam True`) is in its descriptor, marked as a value; it is known when the program is compiled (E0293 otherwise).

The runtime shows a value by its type's descriptor. Its constructors' field types, from the type's parameters, are in the program's descriptor, and so is how each type is shown (a list, an array, a bag, a type stored as its one field). A field whose type is computed from earlier fields or from the type's value arguments has a function computing its descriptor from them, compiled with the program; the runtime calls it when it shows the field. A `Bag` keeps one of each of its values, in the order it is shown in (§13.2), to show it by the element type and to find a value in it by binary search. A failed `check`'s text and staging's reading back of computed values (§8.9) go by the type the compiler knows.

**Memory (#567).** Functions receive their arguments owned and consume them. Each variable a function binds goes to the last part of an expression that uses it; earlier parts borrow it, and a borrowed variable is duplicated only where it is kept (returned, stored, passed on). Primitives and builtins borrow their arguments, but for those that update an argument no one else refers to in place, which own theirs: `std.array.set`, the rest of an array or string in `Seq`'s `uncons`, which moves an unshared slice forward instead of making another, and `++`'s left side where `++` is its last use (see below). A comparison's result, `True` or `False`, is never counted. A definition's function *borrows* a parameter it only reads (with primitives, builtins and `match`) or passes on to a parameter that is borrowed in turn: it doesn't consume it, and its caller keeps the argument alive over the call and drops it after, where the call was its last use. A parameter is owned if the function may return it, store it in a value, capture it in a closure, pass it to a parameter that is owned, give it to `++` on the left, or match on it in an arm that builds a constructor its memory could be reused for, or may do any of these with a part of it (a field, taken by `match` or by name, or a field of that): while a parameter is borrowed its caller still refers to its parts, so an update of one in place would copy it; a call in tail position passing a parameter of a function in its recursive group anything but a parameter it borrows itself makes that parameter owned, so the call stays a jump. So a loop passing a value on unchanged neither duplicates nor drops it at each step. A closure of such a function takes its arguments owned, as every closure does, and drops the borrowed ones after calling it. Where several parts of an expression use an owned value only through its fields (`r.f`, a tuple's components), it is taken apart before them: the fields they use are duplicated and the value dropped, so that each part owns the fields it uses and an update of one in place doesn't copy it for a value the rest still refer to. A `match` duplicates the fields its arm uses; if the arm doesn't use the value matched on, it is dropped, and if the arm builds a constructor with as many fields, the drop becomes a *reuse*: when it was the only reference, the new value is built in its memory. Counts are atomic. Constants (definitions without parameters) whose values are known are static data (§8.9); the rest are computed on first use and kept for good. `CHECKERS_RC_CHECK=1` counts the objects left at exit (only the values of constants computed on first use should remain); `CHECKERS_ALLOCATED=1` prints the bytes of memory the program's objects were given, new or grown, exact and the same in every run on one thread (`tests/tailrec_scaling.rs` measures how work grows with it); `CHECKERS_NATIVE_DUMP=1` prints the first-order code with its reference counting.

**`++` in place (optimization).** Where `a ++ b` is the last use of the variable `a`, `++` takes `a` rather than borrowing it, and when that was the only reference to a string, bytes or array (not a slice, and not `b`) stored as `b` is (both bytes, or arrays of one layout), `b`'s elements are written after `a`'s in `a`'s own memory, grown if needed; otherwise the result is new and `a` is dropped. Memory grown this way is doubled, and the object records it, so a string built a piece at a time is copied a number of times logarithmic in its length; where `a` is shared (a literal, a character, a value someone else holds), the copy `++` makes instead is a step of that growth too, with room for twice `a`, so a string built on a shared start grows as one of its own does; and `a ++ b` with an empty side is the other side itself, shared. So `decimal (n / 10) ++ digit (n % 10)` builds its string without copying it at every step. It changes no result, failure or order of effects (a value no one else holds can't be seen to change); which `++`s it applies to is not part of the language, and a program must not rely on it.

**Calls (#564).** Every function uses Cranelift's `tail` convention; calls in tail position are `return_call` or `return_call_indirect`, so tail recursion runs in constant stack; a function's call of itself in tail position is a jump back to the start of its body, a loop. This holds whatever the call applies: a known function, a closure, or a partial application, given as many arguments as it takes or more or fewer. Given fewer, the call builds a partial application and calls nothing. Given more, the function is called with as many as it takes, not in tail position, and its result is applied to the rest, in tail position. A partial application the call completes is a tail call of its function with the arguments it holds and the call's. So a loop through function values (a partial application passed on, a function returned and applied) runs in constant stack as a direct one does. Applications the code can't resolve go through the runtime (`ck_apply`); in tail position, the runtime makes every call but the last (`ck_apply_tail`) and the last is a tail call through a generated dispatcher, `ck_tail_invoke`. Code runs on stacks of 256 MiB: every behaviour's fiber, `main`'s too (#610), reserved but only touched as used. The runtime calls compiled code through a generated trampoline, `ck_invoke`.

**Recursion made tail recursion (optimization).** Before reference counting, `src/native/tailrec.rs` rewrites a definition's function whose recursive calls leave a little work after them, so that it runs in constant stack. It changes no result, failure or order of effects; which functions it rewrites is not part of the language, and a program must not rely on it. Today, for calls of the function itself in tail position but for: a constructor around the call (`n :: f (n - 1)`; the cell is built first with the field empty, and a helper `f.dps` fills it and calls itself in tail position), with only variables or literals in the fields after the call; or `+` or `*` on the call and a variable or literal, where a helper `f.acc` carries the sum or product so far as an extra argument (where the base case is the operation's identity, `0` for `+` or `1` for `*`, `f.acc` returns it itself); or `++` with the call on its left and a variable or literal on its right (`f (n - 1) ++ s`), where `f.acc` carries what to append after the call's result as cheaply as the type's `++` allows. A list's `++` copies only its left side, so `f.acc` carries the list, putting each piece in front (`s ++ acc` copies just `s`). A string's, bytes' or array's `++` copies both sides, so `s ++ acc` would copy the growing value at each step: `f.acc` carries the pieces as a list instead, and at the base case appends them all to its value at once, in one new value, copying each element once. Or `++` with the call on its right and a variable or literal on its left (`s ++ f (n - 1)`), where `f.acc` carries what goes before the call's result. For a string, bytes or array, that is the value so far, each piece appended to it (`acc ++ s`: in place, the value having no other reference, with room that doubles as it grows), and at the base case its value appended. For a list, appending to the list so far would copy it at each step: `f.acc` carries the pieces, the last first, and at the base case puts them in front of its value, the last first, copying each piece once. These operators are associative for every value (`Nat` and `Int` have no fixed size); a class's `+` is a call and is never rewritten. On any value, a rewritten function's time grows no faster than the time of the recursion it replaces. `CHECKERS_NATIVE_DUMP=1` shows the helpers.

**Results returned as their parts (optimization).** After `tailrec`, `src/native/unbox.rs` keeps constructor values that are built only to be taken apart from being built. What is known of every value an expression can give is its *layout*: built by one of some constructors, each with its fields' layouts, or a tuple of its components' layouts, or unknown. A value laid out as a constructor is a word naming the constructor (the word it would be without fields) followed by the words of its fields, laid out in turn; a type's constructors share the words after the first, and those a constructor doesn't use are `0`. So `Ok (v, rest)` and `Err e`, from one function, are three words: `Ok`, `v`, `rest` or `Err`, `e`, `0`. A tuple whose last component is a tuple keeps that component whole, since at run time `(a, (b, c))` is `(a, b, c)`. A layout is at most as many words as the `tail` convention returns in registers on the machine the code is compiled for (8 on x86-64, 6 on ARM64; never more than 8), nested as deep as fits; a wider result stays a value.
- *Functions.* When every path of a definition's function `f` ends in a constructor or tuple it builds (literals included), a failure, or a call in tail position of another such function, and some caller takes `f`'s result apart, `f`'s code moves to a function `f.parts` returning the words. Functions that call each other in tail position share one layout, so those calls stay tail calls. `f` itself calls `f.parts` and builds the value, for closures; a call whose value is needed whole calls `f.parts` and builds it in place; a tail call of `f` from another function stays a tail call of `f`.
- *Callers.* `let x = e`, where every value `e` can give is built in `e` or returned as words by a call, and the code after it only takes `x` apart (a `match` on it, a record's field, a tuple's components but the last, the last as the rest), binds the words to variables instead: `match x` chooses by the first, a field is its words. A field laid out in turn is taken apart the same way, or built where it is needed whole. This also covers a `match` on a small function's result that `inline.rs` couldn't resolve (its `let`s and branches in the way). Where such a `let` takes apart both values built there and functions' results (an inlined function that builds `Err ()` or tail-calls a loop building `Ok (n, rest)`), those functions get a layout with room for the values built there.
Each word is owned, as the field of a value no one else holds would be, so reference counting (below) treats them as variables; there is no value to drop or reuse. It applies wherever code is compiled (`ckc run`, `ckc build`, `check`s and staging). It changes no result, failure or order of effects: the words are computed in the order the fields were, and a value built anew can't be told from one never built. Building a value in place where a function used to return a literal one (a closure's call of `f` giving `Err "end"`) allocates where it didn't. Which functions and `let`s it rewrites is not part of the language, and a program must not rely on it. `CHECKERS_NATIVE_DUMP=1` shows `f.parts`, its result count, `multi(…)` for the words and `let v1 v2 v3 =` for their binding. After Baker-Finch, Glynn and Peyton Jones, *Constructed Product Result Analysis for Haskell* (JFP 2004), with sums and nesting as in GHC's worker/wrapper split.

**Classes' functions at known instances (optimization).** Where a class's function is called with a known instance's dictionary (`Seq.uncons xs` at `Array Int`, `le x y` at `List Int`), `src/native/ir.rs` compiles a direct call of that instance's function (`Seq (Array a).uncons`), with the arguments the instance's dictionary would give it: its types and its context's dictionaries (`Ord a` for `Ord (List a)`). The dictionary isn't built: building one computes nothing but the dictionary, and there is one instance per type (§9.8), so the call is the one reading the dictionary would make, as in the prover. It applies wherever code is compiled (`ckc run`, `ckc build`, `check`s and staging). It changes no result, failure or order of effects, and a runtime error names the instance's function as before; which calls it rewrites is not part of the language, and a program must not rely on it. `CHECKERS_NATIVE_DUMP=1` shows the direct calls.

**Specialization by dictionary (optimization).** Where a definition's function is called with a known instance's dictionary (built by an instance, maybe from other known instances through its context: `Ord (List Int)` from `Ord Int`), with no variables in it, `src/native/spec.rs` compiles the call as a call of a copy of the function in which that parameter is that dictionary, and so are the call's types and other erased arguments without variables. Inside the copy the class's functions are at a known instance, so they are direct calls (above), and its calls passing the dictionary on are specialized in turn: a generic parser over `Seq` and `Token` called on `Bytes` runs as code written for `Bytes`. It covers functions with clauses, instances' functions with their context's dictionaries, class functions with clauses of their own, classes with several parameters or over type constructors, and dictionaries passed through lambdas and partial applications in the copy. The copy doesn't take the arguments put into it, and the call doesn't pass them, so a type or a dictionary put in costs nothing at run time (a copy that would then take no parameters keeps the last, passed as nothing, so that it stays a function and isn't made a constant); the call passes the other arguments in the same order. Building a dictionary computes nothing but the dictionary, so it changes no result, failure or order of effects, and a runtime error in a copy names the function it copies (or, for another package's private function, what §6 rule 9 names). There is one copy per function and arguments put in, so recursion and mutual recursion use the copy; code growth is bounded: an argument put in is at most 64 nodes, copies are made inside copies at most 16 deep, and a program has at most 4096 copies; past a bound the call reads the dictionary as before. A lambda applied directly (an instance's function as its dictionary holds it) is compiled as `let`s, a dictionary or variable substituted. It applies wherever code is compiled (`ckc run`, `ckc build`, `check`s and staging); which calls it specializes is not part of the language, and a program must not rely on it. `CHECKERS_NATIVE_DUMP=1` shows the copies under their function's name; `CHECKERS_NO_SPEC=1` turns it off, to measure it.

**Specialization by function (optimization).** The same copies are made for a call passing a *known function*: a lambda, a definition's function, or a definition's function applied to fewer arguments than it takes (as its native function takes them, below), each argument a variable, a literal, an erased argument, a known dictionary or a known function in turn (`digit`, `below n`, `\ys -> term self zs ys`). Computing one computes nothing but a closure. In the copy the parameter is that function, so calling it is a direct call (a lambda applied is compiled as `let`s), which returns its result as its parts (above) and can itself be specialized: `twice digit xs`, whose copy calls `digit` directly, or `fix`'s body and its `self`, whose copies call each other. The function's free variables (`n` in `\xs -> below n xs`) are passed to the copy as parameters of their own, after the arguments the copy is made for, so one copy serves every call passing the same function, whatever its variables hold, and a function passing its parameter on to itself (or the same lambda around it, as `fix` does) calls its own copy. A `let` or a lambda's parameter bound to a known function stays known: where it is called, the function is called directly, and where it is passed, the copy is made for the function. Any other use is the variable, so its closure is built once, and only if there is such a use. Likewise, a copy keeps a parameter it uses as a value. Calling it is not such a use, and neither is passing it to a parameter that is not used as a value in turn. The call then passes the closure as well, and the copy uses it there, so a function a loop keeps in a list is one closure, not one per iteration. Such a variable inside a function put into a copy is passed to the copy only if the copy uses it as a value; otherwise the copy gets the function it is bound to. Evaluating the arguments is unchanged, since a function's free variables are already computed, and so is every result, failure and effect; a runtime error in a lambda's body names the function the lambda is written in, wherever its code is copied. The bounds above apply: a function put in is at most 64 nodes, so one growing at each call (`\y -> f (f y)`) stops being specialized. It applies wherever code is compiled; which calls it specializes is not part of the language, and a program must not rely on it. `CHECKERS_NO_SPEC=1` turns it off too.

**Specialization by known value (§8.9).** The same copies are made for a call passing a literal or a value known at compile time among its arguments, in a program's code (not code compiled to run when compiling, which is being computed already): in the copy the parameter is that value, so the code using it is computed when compiling (§8.9's folding). The copy is made as the call is folded, so an argument that is static data only once the code around it is folded (a call computed, a field of static data, a function's result inlined) is put in as a literal is; the copy's code is then inlined and folded like any other function's, and a call in it passing such a value on gets its copy in turn, until nothing more is known. One copy serves every call passing the same function and values; the bounds above apply, and a known value counts as one node. A copy's call of its own function passing a value computed from the one put in (`n - 1`) is a call of the general function, so recursion on a known value makes one copy, not one per step. It changes no result, failure or order of effects.

**Specialization by element type (optimization).** The same copies are made for a call passing, as a type argument, a type without variables whose arrays are packed (`U8`, a range type, `Bool`; not a type stored as words): in the copy the parameter is that type, so an element code reads from an array of it (by the header, as every read is, *Arrays* above) is known to be a small integer in that type's range, and comparing elements compares small integers. `Ord (Array a)`'s `le` at `Bytes` calls a copy of the loop finding where two arrays differ made for `U8`. The bounds above apply; it changes no result, failure or order of effects.

**Applications taken into the code they apply (optimization).** As small functions are inlined, an application of code that isn't a known function is taken into it, so that it becomes a call of a known function with all its arguments: `(f x) y` is `f x y`; `(let v in e) y` is `let v in e y`, and an application of code inlined from another function is one in that code; when the arguments are variables or literals, an application of an `if` or a `match` is one in each branch; a lambda applied binds its parameters to the arguments by `let`s, in order. A `let` bound to a *known function* (a lambda used once, or a definition's function given fewer arguments than it takes, each a variable or literal; its other arguments are bound by `let`s first) is called directly where it is called, and isn't built where nothing else uses it. Each computes the applied code and then the arguments, as the application did. **A function's result taken as parameters.** A function whose body, after its parameters, computes nothing but a function taking `k` more parameters, in each of its branches, takes those `k` parameters too: `fn step n` whose body is the action `\_ -> blackbox n + 1` (a one-field record is its field, §13.1) is a function of `n` and `()`, and `fn walk n acc` returning `pure acc` or `bind (step acc) k` (each a definition's function given fewer arguments than it takes) one of `n`, `acc` and `()`. Only a body that can't fail nor be seen, and does no more than build closures, constructors and tuples of them, read fields and compare values to choose a branch, is taken so (it is then computed at each application, not once, which gives the same results, failures and effects and repeats only that work): `fn adder n` returning `\x -> x + m` after `let m = n * n` is not, as the multiplication is work done once for the closure. So `walk n acc` alone builds a partial application, as calling it built a closure, and `(walk n acc).run ()` is a direct call. This is done in a program's code, not in code compiled to run when compiling, whose values the compiler shows (§9.11): there `pick True`, for `fn pick b` returning `\x -> x + 1` or `\x -> x + 2` by an `if`, is still the lambda's closure, and shown as `\x -> x + 1`. Specialization by function counts these parameters too, so `step acc` is a known function, and a call reading the one field a value is stored as (`m.run u`) calls the value. Together, a chain of actions joined by a `bind` written in the program (`bind m k` being `\u -> (k (m.run u)).run u`) compiles to the code of its steps written one after the other, with no closure built or called for a `bind`, and a function binding once per step to a loop. Which applications are rewritten is not part of the language, and a program must not rely on it.

**Actions (#1008).** An action is a function of the world: `Io a` is erased to a closure taking one more argument, the world, a word only the runtime makes, for `main`'s action, a behaviour's body and a fork's action. A builtin with an effect takes the world as its last argument (`checkers_rt::builtins::EFFECTS`), so given its others it is a partial application, the action; run on the world, it is a direct call of the builtin. `Io`'s `pure` and `bind` are code the compiler writes (`src/native/ir.rs`): `pure x` is `\w -> x` and `bind act k` is `\w -> k (act w) w`, so a chain of binds is the code of its steps written one after the other once inlined (above), as GHC compiles `IO`. So is a function whose result is an action: it takes the world as one more parameter, its body applied to it (`f x = act` is compiled as `f x w = act w`), so `main`, its `do` block's lines and a loop of actions are code run in order, the loop calling itself in tail position. What such a body computes before its action is computed each time the action runs (GHC's "state hack"); it is pure, so only the cost may differ, for an action built once and run more than once. `when` is `\w -> ` the scheduling of its body; the runtime runs the body's action, given the contents, on the world. Code run when compiling has no world: folding never computes a builtin with an effect, since the world is never static data.

**Small functions inlined; a `match` on their result resolved (optimization).** Before closure conversion, `src/native/inline.rs` puts the body of a small function where it is called, so that `min x y` at `Int` is a comparison in the caller, not a call, and `match xs` with `[]` and `x :: rest` on an array builds neither the `Some` nor the tuple `uncons` returns. A call, with all its arguments, of a definition's function (or of its copy for known instances) that is not recursive (no chain of calls from it leads back to it) gets that function's body, each argument bound by a `let` in order, so each is computed once, before the body, as for the call; arguments past the ones it takes are then applied to that body (below). A recursive function is inlined only into a function of its own cycle (one it calls back, or a copy of one): there the call is put in once, and its calls back are left as calls, so the cycle becomes a function calling itself, a loop; such a call is inlined where the body is at most 40 nodes, as for a `match`'s scrutinee. The size that decides is the body's after the calls in it are inlined, in nodes of erased code (each variable, literal, call, constructor, operation, `let` and `match` counts one): at most 12 for a call anywhere (`if x <= y then x else y` is 6), at most 40 where the call is a `match`'s scrutinee, whose arms may then pick one constructor each. Each function's body is rewritten once, however often it is inlined, so compiling stays proportional to the program. A definition gets a native function of its own only if code that is compiled still calls or refers to it (`main`, what a `check` or staging runs, and what those reach), so a function inlined at every call isn't compiled by itself. Where an argument is a constructor, the inlined code is rewritten again, up to four levels deep, so a `match` in it on that argument picks its arm; where one is a known function (below), it is rewritten again with the function bound to the parameter, the inlined function's own calls of itself left as calls. A `match` on a `let`, an `if` or a `match` then moves past the `let`s and into the branches, but only where no arm of the outer `match` would end up in two places (no code is copied; otherwise only the `let`s are passed). A `match` on a constructor applied to its fields binds them in order and runs that constructor's arm, and a tuple used only through its components isn't built. Then a `let` whose value computes nothing that can fail or be seen (arithmetic but division and `Nat` subtraction, comparisons, constructors, fields, lambdas, and the builtins `Seq`'s instances use for `uncons`, whose callers establish their preconditions) is moved past the `let`s after it into the one branch of the `match` that uses it, and `let x = e in x` is `e`, so a call there is a tail call. It applies wherever code is compiled (`ckc run`, `ckc build`, `check`s and staging). It changes no result, failure or order of effects, and a runtime error in code taken from a function names that function, as the call did, and that is the only difference from the same code written in the caller: what code generation knows of its value (a comparison it branches on, a small integer it doesn't test) it knows the same; which calls it inlines and which `match`es it resolves is not part of the language, and a program must not rely on it. `CHECKERS_NATIVE_DUMP=1` shows code taken from another definition as `at defN:`.

**Runtime.** `checkers_rt`: allocation and freeing (each thread keeps the memory of the small objects it frees, a list per size up to a header and 15 words, at most 4096 blocks each, and allocates from it before the system allocator; the string of one ASCII character that `from_char` gives is static data, shared), big integers (`rt/src/num.rs`), the `__builtin`s of `stdlib/` (`rt/src/builtins/`), `debug`'s derived instance (finding a type's own `debug` through its constructors' descriptor, §9.11) and `==`, each walking a value with what is left to visit on the heap (§13.3, "Stack the runtime uses"), I/O with atomic terminal calls (#559), behaviours and `par`, the scheduler, fibers, the poller and the blocking pool (§13.8), and runtime errors (``runtime error in `f`: …``, exit code 70). Native code describes its constructors and definitions to the runtime in a short text descriptor. `checkers build` links with `libcheckers_rt.a`: the one named by `CHECKERS_RT_LIB`, else the newest next to the `checkers` executable or in `deps/` beside it.

**Scheduler (#563).** `rt/src/sched.rs`: Verona's per-resource queues with atomic links (§13.5), runnable behaviours on a lock-free queue (Vyukov's bounded multi-producer, multi-consumer queue, with a locked overflow), a worker running next the behaviour its own completion made runnable, and idle workers polling briefly before they sleep. A behaviour keeps the cells it names until it has released them.

**Compile-time evaluation (#555).** `src/native/eval.rs` keeps one in-memory module per checked program: each `check`, and each value staging computes, is compiled as a function of no arguments and added to it, with the definitions it needs (each compiled once), then run on a thread of its own, on a fiber with a 1 GiB stack (a `par` component on a thread of its own: on a fiber of 256 MiB). A runtime error there doesn't exit: the runtime reports it to the waiting compiler, which turns it into a diagnostic (E0261 for a `check`, E0273 in staging), and the stopped thread is left parked. Running out of stack is one too (§13.3): this code reads the stack 1 MiB below its frame on entry to each function, so the stack runs out in compiled code, which holds no lock, and not inside a call into the runtime. The fault handler then abandons the fiber where it stopped (nothing on it is freed, as after a runtime error) and continues the thread that ran it, which reports `runtime error: stack overflow`; the fiber's pages go back to the system. A runtime function that itself recurses past the stack (`==` on a very long list) can't be abandoned safely, and ends `ckc` as at run time. The result is read back from its words: for staging into a term (numbers, strings, bytes, constructors, tuples; a function has no term, so its call stays at run time), for a failed `check` into the text `format` would give.

**Tests.** The golden runner runs each `tests/run/` case with `ckc run --threads 1`; each stress case 10 times on 8 threads, first through the JIT (`ckc run --threads 8`) and then from one executable built with `ckc build`; and it builds two other programs with `ckc build` and runs the executables (with `CHECKERS_THREADS=1`).

**Dependencies.** `cranelift-codegen`, `cranelift-frontend`, `cranelift-module`, `cranelift-jit`, `cranelift-object`, `cranelift-native` 0.137 (all from the Bytecode Alliance, pure Rust; #499) and `target-lexicon`.

## 15. Developer tools (M11, M19; #582, #584, #585, #588, #593, #586, #587, #592, #589)

Tools that help write Checkers are themselves written in Checkers: they are useful, and they show what the language can do at a larger scale than `examples/`.

### 15.1 The compiler and the build tool (#586, #587)

As with `rustc` and `cargo`, there are two programs:

| | `ckc`, the compiler | `checkers`, the build tool |
|---|---|---|
| written in | Rust | Checkers |
| built by | Cargo | `ckc build tools/checkers.ck` |
| does | `check`, `run`, `build`, `parse`, `stage` on files; `--package`, `--uses` (#608) | the command people use: passes those commands to `ckc`; packages and their dependencies (M14, §16.4); `fmt`; later `lsp` (M19) |

```
tools/
  checkers.ck      `main`: the commands
  ck/syntax.ck     lexer and layout, keeping comments and blank lines: lines, logical lines and blocks
  ck/format.ck     the formatter, a pure function: fn format src -> r : src~Bytes, r~Result SyntaxError Bytes
  ck/manifest.ck   reading checkers.json and checkers.lock, with line and column for problems (M14)
  ck/packages.ck   dependencies: path and git, minimal version selection, the lock file, `ckc`'s flags (M14)
  fmt.ck           `checkers fmt`: files, --check, standard input
  lsp/protocol.ck  JSON-RPC framing and LSP messages over `std.json` (M19)
  lsp.ck           `checkers lsp` (M19)
```

The build tool is an ordinary program, compiled ahead of time, so starting it costs no elaboration or code generation (compiling a program the size of `examples/json.ck` takes about 0.13 s without proving, 14 s with it). It is proven like `examples/`: `ckc check tools/checkers.ck` must report zero diagnostics, which the golden tests check. During development, `ckc run tools/checkers.ck fmt …` runs it without building.

`ckc`'s own arguments (its command, options and files) must be UTF-8: one that isn't is an error that shows its bytes, as in ``error: argument `x\xff.ck` isn't UTF-8``, with exit code 2, before anything is read. The arguments after the file of `ckc run` are the program's, and the program gets them as §13.4 says.

### 15.2 How the build tool drives the compiler (#592)

The build tool starts `ckc` as a process with its own standard streams (`proc.exec`): `checkers check FILE` is `ckc check FILE`, and its exit code is `ckc`'s. Its arguments are passed on as their bytes, never decoded: a program's arguments after `checkers run FILE` reach it as they were given, and an argument of `ckc`'s own that isn't UTF-8 is `ckc`'s error (§15.1). `checkers fmt` takes its paths as bytes too, so it formats a file whatever its name. In a package's directory it first resolves the dependencies and adds `--package` and `--uses` (#608). The formatter does not involve the compiler at all: it reads bytes and writes bytes, one file at a time.

### 15.3 Standard library additions (#582)

The language already has what the tools need: total code with proven bounds and termination for the parser (as `json.ck` shows), `partial fn` for the server loop, and cowns for running the compiler beside the request loop. The standard library does not, today:

| Missing | Why | Addition |
|---|---|---|
| output without a newline | `checkers fmt -` writes the formatted file as it is | `terminal.write` (M11) |
| reading exactly *n* bytes | LSP messages are `Content-Length: n\r\n\r\n` + *n* bytes, on a pipe that stays open | `files.read_exactly` on `terminal.stdin` (#611, M15) |
| directory listing | `checkers fmt` with a directory | `files.list` (M11) |
| linear-time joining | `list.join` is `p ++ sep ++ join sep rest`, quadratic in the output | `string.concat` (M11); `list.join` keeps its definition, which proofs about rendering use (`std.json`) |
| byte slices, UTF-8 checking | lexing | `bytes.slice`, `string.from_utf8` (M11) |
| number parsing | `Content-Length` | `nat.parse` (M13) |
| JSON | LSP messages | `std.json`, from `examples/json.ck`, with its proofs (M13, done) |
| running a program | the build tool drives `ckc` (#592); the language server reads its diagnostics | `proc.exec` (share standard streams, M11); `proc.run` (capture output) and `proc.spawn` / `proc.wait` (#611, M15) |
| environment variables, the executable's path | finding `ckc` (#587) | `env.get`, `env.executable` (M11) |

`Map`, `Set` and `Array` (§9.5) are not needed for the first versions: the open documents are a short association list.

### 15.4 The formatter (#584, #585, #588)

`checkers fmt` formats each `.ck` file under each `PATH` (default `.`) in place. `--check` changes nothing, lists the files that would change, and exits with `Failure 1` if there are any. `checkers fmt -` formats standard input to standard output, for editors.

The formatter keeps the line breaks the author chose and normalizes everything else, as gofmt does. The rules (#585):

- **Indentation:** 4 spaces per block level. A continuation line lines up with the first item after the open bracket it is inside, or after the `:` of a signature; otherwise it keeps the indentation its author gave it relative to the line it continues, at least 4 (#590). A block a continuation line opens (§9.1) is indented 4 from that line. A comment on its own line belongs with the next line if it is indented at least as far, and is indented as that line is (the first comment of a body by the body, even after a signature's clause that opened a block); otherwise it belongs to the innermost block its column is in.
- **Spaces:** one on each side of a binary operator, `->` and `=`, and after `,` and a signature's `:`. None around `~`, inside `( )` and `[ ]`, after a unary `-` or `\\`, or around a glued `.` or `[` (#526); one inside `{ }` (#590). Application is separated by single spaces.
- **Alignment:** the `->` of the arms of one `match` line up (an arm with a guard is left out, #590), as do the `:` of the constructors of one `enum` (a constructor without constraints is skipped), unless a blank line separates them. Trailing `#` comments on consecutive lines start in one column; a blank line or a line without a trailing comment ends the run. The column is the furthest of each line's code end plus the spaces its author put before the comment, at least two (#590): a run that is already aligned stays aligned, wherever its code moves, and formatting twice changes nothing.
- **Blank lines:** at most one in a row; none at the start or end of a block; the file ends with exactly one newline. Trailing whitespace is removed.
- **Kept as written:** comment text, literals, the order of declarations and imports.

`tests/fmt/` has examples: each `.ck` is formatter input and its `.out` the output of `checkers fmt -` on it (the `checkers` the golden tests build from `tools/checkers.ck`; the formatter is a tool, so its tests use `checkers`, not `ckc`). The golden tests also require every `.ck` file in `tools/`, `examples/`, `stdlib/` and `tests/{types,run,stage,stress}` to be formatted, and every `.ck` file in the repository to format to a fixed point with the same syntax tree (`tests/parse/` and `tests/check/` keep their unformatted inputs, which test the lexer and parser).

### 15.5 The language server (M19, #601)

`checkers lsp` speaks LSP 3.17 over standard input and output. It is part of the build tool (#586) and runs the compiler as a process (#592), so the editor's diagnostics are the compiler's.

| Request or notification | Behaviour |
|---|---|
| `initialize` | advertises full document sync, hover, go to definition, find references, formatting, formatting on a line break (#644), go to type definition, highlighting and rename (#653), document symbols, completion (`.` triggering it) and semantic tokens (full document); UTF-8 positions if the client offers them, else UTF-16 |
| `didOpen`, `didChange`, `didClose` | stores (or drops) the text; kills the document's check in progress, if any (not other documents', #622 e), and starts one of the document with every open document as an overlay |
| `didSave` | nothing: proofs already run on every change |
| `textDocument/publishDiagnostics` | sent after each phase of a check: types, then `check`s, then proofs; each time with all diagnostics so far, for every file the check reached |
| `textDocument/hover` | the type of the name under the cursor, or a function's signature with its conditions, and its description (#617), from the index |
| `textDocument/definition` | the definition of the name under the cursor, from the index |
| `textDocument/references` | the uses of the name under the cursor in every file of its package (`ckc index`, #648), and its definition if `includeDeclaration` |
| `textDocument/typeDefinition` | the declaration of the type of the name under the cursor: a local's, a constant's, a field's, a constructor's value's, a function's result's (#653) |
| `textDocument/documentHighlight` | the places of the name under the cursor in this file, its declaration first (#653) |
| `textDocument/prepareRename`, `textDocument/rename` | a name declared in the package renamed at each of its places in the package's files (#648), including import lists; the new name spelled as the old (capitalised or not), not a keyword, not already a name in any of those files; otherwise an error the editor shows (#653) |
| `textDocument/semanticTokens/full` | names classified by the index (function, lemma, constant, type, constructor, field, parameter, variable, module) and keywords, comments, strings and numbers |
| `textDocument/formatting` | `format` from `tools/ck/format.ck`; a syntax error gives no edits |
| `textDocument/onTypeFormatting` | after a line break (`"\n"`, its only trigger): the new line's indentation (#644), as an edit of its leading spaces; none when it's already right |
| `textDocument/documentSymbol` | the file's declarations, from the index |
| `textDocument/completion` | keywords and names that can stand at the cursor, from `ckc complete` (below), run beside the document's check; each item replaces the word the cursor is in, in the compiler's order (`sortText`); `.` is a trigger character |
| `shutdown`, `exit` | ends the server, killing any check; `shutdown` is answered after the requests still waiting for an index (with what there is), and after its answer the server sends nothing of its own: no diagnostics (a check's phase already read is dropped), no `window/showMessage`; a request after it is an error (`InvalidRequest`), a notification is ignored |

**From the compiler** (`ckc check --json`):

- One JSON object per line. Positions are `[line, column]` from 0, the column in bytes; paths are as the compiler opened them.
- `{"kind":"diagnostic","phase":P,"path":…,"start":…,"end":…,"severity":"error"|"warning","code":…,"message":…,"label":…,"labels":[…],"notes":[…],"help":…}`, where `P` is `"types"`, `"checks"` or `"proofs"`; `label` and `help` may be `null`; `labels` are the other places the diagnostic concerns, in its file, each `{"start":…,"end":…,"label":…}`.
- `{"kind":"name","path":…,"start":…,"end":…,"class":…,"def":{"path":…,"start":…,"end":…} or null,"type_def":… or null,"renamable":…,"hover":…,"doc":… or null}`, where `doc` is the description of what the name refers to (the comment lines directly above its declaration, #617), for each name in the file being checked (the editor's document; its imports' names are found through their declarations, `def`).
- `{"kind":"token","path":…,"start":…,"end":…,"class":"keyword"|"comment"|"string"|"number"}`.
- The `name` and `token` lines come right after the types phase's `done` line (so its diagnostics don't wait for them), and are ended by `{"kind":"done","phase":"index"}` (#622 d), before the `check`s' diagnostics.
- `{"kind":"done","phase":P}` after each phase, always all four (`types`, `index`, `checks`, `proofs`). Errors don't stop the later phases (#599): they set aside only the `check`s and obligations that touch a declaration with errors.
- `--overlay FILE`: `FILE` holds a JSON object from paths to text; a path in it is read from there instead of from disk. `--overlay -` reads the object from standard input (how the server passes it).

The server keeps one cown for its output, so a reply and diagnostics published by a check never interleave, and one for what the checks share (the latest check, the diagnostics showing, the index); a check reads the compiler's output in a behaviour of its own, one phase per behaviour. Its loop runs in `main`, itself a behaviour (#610). Requests about a document are answered from the index of that document's latest check, waiting for it if it hasn't come yet (#622 c). Until a check's proofs are known, the previous check's proof diagnostics stay (so they don't flicker while typing); a check that ends without finishing a phase, unless a newer one killed it, is reported with `window/showMessage`, as is a compiler that can't be started. Tests in `tests/lsp/` are scripted sessions: a file of messages to the server and the messages expected back. Diagnostics arrive when a check gets to them, between any two replies, so a session waits for every message its documents' checks send (one `publishDiagnostics` per phase and file with diagnostics) before its next request; since nothing follows the answer to `shutdown`, a session's output is then the same on every run.

**Completion** (`ckc complete [--overlay MAP] FILE LINE COL`, #626; LINE and COL from 0, the column in bytes). The lexer puts a cursor token at the position: it replaces the word the cursor is in or at the end of, else it is inserted; in a comment or a literal there is no completion. The parser takes it as a name and notes the first kind of place it meets it in; the checker, where it elaborates it, notes the locals in scope, the type expected, after `x.` what `x` is, and in a `match` arm's pattern the type matched. Output: `{"kind":"complete","path":…,"start":…,"end":…}` (what is replaced), then `{"kind":"candidate","label":…,"class":…,"detail":… or null,"doc":… or null}` for each candidate in order, then `{"kind":"done","phase":"complete"}` (alone when completion doesn't apply). `class` is as the index's, or `keyword`, `class` (a class), `type parameter`. Order: locals (nearest first), keywords, the module's own names, then those from the prelude and imports; within each but the locals, those whose type (a function's result) is the type expected come first, then by name.

The keywords at each kind of place, from the grammar (§9.2):

| Place | Keywords | Names |
|---|---|---|
| A declaration | `export`, `fn`, `partial`, `enum`, `record`, `type`, `lemma`, `let`, `class`, `instance`, `check`; before the first, `import` | none |
| After `export` | `abstract`, `transparent`, `partial`, `fn`, `enum`, `record`, `type`, `lemma`, `let`, `class` | none |
| A statement | `let`, `have`, `if`, `match`, and `when`, `do`, `par` (outside a proof) or `auto`, `admit` (in one); the first of a function body or a proof, `decreasing` | locals but type parameters, values, modules; lemmas in a proof |
| Any other expression | `if`, `match`, and `do`, `par` or `have`, `auto`, `admit` | as a statement |
| After `have` | none | lemmas, classes, locals, modules |
| A signature's clause, `ensures` | `forall`, `if`, `match` | locals (type parameters too), values, classes, modules |
| A type, after `~` | `ghost`, `own`, `comptime` (a record's field: `ghost`); further in, none | type parameters, types, `Type`, modules |
| After `x.` | none | `x` a record: its fields; a module: its exports; a class: its functions and lemmas |
| A `match` arm's pattern | none | the matched type's constructors (else every constructor in scope) |
| After `import` (and `a.`) | none | modules: the standard library's, and the program's files and directories |
| A lemma's body, before `ensures` | `let`, `ensures` | none |
| After a lemma's `ensures` line | `proof` | none |
| After a multi-line `if`'s branch | `else` | none |
| A class's or instance's body | `fn`, `lemma`, `type` | none |

### 15.6 Documentation and the site (#623)

**From the compiler** (`ckc doc FILE`), one JSON object per line, from the syntax tree:

- `{"kind":"module","name":…,"doc":…}`: the module's name and description, the comment that opens the file (a first line `NAME.ck — Text` gives `Text`).
- `{"kind":"import","module":…,"as":…,"names":[…]}` for each import: the module, the name it is used by (`as`'s, else its last part), and the names it brings in unqualified.
- `{"kind":"decl","what":…,"name":…,"line":…,"signature":…,"doc":…,"items":[…]}` for each exported declaration, in source order. `what` is `fn`, `lemma`, `type`, `enum`, `record` or `let`; `signature` is the declaration as written up to its body (a lemma's up to `proof`; a long constant's value is left out); `doc` is its description (#617), or `null`; `items` are an enum's constructors or a record's fields (`{"name":…,"signature":…,"doc":…}`), none for an abstract type.

**`checkers doc DIR -o OUT [--name NAME] [--root PATH] [--label TEXT]`** documents the package in `DIR`: every `.ck` file under it, named by its `module` line. `NAME` defaults to the `name` in `DIR/checkers.json`, else to the directory's name, and must be a package name (lower-case letters, digits and `_`, starting with a letter; #669). If `DIR/checkers.json` declares dependencies, they are resolved as `checkers check` resolves them in `DIR` (§16.4; `DIR/checkers.lock` is updated), and the code blocks in its pages may import them; `PATH` is the way from its pages to the site's root, for the site's links (default `../..`); `TEXT` names the version, shown on each page. It writes, as `.md` and `.html`:

| Page | Navigation, on the left | Content |
|---|---|---|
| `OUT/NAME/index` | its modules | `DIR/README.md` if there is one (without its first heading), then the modules, each with the first sentence of its description |
| `OUT/NAME/MODULE` | `NAME.MODULE`, whose `NAME` leads back to the package's page; then each declaration | the module's description (the comment that opens the file), then each exported declaration: its signature as a code block, its description. A record's or an enum's code block lists its fields or constructors, each with its description as a comment above it. |

`MODULE` is the module's name without the package's (`std.list` is `OUT/std/list`). The Markdown twins have the same content, without the navigation.

**Links in signatures.** Each type or constructor named in a signature links to its declaration, if the package declares and exports it. Names resolve as in the compiler: a qualified name (`files.File`) through the import it names; otherwise the module's own declarations, then the names its imports bring in, then the prelude. After `~` and until the next top-level `,`, a name is a type; elsewhere a constructor if there is one, else a type (#521). Type variables aren't links.

**`checkers site SRC -o OUT`** renders each Markdown page `SRC/PAGE.md` (in subdirectories too: `SRC/reference/types.md`) to `OUT/PAGE.md` and `OUT/PAGE.html`, and writes `OUT/llms.txt`: the site's title and summary (from `SRC/index.md`), then a link to each page and to every Markdown page under `OUT/docs/latest/`.

**HTML.** Pages are written in Markdown (CommonMark, `std.markdown`, with GitHub's tables) and rendered by `tools/ck/literate.ck` (#642): `[name]` links lead to symbols' documentation, and Checkers code blocks are compiled, and run if they have `main`, their output shown after them. Code blocks marked `checkers` are highlighted (keywords, comments, strings, numbers). Each page's head names its Markdown twin, `<link rel="alternate" type="text/markdown" href="PAGE.md">`, and the site's `llms.txt`, `<link rel="describedby" href="…/llms.txt">` (as [llmstxt.org](https://llmstxt.org/) proposes); the page shows no link to either. The top bar links the site's home, the tour, the Reference (`/reference/`, #646), the packages' documentation ("Packages", always `/docs/latest/std/`) and, at the right, a star counter linking the repository (filled in from GitHub's API by a script); on a documentation page it ends with the version shown (`--label`) as a menu of the others, read from `/docs/versions.json` (`{"latest": "vX.Y.Z" or null, "versions": ["dev", "vX.Y.Z", …]}`, written by the Pages workflow). Choosing a version opens the same page in it, or that version's package page if the page doesn't exist there. Links within documentation stay within its version.

**Hosting.** GitHub Pages, from `.github/workflows/pages.yml`. It builds nothing: the site and `dev` come from the latest commit that passed CI on `main` (when CI passes, that run's commit), built with the `ckc` and `checkers` that CI run uploaded; each release's documentation comes from its archive. Publishing a release (or running it by hand) redeploys the same way, which adds the new release's documentation and leaves `dev` as it was. The documentation has one directory per version:

| Path | What |
|---|---|
| `/docs/dev/std/` | `main`, labelled `dev` |
| `/docs/vX.Y.Z/std/` | each release, as published |
| `/docs/latest/std/` | a copy of the highest release that isn't a pre-release (`v1.2.0-rc.1` is one); of `dev` while there is none |

`packages.md` links all of them, and `versions.json` lists them for the version menu; `llms.txt` lists `latest` only. A release's directory comes from the archive `checkers-vX.Y.Z-docs.tar.gz`, which the release workflow builds with the tag's own tools (`--root ../../.. --label vX.Y.Z`; it refuses a tag whose commit hasn't passed CI on `main`) and attaches to the (immutable) release, so a release's documentation never changes once published. The release workflow then starts the Pages workflow itself, since a release published by a workflow starts no other workflow.

## 16. Standard library and packages (M13–M14, #600, #603, #613, #597, #598, #594)

### 16.1 Layers (#600, #603)

| Layer | What | Where | Trusted |
|---|---|---|---|
| prelude | the types and operators the compiler knows by name | `stdlib/prelude.ck` and the compiler (`Prim`) | the compiler |
| builtin modules | functions implemented by the runtime: their contracts in `.ck`, their code in Rust | `stdlib/<module>.ck`, `rt/src/builtins/<module>.rs` (each file's `TABLE` names its builtins) | each builtin a program reaches |
| Checkers modules | everything else | `stdlib/<module>.ck` | nothing: proven |

A module may mix builtin and Checkers functions (`std.string`: `concat` is builtin, a `join` over it would be Checkers). The standard library is the package `std`, shipped as source beside `ckc` and versioned with it (#603): editing it needs no rebuild, except for a builtin's Rust code. Go has done the same since 1.20: "packages in the standard library are built as needed and cached in the build cache, just like packages outside `GOROOT`" ([Go 1.20 release notes](https://go.dev/doc/go1.20)).

The models: Rust layers `core` (no allocation), `alloc` and `std` (the OS) ([Rust std architecture](https://mintlify.com/rust-lang/rust/architecture/standard-library)); in Checkers the capability discipline (§8) already separates code that needs the OS, by its types, so one library with capability modules does the same job. Go ships its standard library with the toolchain; Gleam ships `gleam_stdlib` as an ordinary package ([hex.pm](https://hex.pm/packages/gleam_stdlib/versions)), which works because its runtime is someone else's (Erlang, JavaScript).

### 16.2 Names (#613)

```
import std.list                     # list.map
import std.files (Fs, IoError)      # files.read; Fs and IoError unqualified
import json_schema.validate         # a dependency's module: validate.check
import parser.lexer                 # this package's parser/lexer.ck: lexer.next
import std.string as str            # str.concat
```

The first component of an import decides where it comes from: `std`; a dependency declared in `checkers.json`; else this package's files. Go reserves the same way, by giving standard-library paths no dot in their first element ([Go modules reference](https://go.dev/ref/mod)).

### 16.3 Contents

The standard library is these modules. Its scope is still to be settled; until then it stays small: *planned* entries wait for that decision. Contracts are in each module's file. Every builtin the runtime implements is named in its module's row (a test checks this).

| Module | Layer | Exports | Status |
|---|---|---|---|
| `std.prelude` | prelude + builtin | `Type`, `Nat`, `Int`, `String` (a record of its bytes, #170), `valid_utf8` (whether bytes are UTF-8, a builtin), `Array`, `Bytes`, `Bool`, `Unit`, `Option`, `Result`, `List`, `U8`…`U64`, `I8`…`I64`, `Char`, `not`; the class `Ord` (`le`, `trans`, `total`, `antisym`), `refl`, instances for `Int`, `Bool`, `String` (by `string_le`, #625), `List`, `Option`, and `Array a` given `Ord a` (#459: by the first elements where they differ, an array before any longer one that starts with it, so `Bytes` by byte; comparing from `array_mismatch`, past the arrays' common prefix; its lemmas proved); the classes `Add`, `Sub`, `Mul`, `Neg`, `Monoid` (`zero`, `assoc`, `zero_add`, `add_zero`) with instances for `Int` (M24); the class `Functor` (`fmap`, `fmap_id`, `fmap_comp`) with instances for `List`, `Option`, `Result e` (M25, #1008); the class `Seq` (`Elem`, `size`, `uncons`) with instances for `List`, `Array`, `String`, which sequence patterns use (§9.8); not exported: `string_le`, `string_first` and `string_rest` (a non-empty string's first character, and the rest as a slice of its bytes, in constant time, builtins) and `array_rest` (an array but its first element, a slice) for `Seq`'s instances; `array_mismatch` (the first index where two arrays differ, or the shorter one's length, in Checkers, with the lemma `array_mismatch_same`: the arrays are equal before it) and `array_le_from` with its lemmas for `Ord (Array a)` | exists |
| `std.monad` | Checkers | in the prelude (§9.8): the class `Monad` (`pure`, `bind`, `left_id`, `right_id`, `assoc`) with instances for `Option`, `Result e` and `List` (and `Io`, in `std.io`), their laws proved; the axiom `funext` (function extensionality) and the lemma `bind_ext` (`bind` in its continuation, at any monad) | exists |
| `std.list` | Checkers | `length`, `map`, `all`, `any` (each calls its function only with elements of the list, §5.3; each `transparent`), `reverse`, `join`, `keys`, `contains`, `unique`, `count`, `max_of`, `take`, `drop` (past the end, `take` gives all of `xs` and `drop` gives `[]`, in their postconditions, #107; both `transparent`, so proofs anywhere know which elements they give, #357), `head`, `sorted`, `sorted_as`, `sorted_by`, `perm` (any element type, #625), `sort`, `sort_as`, `sort_by` (stable merge sorts, proved sorted, permutations, of the same length; #625, #634), lemmas (among them `perm_middle`, `map_id`, `map_comp`, `any_all`: `any p xs == not (all (\x -> not (p x)) xs)`, and `all_any`, the other way) (among them `keys_append`, `contains_append`, `contains_reverse`, `unique_split`); `drop` into an append: `drop_append_within` (`n <= length xs` implies `drop n (xs ++ ys) == drop n xs ++ ys`), `drop_append` (`drop (length xs) (xs ++ ys) == ys`), `drop_append_past` (`n >= length xs` implies `drop n (xs ++ ys) == drop (n - length xs) ys`); lengths: `length_append` (`length (xs ++ ys) == length xs + length ys`), `length_reverse`, `length_map`, `length_keys` (#107; lemmas rather than postconditions of `reverse`, `map`, `keys`, which cost every query that mentions them) | exists; planned: `filter`, `fold`, `find`, `zip`, `concat`, `index_of` with lemmas |
| `std.math` | Checkers | `min`, `max` (of two values of any type with `Ord`: `min x y` is `x` if `x <= y`, else `y`; `max x y` is `x` if `x >= y`, else `y`); `pow` (`pow n k`: `n` an `Int`, `k` a `Nat`, `pow n 0 == 1`, `pow n (k + 1) == n * pow n k`; it promises `n >= 0 implies r >= 0` and `n > 0 implies r > 0`, so `pow 10 k` is a `Nat` of at least 1); all three `transparent`, so at a known instance whose `le` is visible (the prelude's are `transparent`) and for `pow` the prover knows their definitions: `math.pow 2 10 == 1024` and `math.min x y <= x` on `Int`s need no proof; at a type parameter, `Ord`'s lemmas (`refl`, `total`) give their order; a fact for every `k` that `pow` doesn't promise (`math.pow n k > k` for `n >= 2`) needs a lemma by induction on `k` | exists |
| `std.option`, `std.result` | Checkers | `map`, `and_then`, `or_else`, `with_default`, `is_some` / `is_ok` | planned |
| `std.bag` | builtin | `Bag a`, `of`, `count`, `sum` (multisets of any element type, for permutation proofs, #553, #625) | exists |
| `std.map`, `std.set` | Checkers | `Map k +v`, `Set k`: `empty`, `insert`, `remove`, `lookup`, `member`, `size`, `to_list` and their lemmas (`lookup_insert`, …), ordered keys | planned (§9.5) |
| `std.array` | builtin + Checkers | `from_list`, `to_list`, `repeat`, `init`, `map`, `set`, `slice`, `concat`, `reverse`, `all`, `contains`, `count`, `take`, `drop` (#624); `sort`, `sort_as`, `sort_by` (#625), the axioms `to_list_from_list`, `from_list_to_list`, `to_list_map`, `from_list_cons` (element `i` of `from_list (x :: xs)`: `x` when `i == 0`, else element `i - 1` of `from_list xs`; with induction, any element of a list's array, #300), and `slice_at`, `slice_append`, `concat_nil`, `concat_cons` (what `slice` and `concat` give, #69; `concat_nil xs` says `xs ++ concat [] == xs`, since `concat []` alone doesn't fix the element type); the lemmas `ext` (equal lengths and elements make equal arrays) and `slice_join` (`slice xs i j ++ slice xs j k == slice xs i k`), proved (#75); the axiom `uncons_slice` (`x :: rest` on an array: its first element and the slice after it, §9.8); `instance Functor Array` (M25) | exists (M21) |
| `std.bytes` | builtin + Checkers | `matches_at`, `slice`, `concat`; the axioms `slice_at`, `slice_append`, `concat_nil`, `concat_cons` (what `slice` and `concat` give, #69); the lemmas `ext` and `slice_join`, proved (#75) | exists |
| `std.string` | builtin + Checkers | `bytes`, `from_utf8`, `from_char`, `from_chars`, `chars`, `concat`, `concat_map` (Checkers, #630), `fold_case` (Unicode's full case folding, a generated table, #640), axioms relating them (`concat_join` in place of the axiom `concat_map_chars`, now proved, M22); the classes `Template` (`Result`, `text`, `finish`) and `Hole` (`Options`, `hole`), and `NoOptions`, which templates are built through (§9.10); the classes `Display` (`Options`, `display`) and `Debug` (`debug`, the runtime's printer), `IntOption`, `StringOption`, instances of `Display` for `Int`, `String`, `Bool`, and the template tag `format` with `Format` (§9.11); `NumberError` (`NotFound`) and an instance of `Parsable` from `Int` tokens (`std.parse`): a whole number in decimal, with `-` before a negative one, as many digits as there are (`-0` is `0`, and leading zeros are allowed); `instance Display Int` promises in its own signature that `Parsable.parse` reads `display n []` back, and that a number that isn't negative is written starting with a digit, and with `0` only when it is `0` (#233); the lemma `parse_display` says it is read back with anything after it that doesn't start with a digit; the lemma `parse_digits b` says bytes `b` that start with a digit are read: the result is `Ok (n, rest)` with `n` not negative, `rest` shorter than `b` and the bytes of `b` from `len b - len rest` on, and `rest` empty or not starting with a digit (#264); not exported: `digits` (a number's digits in a base, in Checkers: at least one, and in base 10, proved to be digits with no leading zero whose value is the number) | exists; planned: `join`, `split`, `starts_with`, `ends_with`, `trim` |
| `std.char` | Checkers | `code`, `from_scalar`, `from_ascii`, `from_surrogates`; `is_digit` (`0` to `9`, a character or a byte); `is_punctuation` (general category P or S), `is_space_separator` (Zs), from generated tables (#640) | exists |
| `std.utf8` | builtin + Checkers | `decode_at` (`Option (Char, (stop~Nat, k < stop, stop <= len src))`: a character and where its encoding ends, #44), `encode`, `encode_append`, `decode_from_char` | exists |
| `std.decimal` | builtin + Checkers | `Decimal`, `of_int`, `scaled` (`m × 10^e`), `mantissa` and `exponent` (the `m` and `e` of a number's form `m × 10^e` whose `m` has no zero as its last digit; zero's are `0` and `0`), the axioms `scaled_parts` (`scaled (mantissa d) (exponent d) == d`) and `scaled_ten` (`scaled (m * 10) e == scaled m (e + 1)`) (#233); `render` (Checkers, from `display` of whole numbers: `mantissa`'s digits with zeros after them for an exponent from 0 to 21, with a point among or before them for a negative exponent leaving at most 6 zeros after the point, otherwise with `e` and the exponent), `DecimalOption` and an instance of `Display` (§9.11); `DecimalError` (`NotFound`) and an instance of `Parsable` from `Int` tokens (`std.parse`), so from characters or bytes: a number as JSON writes it, the longest such prefix (`1.x` reads `1`, `012` reads `0`), its whole-number parts read with `Parsable Int Int`; the lemmas `render_starts` (`-` or a digit first) and `parse_render` (reading what `render` writes, followed by anything that isn't a digit, `.`, `e` or `E`, gives the number and what followed), proved; not exported: `fixed` (a number with a given count of places) | exists |
| `std.parse` | Checkers | the class `Parsable a t` (`Error`, `parse`): a value of type `a` read from the front of any sequence (`Seq`) of tokens of type `t`, with what is left of it, a suffix and shorter; both types are named at each use (`parse xs Decimal Int`), so one type can be read from several kinds of tokens; a type that may read nothing reports it as an error; the class `Token x t` (`token`, an element read as a token), with an instance for `Int`, so characters and bytes (`Char` and `U8` are `Int`s): `String`, `List Char`, `Bytes`, `List U8`; `suffix` (`rest` is what is left of `xs` after taking elements off its front) and its lemmas `suffix_refl`, `suffix_trans`, `suffix_size`; `consumed r xs` (a success left a shorter suffix: `parse`'s postcondition) and `within r xs` (a suffix, maybe all); combinators, each taking parsers as functions whose types say how much input each is given (no more than the combinator's, or less): `satisfy`, `at_end`, `map`, `both`, `or_else`, `optional`, `many`, `many1`, `sep_by1`, `chain_left`, `complete`, and `fix` (a rule that refers to itself: its body gets the rule as `self`, callable only on less input, so recursive grammars terminate without a proof of their own), with the lemma `fix_unfold` (`fix body xs` is `body xs (\ys -> fix body ys)`: what a proof about a rule made with `fix` unfolds it by, #231) | exists |
| `std.html` | Checkers | `escape`, `entity` (HTML5's named character references, a generated table, #640) | exists (M27) |
| `std.markdown` | Checkers | `Document`, `Block`, `Inline`, `Item`, `Span`, `Target`, `Definition`, `Reference`, `Level` (a heading's level, `1 <= n <= 6`: `Heading` takes only these, #164), `parse`, `parse_with`, `to_html`, `to_html_with`, `label_key`, `language`, `plain` (CommonMark 0.31.2, a port of commonmark.js, #642, #640); the parser has no fuel: each loop's measure is a position that moves on, proved (a link reference definition, an open tag's attributes, a domain's labels, a line's container blocks), or, for emphasis, the tokens and delimiter characters left (#164) | exists (M27) |
| `std.time` | builtin + Checkers | `Instant` (abstract), `Duration` (`ns`), `now`, `since`, `add`, `millis`, `secs`, `sleep`, instances of `Ord` for both and of `Add` for `Duration`, `Unit` (`Nanos`, `Micros`, `Millis`, `Seconds`, `Minutes`, `Hours`) and an instance of `Display` for `Duration` (§8.2, §9.11); not exported: `monotonic` (the clock in nanoseconds) and `sleep_ns`, builtins | exists |
| `std.json` | Checkers | `Json`, `Error`, `ErrorKind`, `parse`, `render`, `depth`, `MAX_DEPTH`, the round-trip lemma `roundtrip`; parsing in two stages, each a parser in `std.parse`'s sense: `tokenize` reads bytes into `Tokens` (`End`; `Stop at pos kind`, bytes that aren't a token or nest deeper than `MAX_DEPTH`, with where they start and where and why reading them failed; `More t rest`, with an instance of `Seq`), each a `Located` (`at`, its first byte's offset, and `kind`, a `JsonToken`: `BeginArray`, `EndArray`, `BeginObject`, `EndObject`, `NameSeparator`, `ValueSeparator`, `StringToken s`, `NumberToken n` read by `Parsable Decimal Int`, `TrueToken`, `FalseToken`, `NullToken`), and `inside ts n` (its positions are in an input of `n` bytes); `instance Parsable Json JsonToken` (built with `fix`; its `Error` is `TokenError`: `left`, the tokens left where it happened, and `TokenErrorKind`: `UnexpectedToken`, `MissingValue`, `MissingKey`, `MissingSeparator`, `RepeatedKey k`), with `Token` instances for `JsonToken` and `Located`; `parse` reports the first error left to right, as one pass would: a builder error where the tokens stop at bytes that aren't a token is the error reading those bytes as what was wanted there gives; the round trip is the two stages' round trips composed (`render`'s bytes are read as its tokens, and the tokens as the value) | exists (M13; proven without `admit`s, M18) |
| `std.path` | Checkers | `join`, `parent`, `name`, `extension` (paths as `String`, `/`-separated) | planned (the tools compute these by hand today) |
| `std.hint` | builtin | `blackbox` (`blackbox x` is `x`, promised as `r == x`, but never a value known when compiling: what a test or a benchmark gives it is computed when the program runs, §8.9) | exists |
| `std.io` | built in + Checkers | `Io` (abstract, covariant: an action, §8.1), `World` (what an action runs on, which only the runtime has), and `instance Monad Io`, its laws axioms; `instance Functor Io`, its laws proved; `IoResult e a` (an action that may fail, a record of an `Io (Result e a)`), `instance Monad (IoResult e)` and `instance Functor (IoResult e)` with their laws proved, `lift`, `from`, `fail`, `catch` (§8.1) | exists |
| `std.system` | — | `System`, `ExitCode`, the authority types | exists |
| `std.terminal` | builtin | each an action (§8.1): `Term`, `print_line`, `eprint_line`, `write`, `write_bytes`, `read_line`, `read_all`, `stdin`, `stdout`, `stderr` | exists |
| `std.files` | builtin | each an action (§8.1) but `within` and `describe`, every path `Bytes` (§13.4): `Fs`, `File`, `IoError`, `Entry` (`name~Bytes`, `dir~Bool`), `read`, `write`, `list`, `create_dirs`, `open`, `create`, `close`, `read_line`, `write_line`, `read_some`, `read_exactly`, `read_rest`, `write_bytes`, `flush`, `within`, `describe` | exists |
| `std.env`, `std.proc` | builtin + Checkers | names, values, paths, programs and arguments as `Bytes` (§13.4): `get`, `executable`; `exec`, `run`, `spawn`, `wait`, `killer`, `kill`, `Child`, `Killer`, `Output`, `Stream`, `Streams`, `Spawned`, `pipe_end` | exist |
| `std.cown`, `std.future`, `std.actor` | builtin + Checkers | `Cown`, `new`; `Future`, `Types`, `futures`, `values`, `ready`, `fork`, `join`; `Actor`, `new`, `send` | exist |

Not in the standard library: formats other than JSON, Markdown and HTML's escaping, networking (`Net` waits for a program that needs it), command-line parsing, and anything else a package can provide.

### 16.4 Packages (#597, #598, #594)

A package is a directory with `checkers.json`, its modules (`a/b.ck` is module `a.b`), and `checkers.lock`, which the build tool writes:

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
| `name` | yes | lower-case letters, digits and `_`, starting with a letter; not `std` |
| `version` | yes | `MAJOR.MINOR.PATCH` |
| `toolchain` | yes | the oldest `ckc` this package works with |
| `dependencies` | no | name → `{ "git": URL, "version": "MAJOR.MINOR.PATCH" }` (the oldest version that works, a tag `vMAJOR.MINOR.PATCH`) or `{ "path": DIR }`; the name is what this package imports it as |

A version, here and in the lock file, is three whole numbers in decimal, each `0` or without leading zeros (`1.01.0` is an error), as [Semantic Versioning §2](https://semver.org/#spec-item-2) requires. An unknown field, a missing required one, or a malformed value is an error with its line and column in `checkers.json`. The lock file (#608):

```json
{
  "json_schema": { "git": "https://github.com/example/json_schema", "version": "1.4.0", "commit": "3f2a9c…" },
  "shared": { "path": "../shared" }
}
```

Minimal version selection: if this package needs `json_schema ≥ 1.2.0` and another dependency needs `≥ 1.4.0`, the build uses 1.4.0, even if 1.9.0 exists ("the highest required versions … are the minimum versions that satisfy all requirements", [Go modules reference](https://go.dev/ref/mod)). Lean's Lake records git dependencies the same way, with a revision per dependency in `lake-manifest.json` ([Lake reference](https://lean-lang.org/doc/reference/4.34.0/Build-Tools-and-Distribution/Lake/)).

`checkers build` in a package: read `checkers.json`, resolve and fetch the dependencies, write `checkers.lock`, then run `ckc build --package json_schema=~/.cache/checkers/packages/json_schema/3f2a9c… --package shared=../shared --uses .=json_schema,shared … main.ck` (#608). With no `.ck` file named, the options before the first other argument (`--threads N`, and every argument starting with `--`) are `ckc`'s, placed before `main.ck`, so one `ckc` doesn't take is its usage error (exit status 2); a program argument starting with `--` needs the file named (`checkers run main.ck --verbose`) (#435).

Inside `json_schema`, its own modules are `validate`, `schema`, …; to this package they are `json_schema.validate`, `json_schema.schema`, and it can import only what its own manifest names (#608).
