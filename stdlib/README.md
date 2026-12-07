# std

The standard library: the package `std`, shipped beside the compiler as source (SPEC §16). A module here is imported as `std.NAME` (`import std.list`); the prelude's types (`Int`, `Nat`, `String`, `List`, `Option`, `Result`, …) and classes (`Ord`, `Functor`, `Applicative` and `Monad` from `std.monad`, …) are in scope in every module.

Every function is a function: those with effects give an action, an `Io a` (`std.io`), which only the runtime runs; actions are joined in `do` blocks. Building one takes a capability: `Term` for the terminal, `Fs` for files, `Proc` for other programs, `Sched` for concurrency. A program's `main` receives them all in `System`, and gives the action the program runs. The standard library's proofs are checked with every program that uses it; its builtins are implemented in the runtime, and its axioms (lemmas whose proof is `__builtin`: facts about those builtins, and `std.monad`'s function extensionality) are trusted like them.
