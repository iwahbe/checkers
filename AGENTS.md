# Working on Checkers

- **SPEC.md is the source of truth.** Change the spec before the code whenever behavior changes. Record every language decision as a GitHub issue (SPEC §0). Ian decides, and merging a pull request accepts what it decides: no `(proposed)` markers in a pull request (SPEC, docs, tests); list its open choices in its description for Ian to review.
- **`Part of #N` is only for a pull request that doesn't finish the issue** (SPEC §0). Don't write it to keep CI green: a pull request that finishes a proposal says `Closes #N` or `Fixes #N` even before Ian accepts it, and its red `accepted proposals` check is intended.
- **Ian does not read the implementation.** He reviews the spec, examples, and compiler output. Error messages are part of the product: precise span, plain message, a `help:` line when there is an obvious fix. Nothing a Checkers user reads cites a decision (`#N`): compiler messages, the standard library, examples, `README.md` and `site/`.
- **Issue workflow (SPEC §12):** a report is "found X, expected Y" with a `.ck` snippet. First add it as a golden test showing the expected output (`tests/parse/`, `tests/check/`, `tests/types/` for type errors, `tests/stage/` for staged code, `tests/run/` for program behaviour, §13.6; `tests/stress/` for results every multi-threaded schedule must give, §13.5), then fix, then `cargo test`. `ckc check --json` cases in `tests/json/`, `ckc complete` cases in `tests/complete/` (`‸` marks the cursor), language server sessions in `tests/lsp/` (§15.5). Tools written in Checkers (`tools/`, #586): formatter cases in `tests/fmt/`, `checkers` commands in `tests/tool/`, `ckc doc`/`checkers doc`/`checkers site` in `tests/doc/` (a package directory, or a site with `index.md`).
- **Issue labels.** An agent that files a bug adds the `bug` label (a language decision takes `proposal`, SPEC §0). An agent that begins work on an issue first checks it isn't already `claimed`, then adds the `claimed` label and comments `Claimed by <its Claude Code session URL>`; if it stops without finishing, it removes the label. A daily scheduled task removes `claimed` from issues whose claiming session is archived and adds missing `bug` labels.
- A golden test is the smallest program that shows the behaviour, fully abstracted from the report it came from: names say what is being tested (`walk`, `by_let`), not what the original program did (`digits`), and anything the behaviour doesn't need (types, helpers, library calls) is gone. Check that it still fails without the fix.
- `UPDATE_GOLDEN=1 cargo test --test golden` rewrites `.out` files. Read every changed `.out` before committing; never accept output you haven't checked.
- Each golden case is a test of its own, named by its file under `tests/` without the extension (`types/fun_eq_domain`, `run/size`, `doc/literate`; the others' names are listed at the top of `tests/golden.rs`), so the standard test arguments work: `cargo test --release --test golden -- types/fun_eq` runs the cases whose names contain it, including `formatted/tests/types/fun_eq….ck`, which build `checkers` (add `--skip formatted/` to leave them out); `--exact`, `--skip`, `--list` and `--test-threads` (default: one per core) too. With a filter, `UPDATE_GOLDEN=1` rewrites only the selected cases' `.out` files. `checkers` is built once per run, only if a selected case needs it.
- `examples/*.ck` must check with zero diagnostics (enforced by the golden test). `tools/checkers.ck` too.
- `bench/*.ck` must check with zero diagnostics too (enforced by the golden test), so the benchmarks keep up with the language.
- Two programs (#586, #587): `ckc`, the compiler (Rust, this crate's binary), and `checkers`, the build tool (Checkers, `tools/checkers.ck`, built with `ckc build tools/checkers.ck -o checkers`). The golden tests build `checkers` themselves. `.ck` files in `tools/`, `examples/`, `bench/`, `stdlib/` and `tests/{types,run,stage,stress}` must be formatted (`checkers fmt`); after reformatting, regenerate and read the `.out` files whose spans moved.
- Keep `cargo clippy` clean. No new dependencies without a reason in the commit message.
- All evaluation is native code (#555, SPEC §14): programs `ckc build` writes, closed lemmas (SPEC §7.2), and compile-time values in staging (in memory). There is no interpreter. `ckc` doesn't run programs: `checkers run` builds with `ckc build` and runs the executable (§15.1, #1405). Builtins are implemented in `rt/src/builtins/<module>.rs`; each file's `TABLE` names them, and SPEC §16.3 must list every one (`tests/std.rs` checks).
- `CHECKERS_NATIVE_DUMP=1 ckc build …` prints native code's first-order form with its reference counting, and each operation on known values kept to run, and why (`CHECKERS_NATIVE_DUMP=f,g`: only the functions named `f` or `g`, and their copies); `CHECKERS_RESIDUAL_CHECK=1` reports any other such operation as a compiler bug (the golden tests set it; `CHECKERS_NO_FOLD=1` turns folding off); `CHECKERS_RC_CHECK=1` reports objects still live at exit (only constants' values should be). `CHECKERS_CODE_SIZE=1` prints each function's size as Cranelift gets it (`code size: N name`, in instructions; `tests/code_size.rs` measures code size with it). `CHECKERS_ALLOCATED=1` prints the bytes of memory a program's objects were given, new or grown (exact with `CHECKERS_THREADS=1`; `tests/tailrec_scaling.rs` measures work with it, not time). `CHECKERS_RC_ATOMICS=1`, set when compiling and running, prints how many atomic updates of reference counts a program made (`tests/rc_atomics.rs` measures with it). `CHECKERS_KNOWN_TRACE=1` prints each known value native code computes for the type checker, or folding computes (`…, folded`), rather than reuses from `.checkers/known/`. `CHECKERS_PHASE_TIME=1` prints each phase's time (types, doc comments, lemmas, proofs) for each file checked, a doc comment's example too; for `build`, each step of code generation too (`src/phase.rs`: a phase inside another stops the outer one's clock), or `unchanged` for a build reused. `ckc build` keeps each program in `.checkers/programs/` and reuse it while every input recorded in `.checkers/builds/` is unchanged (`src/build_cache.rs`, SPEC §15.1; `tests/build_cache.rs`); every file a build reads, looks for or lists goes through `overlay` so it is recorded. Each function's machine code is kept in `.checkers/code/` (`src/code_cache.rs`, one pack per program and mode) and reused while the Cranelift code it was compiled from (its callees and data numbered by first use) and the build's key are unchanged; `CHECKERS_COMPILED=1` prints how many functions Cranelift compiled (`functions compiled: N of M`; `tests/build_cache.rs` counts them with it). `CHECKERS_VERIFY_NATIVE=1` turns on Cranelift's IR verifier (the golden tests set it; off for users). `CHECKERS_ELAB_TIME=1` prints each module's elaboration time (to find what makes the types phase slow; `valgrind --tool=callgrind` on `ckc check --json` for where). `CHECKERS_RC_STEPS=1` prints, for each batch of functions given reference counting, the nodes of code that pass visited (`tests/rc_scaling.rs` measures its work with it, not time). `CHECKERS_SPEC_STEPS=1` prints, for a program built, the copies specialization looked at while deciding which copies to make (`tests/spec_scaling.rs` measures unrolling's work with it, not time). `CHECKERS_PEAK_HEAP=1` prints the most heap `ckc` held at once, in bytes, exact and the same in every run (`tests/scaling.rs` measures memory with it, not the peak resident memory, which moves in the allocator's steps). `CHECKERS_SMT_DUMP=1 ckc check …` prints every SMT query; `CHECKERS_SMT_TIME=1` prints each query Z3 answered with its time, size, answer, work limit and the work it used (to find a slow proof; #639 measured with it). Z3's answers are cached in `.checkers/` beside the checked file (#591; gitignored); `--no-cache` or `CHECKERS_NO_CACHE=1` turns that off (the golden tests do); `CHECKERS_CACHE_STATS=1` prints, on standard error, how many answers came from the cache and how many modules were verified before (`tests/cache.rs` reads it). `CHECKERS_STD_CACHE=DIR` (for the tests only, never described to users) keeps the standard library's verified modules and Z3's answers to its queries in `DIR`, with `--no-cache` too: the golden runner gives one directory to every `ckc` it starts, so std is proved once per run while each case's own modules are proved from scratch. A program's imports, once loaded and elaborated, are kept in `.checkers/elab/` (#1401, `src/elab/kept.rs`) and reused while their texts are unchanged; `CHECKERS_ELAB_ROUNDTRIP=1` (for the tests only, set by the golden runner) checks every file from that state written and read back, so the golden outputs are also what reusing it gives. Every field of `Elab` (and of what it holds) is written by `crate::persist`, listed in `persist_struct!`/`persist_enum!`: a field added is a compile error until it is listed there. Z3 runs with a work limit, not a timeout (#602: `RLIMIT`, `QUICK_RLIMIT`, and `FIRST_RLIMIT` tried first, #639, in src/verify/mod.rs): if a new proof needs more, measure before raising it.
- Z3 is linked in (crate `z3-sys`, feature `vendored`, #542): a clean build compiles Z3 from source (needs CMake and a C++ compiler; slow, once). For quicker development builds against an installed libz3: `Z3_LIBRARY_PATH_OVERRIDE=<dir> LD_LIBRARY_PATH=<dir> CARGO_TARGET_DIR=target-dyn cargo test --no-default-features` (the `z3-solver` pip package, version 5.3.3, ships a matching `libz3.so`). On macOS use `DYLD_LIBRARY_PATH` instead of `LD_LIBRARY_PATH`, and set `Z3_NO_PKG_CONFIG=1` so a Homebrew Z3 isn't found first; `ckc` warns when the Z3 it runs with isn't the pinned release.
- **Solved unknowns are released (#1471).** The walk that writes the elaborator's state (`crate::persist`) also finds the unknowns it still refers to (`W::marking`, `Elab::release_metas`): once the imports are loaded, once the program is elaborated, and before the state is kept, every other unknown is `Released`, and using one after is an internal error. So nothing outside `Elab` may hold an unknown across those points. `CHECKERS_UNKNOWNS=1` prints, after each release, how many unknowns were made and how many solutions are still held (`tests/scaling.rs` counts them with it).
- **A diagnostic names and places things one way (#888).** A declaration is named through a mark: `Elab::named_def`, `named_ty`, `named_con`, `named_sym`, or a type or term shown with `show_marked`/`show_val`; never its plain `name`. Filing (`Elab::finish`) then tells apart two of one name, locals and unknowns too, as the module refers to each, with labels where needed (§6 rule 8), and hides another package's private ones (rule 9). Another place is a label (`with_secondary`, `with_secondary_in` for another module), never "line N" or "at its use" in a message or note. A name written in the source, or one the diagnostic's own wording uses, is marked too: `src_marked` or `mark_written` (resolved when filed, so a declaration not registered yet is found), `text_kept` for a text quoted from another module later, `std_named` for the standard library's (`List` in "like `List`"), `head_shown` for an instance's head, `prelude_example` for an example (`x~own a`). A quoted text's locals are marked too, as locals (`Marked::Local`), so they are told from a declaration of their name. The golden tests fail on a name given without a mark anywhere in a backquoted text (`CHECKERS_NAME_CHECK=1` reports them from `ckc`).
- Diagnostic codes: `E0001`–`E0099` lexer/layout, `E0100`–`E0199` parser, `E0200`–`E0299` names and types, `E0300`–`E0349` termination, `E0350`–`E0399` declarations (positivity, signatures), `E0400`–`E0449` usage (`own`/`ghost`), `E0450`–`E0499` proofs, `W001`–`W003` naming (§9.7), `W010`–`W019` usage (`W010`: redundant `own`; `W011`: a `match` on `Seq.uncons`), `W020`–`W029` unused code and unreachable branches (#633), `W030`–`W039` documentation (#642). Never reuse a code for a different meaning (E0107, E0111, E0113, E0114, E0116, E0117, E0211, E0224, E0230, E0231, E0232, E0233, E0234, E0245, E0264, E0270, E0271, E0272, E0288, E0298, E0409, E0453 and E0458 are retired).
- The standard library is the package `std` (#603): `stdlib/x.ck` is module `std.x`, read from disk at each check, so editing it needs no rebuild. `ckc` looks in `CHECKERS_STD`, else `<ckc's dir>/../lib/checkers/std`, else this tree's `stdlib/`. Its proofs and `check`s run with every program that loads it (#594). A function body consisting of `__builtin` (allowed only in `std`) is a primitive implemented in Rust; E0361 if the runtime lacks it.

## Layout

```
src/source.rs        spans, line/column lookup
src/diag.rs          diagnostics and rendering: a primary place and labelled others (`Label`), in its file or another (#888)
src/json.rs          JSON strings out, the overlay map in (§15.5)
src/pvec.rs          persistent vectors: a copy shares the elements, so a closure's environment (`Env`) and a context kept for later (`Cx`) cost nothing to keep
src/pmap.rs          persistent maps (a treap): a copy shares the entries; how many locals of `Cx` have each name
src/overlay.rs       unsaved files: every source read goes through `overlay::read` (`--overlay`, #601); what a build read, recorded
src/build_cache.rs   builds kept in `.checkers/programs/`, reused while every input recorded in `.checkers/builds/` is unchanged (§15.1)
src/phase.rs         `CHECKERS_PHASE_TIME`: each phase's own time
src/syntax/lexer.rs  characters → tokens → logical lines (INDENT/DEDENT), §9.1
src/syntax/parser.rs recursive descent for §9.2
src/syntax/ast.rs    surface AST
src/syntax/print.rs  S-expression dump used by `ckc parse` and golden tests
src/lint.rs          naming warnings (#514)
src/core.rs          core terms and values (their traversals: `any_sub`, `map_sub`, `head`, `spine`), evaluation (NbE), lazy unfolding, unification, printing
src/elab/mod.rs      elaborator state, metas, deferred operator constraints (#528)
src/elab/decls.rs    imports, declarations, positivity, signatures (auto-binding, #504)
src/elab/expr.rs     bidirectional checking of expressions, blocks, `try`, `when`
src/elab/pattern.rs  `match` → case trees, exhaustiveness witnesses
src/elab/index.rs    names for tools: each use, its definition, kind and hover text (`--json`, #601); `ckc index`, a package's (#648)
src/elab/join.rs     the join of types (§7.5): an inferred `if`'s or `match`'s branches, values deciding a type parameter; refinements by disjunction, preconditions under path conditions
src/elab/interval.rs arithmetic keeps constant bounds: ranges as anonymous refinements, joined branches, their array layouts (#616)
src/known.rs         values known at compile time as graphs: hash-consed nodes, walked by loops, never recursion (§8.9); `Tm::Known`, `Val::Known`
src/persist.rs       values written to bytes and read back, sharing kept (`Rc`, `Arc` written once): what `.checkers/elab/` holds
src/elab/kept.rs     the elaborator's state once a program's imports are loaded, kept across builds in `.checkers/elab/` after each place a change can begin (#1401)
src/known_cache.rs   known values kept across builds in `.checkers/known/`, the type checker's (its own evaluation's, `force_kept`, and native code's for it) and folding's: keys over every definition and type a computation can reach (a specialized copy by its source and the arguments put in), values written with names (§8.9)
src/range.rs         constant bounds of integers and their arithmetic: the elaborator's intervals (#616), native code's bounds from signatures (§14)
src/elab/refine.rs   refinements inside types: inline and function-type refinements, implication, variance, E0262 (#554, #576, #575, #580, #579, #578, #583)
src/elab/tyeq.rs     type equations `A == B` (#209): wanted at uses (E0294), given in bodies and `match` arms (classes, representatives), impossible cases
src/elab/cowns.rs    a `when`'s cowns differ (§8.5): the obligation, types that differ for every instantiation; new cowns from calls (§7.1)
src/elab/qualify.rs  filing a diagnostic (`Elab::finish`, the one way every diagnostic is filed: places mapped to the source, labels' files, names); names in diagnostics: two declarations (or locals) of one name told apart, as the module refers to each (§6 rule 8); another package's private declarations never named (§6 rule 9)
src/elab/effects.rs  calls with effects (§7.1): given a capability or a `Sched`, each a value of its own to the prover (`Prim::Effect`); builtins never run when compiling (those with effects, `std.hint.blackbox`)
src/elab/errors.rs   declarations with errors, and what mentions one: set aside (§12 *Past errors*), never compiled or run
src/elab/eq.rs       `==` never compares functions: in compiled code, and through type parameters (#614)
src/elab/descr.rs    showing values by type (#170): which type parameters get descriptors, closed over calls; E0293
src/doc.rs           `ckc doc FILE`: a module's exported declarations and descriptions as JSON lines (§15.6, #623)
src/elab/termination.rs  structural recursion over call-graph SCCs (§5.3)
src/elab/testing.rs  `test` declarations (§17): inputs that can be made (E0378), runnable preconditions (E0379), a postcondition (E0380) a run can check (E0381)
src/elab/making.rs   how a test's inputs are made (§17.2): a maker for each type an input holds, planned from the declarations; the check (E0378) and `ckc build --tests` follow the same plan
src/elab/remade.rs   which parameters a type remakes (`Nest a` with a field `Nest (List a)`): its maker takes them when it runs, so makers are finitely many
src/elab/test_build.rs `ckc build --tests`: a generator for each input type, from its structure, as core terms; each test's inputs, shown, run; its key
src/elab/settle.rs   a module's own functions proved on demand, so their values are known in it (§8.9); the proofs phase reuses those proofs
src/literate.rs      doc comments' links and code blocks: W030–W033, their index and completion (#642 e, f)
src/elab/unused.rs   unused declarations, constructors and fields: references marked from the roots (#633)
src/elab/order.rs   declaration order by dependencies, cycles (#557); strongly connected components (`sccs`, termination's too)
src/elab/stdlib.rs   finding and loading the standard library from disk (#603), program modules from `a/b.ck` (#548), packages' modules (#608)
src/usage.rs         `own`/`ghost` usage (QTT multiplicities)
src/stage.rs         `ckc stage` (§8.9): each function as native code compiles it, what is known computed; copies named by the values put in
src/native/ir.rs     erasure: core terms → runtime code (§13.1); a one-field type is its field, type arguments' layouts or descriptors (#170)
src/native/inline.rs small functions inlined at their calls; a `match` on one's result pushed into branches, resolved at constructors; `Ir::At` names the code's definition; an optimization (§14)
src/native/spec.rs   specialization: copies for known dictionaries, functions and values; recursion unrolled where the known values show it ends (§8.9 *Unrolling*, §14)
src/native/fold.rs   maximal partial evaluation (§8.9): each function's code folded after inlining; operations kept, and why; the check (`CHECKERS_RESIDUAL_CHECK=1`)
src/native/lower.rs  closure conversion: runtime code → first-order functions (§14)
src/native/once.rs   a function called from one place only put there, whatever its size: a whole program's first-order code, before `tailrec`; an optimization (§14)
src/native/tailrec.rs recursion made tail recursion before reference counting: `f.dps` (a constructor around the call), `f.acc` (`+`, `*` after it; `++` after it, accumulated as the type's `++` copies: a list in front, other pieces in a list appended at once); an optimization (§14)
src/native/wide.rs   128-bit arithmetic in generated code: multiplication's overflow, Euclidean division from 64-bit divisions (§14)
src/native/rc.rs     reference counting, Perceus style: dup/drop, borrowing, reuse (#567)
src/native/codegen.rs first-order code → Cranelift (JIT and object files)
src/native/eval.rs   compile-time evaluation: closed lemmas and staging, one in-memory module per program (#555)
src/native/mod.rs    `ckc build` (link with libcheckers_rt.a); in memory only for compile-time evaluation (`eval`)
rt/src/              runtime crate checkers_rt: words and objects, format, I/O, lock-free scheduler (#563), entry
rt/src/builtins/     the standard library's builtins, one file per module (§16.1)
rt/src/array.rs      arrays (#624): `K_ARRAY` objects laid out by element (words, or packed 1/2/4/8 bytes); an `Array U8` is a bytes object
rt/src/desc.rs       type descriptors (#170): what a type argument's word says, field types from the program descriptor
rt/src/fiber.rs      a stack per behaviour, the switch, parking, `blocking` (M16, #607; x86-64 Linux, ARM64, #619)
rt/src/poll.rs       epoll (Linux) or kqueue (macOS): our ends of child pipes wait without a thread
rt/src/blocking.rs   threads for calls that can't be polled
src/verify/mod.rs    prover driver: in-process Z3, diagnostics, counterexamples (§7)
src/verify/smt.rs    obligations → SMT-LIB: sorts, datatypes, reflected functions, postconditions
stdlib/*.ck          standard library, the package `std` (`stdlib/json.ck` is `std.json`)
stdlib/testing.ck    what a program of tests is made of (§17): choices, generators, shrinking, its `main`
stdlib/markdown.ck   CommonMark 0.31.2 → syntax tree (with spans) and HTML, a port of commonmark.js (#640); `tests/commonmark/` runs the spec's 652 examples
scripts/tables.py    writes the Unicode and HTML entity tables into stdlib/char.ck, string.ck, html.ck (#640)
scripts/package.sh   lays out a release package (`bin/`, `lib/checkers/std`, `lib/checkers/libcheckers_rt.a`): the release workflow's and tests/package.rs's one layout
scripts/package_smoke.sh a package on its own (no source tree, a bare PATH) builds and runs a program and runs `checkers test`
tools/checkers.ck    `checkers`, the build tool, in Checkers (#586): passes compiler commands to `ckc`; `fmt`
tools/fmt.ck         `checkers fmt`: files, --check, standard input (§15.4)
tools/lsp.ck         `checkers lsp`, the language server (§15.5, #601): checks as child processes, phases, hover, definition, references, tokens; answers wait for the index of the text asked about (#622)
tools/tests.ck       `checkers test` (§15.7): builds each module's tests, runs each in a process of its own, keeps passes and failures in `.checkers/test/`
tools/ck/regex.ck    regular expressions for `checkers test --run`
tools/ck/duration.ck durations, as Go writes them (`1h30m`): every duration `checkers` takes
tools/doc.ck         `checkers doc` (a package's documentation) and `checkers site` (the site in `site/`, llms.txt), as Markdown and HTML (§15.6, #623)
tools/ck/literate.ck those pages: std.markdown, `[name]` links, code blocks compiled and run by `ckc`, highlighting, tables (#642)
tools/ck/jsonrpc.ck  LSP messages: framing, JSON helpers
tools/ck/text.ck     lines, byte and UTF-16 columns, `file:` URIs; the tools' string and path helpers
tools/ck/manifest.ck reading checkers.json and checkers.lock (§16.4)
tools/ck/packages.ck dependencies: path and git, minimal version selection, lock, `--package`/`--uses` (#608)
tools/ck/syntax.ck   the formatter's lexer and layout pass: lines, logical lines, blocks (#588, #590)
tools/ck/format.ck   the formatter: spacing, indentation, alignment, blank lines, comments (#584, #585)
site/*.md            the language's site: home, tour, install, documentation (every sample checks; deployed by .github/workflows/pages.yml)
tests/packages.rs    packages end to end with local git repositories (M14)
tests/parking.rs     waiting behaviours hold no thread, at several thread counts (M16)
tests/stdin.rs       standard input that fails to read: `terminal.read_line` gives the error
tests/args.rs        command-line arguments that aren't UTF-8: a program gets their bytes, `ckc`'s own are an error
tests/scaling.rs     checking time and memory grow with the program, not its square: long operator chains, long `let` chains
tests/rc_scaling.rs  reference counting's work grows with the code, not its square: nested `match`es reusing cells, chains of borrowing calls
tests/rc_atomics.rs  no atomic count updates for static data, nor for a cell no one else holds whose fields a `match` takes (`CHECKERS_RC_ATOMICS`)
tests/test_cache.rs  `checkers test` keeps passes until what they depend on changes, tries a failure's case first
tests/tailrec_scaling.rs `++` after a recursive call (`f.acc`) runs in time linear in the result: strings, bytes, arrays, lists
tests/deep_values.rs a false closed lemma shows a value nested a million deep (its golden output would be megabytes)
tests/package.rs     the release package, laid out by scripts/package.sh, builds and runs programs on its own (scripts/package_smoke.sh); without its runtime library it can't
tests/std.rs         standard library on disk: `CHECKERS_STD`, edits without rebuilding, E0223/E0361, §16.3 lists every builtin
tests/golden.rs      golden test runner (tests/parse, check, types, stage, run, stress, fmt, tool, doc; examples; tools; repository formatting)
```
