# std

The standard library: the package `std`, shipped beside the compiler as source (SPEC §16). A module here is imported as `std.NAME` (`import std.list`); the prelude's types (`Int`, `Nat`, `String`, `List`, `Option`, `Result`, …) are in scope in every module.

Functions with effects take a capability: `Term` for the terminal, `Fs` for files, `Proc` for other programs, `Sched` for concurrency. A program's `main` receives them all in `System`. The standard library's proofs are checked with every program that uses it; its builtins are implemented in the runtime, and its axioms (lemmas whose proof is `__builtin`, facts about those builtins) are trusted like them.

For HTTP/2 header compression, import `std.http.hpack`. The block codec and its round-trip guarantee are illustrated in the [HPACK examples](../tests/hpack/README.md).

## Reading HTTP/2 frames

After consuming the connection preface, start with `reader.initial 16384` from `std.http.h2.reader`. For each received chunk, call `reader.feed`, process `batch.frames` in order, and save `batch.reader` for the next chunk. A size error is terminal. At end of input, `reader.eof` distinguishes a clean boundary from a truncated header or payload and reports the frame's absolute starting offset and missing byte count.

Use `reader.next` to process one frame at a time when a settings change can take effect between frames in the same chunk. Its `Yield` result carries the next cursor and a reader at a frame boundary, where `reader.with_limit` accepts the new limit. The raw frame retains unknown types and flags. Validation of individual frame types belongs to the layer consuming the frames.

The public lemmas `reader.whole_buffer` and `reader.chunk_independence` relate streaming to `frame.read_all` and prove that splitting input preserves emitted frames and all future observations. [Checked examples](../tests/types/http2_reader.ck)
