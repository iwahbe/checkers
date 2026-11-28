# std

The standard library: the package `std`, shipped beside the compiler as source (SPEC §16). A module here is imported as `std.NAME` (`import std.list`); the prelude's types (`Int`, `Nat`, `String`, `List`, `Option`, `Result`, …) are in scope in every module.

Functions with effects take a capability: `Term` for the terminal, `Fs` for files, `Proc` for other programs, `Sched` for concurrency. A program's `main` receives them all in `System`. The standard library's proofs are checked with every program that uses it; its builtins are implemented in the runtime, and its axioms (lemmas whose proof is `__builtin`, facts about those builtins) are trusted like them.

For HTTP/2 header compression, import `std.http.hpack`. The block codec and its round-trip guarantee are illustrated in the [HPACK examples](../tests/hpack/README.md).

## Reading HTTP/2 frames

After consuming the connection preface, start with `reader.initial 16384` from `std.http.h2.reader`. For each received chunk, call `reader.feed`, process `batch.frames` in order, and save `batch.reader` for the next chunk. A size error is terminal. At end of input, `reader.eof` distinguishes a clean boundary from a truncated header or payload and reports the frame's absolute starting offset and missing byte count.

Use `reader.next` to process one frame at a time when a settings change can take effect between frames in the same chunk. Its `Yield` result carries the next cursor and a reader at a frame boundary, where `reader.with_limit` accepts the new limit. The raw frame retains unknown types and flags. Pass each complete frame to `payload.decode` from `std.http.h2.payload` for structural validation.

The public lemmas `reader.whole_buffer` and `reader.chunk_independence` relate streaming to `frame.read_all` and prove that splitting input preserves emitted frames and all future observations. [Checked examples](../tests/types/http2_reader.ck)

The payload decoder returns a `Body f` indexed by the original frame or a `Fault` with its connection or stream error scope. Its contract guarantees success exactly when `payload.layout_fault f` is `None`. DATA and field-block fragments carry their exact byte slice and padding boundaries. `payload.region_octet` relates any fragment octet to its position in the frame. SETTINGS entries are accessible in wire order with `payload.setting_at`, including duplicates and unrecognized IDs. The caller applies settings and enforces stream state and CONTINUATION sequencing. [Checked examples](../tests/types/http2_payload.ck)
