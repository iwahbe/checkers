# files.ck — the file system. `Fs` is an authority (copied on use); an open
# `File` is a resource (used exactly once, closed explicitly). SPEC §8.3–8.4.
# Everything that is a file is a `File`: an open file, a child's pipe
# (`std.proc`), and the standard streams (`std.terminal`). A path or a name
# is bytes, as the operating system has it: nothing is decoded, so every
# file can be named, and a name given back names its file.
module std.files

import std.core (Bool, Nat, Option, Result, Unit)
import std.collection.list (List)
import std.collection.array (Bytes)
import std.string (String)
import std.io (Io)

# The authority to use the file system (copied on use); part of `System`.
# `within` confines one to a directory.
export abstract enum Fs
# An open file: a resource, used exactly once and closed with `close`.
# Functions that use a `File` give it back for the next use.
export abstract enum File
    __resource
# Why a file operation failed; `describe` says it in words.
export abstract enum IoError

# The contents of the file at `path`.
export fn read path fs -> r : path~Bytes, fs~Fs, r~Io (Result IoError Bytes)
    __builtin

# Write `contents` to the file at `path`, creating it or replacing what
# it held.
export fn write path contents fs -> r : path~Bytes, contents~Bytes, fs~Fs, r~Io (Result IoError Unit)
    __builtin

# An `Fs` that reaches only `dir` and what is inside it: its paths are
# relative to `dir`, and an absolute path or one with `..` fails. It follows
# a symbolic link that stays inside `dir`, and refuses a path whose
# resolution leaves it. It touches nothing itself: each operation through it
# finds `dir` again, whatever directory is there then, and fails if `dir`
# isn't there, isn't a directory, or leads out of `fs`.
export fn within dir fs -> r : dir~Bytes, fs~Fs, r~Fs
    __builtin

# The error in words, as the operating system gives it.
export fn describe e -> s : e~IoError, s~String
    __builtin

# Open the file at `path` for reading.
export fn open path fs -> r : path~Bytes, fs~Fs, r~Io (Result IoError File)
    __builtin

# Open the file at `path` for writing, creating it or emptying it.
export fn create path fs -> r : path~Bytes, fs~Fs, r~Io (Result IoError File)
    __builtin

# Close the file. One open for writing has what is buffered written out
# first; an error doing that, or closing it, is the result. Closing standard
# output's `File` writes out the stream's buffer and leaves the stream open.
# Closing a file open for reading gives `Ok ()`.
export fn close f -> r : f~File, r~Io (Result IoError Unit)
    __builtin

# The next line's bytes, as they are, without its `\n`; `Ok None` only at
# the end, and an error if reading fails. The file comes back either way, to
# be closed.
export fn read_line f -> r : f~File, r~Io (Result IoError (Option Bytes), File)
    __builtin

# Write `s` and a newline. Write errors other than misuse are ignored;
# `write_bytes` reports them.
export fn write_line s f -> r : s~String, f~File, r~Io (Unit, File)
    __builtin

# At most `n` bytes, waiting until at least one is there: empty only at the
# end of the file (or when `n` is 0).
export fn read_some n f -> r : n~Nat, f~File, r~Io (Result IoError Bytes, File)
    __builtin

# `n` bytes, or fewer only if the file ends first.
export fn read_exactly n f -> r : n~Nat, f~File, r~Io (Result IoError Bytes, File)
    __builtin

# Everything up to the end of the file.
export fn read_rest f -> r : f~File, r~Io (Result IoError Bytes, File)
    __builtin

# Write `b`.
export fn write_bytes b f -> r : b~Bytes, f~File, r~Io (Result IoError Unit, File)
    __builtin

# Write out what is buffered now, rather than when the program next waits
# or ends (§13.8): for a reply another program is waiting for.
export fn flush f -> r : f~File, r~Io (Result IoError Unit, File)
    __builtin

# Create the directory `dir` and any of its parents that are missing; a
# directory that already exists is fine.
export fn create_dirs dir fs -> r : dir~Bytes, fs~Fs, r~Io (Result IoError Unit)
    __builtin

# An entry of a directory: its name, as the operating system gives it, and
# whether it is a directory.
export record Entry
    name~Bytes
    dir~Bool

# The entries of a directory, sorted by name, without `.` and `..`.
export fn list dir fs -> r : dir~Bytes, fs~Fs, r~Io (Result IoError (List Entry))
    __builtin
