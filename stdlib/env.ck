# env.ck — the environment the program was started in (SPEC §8.1). Names,
# values and paths are bytes, as the operating system has them (§13.4).
module std.env

import std.core (Option)
import std.collection.array (Bytes)
import std.io (Io)
import std.system (Env)

# An environment variable's value, if it is set: its bytes as the operating
# system gives them, decoded by no one (`string.from_utf8` gives the text). A
# name that can't be set (empty, or with `=` or a zero byte) is never set.
export fn get name e -> r : name~Bytes, e~Env, r~Io (Option Bytes)
    __builtin

# The path of the running program, if the operating system says: its bytes,
# as the operating system gives them.
export fn executable e -> r : e~Env, r~Io (Option Bytes)
    __builtin
