# log.ck — concurrency with cowns and `when` (SPEC §8.5).
#
# Behaviours that share a cown run in the order they were scheduled
# (causal order), never at the same time, and can't deadlock.

module log

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.cown
import std.cown (Cown, Sched)
import std.string (format)

# The invariant lives in the type: every behaviour that touches the log must
# hand back a list of at most 100 entries.
type Log = entries~List String, len entries <= 100

fn append msg entries -> out : msg~String, entries~Log, out~Log
    if len entries < 100 then msg :: entries else entries

# A cown's type says what it holds; here, a `Log`.
fn new_log sched -> c : sched~Sched, c~Io (Cown Log)
    cown.new [] sched

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { sched, term } = sys
    do
        log <- new_log sched
        dropped <- cown.new 0 sched
        when l = log using sched
            pure (append "started" l)
        when l = log, d = dropped using sched              # holds both cowns at once
            let full = len l == 100
            do
                terminal.print_line format"log has {len l} entries" term
                pure (append "checked" l, if full then d + 1 else d)
        pure Success
