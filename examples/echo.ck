# echo.ck — a TCP server that answers each line a client sends with the
# same line. Shows `std.net`: a listener and its connections are resources,
# `accept` waits without holding a thread, each connection is served by a
# behaviour of its own, and a deadline bounds how long a client may take.
# Run it with a port (`checkers run examples/echo.ck 7000`), then connect with
# `nc 127.0.0.1 7000`.

module echo

import std.system (System, ExitCode, Success, Failure, Clock)
import std.io (Io)
import std.cown (Sched)
import std.future
import std.terminal
import std.terminal (Term)
import std.net
import std.net (Accepted, Conn, Deadlines, Listener, SocketAddr, LISTEN_DEFAULTS, LOOPBACK_V4)
import std.time
import std.bytes
import std.string (display)
import std.parse (Parsable)

# The most a line may hold, and how long a client has to send each one.
let MAX_LINE = 8192
let LINE_TIME = time.secs 30

# Take connections one at a time, each served by a behaviour of its own, so
# the loop goes straight back to `accept`. Out of descriptors, it backs off
# and keeps serving; stopped from elsewhere, it closes the listener.
partial fn serve l clock sched term -> r : l~Listener, clock~Clock, sched~Sched, term~Term, r~Io Unit
    do
        (got, l) <- net.accept l
        match got
            Ok (Accepted conn peer) ->
                do
                    terminal.print_line ("connection from " ++ display peer []) term
                    _ <- future.fork sched (echo conn b"" clock)
                    serve l clock sched term
            Err Exhausted           ->
                do
                    time.sleep clock (time.millis 10)
                    serve l clock sched term
            Err Stopped             ->
                do
                    _ <- net.close_listener l
                    pure ()
            Err _                   -> serve l clock sched term

# Answer each line of `c`, `got` being what was read past the last one,
# until the client finishes sending, takes too long, or goes away.
partial fn echo c got clock -> r : c~Conn, got~Bytes, clock~Clock, r~Io Unit
    do
        start <- time.now clock
        let c = net.with_deadlines (Deadlines (Some (time.add start LINE_TIME)) None) c
        (line, c) <- read_until '\n' MAX_LINE got c
        match line
            Ok (Some (head, rest)) ->
                do
                    (sent, c) <- net.write head c
                    match sent
                        Ok () -> echo c rest clock
                        Err _ ->
                            do
                                _ <- net.close c
                                pure ()
            _                      ->
                do
                    _ <- net.close c
                    pure ()

# Read until `stop` appears, at most `max` bytes: the bytes up to and
# including it, and what was read past it. `None` if the client finished
# sending first, or sent `max` bytes without it.
partial fn read_until stop max got c -> r : stop~U8, max~Nat, got~Bytes, c~Conn,
                                            r~Io (Result net.NetError (Option (Bytes, Bytes)), Conn)
    match find stop got 0
        Some i -> pure (Ok (Some (bytes.slice got 0 (i + 1), bytes.slice got (i + 1) (len got))), c)
        None   ->
            if len got >= max
                pure (Ok None, c)
            else
                do
                    (chunk, c) <- net.read_some 4096 c
                    match chunk
                        Ok b  -> if len b == 0 then pure (Ok None, c) else read_until stop max (got ++ b) c
                        Err e -> pure (Err e, c)

# The first index of `x` in `b` from `i` on.
fn find x b i -> r : x~U8, b~Bytes, i~Nat, i <= len b, r~Option (k~Nat, k < len b)
    decreasing len b - i
    if i >= len b then None else if b[i] == x then Some i else find x b (i + 1)

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, net = n, clock, sched } = sys
    let port = match args
        [p] ->
            match Parsable.parse p Int Int
                Ok (k, rest) -> if len rest == 0 and k > 0 and k < 65536 then k else 7000
                Err _        -> 7000
        _   -> 7000
    do
        listening <- net.listen (SocketAddr LOOPBACK_V4 port) LISTEN_DEFAULTS n
        match listening
            Ok l  ->
                do
                    terminal.print_line ("listening on port " ++ display port []) term
                    serve l clock sched term
                    pure Success
            Err e ->
                do
                    terminal.eprint_line ("can't listen: " ++ net.describe e) term
                    pure (Failure 1)
