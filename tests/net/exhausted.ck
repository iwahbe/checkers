# Running out of descriptors is an error a program handles: connect and
# accept, keeping every connection open, until one of them gives
# `Exhausted`; then close them all and carry on.
module exhausted

import std.system (System, ExitCode, Success, Failure, Net)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.net
import std.net (Accepted, Conn, Listener, NetError, SocketAddr, LISTEN_DEFAULTS, LOOPBACK_V4)
import std.string (debug)

partial fn close_all cs -> r : cs~List Conn, r~Io Unit
    match cs
        []        -> pure ()
        c :: rest ->
            do
                _ <- net.close c
                close_all rest

# Open connections to `a`, accepted from `l`, until one fails: the error,
# the listener, and every connection still open.
partial fn fill a l nw open -> r : a~SocketAddr, l~Listener, nw~Net, open~List Conn,
                                   r~Io (NetError, Listener, List Conn)
    do
        got <- net.connect a None nw
        match got
            Err e ->
                pure (e, l, open)
            Ok c  ->
                do
                    (taken, l) <- net.accept l
                    match taken
                        Ok (Accepted s _) -> fill a l nw (s :: c :: open)
                        Err e             -> pure (e, l, c :: open)

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, net = n } = sys
    do
        listening <- net.listen (SocketAddr LOOPBACK_V4 0) LISTEN_DEFAULTS n
        match listening
            Err e ->
                do
                    terminal.print_line (net.describe e) term
                    pure (Failure 1)
            Ok l  ->
                do
                    (a, l) <- net.local l
                    (e, l, open) <- fill a l n []
                    terminal.print_line ("stopped by: " ++ debug e) term
                    close_all open
                    (e, l, open) <- fill a l n []
                    terminal.print_line ("again, stopped by: " ++ debug e) term
                    close_all open
                    _ <- net.close_listener l
                    terminal.print_line "still running" term
                    pure Success
