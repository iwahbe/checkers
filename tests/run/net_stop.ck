# A `Stopper` ends a wait from another behaviour: an `accept` waiting for a
# connection that never comes, and a read waiting for bytes that never come,
# give `Stopped`, and so does every later one. The owner still closes the
# socket. Connecting where nothing listens is `Refused`.
module net_stop

import std.future
import std.cown (Sched)
import std.system (System, ExitCode, Success, Failure, Clock)
import std.io (Io)
import std.terminal
import std.net
import std.net (Accepted, NetError, SocketAddr, Stopper, LISTEN_DEFAULTS, LOOPBACK_V4)
import std.terminal (Term)
import std.time (sleep, millis)
import std.string (debug)

# Stop `s` once the behaviour that owns its socket is waiting.
fn later clock s -> r : clock~Clock, s~Stopper, r~Io Unit
    do
        sleep clock (millis 50)
        net.stop s

# A read on a connection `c` accepted from `l`, stopped from elsewhere.
partial fn stopped_read l c clock sched term -> r : l~net.Listener, c~net.Conn, clock~Clock, sched~Sched, term~Term,
                                                    r~Io net.Listener
    do
        (got, l) <- net.accept l
        match got
            Err e             ->
                do
                    terminal.print_line ("accept: " ++ debug e) term
                    net.close c
                    pure l
            Ok (Accepted s _) ->
                do
                    (s, stopper) <- net.conn_stopper s
                    stopping <- future.fork sched (later clock stopper)
                    (read, s) <- net.read_some 10 s
                    terminal.print_line ("read: " ++ debug read) term
                    future.join stopping
                    (sent, s) <- net.write b"x" s
                    terminal.print_line ("write: " ++ debug sent) term
                    net.close s
                    net.close c
                    pure l

# What `accept` gave.
fn report what got term -> r : what~String, got~Result NetError Accepted, term~Term, r~Io Unit
    match got
        Ok (Accepted c _) ->
            do
                terminal.print_line (what ++ ": a connection") term
                net.close c
                pure ()
        Err e             -> terminal.print_line (what ++ ": " ++ debug e) term

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, net = n, clock, sched } = sys
    do
        listening <- net.listen (SocketAddr LOOPBACK_V4 0) LISTEN_DEFAULTS n
        match listening
            Err e -> do
                terminal.print_line (net.describe e) term
                pure (Failure 1)
            Ok l  ->
                do
                    (addr, l) <- net.local l
                    connected <- net.connect addr None n
                    l <- match connected
                        Ok c  -> stopped_read l c clock sched term
                        Err e ->
                            do
                                terminal.print_line ("connect: " ++ debug e) term
                                pure l
                    (l, s) <- net.stopper l
                    stopping <- future.fork sched (later clock s)
                    (got, l) <- net.accept l
                    report "accept" got term
                    future.join stopping
                    (got, l) <- net.accept l
                    report "accept again" got term
                    closed <- net.close_listener l
                    terminal.print_line ("closed: " ++ debug closed) term
                    net.stop s
                    refused <- net.connect addr None n
                    match refused
                        Ok c  ->
                            do
                                terminal.print_line "connected to a closed listener" term
                                net.close c
                                pure ()
                        Err e -> terminal.print_line ("connect: " ++ debug e ++ ", " ++ net.describe e) term
                    pure Success
