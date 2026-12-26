# A read that waits past its deadline gives `TimedOut` and hands the
# connection back, still usable; so does a write the peer doesn't take, and
# a read once the deadline has passed, though there are bytes to read.
# Both ends are this program's: the system completes a connection before
# `accept` takes it.
module net_deadlines

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.net
import std.net (Accepted, Deadlines, SocketAddr, LISTEN_DEFAULTS, LOOPBACK_V4, NO_DEADLINES)
import std.time (now, add, millis)
import std.time
import std.collection.array
import std.terminal
import std.string (debug)

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, net = n, clock } = sys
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
                    (accepted, l) <- net.accept l
                    match connected
                        Err e ->
                            do
                                terminal.print_line (net.describe e) term
                                match accepted
                                    Ok (Accepted s _) ->
                                        do
                                            net.close s
                                            pure ()
                                    Err _             -> pure ()
                        Ok c  ->
                            match accepted
                                Err e             ->
                                    do
                                        terminal.print_line (net.describe e) term
                                        net.close c
                                        pure ()
                                Ok (Accepted s _) ->
                                    do
                                        t <- now clock
                                        let s = net.with_deadlines (Deadlines (Some (add t (millis 50))) None) s
                                        (got, s) <- net.read_some 10 s
                                        terminal.print_line ("read: " ++ debug got) term
                                        (got, s) <- net.read_some 10 s
                                        terminal.print_line ("again: " ++ debug got) term
                                        let s = net.with_deadlines NO_DEADLINES s
                                        (sent, s) <- net.write b"still usable" s
                                        terminal.print_line ("then wrote: " ++ debug sent) term
                                        (got, c) <- net.read_some 100 c
                                        terminal.print_line ("the peer read: " ++ debug got) term
                                        (_, c) <- net.write b"there" c
                                        time.sleep clock (millis 20)
                                        passed <- now clock
                                        let s = net.with_deadlines (Deadlines (Some passed) None) s
                                        (got, s) <- net.read_some 10 s
                                        terminal.print_line ("past the deadline, with bytes there: " ++ debug got) term
                                        let s = net.with_deadlines NO_DEADLINES s
                                        (got, s) <- net.read_some 10 s
                                        terminal.print_line ("without it: " ++ debug got) term
                                        t <- now clock
                                        let s = net.with_deadlines (Deadlines None (Some (add t (millis 50)))) s
                                        (sent, s) <- net.write (array.repeat 67108864 0) s
                                        terminal.print_line ("a write the peer doesn't take: " ++ debug sent) term
                                        net.close s
                                        net.close c
                                        pure ()
                    net.close_listener l
                    pure Success
