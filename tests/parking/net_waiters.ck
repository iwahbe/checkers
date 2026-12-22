# Behaviours waiting on sockets don't hold a thread: four behaviours each
# wait in `accept`, then in `read_some`, for a client that only the main
# behaviour connects, after they have started waiting, and then writes to,
# after they have accepted. On one thread, if a waiting behaviour held it,
# the main one would never run again.
module net_waiters

import std.future (Future)
import std.future
import std.cown (Sched)
import std.system (System, ExitCode, Success, Net)
import std.io (Io)
import std.terminal
import std.net
import std.net (Accepted, Conn, Listener, SocketAddr, LISTEN_DEFAULTS, LOOPBACK_V4)
import std.string
import std.string (debug)
import std.time
import std.collection.list

# Accept one connection and read what it sends first.
fn serve l -> r : l~Listener, r~Io Bytes
    do
        (got, l) <- net.accept l
        _ <- net.close_listener l
        match got
            Ok (Accepted c _) ->
                do
                    (read, c) <- net.read_some 100 c
                    _ <- net.close c
                    match read
                        Ok b  -> pure b
                        Err e -> pure (string.bytes (net.describe e))
            Err e             -> pure (string.bytes (net.describe e))

# `n` listeners, each served by a behaviour waiting in `accept`: their
# addresses and what each will have read.
partial fn servers n nw sched -> r : n~Nat, nw~Net, sched~Sched, r~Io (List (SocketAddr, Future Bytes))
    if n == 0
        pure []
    else
        do
            listening <- net.listen (SocketAddr LOOPBACK_V4 0) LISTEN_DEFAULTS nw
            match listening
                Ok l  ->
                    do
                        (addr, l) <- net.local l
                        f <- future.fork sched (serve l)
                        rest <- servers (n - 1) nw sched
                        pure ((addr, f) :: rest)
                Err _ -> pure []

# Connect to each server.
partial fn connect_all ss nw -> r : ss~List (SocketAddr, Future Bytes), nw~Net, r~Io (List Conn)
    match ss
        []             -> pure []
        (a, _) :: rest ->
            do
                got <- net.connect a None nw
                more <- connect_all rest nw
                match got
                    Ok c  -> pure (c :: more)
                    Err _ -> pure more

# Send each connection its number, and close it.
partial fn send_all cs k -> r : cs~List Conn, k~Nat, r~Io Unit
    match cs
        []        -> pure ()
        c :: rest ->
            do
                (_, c) <- net.write (string.bytes (debug k)) c
                _ <- net.close c
                send_all rest (k + 1)

partial fn results fs -> r : fs~List (Future Bytes), r~Io (List Bytes)
    match fs
        []        -> pure []
        f :: rest ->
            do
                b <- future.join f
                more <- results rest
                pure (b :: more)

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, net = n, clock, sched } = sys
    do
        ss <- servers 4 n sched
        time.sleep clock (time.millis 100)
        cs <- connect_all ss n
        time.sleep clock (time.millis 100)
        send_all cs 1
        got <- results (list.map (\(_, f) -> f) ss)
        terminal.print_line (debug got) term
        pure Success
