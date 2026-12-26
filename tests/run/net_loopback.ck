# A server and a client over loopback: listening on port 0 gets a port the
# system chose; the client writes, shuts down its sending side, and reads
# the reply to the end; the server reads to the end, then answers.
module net_loopback

import std.future
import std.system (System, ExitCode, Success, Failure, Net)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.net
import std.net (Conn, Accepted, SocketAddr, LISTEN_DEFAULTS, LOOPBACK_V4)
import std.bytes
import std.string
import std.string (debug, display)

# Everything the peer sends, until it finishes sending.
partial fn read_all c got -> r : c~Conn, got~Bytes, r~Io (Bytes, Conn)
    do
        (chunk, c) <- net.read_some 3 c
        match chunk
            Ok b  -> if len b == 0 then pure (got, c) else read_all c (got ++ b)
            Err e -> pure (got, c)

partial fn client addr n -> r : addr~SocketAddr, n~Net, r~Io Bytes
    do
        got <- net.connect addr None n
        match got
            Ok c  ->
                do
                    (_, c) <- net.write b"hello, server" c
                    (_, c) <- net.shutdown_write c
                    (reply, c) <- read_all c b""
                    net.close c
                    pure reply
            Err e -> pure (string.bytes (net.describe e))

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, net = n, sched } = sys
    do
        listening <- net.listen (SocketAddr LOOPBACK_V4 0) LISTEN_DEFAULTS n
        match listening
            Err e -> do
                terminal.print_line (net.describe e) term
                pure (Failure 1)
            Ok l  ->
                do
                    (addr, l) <- net.local l
                    terminal.print_line ("port chosen: " ++ debug (addr.port > 0)) term
                    reply <- future.fork sched (client addr n)
                    (got, l) <- net.accept l
                    match got
                        Err e                   -> terminal.print_line (net.describe e) term
                        Ok (Accepted conn peer) ->
                            do
                                terminal.print_line ("peer: " ++ display peer.ip []) term
                                (asked, conn) <- read_all conn b""
                                terminal.print_line ("server read: " ++ bytes.quote asked) term
                                (_, conn) <- net.write (b"you said: " ++ asked) conn
                                closed <- net.close conn
                                terminal.print_line ("closed: " ++ debug closed) term
                    answer <- future.join reply
                    terminal.print_line ("client read: " ++ bytes.quote answer) term
                    net.close_listener l
                    pure Success
