# Addresses: read from text, written as RFC 5952 writes them, compared.
module net_addresses

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.bytes
import std.collection.list
import std.net (Ip, SocketAddr, parse_ip, parse_socket_addr, v4, v6, LOOPBACK_V4, LOOPBACK_V6, ANY_V6)
import std.string
import std.string (display, debug)
import std.terminal

fn ip s -> r : s~Bytes, r~String
    let shown = match parse_ip s
        Some a -> display a []
        None   -> "none"
    bytes.quote s ++ " -> " ++ shown

fn socket s -> r : s~Bytes, r~String
    let shown = match parse_socket_addr s
        Some a -> display a []
        None   -> "none"
    bytes.quote s ++ " -> " ++ shown

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let lines = list.map ip [b"10.0.0.1", b"0.0.0.0", b"255.255.255.255", b"::1", b"::", b"1::", b"fe80::1%3",
                             b"2001:DB8:0:0:1:0:0:1", b"2001:db8:0:0:1::1", b"0:0:0:0:0:ffff:192.0.2.1", b"::ffff:c000:0201",
                             b"1:2:3:4:5:6:7:8", b"1:2:3:4:5:6:7::", b"1:0:0:2:0:0:0:3", b"::1.2.3.4", b"1:2:3:4:5:6:1.2.3.4",
                             b"01.2.3.4", b"256.1.1.1", b"1.2.3", b"1.2.3.4.5", b"1.2.3.4%1", b"12345::", b"1:2:3:4:5:6:7:8:9",
                             b"1::2::3", b"::1%", b"::1%x", b"::1%4294967296", b":1", b"1:", b""]
        ++ list.map socket [b"10.0.0.1:80", b"10.0.0.1:080", b"[::1]:443", b"[fe80::1%2]:65535", b"[::1]:65536", b"[10.0.0.1]:80",
                            b"::1:80", b"10.0.0.1", b"10.0.0.1:", b"[::1]"]
    do
        terminal.print_line (string.concat (list.map (\l -> l ++ "\n") lines)) sys.term
        terminal.print_line (debug (v4 [127, 0, 0, 1] == LOOPBACK_V4) ++ " " ++ debug (v6 [0, 0, 0, 0, 0, 0, 0, 1] == LOOPBACK_V6)) sys.term
        terminal.print_line (display ANY_V6 [] ++ " " ++ display (v6 [8193, 3512, 0, 0, 0, 0, 0, 65535]) []) sys.term
        terminal.print_line (debug (LOOPBACK_V4 < LOOPBACK_V6) ++ " " ++ debug (v4 [10, 0, 0, 2] < v4 [10, 0, 0, 10])
                             ++ " " ++ debug (SocketAddr LOOPBACK_V4 80 < SocketAddr LOOPBACK_V4 8080)) sys.term
        pure Success
