module socket_resource

import std.net (Conn, Listener)

fn dropped c -> r : c~Conn, r~Unit
    ()

fn twice c -> r : c~Conn, r~(Conn, Conn)
    (c, c)

fn listener_twice l -> r : l~Listener, r~(Listener, Listener)
    (l, l)
