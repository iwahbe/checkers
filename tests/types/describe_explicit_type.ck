module describe_explicit_type

# A type given explicitly to a function that shows values of it must be
# known when the program is compiled, as one it infers must.

import std.string (debug)

fn pick b -> t : b~Bool, t~Type
    if b then Int else String

fn shown t x -> s : t~Type, x~t, s~String
    debug x

fn shown_ghost t x -> s : t~ghost Type, x~t, s~String
    debug x

fn by_param b x -> s : b~Bool, x~pick b, s~String
    shown (pick b) x                            # error E0293

fn by_param_ghost b x -> s : b~Bool, x~pick b, s~String
    shown_ghost (pick b) x                      # error E0293

fn partly b -> f : b~Bool, f~(pick b -> String)
    shown (pick b)                              # error E0293

# Passed on: the type parameter is given its descriptor in turn.
fn relay t x -> s : t~Type, x~t, s~String
    shown t x

fn relayed b x -> s : b~Bool, x~pick b, s~String
    relay (pick b) x                            # error E0293

fn known x -> s : x~String, s~String
    shown String x ++ shown_ghost (pick True) 1 ++ relay String x
