module pattern_type_name

# A type a pattern binds from a constructor's `Type` field is named in a
# message as the pattern names it, or, when the pattern doesn't name it,
# as that field of the value matched.

import std.string (debug)

enum Any
    AnyOf t v : t~Type, v~t

fn named any -> s : any~Any, s~String
    match any
        AnyOf t v -> debug v                    # error E0293

fn unnamed any -> s : any~Any, s~String
    match any
        AnyOf _ v -> debug v                    # error E0293

fn mismatch_named any -> n : any~Any, n~Int
    match any
        AnyOf t v -> v                          # error E0201

fn mismatch_unnamed any -> n : any~Any, n~Int
    match any
        AnyOf _ v -> v                          # error E0201

# Two of one name: the type parameter `t` and the pattern's `t`.
fn two x any -> n : x~t, any~Any, n~t
    match any
        AnyOf t v -> v                          # error E0201

fn of_call x -> n : x~Int, n~Int
    match AnyOf Int x
        AnyOf _ v -> v                          # error E0201
