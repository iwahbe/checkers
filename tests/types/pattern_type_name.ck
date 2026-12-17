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

fn in_list any -> s : any~Any, s~String
    match any
        AnyOf t v -> debug [v]                  # error E0293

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

# A value matched that the program doesn't name: as it is written.
fn of_call x -> n : x~Any, n~Int
    match id x
        AnyOf _ v -> v                          # error E0201

fn id x -> y : x~Any, y~Any
    x

# A field of a field.
enum Boxed
    Box inner : inner~Any

fn nested b -> n : b~Boxed, n~Int
    match b
        Box (AnyOf _ v) -> v                    # error E0201
