# regex.ck — regular expressions, for `checkers test --run` (SPEC §17): a
# name is chosen if the expression matches part of it, as Go's `-run` does.
# The syntax is the usual one: characters, `.`, classes `[a-z]` and
# `[^…]`, `^` and `$`, groups `(…)`, `|`, and `*`, `+`, `?` after what they
# repeat; `\` before a character makes it plain.
module ck.regex

import std.string (debug)
import std.bytes
import ck.text (as_string)

# A regular expression.
internal enum Regex
    Empty
    Byte b               : b~U8
    Any
    Class negated ranges : negated~Bool, ranges~List (U8, U8)
    Start
    End
    Cat a b              : a~Regex, b~Regex
    Alt a b              : a~Regex, b~Regex
    Star a               : a~Regex
    Plus a               : a~Regex
    Opt a                : a~Regex

# `src` read as a regular expression, or what is wrong with it.
internal partial fn parse src -> r : src~Bytes, r~Result String Regex
    match alternation src 0
        Err e         -> Err e
        Ok (re, next) ->
            if next < len src
                Err ("unexpected `" ++ as_string (bytes_at src next) ++ "` at " ++ debug next)
            else
                Ok re

fn bytes_at src i -> r : src~Bytes, i~Nat, r~Bytes
    if i < len src then bytes.slice src i (i + 1) else b""

partial fn alternation src i -> r : src~Bytes, i~Nat, r~Result String (Regex, Nat)
    match sequence src i Empty
        Err e        -> Err e
        Ok (a, next) ->
            if next < len src and src[next] == '|'
                match alternation src (next + 1)
                    Err e         -> Err e
                    Ok (b, after) -> Ok (Alt a b, after)
            else
                Ok (a, next)

partial fn sequence src i acc -> r : src~Bytes, i~Nat, acc~Regex, r~Result String (Regex, Nat)
    if i >= len src or src[i] == '|' or src[i] == ')'
        Ok (acc, i)
    else
        match repeated src i
            Err e        -> Err e
            Ok (a, next) -> sequence src next (join acc a)

fn join a b -> r : a~Regex, b~Regex, r~Regex
    match a
        Empty -> b
        _     -> Cat a b

partial fn repeated src i -> r : src~Bytes, i~Nat, r~Result String (Regex, Nat)
    match atom src i
        Err e        -> Err e
        Ok (a, next) -> Ok (suffixes src next a)

partial fn suffixes src i a -> r : src~Bytes, i~Nat, a~Regex, r~(Regex, Nat)
    if i < len src and src[i] == '*'
        suffixes src (i + 1) (Star a)
    else if i < len src and src[i] == '+'
        suffixes src (i + 1) (Plus a)
    else if i < len src and src[i] == '?'
        suffixes src (i + 1) (Opt a)
    else
        (a, i)

partial fn atom src i -> r : src~Bytes, i~Nat, r~Result String (Regex, Nat)
    if i >= len src
        Err "the expression ends where a character was expected"
    else
        let c = src[i]
        if c == '('
            match alternation src (i + 1)
                Err e        -> Err e
                Ok (a, next) -> if next < len src and src[next] == ')' then Ok (a, next + 1) else Err "a `(` without its `)`"
        else if c == '['
            bracket src (i + 1)
        else if c == '.'
            Ok (Any, i + 1)
        else if c == '^'
            Ok (Start, i + 1)
        else if c == '$'
            Ok (End, i + 1)
        else if c == '*' or c == '+' or c == '?'
            Err ("`" ++ as_string (bytes_at src i) ++ "` with nothing before it to repeat")
        else if c == '\\'
            if i + 1 < len src then Ok (Byte src[i + 1], i + 2) else Err "a `\\` at the end"
        else
            Ok (Byte c, i + 1)

partial fn bracket src i -> r : src~Bytes, i~Nat, r~Result String (Regex, Nat)
    if i < len src and src[i] == '^' then ranges src (i + 1) True [] else ranges src i False []

partial fn ranges src i negated acc -> r : src~Bytes, i~Nat, negated~Bool, acc~List (U8, U8),
                                           r~Result String (Regex, Nat)
    if i >= len src
        Err "a `[` without its `]`"
    else if src[i] == ']' and len acc > 0
        Ok (Class negated acc, i + 1)
    else
        let (lo, next) = if src[i] == '\\' and i + 1 < len src then (src[i + 1], i + 2) else (src[i], i + 1)
        if next + 1 < len src and src[next] == '-' and src[next + 1] != ']'
            let hi = src[next + 1]
            ranges src (next + 2) negated ((lo, hi) :: acc)
        else
            ranges src next negated ((lo, lo) :: acc)

# Whether `re` matches part of `s`.
internal partial fn matches re s -> r : re~Regex, s~Bytes, r~Bool
    from re s 0

partial fn from re s i -> r : re~Regex, s~Bytes, i~Nat, r~Bool
    if at re s i (\_ -> True) then True else if i >= len s then False else from re s (i + 1)

# Whether `re` matches `s` from `i` with `k` true of where the match ends.
partial fn at re s i k -> r : re~Regex, s~Bytes, i~Nat, k~(Nat -> Bool), r~Bool
    match re
        Empty            -> k i
        Byte b           -> i < len s and s[i] == b and k (i + 1)
        Any              -> i < len s and k (i + 1)
        Class negated rs -> i < len s and in_class s[i] rs != negated and k (i + 1)
        Start            -> i == 0 and k i
        End              -> i == len s and k i
        Cat a b          -> at a s i (\j -> at b s j k)
        Alt a b          -> at a s i k or at b s i k
        Star a           -> star a s i k
        Plus a           -> at a s i (\j -> star a s j k)
        Opt a            -> at a s i k or k i

# As many of `a` as can be, then `k`; fewer if `k` fails. A repetition that
# matched nothing stops.
partial fn star a s i k -> r : a~Regex, s~Bytes, i~Nat, k~(Nat -> Bool), r~Bool
    at a s i (\j -> j > i and star a s j k) or k i

partial fn in_class c rs -> r : c~U8, rs~List (U8, U8), r~Bool
    match rs
        []               -> False
        (lo, hi) :: more -> lo <= c and c <= hi or in_class c more
