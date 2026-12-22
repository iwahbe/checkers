# `++` before a recursive call, with a literal or variable on the left (§14):
# the pieces come in the order the recursion gives, a string, bytes or array
# appended to in place and a list's pieces each copied once, so 100 000
# pieces take linear time. Every result is the one the recursion gives,
# when the program runs and when it is compiled.
module tailrec_prepend

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.array
import std.collection.list
import std.string
import std.string (debug)
import std.hint (blackbox)

fn line s term : s~String, term~Term
    terminal.print_line s term

fn by_atom n -> r : n~Nat, r~String
    if n == 0 then "" else "x" ++ by_atom (n - 1)

# A base case that isn't empty, two pieces, an empty one, and a call with
# nothing before it.
fn by_parity n s -> r : n~Nat, s~String, r~String
    if n == 0
        ">"
    else if n % 2 == 0
        s ++ by_parity (n - 1) s
    else if n == 5
        by_parity (n - 1) s
    else if n == 3
        "" ++ by_parity (n - 1) s
    else
        "." ++ by_parity (n - 1) s

# The base case is the piece itself.
fn by_bytes n piece -> r : n~Nat, piece~Bytes, r~Bytes
    if n == 0 then piece else piece ++ by_bytes (n - 1) piece

# Elements the first piece's layout can't hold.
fn by_array n base piece -> r : n~Nat, base~Array Int, piece~Array Int, r~Array Int
    if n == 0 then base else piece ++ by_array (n - 1) base piece

fn by_strings n piece -> r : n~Nat, piece~Array String, r~Array String
    if n == 0 then array.from [] else piece ++ by_strings (n - 1) piece

fn by_list n piece -> r : n~Nat, piece~List Nat, r~List Nat
    if n == 0 then [0] else piece ++ by_list (n - 1) piece

# A piece that is the empty list, and a base case that is.
fn by_lists n -> r : n~Nat, r~List Nat
    if n == 0 then [] else (if n % 2 == 0 then [] else [n]) ++ by_lists (n - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        # Given through `blackbox`, so the work is done when the program runs.
        let k = blackbox 5
        line (by_atom k) term
        line (by_parity (k + 3) "ab") term
        line (debug (by_bytes (k - 2) (string.bytes "ab"))) term
        line (debug (list.from (by_array (k - 2) (array.from [300, 7]) (array.from [-1])))) term
        line (debug (list.from (by_strings (k - 3) (array.from ["p", "q"])))) term
        line (debug (by_list (k - 2) [1, 2])) term
        line (debug (by_lists k)) term
        let n = blackbox 100000
        line (debug (len (by_atom n).bytes)) term
        line (debug (len (by_parity n "ab").bytes)) term
        line (debug (len (by_bytes n (string.bytes "ab")))) term
        let a = by_array n (array.from [300, 7]) (array.from [-1])
        line (debug (len a) ++ " " ++ (if n + 1 < len a then debug a[0] ++ " " ++ debug a[n + 1] else "?")) term
        line (debug (len (by_strings n (array.from ["p", "q"])))) term
        line (debug (len (by_list n [1, 2]))) term
        pure Success
