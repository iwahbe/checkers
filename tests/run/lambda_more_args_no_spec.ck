module lambda_more_args_no_spec

# A lambda applied to more arguments than it takes, without specialized
# copies: the same result as with them.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.list

fn apply3 f x y z -> r : f~(Int -> Int -> Int -> Int), x~Int, y~Int, z~Int, r~Int
    f x y z

fn digits a b c -> r : a~Int, b~Int, c~Int, r~Int
    a * 100 + b * 10 + c

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let n = len args
        terminal.print_line (debug (apply3 (\a -> digits a) (n + 1) (n + 2) (n + 3))) sys.term
        pure Success
