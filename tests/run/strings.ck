module strings

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string
import std.utf8
import std.char
import std.string (debug)

fn shout c -> s : c~Char, s~String
    if c == '!' then "!!!" else string.from_char c

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        let s = string.from_chars [char.from_ascii 'h', char.from_scalar 0xE9, char.from_scalar 0x1F600]
        terminal.print_line s term
        terminal.print_line (debug (len s.bytes)) term
        terminal.print_line (string.concat_map shout "hi!") term
        terminal.print_line (debug (utf8.encode "é")) term
        terminal.print_line ("ab" ++ "cd") term
        terminal.print_line (debug (b"ab" ++ b"cd")) term
        terminal.print_line (debug ([1] ++ [2, 3])) term
        pure Success
