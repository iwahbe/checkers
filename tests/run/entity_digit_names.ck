# entity_digit_names.ck — named character references whose names are
# another's followed by digits (`sup`, `sup2`) are all found, by `html.entity`
# and in Markdown.

module entity_digit_names

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.html
import std.markdown

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (html.entity "sup", html.entity "sup1", html.entity "sup2", html.entity "sup3")) sys.term
        terminal.print_line (debug (html.entity "emsp", html.entity "emsp13", html.entity "emsp14")) sys.term
        terminal.print_line (markdown.to_html (markdown.parse "&sup2; &emsp13;")) sys.term
        pure Success
