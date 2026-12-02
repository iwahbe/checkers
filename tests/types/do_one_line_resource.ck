module do_one_line_resource

# A function's result may be an action that holds what it was given: the
# caller's call holds it in turn. So may a `do` block's last line, also
# when it is the block's only line.

import std.files (File)
import std.files
import std.io (Io)

fn only f -> r : f~File, r~Io Unit
    do
        close f

fn last f -> r : f~File, r~Io Unit
    do
        let g = f
        close g

fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
