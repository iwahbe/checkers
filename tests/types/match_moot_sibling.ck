module match_moot_sibling

# In an arm of `match s`, only a variable whose own type holds no resource
# there may go unused: not another variable bound at the same place in
# another branch.

import std.files (File)
import std.files

enum S
    A
    B

fn ty s -> t : s~S, t~Type
    match s
        A -> File
        B -> Unit

# `y` holds no resource in the `B` arm; `g`, bound where `y` is in the
# other branch, holds one in every arm.
fn unused c s x f : c~Bool, s~S, x~ty s, f~File
    if c
        let y = x
        match s
            A ->
                close y
                close f
            B -> close f
    else
        let g = f
        match s
            A ->
                close x
                close g
            B -> ()

fn twice c s x f : c~Bool, s~S, x~ty s, f~File
    if c
        let y = x
        match s
            A ->
                close y
                close f
            B -> close f
    else
        let g = f
        match s
            A ->
                close x
                close g
            B ->
                close g
                close g

# Close `f`, whatever closing gives.
fn close f : f~File
    let _ = files.close f
    ()
