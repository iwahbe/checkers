module match_moot_sibling

# In an arm of `match s`, only a variable whose own type holds no resource
# there may go unused: not another variable bound at the same place in
# another branch.

import std.files (File)
import std.files
import std.io (Io)

enum S
    A
    B

fn ty s -> t : s~S, t~Type
    match s
        A -> File
        B -> Unit

# `y` holds no resource in the `B` arm; `g`, bound where `y` is in the
# other branch, holds one in every arm.
fn unused c s x f -> r : c~Bool, s~S, x~ty s, f~File, r~Io Unit
    if c
        let y = x
        match s
            A ->
                do
                    close y
                    close f
            B -> close f
    else
        let g = f
        match s
            A ->
                do
                    close x
                    close g
            B -> pure ()

fn twice c s x f -> r : c~Bool, s~S, x~ty s, f~File, r~Io Unit
    if c
        let y = x
        match s
            A ->
                do
                    close y
                    close f
            B -> close f
    else
        let g = f
        match s
            A ->
                do
                    close x
                    close g
            B ->
                do
                    close g
                    close g

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
