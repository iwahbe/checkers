module resources

# Resources are linear by type (#533): no `own` needed on these binders.

import std.files
import std.files (Fs, File, IoError)
import std.io (Io)

fn never_closed path fs -> r : path~Bytes, fs~Fs, r~Io Unit
    do
        o <- files.open path fs
        match o
            Ok f  -> pure ()
            Err _ -> pure ()

fn closed_on_one_path path fs b -> r : path~Bytes, fs~Fs, b~Bool, r~Io Unit
    do
        o <- files.open path fs
        match o
            Ok f  -> if b then close f else pure ()
            Err _ -> pure ()

fn dropped_by_wildcard a b fs -> r : a~Bytes, b~Bytes, fs~Fs, r~Io Unit
    do
        p <- do
            x <- files.open a fs
            y <- files.open b fs
            pure (x, y)
        match p
            (Ok _, Ok g) -> close g
            _            -> pure ()

fn dropped_by_let path fs -> r : path~Bytes, fs~Fs, r~Io Unit
    do
        _ <- files.open path fs
        pure ()

fn closed_twice f -> r : f~File, r~Io Unit
    do
        close f
        close f

fn never_closed_after_bind path fs -> r : path~Bytes, fs~Fs, r~Io Unit
    do
        opened <- files.open path fs
        match opened
            Ok f  -> pure ()
            Err _ -> pure ()

# Accepted: every file is consumed exactly once on every path.
fn fine a b fs -> r : a~Bytes, b~Bytes, fs~Fs, r~Io Unit
    do
        x <- files.open a fs
        y <- files.open b fs
        match (x, y)
            (Ok x, Ok y)   ->
                do
                    (_, y) <- files.write_line "hi" y
                    close x
                    close y
            (Ok x, Err _)  -> close x
            (Err _, Ok y)  -> close y
            (Err _, Err _) -> pure ()

fn wrapped f -> r : f~File, r~Io Unit
    match Some f
        Some g -> close g
        None   -> pure ()

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
