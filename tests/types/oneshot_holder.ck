module oneshot_holder

# A closure that uses a resource is a resource: it must be called exactly
# once, and a value that holds one must itself be used exactly once, and so
# must what is taken out of it. A constructor, a tuple, a list or a generic
# function doesn't let the closure be called twice or dropped. A function
# may return one if its result is declared `own`, and its caller then uses
# the result exactly once.

import std.files (File, Fs)
import std.files
import std.io (Io)

fn by_some file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    match Some k
        Some h ->
            do
                h ()
                h ()
        None   -> pure ()

fn by_tuple file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    let (h, _) = (k, 1)
    do
        h ()
        h ()

fn by_list file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    match [k]
        [h] ->
            do
                h ()
                h ()
        _   -> pure ()

fn by_id file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    let h = id k
    do
        h ()
        h ()

fn holder_twice file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    let p = Some k
    do
        call p
        call p

fn discarded file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    match Some k
        Some _ -> pure ()
        None   -> pure ()

fn caller_twice file -> r : file~File, r~Io Unit
    let k = returned file
    do
        k ()
        k ()

fn opened_twice path fs -> r : path~String, fs~Fs, r~Io Unit
    do
        k <- opened path fs
        k ()
        k ()

fn opened_dropped path fs -> r : path~String, fs~Fs, r~Io Unit
    do
        _ <- opened path fs
        pure ()

fn opened_passed path fs -> r : path~String, fs~Fs, r~Io Unit
    do
        k <- opened path fs
        many k

fn own_twice x -> r : x~own a, r~(Option a, Option a)
    let p = Some x
    (p, p)

# Called once, wherever it went: no error.

fn once_some file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    match Some k
        Some h -> h ()
        None   -> pure ()

fn once_tuple file -> r : file~File, r~Io Int
    let k = \_ -> close file
    let (h, n) = (k, 1)
    do
        h ()
        pure (n + n)

fn once_id file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    let h = id k
    h ()

fn own_once x -> r : x~own a, r~Option a
    Some x

fn returned file -> k : file~File, k~own (Unit -> Io Unit)
    let k = \_ -> close file
    k

fn returned_some file -> r : file~File, r~Option (own (Unit -> Io Unit))
    let k = \_ -> close file
    Some k

fn caller_once file -> r : file~File, r~Io Unit
    let k = returned file
    k ()

fn opened_once path fs -> r : path~String, fs~Fs, r~Io Unit
    do
        k <- opened path fs
        k ()

# A closure over a file it opens itself: only the result's `own` tells the
# caller to call it exactly once.
fn opened path fs -> k : path~String, fs~Fs, k~Io (own (Unit -> Io Unit))
    do
        r <- files.open path fs
        match r
            Ok f  -> pure (\_ -> close f)
            Err _ -> pure (\_ -> pure ())

fn many f -> r : f~(Unit -> Io Unit), r~Io Unit
    f ()

fn call o -> r : o~Option (own (Unit -> Io Unit)), r~Io Unit
    match o
        Some h -> h ()
        None   -> pure ()

fn id x -> y : x~own a, y~a
    x

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
