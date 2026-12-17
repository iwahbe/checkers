module oneshot_nested

# A function to call exactly once may be part of a type: the result of
# another function (`Fs -> Io (own (Int -> Io Unit))`), or a type argument
# (`Option (own (Int -> Io Unit))`). Where a type without `own` there is
# expected, it is E0401, at the value. The branches of an `if` share `own`
# wherever one of them has it, whichever comes first.

import std.files (File, Fs)
import std.files
import std.io (Io)

fn as_result fs -> r : fs~Fs, r~Io Unit
    twice open_later fs

fn as_argument f -> r : f~File, r~Io Unit
    many (maybe f)

fn branch_first_plain c fs -> r : c~Bool, fs~Fs, r~Io Unit
    let g = if c then open_none else open_later
    do
        k <- g fs
        k 1
        k 2

fn lambda_second file c -> r : file~File, c~Bool, r~Io Unit
    do
        j <- if c
            do
                close file
                pure ignore
        else
            pure (\a b -> close file)
        let k = j 1
        k 2

fn lambda_second_twice file c -> r : file~File, c~Bool, r~Io Unit
    do
        j <- if c
            do
                close file
                pure ignore
        else
            pure (\a b -> close file)
        let k = j 1
        do
            k 2
            k 3

fn ignore a b -> r : a~Nat, b~Nat, r~Io Unit
    pure ()

fn twice g fs -> r : g~(Fs -> Io (Int -> Io Unit)), fs~Fs, r~Io Unit
    do
        k <- g fs
        k 1
        k 2

fn many o -> r : o~Option (Int -> Io Unit), r~Io Unit
    match o
        Some k ->
            do
                k 1
                k 2
        None   -> pure ()

fn maybe f -> o : f~File, o~Option (own (Int -> Io Unit))
    Some (later f)

fn open_none fs -> k : fs~Fs, k~Io (Int -> Io Unit)
    pure (\n -> pure ())

# A closure that closes a file it opens, once it is opened.
fn open_later fs -> k : fs~Fs, k~Io (own (Int -> Io Unit))
    do
        r <- files.open b"x" fs
        match r
            Ok f  -> pure (later f)
            Err _ -> pure (\_ -> pure ())

# A closure that closes `f`.
fn later f -> k : f~File, k~own (Int -> Io Unit)
    \_ -> close f

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
