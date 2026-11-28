module oneshot_nested

# A function to call exactly once may be part of a type: the result of
# another function (`Fs -> own (Int -> Unit)`), or a type argument
# (`Option (own (Int -> Unit))`). Where a type without `own` there is
# expected, it is E0401, at the value. The branches of an `if` share `own`
# wherever one of them has it, whichever comes first.

import std.files (File, Fs)
import std.files

fn as_result fs -> r : fs~Fs, r~Unit
    twice open_later fs

fn as_argument fs -> r : fs~Fs, r~Unit
    many (maybe fs)

fn branch_first_plain c fs -> r : c~Bool, fs~Fs, r~Unit
    let g = if c then (\s n -> ()) else open_later
    let k = g fs
    k 1
    k 2

fn lambda_second file c -> r : file~File, c~Bool, r~Unit
    let j = if c
        close file
        \a b -> ()
    else
        \a b -> close file
    let k = j 1
    k 2

fn lambda_second_twice file c -> r : file~File, c~Bool, r~Unit
    let j = if c
        close file
        \a b -> ()
    else
        \a b -> close file
    let k = j 1
    k 2
    k 3

fn twice g fs -> r : g~(Fs -> Int -> Unit), fs~Fs, r~Unit
    let k = g fs
    k 1
    k 2

fn many o -> r : o~Option (Int -> Unit), r~Unit
    match o
        Some k ->
            k 1
            k 2
        None   -> ()

fn maybe fs -> o : fs~Fs, o~Option (own (Int -> Unit))
    Some (open_later fs)

# A closure that closes a file it opens.
fn open_later fs -> k : fs~Fs, k~own (Int -> Unit)
    match files.open "x" fs
        Ok f  -> \_ -> close f
        Err _ -> \_ -> ()

# Close `f`, whatever closing gives.
fn close f : f~File
    let _ = files.close f
    ()
