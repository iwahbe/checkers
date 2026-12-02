module class_own_fn

# A class's function may take a function to call exactly once
# (`own (a -> b)`), and its field in the dictionary takes it the same way:
# a call may give it a closure that uses a resource, and each instance's
# function must call it exactly once.

import std.files (File)
import std.files

class Call a
    fn call x k -> r : x~a, k~own (a -> Unit), r~Unit

instance Call Bool
    fn call x k
        k x

instance Call Int
    fn call x k
        k x
        k x

fn by_closure file -> r : file~File, r~Unit
    Call.call True (\_ -> close file)

fn by_clause x file -> r : Call a, x~a, file~File, r~Unit
    Call.call x (\_ -> close file)

# Close `f`, whatever closing gives.
fn close f : f~File
    let _ = files.close f
    ()
