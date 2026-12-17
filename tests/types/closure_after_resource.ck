module closure_after_resource

# A closure holds what its body uses: not a resource an earlier line of the
# block used, though its body's monad isn't known where it is written. One
# whose body uses the resource holds it.

import std.files (File)
import std.files
import std.io (Io)

fn after_close file -> k : file~File, k~Io (Unit -> Io Unit)
    do
        files.close file
        pure (\_ -> pure ())

fn holds file -> k : file~File, k~Io (Unit -> Io Unit)
    do
        pure (\_ -> close file)

fn close file -> r : file~File, r~Io Unit
    do
        files.close file
        pure ()
