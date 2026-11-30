# A `File` threaded through a `bind` whose continuation is called exactly
# once is still used exactly once (§8.4): leaving it open, using it twice,
# running an action twice or never, and reading past it are errors.
module monad_resource

import std.files (File, IoError)
import std.files

# An action to run exactly once: it may hold a resource.
record IO a
    step~own (Unit -> a)

fn pure x -> r : x~own a, r~IO a
    IO (\_ -> x)

# `k` is called exactly once, with a value that may be a resource.
fn bind mx k -> r : mx~IO a, k~own (x~own a -> IO b), r~IO b
    IO $ \u ->
        let x = mx.step u
        (k x).step u

fn read_line f -> r : f~File, r~IO (Result (Option Bytes) IoError, File)
    IO (\_ -> files.read_line f)

fn close f -> r : f~File, r~IO (Result Unit IoError)
    IO (\_ -> files.close f)

# Threaded and closed.
fn closed f -> r : f~File, r~IO Unit
    bind (read_line f) $ \p ->
        let (_, f) = p
        bind (close f) $ \_ ->
            pure ()

# Never closed.
fn left_open f -> r : f~File, r~IO Unit
    bind (read_line f) $ \p ->
        pure ()

# The file from before the read, used again after it.
fn stale f -> r : f~File, r~IO Unit
    bind (read_line f) $ \p ->
        let (_, g) = p
        bind (close f) $ \_ ->
            bind (close g) $ \_ ->
                pure ()

# One action, run twice.
fn twice f -> r : f~File, r~IO Unit
    let act = close f
    bind act $ \_ ->
        bind act $ \_ ->
            pure ()

# An action made and never run.
fn never f -> r : f~File, r~IO Unit
    let _ = close f
    pure ()

# A continuation that may be called any number of times can't hold the file.
fn many mx k -> r : mx~IO a, k~(x~own a -> IO b), r~IO b
    bind mx k

fn held f -> r : f~File, r~IO Unit
    many (pure ()) (\_ -> bind (close f) (\_ -> pure ()))

# A record with the file in it, given to the continuation.
record Named
    file~File
    name~String

fn by_field n -> r : n~Named, r~IO String
    bind (pure n) $ \n ->
        let name = n.name
        bind (close n.file) $ \_ ->
            pure name

fn by_pattern n -> r : n~Named, r~IO String
    bind (pure n) $ \n ->
        let Named { file, name } = n
        bind (close file) $ \_ ->
            pure name
