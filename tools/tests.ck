# tests.ck — `checkers test` (SPEC §17.4): the package's tests, or those of
# the files named, built by `ckc build --tests` and run one to a process, so
# a test that runs past its timeout or stops with a runtime error ends only
# its own process. A test passed before isn't run again while nothing it
# depends on changed; a failure is kept, with its case, and that case is
# tried first next time.
module tests

import std.system (ExitCode, Success, Failure)
import std.io (Io)
import std.terminal (Term)
import std.files (Fs, Entry)
import std.system (Proc)
import std.terminal
import std.files
import std.proc
import std.string (debug)
import std.string
import std.bytes
import std.collection.list
import ck.packages (Caps)
import ck.text (as_string, bytes_end_with, join_path_bytes, natural)
import ck.regex (Regex)
import ck.regex
import ck.duration

# What `checkers test` was asked.
record Options
    only~Option Regex
    seed~Option Bytes
    iterations~Nat
    timeout~Nat
    verbose~Bool
    files~List Bytes

let ITERATIONS = 100
let TIMEOUT = 300000

internal let USAGE = string.concat [
    "usage: checkers test [--run REGEX] [--seed N] [--iterations N] [--timeout D] [--verbose] [FILE.ck]...\n\n",
    "Runs the package's tests (each `test` of its modules), or those of the files named.\n",
    "    --run REGEX       only the tests whose names REGEX matches part of\n",
    "    --seed N          the random choices of seed N (else a seed of each test's own)\n",
    "    --iterations N    N cases of each test with inputs (default 100)\n",
    "    --timeout D       how long a test may run, as 90s, 5m or 1h30m (default 5m)\n",
    "    --verbose         show what each test wrote, passed or not\n",
    "A test that passed is run again only when something it depends on changed,\n",
    "or with --seed or --iterations."]

# `checkers test ARGS`; `flags` are `ckc`'s for the package's dependencies.
internal partial fn run args flags ckc c -> code : args~List Bytes, flags~List Bytes, ckc~Bytes, c~Caps,
                                                   code~Io ExitCode
    match options args (Options None None ITERATIONS TIMEOUT False [])
        Err msg -> usage_error msg c.term
        Ok o    ->
            do
                found <- if len o.files == 0 then package_files c.fs else pure (Ok o.files)
                match found
                    Err msg  -> usage_error msg c.term
                    Ok paths ->
                        do
                            withs <- with_tests paths c.fs
                            totals <- each_file withs o flags ckc c (Totals 0 0)
                            summary totals o c.term

partial fn options args o -> r : args~List Bytes, o~Options, r~Result String Options
    match args
        b"--run" :: re :: rest       ->
            match regex.parse re
                Ok compiled -> options rest (Options (Some compiled) o.seed o.iterations o.timeout o.verbose o.files)
                Err e       -> Err ("`--run " ++ as_string re ++ "`: " ++ e)
        b"--seed" :: n :: rest       ->
            if is_number n
                options rest (Options o.only (Some n) o.iterations o.timeout o.verbose o.files)
            else
                Err "`--seed` needs a whole number"
        b"--iterations" :: n :: rest ->
            match whole n
                Some k if k > 0 -> options rest (Options o.only o.seed k o.timeout o.verbose o.files)
                _ -> Err "`--iterations` needs a number, at least 1"
        b"--timeout" :: d :: rest    ->
            match duration.parse d
                Some ns if ns > 0 -> options rest (Options o.only o.seed o.iterations ((ns + 999999) / 1000000) o.verbose o.files)
                _ -> Err "`--timeout` needs a duration, as 90s, 5m or 1h30m"
        b"--verbose" :: rest         -> options rest (Options o.only o.seed o.iterations o.timeout True o.files)
        a :: rest                    ->
            if bytes_end_with a b".ck"
                options rest (Options o.only o.seed o.iterations o.timeout o.verbose (o.files ++ [a]))
            else if len a > 1 and a[0] == '-'
                Err ("`test` has no option `" ++ as_string a ++ "`")
            else
                Err ("`" ++ as_string a ++ "` isn't a `.ck` file")
        []                           -> Ok o

# A number written with its digits, perhaps after `-`.
fn is_number b -> r : b~Bytes, r~Bool
    if len b > 1 and b[0] == '-' then whole (bytes.slice b 1 (len b)) != None else whole b != None

fn whole b -> r : b~Bytes, r~Option Nat
    match natural b
        Some (n, rest) -> if len rest == 0 then Some n else None
        None           -> None

fn usage_error msg term -> code : msg~String, term~Term, code~Io ExitCode
    do
        terminal.eprint_line ("checkers: " ++ msg ++ "\n\n" ++ USAGE) term
        pure (Failure 2)

# ── Files ────────────────────────────────────────────────────────────────────

# Every `.ck` file of the package, the current directory, and those below
# it but hidden ones (`.checkers/`).
partial fn package_files fs -> r : fs~Fs, r~Io (Result String (List Bytes))
    files_under b"." fs

partial fn files_under dir fs -> r : dir~Bytes, fs~Fs, r~Io (Result String (List Bytes))
    do
        listed <- files.list dir fs
        match listed
            Ok es -> entries dir es fs
            Err e -> pure (Err ("could not list `" ++ as_string dir ++ "`: " ++ files.describe e))

partial fn entries dir es fs -> r : dir~Bytes, es~List Entry, fs~Fs, r~Io (Result String (List Bytes))
    match es
        []        -> pure (Ok [])
        e :: rest ->
            let path = if dir == b"." then e.name else join_path_bytes dir e.name
            let hidden = len e.name > 0 and e.name[0] == '.'
            do
                here <- if hidden
                    pure (Ok [])
                else if e.dir
                    files_under path fs
                else if bytes_end_with e.name b".ck"
                    pure (Ok [path])
                else
                    pure (Ok [])
                others <- entries dir rest fs
                match (here, others)
                    (Ok xs, Ok ys) -> pure (Ok (xs ++ ys))
                    (Err x, _)     -> pure (Err x)
                    (_, Err x)     -> pure (Err x)

# The files with a test: a line starting with `test ` (one can't start
# otherwise, §17).
partial fn with_tests paths fs -> r : paths~List Bytes, fs~Fs, r~Io (List (Bytes, Bool))
    match paths
        []           -> pure []
        path :: rest ->
            do
                text <- files.read path fs
                let has = match text
                    Ok b  -> has_test b 0
                    Err _ -> True
                others <- with_tests rest fs
                pure ((path, has) :: others)

partial fn has_test b i -> r : b~Bytes, i~Nat, r~Bool
    if i >= len b
        False
    else if bytes.matches_at b i b"test "
        True
    else
        match next_line b i
            Some j -> has_test b j
            None   -> False

partial fn next_line b i -> r : b~Bytes, i~Nat, r~Option Nat
    if i >= len b then None else if b[i] == '\n' then Some (i + 1) else next_line b (i + 1)

# ── Running ──────────────────────────────────────────────────────────────────

# How many tests passed and failed.
record Totals
    passed~Nat
    failed~Nat

partial fn each_file paths o flags ckc c totals -> r : paths~List (Bytes, Bool), o~Options, flags~List Bytes,
                                                       ckc~Bytes, c~Caps, totals~Totals, r~Io Totals
    match paths
        []                  -> pure totals
        (path, has) :: rest ->
            do
                t <- if has then one_file path o flags ckc c totals else pure totals
                each_file rest o flags ckc c t

# Where the tests of `path` are kept, as `checkers run` keeps a program
# (§15.1): `.checkers/test/NAME/` beside the file, `NAME` its name without
# `.ck`.
partial fn kept_dir path -> r : path~Bytes, r~Bytes
    let k = after_slash path (len path)
    let name = bytes.slice path k (len path)
    let stem = if bytes_end_with name b".ck" then bytes.slice name 0 (len name - 3) else name
    bytes.slice path 0 k ++ b".checkers/test/" ++ stem

partial fn after_slash b i -> r : b~Bytes, i~Nat, i <= len b, r~Nat, r <= len b
    if i == 0 then 0 else if b[i - 1] == '/' then i else after_slash b (i - 1)

partial fn one_file path o flags ckc c totals -> r : path~Bytes, o~Options, flags~List Bytes, ckc~Bytes, c~Caps,
                                                     totals~Totals, r~Io Totals
    let dir = kept_dir path
    let exe = dir ++ b"/tests"
    do
        made <- files.create_dirs dir c.fs
        built <- proc.exec ckc ((b"build" :: flags) ++ [b"--tests", path, b"-o", exe]) c.proc
        match (made, built)
            (Ok _, Ok 0) ->
                do
                    listed <- proc.run exe [b"--list"] b"" c.proc
                    match listed
                        Ok out if out.code == 0 ->
                            let names = chosen_names o.only (lines out.stdout)
                            each_test names path dir exe o c totals
                        _ -> broken path "its tests' program didn't list them" c.term totals
            (Err e, _)   -> broken path ("could not create `" ++ as_string dir ++ "`: " ++ files.describe e) c.term totals
            _            -> broken path "its tests weren't built" c.term totals

partial fn chosen_names only names -> r : only~Option Regex, names~List Bytes, r~List Bytes
    match names
        []           -> []
        name :: rest ->
            let others = chosen_names only rest
            match only
                Some re if not (regex.matches re name) -> others
                _ -> name :: others

fn broken path why term totals -> r : path~Bytes, why~String, term~Term, totals~Totals, r~Io Totals
    do
        terminal.print_line ("FAIL  " ++ as_string path ++ ": " ++ why) term
        pure (Totals totals.passed (totals.failed + 1))

# The lines of `b`, without their `\n`s.
partial fn lines b -> r : b~Bytes, r~List Bytes
    lines_from b 0 0

partial fn lines_from b start i -> r : b~Bytes, start~Nat, i~Nat, start <= i, r~List Bytes
    if i >= len b
        if start < len b then [bytes.slice b start (len b)] else []
    else if b[i] == '\n'
        bytes.slice b start i :: lines_from b (i + 1) (i + 1)
    else
        lines_from b start (i + 1)

partial fn each_test names path dir exe o c totals -> r : names~List Bytes, path~Bytes, dir~Bytes, exe~Bytes,
                                                          o~Options, c~Caps, totals~Totals, r~Io Totals
    match names
        []           -> pure totals
        name :: rest ->
            do
                ok <- one_test name path dir exe o c
                each_test rest path dir exe o c (if ok then Totals (totals.passed + 1) totals.failed else Totals totals.passed (totals.failed + 1))

# What is kept of a test from its last run: whether it passed, or the
# failing case (its size and choices); and what it depended on.
record Kept
    passed~Bool
    case~Bytes
    seed~Bytes
    key~Bytes

partial fn read_kept file fs -> r : file~Bytes, fs~Fs, r~Io (Option Kept)
    do
        text <- files.read file fs
        match text
            Ok b  ->
                match lines b
                    [b"pass", key]             -> pure (Some (Kept True b"" b"" key))
                    [b"fail", case, seed, key] -> pure (Some (Kept False case seed key))
                    _                          -> pure None
            Err _ -> pure None

partial fn one_test name path dir exe o c -> ok : name~Bytes, path~Bytes, dir~Bytes, exe~Bytes, o~Options, c~Caps,
                                                  ok~Io Bool
    let kept_file = dir ++ b"/" ++ name
    let report = dir ++ b"/" ++ name ++ b".report"
    let label = as_string path ++ ": " ++ as_string name
    do
        keyed <- proc.run exe [b"--key", name] b"" c.proc
        let key = match keyed
            Ok out -> bytes.concat (lines out.stdout)
            Err _  -> b""
        kept <- read_kept kept_file c.fs
        let explicit = o.seed != None or o.iterations != ITERATIONS
        match kept
            Some k if k.passed and k.key == key and not explicit ->
                do
                    terminal.print_line ("ok    " ++ label ++ " (passed before; nothing it depends on changed)") c.term
                    pure True
            _ ->
                let first = match kept
                    Some k if not k.passed and len k.case > 0 -> [k.case]
                    _ -> []
                let seed = match o.seed
                    Some s -> s
                    None   -> b"-"
                let args = [name, seed, string.bytes (debug o.iterations), string.bytes (debug o.timeout), report] ++ first
                do
                    _ <- files.write report b"" c.fs
                    ran <- proc.run exe args b"" c.proc
                    written <- files.read report c.fs
                    let lines_written = match written
                        Ok b  -> lines b
                        Err _ -> []
                    match ran
                        Err e  ->
                            do
                                terminal.print_line ("FAIL  " ++ label ++ ": could not run its program: " ++ files.describe e) c.term
                                pure False
                        Ok out -> outcome label name path exe out lines_written key kept kept_file report o c explicit

# What a run of a test came to, from its exit code and report.
partial fn outcome label name path exe out written key kept kept_file report o c explicit -> ok : label~String,
                                                                                                  name~Bytes, path~Bytes,
                                                                                                  exe~Bytes,
                                                                                                  out~proc.Output,
                                                                                                  written~List Bytes,
                                                                                                  key~Bytes,
                                                                                                  kept~Option Kept,
                                                                                                  kept_file~Bytes,
                                                                                                  report~Bytes,
                                                                                                  o~Options, c~Caps,
                                                                                                  explicit~Bool,
                                                                                                  ok~Io Bool
    # A failure of the case kept from the last run: its seed is that run's.
    let seed = match kept
        Some k if list.any (\l -> l == b"kept") written and not k.passed -> k.seed
        _ -> seed_of written
    let last = last_line written
    let output = out.stdout ++ out.stderr
    if out.code == 0
        if last == b"none" or last == b"unmade"
            do
                _ <- files.write kept_file b"" c.fs
                terminal.print_line ("FAIL  " ++ label ++ (if last == b"none" then ": no inputs met its preconditions" else ": no inputs could be made")) c.term
                show_output output c.term
                pure False
        else
            do
                _ <- if explicit then pure (Ok ()) else files.write kept_file (b"pass\n" ++ key ++ b"\n") c.fs
                let n = match whole (bytes.slice last (min 5 (len last)) (len last))
                    Some k -> k
                    None   -> 0
                let note = if n < o.iterations and n > 1 then " (" ++ debug n ++ " cases met its preconditions)" else ""
                terminal.print_line ("ok    " ++ label ++ note) c.term
                if o.verbose then show_output output c.term else pure ()
                pure True
    else
        # A failure whose shrinking the timeout ended: the last case found
        # to fail.
        let failing = if out.code == 124 then last_failing written b"" else b""
        let ended = if out.code == 1
            "failed"
        else if len failing > 0
            "failed (its timeout ended shrinking)"
        else if out.code == 124
            "ran past its timeout"
        else
            "stopped with exit code " ++ debug out.code
        # A run that ended while it made a case's inputs has none to show:
        # its last line says which case, by its size, and its choices if
        # they were known.
        let making = if len failing > 0 then b"" else field last b"making "
        let why = if len making > 0 then ended ++ " while making an input of size " ++ as_string (size_of making) else ended
        let (choices, input) = if len making > 0
            (if making[len making - 1] == ':' then b"" else making, b"")
        else
            split_tab (if len failing > 0 then failing else field last (if out.code == 1 then b"fail " else b"case "))
        do
            _ <- files.write kept_file (b"fail\n" ++ choices ++ b"\n" ++ seed ++ b"\n" ++ key ++ b"\n") c.fs
            terminal.print_line ("FAIL  " ++ label ++ ": " ++ why) c.term
            _ <- if len input > 0 then terminal.print_line ("      input: " ++ as_string input) c.term else pure ()
            # A run that ended before writing its seed has none to show.
            _ <- if len seed > 0 then terminal.print_line ("      seed:  " ++ as_string seed) c.term else pure ()
            let again = if len seed > 0 then " --seed " ++ as_string seed else ""
            terminal.print_line ("      again: checkers test" ++ again ++ " --run '^" ++ as_string name ++ "$' " ++ as_string path) c.term
            # A failure's output is the failing case's alone: it runs once
            # more, by itself. A case that ran past its timeout or stopped
            # the process doesn't run again; the process's output is shown.
            alone <- if (out.code == 1 or len failing > 0) and len choices > 0
                proc.run exe [name, seed, b"0", string.bytes (debug o.timeout), report, choices] b"" c.proc
            else
                pure (Ok out)
            match alone
                Ok again -> show_output (again.stdout ++ again.stderr) c.term
                Err _    -> show_output output c.term
            pure False

fn min a b -> r : a~Nat, b~Nat, r~Nat
    if a < b then a else b

# The seed a run's report gives (none if it ended before writing it).
partial fn seed_of report -> r : report~List Bytes, r~Bytes
    match report
        first :: _ -> field first b"seed "
        []         -> b""

partial fn last_line ls -> r : ls~List Bytes, r~Bytes
    match ls
        []        -> b""
        [l]       -> l
        _ :: rest -> last_line rest

# The last case a report says failed, or `found`.
partial fn last_failing ls found -> r : ls~List Bytes, found~Bytes, r~Bytes
    match ls
        []        -> found
        l :: rest ->
            let case = field l b"failing "
            last_failing rest (if len case > 0 then case else found)

# What follows `prefix` in `l`, if `l` starts with it.
fn field l prefix -> r : l~Bytes, prefix~Bytes, r~Bytes
    if len prefix <= len l and bytes.matches_at l 0 prefix then bytes.slice l (len prefix) (len l) else b""

# The size a case's size and choices (`5:1,0,3`) start with.
partial fn size_of case -> r : case~Bytes, r~Bytes
    match natural case
        Some (n, _) -> string.bytes (debug n)
        None        -> b""

partial fn split_tab b -> r : b~Bytes, r~(Bytes, Bytes)
    match tab b 0
        Some k -> (bytes.slice b 0 k, bytes.slice b (k + 1) (len b))
        None   -> (b, b"")

partial fn tab b i -> r : b~Bytes, i~Nat, r~Option (k~Nat, k < len b)
    if i >= len b then None else if b[i] == '\t' then Some i else tab b (i + 1)

# What a test wrote, indented below its line.
partial fn show_output output term -> r : output~Bytes, term~Term, r~Io ()
    if len output == 0
        pure ()
    else
        terminal.write (string.concat (list.map (\l -> "      | " ++ as_string l ++ "\n") (lines output))) term

fn summary totals o term -> code : totals~Totals, o~Options, term~Term, code~Io ExitCode
    let failed = totals.failed
    do
        terminal.print_line (debug totals.passed ++ " passed, " ++ debug failed ++ " failed") term
        pure (if failed == 0 then Success else Failure 1)
