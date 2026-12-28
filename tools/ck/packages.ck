# packages.ck — a package's dependencies (SPEC §16.4, #598, #608): path
# dependencies, git dependencies fetched into the cache, minimal version
# selection, `checkers.lock`, and the `--package`/`--uses` flags for `ckc`.

module ck.packages

import std.system (Env, Proc)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files
import std.files (Fs)
import std.env
import std.proc
import std.string (debug)
import std.string
import std.bytes
import std.collection.list (reverse)
import std.collection.list
import ck.manifest
import ck.manifest (Version, Source, Git, Path, Dep, Manifest, Locked, Pinned, PinnedGit, PinnedPath, PackageName)

# What resolving needs.
internal record Caps
    fs~Fs
    env~Env
    proc~Proc
    term~Term

# A package of the build: its directory and the packages it may import.
internal record Package
    name~PackageName
    dir~String
    uses~List PackageName
    pin~Pinned

# ── Paths ────────────────────────────────────────────────────────────────────

partial fn split b i start acc -> r : b~Bytes, i~Nat, start~Nat, acc~List String, r~List String
    if i >= len b
        reverse (piece b start (len b) :: acc)
    else if b[i] == '/'
        split b (i + 1) (i + 1) (piece b start i :: acc)
    else
        split b (i + 1) start acc

partial fn piece b i j -> s : b~Bytes, i~Nat, j~Nat, s~String
    if i <= j and j <= len b
        match string.from_utf8 (bytes.slice b i j)
            Some s -> s
            None   -> ""
    else
        ""

# Drop `.` and empty parts; `x/..` cancels.
partial fn tidy parts kept -> r : parts~List String, kept~List String, r~List String
    match parts
        []        -> reverse kept
        p :: rest ->
            if p == "." or p == ""
                tidy rest kept
            else if p == ".."
                match kept
                    k :: ks -> if k == ".." then tidy rest (p :: kept) else tidy rest ks
                    []      -> tidy rest [p]
            else
                tidy rest (p :: kept)

fn absolute s : s~String
    let b = string.bytes s
    len b > 0 and b[0] == '/'

# `d` relative to `base`, tidied.
internal partial fn join base d -> r : base~String, d~String, r~String
    let whole = if absolute d then d else base ++ "/" ++ d
    let parts = tidy (split (string.bytes whole) 0 0 []) []
    let body = string.join "/" parts
    if absolute whole then "/" ++ body else if body == "" then "." else body

# ── Running programs ─────────────────────────────────────────────────────────

partial fn run program args c -> ok : program~String, args~List String, c~Caps, ok~Io Bool
    do
        ran <- proc.exec (string.bytes program) (list.map string.bytes args) c.proc
        match ran
            Ok n  -> pure (n == 0)
            Err _ -> pure False

partial fn exists dir c -> r : dir~String, c~Caps, r~Io Bool
    do
        listed <- files.list (string.bytes dir) c.fs
        match listed
            Ok _  -> pure True
            Err _ -> pure False

# The first line of a file.
partial fn first_line b i -> r : b~Bytes, i~Nat, r~Nat
    if i < len b and b[i] != '\n' and b[i] != '\r' then first_line b (i + 1) else i

partial fn read_line path c -> r : path~String, c~Caps, r~Io (Option String)
    do
        read <- files.read (string.bytes path) c.fs
        match read
            Ok b  ->
                let s = piece b 0 (first_line b 0)
                pure (if s == "" then None else Some s)
            Err _ -> pure None

# ── Git ──────────────────────────────────────────────────────────────────────

# `$XDG_CACHE_HOME/checkers/packages`, else `~/.cache/…`. The directory is
# given to `ckc` as an argument, so it must be text: a variable's value that
# isn't UTF-8 is an error that shows it.
internal partial fn cache c -> r : c~Caps, r~Io (Result String String)
    do
        xdg <- env.get b"XDG_CACHE_HOME" c.env
        match xdg
            Some d -> if d != b"" then pure (in_dir "XDG_CACHE_HOME" d "/checkers/packages") else home c
            None   -> home c

partial fn home c -> r : c~Caps, r~Io (Result String String)
    do
        found <- env.get b"HOME" c.env
        match found
            Some h -> pure (in_dir "HOME" h "/.cache/checkers/packages")
            None   -> pure (Err "neither XDG_CACHE_HOME nor HOME is set, so there is nowhere to keep git dependencies")

# The directory `rest` in the variable `name`'s value `dir`.
fn in_dir name dir rest -> r : name~String, dir~Bytes, rest~String, r~Result String String
    match string.from_utf8 dir
        Some d -> Ok (d ++ rest)
        None   -> Err (name ++ " is " ++ debug dir ++ ", which isn't UTF-8, so `ckc` can't be given the dependencies kept in it")

fn tag v -> s : v~Version, s~String
    "v" ++ manifest.show v

# The last line of `b` that isn't empty.
partial fn last_line b -> s : b~Bytes, s~String
    let stop = trimmed b (len b)
    piece b (line_start b stop) stop

partial fn trimmed b j -> r : b~Bytes, j~Nat, r~Nat
    if j > 0 and j <= len b and (b[j - 1] == '\n' or b[j - 1] == '\r') then trimmed b (j - 1) else j

partial fn line_start b j -> r : b~Bytes, j~Nat, r~Nat
    if j > 0 and j <= len b and b[j - 1] != '\n' then line_start b (j - 1) else j

# Run git: the first line of its output, or what it said went wrong.
partial fn git args c -> r : args~List String, c~Caps, r~Io (Result String String)
    do
        ran <- proc.run b"git" (list.map string.bytes args) b"" c.proc
        match ran
            Err e -> pure (Err ("can't run git: " ++ files.describe e))
            Ok o  ->
                if o.code == 0
                    pure (Ok (piece o.stdout 0 (first_line o.stdout 0)))
                else
                    pure (Err (last_line o.stderr))

# Clone `url` into `tmp` (replacing whatever is there) and check out `rev`.
partial fn clone url rev tmp c -> r : url~String, rev~String, tmp~String, c~Caps, r~Io (Result String String)
    do
        removed <- run "rm" ["-rf", tmp] c
        if not removed
            pure (Err ("can't remove " ++ tmp))
        else
            do
                cloned <- git ["clone", "--quiet", url, tmp] c
                match cloned
                    Err e -> pure (Err e)
                    Ok _  -> git ["-C", tmp, "-c", "advice.detachedHead=false", "checkout", "--quiet", rev] c

# `name` at version `v`: its directory and commit. `known` is the commit if
# the lock file or the cache already says which it is.
internal partial fn fetch name url v known c -> r : name~PackageName, url~String, v~Version, known~Option String,
                                                    c~Caps, r~Io (Result String (String, String))
    do
        cached <- cache c
        match cached
            Err e    -> pure (Err e)
            Ok cache ->
                let base = cache ++ "/" ++ name
                let remembered = base ++ "/" ++ tag v ++ ".commit"
                do
                    commit <- match known
                        Some k -> pure (Some k)
                        None   -> read_line remembered c
                    match commit
                        Some k ->
                            let dir = base ++ "/" ++ k
                            do
                                there <- exists dir c
                                if there
                                    pure (Ok (dir, k))
                                else
                                    fetch_into name url v k base c
                        None   -> fetch_tag name url v base remembered c

partial fn announce name url v c -> r : name~PackageName, url~String, v~Version, c~Caps, r~Io Unit
    terminal.eprint_line ("checkers: fetching " ++ name ++ " " ++ manifest.show v ++ " from " ++ url) c.term

partial fn fetch_into name url v k base c -> r : name~PackageName, url~String, v~Version, k~String,
                                                 base~String, c~Caps, r~Io (Result String (String, String))
    let tmp = base ++ "/.fetching"
    do
        announce name url v c
        made <- run "mkdir" ["-p", base] c
        if not made
            pure (Err ("can't create " ++ base))
        else
            do
                cloned <- clone url k tmp c
                match cloned
                    Err e -> pure (Err ("could not fetch `" ++ name ++ "` at commit " ++ k ++ " from " ++ url ++ ": " ++ e))
                    Ok _  ->
                        do
                            moved <- run "mv" [tmp, base ++ "/" ++ k] c
                            if moved
                                pure (Ok (base ++ "/" ++ k, k))
                            else
                                pure (Err ("could not move `" ++ name ++ "` into " ++ base ++ "/" ++ k))

partial fn fetch_tag name url v base remembered c -> r : name~PackageName, url~String, v~Version,
                                                         base~String, remembered~String, c~Caps,
                                                         r~Io (Result String (String, String))
    let tmp = base ++ "/.fetching"
    do
        announce name url v c
        made <- run "mkdir" ["-p", base] c
        if not made
            pure (Err ("can't create " ++ base))
        else
            do
                cloned <- clone url "HEAD" tmp c
                match cloned
                    Err e -> pure (Err ("could not fetch `" ++ name ++ "` from " ++ url ++ ": " ++ e))
                    Ok _  ->
                        do
                            tagged <- git ["-C", tmp, "rev-parse", "--verify", "--quiet", "refs/tags/" ++ tag v ++ "^{commit}"] c
                            match tagged
                                Err _ ->
                                    do
                                        run "rm" ["-rf", tmp] c
                                        pure (Err ("`" ++ name ++ "`: " ++ url ++ " has no tag " ++ tag v))
                                Ok k  ->
                                    do
                                        out <- git ["-C", tmp, "-c", "advice.detachedHead=false", "checkout", "--quiet", k] c
                                        match out
                                            Err e -> pure (Err ("`" ++ name ++ "`: can't check out " ++ tag v ++ ": " ++ e))
                                            Ok _  -> settle name tmp base k remembered c

# Move a checkout into the cache under its commit, and remember the tag's commit.
partial fn settle name tmp base k remembered c -> r : name~PackageName, tmp~String, base~String, k~String,
                                                      remembered~String, c~Caps, r~Io (Result String (String, String))
    let dir = base ++ "/" ++ k
    do
        there <- exists dir c
        placed <- if there then run "rm" ["-rf", tmp] c else run "mv" [tmp, dir] c
        if placed
            do
                files.write (string.bytes remembered) (string.bytes (k ++ "\n")) c.fs
                pure (Ok (dir, k))
        else
            pure (Err ("could not move `" ++ name ++ "` into " ++ dir))

# ── Resolution ───────────────────────────────────────────────────────────────

# A dependency to visit: as declared, with the directory of the manifest
# that declares it and the package that does.
record Need
    dep~Dep
    base~String
    by~PackageName

# A package version reached: where it is, and its manifest.
record Node
    name~PackageName
    dir~String
    pin~Pinned
    man~Manifest
    by~PackageName

# Where a dependency comes from, to tell two sources with one name apart.
partial fn origin d base -> s : d~Dep, base~String, s~String
    match d.source
        Git url _ -> url
        Path p    -> join base p

partial fn version_of p -> r : p~Pinned, r~Option Version
    match p
        PinnedGit _ v _ -> Some v
        PinnedPath _    -> None

# Has this version of this package been visited?
partial fn visited nodes name p -> r : nodes~List Node, name~PackageName, p~Pinned, r~Bool
    match nodes
        []        -> False
        n :: rest -> (n.name == name and same n.pin p) or visited rest name p

partial fn same a b -> r : a~Pinned, b~Pinned, r~Bool
    match (a, b)
        (PinnedGit _ v _, PinnedGit _ w _) -> v == w
        (PinnedPath x, PinnedPath y)       -> x == y
        _                                  -> False

# The source another node with this name came from, if it differs.
partial fn clash nodes name o -> r : nodes~List Node, name~PackageName, o~String, r~Option Node
    match nodes
        []        -> None
        n :: rest -> if n.name == name and pin_origin n.pin != o then Some n else clash rest name o

partial fn pin_origin p -> s : p~Pinned, s~String
    match p
        PinnedGit u _ _ -> u
        PinnedPath d    -> d

partial fn locked lock name url v -> r : lock~List Locked, name~PackageName, url~String, v~Version, r~Option String
    match lock
        []        -> None
        l :: rest ->
            match l.pin
                PinnedGit u w k -> if l.name == name and u == url and w == v then Some k else locked rest name url v
                PinnedPath _    -> locked rest name url v

internal partial fn read_manifest dir c -> r : dir~String, c~Caps, r~Io (Result String Manifest)
    let path = if dir == "." then "checkers.json" else dir ++ "/checkers.json"
    do
        read <- files.read (string.bytes path) c.fs
        match read
            Err e   -> pure (Err (path ++ ": " ++ files.describe e))
            Ok text ->
                match manifest.read text
                    Ok m  -> pure (Ok m)
                    Err p -> pure (Err (manifest.describe path text p))

partial fn needs m base -> r : m~Manifest, base~String, r~List Need
    list.map (\d -> Need d base m.name) m.deps

# This `checkers`'s version: a package's `toolchain` may not be newer.
internal let TOOLCHAIN = Version 0 1 0

# Visit every package version reached from `todo` (Go's minimal version
# selection reads every manifest it reaches).
partial fn visit root todo nodes lock c -> r : root~String, todo~List Need, nodes~List Node, lock~List Locked,
                                               c~Caps, r~Io (Result String (List Node))
    match todo
        []        -> pure (Ok nodes)
        n :: rest ->
            let name = n.dep.name
            let o = origin n.dep n.base
            match clash nodes name o
                Some other -> pure (Err ("two packages are called `" ++ name ++ "`: " ++ pin_origin other.pin ++ " (for `" ++ other.by ++ "`) and " ++ o ++ " (for `" ++ n.by ++ "`)"))
                None       ->
                    do
                        placed <- place n lock c
                        match placed
                            Err e       -> pure (Err e)
                            Ok (dir, p) ->
                                if visited nodes name p
                                    visit root rest nodes lock c
                                else
                                    do
                                        read <- read_manifest (join root dir) c
                                        match read
                                            Err e -> pure (Err e)
                                            Ok m  ->
                                                if m.name != name
                                                    pure (Err (dir ++ " is the package `" ++ m.name ++ "`, but `" ++ n.by ++ "` calls it `" ++ name ++ "`: a dependency's name must be its package's name"))
                                                else if manifest.older TOOLCHAIN m.toolchain
                                                    pure (Err ("`" ++ name ++ "` needs checkers " ++ manifest.show m.toolchain ++ " or newer; this is " ++ manifest.show TOOLCHAIN))
                                                else
                                                    visit root (rest ++ needs m dir) (Node name dir p m n.by :: nodes) lock c

# Where the needed package is, fetching it if it's from git.
partial fn place n lock c -> r : n~Need, lock~List Locked, c~Caps, r~Io (Result String (String, Pinned))
    match n.dep.source
        Path p    ->
            let dir = join n.base p
            pure (Ok (dir, PinnedPath dir))
        Git url v ->
            do
                fetched <- fetch n.dep.name url v (locked lock n.dep.name url v) c
                match fetched
                    Ok (dir, k) -> pure (Ok (dir, PinnedGit url v k))
                    Err e       -> pure (Err e)

# `1.0.0 (by `shared`)`.
partial fn shown_at n -> s : n~Node, s~String
    match version_of n.pin
        Some v -> manifest.show v ++ " (by `" ++ n.by ++ "`)"
        None   -> pin_origin n.pin ++ " (by `" ++ n.by ++ "`)"

# The chosen node for `name`: the highest version reached (git), or the
# only one (path). An error if two major versions are needed.
partial fn choose nodes name best -> r : nodes~List Node, name~PackageName, best~Option Node, r~Result String Node
    match nodes
        []        ->
            match best
                Some b -> Ok b
                None   -> Err ("internal: no package `" ++ name ++ "`")
        n :: rest ->
            if n.name != name
                choose rest name best
            else
                match best
                    None   -> choose rest name (Some n)
                    Some b ->
                        match (version_of n.pin, version_of b.pin)
                            (Some v, Some w) ->
                                if v.major != w.major
                                    let (lo, hi) = if manifest.older v w then (n, b) else (b, n)
                                    Err ("`" ++ name ++ "` is needed at two major versions: " ++ shown_at lo ++ " and " ++ shown_at hi)
                                else if manifest.older w v
                                    choose rest name (Some n)
                                else
                                    choose rest name best
                            _                -> choose rest name best

fn dep_name d -> s : d~Dep, s~PackageName
    d.name

partial fn has ps name -> r : ps~List Package, name~PackageName, r~Bool
    match ps
        []        -> False
        p :: rest -> p.name == name or has rest name

# The packages of the build: reached from the root through the chosen
# versions only.
partial fn build_list todo nodes acc -> r : todo~List PackageName, nodes~List Node, acc~List Package,
                                            r~Result String (List Package)
    match todo
        []           -> Ok acc
        name :: rest ->
            if has acc name
                build_list rest nodes acc
            else
                match choose nodes name None
                    Err e -> Err e
                    Ok n  ->
                        let uses = list.map dep_name n.man.deps
                        build_list (rest ++ uses) nodes (Package name n.dir uses n.pin :: acc)

# The root package's manifest, its lock file, and its packages.
internal record Build
    root~Manifest
    packages~List Package

partial fn read_lock root c -> r : root~String, c~Caps, r~Io (Result String (List Locked))
    let path = join root "checkers.lock"
    do
        read <- files.read (string.bytes path) c.fs
        match read
            Err _   -> pure (Ok [])
            Ok text ->
                match manifest.read_lock text
                    Ok ls -> pure (Ok ls)
                    Err p -> pure (Err (manifest.describe path text p))

partial fn insert p sorted -> r : p~Locked, sorted~List Locked, r~List Locked
    match sorted
        []        -> [p]
        q :: rest -> if string_less p.name q.name then p :: sorted else q :: insert p rest

partial fn string_less a b -> r : a~String, b~String, r~Bool
    bytes_less (string.bytes a) (string.bytes b) 0

partial fn bytes_less a b i -> r : a~Bytes, b~Bytes, i~Nat, r~Bool
    if i >= len b
        False
    else if i >= len a
        True
    else if a[i] != b[i]
        a[i] < b[i]
    else
        bytes_less a b (i + 1)

partial fn pins ps acc -> r : ps~List Package, acc~List Locked, r~List Locked
    match ps
        []        -> acc
        p :: rest -> pins rest (insert (Locked p.name p.pin) acc)

# Write `checkers.lock` if it changed.
partial fn write_lock root ps c -> r : root~String, ps~List Package, c~Caps, r~Io (Result String Unit)
    let path = join root "checkers.lock"
    let text = string.bytes (manifest.render_lock (pins ps []))
    do
        read <- files.read (string.bytes path) c.fs
        let old = match read
            Ok b  -> b
            Err _ -> b""
        if old == text
            pure (Ok ())
        else
            do
                written <- files.write (string.bytes path) text c.fs
                match written
                    Ok _  -> pure (Ok ())
                    Err e -> pure (Err (path ++ ": " ++ files.describe e))

# Read `checkers.json` in the current directory, resolve and fetch its
# dependencies, and update `checkers.lock`.
internal partial fn resolve c -> r : c~Caps, r~Io (Result String Build)
    resolve_in "." c

# The same for the package in `root`. Paths in its manifest and lock are
# relative to `root`; its packages' directories, to the current directory.
internal partial fn resolve_in root c -> r : root~String, c~Caps, r~Io (Result String Build)
    do
        read <- read_manifest root c
        match read
            Err e -> pure (Err e)
            Ok m  ->
                if manifest.older TOOLCHAIN m.toolchain
                    pure (Err ("this package needs checkers " ++ manifest.show m.toolchain ++ " or newer; this is " ++ manifest.show TOOLCHAIN))
                else
                    do
                        lock_read <- read_lock root c
                        match lock_read
                            Err e   -> pure (Err e)
                            Ok lock ->
                                do
                                    reached <- visit root (needs m ".") [] lock c
                                    match reached
                                        Err e    -> pure (Err e)
                                        Ok nodes ->
                                            match build_list (list.map dep_name m.deps) nodes []
                                                Err e -> pure (Err e)
                                                Ok ps ->
                                                    let ps = reverse ps
                                                    do
                                                        written <- write_lock root ps c
                                                        match written
                                                            Err e -> pure (Err e)
                                                            Ok _  -> pure (Ok (Build m (list.map (from root) ps)))

# A package whose directory is relative to `root`, with its directory
# relative to the current directory.
partial fn from root p -> r : root~String, p~Package, r~Package
    Package p.name (join root p.dir) p.uses p.pin

partial fn package_flags ps -> r : ps~List Package, r~List String
    match ps
        []        -> []
        p :: rest -> ["--package", p.name ++ "=" ++ p.dir] ++ uses_flag p.name p.uses ++ package_flags rest

fn uses_flag name uses -> r : name~String, uses~List PackageName, r~List String
    match uses
        [] -> []
        _  -> ["--uses", name ++ "=" ++ string.join "," uses]

# The flags that tell `ckc` about the build's packages (#608).
internal partial fn flags b -> r : b~Build, r~List String
    package_flags b.packages ++ uses_flag "." (list.map dep_name b.root.deps)
