# lsp.ck — `checkers lsp`, the language server (SPEC §15.5, #601). It
# speaks LSP over standard input and output and runs `ckc check --json` on
# every change, with the open documents as an overlay; a newer change of the
# same document kills its check in progress. Diagnostics are published after
# each of the check's phases (types, closed lemmas, proofs); hover, go to
# definition, references, highlighting and the outline come from the index
# of the document's latest check, waiting for it if needed (#622).

module lsp

import std.future
import std.io (Io)
import std.system (ExitCode, Success, Failure, Proc)
import std.terminal
import std.terminal (Term)
import std.files
import std.files (Fs, File)
import std.proc
import std.proc (Streams, Spawned, Pipe, Discard, Child, Killer)
import std.cown
import std.cown (Cown, Sched)
import std.json
import std.json (Json, Null, Bool, Num, Str, Arr, Obj)
import std.string
import std.string (Digits)
import std.bytes
import std.collection.list
import ck.jsonrpc (Incoming, Message, Malformed, Closed)
import ck.jsonrpc as rpc
import ck.text (as_string)
import ck.text as tx
import ck.format as formatter
import ck.syntax

internal let VERSION = "0.1.0"

# ── State ────────────────────────────────────────────────────────────────────

# An open document.
record Doc
    uri~String
    path~String
    text~Bytes

# A place in a file: lines from 0, columns in bytes.
record Span
    path~String
    line~Nat
    col~Nat
    end_line~Nat
    end_col~Nat

# A name or token of the index (§15.5): its place, its role, where it is
# defined, where `as` gives it its name here, if it does (`x as y` in an
# import), what hovering shows ("" for keywords, comments and so on), and the
# description of what it refers to ("" when there is none, #617).
record Entry
    at~Span
    role~String
    def~Option Span
    alias~Option Span
    type_def~Option Span
    renamable~Bool
    hover~String
    doc~String

# A diagnostic as the compiler gave it, with its phase and its other places
# (`labels`, sent as related information).
record Diag
    at~Span
    phase~String
    json~Json
    labels~List Json

# What the checks share: each root's latest check and diagnostics (a check's
# proof diagnostics stay until its root's next check gets that far, so they
# don't flicker), the index of each file, the requests waiting for one, and
# whether `shutdown` has been answered (then checks publish nothing).
record Shared
    roots~List Root
    index~List Entry
    pending~List Pending
    shutdown~Bool

# One checked file (a root): its latest check (only its results are shown),
# whether the index has the file as that check saw it, the diagnostics
# showing, and its last proof diagnostics. A file's diagnostics are those
# every root has for it (a module two open files import is checked with each).
record Root
    path~String
    gen~Nat
    indexed~Bool
    showing~List Diag
    proofs~List Diag

# A request about a file waiting for its index: its answer is `f` of it.
record Pending
    id~Json
    path~String
    f~(List Entry -> Io (Result String Json))

# The main loop's state: the open documents, the last check's number, and
# a way to end each document's check in progress.
record Server
    docs~List Doc
    gen~Nat
    killers~List (String, Killer)
    shutdown~Bool

# What doesn't change once the client is initialized: the system's
# capabilities, the shared cowns, the compiler and its package flags, and
# whether positions are in UTF-8 (else UTF-16).
record Caps
    fs~Fs
    proc~Proc
    sched~Sched
    term~Term
    out~Cown ()
    shared~Cown Shared
    ckc~Bytes
    flags~List String
    utf8~Bool
    related~Bool

# ── Documents ────────────────────────────────────────────────────────────────

partial fn doc_of uri docs -> r : uri~String, docs~List Doc, r~Option Doc
    match docs
        []        -> None
        d :: rest -> if d.uri == uri then Some d else doc_of uri rest

partial fn doc_at path docs -> r : path~String, docs~List Doc, r~Option Doc
    match docs
        []        -> None
        d :: rest -> if d.path == path then Some d else doc_at path rest

partial fn without uri docs -> r : uri~String, docs~List Doc, r~List Doc
    match docs
        []        -> []
        d :: rest -> if d.uri == uri then without uri rest else d :: without uri rest

# The text of a file: the open document's, else the file's on disk.
partial fn text_of path docs fs -> r : path~String, docs~List Doc, fs~Fs, r~Io Bytes
    match doc_at path docs
        Some d -> pure d.text
        None   ->
            do
                read <- files.read (string.bytes path) fs
                match read
                    Ok b  -> pure b
                    Err _ -> pure b""

# ── Positions ────────────────────────────────────────────────────────────────

# An LSP position for a line and byte column of `text`.
partial fn position text line col utf8 -> j : text~Bytes, line~Nat, col~Nat, utf8~Bool, j~Json
    let c = if utf8 then col else tx.utf16_of (tx.line_at text line) col
    rpc.obj [("line", rpc.num line), ("character", rpc.num c)]

partial fn range_of text s utf8 -> j : text~Bytes, s~Span, utf8~Bool, j~Json
    rpc.obj [("start", position text s.line s.col utf8), ("end", position text s.end_line s.end_col utf8)]

partial fn location s docs fs utf8 -> j : s~Span, docs~List Doc, fs~Fs, utf8~Bool, j~Io Json
    do
        t <- if utf8 then pure b"" else text_of s.path docs fs
        pure (rpc.obj [("uri", Str (tx.uri_of s.path)), ("range", range_of t s utf8)])

partial fn locations ss docs fs utf8 -> r : ss~List Span, docs~List Doc, fs~Fs, utf8~Bool, r~Io (List Json)
    match ss
        []        -> pure []
        s :: rest ->
            do
                l <- location s docs fs utf8
                ls <- locations rest docs fs utf8
                pure (l :: ls)

# The byte column of a request's position.
partial fn byte_col text line ch utf8 -> c : text~Bytes, line~Nat, ch~Nat, utf8~Bool, c~Nat
    if utf8 then ch else tx.byte_of (tx.line_at text line) ch

# ── The compiler's output ────────────────────────────────────────────────────

partial fn pair_at key j -> r : key~String, j~Json, r~Option (Nat, Nat)
    match rpc.get key j
        Some (Arr [l, c]) ->
            match (rpc.nat_of l, rpc.nat_of c)
                (Some a, Some b) -> Some (a, b)
                _                -> None
        _                 -> None

partial fn span_of j -> r : j~Json, r~Option Span
    match (rpc.str_at ["path"] j, pair_at "start" j, pair_at "end" j)
        (Some p, Some (l, c), Some (el, ec)) -> Some (Span p l c el ec)
        _                                    -> None

partial fn str_or key j -> s : key~String, j~Json, s~String
    match rpc.str_at [key] j
        Some s -> s
        None   -> ""

# A compiler diagnostic as an LSP one, without its range (set when published).
# Its other places are related information if the client takes it (`related`),
# else lines of its message, each with its line (and file, if another).
partial fn diagnostic j related -> d : j~Json, related~Bool, d~Json
    let sev = if str_or "severity" j == "error" then 1 else 2
    let label = str_or "label" j
    let places = if related then "" else place_lines (str_or "path" j) (labels_of j)
    let notes = match rpc.get "notes" j
        Some (Arr ns) -> note_lines ns
        _             -> ""
    let help = str_or "help" j
    let more = (if label == "" then "" else "\n" ++ label) ++ places ++ notes ++ (if help == "" then "" else "\nhelp: " ++ help)
    rpc.obj [
        ("severity", rpc.num sev), ("code", Str (str_or "code" j)), ("source", Str "checkers"),
        ("message", Str (str_or "message" j ++ more))]

# A diagnostic's labels, each with its file's path (§15.5: one in the
# diagnostic's own file gives none).
partial fn labels_of j -> r : j~Json, r~List Json
    let path = str_or "path" j
    match rpc.get "labels" j
        Some (Arr ls) -> list.map (\l -> with_path path l) ls
        _             -> []

partial fn with_path path l -> r : path~String, l~Json, r~Json
    match l
        # A path it gives comes first, and is kept.
        Obj fields -> rpc.obj (fields ++ [("path", Str path)])
        other      -> other

# Each other place of a diagnostic in the file `path`, as a line of its message.
partial fn place_lines path ls -> s : path~String, ls~List Json, s~String
    match ls
        []        -> ""
        l :: rest ->
            let at = match span_of l
                Some p ->
                    let line = p.line + 1
                    if p.path == path then string.format" (line {line})" else string.format" ({p.path}:{line})"
                None   -> ""
            "\n" ++ str_or "label" l ++ at ++ place_lines path rest

partial fn note_lines ns -> s : ns~List Json, s~String
    match ns
        []            -> ""
        Str n :: rest -> "\nnote: " ++ n ++ note_lines rest
        _ :: rest     -> note_lines rest

# What a check has read so far, and how many phases it finished.
record Acc
    diags~List Diag
    index~List Entry
    phases~Nat

# Read the compiler's lines until it ends, publishing after each phase.
# Read the compiler's lines up to the end of a phase, or to its end.
partial fn pump out acc g docs c -> r : out~File, acc~Acc, g~Nat, docs~List Doc, c~Caps, r~Io (Acc, File)
    do
        (line, out) <- files.read_line out
        match line
            # The compiler's output can't be read any further: as at its end.
            Err _       -> pure (acc, out)
            Ok None     -> pure (acc, out)
            Ok (Some l) ->
                match json.parse l
                    Err _ -> pump out acc g docs c
                    Ok j  ->
                        let kind = str_or "kind" j
                        if kind == "done"
                            # Stop here: the phase is published by `step`.
                            pure (Acc acc.diags acc.index (acc.phases + 1), out)
                        else if kind == "diagnostic"
                            match span_of j
                                Some s ->
                                    let ls = if c.related then labels_of j else []
                                    let d = Diag s (str_or "phase" j) (diagnostic j c.related) ls
                                    pump out (Acc (d :: acc.diags) acc.index acc.phases) g docs c
                                None   -> pump out acc g docs c
                        else if kind == "name" or kind == "token"
                            match entry_of j
                                Some e -> pump out (Acc acc.diags (e :: acc.index) acc.phases) g docs c
                                None   -> pump out acc g docs c
                        else
                            pump out acc g docs c

# A name or token of the compiler's index.
partial fn entry_of j -> r : j~Json, r~Option Entry
    match span_of j
        Some s ->
            let def = match rpc.get "def" j
                Some d -> span_of d
                None   -> None
            let alias = match rpc.get "alias" j
                Some a -> span_of a
                None   -> None
            let type_def = match rpc.get "type_def" j
                Some d -> span_of d
                None   -> None
            let renamable = rpc.get "renamable" j == Some (Bool True)
            Some (Entry s (str_or "class" j) def alias type_def renamable (str_or "hover" j) (str_or "doc" j))
        None   -> None

partial fn not_proof ds -> r : ds~List Diag, r~List Diag
    match ds
        []        -> []
        d :: rest -> if d.phase == "proofs" then not_proof rest else d :: not_proof rest

partial fn paths_of ds acc -> r : ds~List Diag, acc~List String, r~List String
    match ds
        []        -> acc
        d :: rest -> paths_of rest (if contains acc d.at.path then acc else d.at.path :: acc)

partial fn of_path path ds -> r : path~String, ds~List Diag, r~List Diag
    match ds
        []        -> []
        d :: rest -> if d.at.path == path then d :: of_path path rest else of_path path rest

# After a phase of check `g` of `root`, if it is still the root's latest and
# `shutdown` hasn't been answered: publish the diagnostics, or take the index
# and answer the requests waiting for it.
partial fn publish phase acc g root docs c -> r : phase~String, acc~Acc, g~Nat, root~String, docs~List Doc, c~Caps,
                                                  r~Io Unit
    let sched = c.sched
    when sh = c.shared, turn = c.out using sched
        let before = root_in root sh.roots
        if sh.shutdown or before.gen != g
            pure (sh, turn)
        else if phase == "index"
            # It covers the root's file only.
            let index = acc.index ++ not_in root sh.index
            let roots = Root root g True before.showing before.proofs :: other_roots root sh.roots
            do
                o <- terminal.stdout c.term
                (_, o) <- answer_all (of_root root sh.pending) index o
                files.close o
                pure (Shared roots index (not_of_root root sh.pending) sh.shutdown, turn)
        else
            # Until this check's proofs are known, its root's last ones stay.
            let proofs = if phase == "proofs" then of_phase "proofs" acc.diags else before.proofs
            let showing = not_proof acc.diags ++ proofs
            let roots = Root root g before.indexed showing proofs :: other_roots root sh.roots
            let touched = paths_of showing (paths_of before.showing [])
            do
                o <- terminal.stdout c.term
                (_, o) <- send_all touched (all_showing roots) docs c o
                files.close o
                pure (Shared roots sh.index sh.pending sh.shutdown, turn)

# A check `g` of `root` ended without its index (the compiler failed): if it
# is the root's latest and `shutdown` hasn't been answered, answer the
# requests waiting for it with what there is.
partial fn settle g root c -> r : g~Nat, root~String, c~Caps, r~Io Unit
    let sched = c.sched
    when sh = c.shared, turn = c.out using sched
        let before = root_in root sh.roots
        if sh.shutdown or before.gen != g or before.indexed
            pure (sh, turn)
        else
            let roots = Root root g True before.showing before.proofs :: other_roots root sh.roots
            do
                o <- terminal.stdout c.term
                (_, o) <- answer_all (of_root root sh.pending) sh.index o
                files.close o
                pure (Shared roots sh.index (not_of_root root sh.pending) sh.shutdown, turn)

partial fn answer_all ps index o -> r : ps~List Pending, index~List Entry, o~File, r~Io ((), File)
    match ps
        []        -> pure ((), o)
        p :: rest ->
            do
                result <- p.f index
                (_, o) <- rpc.write (respond p.id result) o
                answer_all rest index o

# The requests about `path`, oldest first.
partial fn of_root path ps -> r : path~String, ps~List Pending, r~List Pending
    match ps
        []        -> []
        p :: rest -> if p.path == path then of_root path rest ++ [p] else of_root path rest

partial fn not_of_root path ps -> r : path~String, ps~List Pending, r~List Pending
    match ps
        []        -> []
        p :: rest -> if p.path == path then not_of_root path rest else p :: not_of_root path rest

# A file never checked counts as indexed: there is nothing to wait for.
partial fn root_in path roots -> r : path~String, roots~List Root, r~Root
    match roots
        []        -> Root path 0 True [] []
        x :: rest -> if x.path == path then x else root_in path rest

partial fn other_roots path roots -> r : path~String, roots~List Root, r~List Root
    match roots
        []        -> []
        x :: rest -> if x.path == path then other_roots path rest else x :: other_roots path rest

# Every root's diagnostics, each once.
partial fn all_showing roots -> r : roots~List Root, r~List Diag
    match roots
        []        -> []
        x :: rest -> add_new x.showing (all_showing rest)

partial fn add_new ds acc -> r : ds~List Diag, acc~List Diag, r~List Diag
    match ds
        []        -> acc
        d :: rest -> add_new rest (if has_diag d acc then acc else d :: acc)

partial fn has_diag d ds -> r : d~Diag, ds~List Diag, r~Bool
    match ds
        []        -> False
        e :: rest -> (e.at == d.at and e.json == d.json) or has_diag d rest

partial fn not_in path es -> r : path~String, es~List Entry, r~List Entry
    match es
        []        -> []
        e :: rest -> if e.at.path == path then not_in path rest else e :: not_in path rest

partial fn of_phase phase ds -> r : phase~String, ds~List Diag, r~List Diag
    match ds
        []        -> []
        d :: rest -> if d.phase == phase then d :: of_phase phase rest else of_phase phase rest

# `publishDiagnostics` for each path.
partial fn send_all paths ds docs c o -> r : paths~List String, ds~List Diag, docs~List Doc, c~Caps, o~File,
                                             r~Io ((), File)
    match paths
        []        -> pure ((), o)
        p :: rest ->
            do
                t <- if c.utf8 then pure b"" else text_of p docs c.fs
                items <- published t (of_path p ds) docs c
                let params = rpc.obj [("uri", Str (tx.uri_of p)), ("diagnostics", Arr items)]
                (_, o) <- rpc.write (rpc.notification "textDocument/publishDiagnostics" params) o
                send_all rest ds docs c o

# Each diagnostic of a file whose text is `t`, as published.
partial fn published t ds docs c -> r : t~Bytes, ds~List Diag, docs~List Doc, c~Caps, r~Io (List Json)
    match ds
        []        -> pure []
        d :: rest ->
            do
                info <- related d.labels docs c.fs c.utf8
                more <- published t rest docs c
                pure (with_range t d info c.utf8 :: more)

partial fn with_range t d info utf8 -> j : t~Bytes, d~Diag, info~List Json, utf8~Bool, j~Json
    let extra = if info == [] then [] else [("relatedInformation", Arr info)]
    match d.json
        Obj fields -> rpc.obj (("range", range_of t d.at utf8) :: fields ++ extra)
        other      -> other

# A diagnostic's other places as related information.
partial fn related ls docs fs utf8 -> r : ls~List Json, docs~List Doc, fs~Fs, utf8~Bool, r~Io (List Json)
    match ls
        []        -> pure []
        l :: rest ->
            do
                more <- related rest docs fs utf8
                match span_of l
                    Some s ->
                        do
                            loc <- location s docs fs utf8
                            pure (rpc.obj [("location", loc), ("message", Str (str_or "label" l))] :: more)
                    None   -> pure more

# ── Checks ───────────────────────────────────────────────────────────────────

# The overlay: each open document's text, by path.
partial fn overlay docs -> j : docs~List Doc, j~Json
    rpc.obj (list.map (\d -> (d.path, Str (as_string d.text))) docs)

partial fn feed input o -> r : input~Bytes, o~File, r~Io ()
    do
        (_, o) <- files.write_bytes input o
        files.close o
        pure ()

# Start a check of `doc`, killing its check in progress (#622 e).
partial fn start doc st c -> r : doc~Doc, st~Server, c~Caps, r~Io Server
    let others = other_killers doc.path st.killers
    let g = st.gen + 1
    let sched = c.sched
    let path = doc.path
    let args = c.flags ++ ["check", "--json", "--overlay", "-", doc.path]
    let docs = st.docs
    do
        match killer_of doc.path st.killers
            Some k -> proc.kill k
            None   -> pure ()
        when sh = c.shared using sched
            let before = root_in path sh.roots
            let roots = Root path g False before.showing before.proofs :: other_roots path sh.roots
            pure (Shared roots sh.index sh.pending sh.shutdown)
        spawned <- proc.spawn c.ckc (list.map string.bytes args) (Streams Pipe Pipe Discard) c.proc
        match spawned
            Err e                           ->
                do
                    show_error ("could not run `" ++ tx.readable c.ckc ++ "`: " ++ files.describe e ++ "; set CKC to the compiler") c
                    settle g doc.path c
                    pure (Server st.docs g others st.shutdown)
            Ok (Spawned child input out ()) ->
                do
                    feed (string.bytes (json.render (overlay st.docs))) input
                    (child, k) <- proc.killer child
                    step out child (Acc [] [] 0) g doc.path docs c
                    pure (Server st.docs g ((doc.path, k) :: others) st.shutdown)

partial fn killer_of path ks -> r : path~String, ks~List (String, Killer), r~Option Killer
    match ks
        []             -> None
        (p, k) :: rest -> if p == path then Some k else killer_of path rest

partial fn other_killers path ks -> r : path~String, ks~List (String, Killer), r~List (String, Killer)
    match ks
        []             -> []
        (p, k) :: rest -> if p == path then other_killers path rest else (p, k) :: other_killers path rest

partial fn kill_all ks -> r : ks~List (String, Killer), r~Io Unit
    match ks
        []             -> pure ()
        (_, k) :: rest ->
            do
                proc.kill k
                kill_all rest

# One phase of a check: read it, publish it, and go on in a new behaviour, so
# the publication (on other cowns) needn't wait for the rest of the output.
# Each behaviour owns the child and its output, and hands them to the next;
# the last closes and waits for them (#643 k: a cown can't hold them).
partial fn step o ch acc g root docs c -> r : o~File, ch~Child, acc~Acc, g~Nat, root~String, docs~List Doc, c~Caps,
                                              r~Io Unit
    let sched = c.sched
    do
        future.fork sched $ do
            (acc2, o2) <- pump o acc g docs c
            if acc2.phases > acc.phases
                do
                    publish (phase_name acc2.phases) acc2 g root docs c
                    step o2 ch acc2 g root docs c
            else
                do
                    files.close o2
                    code <- proc.wait ch
                    # 137: killed by a newer check.
                    match code
                        Ok n if acc2.phases == 0 and n != 137 ->
                            show_error string.format"`{tx.readable c.ckc}` stopped without checking (exit {n})" c
                        _ -> pure ()
                    if acc2.phases < 2 then settle g root c else pure ()
        pure ()

fn phase_name n -> s : n~Nat, s~String
    if n == 1 then "types" else if n == 2 then "index" else if n == 3 then "lemmas" else "proofs"

# ── Requests ─────────────────────────────────────────────────────────────────

fn contains_pos e line col : e~Entry, line~Nat, col~Nat
    e.at.line == line and e.at.end_line == line and e.at.col <= col and col < e.at.end_col

# The name at a position of a file.
partial fn name_at path line col es -> r : path~String, line~Nat, col~Nat, es~List Entry, r~Option Entry
    match es
        []        -> None
        e :: rest ->
            if e.at.path == path and e.hover != "" and contains_pos e line col
                Some e
            else
                name_at path line col rest

# The document and byte position a request is about.
record Where
    doc~Doc
    line~Nat
    col~Nat

partial fn where_of params docs utf8 -> r : params~Json, docs~List Doc, utf8~Bool, r~Option Where
    match (rpc.str_at ["textDocument", "uri"] params, rpc.nat_at ["position", "line"] params,
           rpc.nat_at ["position", "character"] params)
        (Some uri, Some line, Some ch) ->
            match doc_of uri docs
                Some d -> Some (Where d line (byte_col d.text line ch utf8))
                None   -> None
        _                              -> None

partial fn hover w es c -> j : w~Where, es~List Entry, c~Caps, j~Json
    match name_at w.doc.path w.line w.col es
        None   -> Null
        Some e ->
            let doc = if e.doc == "" then "" else "\n\n" ++ e.doc
            let md = rpc.obj [("kind", Str "markdown"), ("value", Str ("```checkers\n" ++ e.hover ++ "\n```" ++ doc))]
            rpc.obj [("contents", md), ("range", range_of w.doc.text e.at c.utf8)]

partial fn definition w es docs c -> j : w~Where, es~List Entry, docs~List Doc, c~Caps, j~Io Json
    match name_at w.doc.path w.line w.col es
        Some e ->
            match e.def
                Some s -> location s docs c.fs c.utf8
                None   -> pure Null
        None   -> pure Null

# Where the type of the name at the position is declared (#653).
partial fn type_definition w es docs c -> j : w~Where, es~List Entry, docs~List Doc, c~Caps, j~Io Json
    match name_at w.doc.path w.line w.col es
        Some e ->
            match e.type_def
                Some s -> location s docs c.fs c.utf8
                None   -> pure Null
        None   -> pure Null

# The places of the name at the position in this file, its declaration
# first, each once.
partial fn occurrences w es -> r : w~Where, es~List Entry, r~List Span
    match name_at w.doc.path w.line w.col es
        Some e ->
            let all = match e.def
                Some d -> d :: uses_of d (sort es) []
                None   -> [e.at]
            spans_in w.doc.path all
        None   -> []

# The other places of the name at the position, in this file (#653).
partial fn highlights w es c -> j : w~Where, es~List Entry, c~Caps, j~Json
    match occurrences w es
        []  -> Null
        all -> Arr (list.map (\s -> rpc.obj [("range", range_of w.doc.text s c.utf8)]) all)

# Whether renaming the name at the position can rename every use (#653):
# its range, to edit in place, or why not.
partial fn prepare_rename w es c -> r : w~Where, es~List Entry, c~Caps, r~Result String Json
    match name_at w.doc.path w.line w.col es
        None   -> Err "there is no name here to rename"
        Some e ->
            # A name in a doc comment's code is indexed apart from the
            # package (#642 f): what it names decides.
            if e.renamable or renamable_as e es
                Ok (range_of w.doc.text e.at c.utf8)
            else
                Err ("`" ++ name_text w.doc.text e.at ++ "` is a module, or the standard library's or a dependency's: it can't be renamed here")

# Is some occurrence of the name `n` is renamable?
partial fn renamable_as n es : n~Entry, es~List Entry
    match es
        []        -> False
        e :: rest -> (n.def != None and same_name n e and e.renamable) or renamable_as n rest

# Do `a` and `b` name one thing by one name: its own, or one `as` gives it?
fn same_name a b : a~Entry, b~Entry
    a.def == b.def and a.alias == b.alias

partial fn spans_in path ss -> r : path~String, ss~List Span, r~List Span
    match ss
        []        -> []
        s :: rest -> if s.path == path then s :: spans_in path rest else spans_in path rest

# Is `name` already a name in the file at `path`?
partial fn named path text name es : path~String, text~Bytes, name~String, es~List Entry
    match es
        []        -> False
        e :: rest -> (e.at.path == path and e.hover != "" and name_text text e.at == name) or named path text name rest

fn upper_first n : n~String
    let b = string.bytes n
    len b > 0 and 'A' <= b[0] and b[0] <= 'Z'

# `new` is a name (§9.1) spelled as `old` is: both capitalised, or neither.
partial fn same_case old new : old~String, new~String
    let b = string.bytes new
    len b > 0 and upper_first old == upper_first new and word_bytes b 0
        and (upper_first new or b[0] == '_' or ('a' <= b[0] and b[0] <= 'z'))

partial fn word_bytes b i : b~Bytes, i~Nat
    if i >= len b
        True
    else
        let c = b[i]
        (('a' <= c and c <= 'z') or ('A' <= c and c <= 'Z') or ('0' <= c and c <= '9') or c == '_') and word_bytes b (i + 1)

# Reply to request `id`, about the file at `path`, with `f` of the index,
# from a behaviour on the shared cown (which holds the index) and the
# output: at once if the index has the file's latest check, else when it
# does (#622 c).
partial fn answer id path f c -> r : id~Json, path~String, f~(List Entry -> Io Json), c~Caps, r~Io Unit
    answer_or id path (\es -> ok (f es)) c

# What `act` gives, as a result that can't fail.
fn ok act -> r : act~Io Json, r~Io (Result String Json)
    do
        j <- act
        pure (Ok j)

# The reply to request `id`: its result, or an error with a message the
# editor shows (`RequestFailed`).
partial fn respond id r -> j : id~Json, r~Result String Json, j~Json
    match r
        Ok j    -> rpc.response id j
        Err msg -> rpc.error_response id (0 - 32803) msg

# As `answer`, where `f` may fail with a message.
partial fn answer_or id path f c -> r : id~Json, path~String, f~(List Entry -> Io (Result String Json)), c~Caps,
                                        r~Io Unit
    let sched = c.sched
    when sh = c.shared, turn = c.out using sched
        if (root_in path sh.roots).indexed
            do
                o <- terminal.stdout c.term
                result <- f sh.index
                (_, o) <- rpc.write (respond id result) o
                files.close o
                pure (sh, turn)
        else
            pure (Shared sh.roots sh.index (Pending id path f :: sh.pending) sh.shutdown, turn)

# Tell the user something went wrong (`window/showMessage`), unless
# `shutdown` has been answered.
partial fn show_error message c -> r : message~String, c~Caps, r~Io Unit
    let params = rpc.obj [("type", rpc.num 1), ("message", Str ("checkers: " ++ message))]
    let sched = c.sched
    when sh = c.shared, turn = c.out using sched
        if sh.shutdown
            pure (sh, turn)
        else
            do
                o <- terminal.stdout c.term
                (_, o) <- rpc.write (rpc.notification "window/showMessage" params) o
                files.close o
                pure (sh, turn)

# Answer `shutdown` (request `id`): first the requests still waiting for an
# index, with what there is; after it, the server sends nothing but replies
# to the requests before it (the checks are killed, and any phase already
# read publishes nothing), so the client hears nothing after the answer.
partial fn shut_down id c -> r : id~Option Json, c~Caps, r~Io Unit
    let sched = c.sched
    when sh = c.shared, turn = c.out using sched
        do
            o <- terminal.stdout c.term
            (_, o) <- answer_all (list.reverse sh.pending) sh.index o
            o <- match id
                Some i ->
                    do
                        (_, o) <- rpc.write (rpc.response i Null) o
                        pure o
                None   -> pure o
            files.close o
            pure (Shared sh.roots sh.index [] True, turn)

# The uses of the name under the cursor in the open files' indexes, and its
# definition if `declaration` (#622 f).
partial fn references w es declaration docs c -> j : w~Where, es~List Entry, declaration~Bool, docs~List Doc,
                                                     c~Caps, j~Io Json
    match name_at w.doc.path w.line w.col es
        Some e ->
            match e.def
                Some d ->
                    let uses = uses_of d (sort es) []
                    let all = if declaration then d :: uses else uses
                    do
                        ls <- locations all docs c.fs c.utf8
                        pure (Arr ls)
                None   -> pure (Arr [])
        None   -> pure Null

# The places of the names defined at `d` (but `d`), each once.
partial fn uses_of d es acc -> r : d~Span, es~List Entry, acc~List Span, r~List Span
    match es
        []        -> list.reverse acc
        e :: rest ->
            let new = e.def == Some d and e.at != d and not (contains acc e.at)
            uses_of d rest (if new then e.at :: acc else acc)

# Reply with a value that needs no index, in order with the other replies.
partial fn reply msg c -> r : msg~Json, c~Caps, r~Io Unit
    let sched = c.sched
    when turn = c.out using sched
        do
            o <- terminal.stdout c.term
            (_, o) <- rpc.write msg o
            files.close o
            pure turn

# ── The package's index (#648) ──────────────────────────────────────────────

# Reply to request `id` with `f` of the index of every module of `w`'s
# package (`ckc index`, with the open documents as an overlay), read in a
# behaviour of its own.
partial fn with_package id w docs c f -> r : id~Json, w~Where, docs~List Doc, c~Caps,
                                             f~(List Entry -> Io (Result String Json)), r~Io Unit
    let args = c.flags ++ ["index", "--overlay", "-", w.doc.path]
    do
        spawned <- proc.spawn c.ckc (list.map string.bytes args) (Streams Pipe Pipe Discard) c.proc
        match spawned
            Err e                           ->
                do
                    show_error ("could not run `" ++ tx.readable c.ckc ++ "`: " ++ files.describe e ++ "; set CKC to the compiler") c
                    reply (rpc.response id Null) c
            Ok (Spawned child input out ()) ->
                do
                    feed (string.bytes (json.render (overlay docs))) input
                    let sched = c.sched
                    future.fork sched $ do
                        (es, o2) <- read_entries out []
                        files.close o2
                        proc.wait child
                        result <- f es
                        reply (respond id result) c
                    pure ()

# The names `ckc index` writes.
partial fn read_entries out acc -> r : out~File, acc~List Entry, r~Io (List Entry, File)
    do
        (line, out) <- files.read_line out
        match line
            # The compiler's output can't be read any further: as at its end.
            Err _       -> pure (acc, out)
            Ok None     -> pure (acc, out)
            Ok (Some l) ->
                match json.parse l
                    Ok j if str_or "kind" j == "name" ->
                        match entry_of j
                            Some e -> read_entries out (e :: acc)
                            None   -> read_entries out acc
                    _ -> read_entries out acc

# The places in every file of the package where what the name at `w` names
# has that name, each once: first where it is given it, its declaration or
# the `as` in an import's list.
partial fn everywhere w es -> r : w~Where, es~List Entry, r~List Span
    match name_at w.doc.path w.line w.col es
        Some e ->
            let given = if e.alias == None then e.def else e.alias
            match given
                Some d -> d :: named_as e d (sort es) []
                None   -> [e.at]
        None   -> []

# The places of the name `n` is (but `d`, where it is given), each once.
partial fn named_as n d es acc -> r : n~Entry, d~Span, es~List Entry, acc~List Span, r~List Span
    match es
        []        -> list.reverse acc
        e :: rest ->
            let new = same_name n e and e.at != d and not (contains acc e.at)
            named_as n d rest (if new then e.at :: acc else acc)

# The paths of `ss`, each once.
partial fn paths_in ss acc -> r : ss~List Span, acc~List String, r~List String
    match ss
        []        -> list.reverse acc
        s :: rest -> paths_in rest (if contains acc s.path then acc else s.path :: acc)

# Rename the name at `w` at each of its places in the package (#648): one
# file's edits per path. The new name must be spelled as the old one is (a
# lower-case or a capitalised name, §9.1), not be a keyword, and not be a
# name any of those files has already.
partial fn rename w es new docs c -> r : w~Where, es~List Entry, new~String, docs~List Doc, c~Caps,
                                         r~Io (Result String Json)
    match prepare_rename w es c
        Err msg -> pure (Err msg)
        Ok _    ->
            let old = match name_at w.doc.path w.line w.col es
                Some e -> name_text w.doc.text e.at
                None   -> ""
            let places = everywhere w es
            let paths = paths_in places []
            do
                taken <- taken_in paths new es docs c
                if not (same_case old new)
                    pure (Err ("`" ++ new ++ "` isn't a name like `" ++ old ++ "`: " ++ (if upper_first old then "start it with a capital letter" else "start it with a lower-case letter or `_`") ++ ", then letters, digits and `_`"))
                else if contains syntax.KEYWORDS (string.bytes new)
                    pure (Err ("`" ++ new ++ "` is a keyword"))
                else if new == old
                    pure (Ok (rpc.obj [("changes", rpc.obj [])]))
                else
                    match taken
                        Some p -> pure (Err ("`" ++ new ++ "` is already a name in " ++ p ++ ": renaming to it could change what a name refers to"))
                        None   ->
                            do
                                edits <- edits_by paths places new docs c
                                pure (Ok (rpc.obj [("changes", rpc.obj edits)]))

# The first of `paths` that already has `name` as a name.
partial fn taken_in paths name es docs c -> r : paths~List String, name~String, es~List Entry, docs~List Doc, c~Caps,
                                                r~Io (Option String)
    match paths
        []        -> pure None
        p :: rest ->
            do
                text <- text_of p docs c.fs
                if named p text name es then pure (Some p) else taken_in rest name es docs c

# For each path, its edits: `new` at each of the places in it.
partial fn edits_by paths places new docs c -> r : paths~List String, places~List Span, new~String, docs~List Doc, c~Caps,
                                                   r~Io (List (String, Json))
    match paths
        []        -> pure []
        p :: rest ->
            do
                text <- if c.utf8 then pure b"" else text_of p docs c.fs
                let edits = list.map (\s -> rpc.obj [("range", range_of text s c.utf8), ("newText", Str new)]) (spans_in p places)
                others <- edits_by rest places new docs c
                pure ((tx.uri_of p, Arr edits) :: others)

# ── Completion (#626) ────────────────────────────────────────────────────────

# Completion at `w`: `ckc complete` on the document, with the open documents
# as an overlay, its output read in a behaviour of its own; it neither waits
# for the document's check nor stops it.
partial fn complete id w docs c -> r : id~Json, w~Where, docs~List Doc, c~Caps, r~Io Unit
    let args = c.flags ++ ["complete", "--overlay", "-", w.doc.path, string.display w.line [], string.display w.col []]
    do
        spawned <- proc.spawn c.ckc (list.map string.bytes args) (Streams Pipe Pipe Discard) c.proc
        match spawned
            Err e                           ->
                do
                    show_error ("could not run `" ++ tx.readable c.ckc ++ "`: " ++ files.describe e ++ "; set CKC to the compiler") c
                    reply (rpc.response id Null) c
            Ok (Spawned child input out ()) ->
                do
                    feed (string.bytes (json.render (overlay docs))) input
                    let sched = c.sched
                    let text = w.doc.text
                    future.fork sched $ do
                        (items, o2) <- read_items out text c None [] 0
                        files.close o2
                        proc.wait child
                        let list = rpc.obj [("isIncomplete", Bool False), ("items", Arr items)]
                        reply (rpc.response id list) c
                    pure ()

# The candidates `ckc complete` writes, as completion items, in its order.
partial fn read_items out text c range acc n -> r : out~File, text~Bytes, c~Caps, range~Option Json, acc~List Json,
                                                    n~Nat, r~Io (List Json, File)
    do
        (line, out) <- files.read_line out
        match line
            # The compiler's output can't be read any further: as at its end.
            Err _       -> pure (list.reverse acc, out)
            Ok None     -> pure (list.reverse acc, out)
            Ok (Some l) ->
                match json.parse l
                    Err _ -> read_items out text c range acc n
                    Ok j  ->
                        let kind = str_or "kind" j
                        if kind == "complete"
                            match (pair_at "start" j, pair_at "end" j)
                                (Some (l1, c1), Some (l2, c2)) ->
                                    let r = rpc.obj [("start", position text l1 c1 c.utf8), ("end", position text l2 c2 c.utf8)]
                                    read_items out text c (Some r) acc n
                                _                              -> read_items out text c range acc n
                        else if kind == "candidate"
                            read_items out text c range (item j range n :: acc) (n + 1)
                        else
                            read_items out text c range acc n

# A candidate as a completion item: it replaces the word being typed, and
# is ordered as the compiler gave it.
partial fn item j range n -> r : j~Json, range~Option Json, n~Nat, r~Json
    let label = str_or "label" j
    let detail = str_or "detail" j
    let doc = str_or "doc" j
    let base = [("label", Str label), ("kind", rpc.num (item_kind (str_or "class" j))), ("sortText", Str (sort_key n)),
                ("filterText", Str label)]
    let d = if detail == "" then [] else [("detail", Str detail)]
    let m = if doc == "" then [] else [("documentation", rpc.obj [("kind", Str "markdown"), ("value", Str doc)])]
    let e = match range
        Some r -> [("textEdit", rpc.obj [("range", r), ("newText", Str label)])]
        None   -> []
    rpc.obj (base ++ d ++ m ++ e)

# LSP's `CompletionItemKind` for a candidate's role (its `class`).
fn item_kind role -> k : role~String, k~Nat
    if role == "keyword"
        14
    else if role == "function" or role == "lemma"
        3
    else if role == "constant"
        21
    else if role == "type"
        7
    else if role == "class"
        8
    else if role == "constructor"
        4
    else if role == "field"
        5
    else if role == "type parameter"
        25
    else if role == "module"
        9
    else
        6

# `0042`: the order of item `n`, as text that sorts like it.
fn sort_key n -> s : n~Nat, s~String
    string.display n [Digits 4]

# The semantic token types and modifiers (`initialize`'s legend).
let TOKEN_TYPES = ["namespace", "type", "enumMember", "property", "function", "parameter", "variable",
                   "keyword", "comment", "string", "number"]
let TOKEN_MODIFIERS = ["declaration", "readonly"]

fn type_index role -> n : role~String, n~Nat
    position_in role ["module", "type", "constructor", "field", "function", "parameter", "variable", "keyword",
                      "comment", "string", "number", "lemma", "constant", "test"] 0

# Lemmas and tests are shown as functions, constants as (read-only) variables.
fn position_in role names k -> n : role~String, names~List String, k~Nat, n~Nat
    match names
        []        -> 10
        x :: rest ->
            if x == role
                if k == 11 or k == 13 then 4 else if k == 12 then 6 else k
            else
                position_in role rest (k + 1)

fn is_declaration e : e~Entry
    match e.def
        Some d -> d.path == e.at.path and d.line == e.at.line and d.col == e.at.col
        None   -> False

fn modifiers e -> n : e~Entry, n~Nat
    (if is_declaration e then 1 else 0) + (if e.role == "constant" then 2 else 0)

fn before a b : a~Entry, b~Entry
    a.at.line < b.at.line or (a.at.line == b.at.line and a.at.col < b.at.col)

partial fn merge xs ys -> r : xs~List Entry, ys~List Entry, r~List Entry
    match (xs, ys)
        ([], _)            -> ys
        (_, [])            -> xs
        (x :: xr, y :: yr) -> if before y x then y :: merge xs yr else x :: merge xr ys

partial fn halves xs l r -> out : xs~List Entry, l~List Entry, r~List Entry, out~(List Entry, List Entry)
    match xs
        []             -> (l, r)
        [x]            -> (x :: l, r)
        x :: y :: rest -> halves rest (x :: l) (y :: r)

partial fn sort xs -> r : xs~List Entry, r~List Entry
    match xs
        []  -> []
        [x] -> [x]
        _   ->
            let (a, b) = halves xs [] []
            merge (sort a) (sort b)

partial fn in_file path es -> r : path~String, es~List Entry, r~List Entry
    match es
        []        -> []
        e :: rest -> if e.at.path == path and e.at.line == e.at.end_line then e :: in_file path rest else in_file path rest

# Drop entries at the same place as the one before (a name met twice).
partial fn distinct es prev -> r : es~List Entry, prev~Option Entry, r~List Entry
    match es
        []        -> []
        e :: rest ->
            match prev
                Some p if p.at.line == e.at.line and p.at.col == e.at.col -> distinct rest prev
                _ -> e :: distinct rest (Some e)

# The encoded tokens: five numbers each, relative to the one before.
partial fn encode es text utf8 pl pc -> r : es~List Entry, text~Bytes, utf8~Bool, pl~Nat, pc~Nat, r~List Json
    match es
        []        -> []
        e :: rest ->
            let line = if utf8 then b"" else tx.line_at text e.at.line
            let col = if utf8 then e.at.col else tx.utf16_of line e.at.col
            let stop = if utf8 then e.at.end_col else tx.utf16_of line e.at.end_col
            let dl = if e.at.line >= pl then e.at.line - pl else 0
            let dc = if dl == 0 and col >= pc then col - pc else col
            let n = if stop >= col then stop - col else 0
            rpc.num dl :: rpc.num dc :: rpc.num n :: rpc.num (type_index e.role) :: rpc.num (modifiers e)
                :: encode rest text utf8 e.at.line col

partial fn semantic_tokens doc es c -> j : doc~Doc, es~List Entry, c~Caps, j~Json
    let mine = distinct (sort (in_file doc.path es)) None
    rpc.obj [("data", Arr (encode mine doc.text c.utf8 0 0))]

# The outline: the file's declarations.
fn symbol_kind role -> n : role~String, n~Nat
    if role == "type"
        23
    else if role == "constructor"
        22
    else if role == "constant"
        14
    else if role == "field"
        8
    else
        12

fn outlined e : e~Entry
    is_declaration e and (e.role == "function" or e.role == "lemma" or e.role == "test" or e.role == "type"
                          or e.role == "constructor" or e.role == "constant" or e.role == "field")

partial fn name_text text s -> r : text~Bytes, s~Span, r~String
    let line = tx.line_at text s.line
    if s.col <= s.end_col and s.end_col <= len line
        as_string (bytes.slice line s.col s.end_col)
    else
        ""

partial fn symbols doc es c -> j : doc~Doc, es~List Entry, c~Caps, j~Json
    let mine = distinct (sort (in_file doc.path es)) None
    Arr (symbol_list mine doc c)

partial fn symbol_list es doc c -> r : es~List Entry, doc~Doc, c~Caps, r~List Json
    match es
        []        -> []
        e :: rest ->
            if outlined e
                let loc = rpc.obj [("uri", Str doc.uri), ("range", range_of doc.text e.at c.utf8)]
                let s = rpc.obj [("name", Str (name_text doc.text e.at)), ("kind", rpc.num (symbol_kind e.role)),
                                 ("location", loc)]
                s :: symbol_list rest doc c
            else
                symbol_list rest doc c

# The whole document, formatted: one edit, or none.
partial fn formatting doc c -> j : doc~Doc, c~Caps, j~Json
    match formatter.format doc.text
        Err _  -> Arr []
        Ok out ->
            if out == doc.text
                Arr []
            else
                let lines = tx.line_count doc.text
                let whole = rpc.obj [
                    ("start", rpc.obj [("line", rpc.num 0), ("character", rpc.num 0)]),
                    ("end", rpc.obj [("line", rpc.num (lines + 1)), ("character", rpc.num 0)])]
                Arr [rpc.obj [("range", whole), ("newText", Str (as_string out))]]

# A new line's indentation (#644): typed after a line break, the edit that
# gives line `line` the indentation the lines before it call for.
partial fn on_type doc line -> j : doc~Doc, line~Nat, j~Json
    let text = doc.text
    let here = tx.line_at text line
    let before = match tx.line_start text line
        Some i if i <= len text -> bytes.slice text 0 i
        _ -> text
    let first = first_token here
    match syntax.lex before
        Err _    -> Arr []
        Ok lines ->
            let want = syntax.indent_after lines first
            let now = spaces here 0
            if want == now
                Arr []
            else
                let range = rpc.obj [
                    ("start", rpc.obj [("line", rpc.num line), ("character", rpc.num 0)]),
                    ("end", rpc.obj [("line", rpc.num line), ("character", rpc.num now)])]
                Arr [rpc.obj [("range", range), ("newText", Str (blanks want))]]

# The first token of a line, if it has one.
partial fn first_token line -> r : line~Bytes, r~Option syntax.Tok
    match syntax.lex line
        Ok (l :: _) ->
            match l.toks
                t :: _ -> Some t
                []     -> None
        _           -> None

# `n` spaces.
fn blanks n -> s : n~Nat, s~String
    if n == 0 then "" else " " ++ blanks (n - 1)

# The number of spaces `line` starts with, from `i`.
partial fn spaces line i -> n : line~Bytes, i~Nat, n~Nat
    if i < len line and line[i] == ' ' then spaces line (i + 1) else i

# ── The main loop ────────────────────────────────────────────────────────────

partial fn strings xs -> r : xs~List String, r~List Json
    list.map (\x -> Str x) xs

partial fn capabilities utf8 -> j : utf8~Bool, j~Json
    let legend = rpc.obj [("tokenTypes", Arr (strings TOKEN_TYPES)), ("tokenModifiers", Arr (strings TOKEN_MODIFIERS))]
    let caps = rpc.obj [
        ("positionEncoding", Str (if utf8 then "utf-8" else "utf-16")),
        ("textDocumentSync", rpc.obj [("openClose", Bool True), ("change", rpc.num 1)]),
        ("hoverProvider", Bool True),
        ("definitionProvider", Bool True),
        ("referencesProvider", Bool True),
        ("typeDefinitionProvider", Bool True),
        ("documentHighlightProvider", Bool True),
        ("renameProvider", rpc.obj [("prepareProvider", Bool True)]),
        ("documentFormattingProvider", Bool True),
        ("documentOnTypeFormattingProvider", rpc.obj [("firstTriggerCharacter", Str "\n")]),
        ("documentSymbolProvider", Bool True),
        ("completionProvider", rpc.obj [("triggerCharacters", Arr [Str ".", Str "["])]),
        ("semanticTokensProvider", rpc.obj [("legend", legend), ("full", Bool True)])]
    rpc.obj [("capabilities", caps), ("serverInfo", rpc.obj [("name", Str "checkers"), ("version", Str VERSION)])]

# Whether the client takes a diagnostic's related information.
partial fn takes_related params -> r : params~Json, r~Bool
    rpc.at ["capabilities", "textDocument", "publishDiagnostics", "relatedInformation"] params == Some (Bool True)

# Whether the client offers UTF-8 positions.
partial fn offers_utf8 params -> r : params~Json, r~Bool
    match rpc.at ["capabilities", "general", "positionEncodings"] params
        Some (Arr es) -> contains es (Str "utf-8")
        _             -> False

partial fn opened params -> r : params~Json, r~Option Doc
    match (rpc.str_at ["textDocument", "uri"] params, rpc.str_at ["textDocument", "text"] params)
        (Some uri, Some t) ->
            match tx.path_of uri
                Some p -> Some (Doc uri p (string.bytes t))
                None   -> None
        _                  -> None

# The text of the last full-text change.
partial fn changed params -> r : params~Json, r~Option Doc
    match (rpc.str_at ["textDocument", "uri"] params, rpc.get "contentChanges" params)
        (Some uri, Some (Arr cs)) ->
            match (tx.path_of uri, last_text cs None)
                (Some p, Some t) -> Some (Doc uri p (string.bytes t))
                _                -> None
        _                         -> None

partial fn last_text cs found -> r : cs~List Json, found~Option String, r~Option String
    match cs
        []        -> found
        c :: rest ->
            match rpc.str_at ["text"] c
                Some t -> last_text rest (Some t)
                None   -> last_text rest found

# Handle one message; `None` when the server should stop, with its exit code.
partial fn handle m st c -> r : m~Json, st~Server, c~Caps, r~Io (Server, Option ExitCode)
    let method = match rpc.str_at ["method"] m
        Some x -> x
        None   -> ""
    let id = rpc.get "id" m
    let params = match rpc.get "params" m
        Some p -> p
        None   -> Null
    let docs = st.docs
    let keep = (st, None)
    if method == "exit"
        pure (st, Some (if st.shutdown then Success else Failure 1))
    else if st.shutdown
        # After `shutdown`, a request is an error and a notification is ignored.
        do
            match id
                Some i -> reply (rpc.error_response i (0 - 32600) "the server is shutting down") c
                None   -> pure ()
            pure keep
    else if method == "shutdown"
        do
            kill_all st.killers
            shut_down id c
            pure (Server st.docs st.gen [] True, None)
    else if method == "textDocument/didOpen" or method == "textDocument/didChange"
        let d = if method == "textDocument/didOpen" then opened params else changed params
        match d
            Some doc ->
                let st2 = Server (doc :: without doc.uri st.docs) st.gen st.killers st.shutdown
                do
                    st3 <- start doc st2 c
                    pure (st3, None)
            None     -> pure keep
    else if method == "textDocument/didClose"
        match rpc.str_at ["textDocument", "uri"] params
            Some uri -> pure (Server (without uri st.docs) st.gen st.killers st.shutdown, None)
            None     -> pure keep
    else
        match id
            None   -> pure keep
            Some i ->
                let utf8 = c.utf8
                if method == "textDocument/hover" or method == "textDocument/definition"
                    or method == "textDocument/references" or method == "textDocument/typeDefinition"
                    or method == "textDocument/documentHighlight" or method == "textDocument/prepareRename"
                    or method == "textDocument/rename"
                    do
                        match where_of params docs utf8
                            Some w ->
                                let path = w.doc.path
                                if method == "textDocument/hover"
                                    answer i path (\es -> pure (hover w es c)) c
                                else if method == "textDocument/definition"
                                    answer i path (\es -> definition w es docs c) c
                                else if method == "textDocument/typeDefinition"
                                    answer i path (\es -> type_definition w es docs c) c
                                else if method == "textDocument/documentHighlight"
                                    answer i path (\es -> pure (highlights w es c)) c
                                else if method == "textDocument/prepareRename"
                                    with_package i w docs c (\es -> pure (prepare_rename w es c))
                                else if method == "textDocument/rename"
                                    let new = match rpc.str_at ["newName"] params
                                        Some n -> n
                                        None   -> ""
                                    with_package i w docs c (\es -> rename w es new docs c)
                                else
                                    let decl = rpc.at ["context", "includeDeclaration"] params == Some (Bool True)
                                    with_package i w docs c (\es -> ok (references w es decl docs c))
                            None   -> reply (rpc.response i Null) c
                        pure keep
                else if method == "textDocument/completion"
                    do
                        match where_of params docs utf8
                            Some w -> complete i w docs c
                            None   -> reply (rpc.response i Null) c
                        pure keep
                else if method == "textDocument/onTypeFormatting"
                    do
                        match (rpc.str_at ["textDocument", "uri"] params, rpc.nat_at ["position", "line"] params)
                            (Some uri, Some line) ->
                                match doc_of uri docs
                                    Some doc -> reply (rpc.response i (on_type doc line)) c
                                    None     -> reply (rpc.response i Null) c
                            _                     -> reply (rpc.response i Null) c
                        pure keep
                else if method == "textDocument/semanticTokens/full" or method == "textDocument/documentSymbol"
                    or method == "textDocument/formatting"
                    do
                        match rpc.str_at ["textDocument", "uri"] params
                            Some uri ->
                                match doc_of uri docs
                                    Some doc ->
                                        if method == "textDocument/semanticTokens/full"
                                            answer i doc.path (\es -> pure (semantic_tokens doc es c)) c
                                        else if method == "textDocument/documentSymbol"
                                            answer i doc.path (\es -> pure (symbols doc es c)) c
                                        else
                                            reply (rpc.response i (formatting doc c)) c
                                    None     -> reply (rpc.response i Null) c
                            None     -> reply (rpc.response i Null) c
                        pure keep
                else
                    do
                        reply (rpc.error_response i (0 - 32601) ("unknown method `" ++ method ++ "`")) c
                        pure keep

partial fn serve input st c -> r : input~File, st~Server, c~Caps, r~Io (ExitCode, File)
    do
        (m, input) <- rpc.read input
        match m
            Closed      -> pure (Failure 1, input)
            Malformed _ -> serve input st c
            Message msg ->
                do
                    (st2, stop) <- handle msg st c
                    match stop
                        Some code -> pure (code, input)
                        None      -> serve input st2 c

# Wait for `initialize`, answer it, then serve.
partial fn begin input c -> r : input~File, c~Caps, r~Io (ExitCode, File)
    do
        (m, input) <- rpc.read input
        match m
            Closed      -> pure (Failure 1, input)
            Malformed _ -> begin input c
            Message msg ->
                match (rpc.str_at ["method"] msg, rpc.get "id" msg)
                    (Some "initialize", Some id) ->
                        let params = match rpc.get "params" msg
                            Some p -> p
                            None   -> Null
                        let utf8 = offers_utf8 params
                        let related = takes_related params
                        let c2 = Caps c.fs c.proc c.sched c.term c.out c.shared c.ckc c.flags utf8 related
                        do
                            reply (rpc.response id (capabilities utf8)) c2
                            serve input (Server [] 0 [] False) c2
                    (Some "exit", _)             -> pure (Failure 1, input)
                    (_, Some id)                 ->
                        do
                            reply (rpc.error_response id (0 - 32002) "the server is not initialized") c
                            begin input c
                    _                            -> begin input c

# `checkers lsp`: serve on standard input and output, running `ckc` (with
# `flags`, a package's) for checks. `main` is a behaviour on its own fiber
# (#610), so the checks' behaviours run while this loop waits for input.
internal partial fn run ckc flags term fs p sched -> code : ckc~Bytes, flags~List String, term~Term, fs~Fs, p~Proc,
                                                            sched~Sched, code~Io ExitCode
    do
        out <- cown.new () sched
        shared <- cown.new (Shared [] [] [] False) sched
        let c = Caps fs p sched term out shared ckc flags False False
        input <- terminal.stdin term
        (code, rest) <- begin input c
        files.close rest
        pure code
