# doc.ck — `checkers doc` and `checkers site` (SPEC §15.6, #623): a
# package's documentation, and the language's site, each page as Markdown
# and as HTML rendered from it.

module doc

import std.system (Env, ExitCode, Success, Failure, Proc)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.files (Fs, Entry)
import std.files
import std.proc
import std.json
import std.json (Json, Null, Bool, Str, Arr)
import std.string (debug)
import std.string
import std.bytes
import std.collection.list
import ck.jsonrpc as rpc
import ck.literate (Symbol, Warning, Context, Compiler)
import ck.literate as lit
import ck.manifest (PackageName)
import ck.manifest
import ck.packages (Caps)
import ck.packages
import ck.text (ends_with, bytes_end_with, hidden, join_path, as_string, readable)

internal let USAGE = string.concat [
    "usage: checkers doc DIR -o OUT [--name NAME] [--root PATH] [--label TEXT]\n",
    "       checkers site SRC -o OUT\n\n",
    "`doc` documents the package in DIR (every .ck file under it): OUT/NAME/index and\n",
    "OUT/NAME/MODULE, each as .md and .html; DIR/README.md, if any, describes the package.\n",
    "NAME defaults to the name in DIR/checkers.json, else to DIR's name; the code blocks\n",
    "may import the dependencies DIR/checkers.json declares. PATH is the way\n",
    "from those pages to the site's root (default ../..); TEXT names the version.\n",
    "`site` renders each SRC/PAGE.md to OUT/PAGE.md and OUT/PAGE.html, and writes\n",
    "OUT/llms.txt, a list of every Markdown page under OUT."]

# ── Paths ────────────────────────────────────────────────────────────────────

# The last part of a path.
partial fn base_name path -> r : path~String, r~String
    let b = string.bytes (trim_slash path)
    as_string (bytes.slice b (after_slash b (len b)) (len b))

partial fn after_slash b i -> r : b~Bytes, i~Nat, i <= len b, r~Nat, r <= len b
    if i == 0 then 0 else if b[i - 1] == '/' then i else after_slash b (i - 1)

partial fn trim_slash path -> r : path~String, r~String
    let b = string.bytes path
    if len b > 1 and b[len b - 1] == '/' then trim_slash (as_string (bytes.slice b 0 (len b - 1))) else path

# The files under `dir` whose names end with `suffix`, sorted, as paths
# below `dir` (`a/b.ck`). Their paths are written into pages and given to
# `ckc`, so they must be text: a name that isn't UTF-8 is an error.
partial fn files_under dir rel suffix fs -> r : dir~String, rel~String, suffix~String, fs~Fs,
                                                r~Io (Result String (List String))
    do
        listed <- files.list (string.bytes (join_path dir rel)) fs
        match listed
            Ok es -> entries dir rel suffix es fs
            Err _ -> pure (Ok [])

partial fn entries dir rel suffix es fs -> r : dir~String, rel~String, suffix~String, es~List Entry, fs~Fs,
                                               r~Io (Result String (List String))
    match es
        []        -> pure (Ok [])
        e :: rest ->
            let wanted = e.dir and not (hidden e.name) or not e.dir and bytes_end_with e.name (string.bytes suffix)
            match string.from_utf8 e.name
                None if wanted ->
                    pure (Err (join_path dir rel ++ ": the name " ++ debug e.name ++ " isn't UTF-8"))
                Some name if wanted ->
                    let path = join_path rel name
                    do
                        here <- if e.dir then files_under dir path suffix fs else pure (Ok [path])
                        others <- entries dir rel suffix rest fs
                        pure (both here others)
                _ -> entries dir rel suffix rest fs

fn both a b -> r : a~Result String (List String), b~Result String (List String), r~Result String (List String)
    match (a, b)
        (Ok xs, Ok ys) -> Ok (xs ++ ys)
        (Err e, _)     -> Err e
        (_, Err e)     -> Err e

# ── Pages ────────────────────────────────────────────────────────────────────

let STYLE = string.concat [
    ":root{--fg:#1d1f21;--muted:#5c6166;--bg:#fdfdfc;--panel:#f3f2ee;--line:#dedcd5;--accent:#8a3324;",
    "--kw:#8a3324;--ty:#1f5f8b;--st:#3d6b2e;--nu:#7a4f9a;--co:#7c7f84}",
    "@media (prefers-color-scheme:dark){:root{--fg:#e6e4df;--muted:#a3a19b;--bg:#17181a;--panel:#212226;",
    "--line:#34363b;--accent:#e08a6f;--kw:#e08a6f;--ty:#7fb4dd;--st:#a3c98b;--nu:#c9a3e0;--co:#8b8e94}}",
    "*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--fg);",
    "font:16px/1.6 -apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif}",
    "header{border-bottom:1px solid var(--line);padding:12px 16px}",
    "header nav{max-width:820px;margin:0 auto;display:flex;gap:18px;align-items:baseline;flex-wrap:wrap}",
    ".wide header nav{max-width:1160px}",
    "header a{color:var(--fg);text-decoration:none}header .home{font-weight:700}",
    "header .end{margin-left:auto;display:flex;gap:12px;align-items:center}",
    "header .stars{display:inline-flex;align-items:center;gap:6px;font-size:14px;line-height:1.4;padding:2px 10px;",
    "border:1px solid var(--line);border-radius:6px;background:var(--panel)}header .stars:hover{border-color:var(--accent)}",
    "header .stars .n{font-variant-numeric:tabular-nums;color:var(--muted)}header .stars .n:empty{display:none}",
    "header select{font:inherit;font-size:14px;color:var(--fg);background:var(--panel);",
    "border:1px solid var(--line);border-radius:4px;padding:1px 4px}",
    "main{max-width:820px;margin:0 auto;padding:16px 16px 64px}",
    ".layout{max-width:1160px;margin:0 auto;display:grid;grid-template-columns:240px minmax(0,1fr)}",
    ".layout main{max-width:none;margin:0;min-width:0;padding-left:32px}",
    "nav.side{position:sticky;top:0;align-self:start;max-height:100vh;overflow-y:auto;",
    "padding:24px 16px;font-size:14px;border-right:1px solid var(--line)}",
    "nav.side .crumb{font:600 15px/1.4 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;margin-bottom:12px}",
    "nav.side ul{list-style:none;margin:0;padding:0}nav.side li{margin:3px 0}",
    "nav.side li a{color:var(--fg);text-decoration:none;font-family:ui-monospace,SFMono-Regular,Menlo,monospace}",
    "nav.side li a:hover{color:var(--accent)}nav.side .kind{color:var(--muted)}",
    "nav.side ul.pages li a{font-family:inherit}nav.side ul.pages li.here a{font-weight:600}",
    "@media (max-width:760px){.layout{display:block}.layout main{padding-left:16px}",
    "nav.side{position:static;max-height:none;border-right:0;border-bottom:1px solid var(--line);padding:16px}",
    "nav.side ul{display:flex;flex-wrap:wrap;gap:2px 16px}nav.side li{margin:0}}",
    "h1,h2,h3{line-height:1.25;margin:1.6em 0 .5em}h1{font-size:2em;margin-top:.6em}",
    "h2{font-size:1.4em;border-bottom:1px solid var(--line);padding-bottom:.2em}h3{font-size:1.15em}",
    "a{color:var(--accent)}code{font:14px/1.5 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace}",
    ":not(pre)>code{background:var(--panel);padding:.1em .3em;border-radius:4px}",
    "pre{background:var(--panel);border:1px solid var(--line);border-radius:6px;padding:12px 14px;",
    "overflow-x:auto}pre code{white-space:pre}pre a{color:inherit;text-decoration:none}",
    "pre a:hover{text-decoration:underline}",
    "pre.output{background:var(--bg);border-style:dashed;margin-top:-.6em}",
    "pre.fails{border-left:3px solid var(--accent)}",
    ".kw{color:var(--kw);font-weight:600}.ty{color:var(--ty)}.st{color:var(--st)}.nu{color:var(--nu)}",
    ".co{color:var(--co);font-style:italic}",
    "table{border-collapse:collapse;display:block;overflow-x:auto}th,td{border:1px solid var(--line);",
    "padding:6px 10px;text-align:left;vertical-align:top}th{background:var(--panel)}",
    "blockquote{margin:1em 0;padding:0 1em;border-left:3px solid var(--line);color:var(--muted)}"]

# The version menu (§15.6): the other versions come from docs/versions.json
# at the site's root; choosing one opens this page in it, or that version's
# package page if it has no such page.
let VERSIONS = string.concat [
    "<script>(function(){var s=document.querySelector('select.version');if(!s)return;",
    "var root=new URL(s.getAttribute('data-root')||'./',location.href);",
    "var rel=location.pathname.slice(root.pathname.length).split('/');if(rel[0]!=='docs'||rel.length<4)return;",
    "fetch(new URL('docs/versions.json',root)).then(function(r){return r.json()}).then(function(v){",
    "var names=['latest'].concat(v.versions||[]);s.textContent='';names.forEach(function(n){",
    "var o=document.createElement('option');o.value=n;o.textContent=n==='latest'?'latest ('+(v.latest||'dev')+')':n;",
    "if(n===rel[1])o.selected=true;s.appendChild(o)})}).catch(function(){});",
    "s.addEventListener('change',function(){var r=rel.slice();r[1]=s.value;var u=new URL(r.join('/'),root);",
    "var home=new URL(['docs',s.value,rel[2],'index.html'].join('/'),root);",
    "fetch(u,{method:'HEAD'}).then(function(x){location.href=x.ok?u:home}).catch(function(){location.href=home})})",
    "})();</script>\n"]

# The repository's star count in the top bar, from GitHub's API, kept for
# an hour in the browser (the API allows 60 requests an hour without a
# token). Without it the button says "Star" alone.
let STARS = string.concat [
    "<script>(function(){var n=document.querySelector('header .stars .n');if(!n)return;",
    "function show(c){n.textContent=c>=1000?(c/1000).toFixed(1).replace(/\\.0$/,'')+'k':String(c)}",
    "var k='checkers-stars';try{var s=JSON.parse(localStorage.getItem(k)||'null');",
    "if(s&&Date.now()-s.t<3600000){show(s.c);return}}catch(e){}",
    "fetch('https://api.github.com/repos/iwahbe/checkers').then(function(r){return r.ok?r.json():null})",
    ".then(function(j){if(!j||typeof j.stargazers_count!=='number')return;show(j.stargazers_count);",
    "try{localStorage.setItem(k,JSON.stringify({c:j.stargazers_count,t:Date.now()}))}catch(e){}})",
    ".catch(function(){})})();</script>\n"]

# A page: `body` (HTML) under the site's top bar, with the navigation column
# `side` (HTML) if it isn't empty. `title` is its Markdown title, `name` the
# Markdown twin beside it; `root` is the way to the site's root ("" or
# ending in `/`); `label`, if any, the version shown.
partial fn page title name root label side body -> r : title~String, name~String, root~String, label~String,
                                                       side~Bytes, body~Bytes, r~Bytes
    # A browser shows the title as text: no code marks.
    let plain = string.concat_map (\c -> if c == c'`' then "" else string.from_char c) title
    let page_title = if plain == "Checkers" then "Checkers" else plain ++ " · Checkers"
    let label_html = as_string (lit.escape (string.bytes label))
    let menu = if label == ""
        ""
    else
        string.concat [
            "<select class=\"version\" aria-label=\"Version\" data-root=\"", root, "\"><option selected>",
            label_html, "</option></select>"]
    let wide = len side > 0
    let head = string.concat [
        "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n",
        "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n",
        "<title>", as_string (lit.escape (string.bytes page_title)), "</title>\n",
        "<link rel=\"alternate\" type=\"text/markdown\" href=\"", name, ".md\">\n",
        "<link rel=\"describedby\" href=\"", root, "llms.txt\">\n",
        "<style>", STYLE, "</style>\n</head>\n<body", if wide then " class=\"wide\"" else "", ">\n<header><nav>",
        "<a class=\"home\" href=\"", root, "index.html\">Checkers</a>",
        "<a href=\"", root, "tour.html\">Tour</a>",
        "<a href=\"", root, "reference/index.html\">Reference</a>",
        "<a href=\"", root, "docs/latest/std/index.html\">Packages</a>",
        "<span class=\"end\">", menu,
        "<a class=\"stars\" href=\"https://github.com/iwahbe/checkers\" title=\"The repository on GitHub\">",
        "<span aria-hidden=\"true\">\u{2605}</span><span>Star</span><span class=\"n\"></span></a>",
        "</span></nav></header>\n"]
    let open = if wide then "<div class=\"layout\">\n<nav class=\"side\">\n" else ""
    let between = if wide then "</nav>\n<main>\n" else "<main>\n"
    let close = string.concat [if wide then "</main>\n</div>\n" else "</main>\n", if label == "" then "" else VERSIONS, STARS]
    bytes.concat [
        string.bytes head, string.bytes open, side, string.bytes between, body, string.bytes close,
        b"</body>\n</html>\n"]

# Write `name`.md (`text`) and `name`.html into `dir`.
partial fn write_page dir name text root label side body fs -> r : dir~String, name~String, text~Bytes, root~String,
                                                                   label~String, side~Bytes, body~Bytes, fs~Fs,
                                                                   r~Io (Result String Unit)
    let title = match lit.title text
        Some t -> as_string t
        None   -> name
    do
        md <- files.write (string.bytes (join_path dir (name ++ ".md"))) (lit.without_hidden text) fs
        match md
            Err e -> pure (Err (join_path dir (name ++ ".md") ++ ": " ++ files.describe e))
            Ok _  ->
                do
                    html <- files.write (string.bytes (join_path dir (name ++ ".html"))) (page title name root label side body) fs
                    match html
                        Err e -> pure (Err (join_path dir (name ++ ".html") ++ ": " ++ files.describe e))
                        Ok _  -> pure (Ok ())

# ── `checkers doc` ───────────────────────────────────────────────────────────

# A declaration or one of its constructors or fields, as `ckc doc` gives it.
record Item
    what~String
    name~String
    signature~String
    doc~String
    items~List Item
    line~Nat
    home~String      # the module declaring it, if it is re-exported (else "")
    declared~String  # its name there, if it is re-exported by another (else "")
    owner~String     # its class, for a class's member re-exported by its name; its type, for a constructor

# An import: the module, the name it is used by ("" with a list, which
# brings none), the names it brings in: each there, and here.
record Import
    source~String
    used~String
    names~List (String, String)

# A name a module re-exports (`export import`) from a module `ckc doc`
# can't read (another package's), so its page names it only.
record Reexport
    name~String
    source~String

record Module
    name~String
    doc~String
    imports~List Import
    decls~List Item
    file~String               # where it is
    privates~List String      # the names it doesn't export
    public~Bool               # whether it gives another package something
    reexports~List Reexport   # what it re-exports from another package

partial fn str key j -> s : key~String, j~Json, s~String
    match rpc.str_at [key] j
        Some s -> s
        None   -> ""

partial fn item_of j -> i : j~Json, i~Item
    let items = match rpc.get "items" j
        Some (Arr xs) -> list.map item_of xs
        _             -> []
    let line = match rpc.nat_at ["line"] j
        Some n -> n
        None   -> 1
    let owner = if str "what" j == "constructor" then str "type" j else str "class" j
    Item (str "what" j) (str "name" j) (str "signature" j) (str "doc" j) items line (str "from" j) (str "declared" j) owner

partial fn import_of j -> i : j~Json, i~Import
    let names = match rpc.get "names" j
        Some (Arr xs) -> list.map (\x -> (str "name" x, str "as" x)) xs
        _             -> []
    Import (str "module" j) (str "as" j) names

# Whether a module gives another package something (`ckc doc`'s `public`):
# only such modules are documented.
partial fn public_of j -> r : j~Json, r~Bool
    match rpc.get "public" j
        Some (Bool b) -> b
        _             -> True

# The modules of `ms` that give another package something.
fn publics ms -> r : ms~List Module, r~List Module
    match ms
        []        -> []
        m :: rest -> if m.public then m :: publics rest else publics rest

# The modules `ckc doc` describes in `lines` (one, or with `--std` all of
# the standard library's), last first onto `done`.
partial fn modules_of lines m done -> r : lines~List Bytes, m~Module, done~List Module, r~List Module
    let reexports = list.reverse m.reexports
    let finished = Module m.name m.doc (list.reverse m.imports) (list.reverse m.decls) m.file m.privates m.public reexports
    match lines
        []        -> if m.name == "" then done else finished :: done
        l :: rest ->
            match json.parse l
                Ok j  ->
                    let kind = str "kind" j
                    if kind == "module"
                        let others = if m.name == "" then done else finished :: done
                        let public = public_of j
                        modules_of rest (Module (str "name" j) (str "doc" j) [] [] m.file [] public []) others
                    else if kind == "import"
                        let more = import_of j :: m.imports
                        modules_of rest (Module m.name m.doc more m.decls m.file m.privates m.public m.reexports) done
                    else if kind == "decl"
                        let more = item_of j :: m.decls
                        modules_of rest (Module m.name m.doc m.imports more m.file m.privates m.public m.reexports) done
                    else if kind == "private"
                        let hidden = Module m.name m.doc m.imports m.decls m.file (str "name" j :: m.privates) m.public m.reexports
                        modules_of rest hidden done
                    else if kind == "reexport"
                        let r = Reexport (str "name" j) (str "module" j)
                        modules_of rest (Module m.name m.doc m.imports m.decls m.file m.privates m.public (r :: m.reexports)) done
                    else
                        modules_of rest m done
                Err _ -> modules_of rest m done

partial fn module_of lines file -> r : lines~List Bytes, file~String, r~Module
    match modules_of lines (Module "" "" [] [] file [] True []) []
        m :: _ -> m
        []     -> Module "" "" [] [] file [] True []

# The module in `file`, as `ckc doc` reads it.
partial fn read_module ckc file p -> r : ckc~Bytes, file~String, p~Proc, r~Io (Result String Module)
    do
        ran <- proc.run ckc [b"doc", string.bytes file] b"" p
        match ran
            Err e  -> pure (Err ("could not run `" ++ readable ckc ++ "`: " ++ files.describe e))
            Ok out ->
                let m = module_of (lit.lines_of out.stdout) file
                if m.name == ""
                    pure (Err (file ++ ": `" ++ readable ckc ++ " doc` gave nothing (" ++ as_string out.stderr ++ ")"))
                else
                    pure (Ok m)

# A module's page name: its name without the package's (`std.collection.list` → `collection.list`).
partial fn page_name package name -> r : package~PackageName, name~String, r~String
    let b = string.bytes name
    let prefix = string.bytes (package ++ ".")
    if bytes.matches_at b 0 prefix then as_string (bytes.slice b (len prefix) (len b)) else name

# The first sentence of a description, on one line.
partial fn first_sentence doc -> r : doc~String, r~String
    let b = string.bytes doc
    as_string (one_line (bytes.slice b 0 (sentence_end b 0)))

partial fn sentence_end b i -> r : b~Bytes, i~Nat, i <= len b, r~Nat, r <= len b
    if i >= len b
        len b
    else if b[i] == '\n' and i + 1 < len b and b[i + 1] == '\n'
        i
    else if b[i] == '.' and (i + 1 == len b or b[i + 1] == ' ' or b[i + 1] == '\n')
        i + 1
    else
        sentence_end b (i + 1)

partial fn one_line b -> r : b~Bytes, r~Bytes
    bytes.concat (list.map (\l -> l) (spaced (lit.lines_of b)))

partial fn spaced ls -> r : ls~List Bytes, r~List Bytes
    match ls
        []        -> []
        [x]       -> [x]
        x :: rest -> x :: b" " :: spaced rest

# `export ` is left out of a signature: everything documented is exported.
# Lines after the first move left with it, so what was aligned stays so.
partial fn shown sig -> r : sig~String, r~String
    let b = string.bytes sig
    if bytes.matches_at b 0 b"export "
        match lit.lines_of (bytes.slice b 7 (len b))
            []          -> ""
            first :: ls -> as_string (bytes.concat (first :: list.map dedent ls))
    else
        sig

partial fn dedent l -> r : l~Bytes, r~Bytes
    if bytes.matches_at l 0 b"       " then bytes.concat [b"\n", bytes.slice l 7 (len l)] else bytes.concat [b"\n", l]

# A declaration's anchor on its module's page: its heading's.
partial fn anchor d -> r : d~Item, r~String
    as_string (lit.slug (string.bytes (d.what ++ " " ++ d.name)))

# A field or constructor in its declaration's code block: its description
# as a comment above it.
partial fn item_code i -> r : i~Item, r~String
    let doc = if i.doc == "" then [] else list.map (\l -> comment_line l) (lit.lines_of (string.bytes i.doc))
    string.concat (doc ++ ["\n    ", i.signature])

partial fn comment_line l -> r : l~Bytes, r~String
    if lit.blank l then "\n    #" else "\n    # " ++ as_string l

partial fn decl_md d -> r : d~Item, r~String
    let doc = of_class d ++ (if d.doc == "" then "" else d.doc ++ "\n\n")
    let code = shown d.signature ++ string.concat (list.map item_code d.items)
    string.concat ["## ", d.what, " `", d.name, "`\n\n```checkers,ignore\n", code, "\n```\n\n", doc]

# For a class's member re-exported by its name, or a constructor without
# its type: the class or type it is of, a link to its documentation.
partial fn of_class d -> r : d~Item, r~String
    let kind = if d.what == "lemma" then "lemma" else if d.what == "type" then "type" else "function"
    if d.owner == ""
        ""
    else if d.what == "constructor"
        "A constructor of the type [`" ++ d.owner ++ "`].\n\n"
    else
        "A " ++ kind ++ " of the class [`" ++ d.owner ++ "`].\n\n"

# A module's page, and where each part of its own comes from: its start on
# the page and the line of the module's file it describes. Its own
# declarations come first, then those it re-exports (§6 rule 12), then the
# names it re-exports from modules `ckc doc` can't read.
partial fn module_md m -> r : m~Module, r~(String, List (Nat, Nat))
    let (first, places) = own_md m
    (first ++ string.concat (list.map decl_md (reexported m.decls)) ++ reexports_md m.reexports, places)

# The page's part that is the module's own: its description and the
# declarations it declares.
partial fn own_md m -> r : m~Module, r~(String, List (Nat, Nat))
    let doc = if m.doc == "" then "" else m.doc ++ "\n\n"
    let head = string.concat ["# Module `", m.name, "`\n\n", doc]
    let parts = list.map (\d -> (decl_md d, d.line)) (declared m.decls)
    let written = string.concat (list.map (\(t, _) -> t) parts)
    let body = if m.decls == [] and m.reexports == [] then "It exports nothing.\n" else written
    (head ++ body, (0, 1) :: places parts (len (string.bytes head)))

# The declarations of `ds` the module declares itself.
partial fn declared ds -> r : ds~List Item, r~List Item
    match ds
        []        -> []
        d :: rest -> if d.home == "" then d :: declared rest else declared rest

# The declarations of `ds` the module re-exports.
partial fn reexported ds -> r : ds~List Item, r~List Item
    match ds
        []        -> []
        d :: rest -> if d.home == "" then reexported rest else d :: reexported rest

partial fn module_named ms name -> r : ms~List Module, name~String, r~Option Module
    match ms
        []        -> None
        m :: rest -> if m.name == name then Some m else module_named rest name

# The re-exported declarations `ds`, each rendered as its own module's
# description reads: its links resolve, and its code blocks compile, as in
# the module declaring it (`ms` are the modules known), or else as in the
# page's (`here`). Their warnings are their own module's.
partial fn render_reexported ds ms here fs p -> r : ds~List Item, ms~List Module, here~Context, fs~Fs, p~Proc,
                                                    r~Io Bytes
    match ds
        []        -> pure b""
        d :: rest ->
            let cx = match module_named ms d.home
                Some h ->
                    let scope = module_scope h (prelude_scope ms ++ here.scope)
                    let compiler = Compiler here.compiler.ckc (module_root h) here.compiler.flags
                    Context here.symbols scope here.base compiler here.links (Some (h.name, exported h.decls))
                None   -> here
            do
                (body, _) <- lit.render (string.bytes (decl_md d)) cx fs p
                more <- render_reexported rest ms here fs p
                pure (bytes.concat [body, more])

# What a module re-exports from modules `ckc doc` can't read: each named.
partial fn reexports_md rs -> r : rs~List Reexport, r~String
    if rs == [] then "" else string.concat ("## Re-exports\n\n" :: list.map reexport_line rs) ++ "\n"

partial fn reexport_line x -> r : x~Reexport, r~String
    "- `" ++ x.source ++ "." ++ x.name ++ "`\n"

partial fn places parts at -> r : parts~List (String, Nat), at~Nat, r~List (Nat, Nat)
    match parts
        (text, line) :: rest -> (at, line) :: places rest (at + len (string.bytes text))
        []                   -> []

# A README's text without its first heading (the page has its own).
partial fn without_title ls -> r : ls~List Bytes, r~List Bytes
    match ls
        []        -> []
        l :: rest ->
            if lit.blank l
                without_title rest
            else if bytes.matches_at l 0 b"# "
                drop_blank rest
            else
                ls

partial fn drop_blank ls -> r : ls~List Bytes, r~List Bytes
    match ls
        l :: rest -> if lit.blank l then drop_blank rest else ls
        []        -> []

partial fn package_md package readme ms -> r : package~PackageName, readme~Bytes, ms~List Module, r~String
    let rows = list.map (\m -> string.concat [
        "| [", m.name, "](", page_name package m.name, ".md) | ", first_sentence m.doc, " |\n"]) ms
    let about = list.map (\l -> as_string l ++ "\n") (without_title (lit.lines_of readme))
    let about_text = if about == [] then "" else string.concat about ++ "\n"
    string.concat ([
        "# Package `", package, "`\n\n", about_text, "## Modules\n\n| Module | Description |\n|---|---|\n"]
                   ++ rows)

# ── Links ────────────────────────────────────────────────────────────────────

partial fn flatten xss -> r : xss~List (List a), r~List a
    match xss
        []         -> []
        xs :: rest -> xs ++ flatten rest

# A name a signature can link to: a type, or a constructor or constant
# (#521); `within` is the type or class it is inside (else "").
record Target
    home~String
    name~String
    anchor~String
    ty~Bool
    within~String

partial fn targets_of m -> r : m~Module, r~List Target
    flatten (list.map (\d -> decl_targets m.name d) m.decls)

partial fn decl_targets owner d -> r : owner~String, d~Item, r~List Target
    let a = anchor d
    if d.what == "enum"
        Target owner d.name a True "" :: list.map (member_target owner a d.name) d.items
    else if d.what == "record"
        [Target owner d.name a True "", Target owner d.name a False ""]
    else if d.what == "type"
        [Target owner d.name a True ""]
    else if d.what == "let" or d.what == "constructor"
        [Target owner d.name a False ""]
    else if d.what == "class"
        Target owner d.name a True "" :: list.map (member_target owner a d.name) d.items
    else
        []

# A type's constructor, or a class's function or lemma: a link to it.
partial fn member_target owner a within i -> r : owner~String, a~String, within~String, i~Item, r~Target
    Target owner i.name a False within

# What an unqualified name may be in `m`, in order, each a module and its
# name there: `m`'s own, what its imports' lists bring in by that name.
partial fn sources m name -> r : m~Module, name~String, r~List (String, String)
    (m.name, name) :: flatten (list.map (brought name) m.imports)

partial fn brought name i -> r : name~String, i~Import, r~List (String, String)
    there i.source name i.names

partial fn there source name names -> r : source~String, name~String, names~List (String, String), r~List (String, String)
    match names
        []                 -> []
        (x, local) :: rest -> if local == name then (source, x) :: there source name rest else there source name rest

partial fn named is used -> r : is~List Import, used~String, r~List String
    match is
        []        -> []
        i :: rest -> if i.used == used then [i.source] else named rest used

partial fn find ts froms ty -> r : ts~List Target, froms~List (String, String), ty~Bool, r~Option Target
    match froms
        []                  -> None
        (mod, name) :: rest ->
            match first_target ts mod name ty
                Some t -> Some t
                None   -> find ts rest ty

partial fn first_target ts mod name ty -> r : ts~List Target, mod~String, name~String, ty~Bool, r~Option Target
    match ts
        []        -> None
        t :: rest -> if t.home == mod and t.name == name and t.ty == ty then Some t else first_target rest mod name ty

# `name` inside the type or class `t` (`Shape.Circle`).
partial fn inside ts t name -> r : ts~List Target, t~Target, name~String, r~Option Target
    match ts
        []        -> None
        x :: rest -> if x.home == t.home and x.within == t.name and x.name == name then Some x else inside rest t name

# The type or class `path` names in `m`: `Shape`, or `shapes.Shape`.
partial fn type_at ts m path -> r : ts~List Target, m~Module, path~String, r~Option Target
    let b = string.bytes path
    let froms = match last_of '.' b 0 None
        Some k if k < len b ->
            let name = as_string (bytes.slice b (k + 1) (len b))
            list.map (\x -> (x, name)) (named m.imports (as_string (bytes.slice b 0 k)))
        _ -> sources m path
    find ts froms True

# Where `qual.name` in a signature of `m` leads (§15.6): within the package
# only; in a type, a type; elsewhere a constructor or constant, else a type;
# after a type or a class, what is inside it.
partial fn resolve package ts m qual name ty -> r : package~PackageName, ts~List Target, m~Module, qual~Bytes,
                                                    name~Bytes, ty~Bool, r~Option Bytes
    let n = as_string name
    let q = as_string qual
    let froms = if q == "" then sources m n else list.map (\x -> (x, n)) (named m.imports q)
    let owner = if q == "" then None else type_at ts m q
    let found = match owner
        Some t -> inside ts t n
        None   ->
            if ty
                find ts froms True
            else
                match find ts froms False
                    Some t -> Some t
                    None   -> find ts froms True
    match found
        Some t ->
            let page = if t.home == m.name then "" else page_name package t.home ++ ".html"
            Some (string.bytes (page ++ "#" ++ t.anchor))
        None   -> None

# ── Navigation ───────────────────────────────────────────────────────────────

partial fn esc s -> r : s~String, r~String
    as_string (lit.escape (string.bytes s))

# `package.module`, `package` leading to the package's page.
partial fn crumb package name -> r : package~PackageName, name~String, r~String
    let rest = page_name package name
    let tail = if name == "" then "" else if rest == name then " · " ++ esc name else "." ++ esc rest
    string.concat ["<div class=\"crumb\"><a href=\"index.html\">", esc package, "</a>", tail, "</div>\n"]

partial fn module_side package m -> r : package~PackageName, m~Module, r~Bytes
    let line = \d -> string.concat [
        "<li><a href=\"#", anchor d, "\"><span class=\"kind\">", d.what, "</span> ", esc d.name, "</a></li>\n"]
    string.bytes (string.concat ([crumb package m.name, "<ul>\n"] ++ list.map line m.decls ++ ["</ul>\n"]))

partial fn package_side package ms -> r : package~PackageName, ms~List Module, r~Bytes
    string.bytes (string.concat ([crumb package "", "<ul>\n"] ++ module_lines package ms ++ ["</ul>\n"]))

partial fn module_lines package ms -> r : package~PackageName, ms~List Module, r~List String
    match ms
        []        -> []
        m :: rest ->
            let line = string.concat [
                "<li><a href=\"", page_name package m.name, ".html\">", esc (page_name package m.name), "</a></li>\n"]
            line :: module_lines package rest

partial fn read_all ckc dir rels p acc -> r : ckc~Bytes, dir~String, rels~List String, p~Proc,
                                              acc~List Module, r~Io (Result String (List Module))
    match rels
        []          -> pure (Ok (list.reverse acc))
        rel :: rest ->
            do
                read <- read_module ckc (join_path dir rel) p
                match read
                    Err e -> pure (Err e)
                    Ok m  -> read_all ckc dir rest p (m :: acc)

# ── Symbols and warnings (#642) ──────────────────────────────────────────────

# What `[name]` links can name in modules `ms`: each module, declaration,
# constructor and field, at its page (`list.html#fn-sort`) under `dir`.
partial fn symbols_of package dir ms -> r : package~PackageName, dir~String, ms~List Module, r~List Symbol
    flatten (list.map (module_symbols package dir) ms)

partial fn module_symbols package dir m -> r : package~PackageName, dir~String, m~Module, r~List Symbol
    let page = dir ++ page_name package m.name ++ ".html"
    let decls = flatten (list.map (decl_symbols m.name page) m.decls)
    let hidden = list.map (\n -> Symbol (m.name ++ "." ++ n) page False) m.privates
    Symbol m.name page True :: decls ++ hidden

partial fn decl_symbols owner page d -> r : owner~String, page~String, d~Item, r~List Symbol
    let url = page ++ "#" ++ anchor d
    let full = owner ++ "." ++ d.name
    Symbol full url True :: flatten (list.map (item_symbols owner full url d.what) d.items)

# A constructor is named by its type (`Json.Null`) or alone (`Null`), as in
# code; a field or a class member by its type.
partial fn item_symbols owner full url what i -> r : owner~String, full~String, url~String, what~String, i~Item,
                                                     r~List Symbol
    let mine = Symbol (full ++ "." ++ i.name) url True
    if what == "enum" then [mine, Symbol (owner ++ "." ++ i.name) url True] else [mine]

# The names in scope in module `m`'s documentation: its own, its imports',
# the prelude's outside `std`.
partial fn module_scope m prelude -> r : m~Module, prelude~List (String, String), r~List (String, String)
    let mine = list.map (named_in m.name) (list.map item_name m.decls ++ m.privates)
    let theirs = if bytes.matches_at (string.bytes m.name) 0 b"std." then [] else prelude
    mine ++ flatten (list.map import_scope m.imports) ++ theirs

fn item_name d -> r : d~Item, r~String
    d.name

# The names a module with the declarations `ds` exports: each, and the
# constructors of the types it declares (one it re-exports gives none).
partial fn exported ds -> r : ds~List Item, r~List String
    match ds
        []        -> []
        d :: rest ->
            let ctors = if d.what == "enum" and d.home == "" then list.map item_name d.items else []
            d.name :: ctors ++ exported rest

fn named_in owner n -> r : owner~String, n~String, r~(String, String)
    (n, owner ++ "." ++ n)

partial fn import_scope i -> r : i~Import, r~List (String, String)
    let names = list.map (\(there, here) -> (here, i.source ++ "." ++ there)) i.names
    if i.used == "" then names else (i.used, i.source) :: names

# The prelude's names: what `std.prelude`, among `ms`, re-exports. Its page
# documents each declaration it re-exports, an enum with its constructors;
# a class's function or lemma is named by the module declaring it.
partial fn prelude_scope ms -> r : ms~List Module, r~List (String, String)
    match ms
        m :: rest ->
            if m.name == "std.prelude"
                flatten (list.map (decl_scope m.name) m.decls) ++ list.map (\x -> named_in x.source x.name) m.reexports
            else
                prelude_scope rest
        []        -> []

partial fn decl_scope owner d -> r : owner~String, d~Item, r~List (String, String)
    let ctors = if d.what == "enum" then list.map (named_in owner) (list.map item_name d.items) else []
    named_in owner d.name :: ctors

# The standard library's modules, as `ckc doc --std` gives them.
partial fn std_modules ckc p -> r : ckc~Bytes, p~Proc, r~Io (List Module)
    do
        ran <- proc.run ckc [b"doc", b"--std"] b"" p
        match ran
            Ok out -> pure (publics (list.reverse (modules_of (lit.lines_of out.stdout) (Module "" "" [] [] "" [] True []) [])))
            Err _  -> pure []

# A warning, as the compiler shows one, at `file:line:col`.
partial fn warning_text w file line col -> r : w~Warning, file~String, line~Nat, col~Nat, r~String
    let help = if w.help == "" then "" else "\n  = help: " ++ w.help
    string.format"warning[{w.code}]: {w.message}\n  --> {file}:{line}:{col}{help}\n"

# Warnings about a page of `text` read from `file`.
partial fn page_warnings ws file text term -> r : ws~List Warning, file~String, text~Bytes, term~Term, r~Io Nat
    match ws
        w :: rest ->
            let (line, col) = lit.line_col text w.at
            do
                terminal.eprint_line (warning_text w file line col) term
                n <- page_warnings rest file text term
                pure (1 + n)
        []        -> pure 0

# Warnings about a module's page: at the line of the declaration whose
# description they are in (`places`: where each part of the page starts,
# and the line it describes).
partial fn module_warnings ws file places term -> r : ws~List Warning, file~String, places~List (Nat, Nat), term~Term,
                                                      r~Io Nat
    match ws
        w :: rest ->
            do
                terminal.eprint_line (warning_text w file (line_for places w.at 1) 1) term
                n <- module_warnings rest file places term
                pure (1 + n)
        []        -> pure 0

partial fn line_for places at best -> r : places~List (Nat, Nat), at~Nat, best~Nat, r~Nat
    match places
        (start, line) :: rest -> if start <= at then line_for rest at line else best
        []                    -> best

# Where a page's code blocks are written (and compiled): a directory of their
# own, outside the output.
partial fn work_dir key fs -> r : key~String, fs~Fs, r~Io String
    let dir = "/tmp/checkers-samples/" ++ as_string (lit.slug (string.bytes key))
    do
        files.create_dirs (string.bytes dir) fs
        pure dir

# The directory module `m`'s name is relative to (#548): its file's, less a
# directory for each of its name's leading parts.
partial fn module_root m -> r : m~Module, r~String
    climb (dir_name m.file) (len (dotted (string.bytes m.name) 0 0 []))

partial fn climb dir n -> r : dir~String, n~Nat, r~String
    if n <= 1 then dir else climb (dir_name dir) (n - 1)

# The parts of a dotted name.
partial fn dotted b i start acc -> r : b~Bytes, i~Nat, start~Nat, acc~List Nat, r~List Nat
    if i >= len b then start :: acc else if b[i] == '.' then dotted b (i + 1) (i + 1) (i :: acc) else dotted b (i + 1) start acc

# The directory of a path: what is before its last `/`.
partial fn dir_name path -> r : path~String, r~String
    let b = string.bytes path
    match last_of '/' b 0 None
        Some k if k <= len b -> as_string (bytes.slice b 0 k)
        _ -> "."

# Where the last `c` in `b` is, if there is one.
partial fn last_of c b i best -> r : c~U8, b~Bytes, i~Nat, best~Option Nat, r~Option Nat
    if i >= len b then best else last_of c b (i + 1) (if b[i] == c then Some i else best)

# Each module's page; `known` are every module read, the standard
# library's too.
partial fn write_modules out package ts ms known root label cx fs p term -> r : out~String, package~PackageName,
                                                                                ts~List Target, ms~List Module,
                                                                                known~List Module, root~String,
                                                                                label~String, cx~Context, fs~Fs,
                                                                                p~Proc, term~Term,
                                                                                r~Io (Result String Unit)
    match ms
        []        -> pure (Ok ())
        m :: rest ->
            let (page, places) = module_md m
            let text = string.bytes page
            let (first, _) = own_md m
            let links = \q n ty -> resolve package ts m q n ty
            let scope = module_scope m (prelude_scope ms ++ cx.scope)
            # A module's blocks are compiled as if beside it, in its program
            # (#642 d): they may import its modules as it does.
            let compiler = Compiler cx.compiler.ckc (module_root m) cx.compiler.flags
            let here = Context cx.symbols scope cx.base compiler links (Some (m.name, exported m.decls))
            do
                (mine, ws) <- lit.render (string.bytes first) here fs p
                module_warnings ws m.file places term
                theirs <- render_reexported (reexported m.decls) known here fs p
                (unread, _) <- lit.render (string.bytes (reexports_md m.reexports)) here fs p
                let body = bytes.concat [mine, theirs, unread]
                written <- write_page out (page_name package m.name) text root label (module_side package m) body fs
                match written
                    Err e -> pure (Err e)
                    Ok _  -> write_modules out package ts rest known root label cx fs p term

record DocArgs
    dir~String
    out~String
    name~String
    root~String
    label~String

partial fn doc_args args a -> r : args~List String, a~DocArgs, r~Option DocArgs
    match args
        []                     -> if a.dir == "" or a.out == "" then None else Some a
        "-o" :: o :: rest      -> doc_args rest (DocArgs a.dir o a.name a.root a.label)
        "--name" :: n :: rest  -> doc_args rest (DocArgs a.dir a.out n a.root a.label)
        "--root" :: x :: rest  -> doc_args rest (DocArgs a.dir a.out a.name x a.label)
        "--label" :: x :: rest -> doc_args rest (DocArgs a.dir a.out a.name a.root x)
        d :: rest              -> if a.dir == "" then doc_args rest (DocArgs d a.out a.name a.root a.label) else None

fn fail message term -> code : message~String, term~Term, code~Io ExitCode
    do
        terminal.eprint_line ("checkers: " ++ message) term
        pure (Failure 1)

partial fn with_slash root -> r : root~String, r~String
    if root == "" or ends_with root "/" then root else root ++ "/"

# The package's name: `--name`, else the name in `DIR/checkers.json`, else
# `DIR`'s last part (#669).
partial fn package_name a fs -> r : a~DocArgs, fs~Fs, r~Io (Result String PackageName)
    let path = join_path a.dir "checkers.json"
    if a.name != ""
        pure (valid_package a.name)
    else
        do
            read <- files.read (string.bytes path) fs
            match read
                Err _   -> pure (valid_package (base_name a.dir))
                Ok text ->
                    match manifest.read text
                        Ok m  -> pure (Ok m.name)
                        Err p -> pure (Err (manifest.describe path text p))

fn valid_package name -> r : name~String, r~Result String PackageName
    if manifest.valid_name name
        Ok name
    else
        Err (string.concat ["`", name, "` isn't a package name: lower-case letters, digits and `_`, starting with a letter\n",
                            "help: pass --name NAME, or give the package a checkers.json with its \"name\""])

# The flags that give `ckc` the dependencies `DIR/checkers.json` declares
# (§16.4), for the code blocks; none without a manifest or dependencies.
partial fn dependency_flags dir c -> r : dir~String, c~Caps, r~Io (Result String (List String))
    do
        read <- files.read (string.bytes (join_path dir "checkers.json")) c.fs
        match read
            Err _ -> pure (Ok [])
            Ok _  ->
                do
                    man <- packages.read_manifest dir c
                    match man
                        Err e -> pure (Err e)
                        Ok m  ->
                            if m.deps == []
                                pure (Ok [])
                            else
                                do
                                    resolved <- packages.resolve_in dir c
                                    match resolved
                                        Err e -> pure (Err e)
                                        Ok b  -> pure (Ok (packages.flags b))

# `checkers doc DIR -o OUT [--name NAME] [--root PATH] [--label TEXT]`.
internal partial fn run args ckc term fs e p -> code : args~List String, ckc~Bytes, term~Term, fs~Fs, e~Env,
                                                       p~Proc, code~Io ExitCode
    match doc_args args (DocArgs "" "" "" "../.." "")
        None   ->
            do
                terminal.eprint_line USAGE term
                pure (Failure 2)
        Some a ->
            do
                named <- package_name a fs
                match named
                    Err msg    -> fail msg term
                    Ok package ->
                        do
                            deps <- dependency_flags a.dir (Caps fs e p term)
                            match deps
                                Err msg  -> fail msg term
                                Ok flags -> document a package flags ckc term fs p

partial fn document a package flags ckc term fs p -> code : a~DocArgs, package~PackageName, flags~List String,
                                                            ckc~Bytes, term~Term, fs~Fs, p~Proc, code~Io ExitCode
    let out = join_path a.out package
    let root = with_slash a.root
    do
        found <- files_under a.dir "." ".ck" fs
        read <- match found
            Ok rels -> read_all ckc a.dir rels p []
            Err e   -> pure (Err e)
        match read
            Err e  -> fail e term
            Ok all ->
                # Only the modules that give another package something.
                let ms = publics all
                do
                    made <- files.create_dirs (string.bytes out) fs
                    match made
                        Err e -> fail (out ++ ": " ++ files.describe e) term
                        Ok _  ->
                            let readme_path = join_path a.dir "README.md"
                            do
                                readme_read <- files.read (string.bytes readme_path) fs
                                let readme = match readme_read
                                    Ok text -> text
                                    Err _   -> b""
                                others <- if package == "std" then pure [] else std_modules ckc p
                                have manifest.std_is_a_name
                                let symbols = symbols_of package "" ms ++ symbols_of "std" "../std/" others
                                let compiler = Compiler ckc a.dir flags
                                let cx = Context symbols (prelude_scope (ms ++ others)) "" compiler (\q n ty -> None) None
                                let index = string.bytes (package_md package readme ms)
                                (index_html, ws) <- lit.render index cx fs p
                                module_warnings ws readme_path [(0, 1)] term
                                let side = package_side package ms
                                written <- write_page out "index" index root a.label side index_html fs
                                match written
                                    Err e -> fail e term
                                    Ok _  ->
                                        let ts = flatten (list.map targets_of ms)
                                        do
                                            done <- write_modules out package ts ms (all ++ others) root a.label cx fs p term
                                            match done
                                                Err e -> fail e term
                                                Ok _  -> pure Success

# ── `checkers site` ──────────────────────────────────────────────────────────

partial fn strip_md name -> r : name~String, r~String
    let b = string.bytes name
    if ends_with name ".md" then as_string (bytes.slice b 0 (len b - 3)) else name

# The way from a page at `rel` (`docs/std/list.md`) to the site's root.
partial fn root_of rel -> r : rel~String, r~String
    string.concat (list.map (\x -> "../") (slashes (string.bytes rel) 0 []))

partial fn slashes b i acc -> r : b~Bytes, i~Nat, acc~List Nat, r~List Nat
    if i >= len b then acc else if b[i] == '/' then slashes b (i + 1) (i :: acc) else slashes b (i + 1) acc

partial fn render_pages src out pages cx fs p term -> r : src~String, out~String, pages~List String, cx~Context,
                                                          fs~Fs, p~Proc, term~Term, r~Io (Result String Unit)
    match pages
        []          -> pure (Ok ())
        rel :: rest ->
            let path = join_path src rel
            do
                read <- files.read (string.bytes path) fs
                match read
                    Err e   -> pure (Err (path ++ ": " ++ files.describe e))
                    Ok text ->
                        let root = root_of rel
                        do
                            work <- work_dir ("site-" ++ rel) fs
                            let compiler = Compiler cx.compiler.ckc work cx.compiler.flags
                            let here = Context cx.symbols cx.scope (root ++ cx.base) compiler cx.links None
                            (body, ws) <- lit.render text here fs p
                            page_warnings ws path text term
                            # A page in a directory (`reference/types.md`) goes in
                            # the same directory under `out`.
                            files.create_dirs (string.bytes (join_path out (dir_name rel))) fs
                            side <- section_side src rel fs
                            written <- write_page out (strip_md rel) text root "" side body fs
                            match written
                                Err e -> pure (Err e)
                                Ok _  -> render_pages src out rest cx fs p term

# A page in a directory with an `index.md` (`reference/types.md`): the
# pages that index links to, in its order, as the navigation column; the
# index's title leads back to it.
partial fn section_side src rel fs -> r : src~String, rel~String, fs~Fs, r~Io Bytes
    let dir = dir_name rel
    if dir == "."
        pure b""
    else
        do
            read <- files.read (string.bytes (join_path src (join_path dir "index.md"))) fs
            match read
                Err _    -> pure b""
                Ok index ->
                    let here = page_of rel
                    let title = match lit.title index
                        Some t -> esc (as_string (plain_title t))
                        None   -> esc dir
                    do
                        lines <- page_lines src dir here (linked_pages index 0 []) fs
                        pure (string.bytes (string.concat (["<div class=\"crumb\"><a href=\"index.html\">", title, "</a></div>\n",
                                                            "<ul class=\"pages\">\n"]
                                                           ++ lines ++ ["</ul>\n"])))

# The navigation column's line for each page of `names`, in `dir`; `here`
# is the page shown.
partial fn page_lines src dir here names fs -> r : src~String, dir~String, here~String, names~List String, fs~Fs,
                                                   r~Io (List String)
    match names
        []           -> pure []
        name :: rest ->
            do
                title <- page_title (join_path src (join_path dir (name ++ ".md"))) name fs
                let line = string.concat [
                    "<li", if name == here then " class=\"here\"" else "", "><a href=\"", name, ".html\">",
                    esc title, "</a></li>\n"]
                others <- page_lines src dir here rest fs
                pure (line :: others)

# A path's last part without `.md`: `reference/types.md` is `types`.
partial fn page_of rel -> r : rel~String, r~String
    let b = string.bytes (strip_md rel)
    match last_of '/' b 0 None
        Some k if k < len b -> as_string (bytes.slice b (k + 1) (len b))
        _ -> as_string b

# A page's title, without code marks, or its name.
partial fn page_title path name fs -> r : path~String, name~String, fs~Fs, r~Io String
    do
        read <- files.read (string.bytes path) fs
        match read
            Ok text ->
                match lit.title text
                    Some t -> pure (as_string (plain_title t))
                    None   -> pure name
            Err _   -> pure name

partial fn plain_title t -> r : t~Bytes, r~Bytes
    string.bytes (string.concat_map (\c -> if c == c'`' then "" else string.from_char c) (as_string t))

# The pages of this directory a page links to, `](name.md)`, in order, once
# each.
partial fn linked_pages b i acc -> r : b~Bytes, i~Nat, acc~List String, r~List String
    if i + 2 >= len b
        list.reverse acc
    else if bytes.matches_at b i b"]("
        match md_target b (i + 2) (i + 2)
            Some name -> linked_pages b (i + 2) (if contains acc name then acc else name :: acc)
            None      -> linked_pages b (i + 2) acc
    else
        linked_pages b (i + 1) acc

# `name.md)` at `start`: `name`, if it is a plain name (no `/`, `:` or `#`).
partial fn md_target b start j -> r : b~Bytes, start~Nat, j~Nat, r~Option String
    if j >= len b or b[j] == ')' or b[j] == '/' or b[j] == ':' or b[j] == '#' or b[j] == ' ' or b[j] == '\n'
        None
    else if bytes.matches_at b j b".md)" and j > start
        Some (as_string (bytes.slice b start j))
    else
        md_target b start (j + 1)

# The first paragraph after the first heading: the site's summary.
partial fn summary text -> r : text~Bytes, r~String
    as_string (one_line (first_paragraph (lit.lines_of text) False []))

partial fn first_paragraph ls seen acc -> r : ls~List Bytes, seen~Bool, acc~List Bytes, r~Bytes
    match ls
        []        -> bytes.concat (list.reverse acc)
        l :: rest ->
            let empty = lit.blank l
            if not seen
                first_paragraph rest (bytes.matches_at l 0 b"# ") acc
            else if empty and acc == []
                first_paragraph rest seen acc
            else if empty
                bytes.concat (list.reverse acc)
            else
                first_paragraph rest seen ((if acc == [] then l else bytes.concat [b"\n", l]) :: acc)

partial fn link_line out rel fs -> r : out~String, rel~String, fs~Fs, r~Io String
    do
        read <- files.read (string.bytes (join_path out rel)) fs
        let title = match read
            Ok text ->
                match lit.title text
                    Some t -> as_string t
                    None   -> rel
            Err _   -> rel
        pure ("- [" ++ title ++ "](" ++ rel ++ ")\n")

partial fn link_lines out rels fs -> r : out~String, rels~List String, fs~Fs, r~Io (List String)
    match rels
        []          -> pure []
        rel :: rest ->
            do
                line <- link_line out rel fs
                others <- link_lines out rest fs
                pure (line :: others)

# The documentation `llms.txt` lists: the latest only (§15.6).
partial fn in_docs rel : rel~String
    bytes.matches_at (string.bytes rel) 0 b"docs/latest/"

partial fn only_docs rels -> r : rels~List String, r~List String
    match rels
        []        -> []
        x :: rest -> if in_docs x then x :: only_docs rest else only_docs rest

partial fn llms out pages index fs -> r : out~String, pages~List String, index~Bytes, fs~Fs, r~Io (Result String String)
    let title = match lit.title index
        Some t -> as_string t
        None   -> "Checkers"
    let head = string.concat [
        "# ", title, "\n\n> ", summary index, "\n\n",
        "Every page of this site is also Markdown: replace `.html` with `.md`.\n\n## Pages\n\n"]
    do
        found <- files_under out "." ".md" fs
        match found
            Err e  -> pure (Err e)
            Ok all -> llms_of out pages head (only_docs all) fs

partial fn llms_of out pages head docs fs -> r : out~String, pages~List String, head~String, docs~List String, fs~Fs,
                                                 r~Io (Result String String)
    do
        listed <- link_lines out pages fs
        documented <- if docs == []
            pure []
        else
            do
                lines <- link_lines out docs fs
                pure ("\n## Packages\n\n" :: lines)
        pure (Ok (string.concat (head :: listed ++ documented)))

# `checkers site SRC -o OUT`.
internal partial fn site args ckc term fs p -> code : args~List String, ckc~Bytes, term~Term, fs~Fs, p~Proc,
                                                      code~Io ExitCode
    match args
        [src, "-o", out] ->
            do
                found <- files_under src "." ".md" fs
                std <- std_modules ckc p
                let none = \q n ty -> None
                have manifest.std_is_a_name
                let cx = Context (symbols_of "std" "" std) (prelude_scope std) "docs/latest/std/" (Compiler ckc "" []) none None
                made <- files.create_dirs (string.bytes out) fs
                match made
                    Err e -> fail (out ++ ": " ++ files.describe e) term
                    Ok _  ->
                        match found
                            Err e    -> fail e term
                            Ok pages -> written_site src out pages cx fs p term
        _                ->
            do
                terminal.eprint_line USAGE term
                pure (Failure 2)

partial fn written_site src out pages cx fs p term -> code : src~String, out~String, pages~List String, cx~Context, fs~Fs,
                                                             p~Proc, term~Term, code~Io ExitCode
    do
        rendered <- render_pages src out pages cx fs p term
        match rendered
            Err e -> fail e term
            Ok _  ->
                do
                    read <- files.read (string.bytes (join_path src "index.md")) fs
                    let index = match read
                        Ok t  -> t
                        Err _ -> b""
                    made <- llms out pages index fs
                    match made
                        Err e   -> fail e term
                        Ok text ->
                            do
                                written <- files.write (string.bytes (join_path out "llms.txt")) (string.bytes text) fs
                                match written
                                    Err e -> fail ("llms.txt: " ++ files.describe e) term
                                    Ok _  -> pure Success
