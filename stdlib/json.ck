# json.ck — RFC 8259 JSON: a parser and a renderer, with a proof that
# parsing what was rendered gives it back. The worked example for SPEC.md §9.
#
# Parsing has two stages, each a parser in `std.parse`'s sense: `tokenize`
# reads bytes into tokens, each with where it starts, and the instance
# `Parsable Json JsonToken` reads tokens into a value.
#
# What the compiler proves about this module (nothing here is a runtime check):
#   • every byte access `src[i]` is in bounds          (refinements on i)
#   • both stages terminate on every input             (each reader takes at least one byte or token)
#   • every Err position points inside the input       (Error's invariant, `inside`)
#   • a Json object can never hold duplicate keys      (Obj's constructor invariant)
#   • parse (render v) == Ok v for every v within the depth limit   (lemma `roundtrip`)

module std.json

import std.core (Bool, True, False, Char, Int, Nat, Option, Some, None, Result, Ok, Err, U8, not, size)
import std.seq (Seq, contains, len)
import std.collection.list
import std.collection.list (List)
import std.collection.array (Bytes)
import std.string (String, join)
import std.decimal
import std.decimal (Decimal)          # sealed: exact decimal numbers, read and rendered
import std.utf8                       # sealed: decode_at, encode, and their lemmas
import std.collection.array
import std.string
import std.char
import std.collection.list (keys, unique, reverse, map, max_of)   # `keys` is exported transparent
import std.parse (Parsable, Token, token, consumed, suffix, suffix_refl, suffix_trans, suffix_size, fix, fix_unfold)

# ── Data ─────────────────────────────────────────────────────────────────────

# A JSON value. An object's keys are distinct (the constructor requires
# it) and keep their order. Numbers are exact decimals.
export enum Json
    Null
    Bool b     : b~Bool
    Num n      : n~Decimal
    Str s      : s~String
    Arr items  : items~List Json
    Obj fields : fields~List (String, Json), unique (keys fields)

# Object members. Insertion order is kept; duplicates are unrepresentable.
type Members = fs~List (String, Json), unique (keys fs)

# What went wrong in a parse.
export enum ErrorKind
    UnexpectedEnd
    UnexpectedByte b : b~U8
    BadEscape
    BadUtf8
    ControlInString
    DuplicateKey k   : k~String
    TooDeep
    TrailingInput

# An error always points into the input it came from. `src`, a parameter of
# the type, exists only in the type, so an `Error` holds only its kind and
# its offset at run time.
export record Error src : src~Bytes
    pos~Nat, pos <= len src
    kind~ErrorKind

# How deeply arrays and objects may nest in what `parse` accepts.
export let MAX_DEPTH = 512

# How deeply `v`'s arrays and objects nest: 0 for a scalar.
export fn depth v -> d : v~Json, d~Nat
    match v
        Arr items  -> 1 + max_of (map depth items)
        Obj fields -> 1 + max_of (map (\(_, x) -> depth x) fields)
        _          -> 0

# ── Tokens ───────────────────────────────────────────────────────────────────

# A JSON token (RFC 8259 §2): punctuation, a string with its escapes read, a
# number, or a literal name.
export enum JsonToken
    BeginArray                # `[`
    EndArray                  # `]`
    BeginObject               # `{`
    EndObject                 # `}`
    NameSeparator             # `:`
    ValueSeparator            # `,`
    StringToken s : s~String
    NumberToken n : n~Decimal
    TrueToken
    FalseToken
    NullToken

# A token, and where its first byte is in the input.
export record Located
    at~Nat
    kind~JsonToken

instance Token JsonToken JsonToken
    transparent fn token v t
        v

instance Token Located JsonToken
    transparent fn token v t
        v.kind

# An input's tokens in order, and how it ends: with nothing but whitespace
# left, or with bytes that aren't a token (where they start, and where and
# why reading them failed).
export enum Tokens
    End
    Stop at pos kind : at~Nat, pos~Nat, kind~ErrorKind
    More t rest      : t~Located, rest~Tokens

instance Seq Tokens
    type Elem = Located
    transparent fn uncons ts
        match ts
            More t rest -> Some (t, rest)
            _           -> None

# Whether `ts`'s positions are in an input of `n` bytes: each token starts
# at one of its bytes, and an error is at most at its end.
export fn inside ts n -> b : ts~Tokens, n~Nat, b~Bool
    match ts
        End           -> True
        Stop at pos _ -> at < n and pos <= n
        More t rest   -> t.at < n and inside rest n

# ── Reading tokens ───────────────────────────────────────────────────────────

# Why a token couldn't be read, and where: how many bytes were left there.
record LexError
    left~Nat
    kind~ErrorKind

# Whether a failure `r` happened within `xs`.
fn fails_within r xs -> b : r~Result LexError a, xs~Bytes, b~Bool
    match r
        Ok _  -> True
        Err e -> e.left <= len xs

# The tokens of `src`, each after any whitespace. They end with `Stop` at
# bytes that aren't a token, or at an array or object nested deeper than
# `MAX_DEPTH`.
export fn tokenize src -> r : src~Bytes, r~Tokens, inside r (len src)
    lex src (len src) 0

# The tokens of `xs`, the last `len xs` bytes of `total`, inside `depth`
# arrays and objects. Whitespace between them is skipped.
fn lex xs total depth -> r : xs~Bytes, total~Nat, len xs <= total, depth~Nat, r~Tokens, inside r total
    decreasing size xs
    match xs
        []        -> End
        b :: rest ->
            let at = total - len xs
            if is_ws b
                lex rest total depth
            else if (b == '[' or b == '{') and depth >= MAX_DEPTH
                Stop at at TooDeep
            else
                match read_token xs
                    Err e         -> Stop at (total - e.left) e.kind
                    Ok (t, after) -> More (Located at t) (lex after total (nested depth t))

# How deeply the token after `t` is nested.
fn nested depth t -> d : depth~Nat, t~JsonToken, d~Nat
    match t
        BeginArray  -> depth + 1
        BeginObject -> depth + 1
        EndArray    -> if depth > 0 then depth - 1 else 0
        EndObject   -> if depth > 0 then depth - 1 else 0
        _           -> depth

fn is_ws b : b~U8
    b == ' ' or b == '\t' or b == '\n' or b == '\r'

# One token from the front of `xs`.
fn read_token xs -> r : xs~Bytes, r~Result LexError (JsonToken, Bytes), consumed r xs, fails_within r xs
    match xs
        []        -> Err (LexError 0 UnexpectedEnd)
        b :: rest ->
            if b == '['
                Ok (BeginArray, rest)
            else if b == ']'
                Ok (EndArray, rest)
            else if b == '{'
                Ok (BeginObject, rest)
            else if b == '}'
                Ok (EndObject, rest)
            else if b == ':'
                Ok (NameSeparator, rest)
            else if b == ','
                Ok (ValueSeparator, rest)
            else if b == '"'
                match chars rest []
                    Ok (s, after) ->
                        have suffix_size after rest
                        Ok (StringToken s, after)
                    Err e         -> Err e
            else if b == 'n' or b == 't' or b == 'f'
                name xs
            else
                match Parsable.parse xs Decimal Int
                    Ok (n, after) -> Ok (NumberToken n, after)
                    Err _         -> Err (LexError (len xs) (UnexpectedByte b))

# `null`, `true` or `false`.
fn name xs -> r : xs~Bytes, r~Result LexError (JsonToken, Bytes), consumed r xs, fails_within r xs
    match xs
        'n' :: 'u' :: 'l' :: 'l' :: rest        -> Ok (NullToken, rest)
        't' :: 'r' :: 'u' :: 'e' :: rest        -> Ok (TrueToken, rest)
        'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest -> Ok (FalseToken, rest)
        b :: _                                  -> Err (LexError (len xs) (UnexpectedByte b))
        []                                      -> Err (LexError 0 UnexpectedEnd)

# ── Strings ──────────────────────────────────────────────────────────────────

# A string's characters after those in `acc` (reversed), up to and past its
# closing quote.
fn chars xs acc -> r : xs~Bytes, acc~List Char, r~Result LexError (String, Bytes), consumed r xs,
                       fails_within r xs
    match xs
        []        -> Err (LexError 0 UnexpectedEnd)
        b :: rest ->
            if b == '"'
                Ok (string.from_chars (reverse acc), rest)
            else if b == '\\'
                match escape rest
                    Err e         -> Err e
                    Ok (c, after) ->
                        match chars after (c :: acc)
                            Err e        -> Err e
                            Ok (s, more) ->
                                have suffix_trans more after rest
                                have suffix_size more after
                                Ok (s, more)
            else if b < 0x20
                Err (LexError (len xs) ControlInString)
            else
                match utf8.decode_at xs 0
                    Some (c, stop) ->
                        let after = skip xs stop
                        match chars after (c :: acc)
                            Err e        -> Err e
                            Ok (s, more) ->
                                have suffix_trans more after xs
                                have suffix_size more after
                                Ok (s, more)
                    None           -> Err (LexError (len xs) BadUtf8)

# `xs` without its first `k` bytes, `0 < k <= len xs`.
fn skip xs k -> r : xs~Bytes, k~Nat, 0 < k, k <= len xs, r~Bytes, suffix r xs, len r + k == len xs
    match xs
        _ :: rest ->
            if k == 1
                rest
            else
                skip rest (k - 1)
        []        -> xs

# The character an escape after `\` stands for.
fn escape xs -> r : xs~Bytes, r~Result LexError (Char, Bytes), consumed r xs, fails_within r xs
    match xs
        b :: rest ->
            if b == '"'
                Ok (c'"', rest)
            else if b == '\\'
                Ok (c'\\', rest)
            else if b == '/'
                Ok (c'/', rest)
            else if b == 'b'
                Ok (c'\x08', rest)
            else if b == 'f'
                Ok (c'\x0c', rest)
            else if b == 'n'
                Ok (c'\n', rest)
            else if b == 'r'
                Ok (c'\r', rest)
            else if b == 't'
                Ok (c'\t', rest)
            else if b == 'u'
                match unicode_escape rest
                    Err e         -> Err e
                    Ok (c, after) ->
                        have suffix_size after rest
                        Ok (c, after)
            else
                Err (LexError (len xs) BadEscape)
        []        -> Err (LexError 0 BadEscape)

type Hex16 = n~Nat, n < 0x10000

fn hex_digit b : b~U8
    ('0' <= b and b <= '9') or ('a' <= b and b <= 'f') or ('A' <= b and b <= 'F')

# U8 is a refinement of Nat (n < 256), so `b - '0'` is Nat subtraction; its
# precondition b >= '0' follows from hex_digit b and the branch taken.
fn hex_value b -> n : b~U8, hex_digit b, n~Nat, n < 16
    if b <= '9' then b - '0' else if b <= 'F' then b - 'A' + 10 else b - 'a' + 10

# Four hex digits.
fn hex4 xs -> r : xs~Bytes, r~Result LexError (Hex16, Bytes), consumed r xs, fails_within r xs
    if len xs >= 4 and hex_digit xs[0] and hex_digit xs[1] and hex_digit xs[2] and hex_digit xs[3]
        Ok (hex_value xs[0] * 4096 + hex_value xs[1] * 256 + hex_value xs[2] * 16 + hex_value xs[3], skip xs 4)  # < 0x10000: each digit < 16
    else
        Err (LexError (len xs) BadEscape)

# The character after `\u`: four hex digits, or a surrogate pair of them.
fn unicode_escape xs -> r : xs~Bytes, r~Result LexError (Char, Bytes), consumed r xs, fails_within r xs
    match hex4 xs
        Err e          -> Err e
        Ok (hi, after) ->
            if 0xD800 <= hi and hi < 0xDC00                 # high surrogate: needs a pair
                match low_surrogate hi after
                    Err e        -> Err e
                    Ok (c, rest) ->
                        have size rest < size after
                        have suffix_trans rest after xs
                        Ok (c, rest)
            else if 0xDC00 <= hi and hi < 0xE000            # lone low surrogate
                Err (LexError (len xs) BadEscape)
            else
                Ok (char.from_scalar hi, after)             # requires: not a surrogate — proven above

# The character a high surrogate `hi` and the low one after it, `\u` and
# four hex digits, stand for.
fn low_surrogate hi after -> r : hi~Nat, 0xD800 <= hi, hi < 0xDC00, after~Bytes, r~Result LexError (Char, Bytes),
                                 consumed r after, fails_within r after
    match after
        '\\' :: 'u' :: more ->
            have suffix_refl more
            match hex4 more
                Err e         -> Err e
                Ok (lo, rest) ->
                    if 0xDC00 <= lo and lo < 0xE000
                        have suffix_trans rest more after
                        Ok (char.from_surrogates hi lo, rest)
                    else
                        Err (LexError (len after) BadEscape)
        _                   -> Err (LexError (len after) BadEscape)

# ── Values from tokens ───────────────────────────────────────────────────────

# Why tokens aren't a value, and where: how many tokens were left there.
export record TokenError
    left~Nat
    kind~TokenErrorKind

# What was wrong with the tokens.
export enum TokenErrorKind
    UnexpectedToken            # the token there can't be there
    MissingValue               # they end where a value should start
    MissingKey                 # they end where an object's key should be
    MissingSeparator           # they end where `:`, `,`, `]` or `}` should be
    RepeatedKey k : k~String   # an object's key that it already has

# A value read from tokens: `Parsable.parse ts Json JsonToken`. Any depth
# of nesting is read; `parse` limits it as it reads the tokens.
instance Parsable Json JsonToken
    type Error = TokenError
    fn parse xs a t
        fix (\zs self -> value self zs zs) xs

# A value at the front of `xs`; `self` reads one from anything smaller than
# `top`.
fn value self top xs -> r : Seq s, Token (Seq.Elem s) JsonToken,
                            self~(ys~s -> sr~Result TokenError (Json, s), size ys < size top, consumed sr ys),
                            top~ghost s, xs~s, size xs <= size top, r~Result TokenError (Json, s),
                            consumed r xs
    match xs
        []        -> Err (TokenError 0 MissingValue)
        x :: rest ->
            match token x JsonToken
                NullToken     -> Ok (Null, rest)
                TrueToken     -> Ok (Bool True, rest)
                FalseToken    -> Ok (Bool False, rest)
                StringToken s -> Ok (Str s, rest)
                NumberToken n -> Ok (Num n, rest)
                BeginArray    ->
                    match array self top rest
                        Err e             -> Err e
                        Ok (items, after) ->
                            have suffix_trans after rest xs
                            Ok (Arr items, after)
                BeginObject   ->
                    match object self top rest
                        Err e              -> Err e
                        Ok (fields, after) ->
                            have suffix_trans after rest xs
                            Ok (Obj fields, after)          # fields~Members carries unique (keys …)
                _             -> Err (TokenError (Seq.len xs) UnexpectedToken)

# An array's items after its `[`, and its `]`.
fn array self top xs -> r : Seq s, Token (Seq.Elem s) JsonToken,
                            self~(ys~s -> sr~Result TokenError (Json, s), size ys < size top, consumed sr ys),
                            top~ghost s, xs~s, size xs < size top, r~Result TokenError (List Json, s),
                            consumed r xs
    match xs
        []        -> Err (TokenError 0 MissingValue)
        x :: rest ->
            match token x JsonToken
                EndArray -> Ok ([], rest)
                _        -> elements self top xs []

# Items after `acc` (reversed), each followed by `,` or, for the last, `]`.
fn elements self top xs acc -> r : Seq s, Token (Seq.Elem s) JsonToken,
                                   self~(ys~s -> sr~Result TokenError (Json, s), size ys < size top,
                                         consumed sr ys),
                                   top~ghost s, xs~s, size xs < size top, acc~List Json,
                                   r~Result TokenError (List Json, s), consumed r xs
    decreasing size xs
    match self xs
        Err e       -> Err e
        Ok (v, mid) ->
            match mid
                []        -> Err (TokenError 0 MissingSeparator)
                y :: rest ->
                    have suffix_refl rest
                    have suffix_trans rest mid xs
                    have suffix_size mid xs
                    match token y JsonToken
                        ValueSeparator ->
                            match elements self top rest (v :: acc)
                                Err e             -> Err e
                                Ok (items, after) ->
                                    have suffix_trans after rest xs
                                    Ok (items, after)
                        EndArray       -> Ok (reverse (v :: acc), rest)
                        _              -> Err (TokenError (Seq.len mid) UnexpectedToken)

# An object's members after its `{`, and its `}`.
fn object self top xs -> r : Seq s, Token (Seq.Elem s) JsonToken,
                             self~(ys~s -> sr~Result TokenError (Json, s), size ys < size top, consumed sr ys),
                             top~ghost s, xs~s, size xs < size top, r~Result TokenError (Members, s),
                             consumed r xs
    match xs
        []        -> Err (TokenError 0 MissingKey)
        x :: rest ->
            match token x JsonToken
                EndObject -> Ok ([], rest)
                _         -> members self top xs []

# Members after `acc` (reversed), each a key, `:` and a value, followed by
# `,` or, for the last, `}`.
fn members self top xs acc -> r : Seq s, Token (Seq.Elem s) JsonToken,
                                  self~(ys~s -> sr~Result TokenError (Json, s), size ys < size top,
                                        consumed sr ys),
                                  top~ghost s, xs~s, size xs < size top, acc~Members,
                                  r~Result TokenError (Members, s), consumed r xs
    decreasing size xs
    match xs
        []        -> Err (TokenError 0 MissingKey)
        x :: rest ->
            match token x JsonToken
                StringToken k ->
                    if contains (keys acc) k
                        Err (TokenError (Seq.len xs) (RepeatedKey k))
                    else
                        match rest
                            []         -> Err (TokenError 0 MissingSeparator)
                            c :: after ->
                                match token c JsonToken
                                    NameSeparator ->
                                        match self after
                                            Err e       -> Err e
                                            Ok (v, mid) ->
                                                have list.unique_cons k (keys acc)     # ¬contains ∧ unique ⇒ still unique
                                                let acc2 = (k, v) :: acc
                                                match mid
                                                    []        -> Err (TokenError 0 MissingSeparator)
                                                    y :: more ->
                                                        have suffix_trans mid after xs
                                                        have suffix_size mid after
                                                        have suffix_refl more
                                                        have suffix_trans more mid xs
                                                        match token y JsonToken
                                                            ValueSeparator ->
                                                                match members self top more acc2
                                                                    Err e             -> Err e
                                                                    Ok (fields, last) ->
                                                                        have suffix_trans last more xs
                                                                        Ok (fields, last)
                                                            EndObject      ->
                                                                have list.keys_reverse acc2
                                                                have list.unique_reverse (keys acc2)
                                                                Ok (reverse acc2, more)
                                                            _              ->
                                                                Err (TokenError (Seq.len mid) UnexpectedToken)
                                    _             -> Err (TokenError (Seq.len rest) UnexpectedToken)
                _             -> Err (TokenError (Seq.len xs) UnexpectedToken)

# ── Parsing ──────────────────────────────────────────────────────────────────

# Parse one JSON value (RFC 8259), with optional whitespace around it.
# An error says where in `src` it happened. Nesting deeper than
# `MAX_DEPTH` is `TooDeep`; a repeated object key is `DuplicateKey`.
export fn parse src -> r : src~Bytes, r~Result (Error src) Json
    let ts = tokenize src
    match Parsable.parse ts Json JsonToken
        Ok (v, rest) ->
            have inside_suffix rest ts (len src)
            match rest
                End         -> Ok v
                More t _    -> Err (Error t.at TrailingInput)
                Stop at _ _ -> Err (Error at TrailingInput)
        Err e        ->
            let n = Seq.len ts
            Err (located src (drop ts (if e.left <= n then n - e.left else 0) (len src)) e.kind)

# The error `e` where the tokens left are `here`. Where they end with bytes
# that aren't a token, reading those as the value, key or separator wanted
# there gives the error the bytes would.
fn located src here e -> r : src~Bytes, here~Tokens, inside here (len src), e~TokenErrorKind, r~Error src
    match here
        More t _        ->
            match e
                RepeatedKey k -> Error t.at (DuplicateKey k)
                _             -> Error t.at (UnexpectedByte src[t.at])
        Stop at pos why ->
            match e
                MissingValue -> Error pos why
                MissingKey   -> if src[at] == '"' then Error pos why else Error at (UnexpectedByte src[at])
                _            -> Error at (UnexpectedByte src[at])
        End             -> Error (len src) UnexpectedEnd

# `ts` without its first `k` tokens.
fn drop ts k n -> r : ts~Tokens, k~Nat, n~ghost Nat, inside ts n, r~Tokens, inside r n
    match ts
        More _ rest -> if k == 0 then ts else drop rest (k - 1) n
        _           -> ts

# What is left of tokens inside an input is inside it.
lemma inside_suffix rest ts n : rest~Tokens, ts~Tokens, n~Nat, suffix rest ts, inside ts n
    ensures inside rest n
    proof
        match ts
            More _ more -> if rest == ts then auto else have inside_suffix rest more n
            _           -> auto

# ── Rendering ────────────────────────────────────────────────────────────────

# `v` as compact JSON, without whitespace. `parse` gives `v` back (lemma
# `roundtrip`).
export fn render v -> s : v~Json, s~String
    match v
        Null       -> "null"
        Bool b     -> if b then "true" else "false"
        Num n      -> decimal.render n
        Str s      -> quote s
        Arr items  -> "[" ++ join "," (map render items) ++ "]"
        Obj fields -> "{" ++ join "," (map (\(k, x) -> quote k ++ ":" ++ render x) fields) ++ "}"

fn quote s -> q : s~String, q~String
    "\"" ++ string.concat_map escape_char s ++ "\""

fn escape_char c -> s : c~Char, s~String
    match c
        c'"'  -> "\\\""
        c'\\' -> "\\\\"
        c'\n' -> "\\n"
        c'\r' -> "\\r"
        c'\t' -> "\\t"
        _ if char.code c < 0x20 -> "\\u" ++ hex4_string (char.code c)
        _     -> string.from_char c

fn hex4_string n -> s : n~Nat, n < 0x10000, s~String
    string.from_chars [hex_char (n / 4096), hex_char (n / 256 % 16), hex_char (n / 16 % 16), hex_char (n % 16)]

fn hex_char d -> c : d~Nat, d < 16, c~Char
    if d < 10 then char.from_ascii ('0' + d) else char.from_ascii ('a' + (d - 10))

# ── Proofs ───────────────────────────────────────────────────────────────────
#
# `roundtrip` composes the stages' round trips: `lex_value`, the bytes of a
# rendered value read as `tokens_of` it, and `build`, those tokens read as
# the value.

# Bytes that may legally follow a JSON value.
fn delimits post : post~Bytes
    len post == 0 or is_ws post[0] or post[0] == ',' or post[0] == ']' or post[0] == '}' or post[0] == ':'

# The first byte of a rendered value, as `read_token` dispatches on it.
fn starts_value c -> r : c~U8, r~Bool
    c == 'n' or c == 't' or c == 'f' or c == '"' or c == '[' or c == '{' or c == '-' or (c >= '0' and c <= '9')

lemma render_first v : v~Json
    let b = utf8.encode (render v)
    ensures len b > 0 and starts_value b[0]
    proof
        match v
            Num n -> have decimal.render_starts n
            _     -> auto

# How many bytes `v` renders to.
fn width v -> n : v~Json, n~Nat
    len (utf8.encode (render v))

# The tokens of `v` rendered from position `at`, then `tail`.
fn tokens_of v at tail -> r : v~Json, at~Nat, tail~Tokens, r~Tokens
    match v
        Null       -> More (Located at NullToken) tail
        Bool b     -> More (Located at (if b then TrueToken else FalseToken)) tail
        Num n      -> More (Located at (NumberToken n)) tail
        Str s      -> More (Located at (StringToken s)) tail
        Arr items  -> More (Located at BeginArray) (items_of items (at + 1) tail)
        Obj fields -> More (Located at BeginObject) (fields_of fields (at + 1) tail)

# The tokens of an array's items rendered from `at`, its `]`, then `tail`.
fn items_of items at tail -> r : items~List Json, at~Nat, tail~Tokens, r~Tokens
    match items
        []        -> More (Located at EndArray) tail
        x :: rest ->
            let e = at + width x
            match rest
                [] -> tokens_of x at (More (Located e EndArray) tail)
                _  -> tokens_of x at (More (Located e ValueSeparator) (items_of rest (e + 1) tail))

# The tokens of an object's members rendered from `at`, its `}`, then `tail`.
fn fields_of fields at tail -> r : fields~List (String, Json), at~Nat, tail~Tokens, r~Tokens
    match fields
        []             -> More (Located at EndObject) tail
        (k, x) :: rest ->
            let c = at + len (utf8.encode (quote k))
            let e = c + 1 + width x
            More (Located at (StringToken k)) (More (Located c NameSeparator) (tokens_of x (c + 1) (fields_after rest e tail)))

# The tokens after a member ending at `e`: `}` then `tail`, or `,` and the
# members `rest`.
fn fields_after rest e tail -> r : rest~List (String, Json), e~Nat, tail~Tokens, r~Tokens
    match rest
        [] -> More (Located e EndObject) tail
        _  -> More (Located e ValueSeparator) (fields_of rest (e + 1) tail)

# ── Bytes read as tokens ─────────────────────────────────────────────────────

# A rendered value is read as its tokens, at any depth it fits in, whatever
# delimits it.
lemma lex_value v post total d : v~Json, post~Bytes, delimits post, total~Nat, d~Nat, d + depth v <= MAX_DEPTH,
                                 len (utf8.encode (render v) ++ post) <= total
    let xs = utf8.encode (render v) ++ post
    ensures lex xs total d == tokens_of v (total - len xs) (lex post total d)
    proof
        have render_first v
        match v
            Null       ->
                have read_null post
                have lex_step xs NullToken post total d
            Bool b     ->
                if b
                    have read_true post
                    have lex_step xs TrueToken post total d
                else
                    have read_false post
                    have lex_step xs FalseToken post total d
            Num n      ->
                have decimal.render_starts n
                have decimal.parse_render n post
                have render v == decimal.render n
                have read_number xs n post
                have lex_step xs (NumberToken n) post total d
            Str s      ->
                have string_token_render s post
                have lex_step xs (StringToken s) post total d
            Arr items  ->
                have max_of (map depth items) >= 0
                have d < MAX_DEPTH
                let ys = utf8.encode (join "," (map render items) ++ "]") ++ post
                have render v == "[" ++ join "," (map render items) ++ "]"
                have xs == b"[" ++ ys
                have uncons_one b"[" ys
                have lex_step xs BeginArray ys total d
                have lex_items items post total (d + 1)
            Obj fields ->
                have map_member_text fields
                have map_member_depth fields
                have render (Obj fields) == "{" ++ join "," (map member_text fields) ++ "}"
                have depth v == 1 + max_of (map member_depth fields)
                have d < MAX_DEPTH
                let ys = utf8.encode (join "," (map member_text fields) ++ "}") ++ post
                have xs == b"{" ++ ys
                have uncons_one b"{" ys
                have lex_step xs BeginObject ys total d
                have lex_fields fields post total (d + 1)

# `null`, `true` and `false` are read as their tokens, whatever follows.
lemma read_null post : post~Bytes
    ensures read_token (b"null" ++ post) == Ok (NullToken, post)
    proof
        auto

lemma read_true post : post~Bytes
    ensures read_token (b"true" ++ post) == Ok (TrueToken, post)
    proof
        auto

lemma read_false post : post~Bytes
    ensures read_token (b"false" ++ post) == Ok (FalseToken, post)
    proof
        auto

# One token read off the front of `xs`, which doesn't start with whitespace.
lemma lex_step xs t rest total d : xs~Bytes, len xs > 0, not (is_ws xs[0]), total~Nat, len xs <= total, d~Nat,
                                   not ((xs[0] == '[' or xs[0] == '{') and d >= MAX_DEPTH),
                                   t~JsonToken, rest~Bytes, read_token xs == Ok (t, rest)
    ensures lex xs total d == More (Located (total - len xs) t) (lex rest total (nested d t))
    proof
        have array.uncons_slice xs

# A number is read as its token.
lemma read_number xs n rest : xs~Bytes, len xs > 0, xs[0] == '-' or (xs[0] >= '0' and xs[0] <= '9'), n~Decimal,
                              rest~Bytes, Parsable.parse xs Decimal Int == Ok (n, rest)
    ensures read_token xs == Ok (NumberToken n, rest)
    proof
        have array.uncons_slice xs

# Reading one byte off `a ++ rest`, where `a` is that byte, leaves `rest`.
lemma uncons_one a rest : a~Bytes, len a == 1, rest~Bytes
    ensures Seq.uncons (a ++ rest) == Some (a[0], rest)
    proof
        have array.uncons_slice (a ++ rest)
        have array.slice_append a rest b""

# Reading one byte off `a ++ b` leaves the rest of `a`, then `b`.
lemma uncons_append a b : a~Bytes, len a > 0, b~Bytes
    ensures Seq.uncons (a ++ b) == Some (a[0], array.slice a 1 (len a) ++ b)
    proof
        let h = array.slice a 0 1
        let t = array.slice a 1 (len a)
        have array.slice_join a 0 1 (len a)
        have array.slice_append b"" a b""
        have array.slice_append h (t ++ b) b""
        have array.uncons_slice (a ++ b)

# Taking `len a` bytes off `a ++ b` leaves `b`.
lemma skip_append a b : a~Bytes, len a > 0, b~Bytes
    ensures skip (a ++ b) (len a) == b
    proof
        match a
            []        -> auto
            _ :: rest ->
                have array.uncons_slice a
                have uncons_append a b
                if len rest == 0 then auto else have skip_append rest b

# A punctuation byte is read as its token, whatever follows.
lemma lex_punct p t post total d : p~Bytes, len p == 1, t~JsonToken, post~Bytes, total~Nat, d~Nat,
                                   len (p ++ post) <= total, read_token (p ++ post) == Ok (t, post),
                                   not (is_ws p[0]), p[0] != '[', p[0] != '{'
    ensures lex (p ++ post) total d == More (Located (total - len (p ++ post)) t) (lex post total (nested d t))
    proof
        have uncons_one p post
        have lex_step (p ++ post) t post total d

# An array's items and `]`, inside an array at `d`.
lemma lex_items items post total d : items~List Json, post~Bytes, delimits post, total~Nat, d~Nat, 0 < d,
                                     d + max_of (map depth items) <= MAX_DEPTH,
                                     len (utf8.encode (join "," (map render items) ++ "]") ++ post) <= total
    let ys = utf8.encode (join "," (map render items) ++ "]") ++ post
    ensures lex ys total d == items_of items (total - len ys) (lex post total (d - 1))
    proof
        have nested d EndArray == d - 1 and nested d ValueSeparator == d
        match items
            []        ->
                have uncons_one b"]" post
                have lex_punct b"]" EndArray post total d
            x :: rest ->
                have list.max_of_cons (depth x) (map depth rest)
                have d + depth x <= MAX_DEPTH
                match rest
                    [] ->
                        have join "," (map render items) == render x
                        have ys == utf8.encode (render x) ++ (b"]" ++ post)
                        have lex_value x (b"]" ++ post) total d
                        have uncons_one b"]" post
                        have lex_punct b"]" EndArray post total d
                        let at = total - len ys
                        let e = at + width x
                        have total - len (b"]" ++ post) == e
                        have lex (b"]" ++ post) total d == More (Located e EndArray) (lex post total (d - 1))
                        have lex ys total d == tokens_of x at (More (Located e EndArray) (lex post total (d - 1)))
                    _  ->
                        let zs = utf8.encode (join "," (map render rest) ++ "]") ++ post
                        have join "," (map render items) == render x ++ "," ++ join "," (map render rest)
                        have ys == utf8.encode (render x) ++ (b"," ++ zs)
                        have lex_value x (b"," ++ zs) total d
                        have uncons_one b"," zs
                        have lex_punct b"," ValueSeparator zs total d
                        have lex_items rest post total d
                        let at = total - len ys
                        let e = at + width x
                        have total - len (b"," ++ zs) == e
                        have total - len zs == e + 1
                        let more = items_of rest (e + 1) (lex post total (d - 1))
                        have lex (b"," ++ zs) total d == More (Located e ValueSeparator) more
                        have lex ys total d == tokens_of x at (More (Located e ValueSeparator) more)

# An object's members and `}`, inside an object at `d`.
lemma lex_fields fields post total d : fields~List (String, Json), post~Bytes, delimits post, total~Nat, d~Nat, 0 < d,
                                       d + max_of (map member_depth fields) <= MAX_DEPTH,
                                       len (utf8.encode (join "," (map member_text fields) ++ "}") ++ post) <= total
    let ys = utf8.encode (join "," (map member_text fields) ++ "}") ++ post
    ensures lex ys total d == fields_of fields (total - len ys) (lex post total (d - 1))
    proof
        match fields
            []             ->
                have uncons_one b"}" post
                have lex_punct b"}" EndObject post total d
            (k, x) :: rest ->
                have list.max_of_cons (depth x) (map member_depth rest)
                have member_text (k, x) == quote k ++ ":" ++ render x
                have member_depth (k, x) == depth x
                have join "," (map member_text fields) ++ "}" == quote k ++ ":" ++ render x ++ fields_tail rest
                let after = utf8.encode (fields_tail rest) ++ post
                have lex_after rest post total d
                have lex_member k x after ys total d

# What follows a member: `}`, or `,` and more members and `}`.
fn fields_tail rest -> s : rest~List (String, Json), s~String
    match rest
        [] -> "}"
        _  -> "," ++ join "," (map member_text rest) ++ "}"

# What follows a member, after it inside an object at `d`.
lemma lex_after rest post total d : rest~List (String, Json), post~Bytes, delimits post, total~Nat, d~Nat, 0 < d,
                                    d + max_of (map member_depth rest) <= MAX_DEPTH,
                                    len (utf8.encode (fields_tail rest) ++ post) <= total
    let after = utf8.encode (fields_tail rest) ++ post
    ensures delimits after and lex after total d == fields_after rest (total - len after) (lex post total (d - 1))
    proof
        have nested d EndObject == d - 1
        let e = total - len after
        match rest
            [] ->
                have after == b"}" ++ post
                have uncons_one b"}" post
                have lex_punct b"}" EndObject post total d
            _  ->
                let zs = utf8.encode (join "," (map member_text rest) ++ "}") ++ post
                let tail = lex post total (d - 1)
                have after == b"," ++ zs
                have delimits after
                have lex_comma zs after total d
                have lex_fields rest post total d
                have fields_at rest (total - len zs) (e + 1) tail
                let members = fields_of rest (total - len zs) tail
                have more_eq (lex after total d) members (fields_of rest (e + 1) tail) (fields_after rest e tail) (Located e ValueSeparator)

# `x` is `w` where both are `l` before equal tokens. The last step of
# `lex_after`: the tokens `lex`, `fields_of` and `fields_after` make taken as
# values, so Z3 compares them without unfolding those functions.
lemma more_eq x y z w l : x~Tokens, y~Tokens, z~Tokens, w~Tokens, l~Located, x == More l y, y == z, w == More l z
    ensures x == w

# The members' tokens from `a` are those from `b` where `a == b`: apart, so
# no goal needs that arithmetic inside an application of `fields_of`.
lemma fields_at fields a b tail : fields~List (String, Json), a~Nat, b~Nat, a == b, tail~Tokens
    ensures fields_of fields a tail == fields_of fields b tail

# A `,` read off the front of `after`, then `zs`, at `d`.
# `after` is a parameter, not a `let`, for the reason `lex_member`'s `ys`
# is: the goal applies `lex` to `after` itself, as the facts at the use do.
lemma lex_comma zs after total d : zs~Bytes, after~Bytes, after == b"," ++ zs, total~Nat, len after <= total, d~Nat
    ensures lex after total d == More (Located (total - len after) ValueSeparator) (lex zs total d)
    proof
        have uncons_one b"," zs
        have lex_punct b"," ValueSeparator zs total d
        have nested d ValueSeparator == d

# One member, `"k":x`, before what follows it.
# `ys` is a parameter, not a `let`: at a use where the bytes are written
# another way, their equation is this lemma's precondition, a goal, rather
# than a fact, which Z3 would try to solve as an equation between
# concatenations in every goal after it.
lemma lex_member k x after ys total d : k~String, x~Json, after~Bytes, delimits after, ys~Bytes,
                                        ys == utf8.encode (quote k) ++ (b":" ++ (utf8.encode (render x) ++ after)),
                                        total~Nat, len ys <= total, d~Nat, d + depth x <= MAX_DEPTH
    let ws = utf8.encode (render x) ++ after
    let at = total - len ys
    let c = at + len (utf8.encode (quote k))
    ensures lex ys total d == More (Located at (StringToken k)) (More (Located c NameSeparator) (tokens_of x (c + 1) (lex after total d)))
        and total - len after == c + 1 + width x
    proof
        have quote_first k
        have string_token_render k (b":" ++ ws)
        have lex_step ys (StringToken k) (b":" ++ ws) total d
        have uncons_one b":" ws
        have lex_punct b":" NameSeparator ws total d
        have lex_value x after total d

# ── Strings read back ────────────────────────────────────────────────────────

# The escaped text of characters, one after another: what `quote` writes
# between its quotes (string.concat_map_chars).
fn escaped cs -> s : cs~List Char, s~String
    string.join "" (map escape_char cs)

# A hex digit's character reads back as that digit.
lemma hex_char_round d : d~Nat, d < 16
    let b = char.code (hex_char d)
    ensures b < 128 and hex_digit b and hex_value b == d
    proof
        # Digits, then letters.
        if d < 10
            auto
        else
            auto

# The bytes `hex4_string` writes: one ASCII hex digit per four bits, high first.
lemma hex4_bytes n : n~Nat, n < 0x10000
    let b = utf8.encode (hex4_string n)
    ensures len b == 4
        and b[0] == char.code (hex_char (n / 4096)) and b[1] == char.code (hex_char (n / 256 % 16))
        and b[2] == char.code (hex_char (n / 16 % 16)) and b[3] == char.code (hex_char (n % 16))
    proof
        let d0 = hex_char (n / 4096)
        let d1 = hex_char (n / 256 % 16)
        let d2 = hex_char (n / 16 % 16)
        let d3 = hex_char (n % 16)
        have hex_char_round (n / 4096)
        have hex_char_round (n / 256 % 16)
        have hex_char_round (n / 16 % 16)
        have hex_char_round (n % 16)
        have string.from_chars_cons d0 [d1, d2, d3]
        have string.from_chars_cons d1 [d2, d3]
        have string.from_chars_cons d2 [d3]
        have string.from_chars_cons d3 []
        have string.from_chars_nil

# `hex4` reads back what `hex4_string` writes.
lemma hex4_round n post : n~Nat, n < 0x10000, post~Bytes
    ensures len (utf8.encode (hex4_string n)) == 4 and hex4 (utf8.encode (hex4_string n) ++ post) == Ok (n, post)
    proof
        let b = utf8.encode (hex4_string n)
        have hex4_bytes n
        have hex_at b post 0 (n / 4096)
        have hex_at b post 1 (n / 256 % 16)
        have hex_at b post 2 (n / 16 % 16)
        have hex_at b post 3 (n % 16)
        have skip_append b post
        have skip (b ++ post) 4 == post
        have hex4_value (b ++ post) n

# A hex digit's character in `b` is read as that digit in `b ++ post`.
lemma hex_at b post k d : b~Bytes, post~Bytes, k~Nat, k < len b, d~Nat, d < 16, b[k] == char.code (hex_char d)
    ensures hex_digit (b ++ post)[k] and hex_value (b ++ post)[k] == d
    proof
        have hex_char_round d

# Four bytes that are the hex digits of `n` are read as `n`.
lemma hex4_value xs n : xs~Bytes, len xs >= 4, n~Nat, n < 0x10000,
                        hex_digit xs[0] and hex_value xs[0] == n / 4096, hex_digit xs[1] and hex_value xs[1] == n / 256 % 16,
                        hex_digit xs[2] and hex_value xs[2] == n / 16 % 16, hex_digit xs[3] and hex_value xs[3] == n % 16
    ensures hex4 xs == Ok (n, skip xs 4)
    proof
        have hex_digits n

# A number below 0x10000 is its four hex digits.
lemma hex_digits n : n~Nat, n < 0x10000
    ensures n / 4096 * 4096 + n / 256 % 16 * 256 + n / 16 % 16 * 16 + n % 16 == n
    proof
        auto

# One character, escaped, is read back as itself, whatever follows.
lemma char_step c post acc : c~Char, post~Bytes, acc~List Char
    ensures chars (utf8.encode (escape_char c) ++ post) acc == chars post (c :: acc)
    proof
        match c
            c'"'  -> have escape_step b"\"" c post acc
            c'\\' -> have escape_step b"\\" c post acc
            c'\n' -> have escape_step b"n" c post acc
            c'\r' -> have escape_step b"r" c post acc
            c'\t' -> have escape_step b"t" c post acc
            _ if char.code c < 0x20 ->
                let h = utf8.encode (hex4_string (char.code c)) ++ post
                have hex4_round (char.code c) post
                have unicode_plain h (char.code c) post
                have unicode_escape h == Ok (c, post)
                have utf8.encode (escape_char c) ++ post == b"\\" ++ (b"u" ++ h)
                have chars_unicode h c post acc
            _     ->
                have string.from_char_bytes c
                have utf8.decode_from_char c b"" post
                have skip_append (utf8.encode (escape_char c)) post

# Four hex digits that aren't a surrogate are read as their character.
lemma unicode_plain h n after : h~Bytes, n~Nat, n < 0xD800, after~Bytes, hex4 h == Ok (n, after)
    ensures unicode_escape h == Ok (char.from_scalar n, after)
    proof
        auto

# A `\u` escape is read as its character, whatever follows.
lemma chars_unicode h c after acc : h~Bytes, c~Char, after~Bytes, acc~List Char, unicode_escape h == Ok (c, after)
    ensures chars (b"\\" ++ (b"u" ++ h)) acc == chars after (c :: acc)
    proof
        have uncons_one b"u" h
        have escape (b"u" ++ h) == Ok (c, after)
        have chars_escape (b"u" ++ h) c after acc

# A one-byte escape of `c`, `\` and `e`, is read as `c`, whatever follows.
lemma escape_step e c post acc : e~Bytes, len e == 1, c~Char, post~Bytes, acc~List Char,
                                 utf8.encode (escape_char c) == b"\\" ++ e, escape (e ++ post) == Ok (c, post)
    ensures chars (utf8.encode (escape_char c) ++ post) acc == chars post (c :: acc)
    proof
        have chars_escape (e ++ post) c post acc

# An escape, `\` and `ys`, that `escape` reads as `c` is read as `c`.
lemma chars_escape ys c after acc : ys~Bytes, c~Char, after~Bytes, acc~List Char, escape ys == Ok (c, after)
    ensures chars (b"\\" ++ ys) acc == chars after (c :: acc)
    proof
        have uncons_one b"\\" ys
        # `chars` gives back what its recursive call gives: `Ok` or `Err`.
        match chars after (c :: acc)
            Ok _  -> auto
            Err _ -> auto

# Induction over the characters; the recursive `have` is the induction hypothesis.
lemma chars_render cs acc post : cs~List Char, acc~List Char, post~Bytes
    ensures chars (utf8.encode (escaped cs ++ "\"") ++ post) acc == Ok (string.from_chars (reverse acc ++ cs), post)
    proof
        match cs
            []        -> have list.append_nil (reverse acc)
            c :: rest ->
                have escaped cs == escape_char c ++ escaped rest
                have char_step c (utf8.encode (escaped rest ++ "\"") ++ post) acc
                have chars_render rest (c :: acc) post
                have list.reverse_cons_append acc c rest

# A quoted string is read back as its token, whatever follows it.
lemma string_token_render s post : s~String, post~Bytes
    let xs = utf8.encode (quote s) ++ post
    ensures read_token xs == Ok (StringToken s, post)
    proof
        let body = utf8.encode (escaped (list.from s) ++ "\"") ++ post
        have string.concat_map_chars escape_char s
        have string.from_chars_from s
        have xs == b"\"" ++ body
        have chars_render (list.from s) [] post
        have reverse [] ++ list.from s == list.from s
        have chars body [] == Ok (s, post)
        have read_quoted body s post

# A `"` and a string's characters are read as the string.
lemma read_quoted body s post : body~Bytes, s~String, post~Bytes, chars body [] == Ok (s, post)
    ensures read_token (b"\"" ++ body) == Ok (StringToken s, post)
    proof
        have uncons_one b"\"" body

# ── Objects' text ────────────────────────────────────────────────────────────

# One member as `render` writes it, and its depth as `depth` counts it.
fn member_text kx -> s : kx~(String, Json), s~String
    let (k, x) = kx
    quote k ++ ":" ++ render x

fn member_depth kx -> n : kx~(String, Json), n~Nat
    let (_, x) = kx
    depth x

lemma map_member_text fields : fields~List (String, Json)
    ensures map (\(k, x) -> quote k ++ ":" ++ render x) fields == map member_text fields
    proof
        match fields
            []        -> auto
            _ :: rest -> have map_member_text rest

lemma map_member_depth fields : fields~List (String, Json)
    ensures map (\(_, x) -> depth x) fields == map member_depth fields
    proof
        match fields
            []        -> auto
            _ :: rest -> have map_member_depth rest

# A quoted string starts with its quote.
lemma quote_first s : s~String
    let b = utf8.encode (quote s)
    ensures len b > 0 and b[0] == '"'
    proof
        auto

# ── Tokens read as values ────────────────────────────────────────────────────

# Tokens of a value are more than what follows them.
lemma tokens_size v at tail : v~Json, at~Nat, tail~Tokens
    ensures size (tokens_of v at tail) > size tail
    proof
        match v
            Arr items  -> have items_size items (at + 1) tail
            Obj fields -> have fields_size fields (at + 1) tail
            _          -> auto

lemma items_size items at tail : items~List Json, at~Nat, tail~Tokens
    ensures size (items_of items at tail) > size tail
    proof
        match items
            []        -> auto
            x :: rest ->
                let e = at + width x
                match rest
                    [] -> have tokens_size x at (More (Located e EndArray) tail)
                    _  ->
                        have items_size rest (e + 1) tail
                        have tokens_size x at (More (Located e ValueSeparator) (items_of rest (e + 1) tail))

# A member's tokens, `"k":` and then `inner`, are more than `inner`.
lemma member_size at k c inner : at~Nat, k~String, c~Nat, inner~Tokens
    ensures size inner < size (More (Located at (StringToken k)) (More (Located c NameSeparator) inner))
    proof
        auto

lemma fields_size fields at tail : fields~List (String, Json), at~Nat, tail~Tokens
    ensures size (fields_of fields at tail) > size tail
    proof
        match fields
            []             -> auto
            (k, x) :: rest ->
                let c = at + len (utf8.encode (quote k))
                let e = c + 1 + width x
                have member_size at k c (tokens_of x (c + 1) (fields_after rest e tail))
                match rest
                    [] -> have tokens_size x (c + 1) (More (Located e EndObject) tail)
                    _  ->
                        have fields_size rest (e + 1) tail
                        have tokens_size x (c + 1) (More (Located e ValueSeparator) (fields_of rest (e + 1) tail))

# A value's tokens are read as it, whatever follows them.
lemma build v at tail : v~Json, at~Nat, tail~Tokens
    ensures fix (\zs self -> value self zs zs) (tokens_of v at tail) == Ok (v, tail)
    proof
        let ts = tokens_of v at tail
        match v
            Arr items  ->
                match items
                    []        ->
                        let inner = More (Located (at + 1) EndArray) tail
                        have ts == More (Located at BeginArray) inner
                        have size inner < size ts
                        have array_end (at + 1) tail ts
                        have value_array at inner [] tail
                    x :: rest ->
                        let inner = items_of items (at + 1) tail
                        have ts == More (Located at BeginArray) inner
                        have size inner < size ts
                        have tokens_size v at tail
                        have reverse [] ++ items == items
                        have build_items x rest [] (at + 1) tail ts
                        have array_items x rest (at + 1) tail ts
                        have value_array at inner items tail
            Obj fields ->
                match fields
                    []             ->
                        let inner = More (Located (at + 1) EndObject) tail
                        have ts == More (Located at BeginObject) inner
                        have size inner < size ts
                        have object_end (at + 1) tail ts
                        have value_object at inner [] tail
                    (k, x) :: rest ->
                        let inner = fields_of fields (at + 1) tail
                        have ts == More (Located at BeginObject) inner
                        have size inner < size ts
                        have tokens_size v at tail
                        have reverse [] ++ fields == fields
                        have build_fields k x rest [] (at + 1) tail ts
                        have object_fields k x rest (at + 1) tail ts
                        have value_object at inner fields tail
            _          -> have fix_unfold (\zs self -> value self zs zs) ts

# `]` ends an empty array.
lemma array_end at tail top : at~Nat, tail~Tokens, top~Tokens, size (More (Located at EndArray) tail) < size top
    ensures array (\ys -> fix (\zs self -> value self zs zs) ys) top (More (Located at EndArray) tail) == Ok ([], tail)
    proof
        auto

# `}` ends an empty object.
lemma object_end at tail top : at~Nat, tail~Tokens, top~Tokens, size (More (Located at EndObject) tail) < size top
    ensures object (\ys -> fix (\zs self -> value self zs zs) ys) top (More (Located at EndObject) tail) == Ok ([], tail)
    proof
        auto

# `array` reads the items of a non-empty array with `elements`: they don't
# start with `]`.
lemma array_items x rest at tail top : x~Json, rest~List Json, at~Nat, tail~Tokens, top~Tokens,
                                       size (items_of (x :: rest) at tail) < size top
    ensures array (\ys -> fix (\zs self -> value self zs zs) ys) top (items_of (x :: rest) at tail)
         == elements (\ys -> fix (\zs self -> value self zs zs) ys) top (items_of (x :: rest) at tail) []
    proof
        have items_head x rest at tail

# A non-empty array's items start with a token other than `]`.
lemma items_head x rest at tail : x~Json, rest~List Json, at~Nat, tail~Tokens
    ensures match items_of (x :: rest) at tail
        More (Located _ t) _ -> t != EndArray
        _                    -> False
    proof
        match x
            Arr _ -> auto
            Obj _ -> auto
            _     -> auto

# `object` reads the members of a non-empty object with `members`: they
# don't start with `}`.
lemma object_fields k x rest at tail top : k~String, x~Json, rest~List (String, Json), at~Nat, tail~Tokens, top~Tokens,
                                           size (fields_of ((k, x) :: rest) at tail) < size top
    ensures object (\ys -> fix (\zs self -> value self zs zs) ys) top (fields_of ((k, x) :: rest) at tail)
         == members (\ys -> fix (\zs self -> value self zs zs) ys) top (fields_of ((k, x) :: rest) at tail) []
    proof
        auto

# `[` and an array's items are read as the array.
lemma value_array at inner items after : at~Nat, inner~Tokens, items~List Json, after~Tokens,
                                         array (\ys -> fix (\zs self -> value self zs zs) ys) (More (Located at BeginArray) inner) inner
                                         == Ok (items, after)
    ensures fix (\zs self -> value self zs zs) (More (Located at BeginArray) inner) == Ok (Arr items, after)
    proof
        have fix_unfold (\zs self -> value self zs zs) (More (Located at BeginArray) inner)

# `{` and an object's members are read as the object.
lemma value_object at inner fields after : at~Nat, inner~Tokens, fields~Members, after~Tokens,
                                           object (\ys -> fix (\zs self -> value self zs zs) ys) (More (Located at BeginObject) inner) inner
                                           == Ok (fields, after)
    ensures fix (\zs self -> value self zs zs) (More (Located at BeginObject) inner) == Ok (Obj fields, after)
    proof
        have fix_unfold (\zs self -> value self zs zs) (More (Located at BeginObject) inner)

# An array's items' tokens, as `elements` reads them after those in `acc`.
lemma build_items x rest acc at tail top : x~Json, rest~List Json, acc~List Json, at~Nat, tail~Tokens, top~Tokens,
                                           size (items_of (x :: rest) at tail) < size top
    ensures elements (\ys -> fix (\zs self -> value self zs zs) ys) top (items_of (x :: rest) at tail) acc
         == Ok (reverse acc ++ (x :: rest), tail)
    proof
        let e = at + width x
        have list.reverse_cons_append acc x rest
        match rest
            []          ->
                let xs = tokens_of x at (More (Located e EndArray) tail)
                have build x at (More (Located e EndArray) tail)
                have elements_last xs acc top x e tail
                have list.append_nil (reverse (x :: acc))
            y :: others ->
                let more = items_of rest (e + 1) tail
                let xs = tokens_of x at (More (Located e ValueSeparator) more)
                have build x at (More (Located e ValueSeparator) more)
                have tokens_size x at (More (Located e ValueSeparator) more)
                have elements_next xs acc top x e more
                have build_items y others (x :: acc) (e + 1) tail top

# `elements` reading an item followed by `,`.
lemma elements_next xs acc top x e more : xs~Tokens, acc~List Json, top~Tokens, size xs < size top, x~Json,
                                          e~Nat, more~Tokens,
                                          fix (\zs self -> value self zs zs) xs == Ok (x, More (Located e ValueSeparator) more)
    ensures elements (\ys -> fix (\zs self -> value self zs zs) ys) top xs acc
         == elements (\ys -> fix (\zs self -> value self zs zs) ys) top more (x :: acc)
    proof
        have size more < size top

# `elements` reading an item followed by `]`.
lemma elements_last xs acc top x e tail : xs~Tokens, acc~List Json, top~Tokens, size xs < size top, x~Json,
                                          e~Nat, tail~Tokens,
                                          fix (\zs self -> value self zs zs) xs == Ok (x, More (Located e EndArray) tail)
    ensures elements (\ys -> fix (\zs self -> value self zs zs) ys) top xs acc == Ok (reverse (x :: acc), tail)
    proof
        auto

# An object's members' tokens, as `members` reads them after those in `acc`.
# Every key is new: `unique` holds of all the keys, those read so far and
# those to come.
# The tokens of an object's fields after the first are fewer than all its
# fields'.
lemma fields_rest k x rest at tail : k~String, x~Json, rest~List (String, Json), rest != [], at~Nat, tail~Tokens
    let c = at + len (utf8.encode (quote k))
    let e = c + 1 + width x
    let more = fields_of rest (e + 1) tail
    ensures size more < size (fields_of ((k, x) :: rest) at tail)
    proof
        have tokens_size x (c + 1) (More (Located e ValueSeparator) more)
        have member_size at k c (tokens_of x (c + 1) (More (Located e ValueSeparator) more))

lemma build_fields k x rest acc at tail top : k~String, x~Json, rest~List (String, Json), acc~Members,
                                              unique (keys (reverse acc ++ ((k, x) :: rest))), at~Nat, tail~Tokens,
                                              top~Tokens, size (fields_of ((k, x) :: rest) at tail) < size top
    ensures members (\ys -> fix (\zs self -> value self zs zs) ys) top (fields_of ((k, x) :: rest) at tail) acc
         == Ok (reverse acc ++ ((k, x) :: rest), tail)
    proof
        have list.keys_append (reverse acc) ((k, x) :: rest)
        have list.unique_split (keys (reverse acc)) k (keys rest)
        have list.keys_reverse acc
        have list.contains_reverse (keys acc) k
        have not (contains (keys acc) k)
        have list.reverse_cons_append acc (k, x) rest
        let c = at + len (utf8.encode (quote k))
        let e = c + 1 + width x
        match rest
            []                 ->
                let inner = tokens_of x (c + 1) (More (Located e EndObject) tail)
                have build x (c + 1) (More (Located e EndObject) tail)
                have members_last k inner acc top x e tail at c
                have list.append_nil (reverse ((k, x) :: acc))
            (k2, x2) :: others ->
                let more = fields_of rest (e + 1) tail
                let inner = tokens_of x (c + 1) (More (Located e ValueSeparator) more)
                have build x (c + 1) (More (Located e ValueSeparator) more)
                have tokens_size x (c + 1) (More (Located e ValueSeparator) more)
                have members_next k inner acc top x e more at c
                have fields_rest k x rest at tail
                have build_fields k2 x2 others ((k, x) :: acc) (e + 1) tail top

# `members` reading a new key, `:`, and a value followed by `,`.
lemma members_next k inner acc top x e more at c
    : k~String, inner~Tokens, acc~Members, not (contains (keys acc) k), top~Tokens, x~Json, e~Nat, more~Tokens,
      at~Nat, c~Nat, size (More (Located at (StringToken k)) (More (Located c NameSeparator) inner)) < size top,
      fix (\zs self -> value self zs zs) inner == Ok (x, More (Located e ValueSeparator) more)
    let xs = More (Located at (StringToken k)) (More (Located c NameSeparator) inner)
    ensures members (\ys -> fix (\zs self -> value self zs zs) ys) top xs acc
         == members (\ys -> fix (\zs self -> value self zs zs) ys) top more ((k, x) :: acc)
    proof
        have size inner < size top
        have size more < size top
        have list.unique_cons k (keys acc)
        # `members` gives back what its recursive call gives: `Ok` or `Err`.
        match members (\ys -> fix (\zs self -> value self zs zs) ys) top more ((k, x) :: acc)
            Ok _  -> auto
            Err _ -> auto

# `members` reading a new key, `:`, and a value followed by `}`.
lemma members_last k inner acc top x e tail at c
    : k~String, inner~Tokens, acc~Members, not (contains (keys acc) k), top~Tokens, x~Json, e~Nat, tail~Tokens,
      at~Nat, c~Nat, size (More (Located at (StringToken k)) (More (Located c NameSeparator) inner)) < size top,
      fix (\zs self -> value self zs zs) inner == Ok (x, More (Located e EndObject) tail)
    let xs = More (Located at (StringToken k)) (More (Located c NameSeparator) inner)
    ensures members (\ys -> fix (\zs self -> value self zs zs) ys) top xs acc
         == Ok (reverse ((k, x) :: acc), tail)
    proof
        have size inner < size top
        have list.unique_cons k (keys acc)
        have list.keys_reverse ((k, x) :: acc)
        have list.unique_reverse (keys ((k, x) :: acc))

# ── The round trip ───────────────────────────────────────────────────────────

# The headline theorem. The depth precondition is not decoration: without it the
# statement is false, because parse rejects nesting deeper than MAX_DEPTH.
export lemma roundtrip v : v~Json, depth v <= MAX_DEPTH
    ensures parse (utf8.encode (render v)) == Ok v
    proof
        let src = utf8.encode (render v)
        have lex_value v b"" (len src) 0
        have tokenize src == tokens_of v 0 End
        have build v 0 End
        have Parsable.parse (tokenize src) Json JsonToken == Ok (v, End)
        have parse_tokens src v

# Bytes whose tokens are read as a value, with none left, are parsed as it.
lemma parse_tokens src v : src~Bytes, v~Json, Parsable.parse (tokenize src) Json JsonToken == Ok (v, End)
    ensures parse src == Ok v
    proof
        auto

# ── Compile-time checks ──────────────────────────────────────────────────────
# Lemmas with no parameters, run by the compiler; a false one is a compile
# error.

lemma parse_reads_array
    ensures parse b"[1, true, \"a\\u00e9\"]"
          == Ok (Arr [Num (decimal.of_int 1), Bool True, Str "aé"])
lemma parse_rejects_duplicate_key
    ensures parse b"{\"a\":1,\"a\":2}" == Err (Error 7 (DuplicateKey "a"))
lemma parse_rejects_trailing_comma
    ensures parse b"[1,]" == Err (Error 3 (UnexpectedByte ']'))
lemma parse_rejects_lone_surrogate
    ensures parse b"\"\\ud800\"" == Err (Error 7 BadEscape)
