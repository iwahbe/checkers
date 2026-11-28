# Incremental HTTP/2 frame boundaries. Offsets count bytes from the start
# of the connection's frame stream (after the connection preface).
module std.http.h2.reader

import std.http.h2.frame (Header, Frame, ReceiveLimit, End, Sequence, Clean, SizeError, ShortHeader, ShortPayload, NeedHeader, NeedPayload)
import std.bytes
import std.list

type Fragment = b~Bytes, len b > 0

# Logical contents of nonempty fragments, newest first.
fn contents rev -> b : rev~List Fragment, b~Bytes
    match rev
        []        -> b""
        x :: rest -> contents rest ++ x

# Seal small fragments into blocks so one-byte network reads cannot leave
# one allocation per byte across a full 24-bit payload.
record Buffer
    blocks~List Fragment, 4096 * list.length blocks <= len (contents blocks)
    small~List Fragment
    staged~Nat, staged == len (contents small), list.length small <= staged, staged < 4096

fn buffered buf -> b : buf~Buffer, b~Bytes
    contents buf.blocks ++ contents buf.small

export enum Phase limit : limit~ghost ReceiveLimit
    Prefix data             : data~Bytes, len data < 9
    Payload raw h buf count : raw~Bytes, len raw == 9, h~Header, h == frame.header raw 0, h.length <= limit,
                              buf~Buffer, count~Nat, count == len (buffered buf), count < h.length
    Failed h                : h~Header, h.length > limit

export record Reader
    limit~ReceiveLimit
    at~Nat
    phase~Phase limit

export record Batch
    frames~List Frame
    reader~Reader

export fn initial limit -> s : limit~ReceiveLimit, s~Reader, s.limit == limit, s.at == 0, s.phase == Prefix b""
    Reader limit 0 (Prefix b"")

# At EOF the saved cursor points to the first byte of the unfinished frame.
export transparent fn eof s -> e : s~Reader, e~End
    match s.phase
        Prefix b            -> if len b == 0 then Clean else ShortHeader s.at (9 - len b)
        Payload _ h _ count -> ShortPayload s.at h (h.length - count)
        Failed h            -> SizeError s.at h

fn pending limit p -> b : limit~ReceiveLimit, p~Phase limit, b~Bytes
    match p
        Prefix data         -> data
        Payload raw _ buf _ -> raw ++ buffered buf
        Failed _            -> b""

# A completed frame supplies its actual wire header to the proof, including
# the reserved bit. The next offset is relative to the current chunk.
enum Step limit : limit~ghost ReceiveLimit
    Stop p          : p~Phase limit
    Emit raw f next : raw~ghost Bytes, len raw == 9, f~Frame, f.header == frame.header raw 0, f.header.length <= limit, next~Nat

fn stopped limit input p -> ok : limit~ReceiveLimit, input~Bytes, p~Phase limit, ok~Bool
    match p
        Failed h -> len input >= 9 and frame.header input 0 == h
        _        -> pending limit p == input

fn step_ok limit input chunk i r -> ok : limit~ReceiveLimit, input~Bytes, chunk~Bytes, i~Nat, r~Step limit, ok~Bool
    match r
        Stop p          -> stopped limit input p
        Emit raw f next -> i < next and next <= len chunk and input == raw ++ f.payload ++ bytes.slice chunk next (len chunk)

# Copy the unfinished fragment so a short tail cannot retain its entire
# network buffer.
fn owned b -> copy : b~Bytes, copy~Bytes, copy == b
    have bytes.concat_nil
    have bytes.concat_cons b []
    bytes.concat [b]

# Put a reversed group in wire order without copying the bytes.
fn ordered rev tail -> parts : rev~List Fragment, tail~List Bytes, parts~List Bytes,
                               bytes.concat parts == contents rev ++ bytes.concat tail
    match rev
        []        -> tail
        x :: rest ->
            have bytes.concat_cons x tail
            ordered rest (x :: tail)

fn store buf part -> next : buf~Buffer, part~Fragment, next~Buffer, buffered next == buffered buf ++ part
    let size = buf.staged + len part
    if size < 4096
        Buffer buf.blocks (owned part :: buf.small) size
    else
        have bytes.concat_nil
        have bytes.concat_cons part []
        let block = bytes.concat (ordered buf.small [part])
        Buffer (block :: buf.blocks) [] 0

fn payload limit raw h buf count chunk i -> r : limit~ReceiveLimit, raw~Bytes, len raw == 9, h~Header, h == frame.header raw 0,
                                                h.length <= limit, buf~Buffer, count~Nat, count == len (buffered buf), count < h.length,
                                                chunk~Bytes, i~Nat, i <= len chunk, r~Step limit,
                                                step_ok limit (raw ++ buffered buf ++ bytes.slice chunk i (len chunk)) chunk i r
    let available = len chunk - i
    let need = h.length - count
    if available < need
        let part = bytes.slice chunk i (len chunk)
        let pieces = if available == 0 then buf else store buf part
        Stop (Payload raw h pieces (count + available))
    else
        let next = i + need
        let last = bytes.slice chunk i next
        have bytes.slice_join chunk i next (len chunk)
        have bytes.concat_nil
        have bytes.concat_cons last []
        let data = if count == 0 then last else bytes.concat (ordered buf.blocks (ordered buf.small [last]))
        Emit raw (Frame h data) next

lemma earlier limit input chunk i pos step : limit~ReceiveLimit, input~Bytes, chunk~Bytes, i~Nat, pos~Nat, i <= pos,
                                             step~Step limit, step_ok limit input chunk pos step
    ensures step_ok limit input chunk i step
    proof
        match step
            Stop _     -> auto
            Emit _ _ _ -> auto

fn take_header limit buf chunk i -> r : limit~ReceiveLimit, buf~Bytes, len buf < 9, chunk~Bytes, i~Nat, i <= len chunk, r~Step limit,
                                        step_ok limit (buf ++ bytes.slice chunk i (len chunk)) chunk i r
    let need = 9 - len buf
    if len chunk - i < need
        Stop (Prefix (owned (buf ++ bytes.slice chunk i (len chunk))))
    else
        let pos = i + need
        let raw = owned (buf ++ bytes.slice chunk i pos)
        let h = frame.header raw 0
        have bytes.slice_join chunk i pos (len chunk)
        if h.length > limit
            Stop (Failed h)
        else if h.length == 0
            Emit raw (Frame h b"") pos
        else
            let step = payload limit raw h (Buffer [] [] 0) 0 chunk pos
            have earlier limit (raw ++ bytes.slice chunk pos (len chunk)) chunk i pos step
            step

fn live s -> ok : s~Reader, ok~Bool
    match s.phase
        Failed _ -> False
        _        -> True

fn take s chunk i -> r : s~Reader, chunk~Bytes, i~Nat, i <= len chunk, r~Step s.limit,
                         live s implies step_ok s.limit (pending s.limit s.phase ++ bytes.slice chunk i (len chunk)) chunk i r
    match s.phase
        Prefix b                -> take_header s.limit b chunk i
        Payload raw h buf count -> payload s.limit raw h buf count chunk i
        Failed h                -> Stop (Failed h)

# Poll one frame at a time when processing it can change connection
# settings. Yield leaves the rest of this chunk at cursor; Paused means
# that the chunk is exhausted or the reader has failed.
export enum Event s chunk i : s~ghost Reader, chunk~ghost Bytes, i~ghost Nat
    Paused state         : state~Reader, state.limit == s.limit, state.at == s.at
    Yield f cursor state : f~Frame, f.header.length <= s.limit, cursor~Nat, i < cursor, cursor <= len chunk,
                           state~Reader, state.limit == s.limit, state.at == s.at + 9 + f.header.length, state.phase == Prefix b""

export fn next s chunk i -> e : s~Reader, chunk~Bytes, i~Nat, i <= len chunk, e~Event s chunk i
    if i == len chunk or not (live s)
        Paused s
    else
        match take s chunk i
            Stop p       -> Paused (Reader s.limit s.at p)
            Emit _ f pos -> Yield f pos (Reader s.limit (s.at + 9 + f.header.length) (Prefix b""))

# A negotiated limit takes effect between frames. The offset continues
# across the change. Yield supplies the boundary precondition to callers.
export fn with_limit s limit -> out : s~Reader, s.phase == Prefix b"", limit~ReceiveLimit, out~Reader,
                                      out.limit == limit, out.at == s.at, out.phase == Prefix b""
    Reader limit s.at (Prefix b"")

fn drive s chunk i rev -> out : s~Reader, chunk~Bytes, i~Nat, i <= len chunk, rev~List Frame, out~Batch, out.reader.limit == s.limit
    decreasing len chunk - i
    match next s chunk i
        Paused state      -> Batch (list.reverse rev) state
        Yield f pos state -> drive state chunk pos (f :: rev)

# Return only frames completed by this chunk. A size error is sticky, and
# the caller receives the frames that preceded it in the same batch.
export fn feed s chunk -> b : s~Reader, chunk~Bytes, b~Batch, b.reader.limit == s.limit
    drive s chunk 0 []

# Meaning of the pending reader for any future byte string. Distinct
# fragment lists may represent exactly the same pending frame.
export transparent fn resume s future -> result : s~Reader, future~Bytes, result~Sequence
    match s.phase
        Failed h -> Sequence [] (SizeError s.at h)
        _        -> frame.model s.at (pending s.limit s.phase ++ future) s.limit

lemma stop_preserves s input p future : s~Reader, input~Bytes, p~Phase s.limit, stopped s.limit input p, future~Bytes
    ensures resume (Reader s.limit s.at p) future == frame.model s.at (input ++ future) s.limit
    proof
        match p
            Failed h        -> have frame.model_size_error s.at input future s.limit
            Prefix _        -> auto
            Payload _ _ _ _ -> auto

lemma emitted_model s rest future raw f tail : s~Reader, live s, rest~Bytes, future~Bytes, raw~Bytes, len raw == 9,
                                               f~Frame, f.header == frame.header raw 0, f.header.length <= s.limit, tail~Bytes,
                                               pending s.limit s.phase ++ rest ++ future == raw ++ f.payload ++ tail
    ensures resume s (rest ++ future) == frame.prepend [f] (frame.model (s.at + 9 + f.header.length) tail s.limit)
    proof
        have frame.model_frame s.at raw f tail s.limit
        have frame.model s.at (raw ++ f.payload ++ tail) s.limit == frame.prepend [f] (frame.model (s.at + 9 + f.header.length) tail s.limit)
        have resume s (rest ++ future) == frame.model s.at (raw ++ f.payload ++ tail) s.limit

export transparent fn continued s chunk i e future -> seq : s~ghost Reader, chunk~Bytes, i~ghost Nat, e~Event s chunk i, future~Bytes, seq~Sequence
    match e
        Paused state      -> resume state future
        Yield f pos state -> frame.prepend [f] (resume state (bytes.slice chunk pos (len chunk) ++ future))

export lemma next_preserves s chunk i future : s~Reader, chunk~Bytes, i~Nat, i <= len chunk, future~Bytes
    let rest = bytes.slice chunk i (len chunk)
    ensures continued s chunk i (next s chunk i) future == resume s (rest ++ future)
    proof
        if i == len chunk
            auto
        else if not (live s)
            match s.phase
                Failed _ -> auto
                _        -> auto
        else
            let input = pending s.limit s.phase ++ rest
            have resume s (rest ++ future) == frame.model s.at (input ++ future) s.limit
            match take s chunk i
                Stop p         -> have stop_preserves s input p future
                Emit raw f pos ->
                    let tail = bytes.slice chunk pos (len chunk) ++ future
                    have step_ok s.limit input chunk i (Emit raw f pos)
                    have input ++ future == raw ++ f.payload ++ tail
                    have emitted_model s rest future raw f tail

lemma drive_preserves s chunk i rev future : s~Reader, chunk~Bytes, i~Nat, i <= len chunk, rev~List Frame, future~Bytes
    let out = drive s chunk i rev
    let rest = bytes.slice chunk i (len chunk)
    ensures frame.prepend out.frames (resume out.reader future) == frame.prepend (list.reverse rev) (resume s (rest ++ future))
    proof
        decreasing len chunk - i
        have next_preserves s chunk i future
        match next s chunk i
            Paused state      -> auto
            Yield f pos state ->
                let tail = bytes.slice chunk pos (len chunk) ++ future
                have drive_preserves state chunk pos (f :: rev) future
                have list.reverse_cons_append rev f (resume state tail).frames

export lemma feed_preserves s chunk future : s~Reader, chunk~Bytes, future~Bytes
    let out = feed s chunk
    ensures frame.prepend out.frames (resume out.reader future) == resume s (chunk ++ future)
    proof
        have bytes.slice_append b"" chunk b""
        have drive_preserves s chunk 0 [] future

export lemma at_eof s : s~Reader
    ensures resume s b"" == Sequence [] (eof s)
    proof
        match s.phase
            Failed _                -> auto
            Prefix b                ->
                match frame.read b 0 s.limit
                    NeedHeader _ -> auto
                    _            -> auto
            Payload raw h buf count ->
                let src = raw ++ buffered buf
                have frame.header src 0 == h
                match frame.read src 0 s.limit
                    NeedPayload _ _ -> auto
                    _               -> auto

# One chunk or two, the batch contains exactly the same frames, and the
# two remaining readers agree on every continuation, including EOF.
export lemma chunk_independence s a b future : s~Reader, a~Bytes, b~Bytes, future~Bytes
    let x = feed s a
    let y = feed x.reader b
    let z = feed s (a ++ b)
    ensures x.frames ++ y.frames == z.frames and resume y.reader future == resume z.reader future
    proof
        have feed_preserves s a (b ++ future)
        have feed_preserves x.reader b future
        have feed_preserves s (a ++ b) future
        have feed_preserves s a b
        have feed_preserves x.reader b b""
        have feed_preserves s (a ++ b) b""
        have at_eof y.reader
        have at_eof z.reader
        have list.append_nil y.frames
        have list.append_nil z.frames
        have list.append_assoc x.frames y.frames (resume y.reader future).frames
        have cancel z.frames (resume y.reader future).frames (resume z.reader future).frames

lemma cancel pre a b : pre~List Frame, a~List Frame, b~List Frame
    ensures (pre ++ a == pre ++ b) == (a == b)
    proof
        match pre
            []        -> auto
            _ :: rest -> have cancel rest a b

export lemma whole_buffer chunk limit : chunk~Bytes, limit~ReceiveLimit
    let b = feed (initial limit) chunk
    ensures Sequence b.frames (eof b.reader) == frame.read_all chunk limit
    proof
        have feed_preserves (initial limit) chunk b""
        have at_eof b.reader
        have list.append_nil b.frames
        have frame.model_agreement chunk limit
