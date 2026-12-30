//! Arrays (#624, SPEC §14): `Array a`, its elements stored by layout.
//!
//! An array of `U8` is a bytes object (`K_BYTES`), so `Bytes` is unchanged.
//! Any other array is a `K_ARRAY` object: its layout in the header's tag,
//! its length in the first word, then `0` and its elements, one word each
//! for `WORDS`, packed otherwise. A slice (#169) has, after its length, a
//! pointer to its first element and the array whose elements they are,
//! which it holds a reference to: slicing takes constant time. Reading goes by the header; code that creates
//! an array is given the layout of its element type (a type argument's
//! word, `layout_word`). An array (not a slice) may have room for more
//! elements than it has: the header's field count is then its elements'
//! memory in words (`room`), which `++` appending in place fills, and
//! grows by doubling, so a string built a piece at a time is copied a
//! number of times logarithmic in its length.

use crate::num::Num;
use crate::obj::*;
use crate::prog::*;
use crate::word::*;

pub const K_ARRAY: u64 = 9;

/// How an array's elements are stored. The compiler passes one as a type
/// argument's word (`2n + 1`, an integer), so the numbers are fixed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Layout {
    Words = 0,
    U8 = 1,
    I8 = 2,
    Bool = 3,
    U16 = 4,
    U32 = 5,
    I32 = 6,
    U64 = 7,
    I64 = 8,
}

use Layout::*;

impl Layout {
    pub fn of_code(c: u64) -> Layout {
        match c {
            1 => U8,
            2 => I8,
            3 => Bool,
            4 => U16,
            5 => U32,
            6 => I32,
            7 => U64,
            8 => I64,
            _ => Words,
        }
    }

    /// The layout a type argument's word names: its layout or its type's
    /// descriptor (`desc`, #170); an erased argument (`0`, or anything else
    /// that is neither) is `Words`.
    pub fn of_word(w: W) -> Layout {
        crate::desc::Ty::of_word(w).layout()
    }

    pub fn width(self) -> usize {
        match self {
            U8 | I8 | Bool => 1,
            U16 => 2,
            U32 | I32 => 4,
            U64 | I64 | Words => 8,
        }
    }

    /// The numbers it holds, for a numeric layout.
    fn range(self) -> Option<(i128, i128)> {
        Some(match self {
            U8 => (0, 255),
            I8 => (-128, 127),
            U16 => (0, 65535),
            U32 => (0, u32::MAX as i128),
            I32 => (i32::MIN as i128, i32::MAX as i128),
            U64 => (0, u64::MAX as i128),
            I64 => (i64::MIN as i128, i64::MAX as i128),
            Words | Bool => return None,
        })
    }

    /// The narrowest layout holding the elements of both (for `++`, and a
    /// `set` whose element doesn't fit).
    pub fn join(self, o: Layout) -> Layout {
        if self == o {
            return self;
        }
        let (Some((a0, a1)), Some((b0, b1))) = (self.range(), o.range()) else { return Words };
        let (lo, hi) = (a0.min(b0), a1.max(b1));
        for l in [U8, I8, U16, U32, I32, U64, I64] {
            let (x, y) = l.range().unwrap();
            if x <= lo && hi <= y {
                return l;
            }
        }
        Words
    }

    /// Can this layout hold `w`?
    pub fn holds(self, w: W) -> bool {
        match self {
            Words => true,
            Bool => w == bool_w(true) || w == bool_w(false),
            _ => {
                let (lo, hi) = self.range().unwrap();
                match num_of_opt(w) {
                    Some(Num::S(n)) => lo <= n && n <= hi,
                    _ => false,
                }
            }
        }
    }
}

fn num_of_opt(w: W) -> Option<Num> {
    is_num(w).then(|| num_of(w))
}

pub fn is_array(w: W) -> bool {
    is_kind(w, K_ARRAY) || is_kind(w, K_BYTES)
}

/// How `a` (an array) stores its elements.
pub fn layout(a: W) -> Layout {
    if is_kind(a, K_BYTES) {
        U8
    } else {
        Layout::of_code(tag(a) as u64)
    }
}

pub fn len(a: W) -> usize {
    slot(a, 0) as usize
}

/// Whether `a` (an array, or bytes) is a slice of another array.
pub fn is_slice(a: W) -> bool {
    slot(a, 1) != 0
}

/// Where `a`'s elements are: after its header, or another array's.
pub fn data(a: W) -> *mut u8 {
    match slot(a, 1) {
        0 => (a as usize + HDR + 16) as *mut u8,
        p => p as *mut u8,
    }
}

/// The size of an array or bytes object, for freeing.
pub fn size(a: W) -> usize {
    if is_slice(a) {
        HDR + 24
    } else {
        HDR + 16 + room(a)
    }
}

/// The bytes an array (not a slice) has for its elements: its room if
/// the header records one, else what its length needs.
#[inline]
pub fn room(a: W) -> usize {
    match nfields(a) {
        0 => (len(a) * layout(a).width()).next_multiple_of(8),
        words => 8 * words,
    }
}

/// The most room the header records, in words; an array with more has
/// exactly what its length needs.
const MAX_ROOM: usize = 0xff_ffff;

/// `a`'s header with room for `bytes` (a multiple of 8).
fn set_room(a: W, bytes: usize) {
    let words = if bytes / 8 <= MAX_ROOM { bytes / 8 } else { 0 };
    let h = unsafe { &mut *(a as *mut Hdr) };
    h.info = (h.info & !(0xff_ffff << 8)) | ((words as u64) << 8);
}

/// The references an array or bytes object holds, for freeing: a slice's
/// array, or the elements of an array of words.
pub fn held(a: W) -> impl Iterator<Item = W> {
    let (owner, n) = match (is_slice(a), layout(a)) {
        (true, _) => (Some(slot(a, 2)), 0),
        (false, Words) => (None, len(a)),
        (false, _) => (None, 0),
    };
    owner.into_iter().chain((0..n).map(move |i| slot(a, i + 2)))
}

/// A new array of `n` elements laid out as `l`, its elements unset. A size
/// no machine word holds is one no machine has: out of memory (#667).
fn alloc_array(l: Layout, n: usize) -> W {
    let bytes = n.checked_mul(l.width()).and_then(|b| b.checked_next_multiple_of(8)).and_then(|b| b.checked_add(HDR + 16));
    let Some(size) = bytes else { crate::fatal("out of memory") };
    let w = if l == U8 { alloc_obj(info(K_BYTES, 0, 0), size) } else { alloc_obj(info(K_ARRAY, 0, l as u64), size) };
    set_slot(w, 0, n as u64);
    set_slot(w, 1, 0);
    w
}

/// Element `i` (in bounds), a new reference.
pub fn get(a: W, i: usize) -> W {
    let l = layout(a);
    let p = data(a);
    unsafe {
        match l {
            Words => dup(*(p as *const W).add(i)),
            U8 => mk_int(*p.add(i) as i64),
            I8 => mk_int(*(p as *const i8).add(i) as i64),
            Bool => bool_w(*p.add(i) != 0),
            U16 => mk_int((p as *const u16).add(i).read_unaligned() as i64),
            U32 => mk_int((p as *const u32).add(i).read_unaligned() as i64),
            I32 => mk_int((p as *const i32).add(i).read_unaligned() as i64),
            U64 => of_num(Num::S((p as *const u64).add(i).read_unaligned() as i128)),
            I64 => of_num(Num::S((p as *const i64).add(i).read_unaligned() as i128)),
        }
    }
}

/// Store `w` (owned; held by `l`) as element `i` of a new array.
fn put(a: W, l: Layout, i: usize, w: W) {
    let p = data(a);
    let n = || match num_of(w) {
        Num::S(n) => n,
        Num::B(_) => 0,
    };
    unsafe {
        match l {
            Words => *(p as *mut W).add(i) = w,
            U8 => *p.add(i) = n() as u8,
            I8 => *(p as *mut i8).add(i) = n() as i8,
            Bool => *p.add(i) = (w == bool_w(true)) as u8,
            U16 => (p as *mut u16).add(i).write_unaligned(n() as u16),
            U32 => (p as *mut u32).add(i).write_unaligned(n() as u32),
            I32 => (p as *mut i32).add(i).write_unaligned(n() as i32),
            U64 => (p as *mut u64).add(i).write_unaligned(n() as u64),
            I64 => (p as *mut i64).add(i).write_unaligned(n() as i64),
        }
    }
    if l != Words {
        drop_w(w);
    }
}

/// A new array laid out as `l` (or the narrowest layout holding every
/// element, if `l` can't) of `items` (owned).
pub fn from_items(l: Layout, items: Vec<W>) -> W {
    let l = if items.iter().all(|w| l.holds(*w)) { l } else { Words };
    let a = alloc_array(l, items.len());
    for (i, w) in items.into_iter().enumerate() {
        put(a, l, i, w);
    }
    a
}

/// A new array laid out as `l` (or as `from_items` lays one out) of `items`
/// (borrowed): one allocation.
pub fn of(l: Layout, items: &[W]) -> W {
    let l = if items.iter().all(|w| l.holds(*w)) { l } else { Words };
    let a = alloc_array(l, items.len());
    for (i, w) in items.iter().enumerate() {
        put(a, l, i, dup(*w));
    }
    a
}

/// `[x, y, z]`, an array: `p` its elements' layout (a type argument's word)
/// and its `n - 1` elements (all borrowed).
///
/// # Safety
/// `p` points to `n` words, the first a layout's.
#[no_mangle]
pub unsafe extern "C" fn ck_array_of(p: *const W, n: u64) -> W {
    let a = unsafe { std::slice::from_raw_parts(p, n as usize) };
    of(Layout::of_word(a[0]), &a[1..])
}

/// A new array of `n` copies of `x` (borrowed), laid out as `l` (or with
/// one word per element, if `l` can't hold `x`): one allocation, `x`
/// decoded once and the elements filled as a block (#729). For `Words`,
/// `x`'s reference count is raised by `n` at once.
pub fn repeat(l: Layout, n: usize, x: W) -> W {
    let l = if l.holds(x) { l } else { Words };
    let a = alloc_array(l, n);
    if n == 0 {
        return a;
    }
    let v = match l {
        Words => 0,
        Bool => (x == bool_w(true)) as i128,
        _ => match num_of(x) {
            Num::S(v) => v,
            Num::B(_) => unreachable!("a packed layout holds only fixed-width numbers"),
        },
    };
    // A new array's elements start a word after its length: aligned for
    // every width.
    let p = data(a);
    unsafe {
        match l {
            Words => {
                if is_ptr(x) && crate::word::counted(x) {
                    crate::word::ck_rc_atomic_counted();
                    hdr(x).rc.fetch_add(n as i64, std::sync::atomic::Ordering::Relaxed);
                }
                std::slice::from_raw_parts_mut(p as *mut W, n).fill(x);
            }
            U8 | I8 | Bool => std::ptr::write_bytes(p, v as u8, n),
            U16 => std::slice::from_raw_parts_mut(p as *mut u16, n).fill(v as u16),
            U32 | I32 => std::slice::from_raw_parts_mut(p as *mut u32, n).fill(v as u32),
            U64 | I64 => std::slice::from_raw_parts_mut(p as *mut u64, n).fill(v as u64),
        }
    }
    a
}

/// A new array of `n` elements laid out as `l`, element `i` being
/// `next(i)` (owned), written in place as it comes: one allocation. If an
/// element doesn't fit `l` (a program that type checks never does that),
/// the array is rebuilt with one word per element.
pub fn build(l: Layout, n: usize, mut next: impl FnMut(usize) -> W) -> W {
    let a = alloc_array(l, n);
    for i in 0..n {
        let w = next(i);
        if !l.holds(w) {
            let mut v: Vec<W> = (0..i).map(|k| get(a, k)).collect();
            v.push(w);
            v.extend((i + 1..n).map(&mut next));
            // `a` is packed (every word fits `Words`), so it holds no
            // references: freeing it releases nothing.
            drop_w(a);
            return from_items(Words, v);
        }
        put(a, l, i, w);
    }
    a
}

/// The elements of `a` (borrowed), as new references.
pub fn items(a: W) -> Vec<W> {
    (0..len(a)).map(|i| get(a, i)).collect()
}

/// Elements `i..j` of `a` (borrowed), in `a`'s layout: a slice sharing
/// its storage, in constant time (#169). A slice of a slice is one of the
/// same array; an empty one shares nothing.
pub fn slice(a: W, i: usize, j: usize) -> W {
    let l = layout(a);
    if i == j {
        return alloc_array(l, 0);
    }
    if i == 0 && j == len(a) {
        return dup(a);
    }
    let owner = if is_slice(a) { slot(a, 2) } else { a };
    let r = if l == U8 { alloc_obj(info(K_BYTES, 0, 0), HDR + 24) } else { alloc_obj(info(K_ARRAY, 0, l as u64), HDR + 24) };
    set_slot(r, 0, (j - i) as u64);
    set_slot(r, 1, unsafe { data(a).add(i * l.width()) } as W);
    set_slot(r, 2, dup(owner));
    r
}

/// Elements `i..` of `a` (`i < len a`), as `slice`, but a slice no one
/// else refers to is moved forward in place instead of copied: the caller
/// must then own `a` (`Seq`'s `uncons` calls the builtins using this
/// through their wrappers, which do, as `set`'s).
pub fn advance(a: W, i: usize) -> W {
    let n = len(a);
    if unique(a) && is_slice(a) && i < n {
        set_slot(a, 0, (n - i) as u64);
        set_slot(a, 1, unsafe { data(a).add(i * layout(a).width()) } as W);
        return dup(a);
    }
    slice(a, i, n)
}

/// `a ++ b` (both borrowed): the narrowest layout holding both, or the
/// other side itself if one is empty.
pub fn concat(a: W, b: W) -> W {
    // Arrays don't change once others can see them: an empty side gives
    // the other.
    if len(b) == 0 {
        return dup(a);
    }
    if len(a) == 0 {
        return dup(b);
    }
    let (la, lb) = (layout(a), layout(b));
    if la == lb && la != Words {
        let w = la.width();
        let (n, m) = (len(a), len(b));
        let r = alloc_array(la, n + m);
        unsafe {
            std::ptr::copy_nonoverlapping(data(a), data(r), n * w);
            std::ptr::copy_nonoverlapping(data(b), data(r).add(n * w), m * w);
        }
        return r;
    }
    let mut v = items(a);
    v.extend(items(b));
    from_items(la.join(lb), v)
}

/// The room, in bytes, for elements needing `need` (a multiple of 8) after
/// an array with room `have`: as it is if they fit, else doubled, so
/// appending a piece at a time copies the elements a logarithmic number of
/// times; past what the header records, just what is needed.
fn grown(need: usize, have: usize) -> usize {
    if need <= have { have } else { doubled(need, have) }
}

/// `need` bytes or twice `have`, whichever is more, as long as the header
/// can record it.
fn doubled(need: usize, have: usize) -> usize {
    let grown = need.max(have.saturating_mul(2));
    if grown / 8 <= MAX_ROOM { grown } else { need }
}

/// `a` (an array no one else refers to, not a slice) with room for at
/// least `need` bytes of elements (a multiple of 8): as it is if they fit,
/// else grown in place (`realloc`), its room doubled.
fn reserve(a: W, need: usize) -> W {
    let have = room(a);
    if need <= have {
        return a;
    }
    let new = grown(need, have);
    let Some(size) = new.checked_add(HDR + 16) else { crate::fatal("out of memory") };
    let a = crate::word::regrow(a, HDR + 16 + have, size);
    set_room(a, new);
    a
}

/// The bytes `n` elements of `l` take, rounded up to a word.
fn bytes_for(l: Layout, n: usize) -> usize {
    let Some(b) = n.checked_mul(l.width()).and_then(|b| b.checked_next_multiple_of(8)) else { crate::fatal("out of memory") };
    b
}

// `f xs ++ s` on strings, bytes and arrays made tail recursion (`f.acc`,
// SPEC §14): the accumulator holds what goes after the call's result, the
// pieces put in front of it one at a time. Putting each in front of the
// value so far would copy that value at each step, so the accumulator is
// that value *reversed*, an array no other code sees: each piece is written
// reversed after it, in place, its room doubling as it grows, and at the end
// the base case's value too, and the whole reversed once, in place. Each
// element is copied once in and moved once by the reversal.

/// The reversed accumulator `acc` (owned) with the piece `s` (borrowed) put
/// in front of what it holds: `s`'s elements written after `acc`'s, last
/// first. In place where `acc` is no one else's and has `s`'s layout.
#[inline]
pub fn push_reversed(acc: W, s: W) -> W {
    let m = len(s);
    if m == 0 {
        return acc;
    }
    // Bytes and strings, the common case, without looking at layouts.
    if is_kind(acc, K_BYTES) && is_kind(s, K_BYTES) && !is_slice(acc) && unique(acc) {
        let n = len(acc);
        let Some(need) = (n + m).checked_next_multiple_of(8) else { crate::fatal("out of memory") };
        let acc = if need > room(acc) { reserve(acc, need) } else { acc };
        unsafe {
            if m == 1 {
                *data(acc).add(n) = *data(s);
            } else {
                reverse_into::<u8>(data(s), data(acc).add(n), m);
            }
        }
        set_slot(acc, 0, (n + m) as u64);
        return acc;
    }
    let l = layout(acc);
    if l != layout(s) || is_slice(acc) || !unique(acc) {
        return push_reversed_new(acc, s);
    }
    let (n, w) = (len(acc), l.width());
    let acc = reserve(acc, bytes_for(l, n + m));
    unsafe {
        let (src, dst) = (data(s), data(acc).add(n * w));
        match l {
            Words => {
                let (src, dst) = (src as *const W, dst as *mut W);
                for i in 0..m {
                    *dst.add(i) = dup(*src.add(m - 1 - i));
                }
            }
            // By width, so each element is one load and one store
            // (`write_unaligned`: a slice's elements needn't be aligned).
            _ => match w {
                1 => reverse_into::<u8>(src, dst, m),
                2 => reverse_into::<u16>(src, dst, m),
                4 => reverse_into::<u32>(src, dst, m),
                _ => reverse_into::<u64>(src, dst, m),
            },
        }
    }
    set_slot(acc, 0, (n + m) as u64);
    acc
}

/// The `m` elements of type `T` at `src` written at `dst`, last first.
#[inline(always)]
unsafe fn reverse_into<T: Copy>(src: *const u8, dst: *mut u8, m: usize) {
    let (src, dst) = (src as *const T, dst as *mut T);
    for i in 0..m {
        unsafe { dst.add(i).write_unaligned(src.add(m - 1 - i).read_unaligned()) };
    }
}

/// `push_reversed` into a new accumulator: `s`'s elements are of another
/// layout (or `acc` is someone else's too, which only code other than
/// `f.acc`'s could make).
#[cold]
fn push_reversed_new(acc: W, s: W) -> W {
    let l = layout(acc).join(layout(s));
    let mut v = items(acc);
    v.extend(items(s).into_iter().rev());
    drop_w(acc);
    from_items(l, v)
}

/// A new reversed accumulator holding the piece `s` (borrowed, not
/// empty), with room for as much again.
pub fn start_reversed(s: W) -> W {
    if is_kind(s, K_BYTES) {
        // Bytes and strings, without looking at layouts.
        let m = len(s);
        let need = bytes_for(U8, m);
        let room = doubled(need, need);
        let r = alloc_obj(info(K_BYTES, 0, 0), HDR + 16 + room);
        set_slot(r, 0, m as u64);
        set_slot(r, 1, 0);
        set_room(r, room);
        unsafe { reverse_into::<u8>(data(s), data(r), m) };
        return r;
    }
    let l = layout(s);
    let need = bytes_for(l, len(s));
    let room = doubled(need, need);
    let r = alloc_obj(if l == U8 { info(K_BYTES, 0, 0) } else { info(K_ARRAY, 0, l as u64) }, HDR + 16 + room);
    set_slot(r, 0, 0);
    set_slot(r, 1, 0);
    set_room(r, room);
    push_reversed(r, s)
}

/// The value the reversed accumulator `acc` (owned) holds, after `base`
/// (borrowed): `base` written reversed after it, then all of it reversed in
/// place.
pub fn finish_reversed(acc: W, base: W) -> W {
    let r = push_reversed(acc, base);
    let n = len(r);
    let p = data(r);
    unsafe {
        match if is_kind(r, K_BYTES) { 1 } else { layout(r).width() } {
            1 => std::slice::from_raw_parts_mut(p, n).reverse(),
            2 => std::slice::from_raw_parts_mut(p as *mut u16, n).reverse(),
            4 => std::slice::from_raw_parts_mut(p as *mut u32, n).reverse(),
            _ => std::slice::from_raw_parts_mut(p as *mut u64, n).reverse(),
        }
    }
    r
}

/// `a ++ b` in a new array of layout `l` (packed, both's) with `bytes` of
/// room (at least what they need, a multiple of 8).
fn grown_copy(a: W, b: W, l: Layout, bytes: usize) -> W {
    let (n, m, w) = (len(a), len(b), l.width());
    let Some(size) = bytes.checked_add(HDR + 16) else { crate::fatal("out of memory") };
    let r = if l == U8 { alloc_obj(info(K_BYTES, 0, 0), size) } else { alloc_obj(info(K_ARRAY, 0, l as u64), size) };
    set_slot(r, 0, (n + m) as u64);
    set_slot(r, 1, 0);
    set_room(r, bytes);
    unsafe {
        std::ptr::copy_nonoverlapping(data(a), data(r), n * w);
        std::ptr::copy_nonoverlapping(data(b), data(r).add(n * w), m * w);
    }
    r
}

/// `a ++ b`, `a` owned and `b` borrowed: when `a` is the only reference to
/// its storage (not a slice, not `b`) and `b` has its layout, `b`'s elements
/// are written after `a`'s in place, its memory grown if they don't fit;
/// otherwise a new array, and `a` dropped.
/// `a ++ b`, `a` owned and `b` borrowed, when both are bytes (strings) and
/// `b`'s bytes fit in the memory `a` already has and no one else holds:
/// written after `a`'s. `None` (and nothing done) otherwise. Appending a
/// few bytes to a string being built is the common case of `++`.
#[inline]
pub fn append_in_room(a: W, b: W) -> Option<W> {
    if !(is_kind(a, K_BYTES) && is_kind(b, K_BYTES)) || a == b || is_slice(a) || !unique(a) {
        return None;
    }
    let (n, m) = (len(a), len(b));
    if n + m > room(a) {
        return None;
    }
    unsafe { std::ptr::copy_nonoverlapping(data(b), data(a).add(n), m) };
    set_slot(a, 0, (n + m) as u64);
    Some(a)
}

/// `a ++ b`, `a` borrowed and `b` owned, when `b` has no other reference,
/// isn't a slice, has `a`'s layout and room for `a`'s elements too: `b`'s
/// elements moved up and `a`'s written in front, and `b` is the result.
/// `None` (and nothing done) otherwise.
pub fn prepend_in_room(a: W, b: W) -> Option<W> {
    let (n, m) = (len(a), len(b));
    let l = layout(b);
    if a == b || is_slice(b) || !unique(b) || layout(a) != l {
        return None;
    }
    let w = l.width();
    if bytes_for(l, n + m) > room(b) {
        return None;
    }
    unsafe {
        let p = data(b);
        std::ptr::copy(p, p.add(n * w), m * w);
        if l == Words {
            let (src, dst) = (data(a) as *const W, p as *mut W);
            for i in 0..n {
                *dst.add(i) = dup(*src.add(i));
            }
        } else {
            std::ptr::copy_nonoverlapping(data(a), p, n * w);
        }
    }
    set_slot(b, 0, (n + m) as u64);
    Some(b)
}

#[inline]
pub fn concat_own(a: W, b: W) -> W {
    let (n, m) = (len(a), len(b));
    if m == 0 {
        return a;
    }
    if n == 0 {
        drop_w(a);
        return dup(b);
    }
    let l = layout(a);
    let w = l.width();
    let have = room(a);
    let Some(need) = (n + m).checked_mul(w).and_then(|b| b.checked_next_multiple_of(8)) else { crate::fatal("out of memory") };
    if l != layout(b) || a == b || is_slice(a) || !unique(a) {
        // Others see `a`: a copy, which is a step of growth as much as
        // `realloc` is, so it doubles the room too: a string built from a
        // shared one (a literal, a character) grows as one of its own does.
        let r = if l == layout(b) && l != Words { grown_copy(a, b, l, doubled(need, have)) } else { concat(a, b) };
        drop_w(a);
        return r;
    }
    let a = reserve(a, need);
    if l == Words {
        let (src, dst) = (data(b) as *const W, data(a) as *mut W);
        for i in 0..m {
            unsafe { *dst.add(n + i) = dup(*src.add(i)) };
        }
    } else {
        unsafe { std::ptr::copy_nonoverlapping(data(b), data(a).add(n * w), m * w) };
    }
    set_slot(a, 0, (n + m) as u64);
    a
}

/// `a` (borrowed) with element `i` (in bounds) replaced by `x` (borrowed).
/// In place if `a` has no other reference and can hold `x`: the caller must
/// then own `a` (`std.collection.array.set` is called through its wrapper, which does).
pub fn set(a: W, i: usize, x: W) -> W {
    let l = layout(a);
    // A slice's elements are its array's, which others may see.
    if unique(a) && !is_slice(a) && l.holds(x) {
        if l == Words {
            let p = unsafe { (data(a) as *mut W).add(i) };
            unsafe {
                drop_w(*p);
                *p = dup(x);
            }
        } else {
            put(a, l, i, dup(x));
        }
        return dup(a);
    }
    let mut v = items(a);
    drop_w(std::mem::replace(&mut v[i], dup(x)));
    from_items(l, v)
}

/// The elements of `a` (borrowed) in reverse order, in `a`'s layout.
pub fn reverse(a: W) -> W {
    let mut v = items(a);
    v.reverse();
    from_items(layout(a), v)
}

/// Whether arrays `a` and `b` are equal, where that needs no look at their
/// elements one by one: of different lengths, or stored alike in bytes.
/// `None`: compared element by element (`ops::equal`).
pub fn equal_flat(a: W, b: W) -> Option<bool> {
    let (n, la, lb) = (len(a), layout(a), layout(b));
    if n != len(b) {
        return Some(false);
    }
    if la == lb && la != Words {
        let w = la.width();
        return Some(unsafe { std::slice::from_raw_parts(data(a), n * w) == std::slice::from_raw_parts(data(b), n * w) });
    }
    None
}

/// A type argument's word for an element type: its layout.
pub fn layout_word(l: Layout) -> W {
    mk_int(l as i64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn widths() {
        assert_eq!([U8, I8, Bool, U16, U32, I32, U64, I64, Words].map(Layout::width), [1, 1, 1, 2, 4, 4, 8, 8, 8]);
    }

    #[test]
    fn type_argument_words() {
        // The compiler passes `2n + 1` for layout `n`; an erased argument is 0.
        assert_eq!(Layout::of_word(layout_word(I32)), I32);
        assert_eq!(Layout::of_word(ERASED), Words);
        // A descriptor's tag keeps the layout in its low four bits (#170).
        assert_eq!(Layout::of_word(mk_int(crate::desc::tag(Some(5), U16 as u8) as i64)), U16);
        assert_eq!(Layout::of_word(mk_int(-3)), Words);
    }

    #[test]
    fn joins() {
        assert_eq!(U8.join(U8), U8);
        assert_eq!(U8.join(U32), U32);
        // `[-128, 255]`: with no `I16`, the narrowest is `I32`.
        assert_eq!(U8.join(I8), I32);
        assert_eq!(U32.join(I32), I64);
        assert_eq!(U64.join(I8), Words);
        assert_eq!(Bool.join(U8), Words);
    }

    #[test]
    fn shared_copy_grows() {
        // `a ++ b` with `a` shared copies it, with room for twice `a`, so
        // appending to the copy is in place.
        let (a, b, c) = (new_bytes(b"q"), new_bytes(b"r"), new_bytes(b"stuvwxyz"));
        let keep = dup(a);
        let r = concat_own(a, b);
        assert_eq!((len(r), room(r)), (2, 16));
        let s = concat_own(r, c);
        assert_eq!((s, len(s), room(s), blob(s)), (r, 10, 16, &b"qrstuvwxyz"[..]));
        assert_eq!(blob(keep), b"q");
        for x in [s, keep, b, c] {
            drop_w(x);
        }
    }

    #[test]
    fn growth_takes_kept_memory() {
        // A string grown from 8 bytes of room to 16 moves to memory of that
        // size the thread kept, the block freed last, not `realloc`'s.
        let freed = new_bytes(b"0123456789abcdef");
        let block = freed;
        drop_w(freed);
        let (a, b) = (new_bytes(b"01234567"), new_bytes(b"8"));
        let r = concat_own(a, b);
        assert_eq!((r, len(r), room(r), blob(r)), (block, 9, 16, &b"012345678"[..]));
        drop_w(r);
        drop_w(b);
    }

    /// The reversed accumulator of `f xs ++ s` (`f.acc`): pieces put in
    /// front one at a time, in place, and the value they make at the end.
    #[test]
    fn reversed_accumulator() {
        let (p, q, base) = (new_bytes(b"ab"), new_bytes(b"cde"), new_bytes(b"<"));
        let acc = start_reversed(p);
        let acc = push_reversed(acc, q);
        let acc = push_reversed(acc, p);
        let r = finish_reversed(acc, base);
        assert_eq!(blob(r), b"<abcdeab");
        let ws = from_items(Words, vec![dup(p), dup(q)]);
        let r2 = finish_reversed(start_reversed(ws), ws);
        assert_eq!(items(r2).into_iter().map(|w| blob(w).to_vec()).collect::<Vec<_>>(), [b"ab".to_vec(), b"cde".to_vec(), b"ab".to_vec(), b"cde".to_vec()]);
        for x in [r, r2, ws, p, q, base] {
            drop_w(x);
        }
    }

    #[test]
    fn packed_size() {
        let a = from_items(U16, (0..5).map(|n| mk_int(n * 1000)).collect());
        assert_eq!(size(a), HDR + 16 + 16);
        assert_eq!((0..5).map(|i| int_of(get(a, i))).collect::<Vec<_>>(), [0, 1000, 2000, 3000, 4000]);
        let s = slice(a, 1, 3);
        assert_eq!((layout(s), len(s), int_of(get(s, 1))), (U16, 2, 2000));
        drop_w(s);
        drop_w(a);
    }
}
