//! Primitive operations (§13.2). Arguments are borrowed; results are owned.
//! Native code handles small integers inline and calls these otherwise.

use crate::num::Num;
use crate::obj::*;
use crate::prog::*;
use crate::word::*;
use crate::desc::Ty;
use std::rc::Rc;

fn num2(a: W, b: W) -> (Num, Num) {
    (num_of(a), num_of(b))
}

#[no_mangle]
pub extern "C" fn ck_add(a: W, b: W) -> W {
    let (x, y) = num2(a, b);
    of_num(x.add(&y))
}

#[no_mangle]
pub extern "C" fn ck_sub(a: W, b: W) -> W {
    let (x, y) = num2(a, b);
    of_num(x.sub(&y))
}

/// `-` on `Nat`: checked (#536).
#[no_mangle]
pub extern "C" fn ck_natsub(a: W, b: W, owner: u64) -> W {
    let (x, y) = num2(a, b);
    if x < y {
        error(owner as u32, &format!("`-` on `Nat` would go below zero ({x} - {y})"));
    }
    of_num(x.sub(&y))
}

#[no_mangle]
pub extern "C" fn ck_mul(a: W, b: W) -> W {
    let (x, y) = num2(a, b);
    of_num(x.mul(&y))
}

fn divide(a: W, b: W, owner: u64, rem: bool) -> W {
    let (x, y) = num2(a, b);
    if y.is_zero() {
        let op = if rem { "%" } else { "/" };
        error(owner as u32, &format!("`{op}` by zero ({x} {op} 0)"));
    }
    of_num(if rem { x.rem(&y) } else { x.div(&y) })
}

#[no_mangle]
pub extern "C" fn ck_div(a: W, b: W, owner: u64) -> W {
    divide(a, b, owner, false)
}

#[no_mangle]
pub extern "C" fn ck_rem(a: W, b: W, owner: u64) -> W {
    divide(a, b, owner, true)
}

#[no_mangle]
pub extern "C" fn ck_neg(a: W) -> W {
    of_num(num_of(a).neg())
}

/// -1, 0 or 1.
#[no_mangle]
pub extern "C" fn ck_cmp(a: W, b: W) -> i64 {
    if is_int(a) && is_int(b) {
        return (int_of(a).cmp(&int_of(b))) as i64;
    }
    // Two sizes, the only other values the operators order (§5.3).
    if crate::size::is_size(a) && crate::size::is_size(b) {
        return crate::size::compare(a, b) as i64;
    }
    num_of(a).cmp(&num_of(b)) as i64
}

/// Structural equality (§13.2). `Err` names what can't be compared.
///
/// Values are compared depth first, left to right, so the first difference
/// or the first thing that can't be compared decides. What is left to
/// compare is a list on the heap, not the stack: comparing takes stack
/// independent of the values' shape and size (§13.3).
pub fn equal(a: W, b: W) -> Result<bool, &'static str> {
    let mut todo = Todo { near: [Pending::Pair(0, 0); NEAR], n: 0, far: Vec::new() };
    let r = equal_from(a, b, &mut todo);
    // Stopped early: the array elements still held.
    while let Some(e) = todo.pop() {
        if let Pending::Release(x, y) = e {
            drop_w(x);
            drop_w(y);
        }
    }
    r
}

/// How much of `equal`'s work list is kept on the stack: comparing a small
/// value allocates nothing.
const NEAR: usize = 8;

/// `equal`'s work list: its first `NEAR` entries in `near`, the rest in `far`.
struct Todo {
    near: [Pending; NEAR],
    n: usize,
    far: Vec<Pending>,
}

impl Todo {
    #[inline]
    fn push(&mut self, p: Pending) {
        if self.n < NEAR {
            self.near[self.n] = p;
            self.n += 1;
        } else {
            self.far.push(p);
        }
    }

    #[inline]
    fn pop(&mut self) -> Option<Pending> {
        if let Some(p) = self.far.pop() {
            return Some(p);
        }
        if self.n == 0 {
            return None;
        }
        self.n -= 1;
        Some(self.near[self.n])
    }
}

/// What `equal` has left to do.
#[derive(Clone, Copy)]
enum Pending {
    /// Compare these.
    Pair(W, W),
    /// Compare two arrays' elements from this index on.
    Elems(W, W, usize),
    /// Drop these elements (new references), compared now.
    Release(W, W),
}

/// What one step of `equal` finds.
enum Step {
    Equal(bool),
    /// Equal so far: two constructors or tuples alike with this many fields.
    Fields(usize),
    /// Bags with their counts alike: their values, entry by entry.
    Entries,
    /// Arrays of one length stored differently: element by element.
    Elems,
}

fn equal_from(a: W, b: W, todo: &mut Todo) -> Result<bool, &'static str> {
    // The next pair, kept out of `todo`: walking a list pushes nothing.
    let mut next = Some((a, b));
    loop {
        let (a, b) = match next.take() {
            Some(p) => p,
            None => match todo.pop() {
                None => return Ok(true),
                Some(Pending::Pair(a, b)) => (a, b),
                Some(Pending::Release(x, y)) => {
                    drop_w(x);
                    drop_w(y);
                    continue;
                }
                Some(Pending::Elems(a, b, i)) => {
                    if i == crate::array::len(a) {
                        continue;
                    }
                    todo.push(Pending::Elems(a, b, i + 1));
                    let (x, y) = (crate::array::get(a, i), crate::array::get(b, i));
                    todo.push(Pending::Release(x, y));
                    (x, y)
                }
            },
        };
        match equal_step(a, b)? {
            Step::Equal(true) => {}
            Step::Equal(false) => return Ok(false),
            Step::Elems => todo.push(Pending::Elems(a, b, 0)),
            Step::Entries => {
                // The bags hold their values: borrowed, nothing to release.
                if let (Some(Obj::Bag(x)), Some(Obj::Bag(y))) = (obj(a), obj(b)) {
                    for (e, f) in x.iter().zip(y.iter()).rev() {
                        todo.push(Pending::Pair(e.value, f.value));
                    }
                }
            }
            Step::Fields(n) => {
                // The first field next, the others after it in order; equal
                // words that aren't references or capabilities can be skipped.
                for i in (0..n).rev() {
                    let (x, y) = (slot(a, i), slot(b, i));
                    if x == y && !is_ptr(x) && !is_cap(x) {
                        continue;
                    }
                    if let Some((p, q)) = next.replace((x, y)) {
                        todo.push(Pending::Pair(p, q));
                    }
                }
            }
        }
    }
}

/// Compare `a` and `b` as far as they can be without their parts.
fn equal_step(a: W, b: W) -> Result<Step, &'static str> {
    if a == ERASED || b == ERASED {
        return Ok(Step::Equal(true));
    }
    if a == b && !is_ptr(a) {
        if is_cap(a) {
            return Err("capabilities");
        }
        return Ok(Step::Equal(true));
    }
    if is_num(a) && is_num(b) {
        return Ok(Step::Equal(num_of(a) == num_of(b)));
    }
    if is_cap(a) || is_cap(b) {
        return Err("capabilities");
    }
    if !is_ptr(a) || !is_ptr(b) {
        // Different immediates, or an immediate and an object of another kind.
        if is_ptr(a) && is_fn(a) || is_ptr(b) && is_fn(b) {
            return Err("functions");
        }
        return Ok(Step::Equal(false));
    }
    let (ka, kb) = (kind(a), kind(b));
    if matches!(ka, K_CLO | K_PAP) {
        return Err("functions");
    }
    // Arrays of one type may be stored differently (an `Array U8` used as
    // an `Array U32`, #624): compared element by element.
    if crate::array::is_array(a) && crate::array::is_array(b) && (ka == crate::array::K_ARRAY || kb == crate::array::K_ARRAY) {
        return Ok(crate::array::equal_flat(a, b).map_or(Step::Elems, Step::Equal));
    }
    if ka != kb {
        return Ok(Step::Equal(false));
    }
    Ok(Step::Equal(match ka {
        K_BYTES => blob(a) == blob(b),
        K_SIZE => crate::size::compare(a, b).is_eq(),
        K_CON | K_TUPLE => {
            if ka == K_CON && tag(a) != tag(b) || nfields(a) != nfields(b) {
                return Ok(Step::Equal(false));
            }
            return Ok(Step::Fields(nfields(a)));
        }
        K_RUST => match (obj(a), obj(b)) {
            (Some(Obj::Decimal(x)), Some(Obj::Decimal(y))) => x == y,
            // Both in `order`, so equal bags' entries are in one order.
            (Some(Obj::Bag(x)), Some(Obj::Bag(y))) => {
                if x.len() != y.len() || x.iter().zip(y.iter()).any(|(e, f)| e.count != f.count) {
                    return Ok(Step::Equal(false));
                }
                return Ok(Step::Entries);
            }
            (Some(Obj::IoErr(x)), Some(Obj::IoErr(y))) => x == y,
            (Some(Obj::File(_)), _) => return Err("files"),
            (Some(Obj::Fs(_) | Obj::Proc(_)), _) => return Err("capabilities"),
            (Some(Obj::Cown(_) | Obj::Future(_)), _) => return Err("cowns and futures"),
            (Some(Obj::Child(_) | Obj::Killer(_)), _) => return Err("process handles"),
            (Some(Obj::Listener(_) | Obj::Conn(_) | Obj::Stopper(_)), _) => return Err("sockets"),
            _ => false,
        },
        _ => false,
    }))
}

/// A total order of values of one type, consistent with `equal`: `Equal`
/// exactly where `equal` gives `true`, and `Err` where it does. A bag keeps
/// its values in it. Numbers by value; constructors by their order in the
/// type, then their fields; tuples by their components; arrays, strings and
/// bytes element by element, however they are stored, a shorter one first
/// where one begins the other; bags entry by entry, each its value then
/// how many times it is there. What is left to compare is a list on the
/// heap, as for `equal`.
pub fn order(a: W, b: W) -> Result<std::cmp::Ordering, &'static str> {
    use std::cmp::Ordering::Equal;
    // Decided without the parts (numbers, say): nothing allocated.
    if let Cmp::Then(o) = order_step(a, b)? {
        return Ok(o);
    }
    let mut todo = vec![Cmp::Pair(a, b)];
    let mut held: Vec<W> = Vec::new();
    let r = loop {
        let (a, b) = match todo.pop() {
            None => break Ok(Equal),
            Some(Cmp::Then(Equal)) => continue,
            Some(Cmp::Then(o)) => break Ok(o),
            Some(Cmp::Pair(a, b)) => (a, b),
            Some(Cmp::Elems(a, b, i, n)) => {
                if i == n {
                    continue;
                }
                todo.push(Cmp::Elems(a, b, i + 1, n));
                let (x, y) = (crate::array::get(a, i), crate::array::get(b, i));
                held.push(x);
                held.push(y);
                (x, y)
            }
        };
        match order_step(a, b) {
            Err(e) => break Err(e),
            Ok(Cmp::Then(o)) if o != Equal => break Ok(o),
            Ok(Cmp::Then(_)) => {}
            Ok(Cmp::Pair(a, b)) => {
                // Constructors or tuples alike: their fields, first to last.
                for i in (0..nfields(a)).rev() {
                    todo.push(Cmp::Pair(slot(a, i), slot(b, i)));
                }
            }
            Ok(Cmp::Elems(a, b, _, _)) => {
                if is_kind(a, K_RUST) {
                    // Bags: entry by entry, then the shorter first.
                    let (Some(Obj::Bag(x)), Some(Obj::Bag(y))) = (obj(a), obj(b)) else { break Ok(Equal) };
                    todo.push(Cmp::Then(x.len().cmp(&y.len())));
                    for (e, f) in x.iter().zip(y.iter()).rev() {
                        todo.push(Cmp::Then(e.count.cmp(&f.count)));
                        todo.push(Cmp::Pair(e.value, f.value));
                    }
                } else {
                    let (n, m) = (crate::array::len(a), crate::array::len(b));
                    todo.push(Cmp::Then(n.cmp(&m)));
                    todo.push(Cmp::Elems(a, b, 0, n.min(m)));
                }
            }
        }
    };
    for w in held {
        drop_w(w);
    }
    r
}

/// What `order` has left to do, and what one step of it finds.
#[derive(Clone, Copy)]
enum Cmp {
    /// Compare these (a step: constructors or tuples alike, by fields).
    Pair(W, W),
    /// Compare two arrays' elements from this index to this one (a step:
    /// arrays, or bags, by their parts).
    Elems(W, W, usize, usize),
    /// This decides, unless it is `Equal` (a step: decided so far).
    Then(std::cmp::Ordering),
}

/// Compare `a` and `b` as far as they can be without their parts.
fn order_step(a: W, b: W) -> Result<Cmp, &'static str> {
    use std::cmp::Ordering::Equal;
    // Where `equal` decides without the parts, so does this.
    let decided = |o: std::cmp::Ordering| Ok(Cmp::Then(o));
    // Small integers, and strings or bytes, at once.
    if is_int(a) && is_int(b) {
        return decided(int_of(a).cmp(&int_of(b)));
    }
    if is_ptr(a) && is_ptr(b) && kind(a) == K_BYTES && kind(b) == K_BYTES {
        return decided(blob(a).cmp(blob(b)));
    }
    if crate::size::is_size(a) && crate::size::is_size(b) {
        return decided(crate::size::compare(a, b));
    }
    match equal_step(a, b)? {
        Step::Equal(true) => return decided(Equal),
        Step::Fields(_) => return Ok(Cmp::Pair(a, b)),
        Step::Elems | Step::Entries => return Ok(Cmp::Elems(a, b, 0, 0)),
        Step::Equal(false) => {}
    }
    // Different: by what kind of value each is, then within the kind.
    let rank = |w: W| -> u8 {
        if is_num(w) {
            0
        } else if con_of(w).is_some() {
            1
        } else if is_ptr(w) && kind(w) == K_TUPLE {
            2
        } else if is_ptr(w) && crate::array::is_array(w) {
            3
        } else {
            match obj(w) {
                Some(Obj::Decimal(_)) => 4,
                Some(Obj::Bag(_)) => 5,
                Some(Obj::IoErr(_)) => 6,
                _ => 7,
            }
        }
    };
    let (ra, rb) = (rank(a), rank(b));
    if ra != rb {
        return decided(ra.cmp(&rb));
    }
    match ra {
        0 => decided(num_of(a).cmp(&num_of(b))),
        1 => {
            let by = con_of(a).cmp(&con_of(b));
            if by != Equal {
                return decided(by);
            }
            decided(nfields(a).cmp(&nfields(b)))
        }
        2 => decided(nfields(a).cmp(&nfields(b))),
        // Different lengths, or stored alike and different.
        3 => Ok(Cmp::Elems(a, b, 0, 0)),
        _ => match (obj(a), obj(b)) {
            (Some(Obj::Decimal(x)), Some(Obj::Decimal(y))) => decided(x.cmp_value(y)),
            (Some(Obj::Bag(_)), Some(Obj::Bag(_))) => Ok(Cmp::Elems(a, b, 0, 0)),
            (Some(Obj::IoErr(x)), Some(Obj::IoErr(y))) => decided(x.cmp(y)),
            _ => decided(Equal),
        },
    }
}

fn is_cap(w: W) -> bool {
    w & 7 == 4 && w != UNIT || matches!(obj(w), Some(Obj::Fs(_) | Obj::Proc(_)))
}

fn is_fn(w: W) -> bool {
    matches!(kind(w), K_CLO | K_PAP)
}

#[no_mangle]
pub extern "C" fn ck_eq(a: W, b: W, owner: u64) -> W {
    match equal(a, b) {
        Ok(e) => bool_w(e),
        Err(what) => error(owner as u32, &format!("`==` can't compare {what}")),
    }
}

#[no_mangle]
pub extern "C" fn ck_ne(a: W, b: W, owner: u64) -> W {
    match equal(a, b) {
        Ok(e) => bool_w(!e),
        Err(what) => error(owner as u32, &format!("`==` can't compare {what}")),
    }
}

#[no_mangle]
pub extern "C" fn ck_concat(a: W, b: W) -> W {
    // Strings and bytes are arrays of `U8`: one allocation.
    if crate::array::is_array(a) {
        return crate::array::concat(a, b);
    }
    if con_of(b) == prog().known.nil {
        return dup(a);
    }
    list_onto(list_items(a).into_iter().map(dup).collect(), dup(b))
}

/// The lists `a ++ b`, both owned. The cells of `a` no one else refers to
/// are the result's, from its first: the last of them is given `b` as its
/// rest, so `a` is walked once and nothing is allocated. From the first
/// cell someone else refers to, the rest of `a` is copied (all of it, where
/// `a` itself is shared). A cell of `b` is never among those kept: `b` is
/// one more reference to its first cell, so a cell of `a` that is also `b`'s
/// is shared, and `b`'s cells after it are referred to from it.
fn list_append(a: W, b: W) -> W {
    let nil = prog().known.nil;
    if con_of(b) == nil {
        drop_w(b);
        return a;
    }
    // The copy of the list `l` (borrowed) in front of `b`.
    let copy = |l: W| list_onto(list_items(l).into_iter().map(dup).collect(), b);
    if !unique(a) {
        let r = copy(a);
        drop_w(a);
        return r;
    }
    let mut last = a;
    loop {
        let rest = field(last, 1);
        if con_of(rest) == nil {
            set_slot(last, 1, b);
            return a;
        }
        if !unique(rest) {
            set_slot(last, 1, copy(rest));
            drop_w(rest);
            return a;
        }
        last = rest;
    }
}

/// `a ++ b` where this is `a`'s last use: `a` is owned (consumed), `b`
/// borrowed. An array or string with no other reference is appended to in
/// place.
#[no_mangle]
pub extern "C" fn ck_concat_own(a: W, b: W) -> W {
    if let Some(r) = crate::array::append_in_room(a, b) {
        return r;
    }
    concat_own(a, b)
}

/// `a ++ b` where this is `b`'s last use but not `a`'s: `a` borrowed, `b`
/// owned (consumed). An array or string `b` with no other reference and
/// room for `a`'s elements gets them in front of its own, in place; a
/// list `b` is the result's rest, not copied.
#[no_mangle]
pub extern "C" fn ck_concat_into_right(a: W, b: W) -> W {
    if crate::array::is_array(a) {
        if let Some(r) = crate::array::prepend_in_room(a, b) {
            return r;
        }
        let r = crate::array::concat(a, b);
        drop_w(b);
        return r;
    }
    if con_of(a) == prog().known.nil {
        return b;
    }
    list_onto(list_items(a).into_iter().map(dup).collect(), b)
}

// `f xs ++ s` made tail recursion (`f.acc`, §14) keeps what goes after the
// call's result in an accumulator, as cheaply as the type's `++` allows,
// starting from the empty list: a list's `++` copies at most its left side
// (none of it where no one else refers to it), so the accumulator is the
// list itself, each piece put in front of it; a string's, bytes' or array's
// copies both sides, so it is the value so far reversed, each piece written
// after it reversed, in place (`array::push_reversed`), and reversed once
// at the end. The accumulator is always taken: no other code refers to it.

/// The accumulator `acc` (owned) with the piece `s` (borrowed) in front.
#[no_mangle]
pub extern "C" fn ck_concat_push(s: W, acc: W) -> W {
    if crate::array::is_array(s) {
        return push_piece(s, acc);
    }
    list_append(dup(s), acc)
}

/// The accumulator `acc` (owned) with the piece `s` (owned) in front: a
/// list's cells no one else refers to are the accumulator's.
#[no_mangle]
pub extern "C" fn ck_concat_push_own(s: W, acc: W) -> W {
    if crate::array::is_array(s) {
        let r = push_piece(s, acc);
        drop_w(s);
        return r;
    }
    list_append(s, acc)
}

/// The array `s` (borrowed) in front of what the accumulator `acc` (owned)
/// holds: the empty list, or the value so far reversed.
fn push_piece(s: W, acc: W) -> W {
    if !crate::array::is_array(acc) {
        // The empty list: nothing yet.
        if crate::array::len(s) == 0 {
            return acc;
        }
        return crate::array::start_reversed(s);
    }
    crate::array::push_reversed(acc, s)
}

/// `base` (borrowed) `++` what the accumulator `acc` (owned) holds, in time
/// proportional to the result.
#[no_mangle]
pub extern "C" fn ck_concat_all(base: W, acc: W) -> W {
    if !crate::array::is_array(base) {
        return list_append(dup(base), acc);
    }
    if !crate::array::is_array(acc) {
        return dup(base);
    }
    crate::array::finish_reversed(acc, base)
}

/// `base` (owned) `++` what the accumulator `acc` (owned) holds: a list
/// `base`'s cells no one else refers to are the result's.
#[no_mangle]
pub extern "C" fn ck_concat_all_own(base: W, acc: W) -> W {
    if !crate::array::is_array(base) {
        return list_append(base, acc);
    }
    if !crate::array::is_array(acc) {
        return base;
    }
    let r = crate::array::finish_reversed(acc, base);
    drop_w(base);
    r
}

// `s ++ f xs` made tail recursion keeps what goes before the call's result:
// for a string, bytes or array, the value so far, appended to in place; for
// a list, whose `++` would copy the list so far, the pieces, the last first.
// It starts as the empty list either way.

/// The accumulator `acc` (owned) with the piece `s` (borrowed) after it.
#[no_mangle]
pub extern "C" fn ck_concat_after(acc: W, s: W) -> W {
    if crate::array::is_array(s) {
        if con_of(acc) == prog().known.nil {
            return dup(s);
        }
        return ck_concat_own(acc, s);
    }
    cons(dup(s), acc)
}

/// What the accumulator `acc` (owned) holds `++ x` (borrowed), in time
/// proportional to the result.
#[no_mangle]
pub extern "C" fn ck_concat_after_all(acc: W, x: W) -> W {
    if crate::array::is_array(acc) {
        return ck_concat_own(acc, x);
    }
    // Each piece taken from the accumulator, the last first, and put in
    // front: one no one else refers to gives its cells.
    let (cons_con, mut r, mut cell) = (prog().known.cons, dup(x), acc);
    while con_of(cell) == cons_con {
        let (p, next) = (field(cell, 0), field(cell, 1));
        if unique(cell) {
            free_taken(cell);
        } else {
            dup(p);
            dup(next);
            drop_w(cell);
        }
        r = list_append(p, r);
        cell = next;
    }
    r
}

#[inline(never)]
fn concat_own(a: W, b: W) -> W {
    if crate::array::is_array(a) {
        return crate::array::concat_own(a, b);
    }
    list_append(a, dup(b))
}

/// A string's length: its characters (borrowed).
#[no_mangle]
pub extern "C" fn ck_chars(a: W) -> W {
    nat(str_of(a).chars().count())
}

#[no_mangle]
pub extern "C" fn ck_len(a: W) -> W {
    if is_kind(a, K_BYTES) {
        return nat(blob(a).len());
    }
    if is_kind(a, crate::array::K_ARRAY) {
        return nat(crate::array::len(a));
    }
    nat(list_items(a).len())
}

#[no_mangle]
pub extern "C" fn ck_index(a: W, b: W, owner: u64) -> W {
    let n = crate::array::len(a);
    match to_usize(b).filter(|i| *i < n) {
        Some(i) => crate::array::get(a, i),
        None if is_kind(a, K_BYTES) => error(owner as u32, &format!("index {} out of bounds for {n} bytes", num_of(b))),
        None => error(owner as u32, &format!("index {} out of bounds for an array of {n} elements", num_of(b))),
    }
}

/// A number literal that doesn't fit in a word, from its decimal digits.
#[no_mangle]
/// # Safety
/// Called by native code with valid pointers (#569).
pub unsafe extern "C" fn ck_big_lit(p: *const u8, len: u64) -> W {
    let s = unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(p, len as usize)) };
    let b: num_bigint::BigInt = s.parse().unwrap_or_default();
    of_num(Num::from_big(b))
}

// ── `debug` (#126): values as Checkers source ──────────────────────────────

fn paren(b: bool, s: String) -> String {
    if b {
        format!("({s})")
    } else {
        s
    }
}

/// Render as Checkers source, as `debug` does (#126): a type's hand-written
/// `Debug` where it has one, else the derived form. `p > 0` means "in
/// argument position".
pub fn show(w: W, p: u8) -> String {
    render(w, p, true)
}

/// The derived form only, at every level: a value's structure (a bag's
/// key, which must not depend on code the program writes).
pub fn show_derived(w: W, p: u8) -> String {
    render(w, p, false)
}

/// `show`, for a value of the type `ty` describes (#170): what the type
/// says and the value doesn't (a type stored as its one field, a string)
/// is shown as the type says.
pub fn show_typed(w: W, ty: &Ty, p: u8) -> String {
    render_typed(w, ty, p, true)
}

/// `show_derived`, by type.
pub fn show_typed_derived(w: W, ty: &Ty, p: u8) -> String {
    render_typed(w, ty, p, false)
}

fn render(w: W, p: u8, hand: bool) -> String {
    render_typed(w, &crate::desc::UNKNOWN, p, hand)
}

/// `w` written as Checkers source, by its type where `ty` names one. What
/// is left to write is a list on the heap, not the stack: showing takes
/// stack independent of the value's shape and size (§13.3), except where a
/// hand-written `debug` runs.
fn render_typed(w: W, ty: &Ty, p: u8, hand: bool) -> String {
    let mut s = Shower { out: String::new(), todo: vec![Show::Val(w, p, TyRef::Borrowed(ty))], hand };
    while let Some(next) = s.todo.pop() {
        s.step(next);
    }
    s.out
}

/// A type while showing a value: most are borrowed from the type asked
/// for, or have no arguments; only one built from a field's template with
/// arguments is held.
#[derive(Clone)]
enum TyRef<'a> {
    Borrowed(&'a Ty),
    /// A type without arguments: its tag.
    Tag(u64),
    Held(Rc<Ty>),
}

impl<'a> TyRef<'a> {
    fn of(t: Ty) -> TyRef<'a> {
        match t {
            Ty::Unknown => TyRef::Borrowed(&crate::desc::UNKNOWN),
            Ty::Con { tag, args } if args.is_empty() => TyRef::Tag(tag),
            t => TyRef::Held(Rc::new(t)),
        }
    }

    /// `f` of the type this is.
    fn with<R>(&self, f: impl FnOnce(&Ty) -> R) -> R {
        match self {
            TyRef::Borrowed(t) => f(t),
            TyRef::Tag(tag) => f(&Ty::Con { tag: *tag, args: Vec::new() }),
            TyRef::Held(t) => f(t),
        }
    }

    fn id(&self) -> Option<u32> {
        match self {
            TyRef::Tag(tag) => crate::desc::named(crate::desc::tag_id(*tag)),
            t => t.with(Ty::id),
        }
    }

    /// Argument `i`.
    fn arg(&self, i: usize) -> TyRef<'a> {
        match self {
            TyRef::Borrowed(t) => TyRef::Borrowed(t.arg(i)),
            TyRef::Tag(_) => TyRef::Borrowed(&crate::desc::UNKNOWN),
            TyRef::Held(t) => TyRef::of(t.arg(i).clone()),
        }
    }

    /// A field's type, by its template.
    fn at(&self, t: &crate::desc::Template) -> TyRef<'a> {
        use crate::desc::Template;
        match t {
            Template::Unknown | Template::Fn(_) => TyRef::Borrowed(&crate::desc::UNKNOWN),
            Template::Param(i) => self.arg(*i),
            Template::Con(tag, xs) if xs.is_empty() => TyRef::Tag(*tag),
            t => self.with(|ty| TyRef::of(t.at(ty).into_owned())),
        }
    }
}

/// What showing a value has left to write.
enum Show<'a> {
    /// A value of type `ty`, in argument position if `p > 0`.
    Val(W, u8, TyRef<'a>),
    Text(&'static str),
    /// A list's elements from this cell on; `first`: none written yet.
    List(W, TyRef<'a>, bool),
    /// An array's elements from this index on.
    Elems(W, usize, TyRef<'a>),
    /// A bag's values from entry `i`'s `j`th time on, by type; `first` as
    /// for lists.
    Bag(W, usize, usize, TyRef<'a>, bool),
    /// A new reference, held until what came before it is written.
    Release(W),
}

struct Shower<'a> {
    out: String,
    todo: Vec<Show<'a>>,
    /// Hand-written `debug`s are used (else the standard library's only).
    hand: bool,
}

impl<'a> Shower<'a> {
    fn step(&mut self, next: Show<'a>) {
        match next {
            Show::Text(t) => self.out.push_str(t),
            Show::Release(w) => drop_w(w),
            Show::Val(w, p, ty) => {
                if !ty.id().is_some_and(|id| self.typed(w, p, &ty, id)) {
                    self.untyped(w, p);
                }
            }
            Show::List(l, elem, first) => {
                let k = &prog().known;
                match con_of(l) {
                    Some(c) if Some(c) == k.cons => {
                        if !first {
                            self.out.push_str(", ");
                        }
                        self.todo.push(Show::List(field(l, 1), elem.clone(), false));
                        self.todo.push(Show::Val(field(l, 0), 0, elem));
                    }
                    Some(c) if Some(c) == k.nil => {}
                    _ => bug("expected a list"),
                }
            }
            Show::Elems(a, i, elem) => {
                if i == crate::array::len(a) {
                    return;
                }
                if i > 0 {
                    self.out.push_str(", ");
                }
                let x = crate::array::get(a, i);
                self.todo.push(Show::Elems(a, i + 1, elem.clone()));
                self.todo.push(Show::Release(x));
                self.todo.push(Show::Val(x, 0, elem));
            }
            Show::Bag(w, i, j, elem, first) => {
                let Some(Obj::Bag(b)) = obj(w) else { return };
                let Some(e) = b.get(i) else { return };
                if j >= e.count {
                    self.todo.push(Show::Bag(w, i + 1, 0, elem, first));
                    return;
                }
                if !first {
                    self.out.push_str(", ");
                }
                self.todo.push(Show::Bag(w, i, j + 1, elem.clone(), false));
                self.todo.push(Show::Val(e.value, 0, elem));
            }
        }
    }

    /// `(a, b, c)`: a tuple's first `parts` components, the type of each by
    /// `ty`. With fewer parts than the value has words, the last part is
    /// the rest of them (as `ck_tuple_rest` gives it): a last component
    /// whose value is a tuple is laid out in place (§14), whatever its type,
    /// so `(1, Pair (2, 3))` is the words of `(1, 2, 3)`.
    fn tuple(&mut self, w: W, parts: usize, ty: impl Fn(usize) -> TyRef<'a>) {
        let n = nfields(w);
        self.out.push('(');
        self.todo.push(Show::Text(")"));
        for i in (0..parts).rev() {
            if i + 1 == parts && parts < n {
                let rest = ck_tuple_rest(w, i as W);
                self.todo.push(Show::Release(rest));
                self.todo.push(Show::Val(rest, 0, ty(i)));
            } else {
                self.todo.push(Show::Val(slot(w, i), 0, ty(i)));
            }
            if i > 0 {
                self.todo.push(Show::Text(", "));
            }
        }
    }

    /// A constructor applied to its shown fields, each with the type and
    /// the descriptor (a new reference, if one was computed) `ty` gives.
    fn con(&mut self, w: W, c: u32, p: u8, mut ty: impl FnMut(usize) -> (TyRef<'a>, Option<W>)) {
        let ci = &prog().cons[c as usize];
        let n = if is_nullary(w) { 0 } else { nfields(w) };
        let shown = |i: usize| ci.shown.get(i).copied().unwrap_or(false);
        if !(0..n).any(shown) {
            self.out.push_str(&ci.name);
            return;
        }
        if p > 0 {
            self.out.push('(');
            self.todo.push(Show::Text(")"));
        }
        self.out.push_str(&ci.name);
        for i in (0..n).filter(|i| shown(*i)).rev() {
            let (fty, held) = ty(i);
            self.todo.extend(held.map(Show::Release));
            self.todo.push(Show::Val(slot(w, i), 1, fty));
            self.todo.push(Show::Text(" "));
        }
    }

    /// `w` shown as a value of type `id` (with arguments in `ty`), if that
    /// says more than the value does: `false` if not.
    fn typed(&mut self, w: W, p: u8, ty: &TyRef<'a>, id: u32) -> bool {
        let pg = prog();
        if id == crate::desc::TUPLE {
            if !is_kind(w, K_TUPLE) {
                return false;
            }
            // The type's components, flat as the value is (a last one of a
            // tuple type is its components, as for `(a, (b, c))`); the last
            // of them is the rest of the value's words if the type says
            // what that component is.
            let n = nfields(w);
            let mut parts: Vec<TyRef<'a>> = Vec::new();
            let mut last = ty.clone();
            loop {
                let m = last.with(|t| match t {
                    Ty::Con { args, .. } => args.len(),
                    _ => 0,
                });
                if m < 2 {
                    parts.push(last);
                    break;
                }
                parts.extend((0..m - 1).map(|i| last.arg(i)));
                let next = last.arg(m - 1);
                if next.id() != Some(crate::desc::TUPLE) || parts.len() >= n {
                    parts.push(next);
                    break;
                }
                last = next;
            }
            if parts.len() >= n || parts.last().is_some_and(|t| t.id().is_none()) {
                self.tuple(w, n, |i| parts.get(i).cloned().unwrap_or(TyRef::Borrowed(&crate::desc::UNKNOWN)));
            } else {
                self.tuple(w, parts.len(), |i| parts[i].clone());
            }
            return true;
        }
        let other = crate::prog::TyInfo::default();
        let info = pg.tys.get(id as usize).unwrap_or(&other);
        if (self.hand || info.std_debug) && info.debug.is_some() {
            // Its type's arguments: types as their words, its header's
            // dictionaries as themselves, which a descriptor built where the
            // type was written holds (§9.8); without them, the derived form.
            let given = |n: usize, dicts: usize| ty.with(|t| (n.saturating_sub(dicts)..n).all(|i| matches!(t.arg(i), Ty::Value(_))));
            if let Some((f, n, _)) = crate::prog::debug_fn_of_type(id).filter(|(_, n, d)| given(*n, *d)) {
                let targs = ty.with(|t| (0..n).map(|i| t.arg(i).to_arg()).collect());
                let s = custom(crate::prog::instance(f), targs, w, p);
                self.out.push_str(&s);
                return true;
            }
        }
        match info.kind {
            TyKind::Action => {
                self.out.push_str("<action>");
                return true;
            }
            // A size only compares (§5.3).
            TyKind::Size => {
                self.out.push_str("<size>");
                return true;
            }
            TyKind::List if is_list(w) => {
                self.out.push('[');
                self.todo.push(Show::Text("]"));
                self.todo.push(Show::List(w, ty.arg(0), true));
                return true;
            }
            // A bag's values by its element type, each as many times as it is there.
            TyKind::Bag if matches!(obj(w), Some(Obj::Bag(_))) => {
                self.out.push_str("<Bag {");
                self.todo.push(Show::Text("}>"));
                self.todo.push(Show::Bag(w, 0, 0, ty.arg(0), true));
                return true;
            }
            TyKind::Array if crate::array::is_array(w) => {
                let elem = ty.arg(0);
                // How it is shown depends on that type, elements or none.
                elem.id();
                // An array of bytes by its element type, not by how it is
                // stored: its elements read by its header (§14, *Arrays*).
                if elem.with(Ty::layout) == crate::array::Layout::U8 {
                    self.out.push_str(&show_bytes(&crate::builtins::b(w)));
                    return true;
                }
                self.out.push('[');
                self.todo.push(Show::Text("]"));
                self.todo.push(Show::Elems(w, 0, elem));
                return true;
            }
            _ => {}
        }
        // Stored as its one kept field: the value is that field.
        if let Some((c, k)) = info.unboxed {
            let ci = &pg.cons[c as usize];
            if !ci.shown.get(k).copied().unwrap_or(false) {
                self.out.push_str(&ci.name);
                return true;
            }
            if p > 0 {
                self.out.push('(');
                self.todo.push(Show::Text(")"));
            }
            self.out.push_str(&ci.name);
            self.out.push(' ');
            match ci.templates.get(k) {
                // Computed from the type's value arguments: the fields before it
                // aren't kept, so they are given as erased.
                Some(crate::desc::Template::Fn(f)) => {
                    let targs = ty.with(|t| (0..ci.np).map(|j| t.arg(j).to_arg()).collect());
                    let d = crate::prog::field_type(*f, targs, &vec![ERASED; k]);
                    self.todo.push(Show::Release(d));
                    self.todo.push(Show::Val(w, 1, TyRef::of(Ty::of_word(d))));
                }
                t => {
                    let fty = t.map_or(TyRef::Borrowed(&crate::desc::UNKNOWN), |t| ty.at(t));
                    self.todo.push(Show::Val(w, 1, fty));
                }
            }
            return true;
        }
        // A plain product, flat (§14): by its constructor, its last field
        // the rest of the words where that is laid out in place.
        if let Some(c) = info.flat.filter(|c| w == UNIT && pg.cons[*c as usize].arity == 0) {
            // With no fields: the word `()` is, shown by its name.
            self.out.push_str(&pg.cons[c as usize].name);
            return true;
        }
        if let Some(c) = info.flat.filter(|_| is_kind(w, K_TUPLE)) {
            let ci = &pg.cons[c as usize];
            let (nf, n) = (ci.arity - ci.np, nfields(w));
            if n < nf || nf == 0 {
                return false;
            }
            if p > 0 {
                self.out.push('(');
                self.todo.push(Show::Text(")"));
            }
            self.out.push_str(&ci.name);
            for i in (0..nf).rev() {
                let fty = ci.templates.get(i).map_or(TyRef::Borrowed(&crate::desc::UNKNOWN), |t| ty.at(t));
                if i + 1 == nf && n > nf {
                    let rest = ck_tuple_rest(w, i as W);
                    self.todo.push(Show::Release(rest));
                    self.todo.push(Show::Val(rest, 1, fty));
                } else {
                    self.todo.push(Show::Val(slot(w, i), 1, fty));
                }
                self.todo.push(Show::Text(" "));
            }
            return true;
        }
        let Some(c) = con_of(w) else { return false };
        let ci = &pg.cons[c as usize];
        if ci.ty != Some(id) {
            return false;
        }
        self.con(w, c, p, |i| match ci.templates.get(i) {
            // A type computed from earlier fields: computed now.
            Some(crate::desc::Template::Fn(f)) => {
                let targs = ty.with(|t| (0..ci.np).map(|j| t.arg(j).to_arg()).collect());
                let before: Vec<W> = (0..i).map(|j| slot(w, j)).collect();
                let d = crate::prog::field_type(*f, targs, &before);
                (TyRef::of(Ty::of_word(d)), Some(d))
            }
            t => (t.map_or(TyRef::Borrowed(&crate::desc::UNKNOWN), |t| ty.at(t)), None),
        });
        true
    }

    /// `w` shown by what it is alone.
    fn untyped(&mut self, w: W, p: u8) {
        let pg = prog();
        let k = &pg.known;
        if is_num(w) {
            let n = num_of(w);
            let s = paren(p > 0 && n.is_negative(), n.to_string());
            self.out.push_str(&s);
            return;
        }
        if w == ERASED {
            self.out.push('_');
            return;
        }
        if w == UNIT {
            self.out.push_str("()");
            return;
        }
        if w & 7 == 4 {
            self.out.push_str(match w {
                CAP_TERM => "<Term>",
                CAP_FS => "<Fs>",
                CAP_ENV | CAP_ENV_EMPTY => "<Env>",
                CAP_PROC => "<Proc>",
                CAP_NET => "<Net>",
                CAP_CLOCK => "<Clock>",
                CAP_SCHED => "<Sched>",
                _ => "<?>",
            });
            return;
        }
        if let Some(c) = con_of(w) {
            if let Some((f, n, _)) = debug_fn(c).filter(|d| self.hand || d.2) {
                let s = custom(crate::prog::instance(f), vec![ERASED; n], w, p);
                self.out.push_str(&s);
                return;
            }
            if Some(c) == k.nil || Some(c) == k.cons {
                self.out.push('[');
                self.todo.push(Show::Text("]"));
                self.todo.push(Show::List(w, TyRef::Borrowed(&crate::desc::UNKNOWN), true));
                return;
            }
            self.con(w, c, p, |_| (TyRef::Borrowed(&crate::desc::UNKNOWN), None));
            return;
        }
        let text: String = match kind(w) {
            K_BYTES => show_bytes(blob(w)),
            crate::array::K_ARRAY => {
                self.out.push('[');
                self.todo.push(Show::Text("]"));
                self.todo.push(Show::Elems(w, 0, TyRef::Borrowed(&crate::desc::UNKNOWN)));
                return;
            }
            K_TUPLE => {
                self.tuple(w, nfields(w), |_| TyRef::Borrowed(&crate::desc::UNKNOWN));
                return;
            }
            K_CLO | K_PAP => "<function>".into(),
            K_SIZE => "<size>".into(),
            K_RUST => match obj(w) {
                Some(Obj::Decimal(d)) => d.render(),
                Some(Obj::Bag(_)) => {
                    self.out.push_str("<Bag {");
                    self.todo.push(Show::Text("}>"));
                    self.todo.push(Show::Bag(w, 0, 0, TyRef::Borrowed(&crate::desc::UNKNOWN), true));
                    return;
                }
                Some(Obj::File(_)) => "<File>".into(),
                Some(Obj::Child(_)) => "<Child>".into(),
                Some(Obj::Killer(_)) => "<Killer>".into(),
                Some(Obj::Listener(_)) => "<Listener>".into(),
                Some(Obj::Conn(_)) => "<Conn>".into(),
                Some(Obj::Stopper(_)) => "<Stopper>".into(),
                Some(Obj::IoErr(m)) => format!("<IoError: {m}>"),
                Some(Obj::Fs(_)) => "<Fs>".into(),
                Some(Obj::Proc(_)) => "<Proc>".into(),
                Some(Obj::Cown(_)) => "<Cown>".into(),
                Some(Obj::Future(_)) => "<Future>".into(),
                None => "<?>".into(),
            },
            _ => "<?>".into(),
        };
        self.out.push_str(&text);
    }
}

/// Whether `w` is a list: `[]` or a cell.
fn is_list(w: W) -> bool {
    let k = &prog().known;
    con_of(w).is_some_and(|c| Some(c) == k.nil || Some(c) == k.cons)
}

/// What a hand-written `debug` gives, in argument position in parentheses
/// if it has a space outside brackets and quotes. `targs` (owned) are its
/// type's arguments: its parameters' words, then its header's dictionaries.
fn custom(f: W, targs: Vec<W>, w: W, p: u8) -> String {
    let mut args = targs;
    args.push(dup(w));
    let r = crate::apply::apply(dup(f), args);
    let s = if is_kind(r, K_BYTES) { str_of(r).to_string() } else { bug("a `debug` that didn't give a string") };
    drop_w(r);
    if p == 0 {
        return s;
    }
    let (mut depth, mut quoted, mut escaped, mut spaced) = (0i32, false, false, false);
    for c in s.chars() {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            '(' | '[' | '{' if !quoted => depth += 1,
            ')' | ']' | '}' if !quoted => depth -= 1,
            ' ' if !quoted && depth == 0 => spaced = true,
            _ => {}
        }
    }
    paren(spaced, s)
}

/// A `Bytes` literal: `b"hi\n"`.
pub fn show_bytes(b: &[u8]) -> String {
    let mut s = String::from("b\"");
    for &c in b.iter() {
        match c {
            b'"' => s.push_str("\\\""),
            b'\\' => s.push_str("\\\\"),
            b'\n' => s.push_str("\\n"),
            b'\t' => s.push_str("\\t"),
            b'\r' => s.push_str("\\r"),
            0x20..=0x7e => s.push(c as char),
            _ => s.push_str(&format!("\\x{c:02x}")),
        }
    }
    s.push('"');
    s
}

// ── tuples (#673) ────────────────────────────────────────────────────────────

/// A tuple just built whose last component is a tuple: one flat tuple, as
/// `(a, (b, c))` is `(a, b, c)`. Consumes `t`.
#[no_mangle]
pub extern "C" fn ck_tuple_flat(t: W) -> W {
    let n = nfields(t);
    let last = slot(t, n - 1);
    if n < 2 || !is_kind(last, K_TUPLE) {
        return t;
    }
    // A tuple that exists is flat already, so one level is enough.
    let mut items: Vec<W> = (0..n - 1).map(|i| dup(slot(t, i))).collect();
    items.extend((0..nfields(last)).map(|i| dup(slot(last, i))));
    drop_w(t);
    new_tuple(&items)
}

/// Component `i` of a tuple and everything after it: the component, if it is
/// the last, else a tuple of the rest (a pattern's last component, #673).
/// Borrows `t`; the result is owned.
#[no_mangle]
pub extern "C" fn ck_tuple_rest(t: W, i: W) -> W {
    let (n, i) = (nfields(t), i as usize);
    if n == i + 1 {
        return dup(slot(t, i));
    }
    let items: Vec<W> = (i..n).map(|k| dup(slot(t, k))).collect();
    new_tuple(&items)
}
