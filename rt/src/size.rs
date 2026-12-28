//! A value's size (SPEC §5.3): how many parts it holds, however deep, by
//! its type's descriptor, and then what its numbers add up to, which only
//! breaks ties. The prover reads the same definition; code can only compare
//! sizes, so these counts are never seen.
//!
//! What is left to count is a list on the heap, not the stack: counting
//! takes stack independent of the value's shape and size (§13.3).
//!
//! A size is a `K_SIZE` object of three words: its parts, its numbers'
//! sum, and an array of the arrays whose numbers aren't added yet
//! (`ERASED` for none). An array whose elements can hold no parts counts
//! its length at once and is kept there, so its size takes constant time;
//! its numbers are added only where two sizes have as many parts.

use crate::array::{self, Layout};
use crate::desc::{Template, Ty, TUPLE};
use crate::num::Num;
use crate::obj::*;
use crate::prog::{prog, TyKind};
use crate::word::*;
use std::cmp::Ordering;
use std::rc::Rc;

/// The size of `w` (borrowed), a value of the type `ty` describes: an
/// owned `K_SIZE` object.
pub fn size(w: W, ty: &Ty) -> W {
    let mut c = Count { parts: 0, more: Num::S(0), numbers: Num::S(0), pending: Vec::new(), held: Vec::new(), todo: vec![Todo::Value(w, Rc::new(ty.clone()))] };
    while let Some(t) = c.todo.pop() {
        match t {
            Todo::Value(w, ty) => c.value(w, &ty),
            Todo::List(l, elem) => c.list(l, elem),
            Todo::Elems(a, i, elem) => {
                if i < array::len(a) {
                    // A new reference, held until the element is counted.
                    let x = array::get(a, i);
                    c.todo.push(Todo::Elems(a, i + 1, elem.clone()));
                    c.todo.push(Todo::Release(x));
                    c.todo.push(Todo::Value(x, elem));
                }
            }
            Todo::Release(x) => drop_w(x),
        }
    }
    // Owned before what they are read from is dropped.
    let pending = if c.pending.is_empty() { ERASED } else { array::from_items(Layout::Words, c.pending) };
    for d in c.held {
        drop_w(d);
    }
    new_size(c.more.add(&Num::from(c.parts)), c.numbers, pending)
}

/// A size of `parts` and `numbers`, and of the numbers in the arrays in
/// `pending` (taken).
fn new_size(parts: Num, numbers: Num, pending: W) -> W {
    let fields = [of_num(parts), of_num(numbers), pending];
    let w = alloc_obj(info(K_SIZE, 3, 0), HDR + 8 * fields.len());
    for (i, f) in fields.iter().enumerate() {
        set_slot(w, i, *f);
    }
    w
}

/// Whether `w` is a size.
#[inline]
pub fn is_size(w: W) -> bool {
    is_kind(w, K_SIZE)
}

/// The numbers of the size `w`, all added.
pub fn numbers(w: W) -> Num {
    let mut n = num_of(slot(w, 1));
    if slot(w, 2) != ERASED {
        let arrays = slot(w, 2);
        for i in 0..array::len(arrays) {
            n = n.add(&sum(slot(arrays, i + 2)));
        }
    }
    n
}

/// What the numbers in array `a`, whose elements hold no parts, add up to,
/// each its distance from zero.
fn sum(a: W) -> Num {
    if is_kind(a, K_BYTES) {
        return Num::from(blob(a).iter().map(|b| *b as usize).sum::<usize>());
    }
    let mut n = Num::S(0);
    for i in 0..array::len(a) {
        let x = array::get(a, i);
        if is_num(x) {
            n = n.add(&distance(x));
        }
        drop_w(x);
    }
    n
}

/// A number's distance from zero.
fn distance(w: W) -> Num {
    let n = num_of(w);
    if n.is_negative() { n.neg() } else { n }
}

/// The order of two sizes: by their parts, then by their numbers.
pub fn compare(a: W, b: W) -> Ordering {
    num_of(slot(a, 0)).cmp(&num_of(slot(b, 0))).then_with(|| if a == b { Ordering::Equal } else { numbers(a).cmp(&numbers(b)) })
}

/// Whether a value of type `ty` can hold parts: a type without
/// constructors that keep a field, but for the built-in ones that hold
/// others' values, can't.
fn holds_parts(ty: &Ty) -> bool {
    let Some(id) = ty.id() else { return false };
    if id == TUPLE {
        return matches!(ty, Ty::Con { args, .. } if args.len() >= 2);
    }
    prog().tys.get(id as usize).is_some_and(|t| match t.kind {
        TyKind::List | TyKind::Array | TyKind::String | TyKind::Size => true,
        TyKind::Bag | TyKind::Action => false,
        TyKind::Other => t.holds,
    })
}

/// What is left to count.
enum Todo {
    /// A value, by its type.
    Value(W, Rc<Ty>),
    /// A list from this cell on, by its elements' type.
    List(W, Rc<Ty>),
    /// An array's elements from this one on, by their type.
    Elems(W, usize, Rc<Ty>),
    /// Drop this: an element, counted now.
    Release(W),
}

struct Count {
    /// The parts counted: this many, and `more` (sizes' own).
    parts: usize,
    more: Num,
    numbers: Num,
    /// Arrays whose numbers aren't added yet (owned).
    pending: Vec<W>,
    /// Descriptors computed for fields' types, and tuples' ends, dropped at
    /// the end.
    held: Vec<W>,
    todo: Vec<Todo>,
}

impl Count {
    /// Count `w` itself, and leave what it holds in `todo`.
    fn value(&mut self, w: W, ty: &Rc<Ty>) {
        let pg = prog();
        let id = ty.id();
        if id == Some(TUPLE) {
            if is_kind(w, K_TUPLE) {
                self.tuple(w, ty);
            }
            return;
        }
        let other = crate::prog::TyInfo::default();
        let info = id.and_then(|id| pg.tys.get(id as usize)).unwrap_or(&other);
        match info.kind {
            TyKind::List => return self.list(w, Rc::new(ty.arg(0).clone())),
            TyKind::Array if array::is_array(w) => {
                self.parts += array::len(w);
                let elem = ty.arg(0);
                if holds_parts(elem) {
                    self.todo.push(Todo::Elems(w, 0, Rc::new(elem.clone())));
                } else if array::len(w) > 0 {
                    self.pending.push(dup(w));
                }
                return;
            }
            TyKind::String if is_kind(w, K_BYTES) => {
                self.parts += str_of(w).chars().count();
                return;
            }
            // Any other built-in type's values (a bag, an action): none.
            TyKind::Array | TyKind::String | TyKind::Bag | TyKind::Action => return,
            TyKind::Size | TyKind::Other => {}
        }
        // Stored as its one kept field (which may be a number): a part, and
        // that field.
        if let Some((c, k)) = info.unboxed {
            let ci = &pg.cons[c as usize];
            if ci.counted.get(k).copied().unwrap_or(false) {
                self.parts += 1;
                let fty = field_ty(ty, ci, k, &vec![ERASED; k], &mut self.held);
                self.todo.push(Todo::Value(w, fty));
            }
            return;
        }
        // A number (an `Int`, its refinements).
        if is_num(w) {
            self.numbers = self.numbers.add(&distance(w));
            return;
        }
        // A constructor without fields, a type, a proof, `()`, a capability.
        if !is_ptr(w) {
            return;
        }
        // A size is itself.
        if is_size(w) {
            self.more = self.more.add(&num_of(slot(w, 0)));
            self.numbers = self.numbers.add(&num_of(slot(w, 1)));
            let arrays = slot(w, 2);
            if arrays != ERASED {
                self.pending.extend((0..array::len(arrays)).map(|i| dup(slot(arrays, i + 2))));
            }
            return;
        }
        // A plain product, flat (§14): a part, and its fields, its last
        // field the rest of the words where that is laid out in place.
        if let Some(c) = info.flat.filter(|_| is_kind(w, K_TUPLE)) {
            let ci = &pg.cons[c as usize];
            let (nf, n) = (ci.arity - ci.np, nfields(w));
            if n < nf || nf == 0 {
                return;
            }
            self.parts += 1;
            for i in 0..nf {
                let fty = field_ty(ty, ci, i, &[], &mut self.held);
                if i + 1 == nf && n > nf {
                    let rest = crate::ops::ck_tuple_rest(w, i as W);
                    self.held.push(rest);
                    self.todo.push(Todo::Value(rest, fty));
                } else {
                    self.todo.push(Todo::Value(slot(w, i), fty));
                }
            }
            return;
        }
        // A constructor with fields: a part, and its fields.
        let Some(c) = con_of(w) else { return };
        let ci = &pg.cons[c as usize];
        if ci.ty != id || is_nullary(w) {
            return;
        }
        let n = nfields(w);
        let counted = |i: usize| ci.counted.get(i).copied().unwrap_or(false);
        let before: Vec<W> = (0..n).map(|j| slot(w, j)).collect();
        self.parts += (0..n).any(counted) as usize;
        for i in (0..n).filter(|&i| counted(i)) {
            let fty = field_ty(ty, ci, i, &before[..i], &mut self.held);
            self.todo.push(Todo::Value(slot(w, i), fty));
        }
    }

    /// Count the cells of the list `l`, whose elements are of type `elem`,
    /// up to the first element that may hold parts, left in `todo` with
    /// the rest of the list under it.
    fn list(&mut self, mut l: W, elem: Rc<Ty>) {
        let cons = prog().known.cons;
        let deep = holds_parts(&elem);
        while !is_nullary(l) && con_of(l).is_some_and(|c| Some(c) == cons) {
            self.parts += 1;
            let x = slot(l, 0);
            l = slot(l, 1);
            if deep {
                self.todo.push(Todo::List(l, elem.clone()));
                self.todo.push(Todo::Value(x, elem));
                return;
            }
            if is_num(x) {
                self.numbers = self.numbers.add(&distance(x));
            }
        }
    }

    /// A tuple, `(a, (b, c))` as `(a, b, c)`: a pair for each component but
    /// the last, each a part, and the components, by their types, as the
    /// printer reads them: a last component whose value is a tuple is laid
    /// out in place.
    fn tuple(&mut self, w: W, ty: &Rc<Ty>) {
        let n = nfields(w);
        let mut parts: Vec<Ty> = Vec::new();
        let mut last: Ty = (**ty).clone();
        loop {
            let m = match &last {
                Ty::Con { args, .. } => args.len(),
                _ => 0,
            };
            if m < 2 {
                parts.push(last);
                break;
            }
            parts.extend((0..m - 1).map(|i| last.arg(i).clone()));
            let next = last.arg(m - 1).clone();
            if next.id() != Some(TUPLE) || parts.len() >= n {
                parts.push(next);
                break;
            }
            last = next;
        }
        if parts.len() >= n || parts.last().is_some_and(|t| t.id().is_none()) {
            self.parts += n - 1;
            for i in 0..n {
                self.todo.push(Todo::Value(slot(w, i), Rc::new(parts.get(i).cloned().unwrap_or(Ty::Unknown))));
            }
        } else {
            let k = parts.len();
            self.parts += k - 1;
            for (i, p) in parts.into_iter().enumerate() {
                if i + 1 == k {
                    let rest = crate::ops::ck_tuple_rest(w, i as W);
                    self.held.push(rest);
                    self.todo.push(Todo::Value(rest, Rc::new(p)));
                } else {
                    self.todo.push(Todo::Value(slot(w, i), Rc::new(p)));
                }
            }
        }
    }
}

/// Field `k`'s type, of a value of type `ty` made by constructor `ci`
/// whose fields before it are `before` (borrowed).
fn field_ty(ty: &Rc<Ty>, ci: &crate::prog::ConInfo, k: usize, before: &[W], held: &mut Vec<W>) -> Rc<Ty> {
    match ci.templates.get(k) {
        Some(Template::Fn(f)) => {
            let targs = (0..ci.np).map(|j| ty.arg(j).to_arg()).collect();
            let d = crate::prog::field_type(*f, targs, before);
            held.push(d);
            Rc::new(Ty::of_word(d))
        }
        Some(t) => Rc::new(t.at(ty).into_owned()),
        None => Rc::new(Ty::Unknown),
    }
}
