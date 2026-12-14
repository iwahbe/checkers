//! A value's size (SPEC §5.3): how many elements it holds, by its type's
//! descriptor. The prover reads the same definition; code can only compare
//! sizes, so this count is never seen.
//!
//! What is left to count is a list on the heap, not the stack: counting
//! takes stack independent of the value's shape and size (§13.3).

use crate::desc::{Template, Ty, TUPLE};
use crate::num::Num;
use crate::obj::*;
use crate::prog::{prog, TyKind};
use crate::word::*;
use std::rc::Rc;

/// The size of `w` (borrowed), a value of the type `ty` describes.
pub fn size(w: W, ty: &Ty) -> Num {
    let mut total = Num::S(0);
    let mut todo: Vec<(W, Rc<Ty>)> = vec![(w, Rc::new(ty.clone()))];
    // Descriptors computed for fields' types, dropped at the end.
    let mut held: Vec<W> = Vec::new();
    while let Some((w, ty)) = todo.pop() {
        let n = one(w, &ty, &mut todo, &mut held);
        total = total.add(&n);
    }
    for d in held {
        drop_w(d);
    }
    total
}

/// The size `w` counts itself, with what is still to be counted in it
/// pushed on `todo`.
fn one(w: W, ty: &Rc<Ty>, todo: &mut Vec<(W, Rc<Ty>)>, held: &mut Vec<W>) -> Num {
    // A number (an `Int`, its refinements, a size): its absolute value.
    if is_num(w) {
        let n = num_of(w);
        return if n.is_negative() { n.neg() } else { n };
    }
    // A constructor without fields, a type, a proof, `()`, a capability.
    if !is_ptr(w) {
        return Num::S(0);
    }
    let pg = prog();
    let Some(id) = ty.id() else { return Num::S(0) };
    if id == TUPLE {
        if is_kind(w, K_TUPLE) {
            tuple(w, ty, todo, held);
        }
        return Num::S(0);
    }
    let other = crate::prog::TyInfo::default();
    let info = pg.tys.get(id as usize).unwrap_or(&other);
    match info.kind {
        // A list's elements: its cells, each a list of its own type.
        TyKind::List => {
            let k = &pg.known;
            let mut l = w;
            let mut n = 0usize;
            while con_of(l).is_some_and(|c| Some(c) == k.cons) {
                n += 1;
                l = field(l, 1);
            }
            return Num::from(n);
        }
        TyKind::Array if crate::array::is_array(w) => return Num::from(crate::array::len(w)),
        TyKind::String if is_kind(w, K_BYTES) => return Num::from(str_of(w).chars().count()),
        TyKind::Array | TyKind::String => return Num::S(0),
        // Any other built-in type's values (a bag, an action): none.
        TyKind::Bag | TyKind::Action => return Num::S(0),
        TyKind::Size => {}
        TyKind::Other => {}
    }
    // Stored as its one kept field: its size is that field's.
    if let Some((c, k)) = info.unboxed {
        let ci = &pg.cons[c as usize];
        let fty = field_ty(ty, ci, k, &vec![ERASED; k], held);
        todo.push((w, fty));
        return Num::S(0);
    }
    // A plain product, flat (§14): its fields' sizes, its last field the
    // rest of the words where that is laid out in place. It holds no value
    // of its own type, so it is never a recursive type.
    if let Some(c) = info.flat.filter(|_| is_kind(w, K_TUPLE)) {
        let ci = &pg.cons[c as usize];
        let (nf, n) = (ci.arity - ci.np, nfields(w));
        if n < nf || nf == 0 {
            return Num::S(0);
        }
        for i in 0..nf {
            let fty = field_ty(ty, ci, i, &[], held);
            if i + 1 == nf && n > nf {
                let rest = crate::ops::ck_tuple_rest(w, i as W);
                held.push(rest);
                todo.push((rest, fty));
            } else {
                todo.push((slot(w, i), fty));
            }
        }
        return Num::S(0);
    }
    let Some(c) = con_of(w) else { return Num::S(0) };
    let ci = &pg.cons[c as usize];
    if ci.ty != Some(id) || is_nullary(w) {
        return Num::S(0);
    }
    let n = nfields(w);
    let counted = |i: usize| ci.counted.get(i).copied().unwrap_or(false);
    // A type with a field of the type itself counts the values of the type
    // below, through those fields; any other sums its fields' sizes.
    if pg.recursive(id) {
        let mut cells = 0usize;
        for i in (0..n).filter(|&i| counted(i) && ci.templates.get(i).is_some_and(|t| crate::prog::is_self(t, id, ci.np))) {
            cells += 1;
            todo.push((slot(w, i), ty.clone()));
        }
        return Num::from(cells);
    }
    for i in (0..n).filter(|&i| counted(i)) {
        let before: Vec<W> = (0..i).map(|j| slot(w, j)).collect();
        let fty = field_ty(ty, ci, i, &before, held);
        todo.push((slot(w, i), fty));
    }
    Num::S(0)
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

/// A tuple's parts, each with its type, pushed on `todo`: as the printer
/// reads them, a last component whose value is a tuple laid out in place.
fn tuple(w: W, ty: &Rc<Ty>, todo: &mut Vec<(W, Rc<Ty>)>, held: &mut Vec<W>) {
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
        for i in 0..n {
            todo.push((slot(w, i), Rc::new(parts.get(i).cloned().unwrap_or(Ty::Unknown))));
        }
    } else {
        let k = parts.len();
        for (i, p) in parts.into_iter().enumerate() {
            if i + 1 == k {
                let rest = crate::ops::ck_tuple_rest(w, i as W);
                held.push(rest);
                todo.push((rest, Rc::new(p)));
            } else {
                todo.push((slot(w, i), Rc::new(p)));
            }
        }
    }
}
