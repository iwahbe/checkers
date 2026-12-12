//! Builtins of multisets (`std.collection.bag`).

#[allow(unused_imports)]
use super::*;
use std::cmp::Ordering;

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.collection.bag.count", "ckb_bag_count", ckb_bag_count),
    ("std.collection.bag.sum", "ckb_bag_sum", ckb_bag_sum),
    ("std.collection.bag.empty", "ckb_bag_empty", ckb_bag_empty),
    ("std.collection.bag.add", "ckb_bag_add", ckb_bag_add),
];

/// `a`'s place among `b`'s: the runtime error `==` would give if they
/// can't be compared.
fn order(a: W, b: W) -> Ordering {
    match crate::ops::order(a, b) {
        Ok(o) => o,
        Err(what) => error(NO_OWNER, &format!("`==` can't compare {what}")),
    }
}

/// Entries sorted by `ops::order`, with equal values merged.
fn merged(mut es: Vec<crate::obj::BagEntry>) -> W {
    // Stable: of equal values, the first kept.
    es.sort_by(|x, y| order(x.value, y.value));
    let mut out: Vec<crate::obj::BagEntry> = Vec::with_capacity(es.len());
    for e in es {
        match out.last_mut() {
            Some(l) if order(l.value, e.value) == Ordering::Equal => l.count += e.count,
            _ => out.push(e),
        }
    }
    new_obj(Obj::Bag(out))
}

// The bag of no values.
builtin!(ckb_bag_empty, |_a| new_obj(Obj::Bag(Vec::new())));

// `add x b`: `b` with one more `x`, kept in order. Called through its
// wrapper, which owns its arguments (`OWNING`): a bag nothing else refers
// to is updated in place, so `of` builds a sequence's bag in one bag.
builtin!(ckb_bag_add, |a| {
    let (x, b) = (a[0], a[1]);
    let Some(Obj::Bag(bag)) = obj(b) else { bug("`bag.add` needs a bag") };
    let at = bag.binary_search_by(|e| order(e.value, x));
    if unique(b) {
        // Only this reference: no one sees the bag change.
        let Some(Obj::Bag(bag)) = (unsafe { obj_mut(b) }) else { unreachable!() };
        match at {
            Ok(i) => bag[i].count += 1,
            Err(i) => bag.insert(i, crate::obj::BagEntry { value: dup(x), count: 1 }),
        }
        return dup(b);
    }
    let mut out = bag.clone();
    match at {
        Ok(i) => out[i].count += 1,
        Err(i) => out.insert(i, crate::obj::BagEntry { value: dup(x), count: 1 }),
    }
    new_obj(Obj::Bag(out))
});

builtin!(ckb_bag_count, |a| match obj(a[1]) {
    Some(Obj::Bag(bag)) => nat(bag.binary_search_by(|e| order(e.value, a[0])).map_or(0, |i| bag[i].count)),
    _ => bug("`bag.count` needs a bag"),
});

builtin!(ckb_bag_sum, |a| match (obj(a[0]), obj(a[1])) {
    (Some(Obj::Bag(x)), Some(Obj::Bag(y))) => merged(x.iter().chain(y.iter()).cloned().collect()),
    _ => bug("`bag.sum` needs bags"),
});
