//! Builtins of multisets (`std.bag`).

#[allow(unused_imports)]
use super::*;
use std::cmp::Ordering;

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.bag.of", "ckb_bag_of", ckb_bag_of),
    ("std.bag.count", "ckb_bag_count", ckb_bag_count),
    ("std.bag.sum", "ckb_bag_sum", ckb_bag_sum),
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

// Each takes `Eq`'s dictionary first, which holds nothing.
builtin!(ckb_bag_of, |a| {
    merged(list_items(a[1]).into_iter().map(|v| crate::obj::BagEntry { value: dup(v), count: 1 }).collect())
});

builtin!(ckb_bag_count, |a| match obj(a[2]) {
    Some(Obj::Bag(bag)) => nat(bag.binary_search_by(|e| order(e.value, a[1])).map_or(0, |i| bag[i].count)),
    _ => bug("`bag.count` needs a bag"),
});

builtin!(ckb_bag_sum, |a| match (obj(a[1]), obj(a[2])) {
    (Some(Obj::Bag(x)), Some(Obj::Bag(y))) => merged(x.iter().chain(y.iter()).cloned().collect()),
    _ => bug("`bag.sum` needs bags"),
});
