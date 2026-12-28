//! Values known at compile time (§8.9) as graphs: every value is a node of
//! a flat table, its parts nodes before it, equal parts one node
//! (hash-consed). A value of any depth is walked by a loop over the table
//! or an explicit stack, never by recursion, so building, hashing,
//! comparing and showing one takes stack independent of its depth.
//!
//! A known value is a term (`Tm::Known`) and a value (`Val::Known`) of
//! the type checker; matching on one, or reading its field, takes it
//! apart one level at a time (`core::force_meta`). Staging gets them from
//! native code (`native::eval::Evaluator::reify_as`), and native code lays
//! them out as static data (`native::codegen`).

use crate::core::{ConId, Globals, Icit, Lit};
use num_bigint::BigInt;
use std::collections::HashMap;
use std::hash::Hasher;
use std::rc::Rc;
use std::sync::Arc;

/// A fast hasher for the tables of graphs (FxHash's multiply and rotate):
/// deterministic, and much quicker than SipHash on the small keys
/// hash-consing a million nodes looks up.
#[derive(Default, Clone, Copy)]
pub struct Fx(u64);

impl Hasher for Fx {
    fn write(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks::<8>();
        for c in words {
            self.write_u64(u64::from_le_bytes(*c));
        }
        for b in rest {
            self.write_u64(*b as u64);
        }
    }

    fn write_u8(&mut self, n: u8) {
        self.write_u64(n as u64)
    }

    fn write_u32(&mut self, n: u32) {
        self.write_u64(n as u64)
    }

    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64)
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }

    /// The state mixed so that every bit of it reaches the low bits, which
    /// a hash table indexes by: a multiplication carries a word's low bits
    /// only upwards, so keys differing only in their high bits (a node's
    /// fields written as one word, its last field's id in the high half)
    /// would all fall in one bucket (murmur3's final mix).
    fn finish(&self) -> u64 {
        let mut x = self.0;
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
        x ^= x >> 33;
        x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        x ^ (x >> 33)
    }
}

/// A map hashed by `Fx`.
pub type FxMap<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<Fx>>;

/// A 128-bit hash of a value's description: what tells values apart
/// across graphs, and what names a value in keys (static data, staging's
/// expansions, specializations), so different descriptions must not hash
/// alike. Two SipHash-1-3 runs over the description, each after a byte of
/// its own: SipHash mixes every bit of each word it reads into its whole
/// state, so no change to a description cancels another (`Fx` is linear
/// in a word's top bit: flipping bit 63 of one word and bit 4 of the next
/// gives its state back, and two seeds of it differ in nothing that
/// changes that).
pub fn hash128(f: impl Fn(&mut dyn Hasher)) -> u128 {
    let run = |lane: u8| {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        h.write_u8(lane);
        f(&mut h);
        h.finish()
    };
    (run(0) as u128) << 64 | run(1) as u128
}

/// A graph of hash-consed values (`Known`, native code's `Static`), which
/// `Names` names exactly.
pub trait Graph: Send + Sync + 'static {
    /// The hash of node `id`'s value.
    fn hash_of(&self, id: u32) -> u128;
    /// How many nodes it has: never more once it is shared (in an `Arc`).
    fn size(&self) -> usize;
    /// Node `id`'s parts: nodes before it.
    fn parts(&self, id: u32) -> &[u32];
    /// Are node `x` of `a` and node `y` of `b` alike but for their parts
    /// (the same constructor of as many parts, or the same leaf)?
    fn alike(a: &Self, x: u32, b: &Self, y: u32) -> bool;
    /// The names of its nodes found already.
    fn memo(&self) -> &Memo;
}

/// The names of a graph's nodes found already (`Names::name`), each
/// node's index (`Name::index`), `NONE` until found: a copy of a graph
/// starts with none.
#[derive(Default)]
pub struct Memo(std::sync::OnceLock<Box<[std::sync::atomic::AtomicU32]>>, std::sync::OnceLock<u32>);

impl Memo {
    const NONE: u32 = u32::MAX;

    fn slots(&self, len: usize) -> &[std::sync::atomic::AtomicU32] {
        self.0.get_or_init(|| (0..len).map(|_| std::sync::atomic::AtomicU32::new(Memo::NONE)).collect())
    }

    fn get(slots: &[std::sync::atomic::AtomicU32], x: u32) -> Option<u32> {
        let i = slots[x as usize].load(std::sync::atomic::Ordering::Acquire);
        (i != Memo::NONE).then_some(i)
    }
}

impl Clone for Memo {
    fn clone(&self) -> Memo {
        Memo::default()
    }
}

/// A value's name: equal values have one, different values different
/// ones (§8.9), so a key may hold it in a value's place. Its hash, and
/// which of the different values with that hash it is, in the order they
/// were first named: `0` unless two different values hash alike, so a
/// name is shown as its hash alone.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Name {
    pub hash: u128,
    pub index: u32,
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:032x}", self.hash)?;
        if self.index > 0 {
            write!(f, ".{}", self.index)?;
        }
        Ok(())
    }
}

/// The values of one kind of graph named so far: by hash, each different
/// value with it (a graph and its node, kept so a value named again is
/// compared with it, never with a hash alone).
pub struct Names<G>(std::sync::LazyLock<std::sync::Mutex<NameTable<G>>>);

/// Each hash's different values: the first
/// (`Name::index` 0), and any others (two values hashing alike: rare).
/// A value is a graph's number in `graphs` (`Memo`'s second part) and its
/// node.
struct NameTable<G> {
    graphs: Vec<Arc<G>>,
    first: FxMap<u128, (u32, u32)>,
    others: FxMap<u128, Vec<(u32, u32)>>,
}

impl<G> Default for NameTable<G> {
    fn default() -> NameTable<G> {
        NameTable { graphs: Vec::new(), first: FxMap::default(), others: FxMap::default() }
    }
}

impl<G: Graph> Default for Names<G> {
    fn default() -> Names<G> {
        Names::new()
    }
}

impl<G: Graph> Names<G> {
    pub const fn new() -> Names<G> {
        Names(std::sync::LazyLock::new(Default::default))
    }

    /// The name of node `id` of `g`: the hash picks the values it may be,
    /// and comparing the values says which. A value whose hash no other
    /// has yet is named without looking at it; one compared with another
    /// of its hash is compared once, parts already named by name, and its
    /// parts are named with it, so naming each node of a value takes each
    /// node once. Loops, never recursion: any depth takes the same stack.
    pub fn name(&self, g: &Arc<G>, id: u32) -> Name {
        let hash = g.hash_of(id);
        if let Some(index) = Memo::get(g.memo().slots(g.size()), id) {
            return Name { hash, index };
        }
        let mut table = self.0.lock().unwrap();
        let index = Self::name_in(&mut table, g, id);
        Name { hash, index }
    }

    /// `name`'s index, the table held.
    fn name_in(table: &mut NameTable<G>, g: &Arc<G>, x: u32) -> u32 {
        let slots = g.memo().slots(g.size());
        if let Some(index) = Memo::get(slots, x) {
            return index;
        }
        let hash = g.hash_of(x);
        // The common case: the first value of this hash, its parts and
        // `x`'s named: compared one level down.
        if let Some(&(h, y)) = table.first.get(&hash) {
            let h = &table.graphs[h as usize];
            let (hs, gs) = (h.memo().slots(h.size()), slots);
            let named = |a: &G, sa: &[std::sync::atomic::AtomicU32], b: u32| a.parts(b).iter().all(|&p| Memo::get(sa, p).is_some());
            if named(h, hs, y) && named(g, gs, x) {
                let same = G::alike(h, y, g, x) && h.parts(y).iter().zip(g.parts(x)).all(|(&q, &p)| h.hash_of(q) == g.hash_of(p) && Memo::get(hs, q) == Memo::get(gs, p));
                if same {
                    slots[x as usize].store(0, std::sync::atomic::Ordering::Release);
                    hs[y as usize].store(0, std::sync::atomic::Ordering::Release);
                    return 0;
                }
                if !table.others.contains_key(&hash) {
                    return Self::add(table, g, x, hash, false);
                }
            }
        } else {
            return Self::add(table, g, x, hash, true);
        }
        let candidates: Vec<(u32, u32)> = table.first.get(&hash).into_iter().chain(table.others.get(&hash).into_iter().flatten()).copied().collect();
        for (k, &(h, y)) in candidates.iter().enumerate() {
            let h = table.graphs[h as usize].clone();
            if let Some(pairs) = Self::equal(&h, y, g, x) {
                let index = k as u32;
                slots[x as usize].store(index, std::sync::atomic::Ordering::Release);
                // The parts compared are equal too: named, parts first, each
                // compared with its parts named.
                for (y1, x1) in pairs {
                    let i = Self::name_in(table, g, x1);
                    h.memo().slots(h.size())[y1 as usize].store(i, std::sync::atomic::Ordering::Release);
                }
                return index;
            }
        }
        Self::add(table, g, x, hash, candidates.is_empty())
    }

    /// Node `x` of `g`, a value no other in the table is, added to it
    /// (`first`: no other has its hash): its index.
    fn add(table: &mut NameTable<G>, g: &Arc<G>, x: u32, hash: u128, first: bool) -> u32 {
        let n = *g.memo().1.get_or_init(|| {
            table.graphs.push(g.clone());
            table.graphs.len() as u32 - 1
        });
        let index = if first {
            table.first.insert(hash, (n, x));
            0
        } else {
            let others = table.others.entry(hash).or_default();
            others.push((n, x));
            others.len() as u32
        };
        g.memo().slots(g.size())[x as usize].store(index, std::sync::atomic::Ordering::Release);
        index
    }

    /// Whether node `y` of `h` and node `x` of `g` are the same value; if
    /// they are, the pairs of their parts compared that `h` or `g` hasn't
    /// named, parts first. Two named nodes are compared by name.
    fn equal(h: &G, y: u32, g: &G, x: u32) -> Option<Vec<(u32, u32)>> {
        let (hs, gs) = (h.memo().slots(h.size()), g.memo().slots(g.size()));
        let mut seen: std::collections::HashSet<(u32, u32), std::hash::BuildHasherDefault<Fx>> = Default::default();
        let mut pairs = Vec::new();
        let mut todo = vec![(y, x)];
        while let Some((y, x)) = todo.pop() {
            if h.hash_of(y) != g.hash_of(x) {
                return None;
            }
            if !seen.insert((y, x)) {
                continue;
            }
            match (Memo::get(hs, y), Memo::get(gs, x)) {
                (Some(a), Some(b)) if a == b => continue,
                (Some(_), Some(_)) => return None,
                _ => {}
            }
            if !G::alike(h, y, g, x) {
                return None;
            }
            todo.extend(h.parts(y).iter().copied().zip(g.parts(x).iter().copied()));
            pairs.push((y, x));
        }
        // Parts first: a part's id is below its holder's.
        pairs.sort_unstable_by_key(|&(_, x)| x);
        pairs.retain(|&(y1, x1)| Memo::get(hs, y1).is_none() || Memo::get(gs, x1).is_none());
        Some(pairs)
    }
}

static KNOWN_NAMES: Names<Known> = Names::new();

impl Graph for Known {
    fn hash_of(&self, id: u32) -> u128 {
        self.hashes[id as usize]
    }

    fn size(&self) -> usize {
        self.nodes.len()
    }

    fn parts(&self, id: u32) -> &[u32] {
        self.node(id).parts()
    }

    fn alike(a: &Known, x: u32, b: &Known, y: u32) -> bool {
        match (a.node(x), b.node(y)) {
            (Node::Con(c, xs), Node::Con(d, ys)) => c == d && xs.len() == ys.len(),
            (Node::Tuple(xs), Node::Tuple(ys)) | (Node::Pap(xs), Node::Pap(ys)) | (Node::Size(xs), Node::Size(ys)) => xs.len() == ys.len(),
            (Node::Array(l, xs), Node::Array(k, ys)) => l == k && xs.len() == ys.len(),
            (m, n) => m.parts().is_empty() && m == n,
        }
    }

    fn memo(&self) -> &Memo {
        &self.names
    }
}

/// A node: a value whose parts are earlier nodes of the same graph.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    Int(i128),
    /// An integer outside `i128`'s range (never one inside it).
    Big(BigInt),
    Str(Box<str>),
    Bytes(Box<[u8]>),
    /// `()`, or an erased part (a type, a proof, a `ghost` field).
    Unit,
    /// A constructor applied to its fields (not its type's parameters).
    Con(ConId, Box<[u32]>),
    Tuple(Box<[u32]>),
    /// An array (not of `U8`s: those are `Bytes`), its elements stored by
    /// `layout` (`checkers_rt::array::Layout`'s code).
    Array(u8, Box<[u32]>),
    /// A definition's function, a constructor's, or a lambda's code, as a
    /// value (with no arguments yet). A lambda's closure holding captured
    /// values is its code given them (`Pap`).
    Closure(Code),
    /// A function given some of its arguments: the function's node, then
    /// the arguments'.
    Pap(Box<[u32]>),
    /// A size (§5.3): its parts' node, then its numbers'.
    Size(Box<[u32]>),
    /// An erased value where no type says so (an argument a partial
    /// application holds): the word 0, not `()`'s.
    Erased,
}

/// The code a known closure runs: what names it in every program.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Code {
    Def(crate::core::DefId),
    Con(ConId),
    /// A lambda's, closed: the values it captured are its first parameters.
    Lam(Arc<crate::native::lower::LamCode>),
}

impl Node {
    /// The node's parts.
    pub fn parts(&self) -> &[u32] {
        match self {
            Node::Con(_, xs) | Node::Tuple(xs) | Node::Array(_, xs) | Node::Pap(xs) | Node::Size(xs) => xs,
            _ => &[],
        }
    }
}

/// A graph of nodes; a value is a graph and one of its nodes.
pub struct Known {
    nodes: Vec<Node>,
    /// Each node's hash, of its value (not of its position): equal values
    /// in different graphs hash alike.
    hashes: Vec<u128>,
    names: Memo,
}

impl Known {
    pub fn node(&self, id: u32) -> &Node {
        &self.nodes[id as usize]
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    /// The hash of node `id`'s value.
    pub fn hash_of(&self, id: u32) -> u128 {
        self.hashes[id as usize]
    }

    /// A graph of one literal.
    pub fn of_lit(l: &Lit) -> (Arc<Known>, u32) {
        let mut b = Builder::default();
        let id = b.lit(l);
        (Arc::new(b.finish()), id)
    }

    /// The nodes `id` reaches, itself included, parts first (in the
    /// table's order).
    pub fn reachable(&self, id: u32) -> Vec<u32> {
        let mut seen = vec![false; id as usize + 1];
        seen[id as usize] = true;
        let mut todo = vec![id];
        while let Some(x) = todo.pop() {
            for &p in self.node(x).parts() {
                if !seen[p as usize] {
                    seen[p as usize] = true;
                    todo.push(p);
                }
            }
        }
        (0..=id).filter(|x| seen[*x as usize]).collect()
    }

    /// Are node `x` of `a` and node `y` of `b` the same value?
    pub fn same(a: &Known, x: u32, b: &Known, y: u32) -> bool {
        if std::ptr::eq(a, b) {
            // One graph: equal values are one node.
            return x == y;
        }
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![(x, y)];
        while let Some((x, y)) = todo.pop() {
            if a.hash_of(x) != b.hash_of(y) {
                return false;
            }
            if !seen.insert((x, y)) {
                continue;
            }
            let (m, n) = (a.node(x), b.node(y));
            match (m, n) {
                (Node::Con(c, xs), Node::Con(d, ys)) if c == d && xs.len() == ys.len() => todo.extend(xs.iter().copied().zip(ys.iter().copied())),
                (Node::Tuple(xs), Node::Tuple(ys)) if xs.len() == ys.len() => todo.extend(xs.iter().copied().zip(ys.iter().copied())),
                (Node::Array(l, xs), Node::Array(k, ys)) if l == k && xs.len() == ys.len() => todo.extend(xs.iter().copied().zip(ys.iter().copied())),
                (Node::Pap(xs), Node::Pap(ys)) if xs.len() == ys.len() => todo.extend(xs.iter().copied().zip(ys.iter().copied())),
                (Node::Size(xs), Node::Size(ys)) => todo.extend(xs.iter().copied().zip(ys.iter().copied())),
                (Node::Con(..), _) | (Node::Tuple(_), _) | (Node::Array(..), _) | (Node::Pap(_), _) | (Node::Size(_), _) => return false,
                _ if m != n => return false,
                _ => {}
            }
        }
        true
    }

    /// Node `id` as a literal, if it is one.
    pub fn lit(&self, id: u32) -> Option<Lit> {
        Some(match self.node(id) {
            Node::Int(n) => Lit::Num(*n),
            Node::Big(n) => Lit::Big(Rc::new(n.clone())),
            Node::Str(s) => Lit::Str(Rc::from(&**s)),
            Node::Bytes(b) => Lit::Bytes(Rc::from(&**b)),
            _ => return None,
        })
    }

    /// The elements of node `id` when it is a whole list, `Cons`es ending
    /// in `Nil`.
    fn list_items(&self, g: &Globals, mut id: u32) -> Option<Vec<u32>> {
        let (cons, nil) = (g.well_known.cons?, g.well_known.nil?);
        let mut items = Vec::new();
        loop {
            match self.node(id) {
                Node::Con(c, xs) if *c == cons && xs.len() == 2 => {
                    items.push(xs[0]);
                    id = xs[1];
                }
                Node::Con(c, _) if *c == nil => return Some(items),
                _ => return None,
            }
        }
    }

    /// Node `id` shown as the type checker shows the term it is
    /// (`core::show`), at precedence `p`. Iterative: a value of any depth.
    pub fn show(&self, g: &Globals, id: u32, p: u8) -> String {
        enum Task<'a> {
            Text(&'a str),
            Owned(String),
            Node(u32, u8),
        }
        let mut out = String::new();
        let mut todo = vec![Task::Node(id, p)];
        while let Some(t) = todo.pop() {
            let (id, p) = match t {
                Task::Text(s) => {
                    out.push_str(s);
                    continue;
                }
                Task::Owned(s) => {
                    out.push_str(&s);
                    continue;
                }
                Task::Node(id, p) => (id, p),
            };
            match self.node(id) {
                Node::Int(n) => out.push_str(&n.to_string()),
                Node::Big(n) => out.push_str(&n.to_string()),
                Node::Str(s) => out.push_str(&format!("{s:?}")),
                Node::Bytes(b) => out.push_str(&checkers_rt::ops::show_bytes(b)),
                Node::Unit | Node::Erased => out.push_str("()"),
                Node::Size(_) => out.push_str("<size>"),
                Node::Closure(Code::Def(d)) => out.push_str(&g.defs[d.0 as usize].name),
                Node::Closure(Code::Con(c)) => out.push_str(&g.cons[c.0 as usize].name),
                // A lambda: its code, the values it captured put in.
                Node::Closure(Code::Lam(code)) => out.push_str(&crate::native::ir::show_code(g, &code.ir, &mut Vec::new(), p)),
                Node::Pap(xs) if matches!(self.node(xs[0]), Node::Closure(Code::Lam(c)) if xs.len() - 1 <= c.captured) => {
                    let Node::Closure(Code::Lam(code)) = self.node(xs[0]) else { unreachable!() };
                    let mut names: Vec<String> = xs[1..].iter().map(|x| self.show(g, *x, 2)).collect();
                    let mut body: &crate::native::ir::Ir = &code.ir;
                    for _ in 1..xs.len() {
                        let crate::native::ir::Ir::Lam(_, b) = body else { unreachable!("a lambda per captured value") };
                        body = b;
                    }
                    out.push_str(&crate::native::ir::show_code(g, body, &mut names, p));
                }
                Node::Pap(xs) => {
                    let mut parts = Vec::new();
                    if p > 1 {
                        parts.push(Task::Text("("));
                    }
                    for (k, x) in xs.iter().enumerate() {
                        if k > 0 {
                            parts.push(Task::Text(" "));
                        }
                        parts.push(Task::Node(*x, 2));
                    }
                    if p > 1 {
                        parts.push(Task::Text(")"));
                    }
                    todo.extend(parts.into_iter().rev());
                }
                Node::Array(_, xs) => {
                    let mut parts = vec![Task::Text("[")];
                    for (k, x) in xs.iter().enumerate() {
                        if k > 0 {
                            parts.push(Task::Text(", "));
                        }
                        parts.push(Task::Node(*x, 0));
                    }
                    parts.push(Task::Text("]"));
                    todo.extend(parts.into_iter().rev());
                }
                Node::Tuple(xs) => {
                    // Pushed last first.
                    let mut parts = vec![Task::Text("(")];
                    for (k, x) in xs.iter().enumerate() {
                        if k > 0 {
                            parts.push(Task::Text(", "));
                        }
                        parts.push(Task::Node(*x, 0));
                    }
                    parts.push(Task::Text(")"));
                    todo.extend(parts.into_iter().rev());
                }
                Node::Con(c, xs) => {
                    let ci = &g.cons[c.0 as usize];
                    let mut parts = Vec::new();
                    if let Some(items) = self.list_items(g, id) {
                        // A whole list, as written: `[1, 2]` (§11).
                        parts.push(Task::Text("["));
                        for (k, x) in items.into_iter().enumerate() {
                            if k > 0 {
                                parts.push(Task::Text(", "));
                            }
                            parts.push(Task::Node(x, 0));
                        }
                        parts.push(Task::Text("]"));
                    } else if Some(*c) == g.well_known.cons && xs.len() == 2 {
                        if p > 0 {
                            parts.push(Task::Text("("));
                        }
                        parts.extend([Task::Node(xs[0], 3), Task::Text(" :: "), Task::Node(xs[1], 1)]);
                        if p > 0 {
                            parts.push(Task::Text(")"));
                        }
                    } else {
                        let explicit: Vec<u32> = xs.iter().zip(&ci.fields).filter(|(_, f)| f.2 == Icit::Expl).map(|(x, _)| *x).collect();
                        if explicit.is_empty() {
                            out.push_str(if Some(*c) == g.well_known.nil { "[]" } else { &ci.name });
                            continue;
                        }
                        if p > 1 {
                            parts.push(Task::Text("("));
                        }
                        parts.push(Task::Owned(ci.name.to_string()));
                        for x in explicit {
                            parts.push(Task::Text(" "));
                            parts.push(Task::Node(x, 2));
                        }
                        if p > 1 {
                            parts.push(Task::Text(")"));
                        }
                    }
                    todo.extend(parts.into_iter().rev());
                }
            }
        }
        out
    }
}

/// A known value: a graph and one of its nodes. Shown for debugging (and
/// in keys made from terms' `Debug` form) by its name, so equal values
/// print alike and different values differently, and a value of any size
/// in a few characters.
#[derive(Clone)]
pub struct Value {
    pub graph: Arc<Known>,
    pub id: u32,
}

impl Value {
    pub fn new(graph: Arc<Known>, id: u32) -> Value {
        Value { graph, id }
    }

    pub fn node(&self) -> &Node {
        self.graph.node(self.id)
    }

    /// Its part `id` (a node of the same graph).
    pub fn at(&self, id: u32) -> Value {
        Value { graph: self.graph.clone(), id }
    }

    pub fn same(&self, other: &Value) -> bool {
        Known::same(&self.graph, self.id, &other.graph, other.id)
    }

    pub fn lit(&self) -> Option<Lit> {
        self.graph.lit(self.id)
    }

    pub fn hash(&self) -> u128 {
        self.graph.hash_of(self.id)
    }

    /// Its name: one for equal values, different for different ones.
    pub fn name(&self) -> Name {
        KNOWN_NAMES.name(&self.graph, self.id)
    }

    pub fn show(&self, g: &Globals, p: u8) -> String {
        self.graph.show(g, self.id, p)
    }

    /// Whether `f` holds of a constructor in this value.
    pub fn any_con(&self, mut f: impl FnMut(ConId) -> bool) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![self.id];
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            let n = self.graph.node(x);
            if let Node::Con(c, _) = n {
                if f(*c) {
                    return true;
                }
            }
            todo.extend_from_slice(n.parts());
        }
        false
    }
}

impl std::fmt::Debug for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Known#{}", self.name())
    }
}

impl std::fmt::Debug for Known {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Known({} nodes)", self.nodes.len())
    }
}

/// Builds a graph, node by node, parts first: a node equal to one already
/// added is that one.
#[derive(Default)]
pub struct Builder {
    nodes: Vec<Node>,
    ids: FxMap<Node, u32>,
}

impl Builder {
    pub fn add(&mut self, n: Node) -> u32 {
        debug_assert!(n.parts().iter().all(|&p| (p as usize) < self.nodes.len()));
        if let Some(&id) = self.ids.get(&n) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(n.clone());
        self.ids.insert(n, id);
        id
    }

    pub fn lit(&mut self, l: &Lit) -> u32 {
        self.add(match l {
            Lit::Num(n) => Node::Int(*n),
            Lit::Big(n) => Node::Big((**n).clone()),
            Lit::Str(s) => Node::Str(Box::from(&**s)),
            Lit::Bytes(b) => Node::Bytes(Box::from(&**b)),
        })
    }

    pub fn finish(self) -> Known {
        let mut hashes: Vec<u128> = Vec::with_capacity(self.nodes.len());
        for n in &self.nodes {
            let v = hash128(|s: &mut dyn Hasher| match n {
                Node::Con(c, xs) => {
                    s.write_u8(0);
                    s.write_u32(c.0);
                    for x in xs.iter() {
                        s.write(&hashes[*x as usize].to_le_bytes());
                    }
                }
                Node::Tuple(xs) => {
                    s.write_u8(1);
                    for x in xs.iter() {
                        s.write(&hashes[*x as usize].to_le_bytes());
                    }
                }
                Node::Int(n) => {
                    s.write_u8(2);
                    s.write(&n.to_le_bytes());
                }
                Node::Big(n) => {
                    s.write_u8(3);
                    s.write(&n.to_signed_bytes_le());
                }
                Node::Str(t) => {
                    s.write_u8(4);
                    s.write_usize(t.len());
                    s.write(t.as_bytes());
                }
                Node::Bytes(b) => {
                    s.write_u8(5);
                    s.write_usize(b.len());
                    s.write(b);
                }
                Node::Unit => s.write_u8(6),
                Node::Erased => s.write_u8(8),
                Node::Closure(Code::Def(d)) => {
                    s.write_u8(9);
                    s.write_u32(d.0);
                }
                Node::Closure(Code::Con(c)) => {
                    s.write_u8(10);
                    s.write_u32(c.0);
                }
                Node::Closure(Code::Lam(code)) => {
                    s.write_u8(12);
                    s.write(&code.hash().to_le_bytes());
                }
                Node::Pap(xs) => {
                    s.write_u8(11);
                    s.write_usize(xs.len());
                    for x in xs.iter() {
                        s.write(&hashes[*x as usize].to_le_bytes());
                    }
                }
                Node::Size(xs) => {
                    s.write_u8(13);
                    for x in xs.iter() {
                        s.write(&hashes[*x as usize].to_le_bytes());
                    }
                }
                Node::Array(l, xs) => {
                    s.write_u8(7);
                    s.write_u8(*l);
                    s.write_usize(xs.len());
                    for x in xs.iter() {
                        s.write(&hashes[*x as usize].to_le_bytes());
                    }
                }
            });
            hashes.push(v);
        }
        Known { nodes: self.nodes, hashes, names: Memo::default() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A chain of `n` constructors around `Unit`, each holding its depth's
    /// parity: built bottom up, as `reify` builds one.
    fn chain(n: u32) -> (Arc<Known>, u32) {
        let mut b = Builder::default();
        let mut id = b.add(Node::Unit);
        for k in 0..n {
            let x = b.add(Node::Int((k % 2) as i128));
            id = b.add(Node::Con(ConId(1), Box::new([id, x])));
        }
        (Arc::new(b.finish()), id)
    }

    #[test]
    fn equal_parts_are_one_node() {
        let (k, _) = chain(1000);
        // `Unit`, the two numbers, and one node per link.
        assert_eq!(k.len(), 3 + 1000);
    }

    /// Numbers differing in bit 63 of one word and bit 4 of the next: a
    /// change a linear hash undoes.
    #[test]
    fn numbers_differing_across_words_hash_apart() {
        let x: i128 = 1 << 70;
        let y = x ^ (1 << 63) ^ (1 << 68);
        let hash = |n: Node| {
            let mut b = Builder::default();
            let id = b.add(n);
            b.finish().hash_of(id)
        };
        assert_ne!(hash(Node::Int(x)), hash(Node::Int(y)));
        assert_ne!(hash(Node::Big(BigInt::from(x) << 64)), hash(Node::Big(BigInt::from(y) << 64)));
    }

    /// A graph of numbers that all hash alike.
    struct Alike(Vec<i64>, Memo);

    impl Graph for Alike {
        fn hash_of(&self, _: u32) -> u128 {
            7
        }
        fn size(&self) -> usize {
            self.0.len()
        }
        fn parts(&self, _: u32) -> &[u32] {
            &[]
        }
        fn alike(a: &Alike, x: u32, b: &Alike, y: u32) -> bool {
            a.0[x as usize] == b.0[y as usize]
        }
        fn memo(&self) -> &Memo {
            &self.1
        }
    }

    /// Values that hash alike have names of their own; equal ones, in any
    /// graph, one name.
    #[test]
    fn names_compare_values_not_hashes() {
        static NAMES: Names<Alike> = Names::new();
        let a = Arc::new(Alike(vec![1, 2], Memo::default()));
        let b = Arc::new(Alike(vec![2, 3, 1], Memo::default()));
        let (one, two) = (NAMES.name(&a, 0), NAMES.name(&a, 1));
        assert_ne!(one, two);
        assert_eq!(NAMES.name(&b, 0), two);
        assert_eq!(NAMES.name(&b, 2), one);
        assert_eq!(NAMES.name(&a, 1), two);
        let three = NAMES.name(&b, 1);
        assert!(three != one && three != two);
        assert_eq!(format!("{one}"), format!("{:032x}", 7));
    }

    #[test]
    fn values_compare_across_graphs_at_any_depth() {
        let (a, x) = chain(1_000_000);
        let (b, y) = chain(1_000_000);
        let (c, z) = chain(999_999);
        assert_eq!(a.hash_of(x), b.hash_of(y));
        assert!(Known::same(&a, x, &b, y));
        assert!(!Known::same(&a, x, &c, z));
        assert_eq!(a.reachable(x).len(), a.len());
    }
}

/// Known values written and read back (`crate::persist`): a value holding
/// native code (a closure's) isn't.
mod kept {
    use super::*;
    use crate::persist::{Persist, R, W};
    use crate::{persist_enum, persist_struct};

    persist_struct!(Value { graph, id });

    impl Persist for Code {
        fn put(&self, w: &mut W) {
            match self {
                Code::Def(d) => {
                    w.u64(0);
                    d.put(w)
                }
                Code::Con(c) => {
                    w.u64(1);
                    c.put(w)
                }
                Code::Lam(_) => w.refuse("a known closure's native code"),
            }
        }
        fn get(r: &mut R) -> Option<Code> {
            match r.u64()? {
                0 => Some(Code::Def(Persist::get(r)?)),
                1 => Some(Code::Con(Persist::get(r)?)),
                _ => None,
            }
        }
    }

    persist_enum!(Node { Int(a), Big(a), Str(a), Bytes(a), Unit, Con(a, b), Tuple(a), Array(a, b), Closure(a), Pap(a), Erased, Size(a) });

    impl Persist for Known {
        fn put(&self, w: &mut W) {
            let Known { nodes, hashes, names: _ } = self;
            nodes.put(w);
            hashes.put(w);
        }
        fn get(r: &mut R) -> Option<Known> {
            let nodes: Vec<Node> = Persist::get(r)?;
            let hashes: Vec<u128> = Persist::get(r)?;
            (nodes.len() == hashes.len()).then(|| Known { nodes, hashes, names: Memo::default() })
        }
    }
}
