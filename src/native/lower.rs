//! Closure conversion (#569, §14): erased code (`native::ir::Ir`,
//! curried and de Bruijn-indexed) becomes first-order functions over
//! numbered variables. Every lambda becomes a function taking its closure
//! (the environment) and its arguments; saturated calls of known functions
//! are direct. Arguments of primitives and builtins are atoms, so that the
//! reference-counting pass can treat them as borrowed.

use crate::core::{ConId, DefId, Globals, Mult, Tm};
use crate::native::ir::{Compiler, Ir, Lit as RtLit, Op};
use crate::range::Range;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

pub type V = u32;

#[derive(Clone)]
pub enum E {
    Var(V),
    Int(i64),
    Str(Arc<str>),
    Bytes(Arc<[u8]>),
    /// A value made only of literals, constructors and tuples: static data,
    /// laid out when the program is compiled rather than built each time it
    /// runs. A node of the graph.
    Static(Arc<Static>, u32),
    Erased,
    Unit,
    /// The value of a definition: its global closure, or a constant.
    Global(u32),
    /// A constructor used as a function: its global closure.
    ConFn(u32),
    Let(V, Box<E>, Box<E>),
    /// A saturated call of a known function.
    Call { f: u32, args: Vec<E>, tail: bool },
    /// Apply a function value.
    Apply { f: Box<E>, args: Vec<E>, tail: bool },
    MkClo { f: u32, captured: Vec<V> },
    /// `reuse`: memory of a value being dropped, to build in place (#567).
    Con { con: u32, fields: Vec<E>, reuse: Option<V> },
    Tuple(Vec<E>),
    /// An operation that borrows its (atomic) arguments; `drops` are
    /// dropped after it (filled in by the reference-counting pass).
    Borrow { op: BOp, args: Vec<E>, drops: Vec<V> },
    Case { scrut: V, arms: Vec<Arm>, lits: Vec<(E, E)>, default: Option<Box<E>> },
    /// `par`: closures taking `()`.
    Par(Vec<E>),
    Fail(&'static str),
    // Inserted by the reference-counting pass.
    Dup(V, Box<E>),
    Drop(V, Box<E>),
    /// `DropReuse(x, token, n, e)`: drop `x`, a constructor value with `n`
    /// fields; if it was the only reference, its memory becomes `token`
    /// (else `token` is 0).
    DropReuse(V, V, usize, Box<E>),
    /// Code of another definition (`Ir::At`): its runtime errors name that
    /// definition.
    At(u32, Box<E>),
    // Inserted by `unbox` (a value's parts returned in registers, §14).
    /// Several values at once, each owned: the parts of a constructor
    /// value that is never built. Only where the code's value goes to a
    /// `LetMulti` or is the result of a function returning several words.
    Multi(Vec<E>),
    /// `LetMulti(xs, a, b)`: bind the values `a` gives (`Multi`, or a call
    /// of a function returning several words) to `xs`, then `b`.
    LetMulti(Vec<V>, Box<E>, Box<E>),
}

/// A lambda's code as a known closure holds it (§8.9): closed, the values
/// it captured its first parameters, then its own. Its closure is this
/// code given the captured values (`known::Node::Pap`), or the code alone
/// if it captured none.
pub struct LamCode {
    /// `\c1 … cm x1 … xn -> body`.
    pub ir: Arc<Ir>,
    /// How many of its parameters are captured values (`m`).
    pub captured: usize,
    /// The code written exactly: equal texts, equal code.
    text: String,
    hash: u128,
}

impl LamCode {
    /// `ir` refers to definitions only, never to a program's copies,
    /// except in static data of that program's own code
    /// (`Lowerer::reported`).
    pub fn new(ir: Arc<Ir>, captured: usize) -> LamCode {
        let (text, hash) = code_text(&ir, captured);
        LamCode { ir, captured, text, hash }
    }

    pub fn hash(&self) -> u128 {
        self.hash
    }
}

/// Code as a lambda's code is written (`LamCode`), the first `captured` of
/// its parameters the values it captured: the text, and its hash.
pub fn code_text(ir: &Ir, captured: usize) -> (String, u128) {
    use crate::native::ir::Named;
    use std::fmt::Write;
    let mut text = format!("{captured} ");
    crate::native::ir::write_text(
        ir,
        &mut |n, out| {
            match n {
                Named::Def(d) => write!(out, "g{}", d.0).unwrap(),
                Named::Con(c) => write!(out, "{}", c.0).unwrap(),
                Named::Static(v, id) => write!(out, "#{}", Static::name(v, id)).unwrap(),
                Named::Owner(o) => write!(out, "{:?}", o.map(|d| d.0)).unwrap(),
            }
            Some(())
        },
        &mut text,
    )
    .expect("every part named");
    let hash = crate::known::hash128(|s: &mut dyn std::hash::Hasher| s.write(text.as_bytes()));
    (text, hash)
}

/// Code with each value in it that is known when compiling written as
/// static data reads back (`Static::ir`): a constructor of literals written
/// in code and the same value computed when compiling are one code. A
/// call's head is kept.
pub fn canonical(g: &Globals, ir: &Ir) -> Ir {
    let value = match ir {
        Ir::Con(_, xs) | Ir::Tuple(xs) => !xs.is_empty(),
        Ir::Lit(RtLit::Num(n)) => !checkers_rt::word::fits(*n),
        Ir::Lit(_) | Ir::Global(_) | Ir::ConFn(_) => true,
        _ => false,
    };
    if value && crate::native::fold::is_static(g, ir) {
        let mut s = Static::default();
        if let Some(id) = s.add_ir(ir) {
            return Static::ir(&Arc::new(s), id);
        }
    }
    match ir {
        Ir::Call(h, args) => {
            let h = if matches!(**h, Ir::Global(_) | Ir::ConFn(_)) { h.clone() } else { Arc::new(canonical(g, h)) };
            Ir::Call(h, args.iter().map(|a| Arc::new(canonical(g, a))).collect())
        }
        _ => ir.map_subterms(|x, _| canonical(g, x)),
    }
}

impl PartialEq for LamCode {
    fn eq(&self, other: &LamCode) -> bool {
        self.hash == other.hash && self.text == other.text
    }
}

impl Eq for LamCode {}

impl std::hash::Hash for LamCode {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u128(self.hash)
    }
}

impl std::fmt::Debug for LamCode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "LamCode#{:032x}", self.hash)
    }
}

/// Static data (`E::Static`, `Ir::Static`): values known when the program
/// is compiled, as a graph of the words and objects they are at run time,
/// each node's parts before it and equal nodes one (§8.9, §14). Code
/// generation lays a value out as immortal objects; every walk over one is
/// a loop over the table or an explicit stack, never recursion, so a value
/// of any depth takes the same stack.
#[derive(Clone, Default)]
pub struct Static {
    nodes: Vec<SNode>,
    /// Each node's hash, of its value: equal values in different graphs
    /// hash alike (code generation lays out each value once).
    hashes: Vec<u128>,
    ids: crate::known::FxMap<SNode, u32>,
    names: crate::known::Memo,
}

static STATIC_NAMES: crate::known::Names<Static> = crate::known::Names::new();

impl crate::known::Graph for Static {
    fn hash_of(&self, id: u32) -> u128 {
        self.hashes[id as usize]
    }

    fn size(&self) -> usize {
        self.nodes.len()
    }

    fn parts(&self, id: u32) -> &[u32] {
        self.node(id).parts()
    }

    fn alike(a: &Static, x: u32, b: &Static, y: u32) -> bool {
        match (a.node(x), b.node(y)) {
            (SNode::Obj { kind: k, tag: t, fields: xs }, SNode::Obj { kind: l, tag: u, fields: ys }) => k == l && t == u && xs.len() == ys.len(),
            (SNode::Array { layout: l, elems: xs }, SNode::Array { layout: k, elems: ys }) => l == k && xs.len() == ys.len(),
            (m, n) => m.parts().is_empty() && m == n,
        }
    }

    fn memo(&self) -> &crate::known::Memo {
        &self.names
    }
}

/// A node of static data.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum SNode {
    /// An immediate: a small integer, a constructor without fields, `()`
    /// or an erased value.
    Word(u64),
    /// An integer past a word's 63 bits (a `K_BIG` object).
    Big(num_bigint::BigInt),
    /// Bytes, or a string's bytes (a `K_BYTES` object).
    Bytes(Arc<[u8]>),
    /// A constructor (`K_CON`, its tag), a tuple (`K_TUPLE`), a size
    /// (`K_SIZE`, `Static::size`) or a partial application (`K_PAP`: the function, then the arguments given): its
    /// fields.
    Obj { kind: u64, tag: u64, fields: Box<[u32]> },
    /// An array (`K_ARRAY`) laid out by `layout`, a word per element or
    /// packed (each element then a number or `Bool`'s word).
    Array { layout: u8, elems: Box<[u32]> },
    /// A definition's function as a value: its global closure.
    Global(u32),
    /// A constructor's function as a value: its wrapper's global closure.
    ConFn(u32),
    /// A function of the program without free variables (a closed
    /// lambda), as a value: its global closure.
    Code(u32),
    /// A lambda's code known when compiling (`LamCode`), as a value: in
    /// erased code only, until closure conversion makes it a function
    /// (`Code`).
    Lam(Arc<LamCode>),
}

impl SNode {
    /// The nodes it points to (or packs).
    pub fn parts(&self) -> &[u32] {
        match self {
            SNode::Obj { fields, .. } => fields,
            SNode::Array { elems, .. } => elems,
            _ => &[],
        }
    }
}

impl Static {
    pub fn node(&self, id: u32) -> &SNode {
        &self.nodes[id as usize]
    }

    /// The integer at `id`, if it is one.
    pub fn int(&self, id: u32) -> Option<num_bigint::BigInt> {
        use checkers_rt::word as w;
        match self.node(id) {
            SNode::Word(x) if w::is_int(*x) => Some(num_bigint::BigInt::from(w::int_of(*x))),
            SNode::Big(n) => Some(n.clone()),
            _ => None,
        }
    }

    /// The integers a measure's component at `id` compares by, in order: an
    /// integer itself, a size's parts and then its numbers (§5.3), a
    /// tuple's components' each.
    pub fn ints(&self, id: u32) -> Option<Vec<num_bigint::BigInt>> {
        use checkers_rt::word as w;
        match self.node(id) {
            SNode::Obj { kind, fields, .. } if *kind == w::K_SIZE => fields[..2].iter().map(|f| self.int(*f)).collect(),
            SNode::Obj { kind, fields, .. } if *kind == w::K_TUPLE => {
                let mut out = Vec::new();
                for f in fields {
                    out.extend(self.ints(*f)?);
                }
                Some(out)
            }
            _ => Some(vec![self.int(id)?]),
        }
    }

    /// A size (§5.3) of the parts and the numbers at these nodes, laid out
    /// as at run time: with no array whose numbers are still to add.
    pub fn size(&mut self, parts: u32, numbers: u32) -> u32 {
        let pending = self.add(SNode::Word(checkers_rt::word::ERASED));
        self.add(SNode::Obj { kind: checkers_rt::word::K_SIZE, tag: 0, fields: [parts, numbers, pending].into() })
    }

    /// How large the value at `id` is (`spec::magnitude`): an integer's
    /// distance from zero, bytes' length, and any other value's nodes, as a
    /// tree (a part shared counts each time), and an array's or tuple's
    /// length, the same however the value is laid out.
    pub fn magnitude(&self, id: u32) -> num_bigint::BigInt {
        use num_traits::Signed;
        // Parts before the nodes holding them (`Static` adds them so), so
        // one pass over the nodes up to `id` counts each.
        let mut sizes: Vec<num_bigint::BigInt> = Vec::with_capacity(id as usize + 1);
        for x in 0..=id {
            let n = if let Some(n) = self.int(x) {
                n.abs()
            } else if let SNode::Bytes(b) = self.node(x) {
                num_bigint::BigInt::from(b.len())
            } else {
                let parts = self.node(x).parts();
                if parts.iter().any(|p| *p > x) {
                    return num_bigint::BigInt::from(self.nodes.len());
                }
                // One of zeros is as large as it is long.
                let own = match self.node(x) {
                    SNode::Array { elems, .. } => 1 + elems.len(),
                    SNode::Obj { kind, fields, .. } if *kind == checkers_rt::word::K_TUPLE => 1 + fields.len(),
                    _ => 1,
                };
                parts.iter().fold(num_bigint::BigInt::from(own), |a, p| a + &sizes[*p as usize])
            };
            sizes.push(n);
        }
        sizes.pop().unwrap_or_default()
    }

    /// The definitions whose functions the value at `id` holds, or whose
    /// code a lambda's it holds refers to; `None` if it holds a function
    /// of the program's first-order code.
    pub fn globals(&self, id: u32) -> Option<Vec<u32>> {
        let mut out = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![id];
        while let Some(n) = todo.pop() {
            if !seen.insert(n) {
                continue;
            }
            match self.node(n) {
                SNode::Global(d) => out.push(*d),
                SNode::Lam(code) => {
                    let mut gs = Vec::new();
                    crate::native::ir::globals_in(&code.ir, &mut gs);
                    out.extend(gs.iter().map(|d| d.0));
                }
                SNode::Code(_) => return None,
                node => todo.extend_from_slice(node.parts()),
            }
        }
        Some(out)
    }

    pub fn hash_of(&self, id: u32) -> u128 {
        self.hashes[id as usize]
    }

    /// The name of node `id` of `v`: one for equal values, different for
    /// different ones, so code generation lays out each value once and a
    /// key may hold it in the value's place.
    pub fn name(v: &Arc<Static>, id: u32) -> crate::known::Name {
        STATIC_NAMES.name(v, id)
    }

    /// Add a node whose fields are nodes already here; an equal node
    /// already here is that one.
    pub fn add(&mut self, n: SNode) -> u32 {
        if let Some(&id) = self.ids.get(&n) {
            return id;
        }
        let hash = crate::known::hash128(|s: &mut dyn std::hash::Hasher| match &n {
            SNode::Obj { kind, tag, fields } => {
                s.write_u8(0);
                s.write_u64(*kind);
                s.write_u64(*tag);
                for f in fields.iter() {
                    s.write(&self.hashes[*f as usize].to_le_bytes());
                }
            }
            SNode::Word(x) => {
                s.write_u8(1);
                s.write_u64(*x);
            }
            SNode::Global(d) => {
                s.write_u8(5);
                s.write_u32(*d);
            }
            SNode::ConFn(c) => {
                s.write_u8(6);
                s.write_u32(*c);
            }
            SNode::Code(f) => {
                s.write_u8(7);
                s.write_u32(*f);
            }
            SNode::Lam(code) => {
                s.write_u8(8);
                s.write(&code.hash().to_le_bytes());
            }
            SNode::Array { layout, elems } => {
                s.write_u8(4);
                s.write_u8(*layout);
                s.write_usize(elems.len());
                for f in elems.iter() {
                    s.write(&self.hashes[*f as usize].to_le_bytes());
                }
            }
            SNode::Big(b) => {
                s.write_u8(2);
                s.write(&b.to_signed_bytes_le());
            }
            SNode::Bytes(b) => {
                s.write_u8(3);
                s.write_usize(b.len());
                s.write(b);
            }
        });
        let id = self.nodes.len() as u32;
        self.nodes.push(n.clone());
        self.hashes.push(hash);
        self.ids.insert(n, id);
        id
    }

    /// The node of a word or a literal `e`, if it is one; or of a function
    /// value whose closure is static (`functions`: whether a definition's
    /// value is its function).
    fn leaf(&mut self, e: &E, functions: &dyn Fn(u32) -> bool) -> Option<u32> {
        use checkers_rt::word as w;
        Some(match e {
            E::Global(d) if functions(*d) => self.add(SNode::Global(*d)),
            E::ConFn(c) => self.add(SNode::ConFn(*c)),
            E::Int(n) => self.add(SNode::Word(w::mk_int(*n))),
            E::Str(s) => self.add(SNode::Bytes(Arc::from(s.as_bytes()))),
            E::Bytes(b) => self.add(SNode::Bytes(b.clone())),
            E::Erased => self.add(SNode::Word(w::ERASED)),
            E::Unit => self.add(SNode::Word(w::UNIT)),
            E::Con { con, fields, reuse: None } if fields.is_empty() => self.add(SNode::Word(w::nullary(*con))),
            _ => return None,
        })
    }

    /// Copy node `id` of `from`, and the nodes it reaches, here: its id here.
    pub fn import(&mut self, from: &Static, id: u32) -> u32 {
        let mut map: crate::known::FxMap<u32, u32> = Default::default();
        for x in from.reachable(id) {
            let n = match from.node(x) {
                SNode::Obj { kind, tag, fields } => SNode::Obj { kind: *kind, tag: *tag, fields: fields.iter().map(|f| map[f]).collect() },
                SNode::Array { layout, elems } => SNode::Array { layout: *layout, elems: elems.iter().map(|f| map[f]).collect() },
                n => n.clone(),
            };
            map.insert(x, self.add(n));
        }
        map[&id]
    }

    /// The nodes `id` reaches, itself included, parts first (in the
    /// table's order).
    pub fn reachable(&self, id: u32) -> Vec<u32> {
        let mut seen = vec![false; id as usize + 1];
        let mut todo = vec![id];
        seen[id as usize] = true;
        while let Some(x) = todo.pop() {
            for &f in self.node(x).parts() {
                if !seen[f as usize] {
                    seen[f as usize] = true;
                    todo.push(f);
                }
            }
        }
        (0..=id).filter(|x| seen[*x as usize]).collect()
    }

    /// A constructor or tuple whose fields are all words, literals or
    /// static data, as one value: static data too. The largest field's
    /// graph is grown, so a long list written out is built in linear time.
    pub fn fold(e: E, functions: &dyn Fn(u32) -> bool) -> E {
        let fields = match &e {
            E::Con { fields, reuse: None, .. } | E::Tuple(fields) if !fields.is_empty() => fields,
            _ => return e,
        };
        if !fields.iter().all(|f| matches!(f, E::Static(..)) || Static::default().leaf(f, functions).is_some()) {
            return e;
        }
        let (con, mut fields) = match e {
            E::Con { con, fields, .. } => (Some(con), fields),
            E::Tuple(xs) => (None, xs),
            _ => unreachable!(),
        };
        // The graph to grow: the largest field's.
        let big = fields.iter().enumerate().filter_map(|(k, f)| if let E::Static(g, _) = f { Some((g.nodes.len(), k)) } else { None }).max().map(|(_, k)| k);
        let mut graph = match big {
            Some(k) => match std::mem::replace(&mut fields[k], E::Unit) {
                E::Static(g, id) => {
                    fields[k] = E::Static(Arc::new(Static::default()), id);
                    Arc::try_unwrap(g).unwrap_or_else(|g| (*g).clone())
                }
                _ => unreachable!(),
            },
            None => Static::default(),
        };
        let ids: Vec<u32> = fields
            .iter()
            .enumerate()
            .map(|(k, f)| match f {
                E::Static(_, id) if Some(k) == big => *id,
                E::Static(g, id) => graph.import(g, *id),
                f => graph.leaf(f, functions).expect("a literal"),
            })
            .collect();
        let id = match con {
            Some(c) => graph.add(SNode::Obj { kind: checkers_rt::word::K_CON, tag: c as u64, fields: ids.into() }),
            None => graph.tuple(ids),
        };
        E::Static(Arc::new(graph), id)
    }

    /// Static code (`fold::is_static`) as a node here, as lowering lays it
    /// out.
    fn add_ir(&mut self, ir: &Ir) -> Option<u32> {
        use checkers_rt::word as w;
        Some(match ir {
            Ir::Lit(RtLit::Num(n)) if w::fits(*n) => self.add(SNode::Word(w::mk_int(*n as i64))),
            Ir::Lit(RtLit::Num(n)) => self.add(SNode::Big(num_bigint::BigInt::from(*n))),
            Ir::Lit(RtLit::Big(n)) => self.add(SNode::Big(n.parse().ok()?)),
            Ir::Lit(RtLit::Str(t)) => self.add(SNode::Bytes(Arc::from(t.as_bytes()))),
            Ir::Lit(RtLit::Bytes(b)) => self.add(SNode::Bytes(b.clone())),
            Ir::Erased => self.add(SNode::Word(w::ERASED)),
            Ir::Tuple(xs) if xs.is_empty() => self.add(SNode::Word(w::UNIT)),
            Ir::Con(c, xs) if xs.is_empty() => self.add(SNode::Word(w::nullary(c.0))),
            Ir::Con(c, xs) => {
                let fields = xs.iter().map(|x| self.add_ir(x)).collect::<Option<Box<[u32]>>>()?;
                self.add(SNode::Obj { kind: w::K_CON, tag: c.0 as u64, fields })
            }
            Ir::Tuple(xs) => {
                let ids = xs.iter().map(|x| self.add_ir(x)).collect::<Option<Vec<u32>>>()?;
                self.tuple(ids)
            }
            Ir::Static(v, id) => self.import(v, *id),
            Ir::Global(d) => self.add(SNode::Global(d.0)),
            Ir::ConFn(c) => self.add(SNode::ConFn(c.0)),
            Ir::At(_, x) => self.add_ir(x)?,
            _ => return None,
        })
    }

    /// A tuple of nodes: `(a, (b, c))` is `(a, b, c)` (#673).
    pub fn tuple(&mut self, mut ids: Vec<u32>) -> u32 {
        use checkers_rt::word as w;
        if let Some(&last) = ids.last() {
            if let SNode::Obj { kind, fields, .. } = self.node(last) {
                if *kind == w::K_TUPLE && fields.len() >= 2 {
                    let rest = fields.clone();
                    ids.pop();
                    ids.extend(rest.iter().copied());
                }
            }
        }
        self.add(SNode::Obj { kind: w::K_TUPLE, tag: 0, fields: ids.into() })
    }

    /// Node `id` as erased code (`Ir`): its word, or the static data.
    pub fn ir(this: &Arc<Static>, id: u32) -> Ir {
        use checkers_rt::word as w;
        match this.node(id) {
            SNode::Word(x) if *x == w::ERASED => Ir::Erased,
            SNode::Word(x) if *x == w::UNIT => Ir::Tuple(Vec::new()),
            SNode::Word(x) if w::is_int(*x) => Ir::Lit(RtLit::Num(w::int_of(*x) as i128)),
            SNode::Word(x) if *x & 7 == 2 => Ir::Con(ConId((*x >> 3) as u32), Vec::new()),
            _ => Ir::Static(this.clone(), id),
        }
    }

    /// A static constructor taken apart one level: its constructor and its
    /// fields as code.
    pub fn open_con(this: &Arc<Static>, id: u32) -> Option<(ConId, Vec<Arc<Ir>>)> {
        match this.node(id) {
            SNode::Obj { kind, tag, fields } if *kind == checkers_rt::word::K_CON => {
                Some((ConId(*tag as u32), fields.iter().map(|f| Arc::new(Static::ir(this, *f))).collect()))
            }
            _ => None,
        }
    }

    /// Node `id` as code: its word, or the static data.
    pub fn expr(this: &Arc<Static>, id: u32) -> E {
        use checkers_rt::word as w;
        match this.node(id) {
            SNode::Word(x) if *x == w::ERASED => E::Erased,
            SNode::Word(x) if *x == w::UNIT => E::Unit,
            SNode::Word(x) if w::is_int(*x) => E::Int(w::int_of(*x)),
            SNode::Word(x) if *x & 7 == 2 => E::Con { con: (*x >> 3) as u32, fields: Vec::new(), reuse: None },
            _ => E::Static(this.clone(), id),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum BOp {
    Prim(Op, bool),
    /// A builtin: its runtime symbol.
    Builtin(&'static str),
    Field(usize),
    Proj(usize),
    /// A tuple's component `i` and the rest after it (#673).
    ProjRest(usize),
    /// `[cell, i, x]`: store `x` in field `i` (an integer word) of a new
    /// constructor cell whose field `i` is empty, taking `x`'s reference;
    /// `x`, held by the field: the variable bound to it is borrowed, never
    /// duplicated or dropped (`f.dps` fills it in turn). Only the code
    /// `tailrec` writes fills a cell this way.
    SetField,
    /// `[s, acc]`: the accumulator of `f.acc` for `f xs ++ s` (§14),
    /// taken, with the piece `s` in front (`ck_concat_push`;
    /// `ck_concat_push_own` takes `s` where this is its last use), starting
    /// from the empty list: for a list, `s ++ acc`; for a string, bytes or
    /// array, the value so far reversed, `s`'s elements written after it
    /// last first, in place. Only the code `tailrec` writes accumulates
    /// this way.
    ConcatPush,
    /// `[x, acc]`: `x ++` what `ConcatPush` accumulated in `acc` (taken;
    /// `ck_concat_all`, or `ck_concat_all_own` taking `x`), each element
    /// copied once more at most.
    ConcatAll,
    /// `[acc, s]`: the accumulator of `f.acc` for `s ++ f xs` (§14), taken
    /// (its last use), with the piece `s` after it (`ck_concat_after`),
    /// starting from the empty list: for a string, bytes or array, the value
    /// so far, `acc ++ s`, appended in place; for a list, the pieces, the
    /// last first, `s :: acc`. Only the code `tailrec` writes accumulates
    /// this way.
    ConcatAfter,
    /// `[acc, x]`: what `ConcatAfter` accumulated in `acc` (taken) `++ x`
    /// (`ck_concat_after_all`), each piece copied at most once.
    ConcatAfterAll,
}

#[derive(Clone)]
pub struct Arm {
    pub con: u32,
    /// The variables the arm binds for the constructor's fields (`None`:
    /// not used).
    pub fields: Vec<Option<V>>,
    pub body: E,
}

#[derive(Clone)]
pub enum FnKind {
    /// A definition's function: it ignores its environment.
    Global,
    /// A lambda: its closure holds `captured`.
    Lambda { captured: Vec<V> },
    /// A builtin used as a value: calls the runtime with the kept arguments.
    BuiltinWrap { sym: &'static str, keep: Vec<bool> },
    /// A constructor used as a function.
    ConWrap { con: u32, np: usize, erased: Vec<bool> },
    /// Computes a constant's value (once).
    Caf,
    /// A definition's function whose body was put in place of its one
    /// call, in function `into` (`once`): nothing calls it.
    Merged { into: u32 },
}

#[derive(Clone)]
pub struct Func {
    pub name: String,
    /// The definition this code belongs to (for runtime errors).
    pub owner: u32,
    pub kind: FnKind,
    pub params: Vec<V>,
    pub body: E,
    /// Variables are numbered from 0 to `nvars`.
    pub nvars: u32,
    /// How many words it returns: 1, or a value's parts (`unbox`).
    pub rets: usize,
    /// Constant bounds of variables, true wherever they are bound: its
    /// parameters' from its signature (`Globals::bounds`).
    pub bounds: HashMap<V, Range>,
}

/// How a definition is called.
#[derive(Clone)]
pub enum DefShape {
    /// A function of this many parameters: `Func` index.
    Fn { func: u32, arity: usize },
    /// A builtin: runtime symbol, kept-parameter mask, wrapper function.
    Builtin { sym: &'static str, keep: Vec<bool>, wrap: u32 },
    /// A constant computed on first use: `Func` index of its code.
    Caf { func: u32 },
    /// Not available at run time.
    Missing(String),
}

pub struct Program {
    /// Functions; those from `rc_done` on still need reference counting.
    pub funcs: Vec<Func>,
    pub rc_done: usize,
    /// Compiled code of each definition lowered so far.
    pub code: HashMap<u32, Arc<Ir>>,
    pub defs: HashMap<u32, DefShape>,
    /// Constructor wrapper functions, by constructor.
    pub con_wraps: HashMap<u32, u32>,
    /// All definition names, for error messages.
    pub names: Vec<String>,
    /// `main`, when the program has one.
    pub main: u32,
    /// The code computing the hand-written `Debug` instances' functions, a
    /// list in the order of `Globals::shown_by` (#126).
    pub debug: Option<u32>,
    /// The definitions each definition's code reaches, for `inline`.
    pub reach: HashMap<u32, Arc<std::collections::HashSet<u32>>>,
    /// Each definition's code after `inline`, as far as computed.
    pub inlined: HashMap<u32, Arc<Ir>>,
    /// The code of each copy put in place of a call (`spec::runs_in_place`)
    /// so far: its small functions inlined, as in another definition's code,
    /// so the functions of its recursion stay calls, which get copies.
    pub in_place: HashMap<u32, Arc<Ir>>,
    /// Each definition's code as `in_place`'s inlining rewrites it.
    pub in_place_inlined: HashMap<u32, Arc<Ir>>,
    /// Each function's code folded with no copies made, for whether a
    /// copy of it pays (`Lowerer::pays`).
    pub general_folded: HashMap<u32, Arc<Ir>>,
    /// The code given a function and not lowered into it yet.
    pub wanted: Vec<Wanted>,
    /// Functions' copies specialized to known instances' dictionaries
    /// (`spec`), numbered after the definitions.
    pub specs: std::cell::RefCell<crate::native::spec::Specs>,
    /// Functions whose results are returned as their parts (`unbox`): the
    /// function returning them, and their layout.
    pub workers: HashMap<u32, (u32, crate::native::unbox::Shape)>,
    /// Functions' borrowed parameters (`rc::infer_borrowed`).
    pub borrowed: HashMap<u32, Vec<bool>>,
    /// Where a closure of a function with borrowed parameters enters: a
    /// function taking them owned, which calls it and drops them after.
    pub entries: HashMap<u32, u32>,
    /// The most words a function returns (`unbox`): what the machine the
    /// code is compiled for returns in registers. This machine's, unless
    /// set before reference counting.
    pub max_parts: usize,
    /// Whether its code is folded (§8.9, `fold`): a program's, not code
    /// compiled to run when compiling.
    pub fold: bool,
    /// Operations on static data alone left to run unkept, which the
    /// check reports as compiler bugs (`CHECKERS_RESIDUAL_CHECK=1`).
    pub residual: Vec<String>,
    /// Whether each lambda's function keeps its source (`lambdas`): for
    /// code whose values are read back (compile-time evaluation, §8.9).
    pub keep_lambdas: bool,
    /// The operations folding found to fail when they run (§8.9
    /// *Failures*), each once: errors of the program.
    pub failed: Vec<crate::native::fold::Failed>,
    /// Each definition's and copy's code as lowered, inlined and folded, in
    /// the order lowered: for `ckc stage`, when asked for.
    pub shown: Option<Vec<(u32, Arc<Ir>)>>,
    /// Each lambda's function and its source, where kept.
    pub lambdas: HashMap<u32, LamSource>,
    /// The function made for each lambda's code known when compiling,
    /// with the values it captured put in (`SNode::Lam`): by its static
    /// data's name.
    pub lam_fns: HashMap<crate::known::Name, u32>,
    /// The function of each lambda's code known when compiling that reads
    /// the values it captured when it runs (`Lowerer::lam_general`).
    pub lam_generals: HashMap<Arc<LamCode>, u32>,
    /// The function of each closed lambda (`lambda`): by its code, as
    /// `LamCode` writes it, and the definition whose code it is.
    pub closed_fns: HashMap<(u32, String), u32>,
}

/// Code given a function and not lowered into it yet (`Program::wanted`):
/// what refers to it names the function, so code that reaches itself, or
/// through any number of others, is lowered once each, with no recursion.
pub enum Wanted {
    Def(u32),
    /// A lambda: its function; its code, under one lambda for each of the
    /// `captured` values it reads from its closure (0: a closed lambda); the
    /// definition whose code it is, and the code it is in (`Lowerer::here`).
    Lambda { func: u32, ir: Arc<Ir>, captured: usize, owner: u32, here: u32 },
}

/// Where a lambda's function came from (`Program::lambdas`): its code, and
/// the variables around it it captures, in the order its closure holds
/// them (as indices outside it).
#[derive(Clone)]
pub struct LamSource {
    pub ir: Arc<Ir>,
    pub captured: Vec<usize>,
}

/// Code with no definition (a closed lemma, a value staging computes).
pub const NO_OWNER: u32 = u32::MAX;

/// Adds to a `Program`.
pub struct Lowerer<'a, 'g: 'a> {
    g: &'g Globals,
    p: &'a mut Program,
    /// Folds the program's code (`Program::fold`), made when first needed.
    folder: Option<crate::native::fold::Folder<'a>>,
    /// Folds `decreasing` measures (`spec::ends`), made when first needed.
    measures: Option<crate::native::fold::Folder<'a>>,
    // Per function being lowered:
    next: u32,
    owner: u32,
    /// The definition or copy (`spec`) whose code it is: what the copies
    /// made in it are made in.
    here: u32,
}

/// The most parameters a native function takes: the runtime calls compiled
/// code through a table with one entry for each arity (`ck_invoke`).
pub const MAX_ARITY: usize = 64;

/// The arity of code: how many lambdas it starts with, up to `MAX_ARITY`.
/// Further lambdas stay in the body, so a wider function is curried: it
/// returns a closure that takes the next parameters.
pub(crate) fn lams(ir: &Ir) -> (usize, &Ir) {
    let mut n = 0;
    let mut b = ir;
    while let (true, Ir::Lam(_, x)) = (n < MAX_ARITY, b) {
        n += 1;
        b = x;
    }
    (n, b)
}

/// What is under code's first `n` lambdas. The arity of a definition is
/// that of its code as erasure made it (`lams`); rewriting keeps those
/// lambdas but may bring more to the top (a `let` of a number substituted,
/// a `match` resolved to an arm that is a lambda), and those stay in the
/// body: the function gives the closure, as its callers expect.
pub(crate) fn under_lams(ir: &Ir, n: usize) -> &Ir {
    let mut b = ir;
    for _ in 0..n {
        let Ir::Lam(_, x) = b else { panic!("rewritten code lost a parameter") };
        b = x;
    }
    b
}

impl Program {
    pub fn new(g: &Globals) -> Program {
        let names: Vec<String> = g.defs.iter().map(|d| d.name.to_string()).collect();
        let base = names.len() as u32;
        Program {
            specs: std::cell::RefCell::new({
                let mut s = crate::native::spec::Specs::new(base, g.hidden.borrow().iter().map(|d| d.0).collect());
                s.limited = !g.release.get();
                s
            }),
            funcs: Vec::new(),
            rc_done: 0,
            code: HashMap::new(),
            defs: HashMap::new(),
            con_wraps: HashMap::new(),
            names,
            main: NO_OWNER,
            debug: None,
            reach: HashMap::new(),
            inlined: HashMap::new(),
            in_place: HashMap::new(),
            in_place_inlined: HashMap::new(),
            general_folded: HashMap::new(),
            wanted: Vec::new(),
            workers: HashMap::new(),
            borrowed: HashMap::new(),
            entries: HashMap::new(),
            max_parts: crate::native::host_return_words(),
            fold: false,
            residual: Vec::new(),
            keep_lambdas: false,
            lambdas: HashMap::new(),
            shown: None,
            failed: Vec::new(),
            lam_fns: HashMap::new(),
            lam_generals: HashMap::new(),
            closed_fns: HashMap::new(),
        }
    }
}

/// How many implicit parameters function `d` takes before its other
/// arguments: a type's own `debug` takes its type's parameters, the
/// header's dictionaries last (§9.8), as its descriptor holds them.
pub fn type_params(g: &Globals, d: DefId) -> usize {
    let mut n = 0;
    let mut ty = &g.defs[d.0 as usize].ty;
    while let Tm::Pi(_, _, crate::core::Icit::Impl, _, b, _) = ty {
        n += 1;
        ty = b;
    }
    n
}

/// The hand-written `Debug` instances' functions (#126), as a closed term:
/// a list of them, each taking its type's parameters' words (#170), then
/// the value. `None` if the program has none.
pub fn debug_table(g: &Globals) -> Option<Tm> {
    use crate::core::Icit;
    use std::rc::Rc;
    let insts: Vec<_> = g.shown_by().collect();
    let (nil, cons) = (g.well_known.nil?, g.well_known.cons?);
    if insts.is_empty() {
        return None;
    }
    let erased = |f: Tm| Tm::App(Rc::new(f), Rc::new(Tm::Univ(0)), Icit::Impl, Mult::Zero, crate::core::Pos::NONE);
    let mut list = erased(Tm::Con(nil));
    for (_, d) in insts.iter().rev() {
        // Its type parameters come from the runtime, which knows them from
        // the value's type's descriptor (#170).
        let f = Tm::Def(*d);
        let c = erased(Tm::Con(cons));
        list = Tm::App(Rc::new(Tm::App(Rc::new(c), Rc::new(f), Icit::Expl, Mult::Many, crate::core::Pos::NONE)), Rc::new(list), Icit::Expl, Mult::Many, crate::core::Pos::NONE);
    }
    Some(list)
}

/// The whole program reachable from `main`.
pub fn lower(g: &Globals, main: DefId) -> Program {
    let mut p = Program::new(g);
    p.fold = !crate::native::fold::off();
    p.specs.borrow_mut().for_values = true;
    Lowerer::new(g, &mut p).add_defs(&[main.0]);
    p.main = main.0;
    if let Some(ir) = show_table(g) {
        p.debug = Some(Lowerer::new(g, &mut p).add_closed_ir(&ir));
    }
    p
}

impl<'a, 'g> Lowerer<'a, 'g> {
    pub fn new(g: &'g Globals, p: &'a mut Program) -> Self {
        Lowerer { g, p, folder: None, measures: None, next: 0, owner: 0, here: NO_OWNER }
    }

    /// Lower `roots` and every definition they reach that isn't lowered yet.
    pub fn add_defs(&mut self, roots: &[u32]) {
        self.erase(roots);
        // A function is made for each root, and for each definition the
        // code made so far refers to once small functions are inlined:
        // one inlined at every call needs none of its own.
        for d in roots {
            self.shape(*d);
        }
        self.lower_wanted();
    }

    /// Erase `roots` (definitions or copies) and every definition they
    /// reach that isn't erased yet; their functions are made when code
    /// refers to them.
    fn erase(&mut self, roots: &[u32]) {
        crate::phase::time("erasure", || self.erase_now(roots))
    }

    fn erase_now(&mut self, roots: &[u32]) {
        let g = self.g;
        let ndefs = g.defs.len();
        // Compile every new reachable definition.
        let mut referenced = BTreeSet::new();
        let mut erased = Vec::new();
        let mut todo: Vec<u32> = roots.to_vec();
        while let Some(d) = todo.pop() {
            if self.p.code.contains_key(&d) || self.p.defs.contains_key(&d) {
                continue;
            }
            // A specialized copy (`spec`): its body, compiled as code of
            // the function it copies.
            let copy = self.p.specs.borrow().copy(d).map(|c| (c.owner, c.body.clone()));
            let (owner, body) = match copy {
                Some((_, crate::native::spec::Body::Lambda)) => unreachable!("no code names a lambda's copy"),
                // One made where a call is folded: erased code already.
                Some((_, crate::native::spec::Body::Folded { code, .. })) => {
                    // Run when compiling, it is the call it replaces: the
                    // code of the function it copies, as written, so that
                    // its lambdas capture the values put in rather than hold
                    // them in their code (`Specs::lambda`).
                    let code = if self.p.specs.borrow().frozen {
                        Arc::new(crate::native::spec::unfolded(&Ir::Global(DefId(d)), &self.p.specs.borrow()))
                    } else {
                        code
                    };
                    let mut gs = Vec::new();
                    globals_in(&code, &mut gs);
                    todo.extend(gs.iter().map(|x| x.0));
                    self.p.code.insert(d, code);
                    erased.push(d);
                    continue;
                }
                Some((owner, crate::native::spec::Body::Term(body))) => (owner, Some(body)),
                None if (d as usize) < ndefs => (Some(DefId(d)), crate::native::ir::body_of(g, DefId(d))),
                None => continue,
            };
            let Some(body) = body else {
                referenced.insert(d);
                continue;
            };
            let spec = crate::native::spec::SpecCx { table: &self.p.specs, here: Some(d) };
            let of = self.p.specs.borrow().copy(d).map_or(DefId(d), |c| c.of);
            let c = Compiler::specializing(g, owner, spec).definition(Some(of), &body);
            let mut gs = Vec::new();
            globals_in(&c, &mut gs);
            todo.extend(gs.iter().map(|x| x.0));
            self.p.code.insert(d, c);
            erased.push(d);
        }
        // Builtins (and anything else without a body).
        for d in referenced {
            if self.p.defs.contains_key(&d) {
                continue;
            }
            let info = &g.defs[d as usize];
            let full = format!("{}.{}", info.module, info.name);
            let shape = match checkers_rt::builtins::symbol(&full) {
                Some(sym) => {
                    // Kept: what isn't erased, and for `std.collection.array`'s builtins,
                    // the type parameters, as layouts (#624).
                    let types = checkers_rt::builtins::keeps_types(&full);
                    let mut keep = Vec::new();
                    let mut v = crate::core::eval(g, &crate::core::Env::new(), &info.ty);
                    let mut k = 0;
                    while let crate::core::Val::Pi(_, m, _, dom, c, _) = crate::core::force(g, v.clone()) {
                        let is_type = matches!(crate::core::force(g, (*dom).clone()), crate::core::Val::Univ(_));
                        keep.push(m != Mult::Zero || types && is_type);
                        v = crate::core::apply_closure(g, &c, crate::core::Val::var(k));
                        k += 1;
                    }
                    // A builtin with effects returns an action, a function
                    // of the world (§8): it takes the world too.
                    if matches!(crate::core::force(g, v), crate::core::Val::TyCon(t, _) if Some(t) == g.well_known.io) {
                        keep.push(true);
                    }
                    let wrap = self.wrapper(&full, d, FnKind::BuiltinWrap { sym, keep: keep.clone() }, keep.len());
                    DefShape::Builtin { sym, keep, wrap }
                }
                None => DefShape::Missing(full),
            };
            self.p.defs.insert(d, shape);
        }
        // A function whose body computes nothing but a function takes that
        // function's parameters too (`inline::eta`); taking more makes
        // calls of other such functions partial applications, so this is
        // done again until none takes more. In a program's code only: code
        // run when compiling computes values the compiler shows, and a
        // call with all the parameters written is shown as the function
        // it gives, not as a partial application (§9.11).
        while self.p.specs.borrow().for_values {
            let more: Vec<(u32, Arc<Ir>)> = {
                let (code, defs) = (&self.p.code, &self.p.defs);
                let arity = |f: u32| match code.get(&f) {
                    Some(c) => Some(lams(c).0).filter(|n| *n > 0),
                    None => builtin_arity(defs, f),
                };
                erased.iter().filter_map(|d| crate::native::inline::eta(&code[d], &arity).map(|c| (*d, Arc::new(c)))).collect()
            };
            if more.is_empty() {
                break;
            }
            self.p.code.extend(more);
        }
    }

    /// The shape of definition `d`. One with code gets its function here,
    /// the first time something refers to it, and is lowered by
    /// `lower_wanted`.
    fn shape(&mut self, d: u32) -> Option<DefShape> {
        if let Some(s) = self.p.defs.get(&d) {
            return Some(s.clone());
        }
        let (n, _) = lams(self.p.code.get(&d)?);
        let func = self.p.funcs.len() as u32;
        let (origin, owner) = {
            let specs = self.p.specs.borrow();
            (specs.origin(d), specs.owner(d).map_or(NO_OWNER, |o| o.0))
        };
        self.p.funcs.push(Func {
            name: self.p.names[origin as usize].clone(),
            owner,
            kind: if n > 0 { FnKind::Global } else { FnKind::Caf },
            params: Vec::new(),
            body: E::Erased,
            nvars: 0,
            rets: 1,
            bounds: HashMap::new(),
        });
        let shape = if n > 0 { DefShape::Fn { func, arity: n } } else { DefShape::Caf { func } };
        self.p.defs.insert(d, shape.clone());
        self.p.wanted.push(Wanted::Def(d));
        Some(shape)
    }

    /// Lower each definition given a function by `shape`, and each closed
    /// lambda given one by `closed_lambda`, not lowered yet, and those they
    /// refer to.
    fn lower_wanted(&mut self) {
        while let Some(w) = self.p.wanted.pop() {
            match w {
                // A folded call's copy run when compiling (`erase_now`): not
                // inlined, and a lambda of its own, past the parameters a
                // function takes, isn't one a value can name.
                Wanted::Def(d) if self.p.specs.borrow().frozen && matches!(self.p.specs.borrow().copy(d), Some(c) if matches!(c.body, crate::native::spec::Body::Folded { .. })) => {
                    let ir = self.p.code[&d].clone();
                    let keep = std::mem::replace(&mut self.p.keep_lambdas, false);
                    crate::phase::time("closure conversion", || self.lower_one(d, &ir));
                    self.p.keep_lambdas = keep;
                }
                Wanted::Def(d) => {
                    let ir = self.inline_def(d);
                    crate::phase::time("closure conversion", || self.lower_one(d, &ir));
                }
                Wanted::Lambda { func, ir, captured, owner, here } => {
                    (self.owner, self.here) = (owner, here);
                    crate::phase::time("closure conversion", || self.lower_lambda(func, &ir, captured))
                }
            }
        }
    }

    /// Closure-convert the body of lambda `ir`, under `captured` lambdas for
    /// the values its closure holds, into its function.
    fn lower_lambda(&mut self, func: u32, ir: &Ir, captured: usize) {
        self.next = 0;
        let (n, body) = lams(under_lams(ir, captured));
        let mut ctx: Vec<V> = (0..captured).map(|_| self.fresh()).collect();
        let params: Vec<V> = (0..n).map(|_| self.fresh()).collect();
        ctx.extend(&params);
        let body = self.expr(body, &mut ctx, true);
        let f = &mut self.p.funcs[func as usize];
        f.params = params;
        f.body = body;
        f.nvars = self.next;
    }

    /// Closure-convert definition `d`'s code `ir` into its function.
    fn lower_one(&mut self, d: u32, ir: &Ir) {
        let (func, n) = match self.p.defs[&d] {
            DefShape::Fn { func, arity } => (func, arity),
            DefShape::Caf { func } => (func, 0),
            _ => return,
        };
        self.owner = self.p.specs.borrow().owner(d).map_or(NO_OWNER, |o| o.0);
        self.here = d;
        self.next = 0;
        let body = under_lams(ir, n);
        let params: Vec<V> = (0..n).map(|_| self.fresh()).collect();
        let bounds = self.param_bounds(d, &params);
        let mut ctx: Vec<V> = params.clone();
        let body = self.expr(body, &mut ctx, true);
        let f = &mut self.p.funcs[func as usize];
        f.params = params;
        f.body = body;
        f.nvars = self.next;
        f.bounds = bounds;
    }

    /// The bounds of the parameters of definition `d`'s code (or of the
    /// function a copy copies, at the parameters the copy takes) that its
    /// signature gives.
    fn param_bounds(&self, d: u32, params: &[V]) -> HashMap<V, Range> {
        let specs = self.p.specs.borrow();
        let (of, binders): (u32, Vec<Option<usize>>) = match specs.copy(d) {
            Some(c) => (c.of.0, c.binders.clone()),
            None => (d, (0..params.len()).map(Some).collect()),
        };
        let Some(b) = self.g.bounds.get(&DefId(of)) else { return HashMap::new() };
        // The last of `b` is the result's.
        let b = &b[..b.len() - 1];
        params.iter().zip(binders).filter_map(|(v, j)| Some((*v, (*b.get(j?)?)?))).collect()
    }

    /// A closed term as a function of no arguments (a `Caf` computed
    /// afresh each time it runs): its index.
    pub fn add_closed(&mut self, t: &Tm) -> u32 {
        let spec = crate::native::spec::SpecCx { table: &self.p.specs, here: None };
        let ir = Compiler::specializing(self.g, None, spec).compile(t);
        self.add_closed_ir(&ir)
    }

    /// Closed code as a function of no arguments (see `add_closed`).
    pub fn add_closed_ir(&mut self, ir: &Ir) -> u32 {
        let mut gs = Vec::new();
        globals_in(ir, &mut gs);
        let roots: Vec<u32> = gs.iter().map(|x| x.0).collect();
        self.add_defs(&roots);
        let func = self.p.funcs.len() as u32;
        self.p.funcs.push(Func { name: "check".into(), owner: NO_OWNER, kind: FnKind::Caf, params: Vec::new(), body: E::Erased, nvars: 0, rets: 1, bounds: HashMap::new() });
        (self.owner, self.here) = (NO_OWNER, NO_OWNER);
        self.next = 0;
        let mut ctx = Vec::new();
        // A folded operation runs as it is: a value it passes, put into the
        // code of a lambda by inlining, would give each value a lambda of
        // its own (`Specs::lambda`).
        let ir = if self.p.specs.borrow().frozen { shift(ir, 0) } else { self.inline(ir, None) };
        let body = self.expr(&ir, &mut ctx, true);
        let f = &mut self.p.funcs[func as usize];
        f.body = body;
        f.nvars = self.next;
        self.lower_wanted();
        func
    }
}

/// How many arguments definition `d`, a builtin, takes, if it is a
/// function.
fn builtin_arity(defs: &HashMap<u32, DefShape>, d: u32) -> Option<usize> {
    match defs.get(&d) {
        Some(DefShape::Builtin { keep, .. }) => Some(keep.len()).filter(|n| *n > 0),
        _ => None,
    }
}

/// How many arguments definition `d`'s native function takes, if it is a
/// function: its code's lambdas, as `Lowerer::shape` counts them, or a
/// builtin's parameters.
fn code_arity(code: &HashMap<u32, Arc<Ir>>, defs: &HashMap<u32, DefShape>, d: u32) -> Option<usize> {
    match code.get(&d) {
        Some(c) => Some(lams(c).0).filter(|n| *n > 0),
        None => builtin_arity(defs, d),
    }
}

/// What the runtime's printer calls (#126, #170), as closed code: a pair of
/// the hand-written `Debug` instances' functions (`debug_table`) and the
/// functions computing fields' types from earlier fields (`field_fns`), each
/// a list. `None` if the program has neither.
pub fn show_table(g: &Globals) -> Option<Ir> {
    let (nil, cons) = (g.well_known.nil?, g.well_known.cons?);
    let fields = crate::native::field_fns(g);
    let debug = debug_table(g);
    if debug.is_none() && fields.is_empty() {
        return None;
    }
    let c = Compiler::new(g, None);
    let debug = match debug {
        Some(t) => c.go_pub(&t),
        None => Ir::Con(nil, Vec::new()),
    };
    let fields = fields.iter().rev().fold(Ir::Con(nil, Vec::new()), |rest, (con, k, t)| Ir::Con(cons, vec![Arc::new(c.field_type_fn(*con, *k, t)), Arc::new(rest)]));
    Some(Ir::Tuple(vec![Arc::new(debug), Arc::new(fields)]))
}

impl Lowerer<'_, '_> {
    /// `ir`, the code of `owner`, with small functions inlined (`inline`).
    fn inline(&mut self, ir: &Ir, owner: Option<DefId>) -> Ir {
        let ir = crate::phase::time("inlining", || self.inliner(|i| i.program(ir, owner)));
        self.float_in(&ir)
    }

    /// Definition `d`'s code, with small functions inlined (`inline`).
    fn inline_def(&mut self, d: u32) -> Arc<Ir> {
        let ir = crate::phase::time("inlining", || self.inliner(|i| i.definition(d))).expect("a definition with code");
        let ir = crate::phase::time("folding", || self.fold(d, ir));
        let ir = Arc::new(self.float_in(&ir));
        if let Some(shown) = &mut self.p.shown {
            shown.push((d, ir.clone()));
        }
        ir
    }

    /// Definition `d`'s code folded (§8.9), if the program's code is; with
    /// `CHECKERS_RESIDUAL_CHECK=1`, each operation on static data alone it
    /// leaves to run and didn't keep reported in `Program::residual`.
    fn fold(&mut self, d: u32, ir: Arc<Ir>) -> Arc<Ir> {
        if !self.p.fold {
            if crate::native::fold::checking() {
                self.check_residual(d, &ir, &[]);
            }
            return ir;
        }
        let g = self.g;
        let owner = self.p.specs.borrow().owner(d);
        let folder = self.folder.get_or_insert_with(|| crate::native::fold::Folder::new(g));
        // A measure is folded by a folder of its own: this one is folding.
        let measures = self.measures.get_or_insert_with(|| crate::native::fold::Folder::new(g));
        // A call passing static data that folding found gets its copy
        // (`spec::specialize_folded`), whose code is added here and folded
        // when it is lowered in turn.
        // A call that gets no copy may run the code of the copy it calls in
        // its place (`spec::runs_in_place`): that code with small functions
        // inlined, as it is lowered.
        let mut made = Vec::new();
        let out = {
            let p = &mut *self.p;
            let (code, specs, defs) = (&p.code, &p.specs, &p.defs);
            let (reach, done, in_place) = (&mut p.reach, &mut p.in_place_inlined, &mut p.in_place);
            let arity = |d: u32| code_arity(code, defs, d);
            let mut measure = |ir: Arc<Ir>| {
                let out = measures.fold_def(&ir, specs, &mut |_, _, _| None, &arity);
                crate::native::spec::nats(&out)
            };
            let mut copy = |h: u32, args: &[Arc<Ir>], active: &[u32]| {
                use crate::native::fold::Copied;
                if let Some((c, rest)) = crate::native::spec::specialize_folded(g, specs, code, d, h, args, &|a| crate::native::fold::is_static(g, a), &crate::native::fold::key, &mut measure) {
                    made.push(c.0);
                    return Some(Copied::Copy(c, rest));
                }
                let data = args.iter().any(|a| !matches!(**a, Ir::Erased) && crate::native::fold::is_static(g, a));
                if !data || !crate::native::spec::runs_in_place(specs, d, h, active) {
                    return None;
                }
                let t = specs.borrow();
                if let Some(body) = in_place.get(&h) {
                    return Some(Copied::InPlace(body.clone(), t.owner(h)));
                }
                let (owner, origin) = (|d: u32| t.owner(d), |d: u32| t.origin(d));
                let arity = |d: u32| builtin_arity(defs, d);
                let mut i = crate::native::inline::Inliner { code, reach: &mut *reach, done: &mut *done, owner: &owner, arity: &arity, origin: &origin, active: Vec::new(), cycles: false };
                let body = Arc::new(i.program(code.get(&h)?, t.owner(h)));
                in_place.insert(h, body.clone());
                Some(Copied::InPlace(body, t.owner(h)))
            };
            folder.fold_def_of(owner, &ir, specs, &mut copy, &arity)
        };
        // A release build unrolls only where it pays, and only a linear
        // recursion (§8.9 *Unrolling*): a copy made at a step of recursion
        // whose values change nothing folding does (`pays`) is the call of
        // the general function; a step of a recursion that some path
        // through this code steps twice calls the general function.
        let release = {
            let t = self.p.specs.borrow();
            t.for_values && !t.limited && !t.frozen
        };
        let mut out = out;
        if release {
            let at_step = self.p.specs.borrow().made_at_step(d);
            let rewritten = if at_step && !self.pays(d, &out) {
                Some(crate::native::spec::unfolded(&Ir::Global(DefId(d)), &self.p.specs.borrow()))
            } else {
                crate::native::spec::linear_only(&out, d, &self.p.specs.borrow())
            };
            if let Some(r) = rewritten {
                out = Arc::new(r);
                // The copies the code no longer calls aren't compiled; the
                // general functions it calls now are.
                let mut gs = Vec::new();
                globals_in(&out, &mut gs);
                made = gs.into_iter().map(|g| g.0).collect();
            }
        }
        if !made.is_empty() {
            self.erase(&made);
        }
        let folder = self.folder.as_mut().expect("made above");
        let kept = std::mem::take(&mut folder.kept);
        for f in std::mem::take(&mut folder.failed) {
            if !self.p.failed.contains(&f) {
                self.p.failed.push(f);
            }
        }
        let name = self.p.names[self.p.specs.borrow().origin(d) as usize].clone();
        if crate::native::dumps(&name) {
            for (node, why) in &kept {
                eprintln!("kept in {name}: {}: {}", crate::native::fold::describe(g, Some(&self.p.specs.borrow()), node), why.why());
            }
        }
        if crate::native::fold::checking() {
            self.check_residual(d, &out, &kept);
        }
        out
    }

    /// Whether copy `d`, made where a call was folded, pays (§8.9
    /// *Unrolling*): its folded code `out` differs from the code of the
    /// function it copies, folded with nothing known and then given the
    /// values put in. That is, knowing the values computed an operation,
    /// decided a `match`, or resolved a call. Calls of copies count as the
    /// calls they replace (`spec::unfolded`), in both.
    fn pays(&mut self, d: u32, out: &Ir) -> bool {
        let Some(crate::native::spec::Copy { body: crate::native::spec::Body::Folded { from, put, .. }, .. }) = self.p.specs.borrow().copy(d).cloned() else {
            return true;
        };
        let general = match self.p.general_folded.get(&from) {
            Some(c) => c.clone(),
            None => {
                let Some(ir) = self.inliner(|i| i.definition(from)) else { return true };
                let g = self.g;
                let measures = self.measures.get_or_insert_with(|| crate::native::fold::Folder::new(g));
                let (code, specs, defs) = (&self.p.code, &self.p.specs, &self.p.defs);
                let arity = |d: u32| code_arity(code, defs, d);
                let c = measures.fold_def(&ir, specs, &mut |_, _, _| None, &arity);
                self.p.general_folded.insert(from, c.clone());
                c
            }
        };
        if lams(&general).0 < put.len() {
            return true;
        }
        let specs = self.p.specs.borrow();
        let show = |ir: &Ir| crate::native::ir::show_code(self.g, &crate::native::spec::unfolded(ir, &specs), &mut Vec::new(), 0);
        show(&crate::native::spec::put_in_code(&general, &put)) != show(out)
    }

    fn check_residual(&mut self, d: u32, ir: &Ir, kept: &[(Arc<Ir>, crate::native::fold::Kept)]) {
        let name = self.p.names[self.p.specs.borrow().origin(d) as usize].clone();
        let mut found = Vec::new();
        let (code, defs) = (&self.p.code, &self.p.defs);
        crate::native::fold::residuals(self.g, ir, kept, &|d| code_arity(code, defs, d), &mut found);
        let what: Vec<String> = found.iter().map(|node| crate::native::fold::describe(self.g, Some(&self.p.specs.borrow()), node)).collect();
        for w in what {
            self.p.residual.push(format!("internal error: `{name}` leaves {w} to run, though every value it needs is known when compiling"));
        }
    }

    fn inliner<T>(&mut self, f: impl FnOnce(&mut crate::native::inline::Inliner) -> T) -> T {
        let p = &mut *self.p;
        let specs = p.specs.borrow();
        let owner = |d: u32| specs.owner(d);
        let origin = |d: u32| specs.origin(d);
        let defs = &p.defs;
        let arity = |d: u32| builtin_arity(defs, d);
        f(&mut crate::native::inline::Inliner { code: &p.code, reach: &mut p.reach, done: &mut p.inlined, owner: &owner, arity: &arity, origin: &origin, active: Vec::new(), cycles: true })
    }

    fn float_in(&self, ir: &Ir) -> Ir {
        let defs = &self.p.defs;
        let pure_call = |d: DefId, n: usize| {
            matches!(defs.get(&d.0), Some(DefShape::Builtin { sym, keep, .. }) if keep.len() == n && checkers_rt::builtins::PURE.contains(sym))
        };
        crate::phase::time("inlining", || crate::native::inline::float_in(ir, &pure_call))
    }

    /// Whether definition `d`'s value is its function, whose closure is
    /// static data (a function or a builtin, not a constant).
    fn is_function(&self, d: u32) -> bool {
        matches!(self.p.defs.get(&d), Some(DefShape::Fn { .. } | DefShape::Builtin { .. }))
    }

    fn fresh(&mut self) -> V {
        self.next += 1;
        self.next - 1
    }

    /// A wrapper function (builtin or constructor) of `arity` parameters.
    fn wrapper(&mut self, name: &str, owner: u32, kind: FnKind, arity: usize) -> u32 {
        let params: Vec<V> = (0..arity as u32).collect();
        self.p.funcs.push(Func { name: name.to_string(), owner, kind, params, body: E::Erased, nvars: arity as u32, rets: 1, bounds: HashMap::new() });
        (self.p.funcs.len() - 1) as u32
    }

    fn con_wrap(&mut self, c: u32) -> u32 {
        if let Some(f) = self.p.con_wraps.get(&c) {
            return *f;
        }
        let ci = &self.g.cons[c as usize];
        let np = self.g.arity_ty(ci.ty);
        let erased = ci.fields.iter().map(|f| f.1 == Mult::Zero).collect();
        let name = ci.name.to_string();
        let arity = self.g.arity_con(ConId(c));
        let f = self.wrapper(&name, self.owner, FnKind::ConWrap { con: c, np, erased }, arity);
        self.p.con_wraps.insert(c, f);
        f
    }

    /// A constructor with more than `MAX_ARITY` arguments as a lambda chain,
    /// which `lams` curries.
    fn wide_con_fn(&self, c: ConId) -> Ir {
        let ci = &self.g.cons[c.0 as usize];
        let np = self.g.arity_ty(ci.ty);
        let n = np + ci.fields.len();
        let fields = ci.fields.iter().enumerate().map(|(k, f)| Arc::new(if f.1 == Mult::Zero { Ir::Erased } else { Ir::Var(n - 1 - np - k) })).collect();
        (0..n).fold(Ir::Con(c, fields), |body, _| Ir::Lam(Some(DefId(self.owner)), Arc::new(body)))
    }

    /// An atom for a borrowed position: literals stay; anything else is
    /// bound to a variable first (`binds`, outermost first).
    fn atom(&mut self, e: E, binds: &mut Vec<(V, E)>) -> E {
        match e {
            E::Var(_) | E::Int(_) | E::Str(_) | E::Bytes(_) | E::Static(..) | E::Erased | E::Unit => e,
            other => {
                let v = self.fresh();
                binds.push((v, other));
                E::Var(v)
            }
        }
    }

    fn wrap(binds: Vec<(V, E)>, e: E) -> E {
        binds.into_iter().rev().fold(e, |acc, (v, x)| E::Let(v, Box::new(x), Box::new(acc)))
    }

    fn borrow(&mut self, op: BOp, args: Vec<E>) -> E {
        let mut binds = Vec::new();
        let args = args.into_iter().map(|a| self.atom(a, &mut binds)).collect();
        Self::wrap(binds, E::Borrow { op, args, drops: Vec::new() })
    }

    fn big(n: num_bigint::BigInt) -> E {
        let mut g = Static::default();
        let id = g.add(SNode::Big(n));
        E::Static(Arc::new(g), id)
    }

    fn lit(v: &RtLit) -> E {
        match v {
            RtLit::Num(n) if checkers_rt::word::fits(*n) => E::Int(*n as i64),
            // Past a word: a static `K_BIG` object (§14).
            RtLit::Num(n) => Self::big(num_bigint::BigInt::from(*n)),
            RtLit::Big(n) => Self::big(n.parse().expect("a number's digits")),
            RtLit::Str(s) => E::Str(s.clone()),
            RtLit::Bytes(b) => E::Bytes(b.clone()),
        }
    }

    fn expr(&mut self, ir: &Ir, ctx: &mut Vec<V>, tail: bool) -> E {
        match ir {
            Ir::Var(i) => E::Var(ctx[ctx.len() - 1 - i]),
            Ir::Global(d) => {
                self.shape(d.0);
                E::Global(d.0)
            }
            Ir::Erased => E::Erased,
            Ir::Lit(v) => Self::lit(v),
            Ir::Static(v, id) => {
                let (v, id) = self.reported_static(v, *id);
                let (v, id) = &self.lambdas_of(&v, id);
                // The functions it holds are compiled.
                for x in v.reachable(*id) {
                    match v.node(x) {
                        SNode::Global(d) => {
                            self.shape(*d);
                        }
                        SNode::ConFn(c) => {
                            self.con_wrap(*c);
                        }
                        _ => {}
                    }
                }
                Static::expr(v, *id)
            }
            Ir::Fail(m) => E::Fail(m),
            Ir::At(o, x) => {
                let o = o.map_or(NO_OWNER, |d| d.0);
                if o == self.owner {
                    return self.expr(x, ctx, tail);
                }
                let saved = std::mem::replace(&mut self.owner, o);
                let e = self.expr(x, ctx, tail);
                self.owner = saved;
                E::At(o, Box::new(e))
            }
            Ir::Lam(..) => self.lambda(ir, ctx),
            Ir::ConFn(c) => {
                let arity = self.g.arity_con(*c);
                if arity == 0 {
                    E::Con { con: c.0, fields: Vec::new(), reuse: None }
                } else if arity > MAX_ARITY {
                    self.lambda(&self.wide_con_fn(*c), ctx)
                } else {
                    self.con_wrap(c.0);
                    E::ConFn(c.0)
                }
            }
            Ir::Call(h, args) => self.call(h, args, ctx, tail),
            Ir::Let(v, b) => {
                let ve = self.expr(v, ctx, false);
                let x = self.fresh();
                ctx.push(x);
                let be = self.expr(b, ctx, tail);
                ctx.pop();
                E::Let(x, Box::new(ve), Box::new(be))
            }
            Ir::Tuple(xs) => {
                if xs.is_empty() {
                    return E::Unit;
                }
                let e = E::Tuple(xs.iter().map(|x| self.expr(x, ctx, false)).collect());
                Static::fold(e, &|d| self.is_function(d))
            }
            Ir::Proj(x, i, rest) => {
                let xe = self.expr(x, ctx, false);
                self.borrow(if *rest { BOp::ProjRest(*i) } else { BOp::Proj(*i) }, vec![xe])
            }
            Ir::Field(x, i) => {
                let xe = self.expr(x, ctx, false);
                self.borrow(BOp::Field(*i), vec![xe])
            }
            Ir::Con(c, xs) => {
                let e = E::Con { con: c.0, fields: xs.iter().map(|x| self.expr(x, ctx, false)).collect(), reuse: None };
                Static::fold(e, &|d| self.is_function(d))
            }
            Ir::Prim(op, args, nat, _) => {
                let es: Vec<E> = args.iter().map(|a| self.expr(a, ctx, false)).collect();
                match op {
                    Op::Par => {
                        // `par t` with a non-literal tuple: the tuple itself.
                        es.into_iter().next().unwrap_or(E::Unit)
                    }
                    _ => self.borrow(BOp::Prim(*op, *nat), es),
                }
            }
            Ir::Par(xs) => {
                let thunks = xs.iter().map(|x| self.thunk(x, ctx)).collect();
                E::Par(thunks)
            }
            Ir::Case(s, c) => {
                let se = self.expr(s, ctx, false);
                let (scrut, binds) = match se {
                    E::Var(v) => (v, Vec::new()),
                    other => {
                        let v = self.fresh();
                        (v, vec![(v, other)])
                    }
                };
                let mut arms = Vec::new();
                for (con, n, body) in &c.branches {
                    let fields: Vec<V> = (0..*n).map(|_| self.fresh()).collect();
                    ctx.extend(fields.iter().copied());
                    let b = self.expr(body, ctx, tail);
                    ctx.truncate(ctx.len() - n);
                    let fv = free_vars(&b);
                    arms.push(Arm { con: con.0, fields: fields.into_iter().map(|f| fv.contains(&f).then_some(f)).collect(), body: b });
                }
                let lits = c.lits.iter().map(|(l, b)| (Self::lit(l), self.expr(b, ctx, tail))).collect();
                let default = c.default.as_ref().map(|d| Box::new(self.expr(d, ctx, tail)));
                Self::wrap(binds, E::Case { scrut, arms, lits, default })
            }
        }
    }

    /// The closure of function `f` of a lambda that captures nothing: a
    /// known value, static data laid out in the program, never allocated
    /// (§8.9).
    fn closed_closure(f: u32) -> E {
        let mut g = Static::default();
        let id = g.add(SNode::Code(f));
        E::Static(Arc::new(g), id)
    }

    /// A lambda chain at an expression: a new function, and its closure.
    fn lambda(&mut self, ir: &Ir, ctx: &[V]) -> E {
        let mut free = BTreeSet::new();
        crate::native::ir::free_vars(ir, &mut free);
        if free.is_empty() {
            return Self::closed_closure(self.closed_lambda(ir));
        }
        let (n, body) = lams(ir);
        // Lower the body in a fresh numbering, mapping the enclosing
        // variables it uses to captured ones.
        let saved_next = self.next;
        let outer: Vec<V> = ctx.to_vec();
        self.next = 0;
        // Placeholders for the outer variables, then the parameters.
        let inner_outer: Vec<V> = (0..outer.len()).map(|_| self.fresh()).collect();
        let params: Vec<V> = (0..n).map(|_| self.fresh()).collect();
        let mut inner_ctx: Vec<V> = inner_outer.clone();
        inner_ctx.extend(params.iter().copied());
        let b = self.expr(body, &mut inner_ctx, true);
        let nvars = self.next;
        self.next = saved_next;
        let fv = free_vars(&b);
        // Captured: outer variables the body uses.
        let mut captured_inner = Vec::new();
        let mut captured_outer = Vec::new();
        for (k, iv) in inner_outer.iter().enumerate() {
            if fv.contains(iv) && !captured_inner.contains(iv) {
                captured_inner.push(*iv);
                captured_outer.push(outer[k]);
            }
        }
        // The same outer variable may appear twice in the context (never in
        // practice): keep the first.
        let f = self.p.funcs.len() as u32;
        if self.p.keep_lambdas {
            if let Ir::Lam(o, b) = ir {
                let ks = inner_outer.iter().enumerate().filter(|(_, iv)| captured_inner.contains(iv)).map(|(k, _)| outer.len() - 1 - k).collect();
                self.p.lambdas.insert(f, LamSource { ir: Arc::new(Ir::Lam(*o, b.clone())), captured: ks });
            }
        }
        let owner = self.owner;
        let name = format!("lambda{f}");
        self.p.funcs.push(Func {
            name,
            owner,
            kind: FnKind::Lambda { captured: captured_inner },
            params,
            body: b,
            nvars,
            rets: 1,
            bounds: HashMap::new(),
        });
        if captured_outer.is_empty() {
            return Self::closed_closure(f);
        }
        E::MkClo { f, captured: captured_outer }
    }

    /// The function of a closed lambda, one for its code, wherever it is
    /// (§8.9: equal values are one object). Its body is lowered by
    /// `lower_wanted`: static data in it may hold this same lambda (a
    /// dictionary holding a function that gives the dictionary).
    fn closed_lambda(&mut self, ir: &Ir) -> u32 {
        let (text, _) = code_text(&canonical(self.g, ir), 0);
        let key = (self.owner, text);
        if let Some(f) = self.p.closed_fns.get(&key) {
            return *f;
        }
        let func = self.p.funcs.len() as u32;
        let Ir::Lam(o, b) = ir else { unreachable!("a lambda") };
        let ir = Arc::new(Ir::Lam(*o, b.clone()));
        if self.p.keep_lambdas {
            self.p.lambdas.insert(func, LamSource { ir: ir.clone(), captured: Vec::new() });
        }
        self.p.funcs.push(Func {
            name: format!("lambda{func}"),
            owner: self.owner,
            kind: FnKind::Lambda { captured: Vec::new() },
            params: Vec::new(),
            body: E::Erased,
            nvars: 0,
            rets: 1,
            bounds: HashMap::new(),
        });
        self.p.closed_fns.insert(key, func);
        self.p.wanted.push(Wanted::Lambda { func, ir, captured: 0, owner: self.owner, here: self.here });
        func
    }

    /// The definition a runtime error in the code being lowered names.
    fn owner_def(&self) -> Option<DefId> {
        (self.owner != NO_OWNER).then_some(DefId(self.owner))
    }

    /// Whether no runtime error names definition `d` (`spec::report`).
    fn hides(&self, d: DefId) -> bool {
        self.p.specs.borrow().hidden(d)
    }

    /// The function to call for `d` in the code being lowered
    /// (`spec::report`), erased if it isn't yet.
    fn report(&mut self, d: DefId) -> DefId {
        let spec = crate::native::spec::SpecCx { table: &self.p.specs, here: None };
        let r = crate::native::spec::report(self.g, spec, self.owner_def(), d);
        self.erase(&[r.0]);
        r
    }

    /// Whether code refers to a definition no runtime error names, or is
    /// one's (`hides`).
    fn mentions_hidden(&self, ir: &Ir) -> bool {
        match ir {
            Ir::Global(d) => self.hides(*d),
            Ir::Lam(Some(o), _) | Ir::At(Some(o), _) if self.hides(*o) => true,
            Ir::Static(v, id) => v.reachable(*id).iter().any(|x| self.node_hides(v.node(*x))),
            _ => ir.subterms().into_iter().any(|(x, _)| self.mentions_hidden(x)),
        }
    }

    fn node_hides(&self, n: &SNode) -> bool {
        match n {
            SNode::Global(d) => self.hides(DefId(*d)),
            SNode::Lam(code) => self.mentions_hidden(&code.ir),
            _ => false,
        }
    }

    /// Code known when compiling (a lambda's in static data, §8.9), made
    /// code of the definition being lowered as `ir::Compiler` makes code
    /// (`spec::report`): each function no runtime error names is called
    /// through its copy for that definition, and code of such a function is
    /// that definition's.
    fn reported(&mut self, ir: &Ir) -> Ir {
        match ir {
            Ir::Global(d) => Ir::Global(self.report(*d)),
            Ir::Lam(Some(o), b) if self.hides(*o) => Ir::Lam(self.owner_def(), Arc::new(self.reported(b))),
            Ir::At(Some(o), b) if self.hides(*o) => Ir::At(self.owner_def(), Arc::new(self.reported(b))),
            Ir::Static(v, id) => {
                let (v, id) = self.reported_static(v, *id);
                Ir::Static(v, id)
            }
            _ => ir.map_subterms(|x, _| self.reported(x)),
        }
    }

    /// Static data with the functions and lambdas' code it holds made
    /// code of the definition being lowered (`reported`).
    fn reported_static(&mut self, v: &Arc<Static>, id: u32) -> (Arc<Static>, u32) {
        let nodes = v.reachable(id);
        if !nodes.iter().any(|x| self.node_hides(v.node(*x))) {
            return (v.clone(), id);
        }
        let mut out = Static::default();
        let mut at: crate::known::FxMap<u32, u32> = Default::default();
        for &x in &nodes {
            let n = match v.node(x) {
                SNode::Global(d) => SNode::Global(self.report(DefId(*d)).0),
                SNode::Lam(code) if self.mentions_hidden(&code.ir) => SNode::Lam(Arc::new(LamCode::new(Arc::new(self.reported(&code.ir)), code.captured))),
                SNode::Obj { kind, tag, fields } => SNode::Obj { kind: *kind, tag: *tag, fields: fields.iter().map(|f| at[f]).collect() },
                SNode::Array { layout, elems } => SNode::Array { layout: *layout, elems: elems.iter().map(|f| at[f]).collect() },
                n => n.clone(),
            };
            at.insert(x, out.add(n));
        }
        (Arc::new(out), at[&id])
    }

    /// Static data with the lambdas' code it holds (`SNode::Lam`) made
    /// functions (`SNode::Code`). A lambda's code given exactly the values
    /// it captured is a function with them put in, which takes no
    /// environment, so its closure is static data too; or where they aren't
    /// put in (`lam_fn`), a closure holding them, as the program would build
    /// it, laid out as static data (a `K_CLO` object: the function's code,
    /// then the values).
    fn lambdas_of(&mut self, v: &Arc<Static>, id: u32) -> (Arc<Static>, u32) {
        use checkers_rt::word::{K_CLO, K_PAP};
        let nodes = v.reachable(id);
        if !nodes.iter().any(|x| matches!(v.node(*x), SNode::Lam(_))) {
            return (v.clone(), id);
        }
        // Holders before what they hold: the functions of the lambdas the
        // value still holds once made so, those captured by a lambda they
        // are put into left out.
        let mut fns: crate::known::FxMap<u32, SNode> = Default::default();
        let mut general: crate::known::FxMap<u32, u32> = Default::default();
        let mut held: std::collections::HashSet<u32> = [id].into();
        for &x in nodes.iter().rev() {
            if !held.contains(&x) {
                continue;
            }
            match v.node(x) {
                SNode::Lam(code) => {
                    let f = self.lam_fn(Static::name(v, x), code, &[]).expect("no values to put in");
                    fns.insert(x, SNode::Code(f));
                }
                SNode::Obj { kind, fields, .. } if *kind == K_PAP => match v.node(fields[0]) {
                    SNode::Lam(code) if code.captured > 0 && fields.len() - 1 == code.captured => {
                        let caps: Vec<Arc<Ir>> = fields[1..].iter().map(|c| Arc::new(Static::ir(v, *c))).collect();
                        match self.lam_fn(Static::name(v, x), code, &caps) {
                            Some(f) => {
                                fns.insert(x, SNode::Code(f));
                            }
                            None => {
                                general.insert(x, self.lam_general(code));
                                held.extend(&fields[1..]);
                            }
                        }
                    }
                    _ => held.extend(fields),
                },
                n => held.extend(n.parts()),
            }
        }
        let mut out = Static::default();
        let mut at: crate::known::FxMap<u32, u32> = Default::default();
        for &x in nodes.iter().filter(|x| held.contains(x)) {
            let n = match (fns.remove(&x), v.node(x)) {
                (Some(n), _) => n,
                (None, SNode::Obj { fields, .. }) if general.contains_key(&x) => {
                    let f = out.add(SNode::Code(general[&x]));
                    SNode::Obj { kind: K_CLO, tag: 0, fields: std::iter::once(f).chain(fields[1..].iter().map(|f| at[f])).collect() }
                }
                (None, SNode::Obj { kind, tag, fields }) => SNode::Obj { kind: *kind, tag: *tag, fields: fields.iter().map(|f| at[f]).collect() },
                (None, SNode::Array { layout, elems }) => SNode::Array { layout: *layout, elems: elems.iter().map(|f| at[f]).collect() },
                (None, n) => n.clone(),
            };
            let y = out.add(n);
            at.insert(x, y);
        }
        (Arc::new(out), at[&id])
    }

    /// The function of a lambda's code known when compiling, with the
    /// values it captured (`caps`, closed code) put in: closed, so its
    /// closure is static. One per program for each such value (`key`, its
    /// static data's name). `None` where the values aren't put in: in code
    /// that isn't folded, whose values are read back (`eval::lam_code`), so
    /// that a lambda keeps the code it is written with; and where that code
    /// is being compiled inside itself with values that grew
    /// (`Specs::lambda`).
    fn lam_fn(&mut self, key: crate::known::Name, code: &Arc<LamCode>, caps: &[Arc<Ir>]) -> Option<u32> {
        if let Some(f) = self.p.lam_fns.get(&key) {
            return Some(*f);
        }
        let o = self.lam_owner(code);
        // The code as written is where a chain begins, as a definition's is.
        let mut here = o;
        if !caps.is_empty() {
            if !self.p.fold {
                return None;
            }
            here = self.p.specs.borrow_mut().lambda(self.here, code, caps, (o != NO_OWNER).then_some(DefId(o)))?;
        }
        let ir = self.lam_ir(&crate::native::ir::apply_closed(&code.ir, caps), o, here);
        let saved = (std::mem::replace(&mut self.owner, o), std::mem::replace(&mut self.here, here));
        let f = self.closed_lambda(&ir);
        (self.owner, self.here) = saved;
        self.p.lam_fns.insert(key, f);
        Some(f)
    }

    /// The function of a lambda's code known when compiling that reads the
    /// values it captured from its closure when it runs: one per program
    /// for the code, whatever the values.
    fn lam_general(&mut self, code: &Arc<LamCode>) -> u32 {
        if let Some(f) = self.p.lam_generals.get(code) {
            return *f;
        }
        let o = self.lam_owner(code);
        let ir = Arc::new(self.lam_ir(&code.ir, o, o));
        let m = code.captured;
        let func = self.p.funcs.len() as u32;
        if self.p.keep_lambdas {
            let under = under_lams(&ir, m);
            let Ir::Lam(o, b) = under else { unreachable!("a lambda") };
            self.p.lambdas.insert(func, LamSource { ir: Arc::new(Ir::Lam(*o, b.clone())), captured: (0..m).rev().collect() });
        }
        self.p.funcs.push(Func {
            name: format!("lambda{func}"),
            owner: o,
            kind: FnKind::Lambda { captured: (0..m as u32).collect() },
            params: Vec::new(),
            body: E::Erased,
            nvars: 0,
            rets: 1,
            bounds: HashMap::new(),
        });
        self.p.lam_generals.insert(code.clone(), func);
        self.p.wanted.push(Wanted::Lambda { func, ir, captured: m, owner: o, here: o });
        func
    }

    /// The definition whose code a lambda's is.
    fn lam_owner(&self, code: &LamCode) -> u32 {
        match &*code.ir {
            Ir::Lam(o, _) => o.map_or(NO_OWNER, |d| d.0),
            _ => self.owner,
        }
    }

    /// A lambda's code known when compiling, `owner`'s, inlined and folded
    /// (as code `here`) as its definition's code is, so that it is the
    /// function of the same lambda written in a function's code. In code
    /// whose values are read back it is as it is, so that it reads back so.
    fn lam_ir(&mut self, ir: &Ir, owner: u32, here: u32) -> Ir {
        if self.p.keep_lambdas {
            return shift(ir, 0);
        }
        let ir = Arc::new(self.inliner(|i| i.program(ir, (owner != NO_OWNER).then_some(DefId(owner)))));
        let ir = if owner == NO_OWNER { ir } else { self.fold(here, ir) };
        self.float_in(&ir)
    }

    /// A `par` component: a closure taking `()`.
    fn thunk(&mut self, x: &Ir, ctx: &[V]) -> E {
        let lam = Ir::Lam(Some(DefId(self.owner)), Arc::new(shift(x, 1)));
        self.lambda(&lam, ctx)
    }

    fn call(&mut self, h: &Ir, args: &[Arc<Ir>], ctx: &mut Vec<V>, tail: bool) -> E {
        if let Ir::Global(d) = h {
            match self.shape(d.0) {
                Some(DefShape::Fn { func, arity }) if args.len() >= arity => {
                    let es: Vec<E> = args[..arity].iter().map(|a| self.expr(a, ctx, false)).collect();
                    let rest: Vec<E> = args[arity..].iter().map(|a| self.expr(a, ctx, false)).collect();
                    if rest.is_empty() {
                        return E::Call { f: func, args: es, tail };
                    }
                    let inner = E::Call { f: func, args: es, tail: false };
                    return E::Apply { f: Box::new(inner), args: rest, tail };
                }
                // A builtin that may update an argument in place is called
                // through its wrapper, which owns its arguments (#624).
                Some(DefShape::Builtin { sym, keep, wrap }) if args.len() >= keep.len() && checkers_rt::builtins::OWNING.contains(&sym) => {
                    let es: Vec<E> = args.iter().map(|a| self.expr(a, ctx, false)).collect();
                    let (now, rest) = es.split_at(keep.len());
                    let call = E::Call { f: wrap, args: now.to_vec(), tail: tail && rest.is_empty() };
                    if rest.is_empty() {
                        return call;
                    }
                    return E::Apply { f: Box::new(call), args: rest.to_vec(), tail };
                }
                Some(DefShape::Builtin { sym, keep, .. }) if args.len() >= keep.len() => {
                    let kept: Vec<E> = args[..keep.len()]
                        .iter()
                        .zip(&keep)
                        .filter(|(_, k)| **k)
                        .map(|(a, _)| a.clone())
                        .collect::<Vec<_>>()
                        .iter()
                        .map(|a| self.expr(a, ctx, false))
                        .collect();
                    let rest: Vec<E> = args[keep.len()..].iter().map(|a| self.expr(a, ctx, false)).collect();
                    let call = self.borrow(BOp::Builtin(sym), kept);
                    if rest.is_empty() {
                        return call;
                    }
                    return E::Apply { f: Box::new(call), args: rest, tail };
                }
                _ => {}
            }
        }
        let f = self.expr(h, ctx, false);
        let es = args.iter().map(|a| self.expr(a, ctx, false)).collect();
        E::Apply { f: Box::new(f), args: es, tail }
    }
}

/// Shift free de Bruijn indices of `ir` up by `k` (for wrapping in a lambda).
fn shift(ir: &Ir, k: usize) -> Ir {
    crate::native::ir::shift(ir, k, 0)
}

/// The definitions code refers to.
pub fn globals_in(ir: &Ir, out: &mut Vec<DefId>) {
    crate::native::ir::globals_in(ir, out)
}

/// Free variables of an expression.
pub fn free_vars(e: &E) -> BTreeSet<V> {
    let mut s = BTreeSet::new();
    fv(e, &mut s);
    s
}

fn fv(e: &E, s: &mut BTreeSet<V>) {
    match e {
        E::Var(v) => {
            s.insert(*v);
        }
        E::Let(x, a, b) => {
            fv(a, s);
            let mut inner = BTreeSet::new();
            fv(b, &mut inner);
            inner.remove(x);
            s.extend(inner);
        }
        E::Call { args, .. } | E::Tuple(args) | E::Par(args) | E::Multi(args) => args.iter().for_each(|a| fv(a, s)),
        E::LetMulti(xs, a, b) => {
            fv(a, s);
            let mut inner = BTreeSet::new();
            fv(b, &mut inner);
            for x in xs {
                inner.remove(x);
            }
            s.extend(inner);
        }
        E::Con { fields, reuse, .. } => {
            fields.iter().for_each(|a| fv(a, s));
            if let Some(r) = reuse {
                s.insert(*r);
            }
        }
        E::Apply { f, args, .. } => {
            fv(f, s);
            args.iter().for_each(|a| fv(a, s));
        }
        E::MkClo { captured, .. } => s.extend(captured.iter().copied()),
        E::Borrow { args, drops, .. } => {
            args.iter().for_each(|a| fv(a, s));
            s.extend(drops.iter().copied());
        }
        E::Case { scrut, arms, lits, default } => {
            s.insert(*scrut);
            for a in arms {
                let mut inner = BTreeSet::new();
                fv(&a.body, &mut inner);
                for f in a.fields.iter().flatten() {
                    inner.remove(f);
                }
                s.extend(inner);
            }
            for (_, b) in lits {
                fv(b, s);
            }
            if let Some(d) = default {
                fv(d, s);
            }
        }
        E::Dup(x, b) | E::Drop(x, b) => {
            s.insert(*x);
            fv(b, s);
        }
        E::At(_, b) => fv(b, s),
        E::DropReuse(x, t, _, b) => {
            s.insert(*x);
            let mut inner = BTreeSet::new();
            fv(b, &mut inner);
            inner.remove(t);
            s.extend(inner);
        }
        _ => {}
    }
}
