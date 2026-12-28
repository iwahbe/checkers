//! Whether following what a type, a size or a function refers to ever ends.
//!
//! A type may hold itself at an argument made from its own (`Nest a` holding
//! `Nest (List a)`), and a function may call itself so: the instances
//! reached from one are then without end, and the prover can be told of
//! only some (§7.3). Which: an instance is *grown* where one of the same
//! declaration, on the way to it, is part of it, as `Nest Int` is of
//! `Nest (List Int)` (`embeds`). By Kruskal's tree theorem every endless
//! sequence of instances has two such, so stopping at grown instances
//! always ends, and one that isn't endless by growing is followed whole,
//! however long it is.
use super::smt::{Builder, Sort};
use crate::core::{ConId, DefId, Mult, Tm, TyId};
use crate::elab::{has_meta, Elab};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// An instance as a tree: a declaration applied to its arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub label: String,
    /// How large a number is; any other node, zero.
    pub size: num_bigint::BigUint,
    pub kids: Vec<Node>,
}

impl Node {
    pub fn new(label: impl Into<String>, kids: Vec<Node>) -> Node {
        Node { label: label.into(), size: num_bigint::BigUint::ZERO, kids }
    }

    /// Whether `self` is `of` grown: the same declaration, each of its
    /// arguments holding `of`'s, and not `of` itself.
    pub fn grown_from(&self, of: &Node) -> bool {
        self != of && couples(of, self, &mut HashMap::new())
    }
}

type Seen = HashMap<(*const Node, *const Node), bool>;

/// `a` is `b` with nodes left out.
fn embeds(a: &Node, b: &Node, seen: &mut Seen) -> bool {
    let key = (a as *const Node, b as *const Node);
    if let Some(r) = seen.get(&key) {
        return *r;
    }
    let r = couples(a, b, seen) || b.kids.iter().any(|k| embeds(a, k, seen));
    seen.insert(key, r);
    r
}

fn couples(a: &Node, b: &Node, seen: &mut Seen) -> bool {
    a.label == b.label && a.size <= b.size && a.kids.len() == b.kids.len() && a.kids.iter().zip(&b.kids).all(|(x, y)| embeds(x, y, seen))
}

/// The way from the instance asked for to one it refers to.
pub type Way = Vec<(Rc<Node>, Sort)>;

/// Whether `n` is an instance on `way`, grown.
pub fn grown(way: &[(Rc<Node>, Sort)], n: &Node) -> bool {
    way.iter().any(|(a, _)| n.grown_from(a))
}

/// A sort's parameters are written `T0`, `T1`, … in its declaration.
fn param(s: &Sort) -> Option<usize> {
    match s {
        Sort::Unin(n, xs) if xs.is_empty() => n.strip_prefix('T')?.parse().ok(),
        _ => None,
    }
}

/// Whether a declaration's parameter occurs in `s`.
pub fn mentions_param(s: &Sort) -> bool {
    param(s).is_some()
        || match s {
            Sort::Int | Sort::Bool | Sort::Str | Sort::Size => false,
            Sort::Seq(x) | Sort::Bag(x) => mentions_param(x),
            Sort::Data(_, xs) | Sort::Unin(_, xs) => xs.iter().any(mentions_param),
            Sort::Fun(p, r) => mentions_param(p) || mentions_param(r),
        }
}

/// A sort as a tree. A type constructor given to a function is a key
/// (`Builder::ty_funs`), which `key` gives the tree of.
pub fn sort_tree(s: &Sort, key: &dyn Fn(&str) -> Option<Node>) -> Node {
    let all = |xs: &[Sort]| xs.iter().map(|x| sort_tree(x, key)).collect();
    match s {
        Sort::Int => Node::new("Int", vec![]),
        Sort::Bool => Node::new("Bool", vec![]),
        Sort::Str => Node::new("Str", vec![]),
        Sort::Size => Node::new("Size", vec![]),
        Sort::Seq(x) => Node::new("Seq", vec![sort_tree(x, key)]),
        Sort::Bag(x) => Node::new("Bag", vec![sort_tree(x, key)]),
        Sort::Data(t, xs) => Node::new(format!("type {}", t.0), all(xs)),
        Sort::Unin(n, xs) => key(n).unwrap_or_else(|| Node::new(format!("sort {n}"), all(xs))),
        Sort::Fun(p, r) => Node::new("Fun", vec![sort_tree(p, key), sort_tree(r, key)]),
    }
}

/// The datatype sorts in `s`, outermost first.
fn datas<'s>(s: &'s Sort, out: &mut Vec<(TyId, &'s [Sort])>) {
    match s {
        Sort::Int | Sort::Bool | Sort::Str | Sort::Size => {}
        Sort::Seq(x) | Sort::Bag(x) => datas(x, out),
        Sort::Data(t, xs) => {
            out.push((*t, xs));
            xs.iter().for_each(|x| datas(x, out));
        }
        Sort::Unin(_, xs) => xs.iter().for_each(|x| datas(x, out)),
        Sort::Fun(p, r) => {
            datas(p, out);
            datas(r, out);
        }
    }
}

/// What the declarations of a program say of which instances are without
/// end.
pub struct Growth {
    /// Whether each type asked about is nested (`nested`).
    nested: RefCell<HashMap<TyId, bool>>,
    types: Families,
    /// The functions that call themselves at types made from their own
    /// (`remakes_types`).
    remaking: HashSet<DefId>,
}

/// The types that hold themselves at other arguments, through others or not.
#[derive(Default)]
struct Families {
    /// At values made from their own (`Count n`, holding `Count (n + 1)`),
    /// and the types those hold at their values: from one value of the
    /// first, the types reached are without end.
    valued: HashSet<TyId>,
    /// At types made from their own (`Nest a`, holding `Nest (List a)`).
    remade: HashSet<TyId>,
    /// Through a class's type (`next~Grow.Next s`, where an instance's `Next`
    /// holds the type again).
    by_class: HashSet<TyId>,
}

thread_local! {
    /// The last elaborator's `Growth`, found when it had that many
    /// definitions' bodies: a function is proved while later ones aren't
    /// elaborated yet.
    static LAST: RefCell<Option<(u64, usize, Rc<Growth>)>> = const { RefCell::new(None) };
}

/// `e`'s `Growth`.
pub fn growth(e: &Elab) -> Rc<Growth> {
    let bodies = e.g.defs.iter().filter(|d| d.body.is_some()).count();
    let last = LAST.with(|t| t.borrow().as_ref().filter(|t| (t.0, t.1) == (e.uid, bodies)).map(|t| t.2.clone()));
    last.unwrap_or_else(|| {
        let g = Rc::new(Growth { nested: RefCell::default(), types: families(e), remaking: remaking(e) });
        LAST.with(|t| *t.borrow_mut() = Some((e.uid, bodies, g.clone())));
        g
    })
}

impl Growth {
    /// Whether the sorts reached from datatype `id`'s, through its fields, are
    /// without end (`Nest a`, holding `Nest (List a)`; a type holding one). Z3
    /// makes a parametric datatype's instance with every one its fields reach,
    /// so such a type is given to it as one datatype for each instance a query
    /// looks into (§7.3).
    pub fn nested(&self, e: &Elab, id: TyId) -> bool {
        let found = self.nested.borrow().get(&id).copied();
        found.unwrap_or_else(|| {
            let r = endless(e, &self.types.by_class, id);
            self.nested.borrow_mut().insert(id, r);
            r
        })
    }

    /// Whether function `d` calls itself, through others or not, at a type made
    /// from one it was given (`depth [x]`): only such a function has instances
    /// without end. One that is given itself (`map (x => map … [x]) xs`) isn't,
    /// however its instances' types grow.
    pub fn remakes_types(&self, d: DefId) -> bool {
        self.remaking.contains(&d)
    }

    /// Whether type `id` holds itself at types made from its own: only such a
    /// type is ever grown. One that only holds another of a type it is held by
    /// (`List (String, Json)`, in the `Json` a `List Json` holds) isn't.
    pub fn remade(&self, id: TyId) -> bool {
        self.types.remade.contains(&id)
    }

    /// Whether what is said of type `id`'s values is said for every value the
    /// type may mention at once.
    pub fn valued(&self, id: TyId) -> bool {
        self.types.valued.contains(&id)
    }

    /// Whether type `id` holds itself through a class's type. Its sort can't be
    /// over the sort of that type, which is over this one's.
    pub fn by_class(&self, id: TyId) -> bool {
        self.types.by_class.contains(&id)
    }
}

/// `nested`, found by following the declarations at the type's own
/// parameters: another instance reaches what these do, with its arguments
/// put in, and what those reach.
fn endless(e: &Elab, by_class: &HashSet<TyId>, id: TyId) -> bool {
    struct At {
        id: TyId,
        args: Vec<Sort>,
        /// Whether an argument was made from the holder's, neither one of
        /// them nor the same whatever they are.
        made: bool,
        from: Option<usize>,
    }
    let mut fields: HashMap<TyId, Rc<Vec<Sort>>> = HashMap::new();
    let mut b = Builder::for_declarations(e);
    let (n, own) = b.declared_fields(id);
    fields.insert(id, Rc::new(own));
    let args = (0..n).map(|k| Sort::Unin(format!("T{k}"), vec![])).collect();
    let mut all = vec![At { id, args, made: false, from: None }];
    let mut seen: HashSet<(TyId, Vec<Sort>)> = HashSet::new();
    seen.insert((id, all[0].args.clone()));
    let mut todo = vec![0];
    let tree = |t: TyId, xs: &[Sort]| sort_tree(&Sort::Data(t, xs.to_vec()), &|_| None);
    while let Some(at) = todo.pop() {
        let here = all[at].id;
        if by_class.contains(&here) {
            return true;
        }
        let fs = fields.entry(here).or_insert_with(|| Rc::new(b.declared_fields(here).1)).clone();
        let mut held = Vec::new();
        fs.iter().for_each(|s| datas(s, &mut held));
        for (t, xs) in held {
            let made = xs.iter().any(|x| param(x).is_none() && mentions_param(x));
            let args: Vec<Sort> = xs.iter().map(|x| super::subst(x, &all[at].args)).collect();
            if !seen.insert((t, args.clone())) {
                continue;
            }
            let n = tree(t, &args);
            let (mut up, mut any) = (Some(at), made);
            while let Some(k) = up {
                if any && all[k].id == t && n.grown_from(&tree(t, &all[k].args)) {
                    return true;
                }
                any |= all[k].made;
                up = all[k].from;
            }
            all.push(At { id: t, args, made, from: Some(at) });
            todo.push(all.len() - 1);
        }
    }
    false
}

/// Whether `s` is `of`, or part of it.
pub fn within(s: &Sort, of: &Sort) -> bool {
    s == of
        || match of {
            Sort::Int | Sort::Bool | Sort::Str | Sort::Size => false,
            Sort::Seq(x) | Sort::Bag(x) => within(s, x),
            Sort::Data(_, xs) | Sort::Unin(_, xs) => xs.iter().any(|x| within(s, x)),
            Sort::Fun(p, r) => within(s, p) || within(s, r),
        }
}

fn remaking(e: &Elab) -> HashSet<DefId> {
    let result = |t: &Tm| {
        let mut t = t;
        while let Tm::Pi(_, _, _, _, b, _) = t {
            t = b;
        }
        t.head().clone()
    };
    // A class's function may be any of its instances'.
    let mut instances: HashMap<TyId, Vec<usize>> = HashMap::new();
    for d in &e.dict_defs {
        if let Tm::TyCon(c) | Tm::TyConApp(c, _) = result(&e.g.defs[d.0 as usize].ty) {
            instances.entry(c).or_default().push(d.0 as usize);
        }
    }
    let class_of = |d: DefId| {
        let mut t = &e.g.defs[d.0 as usize].ty;
        while let Tm::Pi(_, _, _, a, b, _) = t {
            if let Tm::TyCon(c) | Tm::TyConApp(c, _) = a.head() {
                if e.class_defs.contains_key(c) {
                    return Some(*c);
                }
            }
            t = b;
        }
        None
    };
    /// Each definition mentioned in `t`, and whether at a type made from
    /// others.
    fn mentions(t: &Tm, out: &mut Vec<(DefId, bool)>) {
        let (h, args) = t.spine();
        if let Tm::Def(d) = h {
            // Types are given erased.
            let (mut at, mut made) = (t, false);
            while let Tm::App(f, a, _, m, _) = at {
                if *m == Mult::Zero && !matches!(**a, Tm::Var(_)) {
                    let mut fv = std::collections::BTreeSet::new();
                    crate::core::free_vars(a, 0, &mut fv);
                    made |= !fv.is_empty() || has_meta(a);
                }
                at = f;
            }
            out.push((*d, made));
        }
        if args.is_empty() {
            h.any_sub(|x, _| {
                mentions(x, out);
                false
            });
        } else {
            if !matches!(h, Tm::Def(_)) {
                mentions(h, out);
            }
            args.iter().for_each(|a| mentions(a, out));
        }
    }
    let mut calls: Vec<Vec<(usize, bool)>> = Vec::new();
    for (k, info) in e.g.defs.iter().enumerate() {
        let mut found = Vec::new();
        if let Some(b) = &info.body {
            mentions(b, &mut found);
        }
        let mut to: Vec<(usize, bool)> = found.into_iter().map(|(d, made)| (d.0 as usize, made)).collect();
        if e.class_methods.contains(&DefId(k as u32)) {
            if let Some(c) = class_of(DefId(k as u32)) {
                to.extend(instances.get(&c).into_iter().flatten().map(|d| (*d, false)));
            }
        }
        calls.push(to);
    }
    let edges: Vec<Vec<usize>> = calls.iter().map(|to| to.iter().map(|x| x.0).collect()).collect();
    let mut out = HashSet::new();
    for scc in crate::elab::order::sccs(&edges) {
        let own: HashSet<usize> = scc.iter().copied().collect();
        if scc.iter().any(|v| calls[*v].iter().any(|(w, made)| *made && own.contains(w))) {
            out.extend(scc.into_iter().map(|v| DefId(v as u32)));
        }
    }
    out
}

/// A type's mention of another, or of a function making one: a datatype
/// or a definition.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Named {
    Type(TyId),
    Def(DefId),
}

/// One type's mention of another.
struct Mention {
    of: Named,
    types: Args,
    values: Args,
    /// Its type arguments, where each is a variable of the type's own.
    vars: Option<Vec<usize>>,
}

/// A mention, between types and definitions by number.
#[derive(Clone, Copy)]
struct Holds {
    to: usize,
    types: Args,
    values: Args,
    /// Whether the types it is at are smaller: each inside one that an
    /// instance is for (`Seq.Elem (Split s)`, a `View s`).
    less: bool,
}

/// A mention's arguments: none but what is written out, some of the type's
/// own as they are, or some made from them (`n + 1`, `List a`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Args {
    Closed,
    Passed,
    Made,
}

fn families(e: &Elab) -> Families {
    // Whether a definition is a type, or makes one.
    let makes_type = |d: DefId| {
        let mut t = &e.g.defs[d.0 as usize].ty;
        while let Tm::Pi(_, _, _, _, b, _) = t {
            t = b;
        }
        matches!(t, Tm::Univ(_))
    };
    fn is_type(t: &Tm) -> bool {
        match t {
            Tm::Pi(_, _, _, _, b, _) => is_type(b),
            t => matches!(t, Tm::Univ(_)),
        }
    }
    fn mentions(e: &Elab, t: &Tm, makes_type: &dyn Fn(DefId) -> bool, depth: usize, out: &mut Vec<Mention>) {
        let (h, args) = t.spine();
        let (named, first, params): (Named, &[Tm], Vec<&Tm>) = match h {
            Tm::TyCon(id) => (Named::Type(*id), &[], e.g.tys[id.0 as usize].params.iter().map(|p| &p.1).collect()),
            Tm::TyConApp(id, v) => (Named::Type(*id), v, e.g.tys[id.0 as usize].params.iter().map(|p| &p.1).collect()),
            Tm::Def(d) if makes_type(*d) => {
                let mut ps = Vec::new();
                let mut t = &e.g.defs[d.0 as usize].ty;
                while let Tm::Pi(_, _, _, a, b, _) = t {
                    ps.push(&**a);
                    t = b;
                }
                (Named::Def(*d), &[], ps)
            }
            Tm::Def(_) | Tm::ConApp(..) | Tm::PrimApp(..) => return,
            _ => {
                t.any_sub(|x, k| {
                    mentions(e, x, makes_type, depth + k, out);
                    false
                });
                return;
            }
        };
        let mut vars = Some(Vec::new());
        let (mut types, mut values) = (Args::Closed, Args::Closed);
        let mut given = 0;
        for a in first.iter().chain(args.iter().map(|a| &***a)) {
            let mut fv = std::collections::BTreeSet::new();
            crate::core::free_vars(a, 0, &mut fv);
            let of = match a {
                Tm::Var(_) => Args::Passed,
                _ if fv.is_empty() && !has_meta(a) => Args::Closed,
                _ => Args::Made,
            };
            let param = params.get(given);
            if param.is_none_or(|p| is_type(p)) {
                mentions(e, a, makes_type, depth, out);
                types = types.max(of);
                match (a, &mut vars) {
                    (Tm::Var(i), Some(vs)) if *i >= depth => vs.push(i - depth),
                    _ => vars = None,
                }
            } else if param.is_none_or(|p| !matches!(p.head(), Tm::TyCon(c) | Tm::TyConApp(c, _) if e.class_defs.contains_key(c))) {
                values = values.max(of);
            }
            given += 1;
        }
        // A type constructor, given to another type: applied there to any.
        if given < params.len() {
            (types, values, vars) = (Args::Made, Args::Made, None);
        }
        out.push(Mention { of: named, types, values, vars });
    }
    let types = e.g.tys.len();
    let index = |n: &Named| match n {
        Named::Type(t) => t.0 as usize,
        Named::Def(d) => types + d.0 as usize,
    };
    let mut holds: Vec<Vec<Holds>> = vec![Vec::new(); types + e.g.defs.len()];
    let mut add = |k: usize, ts: Vec<&Tm>| {
        let mut out = Vec::new();
        ts.into_iter().for_each(|t| mentions(e, t, &makes_type, 0, &mut out));
        holds[k] = out.iter().map(|m| Holds { to: index(&m.of), types: m.types, values: m.values, less: false }).collect();
    };
    for (k, t) in e.g.tys.iter().enumerate() {
        add(k, t.ctors.iter().flat_map(|c| e.g.cons[c.0 as usize].fields.iter().map(|f| &f.3)).collect());
    }
    for (k, d) in e.g.defs.iter().enumerate() {
        if makes_type(DefId(k as u32)) {
            add(types + k, d.body.iter().collect());
        }
    }
    // A class's type is any of its instances'.
    let mut classes: HashMap<(ConId, usize), usize> = HashMap::new();
    for k in 0..e.g.defs.len() {
        if let Some((c, i, _)) = e.g.assoc_def(DefId(k as u32)) {
            classes.insert((c, i), types + k);
        }
    }
    for d in &e.dict_defs {
        let def = &e.g.defs[d.0 as usize];
        let (Some(mut b), mut ty) = (def.body.as_ref(), &def.ty) else { continue };
        while let (Tm::Lam(_, _, _, x), Tm::Pi(_, _, _, _, y, _)) = (b, ty) {
            (b, ty) = (x, y);
        }
        // The class's arguments that are variables: not made smaller.
        let (at, more) = ty.spine();
        let of: &[Tm] = if let Tm::TyConApp(_, v) = at { v } else { &[] };
        let whole: Vec<usize> = of.iter().chain(more.iter().map(|a| &***a)).filter_map(|a| if let Tm::Var(i) = a { Some(*i) } else { None }).collect();
        let (h, args) = b.spine();
        let (c, first): (&ConId, &[Tm]) = match h {
            Tm::Con(c) => (c, &[]),
            Tm::ConApp(c, first) => (c, first),
            _ => continue,
        };
        let args = first.iter().chain(args.iter().map(|a| &***a));
        let n = e.g.arity_ty(e.g.cons[c.0 as usize].ty);
        for (i, t) in args.skip(n).enumerate() {
            if let Some(k) = classes.get(&(*c, i)) {
                let mut out = Vec::new();
                mentions(e, t, &makes_type, 0, &mut out);
                holds[*k].extend(out.iter().map(|m| Holds {
                    to: index(&m.of),
                    types: m.types,
                    values: m.values,
                    less: m.vars.as_ref().is_some_and(|vs| vs.iter().all(|v| !whole.contains(v)) && !vs.is_empty()),
                }));
            }
        }
    }
    let by_class: HashSet<usize> = classes.into_values().collect();
    let edges: Vec<Vec<usize>> = holds.iter().map(|to| to.iter().map(|h| h.to).collect()).collect();
    let (mut valued, mut remade, mut looped): (HashSet<usize>, HashSet<usize>, HashSet<usize>) = Default::default();
    for scc in crate::elab::order::sccs(&edges) {
        let own: HashSet<usize> = scc.iter().copied().collect();
        let held = || scc.iter().flat_map(|v| &holds[*v]).filter(|h| own.contains(&h.to));
        // One that only comes back at smaller types ends.
        let made = held().any(|h| h.types == Args::Made);
        if scc.len() > 1 && scc.iter().any(|v| by_class.contains(v)) && (made || loops(&scc, |v| holds[v].iter().filter(|h| !h.less).map(|h| h.to).collect())) {
            looped.extend(&scc);
        }
        if made {
            remade.extend(&scc);
        }
        if held().any(|h| h.values == Args::Made) {
            valued.extend(&scc);
        }
    }
    let mut todo: Vec<usize> = valued.iter().copied().collect();
    while let Some(v) = todo.pop() {
        for h in &holds[v] {
            if h.values != Args::Closed && valued.insert(h.to) {
                todo.push(h.to);
            }
        }
    }
    let ids = |s: HashSet<usize>| s.into_iter().filter(|v| *v < types).map(|v| TyId(v as u32)).collect();
    Families { valued: ids(valued), remade: ids(remade), by_class: ids(looped) }
}

/// Whether a way by `next` from one of `of`, among them, comes back to it.
fn loops(of: &[usize], next: impl Fn(usize) -> Vec<usize>) -> bool {
    let at: HashMap<usize, usize> = of.iter().enumerate().map(|(k, v)| (*v, k)).collect();
    let edges: Vec<Vec<usize>> = of.iter().map(|v| next(*v).iter().filter_map(|w| at.get(w).copied()).collect()).collect();
    crate::elab::order::sccs(&edges).iter().any(|c| c.len() > 1 || edges[c[0]].contains(&c[0]))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(label: &str, kids: Vec<Node>) -> Node {
        Node::new(label, kids)
    }

    #[test]
    fn an_argument_wrapped_is_grown() {
        let int = || at("Int", vec![]);
        let nest = |x| at("Nest", vec![x]);
        let list = |x| at("List", vec![x]);
        assert!(nest(list(int())).grown_from(&nest(int())));
        assert!(nest(list(list(int()))).grown_from(&nest(list(int()))));
        assert!(!nest(int()).grown_from(&nest(int())));
        assert!(!nest(int()).grown_from(&nest(list(int()))));
        assert!(!nest(list(at("Bool", vec![]))).grown_from(&nest(int())));
        assert!(!list(nest(int())).grown_from(&nest(int())));
    }

    /// Two chains of pairs that differ only at the end: compared at each
    /// pair of places once, not along every way through both.
    #[test]
    fn long_chains_are_compared_quickly() {
        let chain = |n: usize, end: &str| (0..n).fold(at(end, vec![]), |t, _| at("Pair", vec![at("Int", vec![]), t]));
        assert!(!chain(200, "Bool").grown_from(&chain(150, "Str")));
        assert!(chain(200, "Bool").grown_from(&chain(150, "Bool")));
    }
}
