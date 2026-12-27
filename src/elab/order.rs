//! The order declarations are checked in (#557): by what they use, not by
//! where they are in the file.
//!
//! Each declaration has a *head* (a type's constructors, a constant's value,
//! a function's or lemma's signature) and, for functions and lemmas, a
//! *body*. A head needs the heads of the names it mentions; where it
//! mentions a function inside a type (`f~format_type ps`) or in a constant's
//! value, it needs that function's body too, since the type or value may
//! have to be computed. A body needs the heads of what it mentions, and
//! comes after the bodies of the functions it calls where recursion allows
//! (a soft edge), so their values can be known in it. Bodies never wait
//! for bodies otherwise, so recursion is free. A head that needs itself
//! (through any chain) is an error, except among types, which may be
//! mutually recursive.

use crate::syntax::ast::{self, Block, Constraint, DeclKind, Expr, ExprKind, PatKind, Pattern, Stmt};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Node {
    Head(usize),
    Body(usize),
    /// The dictionaries of the instances of one class: `Some(k)`, the
    /// module's class whose record is declaration `k`; `None`, every
    /// instance of another module's class at no type of the module's. A
    /// function or lemma that may use one of them needs this one node, and
    /// it needs them all, rather than each needing each (functions times
    /// instances edges, #926). Never in a group of `Plan`.
    Dicts(Option<usize>),
    /// The dictionaries of the instances of other modules' classes at the
    /// module's type `k` (`instance Ord Digit`, `instance Seq (Set a)`).
    /// Never in a group of `Plan`.
    TypeDicts(usize),
    /// The types the instance whose dictionary is declaration `k` gives for
    /// its class's types (`type Elem = Bool`), and the instances its class's
    /// clauses bring: known before what may read them from the dictionary,
    /// whose own body comes after every member's signature.
    Types(usize),
}

impl Node {
    /// The declaration a head or body is of.
    pub fn decl(self) -> usize {
        match self {
            Node::Head(k) | Node::Body(k) | Node::Types(k) => k,
            Node::Dicts(_) | Node::TypeDicts(_) => unreachable!("the dictionaries' node is no declaration's"),
        }
    }
}

/// The checking order, as groups (a group is several mutually recursive
/// types, or one node), and the cycles that make it impossible.
pub struct Plan {
    pub groups: Vec<Vec<Node>>,
    /// Each a chain of declaration indices, first = last.
    pub cycles: Vec<Vec<usize>>,
    /// The declarations a cycle leaves unchecked: those of its groups.
    pub unchecked: Vec<usize>,
}

/// The types given for classes' types, by an instance or as a default (§9.8).
pub struct ClassTypes<'a> {
    /// Declarations with such a type, each with the one checking the type,
    /// which comes first.
    pub typed: &'a [(usize, usize)],
    /// What a class asks of a default, by the declaration checking it.
    pub asked: HashMap<usize, Vec<&'a Expr>>,
    /// The declarations checking that such a type is one.
    pub checks: HashSet<usize>,
    /// What the class's defaults an instance takes name of the class, by the
    /// name put for it in the copy (`Elab::default_refs`): the instance's
    /// own function or lemma, which it may be.
    pub own: HashMap<String, &'a str>,
}

/// `dicts`: the declarations building instances' dictionaries (#615), each
/// with its class's record where the class is the module's. Instances
/// aren't named, so any function or lemma may need an instance of another
/// module's class (an operator, or a function imported with a clause, finds
/// it); one of the module's classes is found only through what mentions the
/// class, so only a function or lemma that reaches the class needs them.
/// `classes`: this module's classes and their functions' and lemmas' names,
/// so that `C.f` needs `f` as `f` does. `after`: bodies checked after
/// others' (a default's copy at an instance after the default, #338).
/// `members`: each instance's functions and lemmas, with its dictionary.
/// `types`: the checks of the types given for classes' types.
pub fn plan(m: &ast::Module, dicts: &[(usize, Option<usize>)], classes: &[(String, Vec<String>)], after: &[(usize, usize)], members: &[(usize, usize)], types: &ClassTypes) -> Plan {
    let ClassTypes { typed, asked, checks, own } = types;
    let is_type_check = |k: usize| checks.contains(&k);
    // Module-level names → declaration index (constructors → their type).
    let mut names: HashMap<&str, usize> = HashMap::new();
    for (k, d) in m.decls.iter().enumerate() {
        match &d.kind {
            DeclKind::Fn { name, .. }
            | DeclKind::Lemma { name, .. }
            | DeclKind::Const { name, .. }
            | DeclKind::Alias { name, .. } => {
                names.insert(&name.name, k);
            }
            DeclKind::Enum { name, ctors, .. } => {
                names.insert(&name.name, k);
                for c in ctors {
                    names.entry(&c.name.name).or_insert(k);
                }
            }
            DeclKind::Record { name, .. } => {
                names.insert(&name.name, k);
            }
            DeclKind::Class { .. } | DeclKind::Instance { .. } => {}
        }
    }
    // `C.f`: a class's function or lemma, by its class's name (#268).
    let mut qualified: Vec<(String, usize)> = Vec::new();
    for (c, fs) in classes {
        for f in fs {
            if let Some(&k) = names.get(f.as_str()) {
                qualified.push((format!("{c}.{f}"), k));
            }
        }
    }
    names.extend(qualified.iter().map(|(n, k)| (n.as_str(), *k)));
    let own: Vec<(&str, usize)> = own.iter().filter_map(|(n, f)| Some((n.as_str(), *names.get(f)?))).collect();
    names.extend(own);
    let is_type = |k: usize| matches!(m.decls[k].kind, DeclKind::Enum { .. } | DeclKind::Record { .. } | DeclKind::Alias { .. });
    let has_body = |k: usize| matches!(m.decls[k].kind, DeclKind::Fn { .. } | DeclKind::Lemma { .. });

    let mut edges: HashMap<Node, HashSet<Node>> = HashMap::new();
    // Soft edges only order checking: a body that uses a function comes
    // after that function's body, where possible: its result's type may be
    // inferred there, and its values can be known in the body (§8.9: a
    // module's functions are proved in dependency order, on demand).
    let mut soft: HashMap<Node, HashSet<Node>> = HashMap::new();
    let mut need = |from: Node, refs: &Refs, computed: bool| {
        let e = edges.entry(from).or_default();
        for (n, in_type) in &refs.0 {
            let Some(&k) = names.get(n.as_str()) else { continue };
            e.insert(Node::Head(k));
            if (computed || *in_type) && has_body(k) {
                e.insert(Node::Body(k));
            } else if matches!(from, Node::Body(u) if u != k) && has_body(k) {
                soft.entry(from).or_default().insert(Node::Body(k));
            }
        }
    };
    for (k, d) in m.decls.iter().enumerate() {
        let mut head = Refs::default();
        let mut body = Refs::default();
        match &d.kind {
            DeclKind::Fn { params, result, constraints, decreasing, body: b, .. } => {
                let mut bound: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                bound.extend(result.iter().map(|r| r.name.clone()));
                head.constraints(constraints, &bound);
                if let Some(e) = decreasing {
                    head.expr(e, &bound, false);
                }
                body.block(b, &bound);
                for e in asked.get(&k).into_iter().flatten() {
                    body.expr(e, &bound, false);
                }
                need(Node::Head(k), &head, false);
                need(Node::Body(k), &body, false);
            }
            DeclKind::Lemma { params, constraints, decreasing, lets, ensures, proof, .. } => {
                let mut bound: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                head.constraints(constraints, &bound);
                for (p, e) in lets {
                    head.expr(e, &bound, false);
                    p.binds(&mut bound);
                }
                if let Some(e) = decreasing {
                    head.expr(e, &bound, false);
                }
                head.expr(ensures, &bound, false);
                if let Some(b) = proof {
                    body.block(b, &bound);
                }
                need(Node::Head(k), &head, false);
                need(Node::Body(k), &body, false);
            }
            DeclKind::Const { value, .. } => {
                head.expr(value, &[], false);
                need(Node::Head(k), &head, true);
            }
            DeclKind::Enum { params, constraints, ctors, .. } => {
                let bound: Vec<String> = params.iter().map(|p| p.name.name.clone()).collect();
                head.constraints(constraints, &bound);
                for c in ctors {
                    let mut b = bound.clone();
                    b.extend(c.params.iter().map(|p| p.name.clone()));
                    head.constraints(&c.constraints, &b);
                }
                need(Node::Head(k), &head, false);
            }
            DeclKind::Record { params, constraints, fields, .. } => {
                let mut bound: Vec<String> = params.iter().map(|p| p.name.name.clone()).collect();
                head.constraints(constraints, &bound);
                for f in fields {
                    head.expr(&f.ty, &bound, true);
                    bound.push(f.name.name.clone());
                    for p in &f.preds {
                        head.expr(p, &bound, false);
                    }
                }
                need(Node::Head(k), &head, false);
            }
            DeclKind::Alias { params, constraints, .. } => {
                let mut bound: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                bound.push("$subject".into());
                head.constraints(constraints, &bound);
                need(Node::Head(k), &head, false);
            }
            DeclKind::Class { .. } | DeclKind::Instance { .. } => {}
        }
    }
    // An instance's types need what they mention, and its members'
    // signatures, which may read them from its dictionary, need them.
    for &(d, _) in dicts {
        let mut refs = Refs::default();
        for t in types_given(&m.decls[d]) {
            refs.expr(t, &[], true);
        }
        need(Node::Types(d), &refs, false);
    }
    for &(d, _) in dicts {
        edges.entry(Node::Types(d)).or_default().insert(Node::Head(d));
    }
    for &(k, d) in members {
        edges.entry(Node::Head(k)).or_default().insert(Node::Types(d));
    }
    for &(k, j) in *typed {
        let from = if dicts.iter().any(|(d, _)| *d == k) { Node::Types(k) } else { Node::Head(k) };
        edges.entry(from).or_default().insert(Node::Body(j));
    }
    // A function or lemma may use an instance (#615), except a builtin,
    // whose body is in the runtime: the prelude's `valid_utf8`, which
    // `String`'s field uses, comes before `String`'s own instances (#170).
    // A dictionary's own needs are its body's; the instances its class's
    // clauses bring are found with its types.
    let builtin = |k: usize| matches!(&m.decls[k].kind, DeclKind::Fn { body, .. } if super::decls::is_builtin(body));
    let is_dict: HashSet<usize> = dicts.iter().map(|(d, _)| *d).collect();
    let uses_dicts = |k: usize| has_body(k) && !is_dict.contains(&k) && !is_type_check(k) && !builtin(k);
    // An instance of another module's class is found by its types: only
    // what has a value of one of them can need it, so only what reaches
    // one of the module's types it is at (`instance Ord Digit`: `Digit`).
    // One at none of the module's types: from anywhere.
    // What needs a dictionary comes after the types it gives too, where
    // possible (`giving`): a type may mention a function that itself may
    // need the dictionary.
    let mut at_types: Vec<usize> = Vec::new();
    let mut giving: HashMap<Node, HashSet<Node>> = HashMap::new();
    for &(d, class) in dicts {
        match class {
            Some(_) => {
                edges.entry(Node::Dicts(class)).or_default().insert(Node::Head(d));
                giving.entry(Node::Dicts(class)).or_default().insert(Node::Types(d));
            }
            None => {
                let ts = instance_types(m, d, &names, &edges, &is_type);
                if ts.is_empty() {
                    edges.entry(Node::Dicts(None)).or_default().insert(Node::Head(d));
                    giving.entry(Node::Dicts(None)).or_default().insert(Node::Types(d));
                }
                for t in ts {
                    edges.entry(Node::TypeDicts(t)).or_default().insert(Node::Head(d));
                    giving.entry(Node::TypeDicts(t)).or_default().insert(Node::Types(d));
                    at_types.push(t);
                }
            }
        }
    }
    if edges.contains_key(&Node::Dicts(None)) {
        for k in (0..m.decls.len()).filter(|k| uses_dicts(*k)) {
            edges.entry(Node::Head(k)).or_default().insert(Node::Dicts(None));
            edges.entry(Node::Body(k)).or_default().insert(Node::Dicts(None));
        }
        for &(d, _) in dicts {
            edges.entry(Node::Types(d)).or_default().insert(Node::Dicts(None));
        }
    }
    // The module's class: only from what reaches it, through what it needs
    // (its functions, a clause, a type mentioning it). Reaching a class
    // reaches its instances' dictionaries too: one that mentions another
    // class (its context) is found with that class's. So does reaching a
    // type its instances of other modules' classes. A signature some of
    // whose types are inferred reaches what its body does; a body, what
    // its signature does.
    let mut local: Vec<usize> = dicts.iter().filter_map(|(_, c)| *c).collect();
    local.sort_unstable();
    local.dedup();
    at_types.sort_unstable();
    at_types.dedup();
    if !local.is_empty() || !at_types.is_empty() {
        let mut through = edges.clone();
        for &c in &local {
            through.entry(Node::Head(c)).or_default().insert(Node::Dicts(Some(c)));
        }
        for &t in &at_types {
            through.entry(Node::Head(t)).or_default().insert(Node::TypeDicts(t));
        }
        for k in (0..m.decls.len()).filter(|k| has_body(*k)) {
            through.entry(Node::Body(k)).or_default().insert(Node::Head(k));
            if inferred(&m.decls[k].kind) {
                through.entry(Node::Head(k)).or_default().insert(Node::Body(k));
            }
        }
        let mut targets: Vec<usize> = local.iter().chain(&at_types).copied().collect();
        targets.sort_unstable();
        targets.dedup();
        let users: Vec<Node> = (0..m.decls.len()).filter(|k| uses_dicts(*k)).flat_map(|k| [Node::Head(k), Node::Body(k)]).chain(dicts.iter().map(|(d, _)| Node::Types(*d))).collect();
        let reached = reaching(&users, &through, &targets);
        for (n, ks) in users.iter().zip(reached) {
            let e = edges.entry(*n).or_default();
            for k in ks {
                if local.binary_search(&k).is_ok() {
                    e.insert(Node::Dicts(Some(k)));
                }
                if at_types.binary_search(&k).is_ok() {
                    e.insert(Node::TypeDicts(k));
                }
            }
        }
    }
    for &(k, j) in after {
        edges.entry(Node::Body(k)).or_default().insert(Node::Body(j));
    }
    // A body comes after its own head.
    for k in 0..m.decls.len() {
        if has_body(k) {
            edges.entry(Node::Body(k)).or_default().insert(Node::Head(k));
        }
    }

    // Nodes, in file order (so independent declarations keep it).
    let mut nodes = Vec::new();
    for k in 0..m.decls.len() {
        nodes.push(Node::Head(k));
        if has_body(k) {
            nodes.push(Node::Body(k));
        }
        if is_dict.contains(&k) {
            nodes.push(Node::Types(k));
        }
    }
    let with = |more: HashMap<Node, HashSet<Node>>, to: &HashMap<Node, HashSet<Node>>| {
        let mut all = to.clone();
        for (n, ts) in more {
            all.entry(n).or_default().extend(ts);
        }
        all
    };
    let both = with(soft, &edges);
    let all = with(giving, &both);
    // Order by every kind of edge; within a group that makes, without what
    // the dictionaries give; within a group the soft edges make, by the
    // hard ones only (so only those can be cycles).
    let mut sccs = tarjan(&nodes, &all);
    for fewer in [&both, &edges] {
        sccs = sccs.into_iter().flat_map(|group| if group.len() == 1 { vec![group] } else { ordered_by(&group, &nodes, fewer) }).collect();
    }
    let is_alias = |n: &Node| matches!(n, Node::Head(k) if matches!(m.decls[*k].kind, DeclKind::Alias { .. }));
    let mut plan = Plan { groups: Vec::new(), cycles: Vec::new(), unchecked: Vec::new() };
    for mut scc in sccs {
        // The dictionaries' node only stands for its edges.
        let with_dicts = scc.clone();
        scc.retain(|n| !matches!(n, Node::Dicts(_) | Node::TypeDicts(_)));
        if scc.is_empty() {
            continue;
        }
        let cyclic = scc.len() > 1 || edges.get(&scc[0]).is_some_and(|e| e.contains(&scc[0]));
        let all_types = scc.iter().all(|n| matches!(n, Node::Head(k) if is_type(*k)));
        if cyclic && !all_types {
            plan.cycles.push(cycle_in(&with_dicts, &edges));
        }
        // Types may be mutually recursive, but only through an `enum` or a
        // `record`: an alias that needs itself through aliases alone
        // (`type A = x~B`, `type B = x~A`; `type L = x~List L`) would
        // unfold forever.
        if cyclic && all_types {
            let aliases: Vec<Node> = scc.iter().copied().filter(|n| is_alias(n)).collect();
            let alias_edges: HashMap<Node, HashSet<Node>> = aliases
                .iter()
                .map(|n| (*n, edges.get(n).map(|e| e.iter().copied().filter(|x| is_alias(x)).collect()).unwrap_or_default()))
                .collect();
            for group in tarjan(&aliases, &alias_edges) {
                if group.len() > 1 || alias_edges.get(&group[0]).is_some_and(|e| e.contains(&group[0])) {
                    plan.cycles.push(cycle_in(&group, &alias_edges));
                }
            }
        }
        // A cycle's members aren't checked: uses of them then have no type,
        // quietly, rather than repeating the error.
        if all_types || !cyclic {
            plan.groups.push(scc);
        } else {
            plan.unchecked.extend(scc.iter().map(|n| n.decl()));
        }
    }
    plan
}

/// `group`'s nodes, ordered by `edges` among themselves alone: groups of
/// those that need each other, each in the order of `nodes`.
fn ordered_by(group: &[Node], nodes: &[Node], edges: &HashMap<Node, HashSet<Node>>) -> Vec<Vec<Node>> {
    let members: HashSet<Node> = group.iter().copied().collect();
    let inner: HashMap<Node, HashSet<Node>> = group
        .iter()
        .map(|n| (*n, edges.get(n).map(|e| e.iter().copied().filter(|x| members.contains(x)).collect()).unwrap_or_default()))
        .collect();
    let ordered: Vec<Node> = nodes.iter().copied().filter(|n| members.contains(n)).collect();
    tarjan(&ordered, &inner)
}

/// The types an instance gives for its class's types, in the order the
/// class declares them: the first arguments of its dictionary `d`'s
/// constructor (`desugar_instance`).
pub fn types_given(d: &ast::Decl) -> Vec<&Expr> {
    dict_args(d).into_iter().take_while(|a| matches!(a.kind, ExprKind::Refine(_))).collect()
}

/// The arguments of an instance's dictionary `d`'s constructor: its types,
/// then its clauses' dictionaries, each a function that makes it, then its
/// functions, each by its name.
pub fn dict_args(d: &ast::Decl) -> Vec<&Expr> {
    let DeclKind::Fn { body, .. } = &d.kind else { return Vec::new() };
    let mut args = Vec::new();
    let mut f = &body.result;
    while let ExprKind::App(g, a) = &f.kind {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    args
}

/// The module's types an instance's dictionary `d` is at: those its type
/// (the type of its result, `Ord Digit`) mentions, and those an alias among
/// them stands for, as a value of the alias is a value of those.
fn instance_types(
    m: &ast::Module,
    d: usize,
    names: &HashMap<&str, usize>,
    edges: &HashMap<Node, HashSet<Node>>,
    is_type: &impl Fn(usize) -> bool,
) -> Vec<usize> {
    let DeclKind::Fn { result: Some(r), constraints, .. } = &m.decls[d].kind else { return Vec::new() };
    let mut refs = Refs::default();
    for c in constraints {
        if let Constraint::Typed { name, ty, .. } = c {
            if name.name == r.name {
                refs.expr(ty, &[], true);
            }
        }
    }
    let mut out: Vec<usize> = refs.0.iter().filter_map(|(n, _)| names.get(n.as_str()).copied()).filter(|k| is_type(*k)).collect();
    let mut todo = out.clone();
    while let Some(k) = todo.pop() {
        if !matches!(m.decls[k].kind, DeclKind::Alias { .. }) {
            continue;
        }
        for n in edges.get(&Node::Head(k)).into_iter().flatten() {
            if let Node::Head(j) = *n {
                if is_type(j) && !out.contains(&j) {
                    out.push(j);
                    todo.push(j);
                }
            }
        }
    }
    out.sort_unstable();
    out
}

/// Whether a function's or lemma's signature leaves some of its types to
/// be inferred from its body: a parameter or result with no typing.
fn inferred(kind: &DeclKind) -> bool {
    let typed = |cs: &[Constraint], x: &str| cs.iter().any(|c| matches!(c, Constraint::Typed { name, .. } if name.name == x));
    match kind {
        DeclKind::Fn { params, result, constraints, .. } => {
            result.is_none() || params.iter().chain(result).any(|p| !typed(constraints, &p.name))
        }
        DeclKind::Lemma { params, constraints, .. } => params.iter().any(|p| !typed(constraints, &p.name)),
        _ => false,
    }
}

/// A chain of declarations through an SCC, back to its start.
fn cycle_in(scc: &[Node], edges: &HashMap<Node, HashSet<Node>>) -> Vec<usize> {
    let members: HashSet<Node> = scc.iter().copied().collect();
    // What a node needs, the dictionaries' node replaced by what it needs.
    let next_of = |n: Node| -> Vec<Node> {
        let mut next: Vec<Node> = Vec::new();
        for x in edges.get(&n).into_iter().flatten() {
            if matches!(x, Node::Dicts(_) | Node::TypeDicts(_)) {
                next.extend(edges.get(x).into_iter().flatten().copied().filter(|y| members.contains(y)));
            } else if members.contains(x) {
                next.push(*x);
            }
        }
        next.sort();
        next.dedup();
        next
    };
    let start = *scc.iter().min().unwrap();
    // Breadth-first from start back to start, within the SCC.
    let mut prev: HashMap<Node, Node> = HashMap::new();
    let mut queue = std::collections::VecDeque::from([start]);
    let mut seen = HashSet::from([start]);
    let mut end = None;
    'search: while let Some(n) = queue.pop_front() {
        for x in next_of(n) {
            // Prefer a chain through other declarations to a self-reference.
            if x == start && (n != start || scc.len() == 1) {
                end = Some(n);
                break 'search;
            }
            if seen.insert(x) {
                prev.insert(x, n);
                queue.push_back(x);
            }
        }
    }
    // The dictionaries' node is never on the path: `next_of` steps over it.
    let idx = Node::decl;
    let mut chain = vec![idx(start)];
    let mut n = end.unwrap_or(start);
    let mut back = Vec::new();
    while n != start {
        back.push(idx(n));
        n = prev[&n];
    }
    back.reverse();
    for k in back {
        if chain.last() != Some(&k) {
            chain.push(k);
        }
    }
    chain.push(idx(start));
    chain
}

/// For each of `from`, which of `targets` (heads of declarations) it
/// reaches through `edges`: each strongly connected component's set is its
/// own and those of the components it needs, found once, dependencies first.
fn reaching(from: &[Node], edges: &HashMap<Node, HashSet<Node>>, targets: &[usize]) -> Vec<Vec<usize>> {
    let mut all: Vec<Node> = Vec::new();
    let mut number: HashMap<Node, usize> = HashMap::new();
    let mut num = |n: Node, all: &mut Vec<Node>| {
        *number.entry(n).or_insert_with(|| {
            all.push(n);
            all.len() - 1
        })
    };
    for &n in from {
        num(n, &mut all);
    }
    let mut succ: Vec<Vec<usize>> = Vec::new();
    while succ.len() < all.len() {
        let next: Vec<usize> = edges.get(&all[succ.len()]).into_iter().flatten().map(|w| num(*w, &mut all)).collect();
        succ.push(next);
    }
    let words = targets.len().div_ceil(64);
    let comps = sccs(&succ);
    let mut comp_of = vec![0; all.len()];
    for (j, comp) in comps.iter().enumerate() {
        for &v in comp {
            comp_of[v] = j;
        }
    }
    let mut bits = vec![0u64; comps.len() * words];
    for (j, comp) in comps.iter().enumerate() {
        let mut acc = vec![0u64; words];
        for &v in comp {
            if let Node::Head(k) = all[v] {
                if let Ok(t) = targets.binary_search(&k) {
                    acc[t / 64] |= 1 << (t % 64);
                }
            }
            for &w in &succ[v] {
                let c = comp_of[w];
                if c != j {
                    acc.iter_mut().zip(&bits[c * words..(c + 1) * words]).for_each(|(a, b)| *a |= b);
                }
            }
        }
        bits[j * words..(j + 1) * words].copy_from_slice(&acc);
    }
    from.iter()
        .map(|n| {
            let c = comp_of[number[n]];
            let b = &bits[c * words..(c + 1) * words];
            targets.iter().enumerate().filter(|(t, _)| b[t / 64] >> (t % 64) & 1 == 1).map(|(_, k)| *k).collect()
        })
        .collect()
}

/// Strongly connected components, dependencies first: those of `nodes` and
/// of what they reach, each node's edges followed in order.
fn tarjan(nodes: &[Node], edges: &HashMap<Node, HashSet<Node>>) -> Vec<Vec<Node>> {
    // Number the nodes: `nodes` first, then the others as they are met.
    let mut all: Vec<Node> = Vec::new();
    let mut number: HashMap<Node, usize> = HashMap::new();
    for &n in nodes {
        number.entry(n).or_insert_with(|| {
            all.push(n);
            all.len() - 1
        });
    }
    let mut numbered: Vec<Vec<usize>> = Vec::new();
    while numbered.len() < all.len() {
        let mut succ: Vec<Node> = edges.get(&all[numbered.len()]).map(|e| e.iter().copied().collect()).unwrap_or_default();
        succ.sort();
        let succ = succ.into_iter().map(|w| {
            *number.entry(w).or_insert_with(|| {
                all.push(w);
                all.len() - 1
            })
        });
        numbered.push(succ.collect());
    }
    let mut out: Vec<Vec<Node>> = sccs(&numbered).into_iter().map(|scc| scc.into_iter().map(|v| all[v]).collect()).collect();
    out.iter_mut().for_each(|scc| scc.sort());
    out
}

/// Strongly connected components (Tarjan's algorithm), dependencies first:
/// `edges[v]` are the nodes `v` depends on.
pub(crate) fn sccs(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct St<'a> {
        edges: &'a [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(s: &mut St, v: usize) {
        s.index[v] = Some(s.next);
        s.low[v] = s.next;
        s.next += 1;
        s.stack.push(v);
        s.on[v] = true;
        let edges = s.edges;
        for &w in &edges[v] {
            match s.index[w] {
                None => {
                    visit(s, w);
                    s.low[v] = s.low[v].min(s.low[w]);
                }
                Some(iw) if s.on[w] => s.low[v] = s.low[v].min(iw),
                _ => {}
            }
        }
        if Some(s.low[v]) == s.index[v] {
            let mut comp = Vec::new();
            while let Some(w) = s.stack.pop() {
                s.on[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            s.out.push(comp);
        }
    }
    let n = edges.len();
    let mut s = St { edges, index: vec![None; n], low: vec![0; n], on: vec![false; n], stack: vec![], next: 0, out: vec![] };
    for v in 0..n {
        if s.index[v].is_none() {
            visit(&mut s, v);
        }
    }
    s.out
}

/// Names a part of a declaration mentions, and whether inside a type; and
/// the locals in scope while finding them.
#[derive(Default)]
struct Refs(Vec<(String, bool)>, Bound);

/// The locals in scope: a stack, and how many of each name it holds, so
/// that a name is looked up, and a scope entered and left, without going
/// through every local around it.
#[derive(Default)]
struct Bound {
    stack: Vec<String>,
    count: HashMap<String, usize>,
}

impl Bound {
    fn push(&mut self, x: String) {
        *self.count.entry(x.clone()).or_default() += 1;
        self.stack.push(x);
    }
    fn contains(&self, x: &str) -> bool {
        self.count.contains_key(x)
    }
    /// Leave the scopes entered since `stack` was `mark` long.
    fn reset(&mut self, mark: usize) {
        for x in self.stack.drain(mark..) {
            if let Some(c) = self.count.get_mut(&x) {
                *c -= 1;
                if *c == 0 {
                    self.count.remove(&x);
                }
            }
        }
    }
}

impl Refs {
    fn constraints(&mut self, cs: &[Constraint], bound: &[String]) {
        self.under(bound, |s| s.walk_constraints(cs));
    }

    fn block(&mut self, b: &Block, bound: &[String]) {
        self.under(bound, |s| s.walk_block(b));
    }

    fn expr(&mut self, e: &Expr, bound: &[String], in_type: bool) {
        self.under(bound, |s| s.walk(e, in_type));
    }

    /// `f` with `names` bound as well as what is.
    fn under(&mut self, names: &[String], f: impl FnOnce(&mut Self)) {
        let mark = self.1.stack.len();
        for x in names {
            self.1.push(x.clone());
        }
        f(self);
        self.1.reset(mark);
    }

    /// Binds what `p` binds.
    fn bind_pat(&mut self, p: &Pattern) {
        let mut names = Vec::new();
        p.binds(&mut names);
        for x in names {
            self.1.push(x);
        }
    }

    fn walk_constraints(&mut self, cs: &[Constraint]) {
        let mark = self.1.stack.len();
        for c in cs {
            if let Constraint::Typed { name, .. } = c {
                self.1.push(name.name.clone());
            }
        }
        for c in cs {
            match c {
                Constraint::Typed { ty, .. } => self.walk(ty, true),
                Constraint::Pred(e) | Constraint::Named(_, e) => self.walk(e, false),
            }
        }
        self.1.reset(mark);
    }

    fn walk_block(&mut self, b: &Block) {
        let mark = self.1.stack.len();
        for s in &b.stmts {
            match s {
                Stmt::Let(p, e) | Stmt::Bind(p, e) => {
                    self.walk(e, false);
                    self.bind_pat(p);
                }
                Stmt::Have(e) | Stmt::Expr(e) | Stmt::Then(e) => self.walk(e, false),
                // `x` is a local: only the type refers to declarations.
                Stmt::HaveType(_, t) => self.walk(t, false),
                Stmt::GhostLet(x, e) => {
                    self.walk(e, false);
                    self.1.push(x.name.clone());
                }
            }
        }
        self.walk(&b.result, false);
        self.1.reset(mark);
    }

    fn walk(&mut self, e: &Expr, in_type: bool) {
        let go = |s: &mut Self, x: &Expr| s.walk(x, in_type);
        let mark = self.1.stack.len();
        match &e.kind {
            ExprKind::When(w) => {
                for (_, e) in &w.binds {
                    self.walk(e, in_type);
                }
                if !self.1.contains(&w.sched.name) {
                    self.0.push((w.sched.name.clone(), in_type));
                }
                for (x, _) in &w.binds {
                    self.1.push(x.name.clone());
                }
                self.walk_block(&w.body);
            }
            ExprKind::Var(n) | ExprKind::Con(n) => {
                if !self.1.contains(n) {
                    self.0.push((n.clone(), in_type));
                }
            }
            ExprKind::Tuple(xs) | ExprKind::List(xs) | ExprKind::Par(xs) => xs.iter().for_each(|x| go(self, x)),
            ExprKind::App(a, b) | ExprKind::Binary(_, a, b) | ExprKind::Arrow(_, a, b) | ExprKind::Index(a, b) => {
                go(self, a);
                go(self, b);
            }
            ExprKind::Neg(a) | ExprKind::Own(a) | ExprKind::SectionL(_, a) | ExprKind::SectionR(_, a) => go(self, a),
            ExprKind::Refine(r) => {
                for x in r.binders() {
                    self.1.push(x);
                }
                for t in r.types() {
                    self.walk(t, in_type);
                }
                for p in &r.preds {
                    self.walk(p, false);
                }
            }
            // `m.f` names another module's `f`; `x.field` a field; `C.f`
            // a class's function or lemma (and needs `C` too).
            ExprKind::Field(a, f) => {
                if let ExprKind::Con(c) = &a.kind {
                    self.0.push((format!("{c}.{}", f.name), in_type));
                }
                if !matches!(&a.kind, ExprKind::Var(n) if !self.1.contains(n)) {
                    go(self, a);
                }
            }
            ExprKind::If(c, t, f) => {
                go(self, c);
                go(self, t);
                go(self, f);
            }
            ExprKind::Match(s, arms) => {
                go(self, s);
                for a in arms {
                    self.bind_pat(&a.pat);
                    self.pat_refs(&a.pat, in_type);
                    if let Some(g) = &a.guard {
                        self.walk(g, in_type);
                    }
                    self.walk(&a.body, in_type);
                    self.1.reset(mark);
                }
            }
            ExprKind::Lambda(ps, body) => {
                for p in ps {
                    self.bind_pat(p);
                    self.pat_refs(p, in_type);
                }
                self.walk(body, in_type);
            }
            ExprKind::Forall(vs, cs) => {
                for v in vs {
                    self.1.push(v.name.clone());
                }
                self.walk_constraints(cs);
            }
            ExprKind::Block(b) | ExprKind::Do(b) => self.walk_block(b),
            ExprKind::Template(t, ps) => {
                go(self, t);
                ps.iter().flat_map(|p| p.exprs()).for_each(|x| go(self, x));
            }
            _ => {}
        }
        self.1.reset(mark);
    }

    /// Constructors named in a pattern.
    fn pat_refs(&mut self, p: &Pattern, in_type: bool) {
        match &p.kind {
            PatKind::Con(c, ps) => {
                self.0.push((c.name.clone(), in_type));
                ps.iter().for_each(|q| self.pat_refs(q, in_type));
            }
            PatKind::Record(c, fs) => {
                self.0.push((c.name.clone(), in_type));
                fs.iter().for_each(|(_, q)| self.pat_refs(q, in_type));
            }
            PatKind::Tuple(ps) | PatKind::List(ps) | PatKind::Or(ps) => ps.iter().for_each(|q| self.pat_refs(q, in_type)),
            PatKind::Cons(a, b) => {
                self.pat_refs(a, in_type);
                self.pat_refs(b, in_type);
            }
            _ => {}
        }
    }
}

trait Binds {
    fn binds(&self, out: &mut Vec<String>);
}

impl Binds for Pattern {
    fn binds(&self, out: &mut Vec<String>) {
        match &self.kind {
            PatKind::Var(n) => out.push(n.clone()),
            PatKind::Con(_, ps) | PatKind::Tuple(ps) | PatKind::List(ps) | PatKind::Or(ps) => ps.iter().for_each(|q| q.binds(out)),
            PatKind::Cons(a, b) => {
                a.binds(out);
                b.binds(out);
            }
            PatKind::Record(_, fs) => {
                for (f, q) in fs {
                    if matches!(q.kind, PatKind::Wild) {
                        out.push(f.name.clone());
                    }
                    q.binds(out);
                }
            }
            _ => {}
        }
    }
}
