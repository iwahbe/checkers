//! Which parameters a type *remakes* (§17.2): those whose arguments a chain
//! of fields may make anew each time round. `Nest a` with a field of type
//! `Nest (List a)` remakes `a`: it holds `Nest (List (List a))` and so on.
//! `Swap a b` with a field of type `Swap b a` remakes neither, and
//! `List (List Int)` doesn't remake `List`'s, whose inner list is its
//! argument, not its declaration's.
//!
//! This follows from the declarations. A field of type `D (E a)` in `T a`
//! gives `D`'s parameter an argument with `T`'s parameter `a` inside it: an
//! edge from `T`'s `a` to `D`'s parameter, which *makes* an argument, as `a`
//! is only a part of it (a field `D a` gives an edge that doesn't). A
//! parameter is remade where a cycle of edges through it has one that makes
//! an argument. A function giving a type (`vec n`) has parameters and a
//! body as a type has parameters and fields.
//!
//! A test's input has one maker for each type at its arguments, but a
//! remade one is given to the maker when it runs (`making`). That leaves
//! finitely many: without the remade parameters no cycle makes an argument,
//! so how deep one gets is bounded, and there are finitely many of each
//! depth.
//!
//! A type in an argument is held only where a value of the argument's type
//! is: `List (T a)` holds `T a`, but `P (T a)` doesn't if no field of `P`
//! holds a value of its parameter's type. So which parameters' values a
//! type holds is found first.
//!
//! What a type computed from a value (`if n == 0 then T a else Int`), or
//! applied to a type parameter (`f a`), holds isn't known: every type
//! written in it counts, and `f`'s argument goes to every type constructor
//! given as an argument (`App T a`).

use super::*;

/// What has parameters and gives a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Node {
    Ty(TyId),
    /// A function giving a type, at arguments its value isn't known for.
    Fn(DefId),
    /// Whatever type constructor a type parameter stands for.
    Applied,
}

/// A parameter: whose, and which.
type Param = (Node, usize);

const APPLIED: Param = (Node::Applied, 0);

/// A level above every variable's: a type quoted there has variable `l` as
/// index `ABOVE - 1 - l`, under no binder of its own.
const ABOVE: usize = 1 << 20;

/// What the types an input holds pass to each other's parameters.
pub(super) struct Remade {
    /// The edges from each parameter: to which, and whether it makes an
    /// argument.
    edges: BTreeMap<Param, BTreeSet<(Param, bool)>>,
    /// The parameters whose values each type holds.
    holds: BTreeSet<Param>,
}

/// What a type says is held, before any type's fields are looked at.
#[derive(Default)]
struct Held {
    types: Vec<Node>,
    /// The variables whose values are held.
    vars: BTreeSet<usize>,
    /// The type constructors given as arguments, not applied to all of
    /// their own.
    loose: Vec<Node>,
    /// The variables in arguments: which, the parameter it is an argument
    /// of, and whether it is only a part of the argument.
    passes: Vec<(usize, Param, bool)>,
    /// The parameters given a part of a value a `match` takes apart.
    parts: BTreeSet<Param>,
}

impl Remade {
    /// Whether a value of `node` may hold values of its parameter `param`.
    pub(super) fn holds(&self, node: Node, param: usize) -> bool {
        self.holds.contains(&(node, param))
    }

    /// Whether `node` remakes its parameter `param`: whether a cycle of
    /// edges through it has one that makes an argument.
    pub(super) fn remakes(&self, node: Node, param: usize) -> bool {
        let start = (node, param);
        // Each parameter come to, with whether an edge on the way made an
        // argument.
        let mut seen: BTreeSet<(Param, bool)> = BTreeSet::new();
        let mut work = vec![(start, false)];
        while let Some((p, made)) = work.pop() {
            for (q, makes) in self.edges.get(&p).into_iter().flatten() {
                let next = (*q, made || *makes);
                if next == (start, true) {
                    return true;
                }
                if seen.insert(next) {
                    work.push(next);
                }
            }
        }
        false
    }
}

impl Elab {
    /// What the types a value of type `v` holds pass to each other.
    pub(super) fn remade(&self, v: &Val) -> Remade {
        let mut fields: BTreeMap<Node, Vec<Vec<Val>>> = BTreeMap::new();
        let mut loose: BTreeSet<Node> = BTreeSet::new();
        // The parameters whose values each type holds.
        let mut holds: BTreeSet<Param> = BTreeSet::new();
        // Types, parameters and loose types are only added, so this ends.
        loop {
            let before = (fields.len(), holds.len(), loose.len());
            let root = self.says_held(v, &holds);
            let mut reached = root.types;
            reached.extend(&root.loose);
            loose.extend(root.loose);
            for (u, fs) in &fields {
                for ty in fs.iter().flatten() {
                    let h = self.says_held(ty, &holds);
                    let n = self.arity_of(*u);
                    holds.extend(h.vars.into_iter().filter(|l| *l < n).map(|l| (*u, l)));
                    reached.extend(h.types);
                    reached.extend(&h.loose);
                    loose.extend(h.loose);
                }
            }
            for t in reached {
                fields.entry(t).or_insert_with(|| self.generic_fields(t));
            }
            if (fields.len(), holds.len(), loose.len()) == before {
                break;
            }
        }
        let mut out = Remade { edges: BTreeMap::new(), holds };
        for (u, ctors) in &fields {
            let n = self.arity_of(*u);
            for fs in ctors {
                for ty in fs {
                    for (l, to, makes) in self.says_held(ty, &out.holds).passes {
                        // An earlier field's value is new to each value, not
                        // to each type; but what its type mentions comes
                        // with it (`next~T (f x)` after `x~Below n`).
                        let from = if l < n { BTreeSet::from([l]) } else { self.behind(l, n, fs) };
                        for p in from {
                            let edges = out.edges.entry((*u, p)).or_default();
                            edges.insert((to, makes || p != l));
                            // What the parameter stands for may be any of the
                            // type constructors given as arguments.
                            if to == APPLIED {
                                for t in &loose {
                                    edges.extend((0..self.arity_of(*t)).map(|i| ((*t, i), true)));
                                }
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// The parameters, of `n`, that the type of the field at level `l`
    /// mentions, and the types of the fields it mentions: `fs` are the
    /// constructor's fields' types.
    fn behind(&self, l: usize, n: usize, fs: &[Val]) -> BTreeSet<usize> {
        let mut seen = BTreeSet::from([l]);
        let mut todo = vec![l];
        while let Some(l) = todo.pop() {
            let Some(ty) = l.checked_sub(n).and_then(|k| fs.get(k)) else { continue };
            let mut free = BTreeSet::new();
            crate::core::free_vars(&quote(&self.g, ABOVE, ty), 0, &mut free);
            todo.extend(free.into_iter().filter_map(|i| ABOVE.checked_sub(i + 1)).filter(|l| seen.insert(*l)));
        }
        seen.into_iter().filter(|l| *l < n).collect()
    }

    fn arity_of(&self, t: Node) -> usize {
        match t {
            Node::Ty(t) => self.g.tys[t.0 as usize].params.len(),
            Node::Fn(d) => type_fn_params(&self.g.defs[d.0 as usize].ty).len(),
            Node::Applied => 1,
        }
    }

    /// The type function `d` gives for `args`: its body with them put in,
    /// and nothing else unfolded.
    pub(super) fn type_fn_body(&self, d: DefId, args: &[Val]) -> Option<Val> {
        crate::core::unfold_head(&self.g, &self.type_fn_call(d, args))
    }

    /// The type function `d` at `args`, not computed.
    pub(super) fn type_fn_call(&self, d: DefId, args: &[Val]) -> Val {
        let elims = args.iter().zip(type_fn_params(&self.g.defs[d.0 as usize].ty)).map(|(a, (_, _, i, _))| Elim::App(a.clone(), i)).collect();
        Val::Neutral(Head::Def(d), Rc::new(elims))
    }

    /// The types of `t`'s fields, over its parameters (at levels `0..`) and
    /// then the fields before each, by constructor. An abstract type's aren't seen. A
    /// function's is the type it gives.
    fn generic_fields(&self, t: Node) -> Vec<Vec<Val>> {
        let t = match t {
            Node::Ty(t) => t,
            Node::Fn(d) => {
                let args: Vec<Val> = (0..self.arity_of(t)).map(Val::var).collect();
                return vec![self.type_fn_body(d, &args).into_iter().collect()];
            }
            Node::Applied => return Vec::new(),
        };
        let info = &self.g.tys[t.0 as usize];
        if info.is_abstract {
            return Vec::new();
        }
        let n = info.params.len();
        let mut out = Vec::new();
        for &c in &info.ctors {
            let fields = self.g.cons[c.0 as usize].fields.iter().enumerate();
            out.push(fields.map(|(k, f)| eval(&self.g, &(0..n + k).map(Val::var).collect::<crate::core::Env>(), &f.3)).collect());
        }
        out
    }

    /// What type `v` says is held, where each type holds the values of the
    /// parameters in `holds`: `v`'s own type constructor, what its
    /// arguments of those parameters say, and so on.
    fn says_held(&self, v: &Val, holds: &BTreeSet<Param>) -> Held {
        let mut out = Held::default();
        let mut todo = vec![v.clone()];
        while let Some(v) = todo.pop() {
            let computed = self.computed(&v);
            let node = match (&computed.ty, computed.call) {
                (Val::TyCon(t, args), _) => Some((Node::Ty(*t), args.to_vec())),
                (_, Some((d, args))) => Some((Node::Fn(d), args)),
                _ => None,
            };
            if let Some((t, args)) = node {
                out.types.push(t);
                let array = t == Node::Ty(self.g.well_known.array.unwrap_or(TyId(u32::MAX)));
                for (j, a) in args.iter().enumerate() {
                    let a = self.plain(a);
                    self.passes(&quote(&self.g, ABOVE, &a), 0, (t, j), &mut out);
                    if array || holds.contains(&(t, j)) {
                        todo.push(a);
                    }
                }
                continue;
            }
            match computed.ty {
                Val::Neutral(Head::Var(l), sp) if sp.is_empty() => {
                    out.vars.insert(l);
                }
                v @ Val::Neutral(..) => {
                    let written = quote(&self.g, ABOVE, &v);
                    let (h, args) = written.spine_cloned();
                    if let Tm::Var(_) = h {
                        for a in args {
                            self.passes(&a, 0, APPLIED, &mut out);
                        }
                    }
                    self.written(&written, 0, &mut out);
                    let mut free = BTreeSet::new();
                    crate::core::free_vars(&written, 0, &mut free);
                    let free: Vec<usize> = free.into_iter().filter_map(|i| ABOVE.checked_sub(i + 1)).collect();
                    // Any variable may be behind such a part.
                    for to in std::mem::take(&mut out.parts) {
                        out.passes.extend(free.iter().map(|l| (*l, to, true)));
                    }
                    out.vars.extend(free);
                }
                _ => {}
            }
        }
        out
    }

    /// Every type written in `t`, under `depth` binders, and what is passed
    /// to each.
    fn written(&self, t: &Tm, depth: usize, out: &mut Held) {
        let mut todo = vec![(t.clone(), depth)];
        while let Some((t, depth)) = todo.pop() {
            match &t {
                Tm::TyCon(id) => out.loose.push(Node::Ty(*id)),
                Tm::TyConApp(id, args) => {
                    out.types.push(Node::Ty(*id));
                    for (j, a) in args.iter().enumerate() {
                        self.passes(a, depth, (Node::Ty(*id), j), out);
                    }
                }
                Tm::App(..) => {
                    let (h, args) = t.spine_cloned();
                    if let Tm::Def(d) = h {
                        let ty = &self.g.defs[d.0 as usize].ty;
                        if crate::core::is_type_former(ty) && args.len() == type_fn_params(ty).len() {
                            out.types.push(Node::Fn(*d));
                            for (j, a) in args.iter().enumerate() {
                                self.passes(a, depth, (Node::Fn(*d), j), out);
                            }
                        }
                    }
                }
                _ => {}
            }
            t.each_sub(|s, n| todo.push((s.clone(), depth + n)));
        }
    }

    /// `a`, under `depth` binders, is the argument of parameter `to`.
    fn passes(&self, a: &Tm, depth: usize, to: Param, out: &mut Held) {
        let mut free = BTreeSet::new();
        crate::core::free_vars(a, depth, &mut free);
        let makes = !matches!(a, Tm::Var(_));
        out.passes.extend(free.into_iter().filter_map(|i| ABOVE.checked_sub(i + 1)).map(|l| (l, to, makes)));
        // A part of a value a `match` takes apart.
        let mut all = BTreeSet::new();
        crate::core::free_vars(a, 0, &mut all);
        if all.iter().any(|i| *i < depth) {
            out.parts.insert(to);
        }
        // A type constructor, or a function giving a type: what it is
        // applied to isn't known here.
        if let Tm::Lam(..) | Tm::TyCon(_) = a {
            let mut h = Held::default();
            self.written(a, depth, &mut h);
            out.loose.extend(h.types);
            out.loose.extend(h.loose);
            out.passes.extend(h.passes);
            out.parts.extend(h.parts);
        }
    }

    /// Type `v` computed as far as it goes: its aliases unfolded, refined
    /// ones too, and the functions giving types run.
    pub(super) fn computed(&self, v: &Val) -> Computed {
        let mut out = Computed { ty: force_meta(&self.g, v.clone()), links: Vec::new(), call: None };
        loop {
            if let Some(link) = self.refined_alias(&out.ty) {
                out.links.push(link);
            }
            if let Some(call) = self.type_call(&out.ty) {
                out.call = Some(call);
            }
            // A class's type at an instance known here.
            if let Some(u) = crate::core::class_type_at(&self.g, &out.ty) {
                out.ty = u;
                continue;
            }
            match unfold(&self.g, &out.ty) {
                Some(u) => out.ty = force_meta(&self.g, u),
                None => break,
            }
        }
        if !stuck(&out.ty) {
            out.call = None;
        }
        out
    }

    /// `v` as a function giving a type at all of its arguments.
    fn type_call(&self, v: &Val) -> Option<(DefId, Vec<Val>)> {
        let Val::Neutral(Head::Def(d), sp) = v else { return None };
        let info = &self.g.defs[d.0 as usize];
        if info.body.is_none() || !crate::core::is_type_former(&info.ty) || sp.is_empty() || sp.len() != type_fn_params(&info.ty).len() {
            return None;
        }
        let args = sp.iter().map(|e| if let Elim::App(a, _) = e { Some(a.clone()) } else { None }).collect::<Option<Vec<_>>>()?;
        Some((*d, args))
    }

    /// Type argument `v` with the aliases that refine nothing unfolded, at
    /// any depth: one type is then written one way (`Same Int`, with `type
    /// Same a = a`, is `Int`). Another argument, a value, as it is, and a
    /// function's type that isn't known as its call.
    pub(super) fn plain(&self, v: &Val) -> Val {
        let mut v = force_meta(&self.g, v.clone());
        loop {
            match &v {
                Val::Neutral(Head::Def(d), _) if !self.alias_preds.contains_key(d) && crate::core::is_type_former(&self.g.defs[d.0 as usize].ty) => match unfold(&self.g, &v).map(|u| force_meta(&self.g, u)) {
                    Some(u) if !stuck(&u) => v = u,
                    _ => return v,
                },
                Val::Neutral(Head::Def(_), _) if crate::core::class_type_at(&self.g, &v).is_some() => v = crate::core::class_type_at(&self.g, &v).unwrap_or(Val::Error),
                Val::TyCon(t, args) => return Val::TyCon(*t, args.iter().map(|a| self.plain(a)).collect()),
                _ => return v,
            }
        }
    }
}

/// A type computed as far as it goes (`Elab::computed`).
pub(super) struct Computed {
    pub ty: Val,
    /// The refinements on the way, from the outermost in: their aliases,
    /// and the arguments.
    pub links: Vec<(DefId, Vec<Val>)>,
    /// Where the type is an `if` or `match` on a value not known: the
    /// function giving it, if one does, and its arguments.
    pub call: Option<(DefId, Vec<Val>)>,
}

/// Whether `v` is an `if` or `match` on a value that isn't known.
fn stuck(v: &Val) -> bool {
    matches!(v, Val::Neutral(_, sp) if sp.iter().any(|e| matches!(e, Elim::Case(..))))
}

/// The parameters of a function of type `ty`, each type over those before.
pub(super) fn type_fn_params(ty: &Tm) -> Vec<(Name, Mult, Icit, Tm)> {
    let mut out = Vec::new();
    let mut ty = ty;
    while let Tm::Pi(x, m, i, a, b, _) = ty {
        out.push((x.clone(), *m, *i, (**a).clone()));
        ty = b;
    }
    out
}
