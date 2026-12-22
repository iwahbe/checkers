//! Which types hold infinitely many types (§17.2): `Nest a` with a field of
//! type `Nest (List a)` holds `Nest (List (List a))` and so on. A type that
//! holds itself at other arguments may still hold finitely many: `Swap a b`
//! with a field of type `Swap b a`, or `List (List Int)`, whose inner list
//! is `List`'s argument, not its declaration's.
//!
//! What a type holds follows from its declaration. A field of type `D (E
//! a)` in `T a` gives `D`'s parameter an argument with `T`'s parameter `a`
//! inside it: an edge from `T`'s `a` to `D`'s parameter, which *grows*, as
//! `a` is only a part of the argument (a field `D a` gives an edge that
//! doesn't). A chain of fields makes ever new arguments just where it can
//! follow a cycle of edges one of which grows: with no such cycle, how deep
//! an argument gets is bounded, and there are finitely many of each depth;
//! round such a cycle, each turn's argument has the last one's inside it.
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

/// A type's parameter: the type constructor, and which.
type Param = (TyId, usize);

/// A field of a constructor.
type Field = (ConId, usize);

/// The parameter of whatever type constructor a type parameter stands for.
const APPLIED: Param = (TyId(u32::MAX), 0);

/// A level above every variable's: a type quoted there has variable `l` as
/// index `ABOVE - 1 - l`, under no binder of its own.
const ABOVE: usize = 1 << 20;

/// What the types an input holds pass to each other.
pub(super) struct Endless {
    /// The edges from each parameter: to which, whether it grows, and the
    /// field that makes it.
    edges: BTreeMap<Param, Vec<(Param, bool, Field)>>,
    /// Each type's number of parameters.
    arity: HashMap<TyId, usize>,
}

/// What a type says is held, before any type's fields are looked at.
#[derive(Default)]
struct Held {
    types: Vec<TyId>,
    /// The variables whose values are held.
    vars: BTreeSet<usize>,
    /// The type constructors given as arguments, not applied to all of
    /// their own.
    loose: Vec<TyId>,
    /// The variables in arguments: which, the parameter it is an argument
    /// of, and whether it is only a part of the argument.
    passes: Vec<(usize, Param, bool)>,
}

impl Endless {
    /// The fields through which type constructor `t` holds itself at ever
    /// new arguments, from its own field on, each named once; `None` if it
    /// doesn't.
    pub(super) fn cycle(&self, t: TyId) -> Option<Vec<Field>> {
        (0..*self.arity.get(&t)?).filter_map(|i| self.cycle_through((t, i))).min_by_key(Vec::len)
    }

    /// The fields along the shortest cycle through `start` that grows.
    fn cycle_through(&self, start: Param) -> Option<Vec<Field>> {
        // Breadth first over the parameters, each with whether an edge on
        // the way to it grew; and how each was first come to.
        type At = (Param, bool);
        let mut from: HashMap<At, (At, Option<Field>)> = HashMap::new();
        let mut work: std::collections::VecDeque<At> = [(start, false)].into();
        while let Some(at @ (p, grew)) = work.pop_front() {
            for (q, grows, f) in self.edges.get(&p).into_iter().flatten() {
                let next = (*q, grew || *grows);
                if next != (start, false) && !from.contains_key(&next) {
                    from.insert(next, (at, Some(*f)));
                    work.push_back(next);
                }
            }
        }
        let mut path = Vec::new();
        let mut at = (start, true);
        while at != (start, false) {
            let (before, f) = from.get(&at)?;
            path.extend(*f);
            at = *before;
        }
        path.reverse();
        let mut seen = HashSet::new();
        path.retain(|f| seen.insert(*f));
        Some(path)
    }
}

impl Elab {
    /// What the types a value of type `v` holds pass to each other.
    pub(super) fn endless(&self, v: &Val) -> Endless {
        let mut fields: BTreeMap<TyId, Vec<(Field, Val)>> = BTreeMap::new();
        let mut loose: BTreeSet<TyId> = BTreeSet::new();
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
                for (_, ty) in fs {
                    let h = self.says_held(ty, &holds);
                    let n = self.g.tys[u.0 as usize].params.len();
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
        let mut out = Endless { edges: BTreeMap::new(), arity: HashMap::new() };
        for (u, fs) in &fields {
            let n = self.g.tys[u.0 as usize].params.len();
            out.arity.insert(*u, n);
            for (f, ty) in fs {
                for (l, to, grows) in self.says_held(ty, &holds).passes {
                    // An earlier field's value is new to each value, not
                    // to each type.
                    if l < n {
                        out.edges.entry((*u, l)).or_default().push((to, grows, *f));
                        // What the parameter stands for may be any of the
                        // type constructors given as arguments.
                        if to == APPLIED {
                            for t in &loose {
                                for i in 0..self.g.tys[t.0 as usize].params.len() {
                                    out.edges.entry((*u, l)).or_default().push(((*t, i), grows, *f));
                                }
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// The types of `t`'s fields, over its parameters (at levels `0..`) and
    /// then the fields before each. An abstract type's aren't seen.
    fn generic_fields(&self, t: TyId) -> Vec<(Field, Val)> {
        let info = &self.g.tys[t.0 as usize];
        if info.is_abstract {
            return Vec::new();
        }
        let n = info.params.len();
        let mut out = Vec::new();
        for &c in &info.ctors {
            for (k, f) in self.g.cons[c.0 as usize].fields.iter().enumerate() {
                let env: Vec<Val> = (0..n + k).map(Val::var).collect();
                out.push(((c, k), eval(&self.g, &crate::core::Env::from(env), &f.3)));
            }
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
            match self.based(&v) {
                Val::TyCon(t, args) => {
                    out.types.push(t);
                    let array = Some(t) == self.g.well_known.array;
                    for (j, a) in args.iter().enumerate() {
                        let a = self.plain(a);
                        self.passes(&quote(&self.g, ABOVE, &a), 0, (t, j), &mut out);
                        if array || holds.contains(&(t, j)) {
                            todo.push(a);
                        }
                    }
                }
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
                    out.vars.extend(free.into_iter().filter_map(|i| ABOVE.checked_sub(i + 1)));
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
                Tm::TyCon(id) => out.loose.push(*id),
                Tm::TyConApp(id, args) => {
                    out.types.push(*id);
                    for (j, a) in args.iter().enumerate() {
                        self.passes(a, depth, (*id, j), out);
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
        let grows = !matches!(a, Tm::Var(_));
        out.passes.extend(free.into_iter().filter_map(|i| ABOVE.checked_sub(i + 1)).map(|l| (l, to, grows)));
        // A type constructor, or a function giving a type: what it is
        // applied to isn't known here.
        if let Tm::Lam(..) | Tm::TyCon(_) = a {
            let mut h = Held::default();
            self.written(a, depth, &mut h);
            out.loose.extend(h.types);
            out.loose.extend(h.loose);
            out.passes.extend(h.passes);
        }
    }

    /// Type `v` with its aliases unfolded, refined ones too: a type
    /// constructor applied, or what isn't one.
    fn based(&self, v: &Val) -> Val {
        let mut v = force_meta(&self.g, v.clone());
        while let Some(u) = unfold(&self.g, &v) {
            v = force_meta(&self.g, u);
        }
        v
    }

    /// Type argument `v` with the aliases that refine nothing unfolded, at
    /// any depth: one type is then written one way (`Same Int`, with `type
    /// Same a = a`, is `Int`). Another argument, a value, as it is.
    pub(super) fn plain(&self, v: &Val) -> Val {
        let mut v = force_meta(&self.g, v.clone());
        loop {
            match &v {
                Val::Neutral(Head::Def(d), _) if !self.alias_preds.contains_key(d) && crate::core::is_type_former(&self.g.defs[d.0 as usize].ty) => match unfold(&self.g, &v) {
                    Some(u) => v = force_meta(&self.g, u),
                    None => return v,
                },
                Val::TyCon(t, args) => return Val::TyCon(*t, args.iter().map(|a| self.plain(a)).collect()),
                _ => return v,
            }
        }
    }
}
