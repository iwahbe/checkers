//! Types nothing fixes (SPEC §7.2, *Free types*). A `have`'s fact, or a
//! call's postcondition, holds at every type put in for the types nothing
//! outside it mentions (its *free types*). The prover is given a copy of it
//! at each type at which the goal and the other facts make the calls it
//! makes.
//!
//! A copy can make calls at types of its own (`g` at `List Bool`, where the
//! fact is about `f` at `e` and `g` at `List e`), which another fact may
//! need, so copies' calls are matched too, but never by the fact they came
//! from, directly or through other copies. Each call therefore carries the
//! facts it came through, none twice: however the types nest, the matching
//! ends, and what it finds doesn't depend on the facts' order.

use super::*;
use crate::core::{eval, force, quote, shift, DefId, Elim, Env, Head, MetaId, Tm, Val};
use crate::elab::{By, PostAt, TypesAt};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// A type for each of a fact's free types, over the obligation's locals.
pub type Types = BTreeMap<u32, Tm>;

/// What an obligation gains from its facts' free types.
#[derive(Default)]
pub struct Copies {
    /// The `have`s' facts, at the types found.
    pub facts: Vec<Val>,
    /// The types each function's postconditions hold at, where they have
    /// free types.
    pub posts: Vec<PostAt>,
    /// The facts with free types, and what each is given at, for messages.
    pub at: Vec<(usize, Vec<TypesAt>)>,
}

/// A fact, or a function's postconditions, that can be put at other types:
/// what a call must not have come through to give it one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Source {
    Fact(usize),
    Posts(DefId),
}

/// A call written in the goal or a fact: the function and its type
/// arguments, each over the obligation's locals (`None` where it mentions a
/// variable bound around the call).
#[derive(Clone)]
struct Call {
    def: DefId,
    tys: Vec<Option<Tm>>,
    from: BTreeSet<Source>,
}

/// A postcondition with free types at a call's arguments: over the
/// obligation's locals and `depth` variables, the calls it makes, and what
/// the call came through.
#[derive(Clone)]
struct Schema {
    says: Tm,
    depth: usize,
    own: Vec<Call>,
    from: BTreeSet<Source>,
}

struct Free<'a> {
    e: &'a Elab,
    /// The obligation's locals.
    n: usize,
    env: Env,
    /// Each function's type parameters, by position.
    params: HashMap<DefId, Vec<usize>>,
    /// The functions whose postconditions have free types (`post_types`).
    posts: &'a PostTypes,
    calls: Vec<Call>,
    /// The postconditions with free types at the arguments of each call
    /// that has them.
    schemas: BTreeMap<DefId, Vec<Schema>>,
    /// Each call met, by its text: what it came through, and how many
    /// rounds of postconditions were followed from it.
    seen: HashMap<String, Vec<(BTreeSet<Source>, usize)>>,
    /// Terms whose calls are still to be collected: with the variables
    /// bound around them, what they came through and the rounds left.
    todo: std::collections::VecDeque<(Tm, usize, BTreeSet<Source>, usize)>,
}

/// The unknowns written in `t`.
fn unknowns(t: &Tm, out: &mut BTreeSet<u32>) {
    if let Tm::Meta(m) = t {
        out.insert(m.0);
    }
    t.each_sub(|x, _| unknowns(x, out));
}

/// `t` with the types `at` put in for its unknowns.
fn put(t: &Tm, at: &Types, depth: usize) -> Tm {
    if let Tm::Meta(m) = t.head() {
        if let Some(ty) = at.get(&m.0) {
            return shift(ty, depth, 0);
        }
    }
    t.map_sub(|x, k| put(x, at, depth + k))
}

impl Free<'_> {
    fn params(&mut self, d: DefId) -> Vec<usize> {
        if let Some(p) = self.params.get(&d) {
            return p.clone();
        }
        let g = &self.e.g;
        // A type, or a type constructor (`f` in `Functor f`).
        let kind = |v: Val| {
            let mut v = force(g, v);
            while let Val::Pi(_, _, _, _, c, _) = &v {
                v = force(g, crate::core::apply_closure(g, c, Val::Error));
            }
            matches!(v, Val::Univ(_))
        };
        let mut out = Vec::new();
        let mut t = force(g, eval(g, &Env::new(), &g.defs[d.0 as usize].ty));
        let mut k = 0;
        while let Val::Pi(_, _, _, a, c, _) = &t {
            if kind((**a).clone()) {
                out.push(k);
            }
            t = force(g, crate::core::apply_closure(g, c, Val::var(usize::MAX / 2 + k)));
            k += 1;
        }
        self.params.insert(d, out.clone());
        out
    }

    /// The calls written in `t`, over the locals and `depth` variables
    /// bound around it, and what their postconditions say, as far as the
    /// prover gathers those (`Builder::assume_posts`).
    fn collect(&mut self, t: &Tm, depth: usize, from: &BTreeSet<Source>, rounds: usize) {
        let (h, args) = t.spine();
        if let Tm::Def(d) = h {
            let params = self.params(*d);
            if !params.is_empty() || self.e.specs.contains_key(d) {
                self.call(*d, &params, &args, depth, from, rounds);
            }
        }
        // The spine's arguments, and what is inside any other term.
        if matches!(t, Tm::App(..)) {
            if !matches!(h, Tm::Def(_)) {
                self.collect(h, depth, from, rounds);
            }
            for a in args {
                self.collect(a, depth, from, rounds);
            }
        } else {
            let mut subs = Vec::new();
            t.each_sub(|x, k| subs.push((x.clone(), k)));
            for (x, k) in subs {
                self.collect(&x, depth + k, from, rounds);
            }
        }
    }

    fn call(&mut self, d: DefId, params: &[usize], args: &[&Rc<Tm>], depth: usize, from: &BTreeSet<Source>, rounds: usize) {
        let tys: Vec<Option<Tm>> = params
            .iter()
            .map(|k| {
                let a = args.get(*k)?;
                let mut vars = BTreeSet::new();
                crate::core::free_vars(a, 0, &mut vars);
                vars.iter().all(|v| *v >= depth).then(|| crate::core::rename_free(a, 0, &|v| v - depth))
            })
            .collect();
        let key = format!("{} {tys:?}", d.0);
        let seen = self.seen.entry(key).or_default();
        // Come here through no more facts already, and followed as far:
        // nothing new.
        if seen.iter().any(|(s, r)| s.is_subset(from) && *r >= rounds) {
            return;
        }
        let new = !seen.iter().any(|(s, _)| s.is_subset(from));
        seen.retain(|(s, r)| !(from.is_subset(s) && *r <= rounds));
        seen.push((from.clone(), rounds));
        if new {
            self.calls.push(Call { def: d, tys, from: from.clone() });
        }
        if rounds == 0 {
            return;
        }
        // The postconditions, at the call's arguments: its types are what
        // matter here.
        let Some(spec) = self.e.specs.get(&d) else { return };
        if args.len() < spec.n_binders || !spec.preds.iter().any(|p| p.is_post) {
            return;
        }
        let posts = self.posts_at(d, args, depth);
        for p in posts {
            if new && self.posts.contains_key(&d) {
                let own = self.own_calls(&p, depth);
                self.schemas.entry(d).or_default().push(Schema { says: p.clone(), depth, own, from: from.clone() });
            }
            let mut from = from.clone();
            if self.posts.contains_key(&d) {
                from.insert(Source::Posts(d));
            }
            self.todo.push_back((p, depth, from, rounds - 1));
        }
    }

    /// The calls `t` itself makes, not those of their postconditions.
    fn own_calls(&mut self, t: &Tm, depth: usize) -> Vec<Call> {
        let calls = std::mem::take(&mut self.calls);
        let seen = std::mem::take(&mut self.seen);
        self.collect(t, depth, &BTreeSet::new(), 0);
        self.seen = seen;
        std::mem::replace(&mut self.calls, calls)
    }

    /// `d`'s postconditions at the arguments `args`, of a call under
    /// `depth` binders.
    fn posts_at(&self, d: DefId, args: &[&Rc<Tm>], depth: usize) -> Vec<Tm> {
        let g = &self.e.g;
        let Some(spec) = self.e.specs.get(&d) else { return Vec::new() };
        let l = self.n + depth;
        let env = g.id_env(l);
        self.e.stated(|| {
            let mut vals: Vec<Val> = args[..spec.n_binders].iter().map(|a| eval(g, &env, a)).collect();
            let mut call = Val::Neutral(Head::Def(d), Rc::new(Vec::new()));
            for v in &vals {
                call = crate::core::elim(g, call, Elim::App(v.clone(), crate::core::Icit::Expl));
            }
            vals.push(call);
            let at = Env::from(vals);
            spec.preds.iter().filter(|p| p.is_post).map(|p| quote(g, l, &eval(g, &at, &p.tm))).collect()
        })
    }

    /// Match type `p` with `t`, over `l` locals (the obligation's `n`, then
    /// any bound inside the types), binding the unknowns `free`. Types
    /// compare without refinements, as the prover's functions do (one at
    /// `Nat` is the one at `Int`).
    fn matches(&self, p: &Val, t: &Val, l: usize, free: &BTreeSet<u32>, at: &mut Types) -> bool {
        let g = &self.e.g;
        let p = force(g, self.e.unrefined_head(p));
        if let Val::Neutral(Head::Meta(m), _) = &p {
            if free.contains(&m.0) {
                // One type, wherever the unknown is: of no variable bound
                // around it.
                let t = quote(g, l, t);
                let mut vars = BTreeSet::new();
                crate::core::free_vars(&t, 0, &mut vars);
                if vars.iter().any(|v| *v < l - self.n) {
                    return false;
                }
                let t = crate::core::rename_free(&t, 0, &|v| v - (l - self.n));
                return match at.get(&m.0) {
                    Some(x) => self.same(x, &t),
                    None => {
                        at.insert(m.0, t);
                        true
                    }
                };
            }
        }
        let t = force(g, self.e.unrefined_head(t));
        match (&p, &t) {
            (Val::TyCon(a, xs), Val::TyCon(b, ys)) => a == b && xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| self.matches(x, y, l, free, at)),
            (Val::Pi(_, m, _, a, c, _), Val::Pi(_, k, _, b, d, _)) => {
                let x = Val::var(l);
                m == k && self.matches(a, b, l, free, at) && self.matches(&crate::core::apply_closure(g, c, x.clone()), &crate::core::apply_closure(g, d, x), l + 1, free, at)
            }
            // A type constructor.
            (Val::Lam(..), _) | (_, Val::Lam(..)) => {
                let on = |f: &Val| crate::core::elim(g, f.clone(), Elim::App(Val::var(l), crate::core::Icit::Expl));
                self.matches(&on(&p), &on(&t), l + 1, free, at)
            }
            _ => crate::core::tm_eq(&quote(g, l, &p), &quote(g, l, &t)),
        }
    }

    fn same(&self, a: &Tm, b: &Tm) -> bool {
        let g = &self.e.g;
        let ty = |t: &Tm| quote(g, self.n, &self.e.unrefined(&eval(g, &self.env, t)));
        crate::core::tm_eq(&ty(a), &ty(b))
    }

    /// Every way to give types to some of `free`, matching the calls `own`
    /// with calls that didn't come through `source`; each with what the
    /// calls it matched came through. The others stay free: what the fact
    /// says at the types given may not need them.
    fn assignments(&self, own: &[Call], free: &BTreeSet<u32>, source: Source) -> Vec<(Types, BTreeSet<Source>)> {
        let mut done: Vec<(Types, BTreeSet<Source>)> = Vec::new();
        let mut todo = vec![(Types::new(), free.clone(), BTreeSet::new())];
        while let Some((at, mut left, from)) = todo.pop() {
            let Some(m) = left.pop_first() else {
                if !at.is_empty() && !done.iter().any(|(a, f)| same_types(a, &at) && f.is_subset(&from)) {
                    done.push((at, from));
                }
                continue;
            };
            // Of the unknowns, those given a type here and `left` can be
            // matched; one passed over stays itself.
            let open: BTreeSet<u32> = at.keys().copied().chain(left.iter().copied()).chain([m]).collect();
            for c in own {
                let mut of = BTreeSet::new();
                c.tys.iter().flatten().for_each(|t| unknowns(t, &mut of));
                if !of.contains(&m) {
                    continue;
                }
                for x in self.calls.iter().filter(|x| x.def == c.def && !x.from.contains(&source)) {
                    let mut at = at.clone();
                    let fits = c.tys.iter().zip(&x.tys).all(|(p, t)| match (p, t) {
                        (Some(p), Some(t)) => self.matches(&eval(&self.e.g, &self.env, p), &eval(&self.e.g, &self.env, t), self.n, &open, &mut at),
                        _ => false,
                    });
                    if fits && at.contains_key(&m) {
                        let left = left.iter().copied().filter(|m| !at.contains_key(m)).collect();
                        let from: BTreeSet<Source> = from.union(&x.from).copied().collect();
                        if !todo.iter().any(|(a, l, f)| *l == left && same_types(a, &at) && f.is_subset(&from)) {
                            todo.push((at, left, from));
                        }
                    }
                }
            }
            todo.push((at, left, from));
        }
        done
    }
}

fn same_types(a: &Types, b: &Types) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|((m, x), (n, y))| m == n && crate::core::tm_eq(x, y))
}

/// The free types of each function's postconditions, where they have any.
pub type PostTypes = HashMap<DefId, BTreeSet<u32>>;

pub fn post_types(e: &Elab) -> PostTypes {
    let mut out = PostTypes::new();
    for (d, s) in &e.specs {
        let mut free = BTreeSet::new();
        for p in s.preds.iter().filter(|p| p.is_post) {
            unsolved(e, &p.tm, &mut free);
        }
        free.retain(|m| is_type(e, *m));
        if !free.is_empty() {
            out.insert(*d, free);
        }
    }
    out
}

/// The unsolved unknowns of `t`, a term over any locals.
fn unsolved(e: &Elab, t: &Tm, out: &mut BTreeSet<u32>) {
    if let Tm::Meta(m) = t {
        match e.g.meta(*m) {
            Some(v) => unsolved(e, &quote(&e.g, 1 << 20, &v), out),
            None => {
                out.insert(m.0);
            }
        }
    }
    t.each_sub(|x, _| unsolved(e, x, out));
}

pub fn has_unsolved(e: &Elab, t: &Tm) -> bool {
    let mut out = BTreeSet::new();
    unsolved(e, t, &mut out);
    !out.is_empty()
}

/// Whether nothing fixes a type in `t`.
pub fn has_free_type(e: &Elab, t: &Tm) -> bool {
    let mut out = BTreeSet::new();
    unsolved(e, t, &mut out);
    out.iter().any(|m| is_type(e, *m))
}

/// A part of `t` whose type has a type nothing fixes, a call or a
/// constructor's value, and its type, `_` for each such type.
pub fn place(e: &Elab, t: &Tm) -> Option<(Tm, Tm)> {
    let g = &e.g;
    let l = crate::core::max_var(t).map_or(0, |m| m + 1);
    let env = g.id_env(l);
    let (h, args) = t.spine();
    let ty = match h {
        Tm::Def(d) => {
            let mut ty = eval(g, &env, &g.defs.get(d.0 as usize)?.ty);
            for a in &args {
                let Val::Pi(_, _, _, _, c, _) = force(g, ty) else { return None };
                ty = crate::core::apply_closure(g, &c, eval(g, &env, a));
            }
            Some(quote(g, l, &force(g, ty)))
        }
        Tm::ConApp(c, args) => {
            let id = g.cons.get(c.0 as usize)?.ty;
            Some(Tm::TyConApp(id, args.iter().take(g.arity_ty(id)).cloned().collect()))
        }
        _ => None,
    };
    if let Some(ty) = ty.filter(|ty| matches!(ty, Tm::TyConApp(..)) && has_free_type(e, ty)) {
        return Some((blank(&crate::core::zonk_metas(g, l, &ty)), t.clone()));
    }
    let mut parts: Vec<Tm> = Vec::new();
    match t {
        Tm::App(..) => parts.extend(args.into_iter().map(|x| (**x).clone())),
        _ => t.each_sub(|x, n| {
            if n == 0 {
                parts.push(x.clone())
            }
        }),
    }
    parts.iter().find_map(|x| place(e, x))
}

/// `t` with its unknowns as they are shown where not known: `_`.
fn blank(t: &Tm) -> Tm {
    match t.head() {
        Tm::Meta(_) => Tm::Error,
        _ => t.map_sub(|x, _| blank(x)),
    }
}

/// Whether `m` stands for a type, not a type constructor applied to
/// arguments (`?f a`), which a type can't be put in for.
fn is_type(e: &Elab, m: u32) -> bool {
    e.g.meta_origins.borrow().get(&MetaId(m)).is_none_or(|o| o.arity == 0)
}

fn by_unknown(at: Types) -> TypesAt {
    at.into_iter().map(|(m, t)| (MetaId(m), t)).collect()
}

/// How far the prover follows postconditions of calls in postconditions.
pub const POST_ROUNDS: usize = 3;

/// The copies obligation `o` is given of its facts with free types, and of
/// its calls' postconditions with them (`posts`: `post_types`).
pub fn copies(e: &Elab, o: &Obligation, posts: &PostTypes) -> Copies {
    let g = &e.g;
    let n = o.ctx.len();
    let holds = o.let_holds(g);
    let mut out = Copies::default();
    // Each `have`'s fact with unknowns.
    let mut free: Vec<(usize, Tm, BTreeSet<u32>)> = Vec::new();
    for (k, (v, by)) in o.facts.iter_by().enumerate() {
        if by == By::Scope {
            continue;
        }
        let t = o.quote_held(g, &holds, n, v);
        let mut ms = BTreeSet::new();
        unsolved(e, &t, &mut ms);
        ms.retain(|m| is_type(e, *m));
        if ms.is_empty() {
            continue;
        }
        free.push((k, t, ms));
    }
    if free.is_empty() && posts.is_empty() {
        return out;
    }
    if !free.is_empty() {
        // What the scope mentions is one type throughout it: a premise about
        // it may be what a `have`'s precondition was proved by, so the fact
        // is known at that type only.
        let mut held = BTreeSet::new();
        for v in o.facts.scope() {
            unsolved(e, &o.quote_held(g, &holds, n, v), &mut held);
        }
        for v in o.reps.iter().flat_map(|(a, b)| [a, b]) {
            unsolved(e, &o.quote_held(g, &holds, n, v), &mut held);
        }
        for (l, x) in o.ctx.iter().enumerate() {
            unsolved(e, &o.quote_held(g, &holds, l, x.ty), &mut held);
            if let Some(d) = x.def {
                unsolved(e, &o.quote_held(g, &holds, l, d), &mut held);
            }
        }
        for (_, _, ms) in &mut free {
            ms.retain(|m| !held.contains(m));
        }
        free.retain(|(_, _, ms)| !ms.is_empty());
    }
    let mut f = Free { e, n, env: g.id_env(n), params: HashMap::new(), posts, calls: Vec::new(), schemas: BTreeMap::new(), seen: HashMap::new(), todo: Default::default() };
    // The calls each makes itself.
    let mut own: BTreeMap<usize, Vec<Call>> = BTreeMap::new();
    for (k, t, _) in &free {
        let calls = f.own_calls(t, 0);
        own.insert(*k, calls);
    }
    // Those written in the goal, the facts and the `let`s they use.
    for (at, t) in o.held_terms(g, std::iter::once(&o.goal).chain(o.facts.iter_by().filter(|(_, by)| *by == By::Scope).map(|(v, _)| v))) {
        f.todo.push_back((shift(&t, n - at, 0), 0, BTreeSet::new(), POST_ROUNDS));
    }
    for (k, (v, by)) in o.facts.iter_by().enumerate() {
        if by != By::Scope {
            let from = free.iter().filter(|(j, ..)| *j == k).map(|_| Source::Fact(k)).collect();
            f.todo.push_back((o.quote_held(g, &holds, n, v), 0, from, POST_ROUNDS));
        }
    }
    let mut given: Vec<Vec<(Types, BTreeSet<Source>)>> = vec![Vec::new(); free.len()];
    let mut post_given: BTreeMap<DefId, Vec<(Types, BTreeSet<Source>)>> = BTreeMap::new();
    // Whether `new` adds to what is given already.
    let adds = |given: &mut Vec<(Types, BTreeSet<Source>)>, at: &Types, from: &BTreeSet<Source>| {
        if given.iter().any(|(a, s)| same_types(a, at) && s.is_subset(from)) {
            return false;
        }
        given.push((at.clone(), from.clone()));
        true
    };
    loop {
        while let Some((t, depth, from, rounds)) = f.todo.pop_front() {
            f.collect(&t, depth, &from, rounds);
        }
        for (i, (k, t, ms)) in free.iter().enumerate() {
            let source = Source::Fact(*k);
            for (at, mut from) in f.assignments(&own[k], ms, source) {
                from.insert(source);
                if adds(&mut given[i], &at, &from) {
                    f.todo.push_back((put(t, &at, 0), 0, from, POST_ROUNDS));
                }
            }
        }
        // A postcondition, at the arguments of each call of the function.
        for (d, schemas) in f.schemas.clone() {
            let source = Source::Posts(d);
            for s in schemas {
                // One of its free types may be in another postcondition.
                let ms = posts[&d].iter().copied().filter(|m| { let mut o = BTreeSet::new(); unknowns(&s.says, &mut o); o.contains(m) }).collect();
                for (at, from) in f.assignments(&s.own, &ms, source) {
                    let mut from: BTreeSet<Source> = from.union(&s.from).copied().collect();
                    from.insert(source);
                    if adds(post_given.entry(d).or_default(), &at, &from) {
                        f.todo.push_back((put(&s.says, &at, s.depth), s.depth, from, POST_ROUNDS));
                    }
                }
            }
        }
        if f.todo.is_empty() {
            break;
        }
    }
    // Each once, whatever it came through; not at the free type itself.
    let distinct = |given: Vec<(Types, BTreeSet<Source>)>| {
        let mut out: Vec<Types> = Vec::new();
        for (at, _) in given {
            let itself = at.iter().all(|(m, t)| matches!(t.head(), Tm::Meta(x) if x.0 == *m));
            if !itself && !out.iter().any(|a| same_types(a, &at)) {
                out.push(at);
            }
        }
        out
    };
    for ((k, t, _), given) in free.iter().zip(given) {
        let given = distinct(given);
        for at in &given {
            out.facts.push(e.stated(|| eval(g, &g.id_env(n), &put(t, at, 0))));
        }
        out.at.push((*k, given.into_iter().map(by_unknown).collect()));
    }
    for (d, given) in post_given {
        let ats = distinct(given);
        if !ats.is_empty() {
            out.posts.push((d, ats.into_iter().map(by_unknown).collect()));
        }
    }
    out
}
