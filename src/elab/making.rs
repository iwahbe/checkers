//! How a test's inputs are made (§17.2): a maker for each type an input
//! holds, planned from the types' declarations. The check of a `test`
//! (E0378) and the program of its tests (`test_build`) both follow this
//! plan, so what is accepted is what can be made.
//!
//! A maker follows how its type is written. A type constructor at arguments
//! has a maker of its own (`MadeType`), with how each constructor's fields
//! are made; so has a function giving a type at arguments its value isn't
//! known for (`vec n`), made as the type it gives; and a type that is an
//! `if` or `match` on a value known only in the run is made by the same
//! `if` or `match`, with a maker in each arm.
//!
//! A maker may depend on values made before (`Bounded n`, after a field
//! `n`): it is a function of those. And a parameter its type may remake
//! (`remade`) is given to it when it runs: a value, or a type with its own
//! maker. Every other argument is a part of which maker it is. That leaves
//! finitely many, so planning ends, however many types a value may hold.

use super::remade::{type_fn_params, Node, Remade};
use super::testing::{Through, Unmade};
use super::*;

/// What a maker is a function of, or a field made before.
#[derive(Clone)]
pub(super) enum Slot {
    /// A value of this type.
    Value(Val),
    /// A type, or a type constructor, of this kind.
    Type(Val, Origin),
    /// The maker of the type at the level before; of a type constructor's,
    /// a function from its arguments, each type with its maker.
    Maker,
}

/// Where a type variable comes from, for a message.
#[derive(Clone, Copy)]
pub(super) enum Origin {
    /// A parameter of the test, by its level.
    Test(usize),
    Param,
    /// A value a type is computed from holds it.
    Held,
}

/// What values are made: `node` at arguments.
pub(super) struct MadeType {
    pub node: Node,
    /// What it is a function of.
    pub scope: Vec<Slot>,
    /// The type, over those.
    pub ty: Val,
    pub how: Parts,
    /// The fields it was first reached through.
    through: Through,
}

/// How a `MadeType`'s values are made.
pub(super) enum Parts {
    /// Not looked at yet.
    Todo,
    /// By one of these constructors, each with its fields' makers: each over
    /// the scope and the fields before it.
    Ctors(Vec<(ConId, Vec<Maker>)>),
    /// As the type the function gives.
    Is(Maker),
}

/// How values of a type are made.
pub(super) struct Maker {
    /// The type without its refinements.
    pub ty: Val,
    /// Its refinements, from the outermost in: their aliases, and the
    /// arguments.
    pub links: Vec<(DefId, Vec<Val>)>,
    pub how: How,
}

pub(super) enum How {
    Int(crate::range::Range),
    String,
    /// A list, or an array (`true`), of values of the type, made as given.
    Seq(bool, Val, Box<Maker>),
    /// By the `made` of this number, given these.
    Made(usize, Vec<Arg>),
    /// By the maker at this level, given these.
    Given(usize, Vec<Arg>),
    /// By the arm of a `match` on this value.
    Match(Val, Vec<(Arm, Maker)>),
    /// Not a type that can be made: reported.
    Unmade,
}

pub(super) enum Arm {
    /// A constructor, and how many fields it binds.
    Con(ConId, usize),
    Lit(Lit),
    Default,
}

pub(super) enum Arg {
    Value(Val),
    Type(Val),
    /// A maker, as a function of these (a type constructor's arguments).
    Maker(Vec<Slot>, Maker),
}

/// What a `MadeType`'s constructors say of how large its values are.
#[derive(Clone, Default, PartialEq)]
pub(super) struct Facts {
    /// The makers its values are made by, through any number of fields:
    /// itself, if it is recursive.
    pub reaches: HashSet<usize>,
    pub takes_size: bool,
    /// How many constructors its smallest value has one inside the other,
    /// whatever the values its fields' types are computed from; `None`:
    /// it isn't known to have one. A given maker's values count as none.
    pub ends: Option<usize>,
    /// The same, for the values that make it least.
    pub may_end: Option<usize>,
}

impl Maker {
    /// The makers its values are made by, not through their fields.
    pub fn uses(&self, out: &mut Vec<usize>) {
        match &self.how {
            How::Made(_, args) | How::Given(_, args) => {
                if let How::Made(i, _) = &self.how {
                    out.push(*i);
                }
                for a in args {
                    if let Arg::Maker(_, m) = a {
                        m.uses(out);
                    }
                }
            }
            How::Seq(_, _, m) => m.uses(out),
            How::Match(_, arms) => arms.iter().for_each(|(_, m)| m.uses(out)),
            How::Int(_) | How::String | How::Unmade => {}
        }
    }

    /// Whether its values take some of the size they are given.
    pub fn takes_size(&self, facts: &[Facts]) -> bool {
        match &self.how {
            How::Int(_) | How::Unmade => false,
            How::String | How::Seq(..) | How::Given(..) => true,
            How::Made(i, _) => facts[*i].takes_size,
            How::Match(_, arms) => arms.iter().any(|(_, m)| m.takes_size(facts)),
        }
    }

    fn ends(&self, facts: &[Facts]) -> Option<usize> {
        match &self.how {
            How::Made(i, _) => facts[*i].ends,
            How::Match(_, arms) => arms.iter().try_fold(0, |a, (_, m)| Some(a.max(m.ends(facts)?))),
            _ => Some(0),
        }
    }

    fn may_end(&self, facts: &[Facts]) -> Option<usize> {
        match &self.how {
            How::Made(i, _) => facts[*i].may_end,
            How::Match(_, arms) => arms.iter().filter_map(|(_, m)| m.may_end(facts)).min(),
            _ => Some(0),
        }
    }
}

/// `Facts::ends` of a constructor's values, and `may_end`.
pub(super) fn ctor_ends(fields: &[Maker], facts: &[Facts]) -> (Option<usize>, Option<usize>) {
    let most = |f: &dyn Fn(&Maker) -> Option<usize>| fields.iter().try_fold(0, |a, m| Some(a.max(f(m)?))).map(|h| h + 1);
    (most(&|m| m.ends(facts)), most(&|m| m.may_end(facts)))
}

/// The makers of the inputs planned so far.
#[derive(Default)]
pub(super) struct Plan {
    pub made: Vec<MadeType>,
    /// Which of `made` a type is, by how it is written.
    index: HashMap<String, usize>,
    pub facts: Vec<Facts>,
    /// Why some type's values can't be made, and the fields it is reached
    /// through: the first found.
    pub unmade: Option<(Unmade, Through)>,
}

fn min(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    a.into_iter().chain(b).min()
}

impl Plan {
    /// How an input of type `v` is made, over `scope`, and with it every
    /// type it holds. `range`: constant bounds known of it beyond its type's
    /// (a test's preconditions').
    pub fn input(&mut self, e: &Elab, v: &Val, scope: &[Slot], range: Option<crate::range::Range>) -> Maker {
        let remade = e.remade(v);
        let start = self.made.len();
        let mut p = Planner { e, plan: self, remade };
        let m = p.maker(v, scope, range, &Vec::new());
        // Looking at a type's constructors adds the types their fields
        // hold, in the order they are reached.
        let mut i = start;
        while i < p.plan.made.len() {
            let parts = p.parts(i);
            p.plan.made[i].how = parts;
            i += 1;
        }
        self.find_facts(start);
        m
    }

    /// The facts of `made` from `start` on: each only grows (how soon a
    /// value ends only falls), so repeating until nothing changes ends. What
    /// those before hold was all there when theirs were found.
    fn find_facts(&mut self, start: usize) {
        self.facts.resize(self.made.len(), Facts::default());
        loop {
            let mut changed = false;
            for i in start..self.made.len() {
                let mut f = self.facts[i].clone();
                let alts: Vec<&[Maker]> = match &self.made[i].how {
                    Parts::Todo => Vec::new(),
                    Parts::Ctors(cs) => cs.iter().map(|(_, fields)| fields.as_slice()).collect(),
                    Parts::Is(m) => vec![std::slice::from_ref(m)],
                };
                for fields in alts {
                    let mut uses = Vec::new();
                    fields.iter().for_each(|m| m.uses(&mut uses));
                    for j in uses {
                        f.reaches.insert(j);
                        f.reaches.extend(self.facts[j].reaches.iter().copied());
                    }
                    f.takes_size |= fields.iter().any(|m| m.takes_size(&self.facts));
                    let (ends, may_end) = ctor_ends(fields, &self.facts);
                    f.ends = min(f.ends, ends);
                    f.may_end = min(f.may_end, may_end);
                }
                f.takes_size |= f.reaches.contains(&i);
                if f != self.facts[i] {
                    self.facts[i] = f;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // A type not known to end takes one of the size for each value, so
        // what holds it takes some too.
        loop {
            let mut changed = false;
            for i in start..self.made.len() {
                if !self.facts[i].takes_size && (self.facts[i].ends.is_none() || self.facts[i].reaches.iter().any(|j| self.facts[*j].takes_size)) {
                    self.facts[i].takes_size = true;
                    changed = true;
                }
            }
            if !changed {
                return;
            }
        }
    }

    /// Whether a value of `made`'s type `i` made of `fields` can hold one of
    /// type `i` again.
    pub fn recursive(&self, i: usize, fields: &[Maker]) -> bool {
        let mut uses = Vec::new();
        fields.iter().for_each(|m| m.uses(&mut uses));
        uses.iter().any(|j| *j == i || self.facts[*j].reaches.contains(&i))
    }
}

struct Planner<'a> {
    e: &'a Elab,
    plan: &'a mut Plan,
    remade: Remade,
}

impl Planner<'_> {
    fn eval(&self, env: &[Val], t: &Tm) -> Val {
        without_delta(&self.e.g, || eval(&self.e.g, &crate::core::Env::from(env.to_vec()), t))
    }

    fn quote(&self, depth: usize, v: &Val) -> Tm {
        without_delta(&self.e.g, || quote(&self.e.g, depth, v))
    }

    fn unmade(&mut self, why: Unmade, through: &Through) -> How {
        self.plan.unmade.get_or_insert_with(|| (why, through.clone()));
        How::Unmade
    }

    /// How values of type `v` are made, over `scope`.
    fn maker(&mut self, v: &Val, scope: &[Slot], range: Option<crate::range::Range>, through: &Through) -> Maker {
        let e = self.e;
        let computed = e.computed(v);
        for (d, _) in &computed.links {
            if e.alias_preds.get(d).into_iter().flatten().any(|p| !Elab::forall_free(&p.tm)) {
                self.unmade(Unmade::Forall(*d), through);
            }
        }
        let wk = &e.g.well_known;
        let how = match &computed.ty {
            Val::TyCon(t, _) if Some(*t) == wk.int => {
                // The constant bounds its predicates give.
                let mut r = range.unwrap_or(crate::range::Range::ANY);
                for (d, _) in &computed.links {
                    for p in e.alias_preds.get(d).into_iter().flatten() {
                        r = r.meet(super::interval::subject_range(&p.tm, 0, &|t| e.constant(t)));
                    }
                }
                How::Int(r)
            }
            Val::TyCon(t, _) if Some(*t) == wk.string => How::String,
            Val::TyCon(t, args) if (Some(*t) == wk.array || Some(*t) == wk.list) && args.len() == 1 => {
                let elem = self.maker(&args[0], scope, None, through);
                How::Seq(Some(*t) == wk.array, args[0].clone(), Box::new(elem))
            }
            Val::TyCon(t, _) if e.g.tys[t.0 as usize].is_abstract => self.unmade(Unmade::Abstract(*t), through),
            Val::TyCon(t, args) => self.made(Node::Ty(*t), args, scope, through),
            Val::Pi(..) => self.unmade(Unmade::Function, through),
            Val::Univ(_) => self.unmade(Unmade::Type, through),
            // Already reported.
            Val::Error => How::Unmade,
            Val::Neutral(h, sp) => match (computed.call, sp.iter().position(|e| matches!(e, Elim::Case(..)))) {
                (Some((d, args)), _) => self.made(Node::Fn(d), &args, scope, through),
                (None, Some(k)) => {
                    let on = Val::Neutral(h.clone(), Rc::new(sp[..k].to_vec()));
                    self.arms(on, &sp[k], &sp[k + 1..], scope, through)
                }
                (None, None) => match h {
                    Head::Var(l) => match (&scope[*l], scope.get(l + 1)) {
                        (Slot::Type(kind, _), Some(Slot::Maker)) => {
                            // A type constructor at all of its arguments.
                            let mut kind = kind.clone();
                            let mut args = Vec::new();
                            for a in sp.iter() {
                                let (Elim::App(a, _), Val::Pi(_, _, _, dom, c, _)) = (a, force(&e.g, kind)) else { return Maker { how: self.unmade(Unmade::Stuck, through), ty: computed.ty, links: computed.links } };
                                self.given(a, &dom, true, scope, through, &mut args);
                                kind = apply_closure(&e.g, &c, a.clone());
                            }
                            How::Given(l + 1, args)
                        }
                        (Slot::Type(_, Origin::Test(l)), _) => self.unmade(Unmade::Param(*l), through),
                        (Slot::Type(_, Origin::Param), _) => self.unmade(Unmade::Stuck, through),
                        (Slot::Type(_, Origin::Held), _) => self.unmade(Unmade::Type, through),
                        _ => {
                            // A class's type, in a dictionary.
                            let class = sp.iter().find_map(|x| if let Elim::Field(c, i) = x { e.g.is_dict_type_field(*c, *i).then_some((*c, *i)) } else { None });
                            self.unmade(class.map_or(Unmade::Stuck, |(c, i)| Unmade::Class(c, i)), through)
                        }
                    },
                    Head::Def(d) => {
                        let why = e.g.assoc_def(*d).map_or(Unmade::Stuck, |(c, i, _)| Unmade::Class(c, i));
                        self.unmade(why, through)
                    }
                    _ => self.unmade(Unmade::Stuck, through),
                },
            },
            Val::Lam(..) | Val::Lit(_) | Val::Con(..) | Val::Known(_) => self.unmade(Unmade::Stuck, through),
        };
        Maker { ty: computed.ty, links: computed.links, how }
    }

    /// The makers of the types a `match` on `on` gives, each then given
    /// `rest`.
    fn arms(&mut self, on: Val, case: &Elim, rest: &[Elim], scope: &[Slot], through: &Through) -> How {
        let Elim::Case(c, env) = case else { return How::Unmade };
        let g = &self.e.g;
        let gives = |env: &crate::core::Env, body: &Tm| rest.iter().fold(eval(g, env, body), |v, e| crate::core::elim(g, v, e.clone()));
        let ty_args = match self.value_ty(scope, &on).map(|t| force(g, t)) {
            Some(Val::TyCon(_, args)) => Some(args),
            _ => None,
        };
        let mut arms = Vec::new();
        for (con, n, body) in &c.branches {
            let mut inner = scope.to_vec();
            let mut env = env.clone();
            let mut of: Option<Vec<Val>> = ty_args.as_ref().map(|a| a.to_vec());
            for k in 0..*n {
                let x = Val::var(inner.len());
                // A field's type, where the value's is known.
                let ty = match &mut of {
                    Some(of) => {
                        let ty = self.eval(of, &g.cons[con.0 as usize].fields[k].3);
                        of.push(x.clone());
                        ty
                    }
                    None => Val::Error,
                };
                env.push(x);
                inner.push(if self.is_kind(inner.len(), &ty) { Slot::Type(ty, Origin::Held) } else { Slot::Value(ty) });
            }
            let ty = gives(&env, body);
            arms.push((Arm::Con(*con, *n), self.maker(&ty, &inner, None, through)));
        }
        for (l, body) in &c.lits {
            arms.push((Arm::Lit(l.clone()), self.maker(&gives(env, body), scope, None, through)));
        }
        if let Some(body) = &c.default {
            arms.push((Arm::Default, self.maker(&gives(env, body), scope, None, through)));
        }
        How::Match(on, arms)
    }

    /// What a parameter of type `ty` is to a maker, whether a value's or a
    /// type's: with its own maker if values of it are held.
    fn slots(&self, ty: Val, holds: bool, out: &mut Vec<Slot>) {
        if !self.is_kind(out.len(), &ty) {
            out.push(Slot::Value(ty));
            return;
        }
        out.push(Slot::Type(ty, Origin::Param));
        if holds {
            out.push(Slot::Maker);
        }
    }

    /// `a`, of type `ty`, as it is given to a maker: for `slots`.
    fn given(&mut self, a: &Val, ty: &Val, holds: bool, scope: &[Slot], through: &Through, out: &mut Vec<Arg>) {
        if !self.is_kind(scope.len(), ty) {
            out.push(Arg::Value(a.clone()));
            return;
        }
        out.push(Arg::Type(a.clone()));
        if !holds {
            return;
        }
        // A type constructor's: over its own arguments, the type it gives.
        let g = &self.e.g;
        let mut inner = scope.to_vec();
        let (mut a, mut kind) = (a.clone(), force(g, ty.clone()));
        while let Val::Pi(_, _, icit, dom, c, _) = kind {
            let x = Val::var(inner.len());
            self.slots((*dom).clone(), true, &mut inner);
            a = crate::core::app(g, force(g, a), x.clone(), icit);
            kind = force(g, apply_closure(g, &c, x));
        }
        let m = self.maker(&a, &inner, None, through);
        out.push(Arg::Maker(inner.split_off(scope.len()), m));
    }

    fn is_kind(&self, depth: usize, ty: &Val) -> bool {
        crate::core::is_type_former(&self.quote(depth, ty))
    }

    /// The type of `v`, a variable or a call, or a field of one.
    fn value_ty(&self, scope: &[Slot], v: &Val) -> Option<Val> {
        let g = &self.e.g;
        let Val::Neutral(h, sp) = v else { return None };
        let mut ty = match h {
            Head::Var(l) => match &scope[*l] {
                Slot::Value(ty) => ty.clone(),
                _ => return None,
            },
            Head::Def(d) => self.eval(&[], &g.defs[d.0 as usize].ty),
            _ => return None,
        };
        for (k, e) in sp.iter().enumerate() {
            ty = match (e, force(g, ty)) {
                (Elim::App(a, _), Val::Pi(_, _, _, _, c, _)) => apply_closure(g, &c, a.clone()),
                (Elim::Field(c, i), Val::TyCon(t, args)) if t == g.cons[c.0 as usize].ty => {
                    let mut env = args.to_vec();
                    let whole = Val::Neutral(h.clone(), Rc::new(sp[..k].to_vec()));
                    env.extend((0..*i).map(|j| crate::core::elim(g, whole.clone(), Elim::Field(*c, j))));
                    self.eval(&env, &g.cons[c.0 as usize].fields[*i].3)
                }
                _ => return None,
            };
        }
        Some(ty)
    }

    /// `node` at `args`, over `scope`: which of `made`, and what it is
    /// given. Two types written alike, over things of the same types, are
    /// one.
    fn made(&mut self, node: Node, args: &[Val], scope: &[Slot], through: &Through) -> How {
        let e = self.e;
        let depth = scope.len();
        let params: Vec<(Name, Tm)> = match node {
            Node::Ty(t) => e.g.tys[t.0 as usize].params.clone(),
            Node::Fn(d) => type_fn_params(&e.g.defs[d.0 as usize].ty).into_iter().map(|(x, _, _, t)| (x, t)).collect(),
            Node::Applied => Vec::new(),
        };
        // The parameters given when it runs: those remade, and those whose
        // types mention one that is.
        let mut given: Vec<bool> = Vec::new();
        for (k, (_, ty)) in params.iter().enumerate() {
            let mut free = BTreeSet::new();
            crate::core::free_vars(ty, 0, &mut free);
            given.push(self.remade.remakes(node, k) || free.iter().any(|i| given[k - 1 - i]));
        }
        // What the other arguments mention, and what the types of that do.
        let written: Vec<Tm> = args.iter().zip(&given).map(|(a, g)| if *g { Tm::Error } else { self.quote(depth, &e.plain(a)) }).collect();
        let mut over: BTreeSet<usize> = BTreeSet::new();
        let mut todo = written.clone();
        while let Some(t) = todo.pop() {
            let mut free = BTreeSet::new();
            crate::core::free_vars(&t, 0, &mut free);
            for l in free.into_iter().map(|i| depth - 1 - i) {
                if over.insert(l) {
                    if let Slot::Value(ty) | Slot::Type(ty, _) = &scope[l] {
                        todo.push(self.quote(depth, ty));
                    }
                    if matches!(scope.get(l + 1), Some(Slot::Maker)) {
                        over.insert(l + 1);
                    }
                }
            }
        }
        let over: Vec<usize> = over.into_iter().collect();
        // `t`, over `scope`, over the first `n` of those alone.
        let alone = |t: &Tm, n: usize| {
            let t = crate::core::rename_free(t, 0, &|i| n - 1 - over.iter().position(|o| *o == depth - 1 - i).expect("what the type mentions"));
            without_delta(&e.g, || eval(&e.g, &(0..n).map(Val::var).collect::<crate::core::Env>(), &t))
        };
        let mut inner: Vec<Slot> = Vec::new();
        let mut gives: Vec<Arg> = Vec::new();
        for (k, l) in over.iter().enumerate() {
            let (slot, arg) = match &scope[*l] {
                Slot::Value(ty) => (Slot::Value(alone(&self.quote(depth, ty), k)), Arg::Value(Val::var(*l))),
                Slot::Type(ty, from) => (Slot::Type(alone(&self.quote(depth, ty), k), *from), Arg::Type(Val::var(*l))),
                Slot::Maker => (Slot::Maker, Arg::Value(Val::var(*l))),
            };
            inner.push(slot);
            gives.push(arg);
        }
        let mut own: Vec<Val> = Vec::new();
        for (k, (_, ty)) in params.iter().enumerate() {
            if !given[k] {
                own.push(alone(&written[k], over.len()));
                continue;
            }
            let ty = self.eval(&own, ty);
            own.push(Val::var(inner.len()));
            let holds = self.remade.holds(node, k);
            // Its kind, over `scope`: of the arguments themselves.
            let kind = self.eval(&args[..k], &params[k].1);
            self.given(&args[k], &kind, holds, scope, through, &mut gives);
            self.slots(ty, holds, &mut inner);
        }
        let ty = match node {
            Node::Ty(t) => Val::TyCon(t, own.into()),
            Node::Fn(d) => e.type_fn_call(d, &own),
            Node::Applied => Val::Error,
        };
        let shown = |k: usize, s: &Slot| match s {
            Slot::Value(t) => format!("{:?}", self.quote(k, t)),
            Slot::Type(t, _) => format!("type {:?}", self.quote(k, t)),
            Slot::Maker => "maker".to_string(),
        };
        let key = format!("{:?} {:?}", inner.iter().enumerate().map(|(k, s)| shown(k, s)).collect::<Vec<_>>(), self.quote(inner.len(), &ty));
        let next = self.plan.made.len();
        let i = *self.plan.index.entry(key).or_insert(next);
        if i == next {
            self.plan.made.push(MadeType { node, scope: inner, ty, how: Parts::Todo, through: through.clone() });
        }
        How::Made(i, gives)
    }

    /// How the values of `made`'s type `i` are made.
    fn parts(&mut self, i: usize) -> Parts {
        let e = self.e;
        let m = &self.plan.made[i];
        let (scope, through) = (m.scope.clone(), m.through.clone());
        let t = match (m.node, m.ty.clone()) {
            (Node::Fn(d), Val::Neutral(_, sp)) => {
                let args: Vec<Val> = sp.iter().filter_map(|e| if let Elim::App(a, _) = e { Some(a.clone()) } else { None }).collect();
                let gives = e.type_fn_body(d, &args).unwrap_or(Val::Error);
                return Parts::Is(self.maker(&gives, &scope, None, &through));
            }
            (Node::Ty(t), Val::TyCon(_, args)) => (t, args),
            _ => return Parts::Ctors(Vec::new()),
        };
        let (t, args) = t;
        let mut out = Vec::new();
        for c in e.g.tys[t.0 as usize].ctors.clone() {
            if e.con_teqs.get(&c).is_some_and(|q| !q.is_empty()) {
                self.unmade(Unmade::Equation(c), &through);
                continue;
            }
            // The fields' types, over the arguments and the fields before.
            let mut scope = scope.clone();
            let mut env = args.to_vec();
            let mut makers = Vec::new();
            for (k, f) in e.g.cons[c.0 as usize].fields.iter().enumerate() {
                let ty = self.eval(&env, &f.3);
                let mut through = through.clone();
                through.push((c, k));
                if f.1 == Mult::Zero {
                    // A type a constructor holds, or a value only proofs
                    // see: neither is made.
                    let why = if self.is_kind(scope.len(), &ty) { Unmade::Type } else { Unmade::Ghost };
                    self.unmade(why, &through);
                }
                makers.push(self.maker(&ty, &scope, None, &through));
                env.push(Val::var(scope.len()));
                scope.push(Slot::Value(ty));
            }
            out.push((c, makers));
        }
        Parts::Ctors(out)
    }
}
