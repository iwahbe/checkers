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

impl Maker {
    /// The makers a value is made by before any part of it is.
    fn uses(&self, out: &mut Vec<usize>) {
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
            How::Match(_, arms) => arms.iter().for_each(|(_, m)| m.uses(out)),
            How::Int(_) | How::String | How::Seq(..) | How::Unmade => {}
        }
    }

    /// Whether its values may have more parts than its smallest.
    pub fn varies(&self, facts: &[Facts]) -> bool {
        match &self.how {
            How::Int(_) | How::Unmade => false,
            How::String | How::Seq(..) | How::Given(..) => true,
            How::Made(i, _) => facts[*i].varies,
            How::Match(_, arms) => {
                let least = |m: &Maker| if let How::Made(i, _) = &m.how { facts[*i].least } else { Some(Fewest::Is(0)) };
                arms.iter().any(|(_, m)| m.varies(facts) || !matches!(least(m), Some(Fewest::Is(_))) || least(m) != least(&arms[0].1))
            }
        }
    }

    /// Whether what it is given mentions a level from `from` up to `depth`,
    /// its own scope's.
    fn mentions(&self, e: &Elab, from: usize, depth: usize) -> bool {
        self.mentions_in(e, from..depth, depth)
    }

    fn mentions_in(&self, e: &Elab, levels: std::ops::Range<usize>, depth: usize) -> bool {
        let value = |v: &Val| {
            let mut free = BTreeSet::new();
            crate::core::free_vars(&without_delta(&e.g, || quote(&e.g, depth, v)), 0, &mut free);
            free.into_iter().any(|i| levels.contains(&(depth - 1 - i)))
        };
        self.links.iter().any(|(_, args)| args.iter().any(value))
            || match &self.how {
                How::Int(_) | How::String | How::Unmade => false,
                How::Seq(_, ty, m) => value(ty) || m.mentions_in(e, levels.clone(), depth),
                How::Made(_, args) | How::Given(_, args) => {
                    matches!(&self.how, How::Given(l, _) if levels.contains(l))
                        || args.iter().any(|a| match a {
                            Arg::Value(v) | Arg::Type(v) => value(v),
                            Arg::Maker(over, m) => m.mentions_in(e, levels.clone(), depth + over.len()),
                        })
                }
                How::Match(on, arms) => {
                    let binds = |a: &Arm| if let Arm::Con(_, n) = a { *n } else { 0 };
                    value(on) || arms.iter().any(|(a, m)| m.mentions_in(e, levels.clone(), depth + binds(a)))
                }
            }
    }
}

/// How many parts (§17.2) the smallest value of a type has.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Fewest {
    /// This many.
    Is(u64),
    /// It depends on the makers its own is given, so it is computed when it
    /// runs (`$least.T`): this many, if values of theirs had none.
    Given(u64),
    /// It depends on values known only when it runs, or on how far a type
    /// computed from one goes: no fewer than this.
    AtLeast(u64),
}

impl Fewest {
    pub fn parts(self) -> u64 {
        match self {
            Fewest::Is(n) | Fewest::Given(n) | Fewest::AtLeast(n) => n,
        }
    }

    /// Whether it is known before a value is made, so that a value can
    /// always be made with that many parts.
    pub fn known(self) -> bool {
        !matches!(self, Fewest::AtLeast(_))
    }

    /// Of a value that holds both.
    fn and(self, other: Fewest) -> Fewest {
        self.with(other, self.parts().saturating_add(other.parts()))
    }

    /// `n`, known as well as both are.
    fn with(self, other: Fewest, n: u64) -> Fewest {
        match (self, other) {
            (Fewest::AtLeast(_), _) | (_, Fewest::AtLeast(_)) => Fewest::AtLeast(n),
            (Fewest::Given(_), _) | (_, Fewest::Given(_)) => Fewest::Given(n),
            _ => Fewest::Is(n),
        }
    }
}

/// What a `MadeType`'s declaration says of how large its values are.
#[derive(Clone, Default)]
pub(super) struct Facts {
    /// `None`: it has no value.
    pub least: Option<Fewest>,
    /// The constructor of its smallest value, where that is known.
    pub first: usize,
    /// Whether its values may have more parts than its smallest.
    pub varies: bool,
    /// Whether finding out what its type is may come back to it with no
    /// part made on the way (`fn pick n = if n == 0 then Int else pick (n - 1)`).
    pub turns: bool,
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
        self.find_facts(e, start);
        m
    }

    /// How many parts the smallest value of `m`, over a scope of `depth`,
    /// has, as is known where the first `at` of that are.
    pub fn least(&self, e: &Elab, m: &Maker, depth: usize, at: usize) -> Option<Fewest> {
        // Known only once values made later are.
        let later = |l: Fewest| if matches!(l, Fewest::Given(_)) && m.mentions(e, at, depth) { Fewest::AtLeast(l.parts()) } else { l };
        match &m.how {
            How::Int(_) | How::String | How::Seq(..) | How::Unmade => Some(Fewest::Is(0)),
            How::Given(..) => Some(later(Fewest::Given(0))),
            How::Made(i, _) => self.facts[*i].least.map(later),
            // Which arm it is isn't known: the largest, if each is known.
            How::Match(_, arms) => {
                let of = |(a, m): &(Arm, Maker)| self.least(e, m, depth + if let Arm::Con(_, n) = a { *n } else { 0 }, at);
                let each: Vec<Option<Fewest>> = arms.iter().map(of).collect();
                let known = each.iter().try_fold(Fewest::Is(0), |a, l| l.filter(|l| l.known()).map(|l| a.with(l, a.parts().max(l.parts()))));
                known.or_else(|| each.into_iter().flatten().map(|l| l.parts()).min().map(Fewest::AtLeast))
            }
        }
    }

    /// The same, of a constructor's values, over a scope of `at` before its
    /// fields: a constructor with fields is a part itself.
    pub fn ctor_least(&self, e: &Elab, fields: &[Maker], at: usize) -> Option<Fewest> {
        let own = Fewest::Is(u64::from(!fields.is_empty()));
        fields.iter().enumerate().try_fold(own, |a, (k, m)| Some(a.and(self.least(e, m, at + k, at)?)))
    }

    /// The facts of `made` from `start` on. What those before hold was all
    /// there when theirs were found.
    fn find_facts(&mut self, e: &Elab, start: usize) {
        self.facts.resize(self.made.len(), Facts::default());
        // The smallest first, so what a smallest value holds is found before
        // it, and following smallest values always ends (Knuth's
        // generalization of Dijkstra's algorithm). Those known before one is
        // made come before the others.
        for known in [true, false] {
            let mut todo: Vec<usize> = (start..self.made.len()).filter(|i| self.facts[*i].least.is_none()).collect();
            loop {
                let smallest = |i: usize| {
                    let at = self.made[i].scope.len();
                    let alts: Vec<Option<Fewest>> = match &self.made[i].how {
                        Parts::Todo => Vec::new(),
                        Parts::Ctors(cs) => cs.iter().map(|(_, fields)| self.ctor_least(e, fields, at)).collect(),
                        Parts::Is(m) => vec![self.least(e, m, at, at)],
                    };
                    let alts = alts.into_iter().enumerate().filter_map(|(k, l)| l.map(|l| (l, k)));
                    alts.filter(|(l, _)| l.known() || !known).min_by_key(|(l, k)| (l.parts(), *k))
                };
                let Some((l, first, i)) = todo.iter().filter_map(|i| smallest(*i).map(|(l, k)| (l, k, *i))).min_by_key(|(l, _, i)| (l.parts(), *i)) else { break };
                self.facts[i].least = Some(if known { l } else { Fewest::AtLeast(l.parts()) });
                self.facts[i].first = first;
                todo.retain(|j| *j != i);
            }
        }
        // Whether values vary only becomes so, so repeating ends.
        loop {
            let mut changed = false;
            for i in start..self.made.len() {
                let at = self.made[i].scope.len();
                let varies = match &self.made[i].how {
                    Parts::Todo => false,
                    Parts::Ctors(cs) => {
                        let least = self.facts[i].least;
                        !matches!(least, Some(Fewest::Is(_)))
                            || cs.iter().any(|(_, fields)| self.ctor_least(e, fields, at) != least || fields.iter().any(|m| m.varies(&self.facts)))
                    }
                    Parts::Is(m) => !matches!(self.facts[i].least, Some(Fewest::Is(_))) || m.varies(&self.facts),
                };
                if varies && !self.facts[i].varies {
                    self.facts[i].varies = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for i in start..self.made.len() {
            let known = self.facts[i].least.is_some_and(Fewest::known);
            self.facts[i].turns = !known && self.comes_back(i);
        }
    }

    /// Whether type `i` is given by functions that come back to `i`.
    fn comes_back(&self, i: usize) -> bool {
        let (mut todo, mut seen) = (vec![i], HashSet::new());
        while let Some(j) = todo.pop() {
            let Parts::Is(m) = &self.made[j].how else { continue };
            let mut uses = Vec::new();
            m.uses(&mut uses);
            if uses.contains(&i) {
                return true;
            }
            todo.extend(uses.into_iter().filter(|k| seen.insert(*k)));
        }
        false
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
