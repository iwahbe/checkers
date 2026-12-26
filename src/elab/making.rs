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
//!
//! How a test's result is checked (§17.1) is planned the same way (`Plan::
//! check`): a check for each type it holds, which follows the type as its
//! maker would. The result's type is known twice there: as written, and as
//! its body was proved to meet it, without the refinements a run is to
//! check. Both are followed together, so a field's type, however it is
//! computed, says what is left to check of it: what the first has and the
//! second doesn't. Where they are the same nothing is. Where they aren't and
//! no run can look (`How::Cant`), the test is an error (E0381), never
//! passed over.

use super::remade::{type_fn_params, Node, Remade};
use super::testing::{Through, Unmade};
use super::*;

/// What a maker is a function of, or a field made before.
#[derive(Clone)]
pub(super) enum Slot {
    /// A value of this type.
    Value(Val),
    /// A `ghost` value of this type: no run has it.
    Ghost(Val),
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
    /// The same, given a type with refinements a check is to look for.
    Refined,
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
    /// In the plan of a check: the type its values are known to have.
    have: Option<Val>,
    pub how: Parts,
    /// The fields it was first reached through.
    through: Through,
}

impl MadeType {
    /// How each part of its values is made.
    fn parts(&self) -> Box<dyn Iterator<Item = &Maker> + '_> {
        match &self.how {
            Parts::Todo => Box::new(std::iter::empty()),
            Parts::Ctors(cs) => Box::new(cs.iter().flat_map(|(_, fields)| fields)),
            Parts::Is(m) => Box::new(std::iter::once(m)),
        }
    }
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

/// How values of a type are made, or checked.
pub(super) struct Maker {
    /// The type without its refinements.
    pub ty: Val,
    /// Its refinements, from the outermost in: their aliases, and the
    /// arguments. Of a check, those left to check.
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
    /// Nothing more to check.
    Holds,
    /// There is something to check, and no run can: why, and through which
    /// fields.
    Cant(Unmade, Through),
}

pub(super) enum Arm {
    /// A constructor, and how many fields it binds.
    Con(ConId, usize),
    Lit(Lit),
    Default,
}

impl Arm {
    /// How many values its body is under.
    pub fn binds(&self) -> usize {
        if let Arm::Con(_, n) = self { *n } else { 0 }
    }
}

pub(super) enum Arg {
    Value(Val),
    /// A value that mentions one no run has.
    Ghost(Val),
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
            How::Int(_) | How::String | How::Seq(..) | How::Unmade | How::Holds | How::Cant(..) => {}
        }
    }

    /// Whether its values may have more parts than its smallest.
    pub fn varies(&self, facts: &[Facts]) -> bool {
        match &self.how {
            How::Int(_) | How::Unmade | How::Holds | How::Cant(..) => false,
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
                How::Int(_) | How::String | How::Unmade | How::Holds | How::Cant(..) => false,
                How::Seq(_, ty, m) => value(ty) || m.mentions_in(e, levels.clone(), depth),
                How::Made(_, args) | How::Given(_, args) => {
                    matches!(&self.how, How::Given(l, _) if levels.contains(l))
                        || args.iter().any(|a| match a {
                            Arg::Value(v) | Arg::Ghost(v) | Arg::Type(v) => value(v),
                            Arg::Maker(over, m) => m.mentions_in(e, levels.clone(), depth + over.len()),
                        })
                }
                How::Match(on, arms) => {
                    value(on) || arms.iter().any(|(a, m)| m.mentions_in(e, levels.clone(), depth + a.binds()))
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
    /// Of checks: which of `made` have something to check.
    checks: Vec<bool>,
    /// Of checks: the scope's checks each of `made` may use, by level.
    used: HashSet<(usize, usize)>,
}

/// What a check runs, of what it is planned from.
enum Runs<'a> {
    /// The check at this level of its scope.
    Given(usize),
    Made(usize),
    Cant(&'a Unmade, &'a Through),
}

impl Plan {
    /// How an input of type `v` is made, over `scope`, and with it every
    /// type it holds. `range`: constant bounds known of it beyond its type's
    /// (a test's preconditions').
    pub fn input(&mut self, e: &Elab, v: &Val, scope: &[Slot], range: Option<crate::range::Range>) -> Maker {
        let remade = e.remade(v);
        let start = self.made.len();
        let mut p = Planner { e, plan: self, remade, check: false };
        let m = p.maker(v, None, scope, range, &Vec::new());
        p.finish(start);
        self.find_facts(e, start);
        m
    }

    /// How a value known to be of type `have` is checked to be of type `v`,
    /// over `scope`, and with it every type it holds. A plan is of checks or
    /// of inputs, not both.
    pub fn check(&mut self, e: &Elab, v: &Val, have: &Val, scope: &[Slot]) -> Maker {
        let remade = e.remade(v);
        let start = self.made.len();
        let mut p = Planner { e, plan: self, remade, check: true };
        let m = p.maker(v, Some(have), scope, None, &Vec::new());
        p.finish(start);
        self.find_checks(start);
        m
    }

    /// Whether check `m` has anything to check.
    pub fn checks(&self, m: &Maker) -> bool {
        !m.links.is_empty()
            || match &m.how {
                How::Seq(_, _, m) => self.checks(m),
                How::Made(i, _) => self.made_checks(*i),
                How::Given(..) => true,
                How::Match(_, arms) => arms.iter().any(|(_, m)| self.checks(m)),
                How::Int(_) | How::String | How::Unmade | How::Holds | How::Cant(..) => false,
            }
    }

    /// Whether the check of `made[i]` has.
    pub fn made_checks(&self, i: usize) -> bool {
        self.checks[i]
    }

    /// Whether the check `made[i]` is given at `level` is used.
    pub fn uses(&self, i: usize, level: usize) -> bool {
        self.used.contains(&(i, level))
    }

    /// Why check `m` can't be run on some value, and through which fields:
    /// the first found. A check that is given but never used doesn't count.
    pub fn cant(&self, m: &Maker) -> Option<(Unmade, Through)> {
        let mut found = None;
        let mut seen = HashSet::new();
        let mut todo = std::collections::VecDeque::new();
        let mut look = |m: &Maker, todo: &mut std::collections::VecDeque<usize>| {
            self.runs(m, &mut |r| match r {
                Runs::Cant(why, through) => {
                    found.get_or_insert_with(|| (why.clone(), through.clone()));
                }
                Runs::Made(i) => {
                    if seen.insert(i) {
                        todo.push_back(i);
                    }
                }
                Runs::Given(_) => {}
            });
        };
        look(m, &mut todo);
        while let Some(i) = todo.pop_front() {
            self.made[i].parts().for_each(|m| look(m, &mut todo));
        }
        found
    }

    /// What running check `m` runs, but for what the checks of `made` do.
    fn runs<'a>(&'a self, m: &'a Maker, f: &mut dyn FnMut(Runs<'a>)) {
        match &m.how {
            How::Seq(_, _, m) => self.runs(m, f),
            How::Made(i, args) => {
                f(Runs::Made(*i));
                for (k, a) in args.iter().enumerate().filter(|(k, _)| self.uses(*i, *k)) {
                    match a {
                        Arg::Maker(_, m) => self.runs(m, f),
                        // One this check was given, given on.
                        Arg::Value(Val::Neutral(Head::Var(l), _)) if matches!(self.made[*i].scope[k], Slot::Maker) => f(Runs::Given(*l)),
                        _ => {}
                    }
                }
            }
            How::Given(l, args) => {
                f(Runs::Given(*l));
                for a in args {
                    if let Arg::Maker(_, m) = a {
                        self.runs(m, f);
                    }
                }
            }
            How::Match(_, arms) => arms.iter().for_each(|(_, m)| self.runs(m, f)),
            How::Cant(why, through) => f(Runs::Cant(why, through)),
            How::Int(_) | How::String | How::Unmade | How::Holds => {}
        }
    }

    /// What of `made` from `start` on is used, and has something to check:
    /// each only becomes so, so repeating ends.
    fn find_checks(&mut self, start: usize) {
        self.checks.resize(self.made.len(), false);
        loop {
            let before = self.used.len();
            for i in start..self.made.len() {
                let n = self.made[i].scope.len();
                let mut given = Vec::new();
                self.made[i].parts().for_each(|m| {
                    self.runs(m, &mut |r| {
                        if let Runs::Given(l) = r {
                            given.push(l);
                        }
                    })
                });
                // A deeper level is a parameter of a type constructor's
                // check, not of this one.
                self.used.extend(given.into_iter().filter(|l| *l < n).map(|l| (i, l)));
            }
            if self.used.len() == before {
                break;
            }
        }
        loop {
            let found: Vec<usize> = (start..self.made.len()).filter(|i| !self.checks[*i] && self.made[*i].parts().any(|m| self.checks(m))).collect();
            if found.is_empty() {
                break;
            }
            found.into_iter().for_each(|i| self.checks[i] = true);
        }
    }

    /// How many parts the smallest value of `m`, over a scope of `depth`,
    /// has, as is known where the first `at` of that are.
    pub fn least(&self, e: &Elab, m: &Maker, depth: usize, at: usize) -> Option<Fewest> {
        // Known only once values made later are.
        let later = |l: Fewest| if matches!(l, Fewest::Given(_)) && m.mentions(e, at, depth) { Fewest::AtLeast(l.parts()) } else { l };
        match &m.how {
            How::Int(_) | How::String | How::Seq(..) | How::Unmade | How::Holds | How::Cant(..) => Some(Fewest::Is(0)),
            How::Given(..) => Some(later(Fewest::Given(0))),
            How::Made(i, _) => self.facts[*i].least.map(later),
            // Which arm it is isn't known: the largest, if each is known.
            How::Match(_, arms) => {
                let of = |(a, m): &(Arm, Maker)| self.least(e, m, depth + a.binds(), at);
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

/// What a maker's parameter is given.
#[derive(Clone, Copy)]
enum Given {
    Value,
    Ghost,
    /// A type: whether it has refinements to check, and whether its maker is
    /// given with it.
    Type { refined: bool, maker: bool },
}

struct Planner<'a> {
    e: &'a Elab,
    plan: &'a mut Plan,
    remade: Remade,
    /// Whether what is planned is a check.
    check: bool,
}

impl Planner<'_> {
    /// Looking at a type's constructors adds the types their fields hold, in
    /// the order they are reached.
    fn finish(&mut self, start: usize) {
        let mut i = start;
        while i < self.plan.made.len() {
            let parts = self.parts(i);
            self.plan.made[i].how = parts;
            i += 1;
        }
    }

    fn eval(&self, env: &[Val], t: &Tm) -> Val {
        without_delta(&self.e.g, || eval(&self.e.g, &crate::core::Env::from(env.to_vec()), t))
    }

    fn quote(&self, depth: usize, v: &Val) -> Tm {
        without_delta(&self.e.g, || quote(&self.e.g, depth, v))
    }

    fn unmade(&mut self, why: Unmade, through: &Through) -> How {
        if self.check {
            return How::Cant(why, through.clone());
        }
        self.plan.unmade.get_or_insert_with(|| (why, through.clone()));
        How::Unmade
    }

    /// Whether a value known to be of type `have` is of type `v`, over
    /// `scope`: whether they are one type, and it mentions no parameter given
    /// a type with refinements to check.
    fn holds(&self, v: &Val, have: Option<&Val>, scope: &[Slot]) -> bool {
        let Some(have) = have.filter(|_| self.check) else { return false };
        let want = self.written(v, scope.len());
        !self.refined(&want, scope) && format!("{want:?}") == format!("{:?}", self.written(have, scope.len()))
    }

    /// Whether `t`, over `scope`, mentions a parameter given a type with
    /// refinements to check, or a class's dictionary at one, which says what
    /// the class's types are.
    fn refined(&self, t: &Tm, scope: &[Slot]) -> bool {
        let mut free = BTreeSet::new();
        crate::core::free_vars(t, 0, &mut free);
        free.into_iter().filter_map(|i| scope.len().checked_sub(i + 1)).any(|l| match &scope[l] {
            Slot::Type(_, from) => matches!(from, Origin::Refined),
            Slot::Value(ty) => {
                let class = matches!(force(&self.e.g, ty.clone()), Val::TyCon(t, _) if self.e.class_defs.contains_key(&t));
                class && self.refined(&self.quote(l, ty), &scope[..l])
            }
            Slot::Ghost(_) | Slot::Maker => false,
        })
    }

    /// Type `v` written one way: `Elab::plain`, in function types too.
    fn written(&self, v: &Val, depth: usize) -> Tm {
        let g = &self.e.g;
        match self.e.plain(v) {
            Val::TyCon(t, args) => Tm::TyConApp(t, args.iter().map(|a| self.written(a, depth)).collect()),
            Val::Pi(_, m, i, dom, c, once) => {
                let cod = without_delta(g, || apply_closure(g, &c, Val::var(depth)));
                Tm::Pi(Rc::from("_"), m, i, Rc::new(self.written(&dom, depth)), Rc::new(self.written(&cod, depth + 1)), once)
            }
            v => self.quote(depth, &v),
        }
    }

    /// Whether `t`, over `scope` and `under` more binders, mentions a value
    /// no run has.
    fn ghostly(&self, t: &Tm, under: usize, scope: &[Slot]) -> bool {
        let mut free = BTreeSet::new();
        crate::core::free_vars(t, under, &mut free);
        free.into_iter().any(|i| scope.len().checked_sub(i + 1).is_some_and(|l| matches!(scope[l], Slot::Ghost(_))))
    }

    /// How values of type `v` are made, over `scope`; or, of values known to
    /// be of type `have`, checked.
    fn maker(&mut self, v: &Val, have: Option<&Val>, scope: &[Slot], range: Option<crate::range::Range>, through: &Through) -> Maker {
        let e = self.e;
        if self.holds(v, have, scope) {
            return Maker { ty: v.clone(), links: Vec::new(), how: How::Holds };
        }
        let mut computed = e.computed(v);
        let had = have.map(|h| e.computed(h));
        // The refinements it is known to meet: those the type of a field is
        // declared with, which come before those its parameters bring.
        if let Some(had) = &had {
            let known = computed.links.iter().zip(&had.links).take_while(|((a, _), (b, _))| a == b).count();
            computed.links.drain(..known);
        }
        for (d, args) in &computed.links {
            for p in e.alias_preds.get(d).into_iter().flatten() {
                let how = if !Elab::forall_free(&p.tm) {
                    self.unmade(Unmade::Forall(*d), through)
                } else if self.check && self.ghostly(&self.pred(args, &p.tm, scope.len()), 1, scope) {
                    self.unmade(Unmade::Ghost, through)
                } else {
                    continue;
                };
                if self.check {
                    return Maker { ty: computed.ty, links: Vec::new(), how };
                }
            }
        }
        let (had, had_call) = had.map_or((None, None), |h| (Some(h.ty), h.call));
        if self.holds(&computed.ty, had.as_ref(), scope) {
            return Maker { ty: computed.ty, links: computed.links, how: How::Holds };
        }
        // The arguments of the type it is known to have, where that is the
        // same type constructor's.
        let had_args = |t: TyId| match &had {
            Some(Val::TyCon(u, args)) if *u == t => Some(&args[..]),
            _ => None,
        };
        let wk = &e.g.well_known;
        let how = match &computed.ty {
            Val::TyCon(t, _) if self.check && (Some(*t) == wk.int || Some(*t) == wk.string) => How::Holds,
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
                let elem = self.maker(&args[0], had_args(*t).map(|a| &a[0]), scope, None, through);
                How::Seq(Some(*t) == wk.array, args[0].clone(), Box::new(elem))
            }
            Val::TyCon(t, _) if e.g.tys[t.0 as usize].is_abstract => self.unmade(Unmade::Abstract(*t), through),
            Val::TyCon(t, args) => self.made(Node::Ty(*t), args, had_args(*t), scope, through),
            Val::Pi(..) => self.unmade(Unmade::Function, through),
            Val::Univ(_) => self.unmade(Unmade::Type, through),
            // Already reported.
            Val::Error => How::Unmade,
            Val::Neutral(h, sp) => match (computed.call, sp.iter().position(|e| matches!(e, Elim::Case(..)))) {
                (Some((d, args)), _) => self.made(Node::Fn(d), &args, had_call.as_ref().filter(|(c, _)| *c == d).map(|(_, a)| &a[..]), scope, through),
                (None, Some(k)) => {
                    let on = Val::Neutral(h.clone(), Rc::new(sp[..k].to_vec()));
                    let had = match &had {
                        Some(Val::Neutral(_, sp)) => sp.iter().position(|e| matches!(e, Elim::Case(..))).map(|k| (&sp[k], &sp[k + 1..])),
                        _ => None,
                    };
                    self.arms(on, (&sp[k], &sp[k + 1..]), had, scope, through)
                }
                (None, None) => match h {
                    Head::Var(l) => match (&scope[*l], scope.get(l + 1)) {
                        (Slot::Type(kind, _), Some(Slot::Maker)) => {
                            // A type constructor at all of its arguments.
                            let mut kind = kind.clone();
                            let mut args = Vec::new();
                            let had = match &had {
                                Some(Val::Neutral(Head::Var(m), sp)) if m == l => Some(sp),
                                _ => None,
                            };
                            for (k, a) in sp.iter().enumerate() {
                                let (Elim::App(a, _), Val::Pi(_, _, _, dom, c, _)) = (a, force(&e.g, kind)) else { return Maker { how: self.unmade(Unmade::Stuck, through), ty: computed.ty, links: computed.links } };
                                let had = had.and_then(|sp| sp.get(k)).and_then(|e| if let Elim::App(a, _) = e { Some(a) } else { None });
                                self.given(a, had, &dom, true, scope, through, &mut args);
                                kind = apply_closure(&e.g, &c, a.clone());
                            }
                            How::Given(l + 1, args)
                        }
                        (Slot::Type(_, Origin::Test(l)), _) => self.unmade(Unmade::Param(*l), through),
                        (Slot::Type(_, Origin::Param | Origin::Refined), _) => self.unmade(Unmade::Stuck, through),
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
    fn arms(&mut self, on: Val, (case, rest): (&Elim, &[Elim]), had: Option<(&Elim, &[Elim])>, scope: &[Slot], through: &Through) -> How {
        let Elim::Case(c, env) = case else { return How::Unmade };
        if self.check && self.ghostly(&self.quote(scope.len(), &on), 0, scope) {
            return self.unmade(Unmade::Ghost, through);
        }
        let g = &self.e.g;
        let gives = |rest: &[Elim], env: &crate::core::Env, body: &Tm| rest.iter().fold(eval(g, env, body), |v, e| crate::core::elim(g, v, e.clone()));
        // The same `match`, in the type its values are known to have.
        let had = had.and_then(|(case, rest)| match case {
            Elim::Case(d, env) if d.branches.iter().map(|b| b.0).eq(c.branches.iter().map(|b| b.0)) && d.lits.len() == c.lits.len() => Some((d, env, rest)),
            _ => None,
        });
        let ty_args = match self.value_ty(scope, &on).map(|t| force(g, t)) {
            Some(Val::TyCon(_, args)) => Some(args),
            _ => None,
        };
        let mut arms = Vec::new();
        for (k, (con, n, body)) in c.branches.iter().enumerate() {
            let mut inner = scope.to_vec();
            let mut env = env.clone();
            let mut had = had.map(|(d, env, rest)| (&d.branches[k].2, env.clone(), rest));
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
                if let Some((_, env, _)) = &mut had {
                    env.push(x.clone());
                }
                env.push(x);
                let ghost = g.cons[con.0 as usize].fields[k].1 == Mult::Zero;
                let slot = self.field_slot(inner.len(), ty, ghost);
                inner.push(slot);
            }
            let ty = gives(rest, &env, body);
            let had = had.map(|(body, env, rest)| gives(rest, &env, body));
            arms.push((Arm::Con(*con, *n), self.maker(&ty, had.as_ref(), &inner, None, through)));
        }
        for (k, (l, body)) in c.lits.iter().enumerate() {
            let had = had.map(|(d, env, rest)| gives(rest, env, &d.lits[k].1));
            arms.push((Arm::Lit(l.clone()), self.maker(&gives(rest, env, body), had.as_ref(), scope, None, through)));
        }
        if let Some(body) = &c.default {
            let had = had.and_then(|(d, env, rest)| d.default.as_ref().map(|b| gives(rest, env, b)));
            arms.push((Arm::Default, self.maker(&gives(rest, env, body), had.as_ref(), scope, None, through)));
        }
        How::Match(on, arms)
    }

    /// What a field of type `ty` is to what comes after it.
    fn field_slot(&self, depth: usize, ty: Val, ghost: bool) -> Slot {
        match (self.is_kind(depth, &ty), ghost) {
            (true, _) => Slot::Type(ty, Origin::Held),
            (_, true) => Slot::Ghost(ty),
            _ => Slot::Value(ty),
        }
    }

    /// What a parameter of type `ty` is to a maker, given `arg`.
    fn slots(&self, ty: Val, arg: Given, out: &mut Vec<Slot>) {
        match arg {
            Given::Value => out.push(Slot::Value(ty)),
            Given::Ghost => out.push(Slot::Ghost(ty)),
            Given::Type { refined, maker } => {
                out.push(Slot::Type(ty, if refined { Origin::Refined } else { Origin::Param }));
                if maker {
                    out.push(Slot::Maker);
                }
            }
        }
    }

    /// `a`, of type `ty`, as it is given to a maker, and as what (for
    /// `slots`). `held`: whether values of it, a type, are held.
    #[allow(clippy::too_many_arguments)]
    fn given(&mut self, a: &Val, had: Option<&Val>, ty: &Val, held: bool, scope: &[Slot], through: &Through, out: &mut Vec<Arg>) -> Given {
        if !self.is_kind(scope.len(), ty) {
            if self.ghostly(&self.quote(scope.len(), a), 0, scope) {
                out.push(Arg::Ghost(a.clone()));
                return Given::Ghost;
            }
            out.push(Arg::Value(a.clone()));
            return Given::Value;
        }
        out.push(Arg::Type(a.clone()));
        // A type is given its check only where there is something to check; a
        // type constructor always, as there may be in what it is applied to.
        let refined = self.check && !self.holds(a, had, scope);
        let maker = if self.check { refined || matches!(force(&self.e.g, ty.clone()), Val::Pi(..)) } else { held };
        if !maker {
            return Given::Type { refined, maker };
        }
        // A type constructor's: over its own arguments, the type it gives.
        let g = &self.e.g;
        let mut inner = scope.to_vec();
        let (mut a, mut had, mut kind) = (a.clone(), had.cloned(), force(g, ty.clone()));
        while let Val::Pi(_, _, icit, dom, c, _) = kind {
            let x = Val::var(inner.len());
            let arg = if self.is_kind(inner.len(), &dom) { Given::Type { refined: self.check, maker: true } } else { Given::Value };
            self.slots((*dom).clone(), arg, &mut inner);
            a = crate::core::app(g, force(g, a), x.clone(), icit);
            had = had.map(|h| crate::core::app(g, force(g, h), x.clone(), icit));
            kind = force(g, apply_closure(g, &c, x));
        }
        let m = self.maker(&a, had.as_ref(), &inner, None, through);
        out.push(Arg::Maker(inner.split_off(scope.len()), m));
        Given::Type { refined, maker }
    }

    /// Predicate `p` of a refinement at `args`, of the value at level
    /// `depth`, the innermost.
    fn pred(&self, args: &[Val], p: &Tm, depth: usize) -> Tm {
        let mut env = args.to_vec();
        env.push(Val::var(depth));
        self.quote(depth + 1, &self.eval(&env, p))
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
                Slot::Value(ty) | Slot::Ghost(ty) => ty.clone(),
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
    fn made(&mut self, node: Node, args: &[Val], had: Option<&[Val]>, scope: &[Slot], through: &Through) -> How {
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
        let write = |args: &[Val]| -> Vec<Tm> { args.iter().zip(&given).map(|(a, g)| if *g { Tm::Error } else { self.quote(depth, &e.plain(a)) }).collect() };
        let written = write(args);
        let had_written = had.map(write);
        let mut over: BTreeSet<usize> = BTreeSet::new();
        let mut todo = written.clone();
        todo.extend(had_written.iter().flatten().cloned());
        while let Some(t) = todo.pop() {
            let mut free = BTreeSet::new();
            crate::core::free_vars(&t, 0, &mut free);
            for l in free.into_iter().map(|i| depth - 1 - i) {
                if over.insert(l) {
                    if let Slot::Value(ty) | Slot::Ghost(ty) | Slot::Type(ty, _) = &scope[l] {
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
                Slot::Ghost(ty) => (Slot::Ghost(alone(&self.quote(depth, ty), k)), Arg::Ghost(Val::var(*l))),
                Slot::Type(ty, from) => (Slot::Type(alone(&self.quote(depth, ty), k), *from), Arg::Type(Val::var(*l))),
                Slot::Maker => (Slot::Maker, Arg::Value(Val::var(*l))),
            };
            inner.push(slot);
            gives.push(arg);
        }
        let mut own: Vec<Val> = Vec::new();
        let mut had_own: Option<Vec<Val>> = had.map(|_| Vec::new());
        for (k, (_, ty)) in params.iter().enumerate() {
            if !given[k] {
                own.push(alone(&written[k], over.len()));
                if let (Some(own), Some(written)) = (&mut had_own, &had_written) {
                    own.push(alone(&written[k], over.len()));
                }
                continue;
            }
            let ty = self.eval(&own, ty);
            own.push(Val::var(inner.len()));
            if let Some(own) = &mut had_own {
                own.push(Val::var(inner.len()));
            }
            let holds = self.remade.holds(node, k);
            // Its kind, over `scope`: of the arguments themselves.
            let kind = self.eval(&args[..k], &params[k].1);
            let arg = self.given(&args[k], had.map(|h| &h[k]), &kind, holds, scope, through, &mut gives);
            self.slots(ty, arg, &mut inner);
        }
        let at = |own: Vec<Val>| match node {
            Node::Ty(t) => Val::TyCon(t, own.into()),
            Node::Fn(d) => e.type_fn_call(d, &own),
            Node::Applied => Val::Error,
        };
        let ty = at(own);
        let have = had_own.map(at);
        let shown = |k: usize, s: &Slot| match s {
            Slot::Value(t) => format!("{:?}", self.quote(k, t)),
            Slot::Ghost(t) => format!("ghost {:?}", self.quote(k, t)),
            Slot::Type(t, Origin::Refined) => format!("refined {:?}", self.quote(k, t)),
            Slot::Type(t, _) => format!("type {:?}", self.quote(k, t)),
            Slot::Maker => "maker".to_string(),
        };
        let types = [Some(&ty), have.as_ref()].map(|t| t.map(|t| self.quote(inner.len(), t)));
        let key = format!("{:?} {types:?}", inner.iter().enumerate().map(|(k, s)| shown(k, s)).collect::<Vec<_>>());
        let next = self.plan.made.len();
        let i = *self.plan.index.entry(key).or_insert(next);
        if i == next {
            self.plan.made.push(MadeType { node, scope: inner, ty, have, how: Parts::Todo, through: through.clone() });
        }
        How::Made(i, gives)
    }

    /// How the values of `made`'s type `i` are made.
    fn parts(&mut self, i: usize) -> Parts {
        let e = self.e;
        let m = &self.plan.made[i];
        let (scope, through, had) = (m.scope.clone(), m.through.clone(), m.have.clone());
        let t = match (m.node, m.ty.clone()) {
            (Node::Fn(_), ty) => {
                let gives = crate::core::unfold_head(&e.g, &ty).unwrap_or(Val::Error);
                let had = had.and_then(|h| crate::core::unfold_head(&e.g, &h));
                return Parts::Is(self.maker(&gives, had.as_ref(), &scope, None, &through));
            }
            (Node::Ty(t), Val::TyCon(_, args)) => (t, args),
            _ => return Parts::Ctors(Vec::new()),
        };
        let (t, args) = t;
        let mut out = Vec::new();
        for c in e.g.tys[t.0 as usize].ctors.clone() {
            if !self.check && e.con_teqs.get(&c).is_some_and(|q| !q.is_empty()) {
                self.unmade(Unmade::Equation(c), &through);
                continue;
            }
            // The fields' types, over the arguments and the fields before.
            let mut scope = scope.clone();
            let mut env = args.to_vec();
            let mut had_env = match &had {
                Some(Val::TyCon(_, args)) => Some(args.to_vec()),
                _ => None,
            };
            let mut makers = Vec::new();
            for (k, f) in e.g.cons[c.0 as usize].fields.iter().enumerate() {
                let ty = self.eval(&env, &f.3);
                let had = had_env.as_ref().map(|env| self.eval(env, &f.3));
                let x = Val::var(scope.len());
                env.push(x.clone());
                if let Some(env) = &mut had_env {
                    env.push(x);
                }
                let mut through = through.clone();
                through.push((c, k));
                let ghost = f.1 == Mult::Zero;
                if ghost && self.check {
                    let how = if self.holds(&ty, had.as_ref(), &scope) { How::Holds } else { self.unmade(Unmade::Ghost, &through) };
                    makers.push(Maker { ty: ty.clone(), links: Vec::new(), how });
                    let slot = self.field_slot(scope.len(), ty, true);
                    scope.push(slot);
                    continue;
                }
                if ghost {
                    // A type a constructor holds, or a value only proofs
                    // see: neither is made.
                    let why = if self.is_kind(scope.len(), &ty) { Unmade::Type } else { Unmade::Ghost };
                    self.unmade(why, &through);
                }
                makers.push(self.maker(&ty, had.as_ref(), &scope, None, &through));
                let slot = self.field_slot(scope.len(), ty, false);
                scope.push(slot);
            }
            out.push((c, makers));
        }
        Parts::Ctors(out)
    }
}
