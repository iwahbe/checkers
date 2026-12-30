//! Core terms, values, normalization by evaluation, and unification (§3–§4).
//!
//! Terms use de Bruijn *indices*; values use de Bruijn *levels* and closures
//! (Kovács' elaboration-zoo design). Metavariables stand for implicit
//! arguments and unknown types; they are solved by pattern unification.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap};
use num_bigint::BigInt;
use num_traits::{Euclid, Zero};
use std::rc::Rc;

use crate::source::Span;

pub mod text;
pub use text::{wording, Joined, Text};

/// Where in the source a call or field read came from, for diagnostics
/// after type checking. It never takes part in comparing, hashing, showing
/// (`Debug`) or caching terms: two terms that differ only in positions are
/// the same term, and a cache key never changes when code moves.
#[derive(Clone, Copy, Default)]
pub struct Pos(Span);

impl Pos {
    /// A term the compiler made, with no source of its own.
    pub const NONE: Pos = Pos(Span { start: 0, end: 0 });

    pub fn new(span: Span) -> Pos {
        Pos(span)
    }

    /// The source span, if the term came from the source.
    pub fn span(self) -> Option<Span> {
        (self.0 != Span::default()).then_some(self.0)
    }
}

impl PartialEq for Pos {
    fn eq(&self, _: &Pos) -> bool {
        true
    }
}

impl Eq for Pos {}

impl std::hash::Hash for Pos {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

impl std::fmt::Debug for Pos {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("_")
    }
}

pub type Name = Rc<str>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mult {
    Zero,
    One,
    Many,
}

impl Mult {
    pub fn times(self, o: Mult) -> Mult {
        match (self, o) {
            (Mult::Zero, _) | (_, Mult::Zero) => Mult::Zero,
            (Mult::One, x) | (x, Mult::One) => x,
            _ => Mult::Many,
        }
    }
    pub fn plus(self, o: Mult) -> Mult {
        match (self, o) {
            (Mult::Zero, x) | (x, Mult::Zero) => x,
            _ => Mult::Many,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Icit {
    Expl,
    Impl,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DefId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TyId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ConId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct MetaId(pub u32);

#[derive(Clone, Debug, PartialEq)]
pub enum Lit {
    Num(i128),
    /// An integer outside `i128`'s range, never one inside it (`Lit::int`
    /// keeps that), so equal numbers are equal literals.
    Big(Rc<BigInt>),
    Str(Rc<str>),
    Bytes(Rc<[u8]>),
}

impl Lit {
    /// The literal of integer `n`: `Num` when it fits in `i128`, else `Big`.
    pub fn int(n: BigInt) -> Lit {
        match i128::try_from(&n) {
            Ok(m) => Lit::Num(m),
            Err(_) => Lit::Big(Rc::new(n)),
        }
    }

    /// The integer this literal is, if it is one.
    pub fn as_int(&self) -> Option<BigInt> {
        match self {
            Lit::Num(n) => Some(BigInt::from(*n)),
            Lit::Big(n) => Some((**n).clone()),
            _ => None,
        }
    }

    /// Whether this is an integer `>= 0`.
    pub fn is_nonneg_int(&self) -> bool {
        match self {
            Lit::Num(n) => *n >= 0,
            Lit::Big(n) => n.sign() != num_bigint::Sign::Minus,
            _ => false,
        }
    }
}

/// Built-in operations. Evaluated when their arguments are literals; stuck otherwise.
#[derive(Clone, Debug, PartialEq)]
pub enum Prim {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Concat,
    Len,
    Index,
    /// `par t` — identity to the type checker and prover (#522).
    Par,
    When,
    /// A stdlib function implemented in Rust (`__builtin`), by qualified name.
    Builtin(Rc<str>),
    /// `forall x y : …, p` (#632): its one argument is a Π over the
    /// variables whose body is the `Bool` (premises implying the
    /// conclusion). Only in specifications; never evaluated or compiled.
    Forall(Bound),
    /// What a type equation says of values (SPEC §9.3, `Elab::teq_facts`):
    /// a `forall`, of the same shape, only ever a fact, given to the prover
    /// as it is; never written, evaluated or compiled.
    SameValues,
    /// What a `have` states, and what follows it, which is its value: only
    /// for the check of levels (`elab::levels`), which types the statement at
    /// the levels of the code around it. No term kept has one
    /// (`levels::without_haves`).
    Have,
}

/// Where a `forall`'s variables are bound in the source: the module, and
/// where each name starts, for naming them in diagnostics (§6 rule 8). Like
/// `Pos`, it never takes part in comparing, hashing, showing or caching
/// terms.
#[derive(Clone, Default)]
pub struct Bound(Option<Rc<(Rc<str>, Vec<u32>)>>);

impl Bound {
    pub fn new(module: &str, at: Vec<u32>) -> Bound {
        Bound(Some(Rc::new((module.into(), at))))
    }

    /// Where its `k`th variable is bound, if in `module`'s source.
    pub fn at(&self, module: &str, k: usize) -> Option<u32> {
        self.0.as_ref().filter(|b| &*b.0 == module).and_then(|b| b.1.get(k).copied())
    }
}

impl PartialEq for Bound {
    fn eq(&self, _: &Bound) -> bool {
        true
    }
}

impl std::hash::Hash for Bound {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

impl std::fmt::Debug for Bound {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("_")
    }
}

/// The names a `match`'s arms give the fields they bind, as written in the
/// source: per branch of `CaseTm::branches`, in order, one per field it
/// binds (`_` for a field no pattern names by a variable). Empty where
/// unknown (a test the compiler made). For diagnostics only: like `Bound`,
/// it never takes part in comparing, hashing or caching terms.
#[derive(Clone, Default)]
pub struct ArmNames(pub Rc<[Name]>);

impl ArmNames {
    /// The names of branch `b`'s fields, if known.
    pub fn of(&self, branches: &[(ConId, usize, Tm)], b: usize) -> Option<&[Name]> {
        let at: usize = branches[..b].iter().map(|x| x.1).sum();
        self.0.get(at..at + branches.get(b)?.1)
    }
}

impl PartialEq for ArmNames {
    fn eq(&self, _: &ArmNames) -> bool {
        true
    }
}

impl std::hash::Hash for ArmNames {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

impl std::fmt::Debug for ArmNames {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("_")
    }
}

/// What a function type (`Tm::Pi`) says besides its parameter and result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arrow {
    /// Nothing more. In a kind: nothing of how the type constructor uses
    /// that argument.
    Fn,
    /// `own (a -> b)`, used exactly once: a closure that holds a resource
    /// (§8.4).
    Once,
    /// `+Type -> Type`, a kind: that argument is strictly positive in what
    /// the type constructor gives (§9.8).
    Pos,
    /// `-Type -> Type`, a kind: that argument is only negative.
    Neg,
}

impl Arrow {
    pub fn once(self) -> bool {
        self == Arrow::Once
    }

    /// `Once` if `once`, else a plain function type.
    pub fn of_once(once: bool) -> Arrow {
        if once { Arrow::Once } else { Arrow::Fn }
    }

    /// `Once` if either is, else `self`.
    pub fn or_once(self, other: Arrow) -> Arrow {
        if other.once() { other } else { self }
    }

    /// The mark of a kind's argument, if it has one.
    pub fn is_mark(self) -> bool {
        matches!(self, Arrow::Pos | Arrow::Neg)
    }
}

#[derive(Clone, Debug)]
pub enum Tm {
    Var(usize),
    Def(DefId),
    TyCon(TyId),
    Con(ConId),
    Meta(MetaId),
    Univ(u32),
    /// A function type, or a kind (`Type -> Type`).
    Pi(Name, Mult, Icit, Rc<Tm>, Rc<Tm>, Arrow),
    Lam(Name, Mult, Icit, Rc<Tm>),
    /// The `Mult` is the multiplicity of the function's parameter (for usage checking).
    /// The `Pos` is the source expression the call came from, for
    /// diagnostics after type checking; none for a call the compiler made.
    App(Rc<Tm>, Rc<Tm>, Icit, Mult, Pos),
    Let(Name, Mult, Rc<Tm>, Rc<Tm>, Rc<Tm>),
    Lit(Lit),
    /// Record projection: field `index` (counting fields only, not type parameters).
    /// The `Pos` is the source expression, as `App`'s.
    Field(Rc<Tm>, ConId, usize, Pos),
    TyConApp(TyId, Vec<Tm>),
    /// Saturated constructor: type parameters, then fields.
    ConApp(ConId, Vec<Tm>),
    /// A primitive applied, and where it is written (a guarded one can fail,
    /// §13.3; folding reports where, §8.9).
    PrimApp(Prim, Vec<Tm>, Pos),
    Case(Rc<Tm>, Rc<CaseTm>),
    /// A value known at compile time (§8.9), of any size, as a node of a
    /// graph (`known`): closed, and with no subterms of its own, so walks
    /// over terms take no stack for it.
    Known(crate::known::Value),
    /// Placeholder after an error has been reported; unifies with anything.
    Error,
    /// A value shown in a diagnostic that no source names (a
    /// counterexample's, §7.2): only ever shown, never checked or run.
    Shown(Shown),
}

/// A value a counterexample shows without code for it.
#[derive(Clone, Debug)]
pub enum Shown {
    /// A function the model gives no table for: `<function>` (§11).
    Function,
    /// A value no program builds, or of another package's private type
    /// (§6 rule 9): `…`.
    Elided,
    /// A size, as a program shows one: `<size>` (§5.3).
    Size,
    /// A bag, its values in value order, each as many times as it is
    /// there: `<Bag {1, 3, 3}>` (§11).
    Bag(Rc<[Tm]>),
}

#[derive(Debug)]
pub struct CaseTm {
    /// (constructor, number of field binders, body under those binders)
    pub branches: Vec<(ConId, usize, Tm)>,
    pub lits: Vec<(Lit, Tm)>,
    pub default: Option<Tm>,
    /// For the usage check (§8.4), as `App`'s `Mult`: in the arm of each
    /// constructor, the variables in scope (by level) whose types, refined
    /// there, hold no resource though they may elsewhere. Only a `match` on
    /// a variable refines the types of the variables in scope (#664), so
    /// only its compilation fills this; every other `match` (an `if`, a
    /// `try`, a test the prover reads) frees none. Zonking keeps it; any
    /// other rebuild (quoting, renaming, staging, substitution) empties it,
    /// since its levels wouldn't hold there. The usage check reads it only
    /// in the term the elaborator built.
    pub moot: Vec<(ConId, usize)>,
    /// For the usage check's messages (§8.4): per arm (the branches, then
    /// the literals, then the default), where its code is in the source:
    /// the arms of the `match` (or the branch of the `if`) whose bodies
    /// values reach through it. Empty where unknown. Kept as `moot` is.
    pub arms: Vec<Vec<crate::source::Span>>,
    /// The names the arms give their fields (`ArmNames`): kept by every
    /// rebuild that keeps the branches.
    pub names: ArmNames,
}

impl Tm {
    /// Whether `f` holds of one of this term's immediate subterms. `f` is
    /// given each subterm, in order, with the number of binders this term
    /// puts it under, and is not asked again once it has held.
    pub fn any_sub(&self, mut f: impl FnMut(&Tm, usize) -> bool) -> bool {
        match self {
            Tm::Var(_) | Tm::Def(_) | Tm::TyCon(_) | Tm::Con(_) | Tm::Meta(_) | Tm::Univ(_) | Tm::Lit(_) | Tm::Known(_) | Tm::Error | Tm::Shown(_) => false,
            Tm::Pi(_, _, _, a, b, _) => f(a, 0) || f(b, 1),
            Tm::Lam(_, _, _, b) => f(b, 1),
            Tm::App(a, b, _, _, _) => f(a, 0) || f(b, 0),
            Tm::Let(_, _, a, b, c) => f(a, 0) || f(b, 0) || f(c, 1),
            Tm::TyConApp(_, v) | Tm::ConApp(_, v) | Tm::PrimApp(_, v, _) => v.iter().any(|x| f(x, 0)),
            Tm::Field(a, _, _, _) => f(a, 0),
            Tm::Case(s, c) => {
                f(s, 0)
                    || c.branches.iter().any(|(_, n, b)| f(b, *n))
                    || c.lits.iter().any(|(_, b)| f(b, 0))
                    || c.default.as_ref().is_some_and(|b| f(b, 0))
            }
        }
    }

    /// Whether `f` holds of every immediate subterm (see `any_sub`).
    pub fn all_sub(&self, mut f: impl FnMut(&Tm, usize) -> bool) -> bool {
        !self.any_sub(|x, n| !f(x, n))
    }

    /// `f` on every immediate subterm, in order (see `any_sub`).
    pub fn each_sub(&self, mut f: impl FnMut(&Tm, usize)) {
        self.any_sub(|x, n| {
            f(x, n);
            false
        });
    }

    /// This term with each immediate subterm replaced by `f` of it (see
    /// `any_sub`); a term with no subterms is itself.
    pub fn map_sub(&self, mut f: impl FnMut(&Tm, usize) -> Tm) -> Tm {
        match self {
            Tm::Var(_) | Tm::Def(_) | Tm::TyCon(_) | Tm::Con(_) | Tm::Meta(_) | Tm::Univ(_) | Tm::Lit(_) | Tm::Known(_) | Tm::Error | Tm::Shown(_) => self.clone(),
            Tm::Pi(x, m, i, a, b, o) => Tm::Pi(x.clone(), *m, *i, Rc::new(f(a, 0)), Rc::new(f(b, 1)), *o),
            Tm::Lam(x, m, i, b) => Tm::Lam(x.clone(), *m, *i, Rc::new(f(b, 1))),
            Tm::App(a, b, i, m, s) => Tm::App(Rc::new(f(a, 0)), Rc::new(f(b, 0)), *i, *m, *s),
            Tm::Let(x, m, a, b, c) => Tm::Let(x.clone(), *m, Rc::new(f(a, 0)), Rc::new(f(b, 0)), Rc::new(f(c, 1))),
            Tm::TyConApp(c, v) => Tm::TyConApp(*c, v.iter().map(|x| f(x, 0)).collect()),
            Tm::ConApp(c, v) => Tm::ConApp(*c, v.iter().map(|x| f(x, 0)).collect()),
            Tm::PrimApp(p, v, pos) => Tm::PrimApp(p.clone(), v.iter().map(|x| f(x, 0)).collect(), *pos),
            Tm::Field(x, c, i, s) => Tm::Field(Rc::new(f(x, 0)), *c, *i, *s),
            Tm::Case(s, c) => Tm::Case(
                Rc::new(f(s, 0)),
                Rc::new(CaseTm {
                    branches: c.branches.iter().map(|(k, n, b)| (*k, *n, f(b, *n))).collect(),
                    lits: c.lits.iter().map(|(l, b)| (l.clone(), f(b, 0))).collect(),
                    default: c.default.as_ref().map(|b| f(b, 0)),
                    moot: Vec::new(),
                    arms: Vec::new(),
                    names: c.names.clone(),
                }),
            ),
        }
    }

    /// What an application applies: `f` of `f a b`. A term that is not an
    /// application is its own head.
    pub fn head(&self) -> &Tm {
        let mut h = self;
        while let Tm::App(f, ..) = h {
            h = f;
        }
        h
    }

    /// An application's head and its arguments, in order: `f` and `[a, b]`
    /// of `f a b`.
    pub fn spine(&self) -> (&Tm, Vec<&Rc<Tm>>) {
        let mut h = self;
        let mut args = Vec::new();
        while let Tm::App(f, a, ..) = h {
            args.push(a);
            h = f;
        }
        args.reverse();
        (h, args)
    }

    /// `spine`, with the arguments as terms of their own.
    pub fn spine_cloned(&self) -> (&Tm, Vec<Tm>) {
        let (h, args) = self.spine();
        (h, args.into_iter().map(|a| (**a).clone()).collect())
    }
}

/// The values of the locals a term is evaluated under, outermost first:
/// persistent, so a closure keeps it and a value added makes a new one
/// without a copy.
pub type Env = crate::pvec::PVec<Val>;

#[derive(Clone, Debug)]
pub struct Closure {
    pub env: Env,
    pub body: Rc<Tm>,
}

#[derive(Clone, Debug)]
pub enum Head {
    Var(usize),
    Meta(MetaId),
    /// A definition that is not unfolded (`partial`, builtin, or out of fuel).
    Def(DefId),
    /// A primitive stuck on its arguments, shared like a constructor's: a
    /// value refers to it from every value built on it.
    Prim(Prim, Rc<[Val]>),
}

#[derive(Clone, Debug)]
pub enum Elim {
    App(Val, Icit),
    Field(ConId, usize),
    Case(Rc<CaseTm>, Env),
}

#[derive(Clone, Debug)]
pub enum Val {
    Neutral(Head, Rc<Vec<Elim>>),
    Lam(Name, Mult, Icit, Closure),
    /// A function type, or a kind (`Tm::Pi`).
    Pi(Name, Mult, Icit, Rc<Val>, Closure, Arrow),
    Univ(u32),
    TyCon(TyId, Rc<[Val]>),
    Con(ConId, Rc<[Val]>),
    Lit(Lit),
    /// A constructor known at compile time (§8.9), taken apart one
    /// level when it is looked at (`force_meta`, `known_open`); its other
    /// nodes stay graph nodes. Literals in a graph are `Lit`s at once.
    Known(crate::known::Value),
    Error,
}

impl Val {
    pub fn var(l: usize) -> Val {
        Val::Neutral(Head::Var(l), Rc::new(Vec::new()))
    }
}

// ── global tables ────────────────────────────────────────────────────────────

pub struct DefInfo {
    pub name: Name,
    pub module: Name,
    pub ty: Tm,
    /// None for builtins and declarations whose body is not available.
    pub body: Option<Tm>,
    /// Do not unfold during evaluation (`partial`).
    pub opaque: bool,
    /// Sealed by its module (#537): does not unfold outside it.
    pub sealed: bool,
    /// Unfolds without spending fuel, so a type it computes is computed to
    /// completion (§8.9): it can't recurse (an alias, whose cycles are
    /// errors, #557; a constant; one the compiler makes), or it is a
    /// function returning a type that is proved, its termination too
    /// (`Elab::settle_type_fn`). Any other function may recurse without end
    /// (#711), so it takes fuel, as the type checker's evaluation of a
    /// function not proved does.
    pub free: bool,
    /// Its `decreasing` measure's components (§5.3), over its binders:
    /// for unrolling its recursion on values known when compiling (§8.9).
    pub measure: Option<Vec<Tm>>,
}

#[derive(Clone)]
pub struct TyInfo {
    pub name: Name,
    pub module: Name,
    /// Parameter names, multiplicities and types (types in the context of earlier params).
    pub params: Vec<(Name, Tm)>,
    pub ctors: Vec<ConId>,
    pub is_record: bool,
    /// Abstract to importers (or a built-in type such as `Nat`).
    pub is_abstract: bool,
    /// A resource the runtime implements (`__resource`, §8.4).
    pub is_resource: bool,
    /// Per parameter: occurs only strictly positively in constructor fields
    /// (for an abstract type: marked `+`, #511).
    pub positive: Vec<bool>,
    /// Per parameter: occurs only negatively in constructor fields (for an
    /// abstract type: marked `-`, #511).
    pub negative: Vec<bool>,
    /// Per parameter: a value says which type it is, as a type equation
    /// mentions it, of this type or of one its fields hold it in. Such a
    /// parameter is invariant, wherever it occurs.
    pub fixed: Vec<bool>,
    /// Per parameter: no value holds a value of it (`Rep t`, whose
    /// constructors only say which type `t` is).
    pub phantom: Vec<bool>,
    /// The parameters that values relate, closed over several values: with
    /// `(p, q, moved)`, what is known of parameter `p` says something of
    /// `q` (`a == b`). `moved`: a type `p` holds strictly positively may be
    /// anywhere in `q` (`q == (p -> Int)`).
    pub links: Vec<(usize, usize, bool)>,
    /// How many of `params`, the last ones, are the dictionaries of its
    /// header's class clauses (#385): implicit arguments, found where the
    /// type is written, never shown, and erased.
    pub dicts: usize,
    /// The order in which the type takes its parameters, as positions in
    /// `params` (empty: that order): each dictionary right after the last
    /// parameter its clause mentions, so that `Box a`, for `Box a +v : Ord
    /// a`, is a type constructor of one parameter, its dictionary found
    /// already (§9.8). Its arguments are kept in `params`'s order.
    pub order: Vec<usize>,
    /// A plain product (§14): a record whose fields, none or two or more,
    /// are exactly its distinct type parameters, explicit and kept, with no
    /// invariants or type equations, as `std.core`'s `Pair` is. It is laid
    /// out flat, its last field in place, and adds no facts of its own.
    pub plain: bool,
}

pub struct ConInfo {
    pub name: Name,
    pub ty: TyId,
    /// Position among the type's constructors.
    pub tag: usize,
    /// Fields: name, multiplicity, implicit?, type (in context params ++ earlier fields).
    pub fields: Vec<(Name, Mult, Icit, Tm)>,
}

/// What terms mention (`Globals::mentions`).
#[derive(Default)]
pub struct Mentions {
    /// In order: a walk over them, and what it proves on the way, goes the
    /// same way in every run.
    pub defs: std::collections::BTreeSet<DefId>,
    /// Types, themselves or by a constructor or field.
    pub tys: std::collections::HashSet<TyId>,
    /// Code with a type error (`Tm::Error`).
    pub error: bool,
    /// The solved unknowns looked through already.
    metas: std::collections::HashSet<MetaId>,
}

/// A level above every variable of a value, to quote it for what it
/// mentions (`Globals::mentions`), which ignores variables.
pub const ANY_LEVEL: usize = usize::MAX / 2;

pub enum MetaEntry {
    Unsolved,
    Solved(Val),
    /// Nothing refers to it any more (`Elab::release_metas`): its solution
    /// is dropped, and reading or solving it is a checkers bug.
    Released,
}

/// Unknown `m` used after `Elab::release_metas` found nothing referring
/// to it: something holds it that the elaborator's state doesn't.
#[cold]
fn released(g: &Globals, m: MetaId) -> ! {
    panic!("internal error: unknown ?{} ({}) used after it was released", m.0, g.meta_name(m))
}

/// A constructor's field, by its position.
pub type FieldAt = (ConId, usize);

pub struct Globals {
    pub defs: Vec<DefInfo>,
    pub tys: Vec<TyInfo>,
    pub cons: Vec<ConInfo>,
    pub metas: RefCell<Vec<MetaEntry>>,
    /// The implicit parameters unknowns stand for, for messages (#627).
    pub meta_origins: RefCell<HashMap<MetaId, MetaOrigin>>,
    /// What made the unknowns (`meta_scope`): from each unknown on, until
    /// the next entry, the declaration being elaborated, by qualified name.
    pub meta_scopes: RefCell<Vec<(u32, Rc<str>)>>,
    /// The unknowns that stand for an operator's function where its
    /// operands' type wasn't known (a number's or a class's, §9.8):
    /// filled in with their operands as written, not computed (`zonk_metas`).
    pub op_metas: RefCell<std::collections::HashSet<MetaId>>,
    /// The types with an instance of `Build` (§9.8).
    pub builds: std::collections::HashSet<TyId>,
    /// The sequences whose elements' type is one of their parameters
    /// (`List a`'s `a`), and which (`build_param`).
    pub seq_params: HashMap<TyId, usize>,
    /// Whether an undecided sequence's type became known since the
    /// elaborator last looked (`Elab::decide_sequences`).
    pub seq_decided: Cell<bool>,
    /// Remaining δ-unfoldings before evaluation stops unfolding (guards against
    /// non-terminating definitions whose termination isn't checked yet).
    pub fuel: Cell<u64>,
    pub well_known: WellKnown,
    /// What has errors, or mentions what has (§12), once the program is
    /// elaborated: definitions and types whose code is never compiled.
    pub set_aside: std::collections::HashSet<DefId>,
    pub set_aside_tys: std::collections::HashSet<TyId>,
    /// Comparisons of a class's type at a dictionary not found yet with
    /// another type (#133): neither failed nor guessed, they wait for the
    /// dictionary (level, the two types).
    pub postponed: RefCell<Vec<(usize, Val, Val)>>,
    /// Comparing a class's type at an unknown type with it at another,
    /// `C.Name ?u` with `C.Name s`, takes `?u` as `s`: set only once nothing
    /// else has told `?u` (§9.8, `Elab::default_class_types`).
    pub class_types_by_args: Cell<bool>,
    /// What each instance gives for its class's types and the clauses on
    /// them and on its parameters (its dictionary's first fields), as
    /// functions of the dictionary's parameters, while its dictionary has no
    /// body yet: reading a type, or one through a clause, needs only these.
    /// `None` for one with an error, which its body reports.
    pub inst_types: HashMap<DefId, Vec<Option<Tm>>>,
    /// Unknowns compared with an error: what they are isn't known because
    /// of an error already reported, so what follows from them isn't
    /// reported either.
    pub errored: RefCell<std::collections::HashSet<MetaId>>,
    /// Each type's value parameters that its fields' types are computed
    /// from (#170), once worked out (`value_params_needed`).
    pub value_params: RefCell<HashMap<TyId, std::collections::BTreeSet<usize>>>,
    /// Each function's constant bounds on its binders (implicit ones too),
    /// then on its result, where its signature gives them (`x~U8`,
    /// `0 <= x`), which native code relies on (§14). Empty until the
    /// program is `proved` (`Elab::bounds` until then).
    pub bounds: HashMap<DefId, Vec<Option<crate::range::Range>>>,
    /// Constants' values known at compile time (§8.9), for code generation:
    /// set once the program is proved, as `bounds` is (`Elab::known_value`).
    /// Each is a literal, `()` or a `Tm::Known`, compiled as static data.
    pub known: RefCell<HashMap<DefId, Tm>>,
    /// The builtins never run when compiling (§8.9): those with effects
    /// (§7.1, given a capability, a `Sched`, a file or a process handle, by
    /// their signatures) and `std.hint.blackbox`, whose result is never
    /// known. Neither the type checker, staging nor folding computes a call
    /// of one.
    pub run_time_only: RefCell<std::collections::HashSet<DefId>>,
    /// The definitions private to another package than the program's (§6
    /// rule 9), which no runtime error names: native code reports one in
    /// such a function's code as in the function the program can refer to
    /// that led to it (`native::spec::report`). Set once the program is
    /// checked (`Elab::hide_private`); empty before.
    pub hidden: RefCell<std::collections::HashSet<DefId>>,
    /// Every obligation of the program is proved, and none of its facts is
    /// assumed by an `admit` (§13.3): native code compiled from here relies
    /// on the proofs, with no run-time checks of guarded operations. False
    /// in a closed lemma or staging, which run before proving.
    pub proved: bool,
    /// Whether native code's calls on static data are computed when
    /// compiling (§8.9), and within how much work: set where `proved` is,
    /// since then its calls meet their preconditions.
    pub fold_work: std::cell::Cell<Option<u64>>,
    /// Whether this is a release build: specialization's copies have no
    /// limits then (§8.9 *Code size*).
    pub release: std::cell::Cell<bool>,
    /// The base types of classes' types that have one (#360), by their
    /// field of the dictionary: closed types.
    pub type_bases: HashMap<(ConId, usize), Vec<Tm>>,
    /// The name a refinement alias binds (`n` in `type Big = n~Int, …`):
    /// an anonymous one's (`(n~Int, n > 0)`) is shown as its binder's.
    pub alias_subject: HashMap<DefId, Name>,
    /// An anonymous refinement alias's text (its name, `(n~Int, n > 0)`) as
    /// a diagnostic shows it: each name in it marked.
    pub alias_text: HashMap<DefId, Text>,
    /// Type equations between a class's types (§9.8), as rewrites of a
    /// type read from a dictionary not known: keyed by the type's field,
    /// the rest of the longer side's path to it, and the shorter side's
    /// path, both from the dictionary the equation is the class's of
    /// (`d.$Part#0 ().$Item` is `d.$Item`).
    pub class_type_eqs: HashMap<(ConId, usize), Vec<ClassTypeEq>>,
    /// The longest identity environment `id_env` gave.
    ids: RefCell<Env>,
    /// Known values kept across builds (§8.9): their keys and storage.
    pub known_disk: RefCell<crate::known_cache::KnownCache>,
    /// Whether `force` keeps what it computes across builds (§8.9): the
    /// cache is on, and no kept computation is running (one kept value's
    /// parts aren't kept on their own).
    pub keeping: Cell<bool>,
    /// How many more definitions evaluation may unfold before it stops:
    /// `force_kept`'s first attempt counts its unfoldings with it.
    pub unfolds_left: Cell<u64>,
    /// Whether evaluation unfolds definitions (δ-reduction): off while a
    /// term over runtime values is looked into for what is known of it at
    /// compile time (`without_delta`).
    pub delta: Cell<bool>,
    /// A module whose sealed functions unfold, as they did while it was
    /// checked (`with_module_open`): the prover's, computing a type in one
    /// of its obligations.
    pub open_module: RefCell<Option<Name>>,
    /// Whether every sealed function unfolds (`with_all_open`): for reading
    /// a value back or showing it, by a type its own code computes.
    pub all_open: Cell<bool>,
}

#[derive(Default, Clone)]
pub struct WellKnown {
    pub bool_ty: Option<TyId>,
    pub true_con: Option<ConId>,
    pub false_con: Option<ConId>,
    /// The prelude's `Nat`, a refinement alias of `Int` (#609).
    pub nat: Option<DefId>,
    /// `std.core`'s `Unit`, the record with no fields `()` is (§9.5), and
    /// its constructor.
    pub unit: Option<TyId>,
    pub unit_con: Option<ConId>,
    /// `std.core`'s `Pair`, the type of tuples (§9.5), and its constructor.
    pub pair: Option<TyId>,
    pub pair_con: Option<ConId>,
    pub int: Option<TyId>,
    pub string: Option<TyId>,
    /// `Bytes`, the prelude's alias of `Array U8` (#624).
    pub bytes: Option<DefId>,
    pub array: Option<TyId>,
    /// The prelude's `Size`: a value's size, which only compares (§5.3).
    pub size: Option<TyId>,
    /// The prelude's fixed-width aliases and `Char`, with the layout of an
    /// array of them (`checkers_rt::array::Layout`, #624).
    pub layouts: Vec<(DefId, u8)>,
    pub list: Option<TyId>,
    /// The type of `[]`, `x :: xs` and `[x, y]` whose sequence isn't known
    /// yet (§9.8), `undecided kind elem`: `kind`, an unknown type
    /// constructor, is what makes the type known (`force_meta`), a `List`
    /// where nothing else says. It is one nowhere else, and never is once
    /// a declaration is elaborated.
    pub undecided: Option<TyId>,
    pub nil: Option<ConId>,
    pub cons: Option<ConId>,
    pub option: Option<TyId>,
    pub some: Option<ConId>,
    pub none: Option<ConId>,
    pub result: Option<TyId>,
    pub ok: Option<ConId>,
    pub err: Option<ConId>,
    pub future: Option<TyId>,
    pub cown: Option<TyId>,
    pub sched: Option<TyId>,
    /// `std.io`'s `Io`, an action (§8): a builtin returning one takes the
    /// world too, in native code.
    pub io: Option<TyId>,
    /// `own (Io a)`, an action that holds a resource, run exactly once:
    /// the same type as `Io a` but for that (`std.io`'s `IoOnce`).
    pub io_once: Option<TyId>,
    /// `std.string`'s `debug`, the derived `Debug` (#126).
    pub debug: Option<DefId>,
    /// `std.core`'s `not` and `std.seq`'s `len`: what a message writes for
    /// a fact `c == False` and for the length of a sequence.
    pub not: Option<DefId>,
    pub len: Option<DefId>,
    /// Hand-written `instance Debug T`: the type and the instance's
    /// `debug`, which the runtime calls for `T`'s constructors (#126).
    pub debug_insts: Vec<(TyId, DefId)>,
    /// The type parameters (by position) of each function that shows
    /// values of them, itself or through functions it calls: they are
    /// passed their type's descriptor, not only its layout (#170).
    pub desc_params: HashMap<DefId, std::collections::BTreeSet<usize>>,
    /// Classes' functions, each reading a field of its dictionary, and the
    /// functions building instances' dictionaries (#615): a class's
    /// function at a known instance's dictionary is compiled as a direct
    /// call of that instance's function (§14).
    pub class_fns: std::collections::HashSet<DefId>,
    pub dict_fns: std::collections::HashSet<DefId>,
}

pub const DEFAULT_FUEL: u64 = 200_000;

impl Globals {
    /// Whether `a` and `b` are `Io` and `own (Io a)`, either way round.
    pub fn same_action(&self, a: TyId, b: TyId) -> bool {
        let (io, once) = (self.well_known.io, self.well_known.io_once);
        io.is_some() && once.is_some() && (Some(a) == io && Some(b) == once || Some(a) == once && Some(b) == io)
    }

    /// The definitions builtin `d`'s code in the runtime calls, besides
    /// the functions passed to it: the printer, `std.string`'s `debug`,
    /// calls each type's own `Debug` instance (§9.11). Running `d` runs
    /// them, so what `d` reaches, they reach too.
    pub fn runtime_callees(&self, d: DefId) -> Vec<DefId> {
        if self.is_printer(d) {
            self.well_known.debug_insts.iter().map(|(_, f)| *f).collect()
        } else {
            Vec::new()
        }
    }

    /// The hand-written `Debug` instances the printer calls (§9.11): not one
    /// set aside (§12), whose code isn't compiled.
    pub fn shown_by(&self) -> impl Iterator<Item = &(TyId, DefId)> {
        self.well_known.debug_insts.iter().filter(|(_, f)| !self.set_aside.contains(f))
    }

    /// Add to `out` what `t` mentions, through the unknowns in it that are
    /// solved: a dictionary found for a call is one.
    pub fn mentions(&self, t: &Tm, out: &mut Mentions) {
        let con = |c: &ConId, out: &mut Mentions| {
            out.tys.insert(self.cons[c.0 as usize].ty);
        };
        match t {
            Tm::Error => out.error = true,
            Tm::Def(d) => {
                out.defs.insert(*d);
            }
            Tm::TyCon(ty) => {
                out.tys.insert(*ty);
            }
            Tm::Con(c) => con(c, out),
            Tm::Meta(m) => {
                if out.metas.insert(*m) {
                    if let Some(v) = self.meta(*m) {
                        self.mentions(&quote(self, ANY_LEVEL, &v), out);
                    }
                }
            }
            Tm::Known(k) => {
                k.any_con(|c| {
                    con(&c, out);
                    false
                });
            }
            Tm::Case(s, c) => {
                self.mentions(s, out);
                for (k, _, b) in &c.branches {
                    con(k, out);
                    self.arm_mentions(b, out);
                }
                c.lits.iter().map(|(_, b)| b).chain(&c.default).for_each(|b| self.arm_mentions(b, out));
            }
            _ => {
                match t {
                    Tm::Field(_, c, ..) | Tm::ConApp(c, _) => con(c, out),
                    Tm::TyConApp(ty, _) => {
                        out.tys.insert(*ty);
                    }
                    _ => {}
                }
                t.each_sub(|x, _| self.mentions(x, out));
            }
        }
    }

    /// What a `match`'s branch mentions. One that is only `Error` is a case
    /// the `match` leaves out (#633 e), not a type error: those are
    /// reported where they are.
    fn arm_mentions(&self, b: &Tm, out: &mut Mentions) {
        if !matches!(b, Tm::Error) {
            self.mentions(b, out);
        }
    }

    /// Whether `t` can be computed when compiling (§8.9): no definition it
    /// reaches, through definitions' bodies and the runtime's callees, is
    /// a `partial` function (which may not end) or a builtin that runs only
    /// when the program does (`run_time_only`), and nothing it reaches
    /// waits on a cown. `fine` holds definitions already found to reach
    /// none of these; on success, every definition reached joins it.
    pub fn computable(&self, t: &Tm, fine: &mut std::collections::HashSet<DefId>) -> bool {
        fn waits(t: &Tm) -> bool {
            matches!(t, Tm::PrimApp(Prim::When, _, _)) || t.any_sub(|x, _| waits(x))
        }
        if waits(t) {
            return false;
        }
        let mut todo = Vec::new();
        defs_in(t, &mut todo);
        let mut seen = std::collections::HashSet::new();
        while let Some(d) = todo.pop() {
            if fine.contains(&d) || !seen.insert(d) {
                continue;
            }
            let Some(info) = self.defs.get(d.0 as usize) else { return false };
            if info.opaque && info.body.is_some() || self.run_time_only.borrow().contains(&d) {
                return false;
            }
            if let Some(b) = &info.body {
                if waits(b) {
                    return false;
                }
                defs_in(b, &mut todo);
            }
            todo.extend(self.runtime_callees(d));
        }
        fine.extend(seen);
        true
    }

    /// Whether builtin `d`'s code in the runtime reads the program's types:
    /// the printer, `std.string`'s `debug`, shows a value by the type its
    /// descriptor names, by the type's number in the program (§9.11). Running
    /// `d` reads every type, each by its number.
    pub fn reads_types(&self, d: DefId) -> bool {
        self.is_printer(d)
    }

    /// Whether `d` is the runtime's printer, `std.string`'s `debug`.
    pub fn is_printer(&self, d: DefId) -> bool {
        match self.well_known.debug {
            Some(p) => p == d,
            // Before it is looked up (`resolve_descs`): by its name.
            None => self.defs.get(d.0 as usize).is_some_and(|i| &*i.module == "std.string" && &*i.name == "debug" && i.body.is_none()),
        }
    }

    /// Whether `d` is the prelude's `size`, which counts a value's parts by
    /// its type (§5.3).
    pub fn is_size(&self, d: DefId) -> bool {
        self.defs.get(d.0 as usize).is_some_and(|i| &*i.name == "size" && &*i.module == "std.core")
    }

    /// The environment of `l` locals in which each is its own variable,
    /// for evaluating a term under them: a prefix of the longest one asked
    /// for so far, which is kept, so each costs about what the length
    /// asked grew by, not `l`.
    pub fn id_env(&self, l: usize) -> Env {
        let mut ids = self.ids.borrow_mut();
        while ids.len() < l {
            let n = ids.len();
            ids.push(Val::var(n));
        }
        ids.prefix(l)
    }

    pub fn new() -> Globals {
        Globals {
            defs: Vec::new(),
            tys: Vec::new(),
            cons: Vec::new(),
            metas: RefCell::new(Vec::new()),
            meta_origins: RefCell::new(HashMap::new()),
            meta_scopes: RefCell::new(Vec::new()),
            op_metas: RefCell::new(std::collections::HashSet::new()),
            builds: std::collections::HashSet::new(),
            seq_params: HashMap::new(),
            seq_decided: Cell::new(false),
            fuel: Cell::new(DEFAULT_FUEL),
            well_known: WellKnown::default(),
            set_aside: std::collections::HashSet::new(),
            set_aside_tys: std::collections::HashSet::new(),
            postponed: RefCell::new(Vec::new()),
            class_types_by_args: Cell::new(false),
            inst_types: HashMap::new(),
            errored: RefCell::new(std::collections::HashSet::new()),
            value_params: RefCell::new(HashMap::new()),
            bounds: HashMap::new(),
            known: RefCell::new(HashMap::new()),
            run_time_only: RefCell::new(std::collections::HashSet::new()),
            hidden: RefCell::new(std::collections::HashSet::new()),
            ids: RefCell::new(Env::new()),
            proved: false,
            fold_work: std::cell::Cell::new(None),
            release: std::cell::Cell::new(false),
            type_bases: HashMap::new(),
            alias_subject: HashMap::new(),
            alias_text: HashMap::new(),
            class_type_eqs: HashMap::new(),
            known_disk: RefCell::new(Default::default()),
            keeping: Cell::new(crate::verify::cache_dir().is_some()),
            unfolds_left: Cell::new(u64::MAX),
            delta: Cell::new(true),
            open_module: RefCell::new(None),
            all_open: Cell::new(false),
        }
    }

    pub fn fresh_meta(&self) -> MetaId {
        let mut m = self.metas.borrow_mut();
        m.push(MetaEntry::Unsolved);
        MetaId(m.len() as u32 - 1)
    }

    /// The unknowns made from now on are made elaborating `label`: a
    /// declaration (or the declarations of a group elaborated together),
    /// by qualified name.
    pub fn meta_scope(&self, label: Rc<str>) {
        let at = self.metas.borrow().len() as u32;
        let mut scopes = self.meta_scopes.borrow_mut();
        if scopes.last().is_some_and(|(a, _)| *a == at) {
            scopes.pop();
        }
        if scopes.last().is_none_or(|(_, l)| *l != label) {
            scopes.push((at, label));
        }
    }

    /// A name of unknown `m` that the unknowns other declarations made
    /// don't change, unlike its number: what made it (`meta_scope`) and how
    /// many unknowns that made before it.
    pub fn meta_name(&self, m: MetaId) -> String {
        let scopes = self.meta_scopes.borrow();
        let i = scopes.partition_point(|(a, _)| *a <= m.0);
        let Some(k) = i.checked_sub(1) else { return format!("{}", m.0) };
        let label = &scopes[k].1;
        let mut before = m.0 - scopes[k].0;
        for j in 0..k {
            if scopes[j].1 == *label {
                before += scopes[j + 1].0 - scopes[j].0;
            }
        }
        format!("{label}.{before}")
    }

    pub fn meta(&self, m: MetaId) -> Option<Val> {
        match &self.metas.borrow()[m.0 as usize] {
            MetaEntry::Solved(v) => Some(v.clone()),
            MetaEntry::Unsolved => None,
            MetaEntry::Released => released(self, m),
        }
    }

    /// Solve unknown `m` with `v` (or remember a solution's end, `force_meta`).
    pub fn set_meta(&self, m: MetaId, v: Val) {
        let mut metas = self.metas.borrow_mut();
        if matches!(metas[m.0 as usize], MetaEntry::Released) {
            drop(metas);
            released(self, m);
        }
        metas[m.0 as usize] = MetaEntry::Solved(v);
    }

    pub fn bool_val(&self, b: bool) -> Val {
        let c = if b { self.well_known.true_con } else { self.well_known.false_con };
        match c {
            Some(c) => Val::Con(c, Rc::new([])),
            None => Val::Error,
        }
    }

    /// A class's type (#133): `C.Name`, a definition `\t {d} -> d.$Name`
    /// reading a `Type` field of the dictionary. The field, if `d` is one.
    pub fn assoc_field(&self, d: DefId) -> Option<(ConId, usize)> {
        self.assoc_def(d).map(|(c, i, _)| (c, i))
    }

    /// A class's type (#133): its field, and how many type parameters the
    /// class has (`\s h {d} -> d.$Name`, #145), so it takes one more
    /// argument, the dictionary.
    pub fn assoc_def(&self, d: DefId) -> Option<(ConId, usize, usize)> {
        let mut b = self.defs.get(d.0 as usize)?.body.as_ref()?;
        let mut n = 0;
        while let Tm::Lam(_, _, Icit::Expl, x) = b {
            b = x;
            n += 1;
        }
        let Tm::Lam(_, _, Icit::Impl, b) = b else { return None };
        match &**b {
            Tm::Field(x, c, i, _) if n > 0 && matches!(**x, Tm::Var(0)) && self.is_type_field(*c, *i) => Some((*c, *i, n)),
            _ => None,
        }
    }

    /// The parameter of `t` that is its elements' type, where a value of
    /// `t` is one at any wider type of elements (it is covariant there); a
    /// sequence's elements' type is otherwise its instance's to give.
    pub fn build_param(&self, t: TyId) -> Option<usize> {
        let ti = &self.tys[t.0 as usize];
        self.seq_params.get(&t).copied().filter(|&k| ti.positive.get(k) == Some(&true) && ti.fixed.get(k) != Some(&true))
    }

    /// Is field `i` of constructor `c` a type (of type `Type`)?
    pub fn is_type_field(&self, c: ConId, i: usize) -> bool {
        self.cons.get(c.0 as usize).and_then(|ci| ci.fields.get(i)).is_some_and(|f| matches!(f.3, Tm::Univ(_)))
    }

    /// Is `v` a class's type read from a dictionary not known (#133),
    /// `d.$Elem`? Messages show it as written instead (`Seq.Elem s`).
    pub fn reads_type_field(&self, v: &Val) -> bool {
        matches!(v, Val::Neutral(_, sp) if matches!(sp.last(), Some(Elim::Field(c, i)) if self.is_type_field(*c, *i)))
    }

    /// A class's type in its dictionary (#133): a field of multiplicity 0
    /// that is kept at run time, holding its type's word, for generic code's
    /// arrays of it and for showing it.
    pub fn is_dict_type_field(&self, c: ConId, k: usize) -> bool {
        self.is_type_field(c, k) && self.cons[c.0 as usize].fields[k].0.starts_with('$')
    }

    /// Does field `k` of constructor `c`, a class's dictionary's, make the
    /// dictionary of a clause on one of the class's types or on its
    /// parameters (`$Item#0`, `$super#0`)?
    pub fn is_clause_field(&self, c: ConId, k: usize) -> bool {
        self.cons[c.0 as usize].fields.get(k).is_some_and(|f| f.0.starts_with('$') && f.0.contains('#'))
    }

    /// The path from a dictionary to a class's type read from it: the
    /// class's own (`d.$Elem`), or, through the dictionaries its clauses
    /// make, another class's (`d.$super#0 ().$Elem`): the field of each
    /// clause on the way, and the type's.
    pub fn class_type_read(&self, sp: &[Elim]) -> Option<(Vec<FieldAt>, FieldAt)> {
        let (Elim::Field(c, i), path) = sp.split_last()? else { return None };
        if !self.is_dict_type_field(*c, *i) || path.len() % 2 != 0 {
            return None;
        }
        let steps = path.chunks(2).map(|p| match p {
            [Elim::Field(c, k), Elim::App(_, Icit::Expl)] if self.is_clause_field(*c, *k) => Some((*c, *k)),
            _ => None,
        });
        Some((steps.collect::<Option<Vec<_>>>()?, (*c, *i)))
    }

    /// Whether field `k` of constructor `c` is kept at run time.
    pub fn is_runtime_field(&self, c: ConId, k: usize) -> bool {
        self.cons[c.0 as usize].fields[k].1 != Mult::Zero || self.is_dict_type_field(c, k)
    }

    /// A type with one constructor whose fields keep exactly one value at
    /// run time is stored as that value, with no object around it (#170):
    /// that field's position, for the type's constructor `c`.
    pub fn unboxed_field(&self, c: ConId) -> Option<usize> {
        let ci = self.cons.get(c.0 as usize)?;
        if self.tys[ci.ty.0 as usize].ctors.len() != 1 {
            return None;
        }
        let mut kept = (0..ci.fields.len()).filter(|&k| self.is_runtime_field(c, k));
        let k = kept.next()?;
        kept.next().is_none().then_some(k)
    }

    /// Whether constructor `c`'s fields are exactly its type's distinct
    /// type parameters, none or two or more (one is the field itself, §14),
    /// a record's, explicit and kept, in a type with no
    /// other constructor, dictionary or abstraction (`TyInfo::plain` adds
    /// that nothing is said of them).
    pub fn plain_shape(&self, c: ConId) -> bool {
        let ci = &self.cons[c.0 as usize];
        let ti = &self.tys[ci.ty.0 as usize];
        let np = ti.params.len();
        if !ti.is_record || ti.ctors.len() != 1 || ti.is_abstract || ti.dicts != 0 || ci.fields.len() != np || np == 1 || !ti.params.iter().all(|p| is_type_former(&p.1)) {
            return false;
        }
        let mut seen = vec![false; np];
        ci.fields.iter().enumerate().all(|(k, (_, m, i, t))| {
            // Field `k` is over the parameters and the `k` fields before it.
            let param = match t {
                Tm::Var(v) if *v >= k && *v < k + np => np - 1 - (v - k),
                _ => return false,
            };
            *m != Mult::Zero && *i == Icit::Expl && !std::mem::replace(&mut seen[param], true)
        })
    }

    /// The type parameter each field of plain product constructor `c` is
    /// (`plain_shape`), by position.
    pub fn plain_params(&self, c: ConId) -> Vec<usize> {
        let ci = &self.cons[c.0 as usize];
        let np = self.arity_ty(ci.ty);
        ci.fields
            .iter()
            .enumerate()
            .map(|(k, f)| match f.3 {
                Tm::Var(v) if v >= k && v < k + np => np - 1 - (v - k),
                _ => k,
            })
            .collect()
    }

    /// The constructor of a plain product type (`TyInfo::plain`).
    pub fn plain_con(&self, t: TyId) -> Option<ConId> {
        let ti = self.tys.get(t.0 as usize)?;
        ti.plain.then(|| ti.ctors[0])
    }

    /// Whether `c` builds a plain product (`TyInfo::plain`).
    pub fn is_plain_con(&self, c: ConId) -> bool {
        self.cons.get(c.0 as usize).is_some_and(|ci| self.tys[ci.ty.0 as usize].plain)
    }

    pub fn arity_ty(&self, t: TyId) -> usize {
        self.tys[t.0 as usize].params.len()
    }

    /// The positions in `params` of type `t`'s parameters, in the order
    /// the type takes them (`TyInfo::order`).
    pub fn ty_order(&self, t: TyId) -> Vec<usize> {
        let ti = &self.tys[t.0 as usize];
        if ti.order.is_empty() {
            (0..ti.params.len()).collect()
        } else {
            ti.order.clone()
        }
    }

    /// Whether parameter `k` (a position in `params`) of type `t` is one of
    /// its header's dictionaries.
    pub fn is_ty_dict(&self, t: TyId, k: usize) -> bool {
        let ti = &self.tys[t.0 as usize];
        k >= ti.params.len() - ti.dicts && k < ti.params.len()
    }

    /// Type `t`'s parameters in the order it takes them, each with its
    /// type in the context of those before it in that order, and whether
    /// it is implicit (a dictionary).
    pub fn ty_binders(&self, t: TyId) -> Vec<(Name, Icit, Tm)> {
        let ti = &self.tys[t.0 as usize];
        let order = self.ty_order(t);
        let mut pos = vec![0; order.len()];
        for (j, k) in order.iter().enumerate() {
            pos[*k] = j;
        }
        order
            .iter()
            .enumerate()
            .map(|(j, &k)| {
                let (n, ty) = &ti.params[k];
                // Index `i` under `k` stored binders is parameter `k - 1 - i`.
                let ty = rename_free(ty, 0, &|i| j - 1 - pos[k - 1 - i]);
                (n.clone(), if self.is_ty_dict(t, k) { Icit::Impl } else { Icit::Expl }, ty)
            })
            .collect()
    }

    pub fn arity_con(&self, c: ConId) -> usize {
        let ci = &self.cons[c.0 as usize];
        self.arity_ty(ci.ty) + ci.fields.len()
    }
}

impl Default for Globals {
    fn default() -> Self {
        Self::new()
    }
}

// ── evaluation ───────────────────────────────────────────────────────────────

pub fn push(env: &Env, v: Val) -> Env {
    let mut e = env.clone();
    e.push(v);
    e
}

pub fn apply_closure(g: &Globals, c: &Closure, v: Val) -> Val {
    eval(g, &push(&c.env, v), &c.body)
}

thread_local! {
    /// `binder_name`'s names, made once each.
    static BINDER_NAMES: std::cell::RefCell<Vec<Name>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The name `x{k}` of a λ the checker makes (an unknown's solution, an
/// η-expansion), one shared text for each `k`: a solution is a λ for each
/// local in scope, and a name made for each held as much as the λ itself.
fn binder_name(k: usize) -> Name {
    BINDER_NAMES.with(|names| {
        let mut names = names.borrow_mut();
        while names.len() <= k {
            let n = names.len();
            names.push(Rc::from(format!("x{n}")));
        }
        names[k].clone()
    })
}

/// Build the curried λ-term for an unsaturated head with `n` arguments.
fn eta(n: usize, icits: &[Icit], mk: impl Fn(Vec<Tm>) -> Tm) -> Tm {
    let args: Vec<Tm> = (0..n).map(|i| Tm::Var(n - 1 - i)).collect();
    let mut t = mk(args);
    for i in (0..n).rev() {
        t = Tm::Lam(binder_name(i), Mult::Many, icits.get(i).copied().unwrap_or(Icit::Expl), Rc::new(t));
    }
    t
}

pub fn con_icits(g: &Globals, c: ConId) -> Vec<Icit> {
    let ci = &g.cons[c.0 as usize];
    let mut v = vec![Icit::Impl; g.arity_ty(ci.ty)];
    v.extend(ci.fields.iter().map(|f| f.2));
    v
}

pub fn eval(g: &Globals, env: &Env, t: &Tm) -> Val {
    match t {
        Tm::Var(i) => env[env.len() - 1 - i].clone(),
        // Definitions are unfolded lazily, by `force` (see there).
        Tm::Def(d) => Val::Neutral(Head::Def(*d), Rc::new(Vec::new())),
        Tm::TyCon(t) => {
            let n = g.arity_ty(*t);
            if n == 0 {
                Val::TyCon(*t, Rc::new([]))
            } else {
                let tid = *t;
                // Taken in the type's order, kept in `params`'s.
                let order = g.ty_order(tid);
                let icits: Vec<Icit> = order.iter().map(|k| if g.is_ty_dict(tid, *k) { Icit::Impl } else { Icit::Expl }).collect();
                let lam = eta(n, &icits, |args| {
                    let mut kept = vec![Tm::Error; n];
                    for (j, k) in order.iter().enumerate() {
                        kept[*k] = args[j].clone();
                    }
                    Tm::TyConApp(tid, kept)
                });
                eval(g, &crate::core::Env::new(), &lam)
            }
        }
        Tm::Con(c) => {
            let n = g.arity_con(*c);
            if n == 0 {
                Val::Con(*c, Rc::new([]))
            } else {
                let cid = *c;
                let icits = con_icits(g, cid);
                eval(g, &crate::core::Env::new(), &eta(n, &icits, |args| Tm::ConApp(cid, args)))
            }
        }
        Tm::Meta(m) => match g.meta(*m) {
            Some(v) => v,
            None => Val::Neutral(Head::Meta(*m), Rc::new(Vec::new())),
        },
        Tm::Univ(u) => Val::Univ(*u),
        Tm::Pi(x, m, i, a, b, o) => {
            Val::Pi(x.clone(), *m, *i, Rc::new(eval(g, env, a)), Closure { env: env.clone(), body: b.clone() }, *o)
        }
        Tm::Lam(x, m, i, b) => Val::Lam(x.clone(), *m, *i, Closure { env: env.clone(), body: b.clone() }),
        Tm::App(f, a, i, _, _) => {
            let fv = eval(g, env, f);
            let av = eval(g, env, a);
            app(g, fv, av, *i)
        }
        Tm::Let(_, _, _, v, b) => {
            let vv = eval(g, env, v);
            eval(g, &push(env, vv), b)
        }
        Tm::Lit(l) => Val::Lit(l.clone()),
        Tm::Field(t, c, i, _) => field(g, eval(g, env, t), *c, *i),
        Tm::TyConApp(t, args) => Val::TyCon(*t, args.iter().map(|a| eval(g, env, a)).collect()),
        Tm::ConApp(c, args) => Val::Con(*c, args.iter().map(|a| eval(g, env, a)).collect()),
        Tm::PrimApp(p, args, _) => prim(g, p, args.iter().map(|a| eval(g, env, a)).collect()),
        Tm::Case(s, c) => case(g, eval(g, env, s), c.clone(), env.clone()),
        Tm::Known(k) => known_val(g, k),
        Tm::Error | Tm::Shown(_) => Val::Error,
    }
}

/// The value of a known value's node: a literal at once, a constructor or
/// tuple (pairs, flat, as at run time) left as `Val::Known` until it is looked at.
pub fn known_val(g: &Globals, k: &crate::known::Value) -> Val {
    use crate::known::Node;
    match k.node() {
        Node::Con(..) | Node::Tuple(_) | Node::Array(..) | Node::Closure(_) | Node::Pap(_) | Node::Size(_) => Val::Known(k.clone()),
        Node::Unit | Node::Erased => unit_val(g),
        _ => Val::Lit(k.lit().expect("a literal node")),
    }
}

/// A known value's node taken apart one level: a constructor's fields
/// (after placeholders for its type's parameters, which a known value
/// doesn't keep) are its parts, as `known_val`s; a tuple, flat, is pairs
/// nested to the right (§9.5).
pub fn known_open(g: &Globals, k: &crate::known::Value) -> Val {
    use crate::known::Node;
    match k.node() {
        Node::Con(c, xs) => {
            let np = g.arity_ty(g.cons[c.0 as usize].ty);
            let args: Vec<Val> = std::iter::repeat_n(Val::Univ(0), np).chain(xs.iter().map(|x| known_val(g, &k.at(*x)))).collect();
            Val::Con(*c, args.into())
        }
        Node::Tuple(xs) if xs.len() >= 2 => {
            let parts: Vec<Val> = xs.iter().map(|x| known_val(g, &k.at(*x))).collect();
            tuple_val(g, parts)
        }
        // An array or a function has no form the type checker takes apart:
        // as it is.
        _ => known_val(g, k),
    }
}

/// Resolve solved metavariables at the head (no δ-unfolding).
pub fn force_meta(g: &Globals, v: Val) -> Val {
    match v {
        Val::Neutral(Head::Meta(m), sp) => match g.meta(m) {
            // A meta solved by another, solved in turn: the end of the chain,
            // remembered for `m` (a list literal's elements make a chain as
            // long as the list).
            Some(sol @ Val::Neutral(Head::Meta(_), _)) if sp.is_empty() => {
                let r = force_meta(g, sol);
                g.set_meta(m, r.clone());
                r
            }
            Some(sol) => {
                let mut r = sol;
                for e in sp.iter() {
                    r = elim(g, r, e.clone());
                }
                force_meta(g, r)
            }
            None => Val::Neutral(Head::Meta(m), sp),
        },
        Val::TyCon(t, args) if Some(t) == g.well_known.undecided => match force_meta(g, args[0].clone()) {
            Val::Neutral(Head::Meta(_), _) => Val::TyCon(t, args),
            kind => force_meta(g, app(g, kind, args[1].clone(), Icit::Expl)),
        },
        Val::Known(k) => known_open(g, &k),
        v => v,
    }
}

/// The kind and the elements' type of a sequence not decided yet
/// (`WellKnown::undecided`).
pub fn undecided(g: &Globals, v: &Val) -> Option<(Val, Val)> {
    match v {
        Val::TyCon(t, args) if Some(*t) == g.well_known.undecided => Some((args[0].clone(), args[1].clone())),
        _ => None,
    }
}

/// Unfold one definition at the head, if allowed.
pub fn unfold(g: &Globals, v: &Val) -> Option<Val> {
    if let Val::Neutral(Head::Prim(p, args), sp) = v {
        // Evaluate a stuck primitive's arguments to weak-head form and retry it.
        let forced: Vec<Val> = args.iter().map(|a| force(g, a.clone())).collect();
        let mut r = prim_value(g, p, &forced, true)?;
        for e in sp.iter() {
            r = elim(g, r, e.clone());
        }
        return Some(r);
    }
    let Val::Neutral(Head::Def(d), sp) = v else { return None };
    if !g.delta.get() {
        return None;
    }
    let info = &g.defs[d.0 as usize];
    if info.body.is_none() {
        return builtin_value(g, info, sp).or_else(|| inst_type_value(g, *d, sp));
    }
    let body = info.body.as_ref()?;
    if info.opaque || sealed_here(g, info) {
        return None;
    }
    // Fuel bounds unfolding of functions. A definition that can't recurse,
    // or a type function proved to end, costs none: running out of fuel
    // must not stop `U8` from being `Nat`, nor a type from computing. A type
    // function not proved may never end (#711): it takes fuel.
    if !info.free {
        if g.fuel.get() == 0 {
            return None;
        }
        g.fuel.set(g.fuel.get() - 1);
    }
    match g.unfolds_left.get() {
        0 => return None,
        n => g.unfolds_left.set(n - 1),
    }
    let mut r = eval(g, &crate::core::Env::new(), body);
    for e in sp.iter() {
        r = elim(g, r, e.clone());
    }
    Some(r)
}

/// A class's type, or a clause's dictionary, read from the dictionary `d`,
/// not elaborated yet, given `sp`: what its instance gives
/// (`Globals::inst_types`).
fn inst_type_value(g: &Globals, d: DefId, sp: &[Elim]) -> Option<Val> {
    let types = g.inst_types.get(&d)?;
    let at = sp.iter().position(|e| matches!(e, Elim::Field(..)))?;
    let Elim::Field(_, k) = &sp[at] else { return None };
    let t = types.get(*k)?.as_ref()?;
    if g.fuel.get() == 0 {
        return None;
    }
    g.fuel.set(g.fuel.get() - 1);
    match g.unfolds_left.get() {
        0 => return None,
        n => g.unfolds_left.set(n - 1),
    }
    let r = eval(g, &crate::core::Env::new(), t);
    Some(sp[..at].iter().chain(&sp[at + 1..]).fold(r, |r, e| elim(g, r, e.clone())))
}

/// Is this the type of a type (or of a function returning one), as for a
/// type alias?
pub fn is_type_former(ty: &Tm) -> bool {
    let mut t = ty;
    while let Tm::Pi(_, _, _, _, b, _) = t {
        t = b;
    }
    matches!(t, Tm::Univ(_))
}

/// Pure builtins that types may need computed, on literal arguments: a
/// compile-time type such as `format_type (pieces (string.bytes s) 0 [])`
/// (§8.9).
fn builtin_value(g: &Globals, info: &DefInfo, sp: &[Elim]) -> Option<Val> {
    let q = format!("{}.{}", info.module, info.name);
    match (q.as_str(), sp) {
        ("std.string.bytes" | "std.utf8.encode", [Elim::App(a, _)]) => match force(g, a.clone()) {
            Val::Lit(Lit::Str(s)) => Some(Val::Lit(Lit::Bytes(Rc::from(s.as_bytes())))),
            _ => None,
        },
        _ => None,
    }
}

/// Is `v` the type `Nat`, or a refinement of it (`U8`, `Char`)? Aliases are
/// unfolded one at a time until `Nat` is met (#609): forcing would go past it
/// to `Int`.
pub fn is_nat(g: &Globals, v: &Val) -> bool {
    let Some(nat) = g.well_known.nat else { return false };
    let mut v = force_meta(g, v.clone());
    // However many aliases: unfolding them ends (see `unfold`).
    loop {
        if let Val::Neutral(Head::Def(d), _) = &v {
            if *d == nat {
                return true;
            }
        }
        match unfold(g, &v) {
            Some(u) => v = force_meta(g, u),
            None => return false,
        }
    }
}

/// The layout of an array of `v`, a type (#624): a fixed-width alias's or
/// `Bool`'s (`Ok(code)`, `checkers_rt::array::Layout`), a type variable at
/// level `Err(level)` (its layout is the variable's word at run time), or
/// one word per element (`Ok(0)`).
pub fn layout_of(g: &Globals, v: &Val) -> Result<u8, usize> {
    let mut v = force_meta(g, v.clone());
    // However many aliases: unfolding them ends (see `unfold`).
    loop {
        if let Val::Neutral(Head::Def(d), _) = &v {
            if let Some((_, l)) = g.well_known.layouts.iter().find(|(a, _)| a == d) {
                return Ok(*l);
            }
        }
        match unfold(g, &v) {
            Some(u) => v = force_meta(g, u),
            None => break,
        }
    }
    match v {
        Val::TyCon(id, _) if Some(id) == g.well_known.bool_ty => Ok(checkers_rt::array::Layout::Bool as u8),
        Val::Neutral(Head::Var(x), sp) if sp.is_empty() => Err(x),
        _ => Ok(0),
    }
}

/// A type's descriptor (#170), as code builds it: what `checkers_rt::desc`
/// reads at run time.
#[derive(Clone, Debug)]
pub enum Desc {
    /// A type with its arguments' descriptors (none: a type without
    /// arguments, or one whose arguments aren't said).
    Known(u64, Vec<Desc>),
    /// The type variable at this level: its word at run time.
    Var(usize),
    /// A class's type kept in the dictionary at this level (#133).
    Dict(usize, ConId, usize),
    /// A type constructor variable at this level applied to arguments
    /// (M25): types, or values (`Value`) where it takes values.
    Apply(usize, Vec<Desc>),
    /// A type that something known only when the program runs computes (a
    /// call `pick b`, a `match` on a field), or a function whose body isn't
    /// visible here (§6): run for its descriptor.
    Computed(Val),
    /// A type constructor that is a function (`\a -> List (Option a)`,
    /// `pick`), not a type short of its last arguments: run on each argument.
    Fun(Val),
    /// A value argument of a type, which its fields' types are computed
    /// from (`ByParam True`): the value, in the descriptor.
    Value(Val),
    /// The dictionary of a class clause in a type's header (§9.8): an
    /// implicit argument of the type, in the descriptor as a value is, so
    /// the type's own `Debug` is given it (§9.11).
    Clause(Val),
}

impl Desc {
    /// What the descriptor needn't name, laid out as `layout`: a function's
    /// type, or an argument that is no type.
    pub fn unknown(layout: u8) -> Desc {
        Desc::Known(checkers_rt::desc::tag(None, layout), Vec::new())
    }
}

/// Which variables, by level, stand for values rather than types, where a
/// type is described: a type constructor may be applied to either
/// (`p b`, for `p~(Bool -> Type)`).
pub type IsValue<'a> = &'a dyn Fn(usize) -> bool;

/// The descriptor of `v`, a type (#170), whose variables are all types. Its
/// layout is `layout_of`'s; a type variable is its word at run time.
pub fn desc_of(g: &Globals, v: &Val) -> Desc {
    desc_at(g, v, &|_| false)
}

/// Whether variables of these types (a type's parameters, then a
/// constructor's fields) are values.
pub fn values_in(g: &Globals, c: ConId, k: usize) -> Vec<bool> {
    let ci = &g.cons[c.0 as usize];
    let params = g.tys[ci.ty.0 as usize].params.iter().map(|p| !is_type_former(&p.1));
    params.chain(ci.fields[..k].iter().map(|f| !is_type_former(&f.3))).collect()
}

/// Whether `v`, an argument of a type constructor, is a value rather than a
/// type: by its head's type, and what is read of it.
pub fn is_value_arg(g: &Globals, v: &Val, is_value: IsValue) -> bool {
    match force(g, v.clone()) {
        Val::TyCon(..) | Val::Pi(..) | Val::Univ(_) => false,
        Val::Lam(_, _, _, c) => {
            const BOUND: usize = usize::MAX / 2 - 1;
            is_value_arg(g, &apply_closure(g, &c, Val::var(BOUND)), is_value)
        }
        Val::Neutral(h, sp) => {
            let mut value = match &h {
                Head::Var(l) => is_value(*l),
                Head::Def(d) => !is_type_former(&g.defs[d.0 as usize].ty),
                Head::Meta(_) => false,
                Head::Prim(..) => true,
            };
            for e in sp.iter() {
                match e {
                    Elim::App(..) => {}
                    Elim::Field(c, i) => value = !is_type_former(&g.cons[c.0 as usize].fields[*i].3),
                    // What its arms are: any of them tells.
                    Elim::Case(c, env) => {
                        let n = c.branches.first().map_or(0, |b| b.1);
                        let arm = c.branches.first().map(|b| &b.2).or(c.lits.first().map(|l| &l.1)).or(c.default.as_ref());
                        const BOUND: usize = usize::MAX / 4;
                        let mut env = env.clone();
                        (0..n).for_each(|k| env.push(Val::var(BOUND + k)));
                        let bound = |l: usize| match c.branches.first() {
                            Some((con, ..)) if (BOUND..BOUND + n).contains(&l) => !is_type_former(&g.cons[con.0 as usize].fields[l - BOUND].3),
                            _ => is_value(l),
                        };
                        value = arm.is_some_and(|b| is_value_arg(g, &eval(g, &env, b), &bound));
                    }
                }
            }
            value
        }
        _ => true,
    }
}

/// A type the compiler doesn't know where it runs code (`desc::OPEN`), in
/// place of a type parameter or an unknown: a universe no program has.
pub const OPEN_TYPE: u32 = u32::MAX;

/// However deep the type: its descriptor is as deep.
pub fn desc_at(g: &Globals, v: &Val, is_value: IsValue) -> Desc {
    let layout = match layout_of(g, v) {
        Ok(l) => l,
        Err(level) => return Desc::Var(level),
    };
    match force(g, v.clone()) {
        // A tuple is a `K_TUPLE` object at run time, its last part laid
        // out in place when it is one too (§14): the runtime's tuple
        // descriptor, which takes a last part that is a tuple apart.
        Val::TyCon(id, args) if Some(id) == g.well_known.pair && args.len() == 2 => {
            Desc::Known(checkers_rt::desc::tag(Some(checkers_rt::desc::TUPLE), 0), args.iter().map(|t| desc_at(g, t, is_value)).collect())
        }
        Val::Univ(OPEN_TYPE) => Desc::Known(checkers_rt::desc::tag(Some(checkers_rt::desc::OPEN), 0), Vec::new()),
        // `Unit`, shown as `()` (§9.5): the tuple of no parts.
        Val::TyCon(id, _) if Some(id) == g.well_known.unit => Desc::Known(checkers_rt::desc::tag(Some(checkers_rt::desc::TUPLE), 0), Vec::new()),
        Val::TyCon(id, args) => {
            let needed = value_params_needed(g, id);
            let ti = &g.tys[id.0 as usize];
            let first_dict = ti.params.len() - ti.dicts;
            let args = args
                .iter()
                .enumerate()
                .map(|(k, a)| match ti.params.get(k) {
                    Some((_, t)) if is_type_former(t) => desc_at(g, a, is_value),
                    // Its header's dictionaries, its last parameters.
                    Some(_) if k >= first_dict => Desc::Clause(a.clone()),
                    // A value parameter that a field's type is computed from.
                    _ if needed.contains(&k) => Desc::Value(a.clone()),
                    // Any other value parameter (`Vec a n`'s `n`) says
                    // nothing to show by.
                    _ => Desc::unknown(0),
                })
                .collect();
            Desc::Known(checkers_rt::desc::tag(Some(id.0), layout), args)
        }
        Val::Neutral(Head::Var(x), sp) => match sp.as_slice() {
            [Elim::Field(c, i)] if g.is_dict_type_field(*c, *i) => Desc::Dict(x, *c, *i),
            sp if sp.iter().all(|e| matches!(e, Elim::App(..))) => Desc::Apply(
                x,
                sp.iter()
                    .map(|e| match e {
                        Elim::App(a, _) if is_value_arg(g, a, is_value) => Desc::Value(a.clone()),
                        Elim::App(a, _) => desc_at(g, a, is_value),
                        _ => Desc::unknown(0),
                    })
                    .collect(),
            ),
            _ => Desc::Computed(v.clone()),
        },
        // A function's code, run: `v` as written, so that one that calls
        // itself is called, not unfolded for ever.
        Val::Neutral(Head::Def(d), _) if g.defs[d.0 as usize].body.is_none() => Desc::unknown(layout),
        Val::Neutral(Head::Def(_) | Head::Prim(..), _) => Desc::Computed(v.clone()),
        // A type constructor written as a function (`\a -> Option a`, M25):
        // the type it applies to its argument, short of that argument.
        // Where the type takes it last but keeps it before its header's
        // dictionaries (§9.8), the runtime puts it there when applying.
        Val::Lam(_, _, _, c) => {
            const PROBE: usize = usize::MAX / 2;
            let is_probe = |a: &Val| matches!(a, Val::Neutral(Head::Var(PROBE), sp) if sp.is_empty());
            match force(g, apply_closure(g, &c, Val::var(PROBE))) {
                Val::TyCon(id, args) if g.ty_order(id).last().is_some_and(|s| args.get(*s).is_some_and(is_probe) && !args.iter().enumerate().any(|(k, a)| k != *s && mentions(g, a, PROBE))) => {
                    let s = *g.ty_order(id).last().unwrap();
                    match desc_at(g, &Val::TyCon(id, args), is_value) {
                        Desc::Known(tag, mut ds) if s < ds.len() => {
                            ds.remove(s);
                            Desc::Known(tag, ds)
                        }
                        _ => Desc::Fun(v.clone()),
                    }
                }
                _ => Desc::Fun(v.clone()),
            }
        }
        _ => Desc::unknown(layout),
    }
}

/// Whether `v` mentions the variable at `level`, none of its others being
/// above it.
fn mentions(g: &Globals, v: &Val, level: usize) -> bool {
    let mut free = std::collections::BTreeSet::new();
    free_vars(&quote(g, level + 1, v), 0, &mut free);
    free.contains(&0)
}

/// The value parameters of type `id` that its fields' types are computed
/// from (#170), directly or through a type a field holds: their values go
/// in its descriptor.
pub fn value_params_needed(g: &Globals, id: TyId) -> std::collections::BTreeSet<usize> {
    if let Some(s) = g.value_params.borrow().get(&id) {
        return s.clone();
    }
    // Types may reach each other: none needed at first, then what each
    // needs of the others until nothing changes. `found`: those not
    // worked out before.
    let mut found: std::collections::BTreeMap<TyId, std::collections::BTreeSet<usize>> = std::collections::BTreeMap::from([(id, Default::default())]);
    loop {
        let known = found.len();
        let mut changed = false;
        for t in found.keys().copied().collect::<Vec<_>>() {
            let s = value_params_from(g, t, &mut found);
            changed |= found.insert(t, s.clone()) != Some(s);
        }
        if !changed && found.len() == known {
            break;
        }
    }
    let out = found[&id].clone();
    g.value_params.borrow_mut().extend(found);
    out
}

/// `value_params_needed` of `id`, as far as `found` says of the types it
/// reaches: one not there yet is added, needing none so far.
fn value_params_from(g: &Globals, id: TyId, found: &mut std::collections::BTreeMap<TyId, std::collections::BTreeSet<usize>>) -> std::collections::BTreeSet<usize> {
    let mut out = std::collections::BTreeSet::new();
    let ti = &g.tys[id.0 as usize];
    let np = ti.params.len();
    // Not its header's dictionaries, always in its descriptor (`Clause`).
    let is_value = |l: usize| l < np - ti.dicts && !is_type_former(&ti.params[l].1);
    for c in &ti.ctors {
        let ci = &g.cons[c.0 as usize];
        for k in 0..ci.fields.len() {
            if !g.is_runtime_field(*c, k) {
                continue;
            }
            let n = np + k;
            let env = (0..n).map(Val::var).collect::<crate::core::Env>();
            // However deep the type: a worklist.
            let mut work = vec![eval(g, &env, &ci.fields[k].3)];
            while let Some(v) = work.pop() {
                match force(g, v) {
                    Val::TyCon(id, args) => {
                        let done = g.value_params.borrow().get(&id).cloned();
                        let needed = done.unwrap_or_else(|| found.entry(id).or_default().clone());
                        let params = &g.tys[id.0 as usize].params;
                        for (k, a) in args.iter().enumerate() {
                            if params.get(k).is_some_and(|p| is_type_former(&p.1)) {
                                work.push(a.clone());
                            } else if needed.contains(&k) {
                                levels_in(g, a, n, &mut out);
                            }
                        }
                    }
                    // Computed from every variable it mentions.
                    v => levels_in(g, &v, n, &mut out),
                }
            }
        }
    }
    out.retain(|l| is_value(*l));
    out
}

/// Add to `out` the levels, below `n`, of the variables `v` mentions.
fn levels_in(g: &Globals, v: &Val, n: usize, out: &mut std::collections::BTreeSet<usize>) {
    let mut free = std::collections::BTreeSet::new();
    free_vars(&quote(g, n, v), 0, &mut free);
    out.extend(free.into_iter().map(|i| n - 1 - i));
}

/// Whether a descriptor template can't say `d`, the type of a field after
/// `n - np` others of a type with `np` parameters, so that it is computed
/// when the value is shown; and, in `out`, the levels it is computed from.
/// A template names only types applied to its type's own parameters.
fn run_for(g: &Globals, d: &Desc, np: usize, n: usize, out: &mut std::collections::BTreeSet<usize>) -> bool {
    match d {
        Desc::Known(_, xs) => xs.iter().fold(false, |r, x| run_for(g, x, np, n, out) | r),
        Desc::Var(l) if *l < np => false,
        Desc::Clause(Val::Neutral(Head::Var(l), sp)) if sp.is_empty() && *l < np => false,
        Desc::Var(l) | Desc::Dict(l, ..) => {
            out.insert(*l);
            true
        }
        Desc::Apply(l, xs) => {
            out.insert(*l);
            xs.iter().for_each(|x| {
                run_for(g, x, np, n, out);
            });
            true
        }
        Desc::Value(v) | Desc::Clause(v) | Desc::Computed(v) | Desc::Fun(v) => {
            levels_in(g, v, n, out);
            true
        }
    }
}

/// How a constructor's field has its type (#170).
pub enum FieldType {
    /// From its type's parameters alone: a descriptor template says it.
    Fixed,
    /// Computed when the value is shown, from earlier fields (`v~(if
    /// is_text then String else Int)`, `v~pick is_text`), from value
    /// parameters of its type (`ByParam b`) or type constructors
    /// (`x~f Int`), which its descriptor holds: this type, in the context
    /// of the parameters and earlier fields.
    FromFields(Tm),
    /// Computed from a field that isn't kept when the program runs (this
    /// level: the type's parameters, then the fields).
    NotKept(usize),
}

/// How field `k` of constructor `c` has its type.
pub fn field_type(g: &Globals, c: ConId, k: usize) -> FieldType {
    let ci = &g.cons[c.0 as usize];
    let np = g.arity_ty(ci.ty);
    let n = np + k;
    let env = (0..n).map(Val::var).collect::<crate::core::Env>();
    let v = eval(g, &env, &ci.fields[k].3);
    let values = values_in(g, c, k);
    let mut from = std::collections::BTreeSet::new();
    if !run_for(g, &desc_at(g, &v, &|l| values.get(l).copied().unwrap_or(false)), np, n, &mut from) {
        return FieldType::Fixed;
    }
    // A type in a field (`t~Type`) is erased as a ghost field is, unless a
    // dictionary holds it.
    let kept = |i: usize| g.is_runtime_field(c, i) && (values[np + i] || g.is_dict_type_field(c, i));
    match from.into_iter().find(|l| *l >= np && !kept(l - np)) {
        Some(l) => FieldType::NotKept(l),
        None => FieldType::FromFields(quote(g, n, &v)),
    }
}

/// The literal the type checker's evaluation reaches from `v`, unfolding
/// the definitions it may (not a sealed function's body, §6) within
/// `DEFAULT_FUEL` steps of its own: the quick way to a value known at
/// compile time (§8.9; `Elab::known_value` runs the rest). `None` if it
/// reaches no literal.
pub fn known_lit(g: &Globals, v: Val) -> Option<Lit> {
    match force_within(g, v) {
        Val::Lit(l) => Some(l),
        _ => None,
    }
}

/// `force` within `DEFAULT_FUEL` steps of its own, the fuel left
/// restored after: a value asked for apart from any declaration's
/// evaluation (a goal or fact the prover asks the value of), so how much
/// was computed before never changes it.
pub fn force_within(g: &Globals, v: Val) -> Val {
    let saved = g.fuel.replace(DEFAULT_FUEL);
    let r = force(g, v);
    g.fuel.set(saved);
    r
}

/// The value of constant `d` (a `let`) if it is known at compile time:
/// `Globals::known`, which code generation then uses.
pub fn known_const(g: &Globals, d: DefId) -> Option<Tm> {
    g.known.borrow().get(&d).cloned()
}

/// `f` run with `module`'s sealed functions unfolding (§6), as they do
/// while it is checked: its own functions' bodies are visible in its own
/// obligations.
pub fn with_module_open<T>(g: &Globals, module: &str, f: impl FnOnce() -> T) -> T {
    let saved = g.open_module.replace(Some(Name::from(module)));
    let r = f();
    g.open_module.replace(saved);
    r
}

/// `f` run with every sealed function unfolding, and nothing it computes
/// kept: what a type is when the program runs, whoever may see it (§6).
pub fn with_all_open<T>(g: &Globals, f: impl FnOnce() -> T) -> T {
    let (open, keeping) = (g.all_open.replace(true), g.keeping.replace(false));
    let r = f();
    g.all_open.set(open);
    g.keeping.set(keeping);
    r
}

/// `f` run with no definition unfolding (`Globals::delta`): evaluation
/// reduces only what is in front of it (β, projections, `match` on a
/// constructor, primitives on literals). A call is left as it is.
pub fn without_delta<T>(g: &Globals, f: impl FnOnce() -> T) -> T {
    let saved = g.delta.replace(false);
    let r = f();
    g.delta.set(saved);
    r
}

/// `v` with the definition at its head unfolded once, whatever `delta` and
/// fuel say, and nothing else: its body is applied to the arguments
/// without unfolding any other definition, so a `match` on a call stays
/// a `match` on that call. `None` if the head is no definition with a body.
pub fn unfold_head(g: &Globals, v: &Val) -> Option<Val> {
    let Val::Neutral(Head::Def(d), sp) = v else { return None };
    let body = g.defs[d.0 as usize].body.as_ref()?;
    Some(without_delta(g, || {
        let mut r = eval(g, &Env::new(), body);
        for e in sp.iter() {
            r = elim(g, r, e.clone());
        }
        force_meta(g, r)
    }))
}

/// Does `info`'s body stay folded here: sealed by its module (§6), and
/// that module isn't open (`with_module_open`)?
pub fn sealed_here(g: &Globals, info: &DefInfo) -> bool {
    info.sealed && !g.all_open.get() && g.open_module.borrow().as_deref() != Some(&*info.module)
}

/// Weak-head normal form: resolve metas and unfold definitions at the
/// head. A closed call that takes `KEEP_STEPS` unfoldings or more is
/// kept across builds (§8.9, `known_cache::force_kept`).
pub fn force(g: &Globals, v: Val) -> Val {
    let v = force_meta(g, v);
    if matches!(v, Val::Neutral(Head::Def(_), _)) && g.keeping.get() {
        return crate::known_cache::force_kept(g, v);
    }
    unfold_all(g, v)
}

/// `v` with each `match` at its head that waits for its scrutinee's value
/// (`case` doesn't unfold it) taken: the scrutinee computed (`force`), and
/// its branch taken, then the next. What is left at the head is no such
/// `match`: a definition not unfolded (an alias, `Nat`, stays one), a
/// value, or a `match` on an unknown.
pub fn force_cases(g: &Globals, v: Val) -> Val {
    let mut v = force_meta(g, v);
    loop {
        let Val::Neutral(h, sp) = &v else { return v };
        let Some(k) = sp.iter().position(|e| matches!(e, Elim::Case(..))) else { return v };
        let scrutinee = match force(g, Val::Neutral(h.clone(), Rc::new(sp[..k].to_vec()))) {
            Val::Neutral(..) => return v,
            s => s,
        };
        v = force_meta(g, sp[k..].iter().fold(scrutinee, |r, e| elim(g, r, e.clone())));
    }
}

/// `force` of `v`, whose metas at the head are resolved: computed here,
/// not kept.
#[inline]
pub fn unfold_all(g: &Globals, mut v: Val) -> Val {
    while let Some(u) = unfold(g, &v) {
        v = force_meta(g, u);
    }
    v
}

/// A class's type at a known instance (#133), as the instance gives it:
/// `Seq.Elem (Array U8)` is `U8`, the alias kept, so its refinement is known
/// (#190). `None` if `v` isn't one, or its dictionary isn't known.
pub fn class_type_at(g: &Globals, v: &Val) -> Option<Val> {
    let is_class_type = |v: &Val| matches!(v, Val::Neutral(Head::Def(d), sp) if g.assoc_def(*d).is_some_and(|(_, _, n)| sp.len() == n + 1));
    let mut v = force_meta(g, v.clone());
    if !is_class_type(&v) {
        return None;
    }
    // Unfold the class's type, then its dictionary, until the field is read.
    // A dictionary is a function's value: unfolding it takes fuel, steps of
    // the read's own, as `known_lit` takes, so whether the instance's type
    // is read never depends on how much of the declaration's fuel the
    // evaluation before it spent (a `let`'s value computed at compile time).
    let saved = g.fuel.replace(DEFAULT_FUEL);
    let r = loop {
        let reading = is_class_type(&v) || matches!(&v, Val::Neutral(Head::Def(_), sp) if sp.iter().any(|e| matches!(e, Elim::Field(..))));
        if !reading {
            // Stuck on a dictionary that is a variable: not known.
            let stuck = matches!(&v, Val::Neutral(_, sp) if sp.iter().any(|e| matches!(e, Elim::Field(..))));
            break (!stuck).then_some(v);
        }
        match unfold(g, &v) {
            Some(u) => v = force_meta(g, u),
            None => break None,
        }
    };
    g.fuel.set(saved);
    r
}

/// A neutral value with one more eliminator: the spine is copied only if
/// another value shares it, so applying a neutral to n arguments one at a
/// time copies none of them.
/// A step of a path from a dictionary to one of its class's types, or of
/// its types' classes' (`class_type_eqs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathStep {
    /// A field of the dictionary.
    Field(ConId, usize),
    /// A clause's dictionary made: its field applied to `()`.
    Make,
}

/// A rewrite of `class_type_eqs`: the rest of the longer side's path, and
/// the shorter side's.
pub type ClassTypeEq = (Vec<PathStep>, Vec<PathStep>);

/// `Neutral(h, sp)` ends with `path`: the elimination before it.
fn strip_path(sp: &[Elim], path: &[PathStep]) -> Option<usize> {
    let base = sp.len().checked_sub(path.len())?;
    let same = sp[base..].iter().zip(path).all(|(e, p)| match (e, p) {
        (Elim::Field(c, i), PathStep::Field(d, j)) => c == d && i == j,
        (Elim::App(_, Icit::Expl), PathStep::Make) => true,
        _ => false,
    });
    same.then_some(base)
}

/// A class's type read from a dictionary not known, `h sp` then field `i`
/// of `c`, as the class's type equations make it (§9.8).
fn class_type_eq(g: &Globals, h: &Head, sp: &[Elim], c: ConId, i: usize) -> Option<Val> {
    for (rest, to) in g.class_type_eqs.get(&(c, i))? {
        let Some(base) = strip_path(sp, rest) else { continue };
        let mut v = Val::Neutral(h.clone(), Rc::new(sp[..base].to_vec()));
        for step in to {
            v = match step {
                PathStep::Field(d, j) => field(g, v, *d, *j),
                PathStep::Make => app(g, v, unit_val(g), Icit::Expl),
            };
        }
        return Some(v);
    }
    None
}

fn with_elim(h: Head, mut sp: Rc<Vec<Elim>>, e: Elim) -> Val {
    Rc::make_mut(&mut sp).push(e);
    Val::Neutral(h, sp)
}

pub fn elim(g: &Globals, v: Val, e: Elim) -> Val {
    match e {
        Elim::App(a, i) => app(g, v, a, i),
        Elim::Field(c, i) => field(g, v, c, i),
        Elim::Case(c, env) => case(g, v, c, env),
    }
}

pub fn app(g: &Globals, f: Val, a: Val, i: Icit) -> Val {
    match force_meta(g, f) {
        Val::Lam(_, _, _, c) => apply_closure(g, &c, a),
        Val::Neutral(h, sp) => with_elim(h, sp, Elim::App(a, i)),
        _ => Val::Error,
    }
}

/// The value to attach a stuck eliminator to: the original if it is neutral.
fn stuck_base(g: &Globals, orig: Val, forced: Val) -> Val {
    match force_meta(g, orig) {
        v @ Val::Neutral(..) => v,
        _ => forced,
    }
}

/// A tuple type's parts (§9.5): `Pair a (Pair b c)` is `[a, b, c]`, a last
/// part that is a `Pair` taken apart in turn; `None` if `v` isn't a `Pair`.
pub fn tuple_ty_parts(g: &Globals, v: &Val) -> Option<Vec<Val>> {
    tuple_parts_by(g, v, |g, v| match force(g, v.clone()) {
        Val::TyCon(id, args) if Some(id) == g.well_known.pair && args.len() == 2 => Some((args[0].clone(), args[1].clone())),
        _ => None,
    })
}

/// A tuple type taken apart into `n` parts (`n >= 2`): its first `n - 1`
/// parts and the rest, `(a, b, c)` in two being `a` and `(b, c)`; `None`
/// where it has fewer, or isn't a `Pair`.
pub fn tuple_ty_split(g: &Globals, v: &Val, n: usize) -> Option<Vec<Val>> {
    let mut out = Vec::with_capacity(n);
    let mut rest = v.clone();
    while out.len() + 1 < n {
        match force(g, rest) {
            Val::TyCon(id, args) if Some(id) == g.well_known.pair && args.len() == 2 => {
                out.push(args[0].clone());
                rest = args[1].clone();
            }
            _ => return None,
        }
    }
    out.push(rest);
    Some(out)
}

/// A tuple value's parts, as `tuple_ty_parts` (without unfolding a call).
pub fn tuple_val_parts(g: &Globals, v: &Val) -> Option<Vec<Val>> {
    tuple_parts_by(g, v, |g, v| match force_meta(g, v.clone()) {
        Val::Con(c, args) if Some(c) == g.well_known.pair_con && args.len() == 4 => Some((args[2].clone(), args[3].clone())),
        _ => None,
    })
}

fn tuple_parts_by(g: &Globals, v: &Val, pair: impl Fn(&Globals, &Val) -> Option<(Val, Val)>) -> Option<Vec<Val>> {
    let (first, mut rest) = pair(g, v)?;
    let mut out = vec![first];
    while let Some((a, b)) = pair(g, &rest) {
        out.push(a);
        rest = b;
    }
    out.push(rest);
    Some(out)
}

/// `Unit`, the type `()` is (§9.5).
pub fn unit_ty(g: &Globals) -> Val {
    g.well_known.unit.map_or(Val::Error, |t| Val::TyCon(t, Rc::from(Vec::new())))
}

/// `unit_ty` as a term.
pub fn unit_ty_tm(g: &Globals) -> Tm {
    g.well_known.unit.map_or(Tm::Error, |t| Tm::TyConApp(t, Vec::new()))
}

/// `()`, `Unit`'s one value.
pub fn unit_val(g: &Globals) -> Val {
    g.well_known.unit_con.map_or(Val::Error, |c| Val::Con(c, Rc::from(Vec::new())))
}

/// `unit_val` as a term.
pub fn unit_tm(g: &Globals) -> Tm {
    g.well_known.unit_con.map_or(Tm::Error, |c| Tm::ConApp(c, Vec::new()))
}

/// Whether `t` is `Unit`, the type, `()` (§9.5).
pub fn is_unit_ty(g: &Globals, v: &Val) -> bool {
    matches!(force(g, v.clone()), Val::TyCon(t, _) if Some(t) == g.well_known.unit)
}

/// The tuple type of these parts: `()` for none, the part for one, else
/// `Pair`s nested to the right (§9.5).
pub fn tuple_ty(g: &Globals, mut parts: Vec<Val>) -> Val {
    let Some(mut out) = parts.pop() else { return unit_ty(g) };
    let Some(pair) = g.well_known.pair else { return Val::Error };
    while let Some(p) = parts.pop() {
        out = Val::TyCon(pair, Rc::from(vec![p, out]));
    }
    out
}

/// `tuple_ty` as a term.
pub fn tuple_ty_tm(g: &Globals, mut parts: Vec<Tm>) -> Tm {
    let Some(mut out) = parts.pop() else { return unit_ty_tm(g) };
    let Some(pair) = g.well_known.pair else { return Tm::Error };
    while let Some(p) = parts.pop() {
        out = Tm::TyConApp(pair, vec![p, out]);
    }
    out
}

/// The tuple of these values, of these types (one each): `()`, the value,
/// or `Pair`s nested to the right.
pub fn tuple_tm(g: &Globals, tys: Vec<Tm>, mut parts: Vec<Tm>) -> Tm {
    let Some(mut out) = parts.pop() else { return unit_tm(g) };
    let Some(pair) = g.well_known.pair_con else { return Tm::Error };
    let mut rest_ty = tys.last().cloned().unwrap_or(Tm::Error);
    let mut k = parts.len();
    while let Some(p) = parts.pop() {
        let t = tys.get(k - 1).cloned().unwrap_or(Tm::Error);
        out = Tm::ConApp(pair, vec![t.clone(), rest_ty.clone(), p, out]);
        rest_ty = Tm::TyConApp(g.well_known.pair.expect("Pair's type"), vec![t, rest_ty]);
        k -= 1;
    }
    out
}

/// A tuple term taken apart into `n` parts, as `tuple_ty_split`.
pub fn tuple_tm_split<'a>(g: &Globals, t: &'a Tm, n: usize) -> Option<Vec<&'a Tm>> {
    let mut out = Vec::with_capacity(n);
    let mut rest = t;
    while out.len() + 1 < n {
        match rest {
            Tm::TyConApp(id, args) if Some(*id) == g.well_known.pair && args.len() == 2 => {
                out.push(&args[0]);
                rest = &args[1];
            }
            Tm::ConApp(c, args) if Some(*c) == g.well_known.pair_con && args.len() == 4 => {
                out.push(&args[2]);
                rest = &args[3];
            }
            _ => return None,
        }
    }
    out.push(rest);
    Some(out)
}

/// Part `k` of a tuple (§9.5), `x`'s `second` `k` times then its `first`;
/// with `last`, the parts from `k` on (`second` `k` times).
pub fn tuple_proj(g: &Globals, x: Tm, k: usize, last: bool) -> Tm {
    let Some(pair) = g.well_known.pair_con else { return Tm::Error };
    let mut t = x;
    for _ in 0..k {
        t = Tm::Field(Rc::new(t), pair, 1, Pos::NONE);
    }
    if !last {
        t = Tm::Field(Rc::new(t), pair, 0, Pos::NONE);
    }
    t
}

/// A tuple term's parts, as `tuple_ty_parts`: a `Pair` type or value
/// applied, its last part taken apart in turn; `None` for another term.
pub fn tuple_tm_parts<'a>(g: &Globals, t: &'a Tm) -> Option<Vec<&'a Tm>> {
    let pair = |t: &'a Tm| match t {
        Tm::TyConApp(id, args) if Some(*id) == g.well_known.pair && args.len() == 2 => Some((&args[0], &args[1])),
        Tm::ConApp(c, args) if Some(*c) == g.well_known.pair_con && args.len() == 4 => Some((&args[2], &args[3])),
        _ => None,
    };
    let (first, mut rest) = pair(t)?;
    let mut out = vec![first];
    while let Some((a, b)) = pair(rest) {
        out.push(a);
        rest = b;
    }
    out.push(rest);
    Some(out)
}

/// The tuple of these values, as `tuple_tm`, their types not known: a
/// known value's, whose types are placeholders, as a constructor's are
/// (`known_open`).
pub fn tuple_val(g: &Globals, mut parts: Vec<Val>) -> Val {
    let Some(mut out) = parts.pop() else { return unit_val(g) };
    let Some(pair) = g.well_known.pair_con else { return Val::Error };
    while let Some(p) = parts.pop() {
        out = Val::Con(pair, Rc::from(vec![Val::Univ(0), Val::Univ(0), p, out]));
    }
    out
}

// A projection or a field read doesn't unfold what it reads: a call's
// result stays a call until something needs its value (`force`, which
// unfolds the head and reads the field then). Reading a field of
// `wrap (build 4000 [])` must not run `build` while checking. A field that
// holds a type is read at once: it is a type checking needs (a class's type
// from its instance's dictionary, `Seq.Elem String` is `Char`).

pub fn field(g: &Globals, v: Val, c: ConId, i: usize) -> Val {
    match force_meta(g, v) {
        // A string literal's bytes (#170).
        Val::Lit(Lit::Str(s)) if Some(g.cons[c.0 as usize].ty) == g.well_known.string => Val::Lit(Lit::Bytes(Rc::from(s.as_bytes()))),
        Val::Con(_, args) => {
            let np = g.arity_ty(g.cons[c.0 as usize].ty);
            args.get(np + i).cloned().unwrap_or(Val::Error)
        }
        v @ Val::Neutral(..) if g.is_type_field(c, i) => match force(g, v.clone()) {
            f @ (Val::Con(..) | Val::Lit(_)) => field(g, f, c, i),
            f @ Val::Neutral(..) => match stuck_base(g, v, f) {
                Val::Neutral(h, sp) => match class_type_eq(g, &h, &sp, c, i) {
                    Some(v) => v,
                    None => with_elim(h, sp, Elim::Field(c, i)),
                },
                _ => Val::Error,
            },
            _ => Val::Error,
        },
        Val::Neutral(h, sp) => with_elim(h, sp, Elim::Field(c, i)),
        _ => Val::Error,
    }
}

// A `match` doesn't unfold its scrutinee either: on a constructor or a
// literal it takes its branch at once; on anything else it is stuck until
// something needs its value (`force`, which unfolds the scrutinee's head
// and takes the branch then). Binding `let b = if walk n == 0 then …`
// must not run `walk` while checking unless a type needs `b`.

fn case(g: &Globals, v: Val, c: Rc<CaseTm>, env: Env) -> Val {
    match force_meta(g, v) {
        Val::Con(id, args) => {
            for (cid, n, body) in &c.branches {
                if *cid == id {
                    let fields = &args[args.len() - n..];
                    let mut e = env.clone();
                    e.extend(fields.iter().cloned());
                    return eval(g, &e, body);
                }
            }
            match &c.default {
                Some(d) => eval(g, &env, d),
                None => Val::Error,
            }
        }
        Val::Lit(l) => {
            for (lit, body) in &c.lits {
                if *lit == l {
                    return eval(g, &env, body);
                }
            }
            // A string literal matched as `String b`: its bytes (#170).
            if let Lit::Str(s) = &l {
                if let Some((_, n, body)) = c.branches.iter().find(|(cid, _, _)| Some(g.cons[cid.0 as usize].ty) == g.well_known.string) {
                    let mut e = env.clone();
                    e.extend(std::iter::repeat_n(Val::Lit(Lit::Bytes(Rc::from(s.as_bytes()))), *n));
                    return eval(g, &e, body);
                }
            }
            match &c.default {
                Some(d) => eval(g, &env, d),
                None => Val::Error,
            }
        }
        Val::Neutral(h, sp) => with_elim(h, sp, Elim::Case(c, env)),
        _ => Val::Error,
    }
}

fn num(v: &Val) -> Option<i128> {
    match v {
        Val::Lit(Lit::Num(n)) => Some(*n),
        _ => None,
    }
}

/// Structural equality of closed values; None if it can't be decided yet.
/// `forcing`: unfold what is compared (`unfold`, where a value is asked
/// for); else only what is already a value is compared (`eval`), so `==`
/// on a call stays stuck until something needs its value.
fn val_eq(g: &Globals, a: &Val, b: &Val, forcing: bool) -> Option<bool> {
    if let (Val::Known(x), Val::Known(y)) = (a, b) {
        return Some(x.same(y));
    }
    let look = |v: &Val| if forcing { force(g, v.clone()) } else { force_meta(g, v.clone()) };
    match (look(a), look(b)) {
        (Val::Lit(x), Val::Lit(y)) => Some(x == y),
        (Val::Con(c1, a1), Val::Con(c2, a2)) => {
            if c1 != c2 {
                return Some(false);
            }
            let np = g.arity_ty(g.cons[c1.0 as usize].ty);
            for (x, y) in a1[np..].iter().zip(&a2[np..]) {
                match val_eq(g, x, y, forcing) {
                    Some(true) => {}
                    other => return other,
                }
            }
            Some(true)
        }
        _ => None,
    }
}

/// Apply a primitive. Like a definition, it does not unfold its arguments:
/// if they are not already values it stays stuck, and `unfold` evaluates
/// it further only when conversion checking needs to.
fn prim(g: &Globals, p: &Prim, orig: Vec<Val>) -> Val {
    let args: Vec<Val> = orig.into_iter().map(|a| force_meta(g, a)).collect();
    match prim_value(g, p, &args, false) {
        Some(v) => v,
        None => Val::Neutral(Head::Prim(p.clone(), args.into()), Rc::new(Vec::new())),
    }
}

/// An integer value's literal as a `BigInt`: arithmetic's slow path, when
/// an operand is `Big` or the `i128` result would overflow.
fn big(v: &Val) -> Option<BigInt> {
    match v {
        Val::Lit(l) => l.as_int(),
        _ => None,
    }
}

/// A known size's parts and numbers (§5.3), which order it.
fn size_known(v: &Val) -> Option<(BigInt, BigInt)> {
    let Val::Known(k) = v else { return None };
    let crate::known::Node::Size(xs) = k.node() else { return None };
    let part = |i: usize| k.at(xs[i]).lit().and_then(|l| l.as_int());
    Some((part(0)?, part(1)?))
}

/// `forcing`: as `val_eq`'s.
fn prim_value(g: &Globals, p: &Prim, args: &[Val], forcing: bool) -> Option<Val> {
    let n2 = || Some((num(&args[0])?, num(&args[1])?));
    let b2 = || Some((big(&args[0])?, big(&args[1])?));
    let lit = |n: BigInt| Val::Lit(Lit::int(n));
    // `i128` arithmetic, or `BigInt` arithmetic where that overflows.
    let arith = |fast: fn(i128, i128) -> Option<i128>, slow: fn(BigInt, BigInt) -> Option<BigInt>| match n2() {
        Some((a, b)) => match fast(a, b) {
            Some(n) => Some(Val::Lit(Lit::Num(n))),
            None => slow(a.into(), b.into()).map(lit),
        },
        None => b2().and_then(|(a, b)| slow(a, b)).map(lit),
    };
    let order = || match n2() {
        Some((a, b)) => Some(a.cmp(&b)),
        None => b2().map(|(a, b)| a.cmp(&b)).or_else(|| Some(size_known(&args[0])?.cmp(&size_known(&args[1])?))),
    };
    let cmp = |f: fn(std::cmp::Ordering) -> bool| order().map(|o| g.bool_val(f(o)));
    let r = match p {
        Prim::Add => arith(|a, b| a.checked_add(b), |a, b| Some(a + b)),
        // `Sub` carries its operand type: on `Nat`, `a - b` with `a < b` has no value (stuck).
        Prim::Sub => {
            let on_nat = args.get(2).is_some_and(|t| is_nat(g, t));
            match order() {
                Some(std::cmp::Ordering::Less) if on_nat => None,
                _ => arith(|a, b| a.checked_sub(b), |a, b| Some(a - b)),
            }
        }
        Prim::Mul => arith(|a, b| a.checked_mul(b), |a, b| Some(a * b)),
        Prim::Div => arith(|a, b| a.checked_div_euclid(b), |a, b| (!b.is_zero()).then(|| a.div_euclid(&b))),
        Prim::Rem => arith(|a, b| a.checked_rem_euclid(b), |a, b| (!b.is_zero()).then(|| a.rem_euclid(&b))),
        Prim::Neg => match num(&args[0]) {
            Some(a) => Some(a.checked_neg().map_or_else(|| lit(-BigInt::from(a)), |n| Val::Lit(Lit::Num(n)))),
            None => big(&args[0]).map(|a| lit(-a)),
        },
        Prim::Lt => cmp(|o| o.is_lt()),
        Prim::Le => cmp(|o| o.is_le()),
        Prim::Gt => cmp(|o| o.is_gt()),
        Prim::Ge => cmp(|o| o.is_ge()),
        Prim::Eq => val_eq(g, &args[0], &args[1], forcing).map(|b| g.bool_val(b)),
        Prim::Ne => val_eq(g, &args[0], &args[1], forcing).map(|b| g.bool_val(!b)),
        Prim::Concat => match (&args[0], &args[1]) {
            (Val::Lit(Lit::Str(a)), Val::Lit(Lit::Str(b))) => Some(Val::Lit(Lit::Str(Rc::from(format!("{a}{b}"))))),
            (Val::Lit(Lit::Bytes(a)), Val::Lit(Lit::Bytes(b))) => {
                Some(Val::Lit(Lit::Bytes(a.iter().chain(b.iter()).copied().collect())))
            }
            _ => None,
        },
        Prim::Len => match &args[0] {
            Val::Lit(Lit::Bytes(b)) => Some(Val::Lit(Lit::Num(b.len() as i128))),
            Val::Lit(Lit::Str(s)) => Some(Val::Lit(Lit::Num(s.chars().count() as i128))),
            _ => None,
        },
        Prim::Index => match (&args[0], num(&args[1])) {
            (Val::Lit(Lit::Bytes(b)), Some(i)) if i >= 0 && (i as usize) < b.len() => {
                Some(Val::Lit(Lit::Num(b[i as usize] as i128)))
            }
            _ => None,
        },
        Prim::Par => Some(args[0].clone()),
        Prim::Have => Some(args[1].clone()),
        _ => None,
    };
    r
}

// ── quoting ──────────────────────────────────────────────────────────────────

pub fn quote(g: &Globals, l: usize, v: &Val) -> Tm {
    quote_by(g, l, v, &|_: &Val| None)
}

/// Where values are held, for `quote_by`.
pub trait Holds {
    /// The level of a local holding `v` itself.
    fn whole(&self, v: &Val) -> Option<usize>;
    /// The longest proper prefix of the application of `h` to `sp` that a
    /// local holds: its level and the prefix's length. A field read of a
    /// local (`a1.count`) is the local's value with more eliminations, a
    /// new value, but what it is made of is the local's.
    fn part(&self, _h: &Head, _sp: &[Elim]) -> Option<(usize, usize)> {
        None
    }
}

impl<F: Fn(&Val) -> Option<usize>> Holds for F {
    fn whole(&self, v: &Val) -> Option<usize> {
        self(v)
    }
}

/// What a value is, for telling whether a local holds part of an
/// application (`spine_idents`): the node it shares (`shared_node`), or a
/// variable, definition, meta or literal; an elimination's projection or
/// field.
#[derive(Clone, Debug, PartialEq)]
pub enum Ident {
    Node(usize),
    Var(usize),
    Def(DefId),
    Meta(MetaId),
    Lit(Lit),
    Field(ConId, usize),
}

impl std::hash::Hash for Ident {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        std::mem::discriminant(self).hash(h);
        match self {
            Ident::Node(n) | Ident::Var(n) => n.hash(h),
            Ident::Def(d) => d.hash(h),
            Ident::Meta(m) => m.hash(h),
            // Told apart by `==`.
            Ident::Lit(_) => {}
            Ident::Field(c, i) => (c, i).hash(h),
        }
    }
}

fn val_ident(v: &Val) -> Option<Ident> {
    if let Some(n) = shared_node(v) {
        return Some(Ident::Node(n));
    }
    match v {
        Val::Neutral(Head::Var(x), _) => Some(Ident::Var(*x)),
        Val::Neutral(Head::Def(d), _) => Some(Ident::Def(*d)),
        Val::Neutral(Head::Meta(m), _) => Some(Ident::Meta(*m)),
        Val::Lit(l) => Some(Ident::Lit(l.clone())),
        _ => None,
    }
}

/// The application of `h` to `sp`, as far as each part has an `Ident`:
/// the head's, then each elimination's. Two applications whose idents
/// are equal are the same value (a copy of each part).
pub fn spine_idents(h: &Head, sp: &[Elim]) -> Vec<Ident> {
    let head = match h {
        Head::Var(x) => Ident::Var(*x),
        Head::Def(d) => Ident::Def(*d),
        Head::Meta(m) => Ident::Meta(*m),
        Head::Prim(_, args) if !args.is_empty() => Ident::Node(Rc::as_ptr(args) as *const u8 as usize),
        Head::Prim(..) => return Vec::new(),
    };
    let mut out = vec![head];
    for e in sp {
        let id = match e {
            Elim::App(a, _) => val_ident(a),
            Elim::Field(c, i) => Some(Ident::Field(*c, *i)),
            Elim::Case(..) => None,
        };
        match id {
            Some(id) => out.push(id),
            None => break,
        }
    }
    out
}

/// Where a value is held, for `quote_by`: the identity of the node a copy
/// of it shares, for a value made of others (an application, a stuck
/// primitive, a constructor or tuple with fields). A copy of a value (a
/// local's, read by a variable) shares its node, so the identity says it is
/// the same value without looking at it.
pub fn shared_node(v: &Val) -> Option<usize> {
    match v {
        Val::Neutral(_, sp) if !sp.is_empty() => Some(Rc::as_ptr(sp) as usize),
        Val::Neutral(Head::Prim(_, args), _) if !args.is_empty() => Some(Rc::as_ptr(args) as *const u8 as usize),
        Val::TyCon(_, xs) | Val::Con(_, xs) if !xs.is_empty() => Some(Rc::as_ptr(xs) as *const u8 as usize),
        _ => None,
    }
}

/// The key of an application a local holds (`LetHolds`, `Cx`'s): the hash
/// of its idents (`spine_idents`), if each of its parts has one.
pub fn app_key(v: &Val) -> Option<u64> {
    use std::hash::{Hash, Hasher};
    let Val::Neutral(h, sp) = v else { return None };
    let ids = spine_idents(h, sp);
    if sp.is_empty() || ids.len() != sp.len() + 1 {
        return None;
    }
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    for id in &ids {
        id.hash(&mut hasher);
    }
    Some(hasher.finish())
}

/// The innermost local holding the longest proper prefix of the
/// application of `h` to `sp` (a copy of each of its parts), with the
/// prefix's length; not one holding `own`. `holding` gives the levels of
/// the locals holding an application by its key (`app_key`), outermost
/// first; `value` a local's value.
pub fn held_prefix<'v, I: DoubleEndedIterator<Item = usize>>(
    h: &Head,
    sp: &[Elim],
    own: Option<usize>,
    holding: impl Fn(u64) -> I,
    value: impl Fn(usize) -> &'v Val,
) -> Option<(usize, usize)> {
    use std::hash::{Hash, Hasher};
    let ids = spine_idents(h, sp);
    // `ids[..=k]` is the application to `sp[..k]`.
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    let mut keys = Vec::new();
    for id in ids.iter().take(sp.len()) {
        id.hash(&mut hasher);
        keys.push(hasher.finish());
    }
    (1..keys.len()).rev().find_map(|k| {
        holding(keys[k])
            .rev()
            .find(|&l| match value(l) {
                v @ Val::Neutral(h2, sp2) => sp2.len() == k && (own.is_none() || shared_node(v) != own) && spine_idents(h2, sp2) == ids[..=k],
                _ => false,
            })
            .map(|l| (l, k))
    })
}

/// The values a context's `let`s hold, for `quote_by`: each as its local,
/// so a chain of `let`s, each made of the one before, is quoted as big as
/// it is written, not with every earlier `let`'s value again at each use.
#[derive(Default)]
pub struct LetHolds {
    holding: std::collections::HashMap<usize, Vec<usize>>,
    holding_apps: std::collections::HashMap<u64, Vec<usize>>,
    /// Each local's value (`Error` for a local that holds none).
    values: Vec<Val>,
}

impl LetHolds {
    /// The local at `level` (each added after the ones before it) holds `v`.
    pub fn add(&mut self, level: usize, v: &Val) {
        if let Some(k) = shared_node(v) {
            self.holding.entry(k).or_default().push(level);
        }
        if let Some(k) = app_key(v) {
            self.holding_apps.entry(k).or_default().push(level);
        }
        if self.values.len() <= level {
            self.values.resize(level + 1, Val::Error);
        }
        self.values[level] = v.clone();
    }

    /// Whether the local at `level` holds a value (`add`).
    pub fn holds(&self, level: usize) -> bool {
        self.values.get(level).is_some_and(|v| !matches!(v, Val::Error))
    }
}

impl Holds for LetHolds {
    fn whole(&self, v: &Val) -> Option<usize> {
        self.holding.get(&shared_node(v)?)?.last().copied()
    }
    fn part(&self, h: &Head, sp: &[Elim]) -> Option<(usize, usize)> {
        held_prefix(h, sp, None, |k| self.holding_apps.get(&k).into_iter().flatten().copied(), |l| &self.values[l])
    }
}

/// `LetHolds`, but not a local holding `own` (a value shown as what it is,
/// even if a `let` holds it).
struct HoldsBut<'a> {
    holds: &'a LetHolds,
    own: Option<usize>,
}

impl Holds for HoldsBut<'_> {
    fn whole(&self, v: &Val) -> Option<usize> {
        let k = shared_node(v)?;
        if Some(k) == self.own {
            return None;
        }
        self.holds.holding.get(&k)?.last().copied()
    }
    fn part(&self, h: &Head, sp: &[Elim]) -> Option<(usize, usize)> {
        held_prefix(h, sp, self.own, |k| self.holds.holding_apps.get(&k).into_iter().flatten().copied(), |l| &self.holds.values[l])
    }
}

/// `v` quoted at level `l`, each value a `let` of `holds` holds in it as
/// that local, but `v` itself as it is.
pub fn quote_held_in(g: &Globals, l: usize, v: &Val, holds: &LetHolds) -> Tm {
    quote_by(g, l, v, &HoldsBut { holds, own: shared_node(v) })
}

/// `quote`, where a value `held` gives a level for (a local holding it) is
/// that local: a `let`'s value is its name, not the whole value again.
pub fn quote_by<H: Holds>(g: &Globals, l: usize, v: &Val, held: &H) -> Tm {
    if let Some(x) = held.whole(v).filter(|x| *x < l) {
        return Tm::Var(l - x - 1);
    }
    if let Val::Known(k) = v {
        return Tm::Known(k.clone());
    }
    match force_meta(g, v.clone()) {
        Val::Neutral(h, sp) => {
            let (mut t, from) = match held.part(&h, &sp).filter(|(x, _)| *x < l) {
                Some((x, k)) => (Tm::Var(l - x - 1), k),
                None => match h {
                    Head::Var(x) => (Tm::Var(l - x - 1), 0),
                    Head::Meta(m) => (Tm::Meta(m), 0),
                    Head::Def(d) => (Tm::Def(d), 0),
                    Head::Prim(p, args) => (Tm::PrimApp(p, args.iter().map(|a| quote_by(g, l, a, held)).collect(), crate::core::Pos::NONE), 0),
                },
            };
            for e in sp[from..].iter() {
                t = match e {
                    Elim::App(a, i) => Tm::App(Rc::new(t), Rc::new(quote_by(g, l, a, held)), *i, Mult::Many, Pos::NONE),
                    Elim::Field(c, i) => Tm::Field(Rc::new(t), *c, *i, Pos::NONE),
                    Elim::Case(c, env) => Tm::Case(Rc::new(t), quote_case(g, l, c, env, held)),
                };
            }
            t
        }
        Val::Lam(x, m, i, c) => Tm::Lam(x, m, i, Rc::new(quote_by(g, l + 1, &apply_closure(g, &c, Val::var(l)), held))),
        Val::Pi(x, m, i, a, c, o) => Tm::Pi(
            x,
            m,
            i,
            Rc::new(quote_by(g, l, &a, held)),
            Rc::new(quote_by(g, l + 1, &apply_closure(g, &c, Val::var(l)), held)),
            o,
        ),
        Val::Univ(u) => Tm::Univ(u),
        Val::TyCon(t, args) => Tm::TyConApp(t, args.iter().map(|a| quote_by(g, l, a, held)).collect()),
        Val::Con(c, args) => Tm::ConApp(c, args.iter().map(|a| quote_by(g, l, a, held)).collect()),
        Val::Lit(x) => Tm::Lit(x),
        Val::Known(k) => Tm::Known(k),
        Val::Error => Tm::Error,
    }
}

fn quote_case<H: Holds>(g: &Globals, l: usize, c: &Rc<CaseTm>, env: &Env, held: &H) -> Rc<CaseTm> {
    let qb = |n: usize, body: &Tm| {
        let mut e = env.clone();
        for k in 0..n {
            e.push(Val::var(l + k));
        }
        quote_by(g, l + n, &eval(g, &e, body), held)
    };
    Rc::new(CaseTm {
        branches: c.branches.iter().map(|(cid, n, b)| (*cid, *n, qb(*n, b))).collect(),
        lits: c.lits.iter().map(|(lit, b)| (lit.clone(), qb(0, b))).collect(),
        default: c.default.as_ref().map(|b| qb(0, b)),
        moot: Vec::new(),
        arms: Vec::new(),
        names: c.names.clone(),
    })
}

// ── unification ──────────────────────────────────────────────────────────────

/// Why unification failed, where a message can say more than "mismatch".
#[derive(Debug, Clone, Copy)]
pub enum UnifyError {
    Mismatch,
    /// `?f x` against a type that isn't a type constructor applied to a
    /// type (`Int`), #627.
    NotApplied(MetaId),
}

/// What an unknown stands for (#627): the implicit parameter `name` of
/// `owner`, a meta applied to `spine` locals first.
#[derive(Debug, Clone)]
pub struct MetaOrigin {
    pub name: Name,
    pub owner: Option<Marked>,
    /// The use it was made at: its module, and where the name used is.
    pub at: Option<(Name, u32)>,
    pub spine: usize,
    /// Its parameter is a type (`a~Type`) or a type constructor (arity > 0).
    pub is_type: bool,
    pub arity: usize,
}

struct PartialRenaming {
    dom: usize,
    cod: usize,
    ren: HashMap<usize, usize>,
}

fn invert(g: &Globals, gamma: usize, sp: &[Elim]) -> Result<(PartialRenaming, Vec<Icit>), UnifyError> {
    let mut ren = HashMap::new();
    let mut icits = Vec::new();
    // A variable given twice (`?m x x`, a lambda's result type applied to a
    // variable already in its context) can't be told apart in the
    // solution: it is left out of the renaming, so a solution that doesn't
    // mention it (`Int`) is found and one that does fails as out of scope.
    let mut twice = std::collections::HashSet::new();
    for (dom, e) in sp.iter().enumerate() {
        match e {
            Elim::App(a, i) => match force(g, a.clone()) {
                Val::Neutral(Head::Var(x), s) if s.is_empty() => {
                    if ren.insert(x, dom).is_some() {
                        twice.insert(x);
                    }
                    icits.push(*i);
                }
                _ => return Err(UnifyError::Mismatch),
            },
            _ => return Err(UnifyError::Mismatch),
        }
    }
    for x in twice {
        ren.remove(&x);
    }
    Ok((PartialRenaming { dom: sp.len(), cod: gamma, ren }, icits))
}

fn lift(p: &PartialRenaming) -> PartialRenaming {
    let mut ren = p.ren.clone();
    ren.insert(p.cod, p.dom);
    PartialRenaming { dom: p.dom + 1, cod: p.cod + 1, ren }
}

fn rename(g: &Globals, m: MetaId, p: &PartialRenaming, v: &Val) -> Result<Tm, UnifyError> {
    let go_sp = |t: Tm, sp: &Rc<Vec<Elim>>| -> Result<Tm, UnifyError> {
        let mut t = t;
        for e in sp.iter() {
            t = match e {
                Elim::App(a, i) => Tm::App(Rc::new(t), Rc::new(rename(g, m, p, a)?), *i, Mult::Many, Pos::NONE),
                Elim::Field(c, i) => Tm::Field(Rc::new(t), *c, *i, Pos::NONE),
                Elim::Case(c, env) => Tm::Case(Rc::new(t), rename_case(g, m, p, c, env)?),
            };
        }
        Ok(t)
    };
    // Closed: as it is.
    if let Val::Known(k) = v {
        return Ok(Tm::Known(k.clone()));
    }
    match force_meta(g, v.clone()) {
        Val::Neutral(Head::Meta(m2), sp) => {
            if m2 == m {
                return Err(UnifyError::Mismatch); // occurs check
            }
            match prune(g, m2, &sp, p) {
                Some(m3) => go_sp(Tm::Meta(m3.0), &Rc::new(m3.1)),
                None => go_sp(Tm::Meta(m2), &sp),
            }
        }
        Val::Neutral(Head::Var(x), sp) => match p.ren.get(&x) {
            Some(x2) => go_sp(Tm::Var(p.dom - x2 - 1), &sp),
            None => Err(UnifyError::Mismatch), // scope error
        },
        Val::Neutral(Head::Def(d), sp) => go_sp(Tm::Def(d), &sp),
        Val::Neutral(Head::Prim(pr, args), sp) => {
            let args = args.iter().map(|a| rename(g, m, p, a)).collect::<Result<Vec<_>, _>>()?;
            go_sp(Tm::PrimApp(pr, args, Pos::NONE), &sp)
        }
        Val::Lam(x, mu, i, c) => Ok(Tm::Lam(
            x,
            mu,
            i,
            Rc::new(rename(g, m, &lift(p), &apply_closure(g, &c, Val::var(p.cod)))?),
        )),
        Val::Pi(x, mu, i, a, c, o) => Ok(Tm::Pi(
            x,
            mu,
            i,
            Rc::new(rename(g, m, p, &a)?),
            Rc::new(rename(g, m, &lift(p), &apply_closure(g, &c, Val::var(p.cod)))?),
            o,
        )),
        Val::Univ(u) => Ok(Tm::Univ(u)),
        Val::TyCon(t, args) => {
            Ok(Tm::TyConApp(t, args.iter().map(|a| rename(g, m, p, a)).collect::<Result<_, _>>()?))
        }
        Val::Con(c, args) => Ok(Tm::ConApp(c, args.iter().map(|a| rename(g, m, p, a)).collect::<Result<_, _>>()?)),
        Val::Lit(l) => Ok(Tm::Lit(l)),
        Val::Known(k) => Ok(Tm::Known(k)),
        Val::Error => Ok(Tm::Error),
    }
}

/// Pruning: `?m2 x y`, where `y` is out of the solution's scope, can only
/// not depend on `y`. So `?m2 := λx y. ?m3 x`, and the solution mentions
/// `?m3 x` (an unknown made inside a `match` arm, in a type the `match`
/// has outside it). An argument that isn't a variable is kept: `?m2 x y
/// Unit`, an arm's unknown type constructor applied to a type, is
/// `?m3 x Unit`. `None` when every variable is in scope, or the spine
/// isn't all arguments, or an argument that isn't a variable mentions one
/// out of scope (then nothing is pruned).
fn prune(g: &Globals, m2: MetaId, sp: &[Elim], p: &PartialRenaming) -> Option<(MetaId, Vec<Elim>)> {
    let mut keep = Vec::new();
    for e in sp {
        match e {
            Elim::App(a, i) => match force(g, a.clone()) {
                Val::Neutral(Head::Var(x), s) if s.is_empty() => keep.push((p.ren.contains_key(&x), *i, a.clone())),
                // Kept only if it is in scope itself: otherwise nothing
                // can be solved, so nothing is pruned.
                _ => {
                    let mut fv = std::collections::BTreeSet::new();
                    free_vars(&quote(g, p.cod, a), 0, &mut fv);
                    if !fv.iter().all(|x| p.ren.contains_key(&(p.cod - 1 - x))) {
                        return None;
                    }
                    keep.push((true, *i, a.clone()))
                }
            },
            _ => return None,
        }
    }
    if keep.iter().all(|k| k.0) {
        return None;
    }
    let m3 = g.fresh_meta();
    let origin = g.meta_origins.borrow().get(&m2).cloned();
    if let Some(o) = origin {
        let spine = keep.iter().filter(|k| k.0).count();
        g.meta_origins.borrow_mut().insert(m3, MetaOrigin { spine, ..o });
    }
    let n = keep.len();
    let mut t = Tm::Meta(m3);
    for (k, (kept, i, _)) in keep.iter().enumerate() {
        if *kept {
            t = Tm::App(Rc::new(t), Rc::new(Tm::Var(n - 1 - k)), *i, Mult::Many, Pos::NONE);
        }
    }
    for (k, (_, i, _)) in keep.iter().enumerate().rev() {
        t = Tm::Lam(binder_name(k), Mult::Many, *i, Rc::new(t));
    }
    let sol = eval(g, &crate::core::Env::new(), &t);
    g.set_meta(m2, sol);
    Some((m3, keep.into_iter().filter(|k| k.0).map(|k| Elim::App(k.2, k.1)).collect()))
}

/// An unknown whose spine mentions variables at or above `outer` (a
/// lambda's parameters, for its inferred result type) solved by one that
/// doesn't, when the spine is all arguments: the result type then can't
/// depend on the parameters, so the lambda can be applied to anything,
/// not only to distinct variables. `v` is over `l` variables, its spine's
/// arguments that aren't variables too.
pub fn strengthen(g: &Globals, v: &Val, outer: usize, l: usize) -> Val {
    let v = force_meta(g, v.clone());
    if let Val::Neutral(Head::Meta(m), sp) = &v {
        let ren: HashMap<usize, usize> = (0..outer).map(|x| (x, x)).collect();
        let p = PartialRenaming { dom: outer, cod: l, ren };
        if prune(g, *m, sp, &p).is_some() {
            return force_meta(g, v.clone());
        }
    }
    v
}

/// Each unsolved unknown in `t` (a term over `l` variables) applied to the
/// variable at level `x` solved by one that isn't, when its spine is all
/// arguments: what `t` says can then no longer depend on `x` through an
/// unknown that nothing determined (an implicit argument a function type's
/// predicate left open must not make it look like a postcondition, #576).
pub fn forget_var(g: &Globals, l: usize, t: &Tm, x: usize) {
    if let Tm::Meta(m) = t.head() {
        if g.meta(*m).is_none() {
            let env = (0..l).map(Val::var).collect::<crate::core::Env>();
            if let Val::Neutral(Head::Meta(m), sp) = force_meta(g, eval(g, &env, t)) {
                let ren: HashMap<usize, usize> = (0..l).filter(|y| *y != x).map(|y| (y, y)).collect();
                prune(g, m, &sp, &PartialRenaming { dom: l, cod: l, ren });
            }
        }
    }
    t.each_sub(|s, n| forget_var(g, l + n, s, x));
}

fn rename_case(g: &Globals, m: MetaId, p: &PartialRenaming, c: &Rc<CaseTm>, env: &Env) -> Result<Rc<CaseTm>, UnifyError> {
    let rb = |n: usize, body: &Tm| -> Result<Tm, UnifyError> {
        let mut e = env.clone();
        let mut pr = PartialRenaming { dom: p.dom, cod: p.cod, ren: p.ren.clone() };
        for _ in 0..n {
            e.push(Val::var(pr.cod));
            pr = lift(&pr);
        }
        rename(g, m, &pr, &eval(g, &e, body))
    };
    Ok(Rc::new(CaseTm {
        branches: c.branches.iter().map(|(cid, n, b)| Ok((*cid, *n, rb(*n, b)?))).collect::<Result<_, _>>()?,
        lits: c.lits.iter().map(|(lit, b)| Ok((lit.clone(), rb(0, b)?))).collect::<Result<_, _>>()?,
        default: c.default.as_ref().map(|b| rb(0, b)).transpose()?,
        moot: Vec::new(),
        arms: Vec::new(),
        names: c.names.clone(),
    }))
}

/// Solve `m`, applied to `sp`, again, as `rhs`: a type the branches of an
/// `if` or `match` share, made a function used exactly once by a later
/// branch (§8.4). Nothing has used the earlier solution but those branches.
pub fn resolve_meta(g: &Globals, gamma: usize, m: MetaId, sp: &[Elim], rhs: &Val) -> bool {
    solve(g, gamma, m, sp, rhs).is_ok()
}

fn solve(g: &Globals, gamma: usize, m: MetaId, sp: &[Elim], rhs: &Val) -> Result<(), UnifyError> {
    let (pren, icits) = invert(g, gamma, sp)?;
    let mut body = rename(g, m, &pren, rhs)?;
    // A type constructor found from an action run exactly once is `Io`'s:
    // `own` is the value's, not the monad's (§8.4).
    if let Tm::TyConApp(t, xs) = &body {
        if !icits.is_empty() && Some(*t) == g.well_known.io_once {
            body = Tm::TyConApp(g.well_known.io.unwrap_or(*t), xs.clone());
        }
    }
    let mut t = body;
    for (k, i) in icits.iter().enumerate().rev() {
        t = Tm::Lam(binder_name(k), Mult::Many, *i, Rc::new(t));
    }
    let sol = eval(g, &crate::core::Env::new(), &t);
    g.set_meta(m, sol);
    Ok(())
}

/// Solve again the unknown `ty` is (as it was made, `force_meta` not
/// applied), a type over the locals below `l`, by `with`: whether it could
/// be, which it can't by what it mustn't mention.
pub fn solve_again(g: &Globals, l: usize, ty: &Val, with: &Val) -> bool {
    matches!(ty, Val::Neutral(Head::Meta(m), sp) if solve(g, l, *m, sp, with).is_ok())
}

fn unify_sp(g: &Globals, l: usize, a: &[Elim], b: &[Elim]) -> Result<(), UnifyError> {
    if a.len() != b.len() {
        return Err(UnifyError::Mismatch);
    }
    for (x, y) in a.iter().zip(b) {
        match (x, y) {
            (Elim::App(u, _), Elim::App(v, _)) => unify(g, l, u, v)?,
            (Elim::Field(c1, i), Elim::Field(c2, j)) if c1 == c2 && i == j => {}
            (Elim::Case(c1, e1), Elim::Case(c2, e2)) => {
                let q1 = quote_case(g, l, c1, e1, &|_: &Val| None);
                let q2 = quote_case(g, l, c2, e2, &|_: &Val| None);
                if !tm_eq(&Tm::Case(Rc::new(Tm::Error), q1), &Tm::Case(Rc::new(Tm::Error), q2)) {
                    return Err(UnifyError::Mismatch);
                }
            }
            _ => return Err(UnifyError::Mismatch),
        }
    }
    Ok(())
}

/// Syntactic equality of quoted terms (used for stuck case trees).
pub fn tm_eq(a: &Tm, b: &Tm) -> bool {
    format!("{a:?}") == format!("{b:?}")
}

fn unify_many(g: &Globals, l: usize, a: &[Val], b: &[Val]) -> Result<(), UnifyError> {
    if a.len() != b.len() {
        return Err(UnifyError::Mismatch);
    }
    for (x, y) in a.iter().zip(b) {
        unify(g, l, x, y)?;
    }
    Ok(())
}

pub fn unify(g: &Globals, l: usize, a: &Val, b: &Val) -> Result<(), UnifyError> {
    // Two known values: equal or not, compared without recursion.
    if let (Val::Known(x), Val::Known(y)) = (a, b) {
        return if x.same(y) { Ok(()) } else { Err(UnifyError::Mismatch) };
    }
    let a = force_meta(g, a.clone());
    let b = force_meta(g, b.clone());
    let r = unify_whnf(g, l, &a, &b);
    if r.is_ok() {
        return r;
    }
    // A class's type with a base type, at a dictionary that is a variable
    // (#360), is a subtype of its base: compared as it, here, up to
    // refinement; which way a value may go is the refinements' check. Its
    // base is found before it is unfolded (`Encoding.Unit s` names `s`).
    let (abase, bbase) = (class_type_base(g, &a), class_type_base(g, &b));
    // A class's type at a known instance is the instance's type, taken
    // before the other side is unfolded: an unknown in it (`Seq.Elem (List
    // ?e)`) is then the type compared with (`Nat`), not its unfolding.
    if let Some(a2) = class_type_at(g, &a) {
        return unify(g, l, &a2, &b);
    }
    if let Some(b2) = class_type_at(g, &b) {
        return unify(g, l, &a, &b2);
    }
    // Retry after unfolding a definition at either head.
    if let Some(a2) = unfold(g, &a) {
        let r2 = unify(g, l, &a2, &b);
        return match (r2, abase) {
            (Err(_), Some(base)) => unify(g, l, &base, &b),
            (r2, _) => r2,
        };
    }
    if let Some(b2) = unfold(g, &b) {
        let r2 = unify(g, l, &a, &b2);
        return match (r2, bbase) {
            (Err(_), Some(base)) => unify(g, l, &a, &base),
            (r2, _) => r2,
        };
    }
    if let Some(a2) = abase {
        return unify(g, l, &a2, &b);
    }
    if let Some(b2) = bbase {
        return unify(g, l, &a, &b2);
    }
    // A sequence not decided yet and a type that can't be computed (a type
    // parameter): it is of that type, whose clause says how it is built
    // (`Elab::decide_sequences`, which compares its elements).
    let r2 = match (undecided(g, &a), undecided(g, &b)) {
        (Some((kind, _)), None) => kind_is(g, l, &kind, &b),
        (None, Some((kind, _))) => kind_is(g, l, &kind, &a),
        _ => None,
    };
    r2.unwrap_or(r)
}

/// The kind of a sequence not decided yet, one of type `ty` whatever its
/// elements: `None` for what no sequence is.
fn kind_is(g: &Globals, l: usize, kind: &Val, ty: &Val) -> Option<Result<(), UnifyError>> {
    if !matches!(ty, Val::Neutral(..) | Val::TyCon(..)) {
        return None;
    }
    let env = (0..l).map(Val::var).collect::<Env>();
    let f = eval(g, &env, &Tm::Lam(Rc::from("_"), Mult::Many, Icit::Expl, Rc::new(quote(g, l + 1, ty))));
    g.seq_decided.set(true);
    Some(set_kind(g, l, kind, &f))
}

/// Which sequence an undecided one's `kind` is: `f`. One made in a function
/// that is then applied to a value (`(\x -> [x]) 1`) is an unknown applied to
/// that value, which `f` doesn't depend on.
pub fn set_kind(g: &Globals, l: usize, kind: &Val, f: &Val) -> Result<(), UnifyError> {
    let Val::Neutral(Head::Meta(m), sp) = force_meta(g, kind.clone()) else { return unify(g, l, kind, f) };
    let variable = |a: &Val| matches!(force(g, a.clone()), Val::Neutral(Head::Var(_), s) if s.is_empty());
    let sp: Vec<Elim> = sp
        .iter()
        .enumerate()
        .map(|(k, e)| match e {
            // A variable of its own, far above any context.
            Elim::App(a, i) if !variable(a) => Elim::App(Val::var(usize::MAX / 2 + k), *i),
            e => e.clone(),
        })
        .collect();
    unify(g, l, &Val::Neutral(Head::Meta(m), Rc::new(sp)), f)
}

/// A sequence not decided yet, compared with type `t` applied to `args`:
/// it is one, if `t` can be built (§9.8).
fn unify_kind(g: &Globals, l: usize, (kind, elem): (&Val, &Val), t: TyId, args: &Rc<[Val]>) -> Result<(), UnifyError> {
    let ty = Val::TyCon(t, args.clone());
    if !g.builds.contains(&t) {
        return Err(UnifyError::Mismatch);
    }
    match g.build_param(t) {
        None => kind_is(g, l, kind, &ty).unwrap_or(Err(UnifyError::Mismatch)),
        Some(k) => {
            // `\y -> T … y …`, at level `l`.
            let ts: Vec<Tm> = args.iter().enumerate().map(|(j, a)| if j == k { Tm::Var(0) } else { quote(g, l + 1, a) }).collect();
            let env = (0..l).map(Val::var).collect::<Env>();
            let f = eval(g, &env, &Tm::Lam(Rc::from("y"), Mult::Many, Icit::Expl, Rc::new(Tm::TyConApp(t, ts))));
            g.seq_decided.set(true);
            set_kind(g, l, kind, &f)?;
            unify(g, l, elem, &args[k])
        }
    }
}

/// The base type of a class's type read from a dictionary that is a
/// variable (`Encoding.Unit s` in generic code, #360), if it has one: its
/// first base type, at the class's arguments and the dictionary. Read
/// from the dictionary alone (`$d.$Unit`), only a base type that doesn't
/// name the class's parameters is known.
pub fn class_type_base(g: &Globals, v: &Val) -> Option<Val> {
    if g.type_bases.is_empty() {
        return None;
    }
    let v = force_meta(g, v.clone());
    // `C.Name a {d}`.
    if let Val::Neutral(Head::Def(d), sp) = &v {
        let (c, i, n) = g.assoc_def(*d)?;
        if sp.len() != n + 1 {
            return None;
        }
        let args: Vec<Val> = sp.iter().map(|e| if let Elim::App(a, _) = e { Some(a.clone()) } else { None }).collect::<Option<_>>()?;
        if !matches!(force(g, args[n].clone()), Val::Neutral(Head::Var(_), _)) {
            return None;
        }
        let b = g.type_bases.get(&(c, i))?.first()?;
        return Some(eval(g, &crate::core::Env::from(args), b));
    }
    let Val::Neutral(Head::Var(h), sp) = force(g, v) else { return None };
    let Some(Elim::Field(c, i)) = sp.last() else { return None };
    let b = g.type_bases.get(&(*c, *i))?.first()?;
    // The class's other types it names, read from the dictionary.
    let b = &dict_fields(g, b);
    let mut fv = std::collections::BTreeSet::new();
    free_vars(b, 0, &mut fv);
    // Over the parameters, then the dictionary (index 0).
    if fv.iter().any(|&x| x > 0) {
        return None;
    }
    let n = g.arity_ty(g.cons[c.0 as usize].ty);
    let mut env: Vec<Val> = vec![Val::Error; n];
    env.push(Val::Neutral(Head::Var(h), Rc::new(sp[..sp.len() - 1].to_vec())));
    Some(eval(g, &crate::core::Env::from(env), b))
}

/// `t` with each of a class's types applied to its class's arguments and
/// a dictionary (`C.Unit s {d}`) read from the dictionary (`d.$Unit`): the
/// same type, known where only the dictionary is (#360).
fn dict_fields(g: &Globals, t: &Tm) -> Tm {
    let (h, args) = t.spine();
    if let Tm::Def(d) = h {
        if let Some((c, i, n)) = g.assoc_def(*d) {
            if args.len() == n + 1 {
                return Tm::Field(Rc::new(dict_fields(g, args[n])), c, i, Pos::NONE);
            }
        }
    }
    t.map_sub(|x, _| dict_fields(g, x))
}

/// Are `d s1` and `d s2` a class's type (`C.Name t {dict}`) at two
/// dictionaries, one of them an unknown not solved yet?
fn class_dicts_differ(g: &Globals, d: DefId, s1: &[Elim], s2: &[Elim]) -> bool {
    let Some((_, _, n)) = g.assoc_def(d) else { return false };
    let dict = |sp: &[Elim]| match sp.get(n) {
        Some(Elim::App(v, _)) if sp.len() == n + 1 => Some(force(g, v.clone())),
        _ => None,
    };
    let (Some(d1), Some(d2)) = (dict(s1), dict(s2)) else { return false };
    match (&d1, &d2) {
        (Val::Neutral(Head::Meta(m1), _), Val::Neutral(Head::Meta(m2), _)) if m1 == m2 => false,
        (Val::Neutral(Head::Meta(_), _), _) | (_, Val::Neutral(Head::Meta(_), _)) => true,
        _ => false,
    }
}

/// The unknowns in a term.
pub fn metas_in(t: &Tm, out: &mut std::collections::HashSet<MetaId>) {
    if let Tm::Meta(m) = t {
        out.insert(*m);
    }
    t.any_sub(|s, _| {
        metas_in(s, out);
        false
    });
}

fn unify_whnf(g: &Globals, l: usize, a: &Val, b: &Val) -> Result<(), UnifyError> {
    match (a, b) {
        (Val::Error, Val::Error) => Ok(()),
        // An error is any type: the unknowns it is compared with stay
        // unknown, because of it.
        (Val::Error, other) | (other, Val::Error) => {
            let mut out = g.errored.borrow_mut();
            metas_in(&zonk_metas(g, l, &quote(g, l, other)), &mut out);
            Ok(())
        }
        (Val::Lam(_, _, _, c1), Val::Lam(_, _, _, c2)) => {
            unify(g, l + 1, &apply_closure(g, c1, Val::var(l)), &apply_closure(g, c2, Val::var(l)))
        }
        (Val::Lam(_, _, i, c), other) | (other, Val::Lam(_, _, i, c)) => {
            let x = Val::var(l);
            let lhs = apply_closure(g, c, x.clone());
            let rhs = app(g, other.clone(), x, *i);
            unify(g, l + 1, &lhs, &rhs)
        }
        (Val::Pi(_, m1, i1, a1, c1, _), Val::Pi(_, m2, i2, a2, c2, _)) => {
            if i1 != i2 || m1 != m2 {
                return Err(UnifyError::Mismatch);
            }
            unify(g, l, a1, a2)?;
            unify(g, l + 1, &apply_closure(g, c1, Val::var(l)), &apply_closure(g, c2, Val::var(l)))
        }
        (Val::Univ(x), Val::Univ(y)) if x == y => Ok(()),
        // An action holding a resource is an action (`own (Io a)`, §8.4):
        // which one may be given where is the usage check's.
        (Val::TyCon(t1, a1), Val::TyCon(t2, a2)) if t1 != t2 && g.same_action(*t1, *t2) => unify_many(g, l, a1, a2),
        (Val::TyCon(t1, a1), Val::TyCon(t2, a2)) if t1 != t2 && Some(*t1) == g.well_known.undecided => unify_kind(g, l, (&a1[0], &a1[1]), *t2, a2),
        (Val::TyCon(t1, a1), Val::TyCon(t2, a2)) if t1 != t2 && Some(*t2) == g.well_known.undecided => unify_kind(g, l, (&a2[0], &a2[1]), *t1, a1),
        (Val::TyCon(t1, a1), Val::TyCon(t2, a2)) if t1 == t2 => {
            // A type's header's dictionaries (#385) are fixed by its other
            // arguments: one instance per class and types (coherence). Two
            // found differently (a clause's, an instance's) are the same
            // dictionary, so they are compared only to learn an unknown.
            let ti = &g.tys[t1.0 as usize];
            let n = ti.params.len() - ti.dicts;
            if ti.dicts == 0 || a1.len() != a2.len() || a1.len() <= n {
                return unify_many(g, l, a1, a2);
            }
            unify_many(g, l, &a1[..n], &a2[..n])?;
            for (x, y) in a1[n..].iter().zip(&a2[n..]) {
                let _ = unify(g, l, x, y);
            }
            Ok(())
        }
        (Val::Con(c1, a1), Val::Con(c2, a2)) if c1 == c2 => unify_many(g, l, a1, a2),
        (Val::Lit(x), Val::Lit(y)) if x == y => Ok(()),
        (Val::Neutral(Head::Meta(m1), s1), Val::Neutral(Head::Meta(m2), s2)) if m1 == m2 => unify_sp(g, l, s1, s2),
        (Val::Neutral(Head::Meta(m1), s1), Val::Neutral(Head::Meta(m2), s2)) => {
            // Solve the meta with the larger scope first; fall back to the other.
            let r = if s1.len() >= s2.len() {
                solve(g, l, *m1, s1, b).or_else(|_| solve(g, l, *m2, s2, a))
            } else {
                solve(g, l, *m2, s2, a).or_else(|_| solve(g, l, *m1, s1, b))
            };
            // Neither is a pattern (`?f ?a` and `?g Int`): compared part by
            // part, as an unknown applied to arguments is against any other
            // application.
            r.or_else(|e| first_order(g, l, *m1, s1, b).or_else(|| first_order(g, l, *m2, s2, a)).unwrap_or(Err(e)))
        }
        // A class's type at a dictionary not found yet (#133): it doesn't
        // tell which, so the comparison waits until it is found.
        (Val::Neutral(Head::Meta(_), sp), _) | (_, Val::Neutral(Head::Meta(_), sp))
            if sp.iter().any(|e| matches!(e, Elim::Field(c, i) if g.is_type_field(*c, *i))) =>
        {
            g.postponed.borrow_mut().push((l, a.clone(), b.clone()));
            Ok(())
        }
        (Val::Neutral(Head::Meta(m), sp), other) | (other, Val::Neutral(Head::Meta(m), sp)) => {
            solve(g, l, *m, sp, other)
                .or_else(|e| first_order(g, l, *m, sp, other).unwrap_or(Err(e)))
                .or_else(|e| invert_case(g, l, *m, sp, other).unwrap_or(Err(e)))
        }
        (Val::Neutral(Head::Var(x), s1), Val::Neutral(Head::Var(y), s2)) if x == y => unify_sp(g, l, s1, s2),
        // A class's type at two dictionaries, one not found yet: `C.Name ?u`
        // and `C.Name s` may be equal with `?u` not `s` (two instances may
        // give one type), so it doesn't tell `?u`, and the comparison waits
        // until the dictionary is found (§9.8), or until nothing else can
        // tell `?u`. At one dictionary, it is for one type.
        (Val::Neutral(Head::Def(x), s1), Val::Neutral(Head::Def(y), s2))
            if x == y && !g.class_types_by_args.get() && class_dicts_differ(g, *x, s1, s2) =>
        {
            g.postponed.borrow_mut().push((l, a.clone(), b.clone()));
            Ok(())
        }
        (Val::Neutral(Head::Def(x), s1), Val::Neutral(Head::Def(y), s2)) if x == y => unify_sp(g, l, s1, s2),
        (Val::Neutral(Head::Prim(p1, a1), s1), Val::Neutral(Head::Prim(p2, a2), s2)) if p1 == p2 => {
            unify_many(g, l, a1, a2)?;
            unify_sp(g, l, s1, s2)
        }
        _ => Err(UnifyError::Mismatch),
    }
}

// ── printing ─────────────────────────────────────────────────────────────────

/// The names of a context's locals, outermost first, as a persistent list:
/// keeping them for a later message, as each deferred constraint does,
/// takes no copy however many locals are in scope.
#[derive(Clone, Default)]
pub struct Names(Option<Rc<NamesCell>>);

struct NamesCell {
    name: Name,
    len: usize,
    outer: Names,
    of: Option<Of>,
}

/// What a local says about one the source doesn't name (`Names::push_of`).
#[derive(Clone)]
pub enum Of {
    /// It is the source's name for the local at this level, one the source
    /// doesn't name: `t` in `AnyOf t v` for the field `$t` the pattern
    /// takes apart.
    Names(usize),
    /// It is unnamed in the source (`$t`) and is this term, over the
    /// locals before it: the field `t` of the value matched (`any.t`).
    Is(Rc<Tm>),
}

/// How a message shows a local the source doesn't name (`Scope::unnamed`).
#[derive(Clone)]
pub enum Unnamed {
    /// By the local at this level, the name the source gives it.
    Local(usize),
    /// As this term over the locals before it.
    Is(Rc<Tm>),
}

impl Names {
    pub fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |c| c.len)
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }
    pub fn push(&mut self, name: Name) {
        let outer = std::mem::take(self);
        *self = Names(Some(Rc::new(NamesCell { name, len: outer.len() + 1, outer, of: None })));
    }
    /// `push`, of a local that names another or is unnamed (`Of`).
    pub fn push_of(&mut self, name: Name, of: Of) {
        let outer = std::mem::take(self);
        *self = Names(Some(Rc::new(NamesCell { name, len: outer.len() + 1, outer, of: Some(of) })));
    }
    fn cells(&self) -> impl Iterator<Item = &NamesCell> {
        std::iter::successors(self.0.as_deref(), |c| c.outer.0.as_deref())
    }
    /// How the local at `level`, one the source doesn't name, is shown:
    /// by the innermost local that names it, else as what it is.
    pub fn unnamed(&self, level: usize) -> Option<Unnamed> {
        for c in self.cells() {
            match &c.of {
                _ if c.len <= level => return None,
                Some(Of::Names(l)) if *l == level => return Some(Unnamed::Local(c.len - 1)),
                Some(Of::Is(t)) if c.len == level + 1 => return Some(Unnamed::Is(t.clone())),
                _ => {}
            }
        }
        None
    }
    /// The names with how each unnamed one is shown, for a message.
    pub fn scope(&self) -> NameScope {
        let names = self.to_vec();
        let mut unnamed: Vec<Option<Unnamed>> = vec![None; names.len()];
        // Innermost first: the innermost local naming one wins.
        for c in self.cells() {
            match &c.of {
                Some(Of::Names(l)) if unnamed[*l].is_none() => unnamed[*l] = Some(Unnamed::Local(c.len - 1)),
                Some(Of::Is(t)) if unnamed[c.len - 1].is_none() => unnamed[c.len - 1] = Some(Unnamed::Is(t.clone())),
                _ => {}
            }
        }
        NameScope { names, unnamed }
    }
    pub fn pop(&mut self) {
        if let Some(c) = &self.0 {
            *self = c.outer.clone();
        }
    }
    pub fn truncate(&mut self, n: usize) {
        while self.len() > n {
            self.pop();
        }
    }
    /// Innermost first.
    pub fn iter(&self) -> impl Iterator<Item = &Name> {
        std::iter::successors(self.0.as_deref(), |c| c.outer.0.as_deref()).map(|c| &c.name)
    }
    /// The name at `level`.
    pub fn get(&self, level: usize) -> Option<&Name> {
        self.iter().nth(self.len().checked_sub(1 + level)?)
    }
    /// The level of the innermost local named `x`.
    pub fn level_of(&self, x: &str) -> Option<usize> {
        self.iter().position(|n| n.as_ref() == x).map(|k| self.len() - 1 - k)
    }
    /// Outermost first, as levels count.
    pub fn to_vec(&self) -> Vec<Name> {
        let mut v: Vec<Name> = self.iter().cloned().collect();
        v.reverse();
        v
    }
}

/// Outermost first.
impl FromIterator<Name> for Names {
    fn from_iter<I: IntoIterator<Item = Name>>(it: I) -> Names {
        let mut names = Names::default();
        for n in it {
            names.push(n);
        }
        names
    }
}

impl Drop for Names {
    /// One cell at a time: dropping a long list recursively would use stack
    /// in proportion to it.
    fn drop(&mut self) {
        let mut cur = self.0.take();
        while let Some(c) = cur {
            match Rc::try_unwrap(c) {
                Ok(mut cell) => cur = cell.outer.0.take(),
                Err(_) => break,
            }
        }
    }
}

impl std::fmt::Debug for Names {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.to_vec()).finish()
    }
}

/// The names of the locals a shown term may mention, outermost first: read
/// where they are, so that showing a term doesn't copy its whole context.
pub trait Scope {
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// The name of the local at `level`, below `len`.
    fn name(&self, level: usize) -> &Name;
    /// Where the local at `level` is bound, if known.
    fn at(&self, _level: usize) -> Option<u32> {
        None
    }
    /// How many locals are named `x`.
    fn count(&self, x: &str) -> usize {
        (0..self.len()).filter(|l| &**self.name(*l) == x).count()
    }
    /// How the local at `level`, one the source doesn't name (`$t`), is
    /// shown, if known: by the name the source gives it, or as what it is.
    fn unnamed(&self, _level: usize) -> Option<Unnamed> {
        None
    }
}

impl Scope for [Name] {
    fn len(&self) -> usize {
        <[Name]>::len(self)
    }
    fn name(&self, level: usize) -> &Name {
        &self[level]
    }
}

impl Scope for Vec<Name> {
    fn len(&self) -> usize {
        Vec::len(self)
    }
    fn name(&self, level: usize) -> &Name {
        &self[level]
    }
}

impl<const N: usize> Scope for [Name; N] {
    fn len(&self) -> usize {
        N
    }
    fn name(&self, level: usize) -> &Name {
        &self[level]
    }
}

/// A context's names for a message (`Names::scope`): with how each local
/// the source doesn't name is shown.
pub struct NameScope {
    pub names: Vec<Name>,
    unnamed: Vec<Option<Unnamed>>,
}

impl Scope for NameScope {
    fn len(&self) -> usize {
        self.names.len()
    }
    fn name(&self, level: usize) -> &Name {
        &self.names[level]
    }
    fn unnamed(&self, level: usize) -> Option<Unnamed> {
        self.unnamed.get(level).cloned().flatten()
    }
}

/// A scope with more names inside it.
pub struct Under<'a, S: Scope + ?Sized>(pub &'a S, pub &'a [Name]);

impl<S: Scope + ?Sized> Scope for Under<'_, S> {
    fn len(&self) -> usize {
        self.0.len() + self.1.len()
    }
    fn name(&self, level: usize) -> &Name {
        match level.checked_sub(self.0.len()) {
            Some(k) => &self.1[k],
            None => self.0.name(level),
        }
    }
    fn at(&self, level: usize) -> Option<u32> {
        if level < self.0.len() { self.0.at(level) } else { None }
    }
    fn unnamed(&self, level: usize) -> Option<Unnamed> {
        if level < self.0.len() { self.0.unnamed(level) } else { None }
    }
    fn count(&self, x: &str) -> usize {
        self.0.count(x) + self.1.iter().filter(|n| &***n == x).count()
    }
}

/// The names `show_prec` sees: the context's, then the binders it is under.
struct Ns<'a, S: Scope + ?Sized> {
    outer: &'a S,
    inner: Vec<Name>,
    /// Mark the context's locals whose names another has (`show_marked`).
    mark_locals: bool,
    /// The names of the globals the term shown names: no name it binds is
    /// one of them.
    globals: BTreeSet<Name>,
}

impl<S: Scope + ?Sized> Ns<'_, S> {
    fn len(&self) -> usize {
        self.outer.len() + self.inner.len()
    }
    /// The name of de Bruijn index `i`.
    fn get(&self, i: usize) -> Option<&Name> {
        match self.inner.len().checked_sub(1 + i) {
            Some(k) => Some(&self.inner[k]),
            None => self.outer.len().checked_sub(1 + i - self.inner.len()).map(|l| self.outer.name(l)),
        }
    }
    fn contains(&self, x: &Name) -> bool {
        self.inner.contains(x) || self.outer.count(x) > 0
    }
    fn push(&mut self, x: Name) {
        self.inner.push(x);
    }
    fn pop(&mut self) {
        self.inner.pop();
    }
}

/// Render a core term for error messages. `names` are the local variable
/// names, innermost last.
pub fn show<S: Scope + ?Sized>(g: &Globals, names: &S, t: &Tm) -> String {
    let mut ns = Ns { outer: names, inner: Vec::new(), mark_locals: false, globals: global_names(g, t) };
    show_prec(g, &mut ns, t, 0)
}

thread_local! {
    /// Whether `show_prec` marks the globals it names (`show_marked`).
    static MARKING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Starts a global's mark: `MARK kind id MARK_NAME name MARK_END`, where
/// `kind` is `d` (a definition), `t` (a type) or `c` (a constructor); or
/// a local's, `MARK v level.at.hidden MARK_NAME name MARK_END`.
const MARK: char = '\u{1}';
const MARK_NAME: char = '\u{2}';
const MARK_END: char = '\u{3}';
/// `a` or `an`, for the shown text after it, which filing a diagnostic
/// decides (`articles`).
pub const ARTICLE: &str = "\u{4}";

/// `a` or `an`, for `word`, shown after it: decided when the diagnostic is
/// filed if `word` names a declaration, whose name may be shown qualified.
pub fn article(word: &Text) -> Text {
    if word.contains(MARK) {
        return Text::with_marks(ARTICLE.to_string());
    }
    wording(if vowel_sound(word.trim_start_matches('(')) { "an" } else { "a" })
}

/// Whether `word` is said with a vowel first. A `U` that isn't followed by a
/// small letter is said as the letter, "you" (`U8`).
fn vowel_sound(word: &str) -> bool {
    let mut cs = word.chars().filter(|c| !matches!(c, ' ' | '`' | '(' | '\u{1}'..='\u{4}'));
    match cs.next() {
        Some('U') => cs.next().is_some_and(|c| c.is_lowercase()),
        Some(c) => "AEIOaeiou".contains(c),
        None => false,
    }
}

/// `s` with each `ARTICLE` made `a` or `an` for the word after it.
pub fn articles(s: &str) -> String {
    if !s.contains(ARTICLE) {
        return s.to_string();
    }
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(i) = rest.find(ARTICLE) {
        out.push_str(&rest[..i]);
        rest = &rest[i + ARTICLE.len()..];
        out.push_str(if vowel_sound(rest) { "an" } else { "a" });
    }
    out.push_str(rest);
    out
}

/// A global as named in a message: by `show_marked`, marked with which
/// declaration it is, so a diagnostic can tell apart two of the same name
/// (`unmark`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Marked {
    Def(DefId),
    Ty(TyId),
    Con(ConId),
    /// A local of the context, one of several of its name there: its
    /// level, where it is bound, and, if a later local of its name hides
    /// it, where that one is bound.
    /// `avoid` has bit `k - 1` set when a local of the context is named
    /// this name followed by `k` (`a1`): a number to show it by isn't one.
    Var { level: u32, at: Option<u32>, hidden_by: Option<Option<u32>>, avoid: u64 },
    /// An unknown (`?a`, its name marked without the `?`): two of one
    /// name in a diagnostic are told apart (§6 rule 8).
    Meta(MetaId),
    /// A name as written in the diagnostic's module (in a type when
    /// `type_pos`), not yet known as a declaration (one being declared):
    /// filing the diagnostic resolves it there (`written`).
    Written { type_pos: bool },
    /// A local, shown as written: marked so that a check of a diagnostic's
    /// names (`CHECKERS_NAME_CHECK`) tells it from a declaration of its
    /// name given without a mark.
    Local,
    /// A name in a message's own wording (`` `n~Nat` ``), as a program that
    /// imports only the prelude writes it (`text!`): filing the diagnostic
    /// resolves it there, a name the prelude doesn't give being the
    /// example's own, a local.
    Prelude { type_pos: bool },
}

/// `d`, the standard library's `name` (`WellKnown::not`), as a message
/// names it: marked, when it is known.
pub fn std_named(g: &Globals, d: Option<DefId>, name: &str) -> Text {
    match d {
        Some(d) if g.defs[d.0 as usize].name.as_ref() == name => mark(Marked::Def(d), name),
        _ => local_named(name),
    }
}

/// `d`, the standard library's `name`, in a term shown: marked while
/// marking (`global`).
fn std_global(g: &Globals, d: Option<DefId>, name: &str) -> String {
    match d {
        Some(d) if g.defs[d.0 as usize].name.as_ref() == name => global(Marked::Def(d), name),
        _ => name.to_string(),
    }
}

/// `name`, a local (of a text quoted, or an example's own), as a diagnostic
/// names it (`Marked::Local`).
pub fn local_named(name: &str) -> Text {
    mark(Marked::Local, name)
}

/// `name`, a local of a term shown: marked while marking (`global`).
fn local_shown(name: &str) -> String {
    global(Marked::Local, name)
}

/// `name`, a field, as a diagnostic names it: no declaration, though one
/// may have its name.
pub fn field_named(name: &str) -> Text {
    mark(Marked::Local, name)
}

/// The module (or the package, or the qualifier of an import) `name`, as a
/// diagnostic names it: no declaration, though one may have its name.
pub fn module_named(name: &str) -> Text {
    mark(Marked::Local, name)
}

/// `text`, shown as it is: what names nothing of the program's (a path, an
/// option, an operator, an error of the operating system's), or what the
/// source has at the diagnostic's own place (a name being declared there, a
/// token).
pub fn verbatim(text: impl std::fmt::Display) -> Text {
    let s = text.to_string();
    // Nothing to take for a name: a number, an operator.
    if s.contains(|c: char| c.is_alphabetic() || c == '_') {
        mark(Marked::Local, &s)
    } else {
        Text::with_marks(s)
    }
}

/// `name` as written in a diagnostic's module, which filing the
/// diagnostic resolves there (`Marked::Written`).
pub fn written(name: &str, type_pos: bool) -> Text {
    mark(Marked::Written { type_pos }, name)
}

/// `m`, named `name`, marked for a diagnostic whatever is being shown.
pub fn mark(m: Marked, name: &str) -> Text {
    Text::with_marks(marking(|| global(m, name)))
}

/// What `show` gives, with each global it names marked.
fn marking(show: impl FnOnce() -> String) -> String {
    let was = MARKING.with(|c| c.replace(true));
    let s = show();
    MARKING.with(|c| c.set(was));
    s
}

fn global(m: Marked, name: &str) -> String {
    if !MARKING.with(|c| c.get()) {
        return name.to_string();
    }
    let id = match m {
        Marked::Def(d) => format!("d{}", d.0),
        Marked::Ty(t) => format!("t{}", t.0),
        Marked::Con(c) => format!("c{}", c.0),
        Marked::Meta(m) => format!("m{}", m.0),
        Marked::Written { type_pos } => format!("w{}", u8::from(type_pos)),
        Marked::Local => "l".to_string(),
        Marked::Prelude { type_pos } => format!("p{}", u8::from(type_pos)),
        Marked::Var { level, at, hidden_by, avoid } => {
            let pos = |a: Option<u32>| a.map_or("-".to_string(), |a| a.to_string());
            match hidden_by {
                Some(by) => format!("v{level}.{}.h{}.{avoid}", pos(at), pos(by)),
                None => format!("v{level}.{}.s.{avoid}", pos(at)),
            }
        }
    };
    format!("{MARK}{id}{MARK_NAME}{name}{MARK_END}")
}

/// The local at `level` of `ls`, named `name`, marked for a diagnostic
/// whatever is being shown (`local`): a text quoted in it names the local
/// as the rest of the diagnostic does.
pub fn marked_local<S: Scope + ?Sized>(ls: &S, level: usize, name: &Name) -> Text {
    Text::with_marks(marking(|| local(ls, level, name)))
}

/// The local at `level` of the context, named `name`, as a message names
/// it: marked when another local of the context has its name.
fn local<S: Scope + ?Sized>(ls: &S, level: usize, name: &Name) -> String {
    if !MARKING.with(|c| c.get()) {
        return name.to_string();
    }
    let same = |l: &usize| ls.name(*l) == name;
    if level >= ls.len() || ls.count(name) < 2 {
        return local_shown(name);
    }
    let hidden_by = (level + 1..ls.len()).rev().find(same).map(|l| ls.at(l));
    let mut avoid = 0u64;
    for l in 0..ls.len() {
        if let Some(k) = ls.name(l).strip_prefix(&**name).and_then(|k| k.parse::<u32>().ok()).filter(|k| (1..=64).contains(k)) {
            avoid |= 1 << (k - 1);
        }
    }
    global(Marked::Var { level: level as u32, at: ls.at(level), hidden_by, avoid }, name)
}

/// `show`, with each global it names marked with its declaration: text for
/// a diagnostic, which `unmark` turns into names. A local of the context
/// whose name another has is marked too, with where each is bound, as far
/// as `names` knows (`Scope::at`).
pub fn show_marked<S: Scope + ?Sized>(g: &Globals, names: &S, t: &Tm) -> Text {
    let mut ns = Ns { outer: names, inner: Vec::new(), mark_locals: true, globals: global_names(g, t) };
    Text::with_marks(marking(|| show_prec(g, &mut ns, t, 0)))
}

/// The globals marked in `s`, with their names, in order.
pub fn marks(s: &str) -> Vec<(Marked, String)> {
    let mut out = Vec::new();
    unmark(s, &mut |m, n| {
        out.push((m, n.to_string()));
        n.to_string()
    });
    out
}

/// `s` with its marks dropped: each global by its name as declared.
pub fn plain(s: &str) -> String {
    articles(&unmark(s, &mut |_, n| n.to_string()))
}

/// `s` with each marked global replaced by `name(global, its name)`.
pub fn unmark(s: &str, name: &mut dyn FnMut(Marked, &str) -> String) -> String {
    if !s.contains(MARK) {
        return s.to_string();
    }
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(i) = rest.find(MARK) {
        out.push_str(&rest[..i]);
        let after = &rest[i + MARK.len_utf8()..];
        let parsed = after.find(MARK_NAME).and_then(|j| {
            let k = after[j..].find(MARK_END)? + j;
            let (kind, id) = after[..j].split_at(after[..j].char_indices().nth(1).map_or(j, |x| x.0));
            let m = match kind {
                "d" => Marked::Def(DefId(id.parse().ok()?)),
                "t" => Marked::Ty(TyId(id.parse().ok()?)),
                "c" => Marked::Con(ConId(id.parse().ok()?)),
                "m" => Marked::Meta(MetaId(id.parse().ok()?)),
                "w" => Marked::Written { type_pos: id == "1" },
                "l" => Marked::Local,
                "p" => Marked::Prelude { type_pos: id == "1" },
                "v" => {
                    let mut p = id.split('.');
                    let pos = |a: &str| if a == "-" { Some(None) } else { a.parse().ok().map(Some) };
                    let level = p.next()?.parse().ok()?;
                    let at = pos(p.next()?)?;
                    let hidden_by = match p.next()? {
                        "s" => None,
                        h => Some(pos(h.strip_prefix('h')?)?),
                    };
                    let avoid = p.next()?.parse().ok()?;
                    Marked::Var { level, at, hidden_by, avoid }
                }
                _ => return None,
            };
            Some((m, &after[j + MARK_NAME.len_utf8()..k], &after[k + MARK_END.len_utf8()..]))
        });
        match parsed {
            Some((m, n, next)) => {
                out.push_str(&name(m, n));
                rest = next;
            }
            None => {
                rest = after;
            }
        }
    }
    out.push_str(rest);
    out
}

/// `text`, an expression or a type as written, with each free use of a
/// name that `names` gives another name (or a value) replaced by it, the
/// last entry for a name winning; what `text` binds renamed where it would
/// take a name a replacement means (`crate::elab::subst_text`).
pub fn rename_words(text: &Text, names: &[(String, Text)]) -> Text {
    rename_words_avoiding(text, names, &[])
}

/// `rename_words`, what `text` binds renamed where it is one of `avoid`
/// too.
pub fn rename_words_avoiding(text: &Text, names: &[(String, Text)], avoid: &[&str]) -> Text {
    if names.is_empty() && avoid.is_empty() {
        return text.clone();
    }
    let names: Vec<(String, String)> = names.iter().map(|(n, t)| (n.clone(), t.to_string())).collect();
    Text::with_marks(crate::elab::subst_text(text, &names, &[], avoid))
}

/// `text`, an expression or a type as written, uses the name `n` free.
pub fn mentions_name(text: &Text, n: &str) -> bool {
    const FOUND: &str = "\u{0}";
    crate::elab::subst_text(text, &[(n.to_string(), FOUND.to_string())], &[], &[]).contains(FOUND)
}

/// `text` with each word (a name, `a.b` as one) that `names` gives
/// another name renamed, the last entry for a name winning; strings left
/// as they are. For a text that doesn't parse: it can't tell a name `text`
/// binds from one it uses.
pub fn rename_each_word(text: &str, names: &[(String, String)]) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let mut in_str = false;
    let flush = |word: &mut String, out: &mut String| {
        if !word.is_empty() {
            match names.iter().rev().find(|(n, _)| n == word) {
                Some((_, r)) => out.push_str(r),
                None => out.push_str(word),
            }
            word.clear();
        }
    };
    let mut prev = ' ';
    for c in text.chars() {
        if in_str {
            out.push(c);
            if c == '"' && prev != '\\' {
                in_str = false;
            }
        } else if c.is_alphanumeric() || c == '_' || (c == '.' && !word.is_empty()) {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            if c == '"' {
                in_str = true;
            }
            out.push(c);
        }
        prev = c;
    }
    flush(&mut word, &mut out);
    out
}

/// The names of the globals `t` names (an inline refinement's text
/// aside: what it names is the arguments it is given).
fn global_names(g: &Globals, t: &Tm) -> BTreeSet<Name> {
    fn go(g: &Globals, t: &Tm, out: &mut BTreeSet<Name>) {
        match t {
            Tm::Def(d) if is_anon_alias(g, *d) => {}
            Tm::Def(d) => {
                out.insert(g.defs[d.0 as usize].name.clone());
            }
            Tm::TyCon(c) => {
                out.insert(g.tys[c.0 as usize].name.clone());
            }
            Tm::Con(c) => {
                out.insert(g.cons[c.0 as usize].name.clone());
            }
            _ => {
                match t {
                    Tm::TyConApp(c, _) => out.insert(g.tys[c.0 as usize].name.clone()),
                    Tm::ConApp(c, _) => out.insert(g.cons[c.0 as usize].name.clone()),
                    _ => false,
                };
                t.each_sub(|x, _| go(g, x, out))
            }
        }
    }
    let mut out = BTreeSet::new();
    go(g, t, &mut out);
    out
}

/// A name for a variable `ns`'s term binds: `x`, or `x1`, `x2`, …, one no
/// local in scope has, nor a global the term names.
fn fresh<S: Scope + ?Sized>(ns: &Ns<S>, x: &Name) -> Name {
    if x.as_ref() == "_" {
        return x.clone();
    }
    let mut cand = x.clone();
    let mut k = 1;
    while ns.contains(&cand) || ns.globals.contains(&cand) {
        cand = Rc::from(format!("{x}{k}"));
        k += 1;
    }
    cand
}

/// A match on `Bool` as the operator it shows: its precedence (`and` 3,
/// `or` 2, `implies` 1, `if` 0) and its operands (for `if`, the condition
/// and the `then` branch; for `or`, the `else` branch is the second).
fn bool_op<'a>(g: &Globals, t: &'a Tm) -> Option<(u8, &'a Tm, &'a Tm)> {
    let Tm::Case(s, c) = t else { return None };
    let wk = &g.well_known;
    let arm = |con: Option<ConId>| c.branches.iter().find(|b| Some(b.0) == con).map(|b| &b.2);
    let (Some(tb), Some(fb), 2) = (arm(wk.true_con), arm(wk.false_con), c.branches.len()) else { return None };
    let lit = |x: &Tm, v: Option<ConId>| matches!(x, Tm::Con(k) if Some(*k) == v) || matches!(x, Tm::ConApp(k, xs) if Some(*k) == v && xs.is_empty());
    Some(if lit(fb, wk.false_con) {
        (3, s, tb)
    } else if lit(tb, wk.true_con) {
        (2, s, fb)
    } else if lit(fb, wk.true_con) {
        (1, s, tb)
    } else {
        (0, s, tb)
    })
}

/// A function type without its `own`: `a -> b`. In a function used
/// exactly once, the arrows after the first that are too are written in
/// the same `own (a -> b -> c)`; one that isn't is in parentheses.
fn show_arrow<S: Scope + ?Sized>(g: &Globals, ns: &mut Ns<S>, t: &Tm) -> String {
    let Tm::Pi(x, m, i, a, b, arrow) = t else { return show_prec(g, ns, t, 0) };
    let x2 = fresh(ns, x);
    let anon = head_def(a).filter(|d| is_anon_alias(g, *d));
    let dom = match anon {
        // An inline refinement (`(k~Int, k < 0)`) binds its own variable,
        // which stands for the binder's: named as the binder is shown.
        Some(d) if x2.as_ref() != "_" && !x2.starts_with('$') => show_anon(g, ns, d, a, Some(&x2)),
        _ => show_prec(g, ns, a, 1),
    };
    ns.push(x2.clone());
    let cod = match &**b {
        Tm::Pi(.., Arrow::Once) if arrow.once() => show_arrow(g, ns, b),
        Tm::Pi(..) if arrow.once() => format!("({})", show_prec(g, ns, b, 0)),
        _ => show_prec(g, ns, b, 0),
    };
    ns.pop();
    let mul = match m {
        Mult::Zero => "ghost ",
        // An action to run exactly once says so itself.
        Mult::One if matches!(&**a, Tm::TyConApp(t, _) if Some(*t) == g.well_known.io_once) => "",
        Mult::One => "own ",
        // A kind's marked argument (§9.8).
        Mult::Many => match arrow {
            Arrow::Pos => "+",
            Arrow::Neg => "-",
            Arrow::Fn | Arrow::Once => "",
        },
    };
    match i {
        Icit::Expl if anon.is_some() => format!("{mul}{dom} -> {cod}"),
        // A dictionary (`$d0`, #615): its class clause alone.
        Icit::Impl if x.starts_with("$d") => format!("{{{dom}}} -> {cod}"),
        Icit::Impl => format!("{{{}~{mul}{dom}}} -> {cod}", local_shown(&x2)),
        Icit::Expl if x.as_ref() == "_" && *m == Mult::Many => format!("{mul}{dom} -> {cod}"),
        Icit::Expl => format!("({}~{mul}{dom}) -> {cod}", local_shown(&x2)),
    }
}

/// An inline refinement `t`, its alias `d` applied to arguments, as
/// written (`(x~a, contains xs x)`), with its parameters shown as the
/// arguments and its subject named `subject` (a function type's
/// parameter's name) if given. What it binds is named apart from the
/// locals in scope and the globals the term names, as `fresh` names them.
fn show_anon<S: Scope + ?Sized>(g: &Globals, ns: &mut Ns<S>, d: DefId, t: &Tm, subject: Option<&Name>) -> String {
    let mut args = Vec::new();
    let mut h = t;
    while let Tm::App(f, a, ..) = h {
        args.push(&**a);
        h = f;
    }
    args.reverse();
    let mut names = Vec::new();
    let mut body = g.defs[d.0 as usize].body.as_ref();
    for a in args {
        let Some(Tm::Lam(x, _, _, b)) = body else { break };
        names.push((x.to_string(), show_prec(g, ns, a, 2)));
        body = Some(b);
    }
    let rebind: Vec<(String, String)> = subject.into_iter().filter_map(|x| Some((g.alias_subject.get(&d)?.to_string(), x.to_string()))).collect();
    let avoid: Vec<&str> = (0..ns.outer.len()).map(|l| &**ns.outer.name(l)).chain(ns.inner.iter().map(|n| &**n)).chain(ns.globals.iter().map(|n| &**n)).collect();
    let name = &g.defs[d.0 as usize].name;
    let text = if MARKING.with(|c| c.get()) { g.alias_text.get(&d).map_or(&**name, |t| t) } else { name };
    crate::elab::subst_text(text, &names, &rebind, &avoid)
}

fn paren(b: bool, s: String) -> String {
    if b {
        format!("({s})")
    } else {
        s
    }
}

fn show_prec<S: Scope + ?Sized>(g: &Globals, ns: &mut Ns<S>, t: &Tm, p: u8) -> String {
    match t {
        Tm::Var(i) => {
            let level = ns.len().wrapping_sub(1 + i);
            // A local of the context the source doesn't name: by the name
            // it gives it, or as what it is (never `$t`).
            if level < ns.outer.len() && ns.outer.name(level).starts_with('$') {
                match ns.outer.unnamed(level) {
                    Some(Unnamed::Local(k)) => return show_prec(g, ns, &Tm::Var(ns.len() - 1 - k), p),
                    Some(Unnamed::Is(t)) => {
                        let by = ns.len() - level;
                        return show_prec(g, ns, &rename_free(&t, 0, &|j| j + by), p);
                    }
                    None => {}
                }
            }
            match ns.get(*i) {
                // A local of the context (not one bound inside `t`).
                Some(n) if ns.mark_locals && level < ns.outer.len() => local(ns.outer, level, n),
                // One bound inside `t`: a local, as written.
                Some(n) => local_shown(n),
                None => format!("#{i}"),
            }
        }
        Tm::Def(d) if is_anon_alias(g, *d) => show_anon(g, ns, *d, t, None),
        Tm::Def(d) => global(Marked::Def(*d), &g.defs[d.0 as usize].name),
        Tm::TyCon(t) => global(Marked::Ty(*t), &g.tys[t.0 as usize].name),
        // `Unit`'s value, as `()` writes it (§9.5).
        Tm::Con(c) if Some(*c) == g.well_known.unit_con => "()".into(),
        Tm::Con(c) => global(Marked::Con(*c), &g.cons[c.0 as usize].name),
        Tm::Meta(m) => match g.meta(*m) {
            Some(v) => show_prec(g, ns, &quote(g, ns.len(), &v), p),
            // An unknown the checker has not worked out yet: by the
            // parameter it stands for (#627), else `_`.
            None => match g.meta_origins.borrow().get(m) {
                Some(o) => format!("?{}", global(Marked::Meta(*m), &o.name)),
                None => "_".into(),
            },
        },
        // Its level is never shown (SPEC §4).
        Tm::Univ(_) => "Type".into(),
        Tm::Pi(_, _, _, _, _, arrow) => {
            let s = show_arrow(g, ns, t);
            // A function used exactly once (§8.4), with its arrows after the first.
            if arrow.once() { paren(p > 1, format!("own ({s})")) } else { paren(p > 0, s) }
        }
        Tm::Lam(x, _, _, b) => {
            let x2 = fresh(ns, x);
            ns.push(x2.clone());
            let s = format!("\\{} -> {}", local_shown(&x2), show_prec(g, ns, b, 0));
            ns.pop();
            paren(p > 0, s)
        }
        Tm::App(..) => {
            let mut args = Vec::new();
            let mut h = t;
            while let Tm::App(f, a, i, _, _) = h {
                if *i == Icit::Expl {
                    args.push(a.clone());
                }
                h = f;
            }
            args.reverse();
            if built(g, t).is_some() {
                return show_built(g, ns, t, p);
            }
            // An inline refinement (#576) prints as written.
            if let Tm::Def(d) = h {
                if is_anon_alias(g, *d) {
                    return show_anon(g, ns, *d, t, None);
                }
            }
            if let Tm::Meta(m) = h {
                if g.meta(*m).is_none() {
                    // Applied to the locals in scope where it was made, then
                    // to its own arguments (`?f Int`).
                    let Some(o) = g.meta_origins.borrow().get(m).cloned() else { return "_".into() };
                    let own: Vec<_> = args.iter().skip(o.spine).collect();
                    let mut s = format!("?{}", global(Marked::Meta(*m), &o.name));
                    if own.is_empty() {
                        return s;
                    }
                    for a in own {
                        s += " ";
                        s += &show_prec(g, ns, a, 2);
                    }
                    return paren(p > 1, s);
                }
            }
            if args.is_empty() {
                return show_prec(g, ns, h, p);
            }
            let mut s = show_prec(g, ns, h, 2);
            for a in args {
                s += " ";
                s += &show_prec(g, ns, &a, 2);
            }
            paren(p > 1, s)
        }
        Tm::Let(x, _, _, v, b) => {
            let vs = show_prec(g, ns, v, 0);
            let x = fresh(ns, x);
            ns.push(x.clone());
            let s = format!("let {} = {vs}; {}", local_shown(&x), show_prec(g, ns, b, 0));
            ns.pop();
            paren(p > 0, s)
        }
        Tm::Known(k) => k.show(g, p),
        Tm::Lit(Lit::Num(n)) => n.to_string(),
        Tm::Lit(Lit::Big(n)) => n.to_string(),
        Tm::Lit(Lit::Str(s)) => format!("{s:?}"),
        Tm::Lit(Lit::Bytes(b)) => checkers_rt::ops::show_bytes(b),
        // `Unit`'s value, as `()` writes it (§9.5).
        Tm::ConApp(c, v) if v.is_empty() && Some(*c) == g.well_known.unit_con => "()".into(),
        // A tuple, however it was written (§9.5).
        Tm::TyConApp(..) | Tm::ConApp(..) if tuple_tm_parts(g, t).is_some() => {
            let parts = tuple_tm_parts(g, t).unwrap_or_default();
            format!("({})", parts.iter().map(|x| show_prec(g, ns, x, 0)).collect::<Vec<_>>().join(", "))
        }
        Tm::Field(x, c, i, _) => {
            let f = &g.cons[c.0 as usize].fields[*i].0;
            format!("{}.{f}", show_prec(g, ns, x, 2))
        }
        Tm::TyConApp(ty, args) if Some(*ty) == g.well_known.io_once && args.len() == 1 => {
            let io = g.well_known.io.map_or("Io".into(), |io| global(Marked::Ty(io), &g.tys[io.0 as usize].name));
            format!("own ({io} {})", show_prec(g, ns, &args[0], 2))
        }
        // Not decided yet: a `List`, unless something says otherwise.
        Tm::TyConApp(ty, args) if Some(*ty) == g.well_known.undecided && g.well_known.list.is_some() => {
            show_prec(g, ns, &Tm::TyConApp(g.well_known.list.unwrap_or(*ty), vec![args[1].clone()]), p)
        }
        Tm::TyConApp(ty, args) => {
            let ti = &g.tys[ty.0 as usize];
            // Its header's dictionaries are never shown (#385).
            let args = &args[..args.len().min(ti.params.len() - ti.dicts)];
            if args.is_empty() {
                return global(Marked::Ty(*ty), &ti.name);
            }
            let s = format!(
                "{} {}",
                global(Marked::Ty(*ty), &ti.name),
                args.iter().map(|a| show_prec(g, ns, a, 2)).collect::<Vec<_>>().join(" ")
            );
            paren(p > 1, s)
        }
        Tm::ConApp(c, args) => {
            let ci = &g.cons[c.0 as usize];
            let np = g.arity_ty(ci.ty);
            if let Some(Built::Cons(..)) = built(g, t) {
                return show_built(g, ns, t, p);
            }
            let explicit: Vec<&Tm> = args[np..]
                .iter()
                .zip(&ci.fields)
                .filter(|(_, f)| f.2 == Icit::Expl)
                .map(|(a, _)| a)
                .collect();
            if explicit.is_empty() {
                if Some(*c) == g.well_known.nil {
                    return "[]".into();
                }
                return global(Marked::Con(*c), &ci.name);
            }
            let s = format!(
                "{} {}",
                global(Marked::Con(*c), &ci.name),
                explicit.iter().map(|a| show_prec(g, ns, a, 2)).collect::<Vec<_>>().join(" ")
            );
            paren(p > 1, s)
        }
        Tm::PrimApp(pr, args, _) => {
            let op = match pr {
                Prim::Add => Some("+"),
                Prim::Sub => Some("-"),
                Prim::Mul => Some("*"),
                Prim::Div => Some("/"),
                Prim::Rem => Some("%"),
                Prim::Eq => Some("=="),
                Prim::Ne => Some("!="),
                Prim::Lt => Some("<"),
                Prim::Le => Some("<="),
                Prim::Gt => Some(">"),
                Prim::Ge => Some(">="),
                Prim::Concat => Some("++"),
                _ => None,
            };
            match (op, args.as_slice()) {
                (Some(o), [a, b]) | (Some(o), [a, b, _]) => {
                    paren(p > 0, format!("{} {o} {}", show_prec(g, ns, a, 2), show_prec(g, ns, b, 2)))
                }
                _ => {
                    if let (Prim::Neg, [a]) = (pr, args.as_slice()) {
                        return format!("-{}", show_prec(g, ns, a, 2));
                    }
                    if let (Prim::Index, [a, i, ..]) = (pr, args.as_slice()) {
                        return format!("{}[{}]", show_prec(g, ns, a, 3), show_prec(g, ns, i, 0));
                    }
                    // `len`'s operand's type is for compiling it.
                    if let (Prim::Len, [a, ..]) = (pr, args.as_slice()) {
                        return paren(p > 1, format!("{} {}", std_global(g, g.well_known.len, "len"), show_prec(g, ns, a, 2)));
                    }
                    let name = match pr {
                        Prim::Builtin(n) => n.to_string(),
                        Prim::Len => "len".into(),
                        Prim::Index => "index".into(),
                        Prim::Neg => "negate".into(),
                        Prim::Forall(_) | Prim::SameValues => "forall".into(),
                        other => format!("{other:?}").to_lowercase(),
                    };
                    let s = format!(
                        "{name} {}",
                        args.iter().map(|a| show_prec(g, ns, a, 2)).collect::<Vec<_>>().join(" ")
                    );
                    paren(p > 1, s)
                }
            }
        }
        Tm::Case(s, _) => {
            // `if`, `and`, `or` and `implies` are matches on `Bool`.
            if let Some((op, a, b)) = bool_op(g, t) {
                // An operand binding less tightly than the operator is put
                // in parentheses: `and` over `or` over `implies`, which
                // groups to the right.
                let level = |x: &Tm| bool_op(g, x).map_or(4, |o| o.0);
                let side = |ns: &mut Ns<S>, x: &Tm, min: u8| paren(level(x) < min, show_prec(g, ns, x, 0));
                let text = match op {
                    3 => format!("{} and {}", side(ns, a, 3), side(ns, b, 3)),
                    2 => format!("{} or {}", side(ns, a, 2), side(ns, b, 2)),
                    1 => format!("{} implies {}", side(ns, a, 2), side(ns, b, 1)),
                    _ => {
                        let Tm::Case(_, c) = t else { unreachable!() };
                        let f = c.branches.iter().find(|x| Some(x.0) == g.well_known.false_con).map(|x| &x.2);
                        let fs = f.map(|f| show_prec(g, ns, f, 0)).unwrap_or_default();
                        format!("if {} then {} else {fs}", show_prec(g, ns, a, 0), show_prec(g, ns, b, 0))
                    }
                };
                return paren(p > 0, text);
            }
            paren(p > 0, format!("match {} …", show_prec(g, ns, s, 0)))
        }
        Tm::Error => "_".into(),
        Tm::Shown(Shown::Function) => "<function>".into(),
        Tm::Shown(Shown::Elided) => "…".into(),
        Tm::Shown(Shown::Size) => "<size>".into(),
        Tm::Shown(Shown::Bag(xs)) => format!("<Bag {{{}}}>", xs.iter().map(|x| show_prec(g, ns, x, 0)).collect::<Vec<_>>().join(", ")),
    }
}

/// How a sequence is built (§9.8).
enum Built<'a> {
    Nil,
    Cons(&'a Tm, &'a Tm),
}

/// `t` as a sequence built by `[]` or `x :: xs`: a list's constructors, or
/// `Build`'s functions.
fn built<'a>(g: &Globals, t: &'a Tm) -> Option<Built<'a>> {
    let wk = &g.well_known;
    match t {
        Tm::ConApp(c, args) if Some(*c) == wk.cons && args.len() >= 2 => Some(Built::Cons(&args[args.len() - 2], &args[args.len() - 1])),
        Tm::ConApp(c, _) | Tm::Con(c) if Some(*c) == wk.nil => Some(Built::Nil),
        Tm::App(f, xs, i, ..) => {
            let Tm::Def(d) = t.head() else { return None };
            let info = &g.defs[d.0 as usize];
            if &*info.module != "std.seq" || !wk.class_fns.contains(d) {
                return None;
            }
            match (&*info.name, &**f) {
                ("nil", _) if *i == Icit::Impl => Some(Built::Nil),
                ("cons", Tm::App(h, x, Icit::Expl, ..)) if *i == Icit::Expl && matches!(&**h, Tm::App(_, _, Icit::Impl, ..)) => Some(Built::Cons(x, xs)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A sequence as written: `[1, 2]` for a whole one (§11), `x :: xs`.
fn show_built<S: Scope + ?Sized>(g: &Globals, ns: &mut Ns<S>, t: &Tm, p: u8) -> String {
    let mut items = Vec::new();
    let mut rest = t;
    let whole = loop {
        match built(g, rest) {
            Some(Built::Cons(x, xs)) => {
                items.push(x);
                rest = xs;
            }
            Some(Built::Nil) => break true,
            None => break false,
        }
    };
    if whole {
        return format!("[{}]", items.iter().map(|x| show_prec(g, ns, x, 0)).collect::<Vec<_>>().join(", "));
    }
    let items: Vec<String> = items.iter().map(|x| show_prec(g, ns, x, 3)).collect();
    paren(p > 0, format!("{} :: {}", items.join(" :: "), show_prec(g, ns, rest, 1)))
}

/// The free variables of `t` under `depth` binders, as indices from outside
/// those binders.
pub fn free_vars(t: &Tm, depth: usize, out: &mut std::collections::BTreeSet<usize>) {
    match t {
        Tm::Var(i) if *i >= depth => {
            out.insert(i - depth);
        }
        _ => t.each_sub(|x, n| free_vars(x, depth + n, out)),
    }
}

/// The largest free variable of `t`, if it has one: an environment of one
/// more variable than that is enough to evaluate `t`.
pub fn max_var(t: &Tm) -> Option<usize> {
    let mut vars = std::collections::BTreeSet::new();
    free_vars(t, 0, &mut vars);
    vars.last().copied()
}

/// Add `by` to the free variables of `t` (those `>= cut`).
pub fn shift(t: &Tm, by: usize, cut: usize) -> Tm {
    if by == 0 {
        return t.clone();
    }
    match t {
        Tm::Var(i) if *i >= cut => Tm::Var(i + by),
        _ => t.map_sub(|x, n| shift(x, by, cut + n)),
    }
}

/// `t` with each free variable `i` (an index from outside `depth` binders)
/// replaced by `f(i)`.
pub fn rename_free(t: &Tm, depth: usize, f: &dyn Fn(usize) -> usize) -> Tm {
    match t {
        Tm::Var(i) if *i >= depth => Tm::Var(f(i - depth) + depth),
        _ => t.map_sub(|x, n| rename_free(x, depth + n, f)),
    }
}

/// The definitions a term mentions.
pub fn defs_in(t: &Tm, out: &mut Vec<DefId>) {
    match t {
        Tm::Def(d) => out.push(*d),
        _ => t.each_sub(|x, _| defs_in(x, out)),
    }
}

/// An inline refinement `(n~Int, n >= 5)` (#576): an alias with no name of
/// its own, named by its text.
pub fn is_anon_alias(g: &Globals, d: DefId) -> bool {
    g.defs[d.0 as usize].name.starts_with('(')
}

/// The definition at the head of an application, if any.
pub fn head_def(t: &Tm) -> Option<DefId> {
    match t {
        Tm::Def(d) => Some(*d),
        Tm::App(f, ..) => head_def(f),
        _ => None,
    }
}

/// Replace each solved meta in `t` (a term over `l` variables), with its
/// arguments, by its solution, leaving the rest of `t` as it is.
pub fn zonk_metas(g: &Globals, l: usize, t: &Tm) -> Tm {
    // One pass: `None` when nothing under a node changes, so unchanged
    // subterms are shared, not copied (this was quadratic: a walk to find a
    // solved meta at every node).
    fn go(g: &Globals, l: usize, t: &Tm) -> Option<Tm> {
        let h = t.head();
        if let Tm::Meta(m) = h {
            if let Some(sol) = g.meta(*m) {
                if g.op_metas.borrow().contains(m) {
                    return Some(fill_operator(g, l, t, sol));
                }
                return Some(fix_mults(g, &quote(g, l, &eval(g, &g.id_env(l), t))));
            }
        }
        let rc = |x: &Rc<Tm>, k: usize| go(g, l + k, x).map(Rc::new);
        let keep = |new: Option<Rc<Tm>>, old: &Rc<Tm>| new.unwrap_or_else(|| old.clone());
        let many = |v: &[Tm]| -> Option<Vec<Tm>> {
            let new: Vec<Option<Tm>> = v.iter().map(|x| go(g, l, x)).collect();
            if new.iter().all(|x| x.is_none()) {
                return None;
            }
            Some(new.into_iter().zip(v).map(|(n, o)| n.unwrap_or_else(|| o.clone())).collect())
        };
        match t {
            Tm::App(f, a, i, m, s) => {
                let (nf, na) = (rc(f, 0), rc(a, 0));
                (nf.is_some() || na.is_some()).then(|| Tm::App(keep(nf, f), keep(na, a), *i, *m, *s))
            }
            Tm::Pi(x, m, i, a, b, o) => {
                let (na, nb) = (rc(a, 0), rc(b, 1));
                (na.is_some() || nb.is_some()).then(|| Tm::Pi(x.clone(), *m, *i, keep(na, a), keep(nb, b), *o))
            }
            Tm::Lam(x, m, i, b) => rc(b, 1).map(|nb| Tm::Lam(x.clone(), *m, *i, nb)),
            Tm::Let(x, m, a, b, c) => {
                let (na, nb, nc) = (rc(a, 0), rc(b, 0), rc(c, 1));
                (na.is_some() || nb.is_some() || nc.is_some()).then(|| Tm::Let(x.clone(), *m, keep(na, a), keep(nb, b), keep(nc, c)))
            }
            Tm::TyConApp(c, v) if Some(*c) == g.well_known.undecided => match eval(g, &g.id_env(l), t) {
                known if undecided(g, &force_meta(g, known.clone())).is_none() => Some(quote(g, l, &known)),
                _ => many(v).map(|v| Tm::TyConApp(*c, v)),
            },
            Tm::TyConApp(c, v) => many(v).map(|v| Tm::TyConApp(*c, v)),
            Tm::ConApp(c, v) => many(v).map(|v| Tm::ConApp(*c, v)),
            Tm::PrimApp(p, v, pos) => many(v).map(|v| Tm::PrimApp(p.clone(), v, *pos)),
            Tm::Field(x, c, i, s) => rc(x, 0).map(|nx| Tm::Field(nx, *c, *i, *s)),
            Tm::Case(sc, c) => {
                let ns = rc(sc, 0);
                let nb: Vec<Option<Tm>> = c.branches.iter().map(|(_, n, b)| go(g, l + n, b)).collect();
                let nl: Vec<Option<Tm>> = c.lits.iter().map(|(_, b)| go(g, l, b)).collect();
                let nd = c.default.as_ref().map(|b| go(g, l, b));
                let changed = ns.is_some() || nb.iter().any(|x| x.is_some()) || nl.iter().any(|x| x.is_some()) || matches!(nd, Some(Some(_)));
                changed.then(|| {
                    Tm::Case(
                        keep(ns, sc),
                        Rc::new(CaseTm {
                            branches: c.branches.iter().zip(nb).map(|((k, n, b), x)| (*k, *n, x.unwrap_or_else(|| b.clone()))).collect(),
                            lits: c.lits.iter().zip(nl).map(|((v, b), x)| (v.clone(), x.unwrap_or_else(|| b.clone()))).collect(),
                            default: c.default.as_ref().zip(nd).map(|(b, x)| x.unwrap_or_else(|| b.clone())),
                            // Metas filled in: the same variables.
                            moot: c.moot.clone(),
                            arms: c.arms.clone(),
                            names: c.names.clone(),
                        }),
                    )
                })
            }
            _ => None,
        }
    }
    go(g, l, t).unwrap_or_else(|| t.clone())
}

/// An operator's unknown function applied to its arguments (the locals in
/// scope, then the operands), `t`, filled in with `sol`: its arguments are
/// put in as they are written, zonked, not evaluated, so an operand keeps
/// its `let`s and calls (`Globals::op_metas`).
fn fill_operator(g: &Globals, l: usize, t: &Tm, sol: Val) -> Tm {
    let mut args = Vec::new();
    let mut h = t;
    while let Tm::App(f, a, i, _, _) = h {
        args.push((a.clone(), *i));
        h = f;
    }
    args.reverse();
    let k = args.len();
    let v = args.iter().enumerate().fold(sol, |v, (j, (_, i))| app(g, v, Val::var(l + j), *i));
    let body = fix_mults(g, &quote(g, l + k, &v));
    let zonked: Vec<Tm> = args.iter().map(|(a, _)| zonk_metas(g, l, a)).collect();
    subst_last(&body, 0, l, &zonked)
}

/// `t`, a term over `l + args.len()` variables under `depth` binders, with
/// the last `args.len()` of them replaced by `args` (terms over `l`).
fn subst_last(t: &Tm, depth: usize, l: usize, args: &[Tm]) -> Tm {
    let k = args.len();
    match t {
        Tm::Var(i) if *i >= depth => {
            let level = l + k - 1 - (i - depth);
            if level >= l {
                rename_free(&args[level - l], 0, &|j| j + depth)
            } else {
                Tm::Var(i - k)
            }
        }
        _ => t.map_sub(|x, n| subst_last(x, depth + n, l, args)),
    }
}

/// A quoted application of a definition, with each argument's multiplicity
/// taken from the definition's type again (quoting doesn't keep them).
fn fix_mults(g: &Globals, t: &Tm) -> Tm {
    let mut args = Vec::new();
    let mut h = t;
    while let Tm::App(f, a, i, _, _) = h {
        args.push((fix_mults(g, a), *i));
        h = f;
    }
    args.reverse();
    let Tm::Def(d) = h else { return t.clone() };
    let mut ty = g.defs[d.0 as usize].ty.clone();
    let mut out = h.clone();
    for (a, i) in args {
        let m = match &ty {
            Tm::Pi(_, m, _, _, b, _) => {
                let m = *m;
                ty = (**b).clone();
                m
            }
            _ => Mult::Many,
        };
        out = Tm::App(Rc::new(out), Rc::new(a), i, m, Pos::NONE);
    }
    out
}

/// `?f x =?= t a` where pattern unification fails (`?f` applied to a type
/// that isn't a bound variable, M25): solve the heads and the arguments
/// apart, as Haskell does for type constructors. `t a` is a variable or a
/// type constructor applied to arguments.
/// The head of a value, for inverting a function by it (#659).
#[derive(PartialEq)]
enum RigidHead {
    TyCon(TyId),
    Con(ConId),
    Pi,
    Univ(u32),
}

fn rigid_head(g: &Globals, v: &Val) -> Option<RigidHead> {
    if undecided(g, v).is_some() {
        return None;
    }
    Some(match v {
        Val::TyCon(t, _) => RigidHead::TyCon(*t),
        Val::Con(c, _) => RigidHead::Con(*c),
        Val::Pi(..) => RigidHead::Pi,
        Val::Univ(u) => RigidHead::Univ(*u),
        _ => return None,
    })
}

/// #659: a `match` stuck on an unknown (`futures ?ts`, unfolded) must equal a
/// value with a rigid head (`(Future Nat, Future String)`). If every arm of
/// the `match` gives a different rigid head ("constructor-headed", as in
/// Agda), the arm with the value's head is the only one that can: the
/// unknown is that arm's constructor, its fields fresh unknowns.
fn invert_case(g: &Globals, l: usize, m: MetaId, sp: &[Elim], other: &Val) -> Option<Result<(), UnifyError>> {
    let (Elim::Case(c, env), args) = sp.split_last()? else { return None };
    if !args.iter().all(|e| matches!(e, Elim::App(..))) || !c.lits.is_empty() || c.default.is_some() {
        return None;
    }
    let want = rigid_head(g, &force(g, other.clone()))?;
    let mut heads = Vec::new();
    let mut found = None;
    for (con, n, body) in &c.branches {
        let mut e = env.clone();
        // The fields, unknown: far above any context.
        e.extend((0..*n).map(|k| Val::var(usize::MAX / 2 + k)));
        let h = rigid_head(g, &force(g, eval(g, &e, body)))?;
        if heads.contains(&h) {
            return None;
        }
        if h == want {
            found = Some(*con);
        }
        heads.push(h);
    }
    let con = found?;
    let info = &g.cons[con.0 as usize];
    let n = g.tys[info.ty.0 as usize].params.len() + info.fields.len();
    // Fresh unknowns in the same context as `m`: applied to the same arguments.
    let fresh: Rc<[Val]> = (0..n).map(|_| Val::Neutral(Head::Meta(g.fresh_meta()), Rc::new(args.to_vec()))).collect();
    if solve(g, l, m, args, &Val::Con(con, fresh)).is_err() {
        return None;
    }
    Some(unify(g, l, &Val::Neutral(Head::Meta(m), Rc::new(sp.to_vec())), other))
}

fn first_order(g: &Globals, l: usize, m: MetaId, sp: &[Elim], other: &Val) -> Option<Result<(), UnifyError>> {
    let (Elim::App(x, _), init) = sp.split_last()? else { return None };
    // Only where pattern unification can't apply: the last argument is not
    // a bound variable (`?f Int`). Otherwise the failure is real (a
    // variable escaping its scope, say).
    if matches!(x, Val::Neutral(Head::Var(_), s) if s.is_empty()) {
        return None;
    }
    let head = Val::Neutral(Head::Meta(m), Rc::new(init.to_vec()));
    match other {
        Val::Neutral(h @ (Head::Var(_) | Head::Meta(_)), sp2) => {
            let Some((Elim::App(y, _), init2)) = sp2.split_last() else { return Some(Err(UnifyError::NotApplied(m))) };
            Some(unify(g, l, &head, &Val::Neutral(h.clone(), Rc::new(init2.to_vec()))).and_then(|_| unify(g, l, x, y)))
        }
        Val::TyCon(id, args) if !args.is_empty() => {
            // The parameter the type takes last; one of its header's
            // dictionaries (`Box a +v : Ord v`) can't be left open.
            let s = *g.ty_order(*id).last()?;
            if g.is_ty_dict(*id, s) || s >= args.len() {
                return Some(Err(UnifyError::NotApplied(m)));
            }
            let last = &args[s];
            // `\y -> T … y …`, at level `l`.
            let ts: Vec<Tm> = args.iter().enumerate().map(|(k, a)| if k == s { Tm::Var(0) } else { quote(g, l + 1, a) }).collect();
            let lam = Tm::Lam(Rc::from("y"), Mult::Many, Icit::Expl, Rc::new(Tm::TyConApp(*id, ts)));
            let env = (0..l).map(Val::var).collect::<crate::core::Env>();
            let f = eval(g, &env, &lam);
            Some(unify(g, l, &head, &f).and_then(|_| unify(g, l, x, last)))
        }
        Val::TyCon(..) | Val::Pi(..) | Val::Univ(_) => Some(Err(UnifyError::NotApplied(m))),
        Val::Neutral(Head::Def(_), s) if s.is_empty() => Some(Err(UnifyError::NotApplied(m))),
        _ => None,
    }
}

/// The core's values written and read back (`crate::persist`): the
/// elaborated modules kept across builds (`elab::kept`).
mod kept {
    use super::*;
    use crate::persist::{Persist, R, W};
    use crate::{persist_enum, persist_newtype, persist_struct};

    persist_enum!(Mult { Zero, One, Many });
    persist_enum!(Icit { Expl, Impl });
    persist_enum!(Arrow { Fn, Once, Pos, Neg });
    persist_newtype!(DefId(a));
    persist_newtype!(TyId(a));
    persist_newtype!(ConId(a));
    /// An unknown: when marking (`W::marking`), recorded as referred to.
    impl Persist for MetaId {
        fn put(&self, w: &mut W) {
            if let Some(m) = &mut w.metas {
                m.push(self.0);
            }
            self.0.put(w)
        }
        fn get(r: &mut R) -> Option<MetaId> {
            Some(MetaId(Persist::get(r)?))
        }
    }
    persist_newtype!(Pos(a));
    persist_newtype!(Bound(a));
    persist_enum!(Lit { Num(a), Big(a), Str(a), Bytes(a) });
    persist_enum!(Prim { Add, Sub, Mul, Div, Rem, Neg, Eq, Ne, Lt, Le, Gt, Ge, Concat, Len, Index, Par, When, Builtin(a), Forall(a), SameValues, Have });
    persist_enum!(Tm {
        Var(a),
        Def(a),
        TyCon(a),
        Con(a),
        Meta(a),
        Univ(a),
        Pi(a, b, c, d, e, f),
        Lam(a, b, c, d),
        App(a, b, c, d, e),
        Let(a, b, c, d, e),
        Lit(a),
        Field(a, b, c, d),
        TyConApp(a, b),
        ConApp(a, b),
        PrimApp(a, b, c),
        Case(a, b),
        Known(a),
        Error,
        Shown(a)
    });
    persist_enum!(Shown { Function, Elided, Size, Bag(a) });
    persist_struct!(CaseTm { branches, lits, default, moot, arms, names });
    persist_newtype!(ArmNames(a));
    persist_struct!(Closure { env, body });
    persist_enum!(Head { Var(a), Meta(a), Def(a), Prim(a, b) });
    persist_enum!(Elim { App(a, b), Field(a, b), Case(a, b) });
    persist_enum!(Val { Neutral(a, b), Lam(a, b, c, d), Pi(a, b, c, d, e, f), Univ(a), TyCon(a, b), Con(a, b), Lit(a), Known(a), Error });
    persist_struct!(DefInfo { name, module, ty, body, opaque, sealed, free, measure });
    persist_struct!(TyInfo { name, module, params, ctors, is_record, is_abstract, is_resource, positive, negative, fixed, phantom, links, dicts, order, plain });
    persist_struct!(ConInfo { name, ty, tag, fields });
    persist_enum!(MetaEntry { Unsolved, Solved(a), Released });
    persist_struct!(MetaOrigin { name, owner, at, spine, is_type, arity });
    persist_enum!(Marked { Def(a), Ty(a), Con(a), Var { level, at, hidden_by, avoid }, Meta(a), Written { type_pos }, Local, Prelude { type_pos } });
    persist_enum!(PathStep { Field(a, b), Make });
    persist_enum!(Of { Names(a), Is(a) });
    persist_struct!(NamesCell { name, len, outer, of });
    persist_newtype!(Names(a));
    persist_struct!(WellKnown {
        bool_ty,
        true_con,
        false_con,
        nat,
        unit,
        unit_con,
        pair,
        pair_con,
        int,
        string,
        bytes,
        array,
        size,
        layouts,
        list,
        undecided,
        nil,
        cons,
        option,
        some,
        none,
        result,
        ok,
        err,
        future,
        cown,
        sched,
        io,
        io_once,
        debug,
        not,
        len,
        debug_insts,
        desc_params,
        class_fns,
        dict_fns
    });

    impl Persist for Globals {
        fn put(&self, w: &mut W) {
            let Globals {
                defs,
                tys,
                cons,
                metas,
                meta_origins,
                meta_scopes,
                op_metas,
                builds,
                seq_params,
                // Nothing is undecided between declarations.
                seq_decided: _,
                fuel,
                well_known,
                postponed,
                class_types_by_args,
                inst_types,
                errored,
                value_params,
                bounds,
                known,
                run_time_only,
                hidden,
                proved,
                fold_work,
                release,
                type_bases,
                alias_subject,
                alias_text,
                class_type_eqs,
                // Found once the whole program is elaborated.
                set_aside: _,
                set_aside_tys: _,
                // A cache of identity environments: made again as needed.
                ids: _,
                // Keys and digests worked out for this process's numbering
                // and addresses: worked out again.
                known_disk: _,
                // Whether this process keeps known values: its own.
                keeping: _,
                all_open: _,
                unfolds_left,
                delta,
                open_module,
            } = self;
            defs.put(w);
            tys.put(w);
            cons.put(w);
            // Marking, the unknowns' table isn't what refers to them: each
            // solution and origin is walked once its unknown is found
            // referred to (`Elab::release_metas`).
            if w.metas.is_none() {
                metas.put(w);
                meta_origins.put(w);
            }
            meta_scopes.put(w);
            op_metas.put(w);
            builds.put(w);
            seq_params.put(w);
            fuel.put(w);
            well_known.put(w);
            postponed.put(w);
            class_types_by_args.put(w);
            inst_types.put(w);
            errored.put(w);
            value_params.put(w);
            bounds.put(w);
            known.put(w);
            run_time_only.put(w);
            hidden.put(w);
            proved.put(w);
            fold_work.put(w);
            release.put(w);
            type_bases.put(w);
            alias_subject.put(w);
            alias_text.put(w);
            class_type_eqs.put(w);
            unfolds_left.put(w);
            delta.put(w);
            open_module.put(w);
        }

        fn get(r: &mut R) -> Option<Globals> {
            let mut g = Globals::new();
            g.defs = Persist::get(r)?;
            g.tys = Persist::get(r)?;
            g.cons = Persist::get(r)?;
            g.metas = Persist::get(r)?;
            g.meta_origins = Persist::get(r)?;
            g.meta_scopes = Persist::get(r)?;
            g.op_metas = Persist::get(r)?;
            g.builds = Persist::get(r)?;
            g.seq_params = Persist::get(r)?;
            g.fuel = Persist::get(r)?;
            g.well_known = Persist::get(r)?;
            g.postponed = Persist::get(r)?;
            g.class_types_by_args = Persist::get(r)?;
            g.inst_types = Persist::get(r)?;
            g.errored = Persist::get(r)?;
            g.value_params = Persist::get(r)?;
            g.bounds = Persist::get(r)?;
            g.known = Persist::get(r)?;
            g.run_time_only = Persist::get(r)?;
            g.hidden = Persist::get(r)?;
            g.proved = Persist::get(r)?;
            g.fold_work = Persist::get(r)?;
            g.release = Persist::get(r)?;
            g.type_bases = Persist::get(r)?;
            g.alias_subject = Persist::get(r)?;
            g.alias_text = Persist::get(r)?;
            g.class_type_eqs = Persist::get(r)?;
            g.unfolds_left = Persist::get(r)?;
            g.delta = Persist::get(r)?;
            g.open_module = Persist::get(r)?;
            Some(g)
        }
    }
}
