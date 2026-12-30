//! Elaboration: surface AST → core terms, with type checking (M1).
//!
//! Bidirectional checking with implicit arguments solved by pattern
//! unification. `match` is compiled to case trees with exhaustiveness
//! checking (#498). Predicates in constraints are type-checked as `Bool` and
//! recorded for the prover (M3).

mod classes;
pub use classes::shown_fn;
pub(crate) use classes::subst_text;
mod closed;
mod cowns;
mod effects;
pub mod complete;
mod decls;
mod expr;
mod descr;
mod eq;
mod errors;
pub mod exposed;
mod interval;
mod join;
pub mod kept;
mod given;
mod hidden;
pub use join::shown_fact;
pub use closed::Ran;
pub use interval::CODEGEN_WORK;
pub mod index;
pub(crate) mod order;
mod pattern;
mod dict_tys;
mod positivity;
mod qualify;
pub use qualify::{collect_unmarked, take_unmarked};
pub use pattern::BINDING_HELP;
mod reach;
mod inferred;
mod names;
mod refine;
mod promise;
pub mod seq;
pub mod settle;
mod template;
mod through;
mod tyeq;
pub mod stdlib;
pub mod termination;
pub mod testing;
mod making;
mod marks;
mod remade;
mod test_build;
mod twice;
pub mod unused;
pub mod levels;

use crate::core::*;
use crate::diag::Diagnostic;
use crate::source::{SourceFile, Span};
use crate::syntax::ast;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use crate::pvec::PVec;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Sym {
    Def(DefId),
    Ty(TyId),
    Con(ConId),
    /// The overloaded built-in `len` (#528)
    Len,
    Univ,
}

#[derive(Default)]
pub struct ModuleInfo {
    pub name: String,
    pub types: HashMap<String, Sym>,
    pub values: HashMap<String, Sym>,
    pub exported_types: HashSet<String>,
    pub exported_values: HashSet<String>,
    /// Names declared `internal` (§6 rule 10): seen like exports by the
    /// package's other modules, private outside it.
    pub internal_types: HashSet<String>,
    pub internal_values: HashSet<String>,
    /// Names it re-exports (`export import`, `internal import`, §6 rule
    /// 12): other modules' declarations, under the names it gives them.
    /// Each is in `exported_*` or `internal_*` too.
    pub reexported_types: HashMap<String, Sym>,
    pub reexported_values: HashMap<String, Sym>,
    /// Where each re-exported name is written in its `export import`, by
    /// name and namespace (`true`: a type).
    pub reexported_at: HashMap<(String, bool), Span>,
    /// Where each name an import list brings in unqualified is written, by
    /// name and namespace: the module's own imports, not the prelude's
    /// (§6 rule 13), which give way to them.
    pub imported_at: HashMap<(String, bool), Span>,
    /// Its imports with lists (§6 rule 15), in order.
    pub listed: Vec<Listed>,
    /// Names an import list gives declarations in place of their own (`x
    /// as y`), here or in a module this one imports the name from: where
    /// `y` is written after `as`, by name and namespace.
    pub alias_at: HashMap<(String, bool), (String, Span)>,
    /// Unqualified names brought in by imports.
    pub import_types: HashMap<String, Sym>,
    pub import_values: HashMap<String, Sym>,
    /// Qualifier (module name or alias) → module name.
    pub qualifiers: HashMap<String, String>,
    /// What its imports with errors may have brought.
    pub unread: Unread,
    /// The widest visibility of its instances (§6 rule 11), an
    /// instance's being the narrowest of its class's and its types'
    /// (`None`: it declares none). Until its instances are registered,
    /// `Public` if it declares any, so that a module still loading counts
    /// as giving something.
    pub instances: Option<Vis>,
    /// It didn't parse: its errors are reported, and importers see it empty.
    pub broken: bool,
}

/// What a module's imports with errors, which are reported, may have
/// brought: a name among it that means nothing here isn't another error
/// (§12 *Errors that follow from an error*).
#[derive(Default)]
pub struct Unread {
    pub names: HashSet<String>,
    pub qualifiers: HashSet<String>,
    /// Modules any of whose names a list may have, having an error.
    pub modules: Vec<String>,
    /// Any name, and any qualifier (`ast::Unread`).
    pub any_name: bool,
    pub any_qualifier: bool,
}

/// An import with a list (§6 rule 15): the module it is of, its path as
/// written, and the names in the list.
pub struct Listed {
    pub module: String,
    pub path: String,
    pub names: Vec<ListedName>,
}

/// A name in an import's list: the name in the module it is of, where that
/// is written, and the name here.
pub struct ListedName {
    pub name: String,
    pub at: Span,
    pub local: String,
}

impl ModuleInfo {
    /// What the type (`ty_ns`) or value `name` is to a module importing
    /// this one: its own declaration, or one it re-exports (§6 rule 12).
    /// Whether the importer sees it is `shows`'s to say.
    pub fn sym(&self, name: &str, ty_ns: bool) -> Option<Sym> {
        let (own, re) = if ty_ns { (&self.types, &self.reexported_types) } else { (&self.values, &self.reexported_values) };
        own.get(name).or_else(|| re.get(name)).copied()
    }

    /// The names it re-exports `sym` by, each with whether it is a type's:
    /// `declared`, the name it is declared by, first, then the shortest,
    /// then in order.
    pub fn reexports_sym(&self, sym: Sym, declared: &str) -> Vec<(&String, bool)> {
        let types = self.reexported_types.iter().map(|(n, s)| (n, true, s));
        let values = self.reexported_values.iter().map(|(n, s)| (n, false, s));
        let mut names: Vec<(&String, bool)> = types.chain(values).filter(|(_, _, s)| **s == sym).map(|(n, t, _)| (n, t)).collect();
        names.sort_by_key(|(n, t)| (n.as_str() != declared, n.len(), *n, *t));
        names
    }

    /// Where the name `name` (a type's when `ty_ns`) was given to what it
    /// names here by `as` (`alias_at`), if it was. The module's own
    /// declaration of the name is by its own.
    pub fn renamed_at(&self, name: &str, ty_ns: bool) -> Option<&(String, Span)> {
        let own = if ty_ns { &self.types } else { &self.values };
        self.alias_at.get(&(name.to_string(), ty_ns)).filter(|_| !own.contains_key(name))
    }

    /// Whether `name` (a type when `ty_ns`) is a name it re-exports.
    pub fn reexports(&self, name: &str, ty_ns: bool) -> bool {
        if ty_ns { self.reexported_types.contains_key(name) } else { self.reexported_values.contains_key(name) }
    }

    /// Whether another module sees the type (`ty_ns`) or value `name`
    /// this module declares: exported, or `internal` and seen from a
    /// module of the same package (§6 rule 10).
    pub fn shows(&self, name: &str, ty_ns: bool, same_package: bool) -> bool {
        let (exported, internal) =
            if ty_ns { (&self.exported_types, &self.internal_types) } else { (&self.exported_values, &self.internal_values) };
        exported.contains(name) || same_package && internal.contains(name)
    }

    /// Whether it gives a module importing it anything (§6 rule 11): a
    /// declaration that module sees (`same_package`: `internal` ones too),
    /// or an instance whose class and types it can name.
    pub fn gives(&self, same_package: bool) -> bool {
        let named = if same_package { Vis::Package } else { Vis::Public };
        self.instances.is_some_and(|v| v >= named)
            || self.broken
            || !self.exported_types.is_empty()
            || !self.exported_values.is_empty()
            || same_package && !(self.internal_types.is_empty() && self.internal_values.is_empty())
    }

    /// Whether `name` is `internal` here, as a type (`ty_ns`) or value.
    pub fn is_internal(&self, name: &str, ty_ns: bool) -> bool {
        if ty_ns { self.internal_types.contains(name) } else { self.internal_values.contains(name) }
    }
}

/// Who sees a declaration outside its module (§6), from the fewest to
/// the most.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Vis {
    Private,
    /// `internal`: the package's other modules (§6 rule 10).
    Package,
    /// `export`: every importer.
    Public,
}

impl Vis {
    pub fn of(d: &crate::syntax::ast::Decl) -> Vis {
        match (d.export, d.internal) {
            (crate::syntax::ast::Export::No, _) => Vis::Private,
            (_, true) => Vis::Package,
            (_, false) => Vis::Public,
        }
    }

    /// The same, for what a declaration's visibility gives its
    /// constructors: none, where its type is abstract.
    pub fn unless(self, hidden: bool) -> Vis {
        if hidden { Vis::Private } else { self }
    }
}

/// The binder of explicit parameter `k`, given the leading implicit
/// binders and the implicit ones among the explicit (#161).
pub fn expl_binder(n_implicit: usize, inner: &[usize], k: usize) -> usize {
    let mut b = n_implicit + k;
    for i in inner {
        if *i <= b {
            b += 1;
        }
    }
    b
}

/// The explicit parameter binder `b` is, if it is one.
pub fn expl_index(n_implicit: usize, inner: &[usize], b: usize) -> Option<usize> {
    if b < n_implicit || inner.contains(&b) {
        return None;
    }
    Some(b - n_implicit - inner.iter().filter(|i| **i < b).count())
}

/// Per-function facts used by the termination and usage checks.
#[derive(Clone, Default)]
pub struct FnMeta {
    pub name: String,
    pub span: Span,
    pub partial: bool,
    pub decreasing: bool,
    pub is_fn: bool,
    /// An instance's function or a class's default: never `partial` (its
    /// class's signature promises a total function).
    pub member: bool,
    /// Explicit parameter names and multiplicities, in order.
    pub params: Vec<(String, Mult, Span)>,
    pub n_implicit: usize,
    /// Implicit binders among the explicit ones (#161): see `Sig`.
    pub inner: Vec<usize>,
    pub builtin: bool,
    /// The result's name, if it has one (`-> y`).
    pub result: Option<String>,
}

impl FnMeta {
    /// Its binders: implicit and explicit.
    pub fn n_binders(&self) -> usize {
        self.n_implicit + self.inner.len() + self.params.len()
    }
}

/// A closed lemma whose statement can run (§7.2): decided by running it,
/// never by the prover.
#[derive(Clone)]
pub struct ClosedLemma {
    pub module: String,
    /// Its `ensures`, where what running it finds is reported.
    pub span: Span,
    pub def: DefId,
    /// Its preconditions, in order: closed `Bool` terms run before `tm`.
    pub pres: Vec<Tm>,
    /// Its statement: its `let`s around its `ensures`, a closed `Bool` term.
    pub tm: Tm,
    /// Where its `ensures` is an `==`: its sides, each under its `let`s,
    /// and the type compared at, so a false one shows them as values of it
    /// (a `Char` as `c'a'`).
    pub sides: Option<(Tm, Tm, Tm)>,
    /// Where nothing fixes a type in it: what is proved if running it can't
    /// tell whether it is so at every type (`Ran::Open`).
    pub open: Option<KeptOb>,
}

#[derive(Clone, Debug)]
pub struct CallRec {
    pub caller: DefId,
    pub callee: DefId,
    /// For each explicit argument: Some(p) if it is a strict structural subterm of the caller's parameter p.
    pub args: Vec<Option<usize>>,
    /// For each explicit argument: Some(p) if it is the caller's parameter p
    /// itself, passed on unchanged (#109).
    pub same: Vec<Option<usize>>,
    pub span: Span,
    /// `(i, c)`: `args[i]` holds only if condition `c` does (an element
    /// promise read from a body, decided once the module's bodies are
    /// checked; #102). Otherwise `args[i]` is `None`.
    pub conds: Vec<(usize, u32)>,
    /// What brings it in, if the call isn't written there: a signature,
    /// a type, or a constructor's invariants (`spec_calls`), as a note
    /// names it (`the signature of `g``).
    pub through: Option<Text>,
    /// `callee` is an instance's dictionary of this module: what it is
    /// given to (`f` in `f x`), then the instances whose dictionaries it is
    /// given in, outermost first (§9.8).
    pub used: Vec<DefId>,
    /// Compiled: not in a proof or a type, where a dictionary is only the
    /// functions used of it.
    pub code: bool,
    /// Whether measures are compared at its arguments, where a use brings
    /// it in; `None` for one written there, whose head says
    /// (`Elab::saturated_heads`).
    pub compared: Option<bool>,
}

/// A use whose conditions' calls are found once what they are at (their
/// dictionaries, implicit arguments) is known (`Elab::spec_calls`).
#[derive(Clone)]
pub struct PendingUse {
    pub cx: Cx,
    pub call: Tm,
    pub span: Span,
    /// Where its head is.
    pub head: Span,
    pub owner: DefId,
    /// In a proof or a type, where a class's function or lemma at a known
    /// instance is the instance's own (§9.8).
    pub ghost: bool,
    /// What the arguments it lacks may be, where it is a function value.
    pub called: Called,
    /// The type equations that hold there (#209).
    pub givens: Vec<tyeq::Given>,
}

/// What a function value is called with, where it is given: a name there is
/// as a lambda around a call of it.
#[derive(Clone, Default)]
pub struct Called {
    /// The first explicit argument, if a part of a parameter (#102).
    pub elem: Option<ElemSub>,
    /// The function type expected there, whose refinements its arguments
    /// meet.
    pub ty: Option<Val>,
}

/// Where a function value passed to a call gets its argument (#102): a
/// strict part of the caller's parameter `p`, if condition `cond` holds
/// (`None`: it does, from the callee's signature).
#[derive(Clone, Copy, Debug)]
pub struct ElemSub {
    pub p: usize,
    pub cond: Option<u32>,
}

/// One use of a parameter in a function's body (#102): the parameters `j`
/// it is a function called only with strict parts of here, each if a
/// condition holds. Empty: any other use, which promises nothing.
pub type ParamUse = Vec<(usize, Option<u32>)>;

/// A promise `(callee, k, j)`: `k` is called only with strict parts of `j` (#102).
pub type ElemAlt = (DefId, usize, usize);

/// A function parameter's precondition `pred … j … x …` (#102): `k` and
/// `j` are explicit parameters of the function; `c` and `s` are the
/// explicit argument positions of `pred` that `j` and the subject fill.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ElemPromise {
    pub k: usize,
    pub j: usize,
    pub pred: DefId,
    pub c: usize,
    pub s: usize,
}

#[derive(Clone)]
pub struct Local {
    pub name: Name,
    pub ty: Val,
    pub mult: Mult,
    /// λ-bound (as opposed to let-defined); metas abstract over bound locals.
    pub bound: bool,
    /// This local *is* explicit parameter p of the current function.
    pub param: Option<usize>,
    /// This local is a strict structural subterm of parameter p.
    pub sub: Option<usize>,
    /// ... if this condition holds (an element of a list passed to a
    /// function whose promise is read from its body, #102).
    pub sub_cond: Option<u32>,
    /// Where its name is bound, if known (for the index, §15.5).
    pub span: Option<Span>,
    /// A parameter whose refinements mention later parameters (#102): its
    /// type with them, which a use of it has. `ty` is the type without
    /// them, over the locals before it, as every local's type is.
    pub refined: Option<Val>,
    /// The term that defined it, over the locals before it: a `let`'s, or
    /// the part of a value a pattern takes. None for a bound local and for
    /// one defined by a value alone.
    pub def: Option<Rc<Tm>>,
    /// For a bound local that is a part of a value taken apart (a field a
    /// `match` takes): the term of that value, over the locals before it.
    /// What its value refers to, it may refer to.
    pub part_of: Option<Rc<Tm>>,
    /// What it is known to be at compile time, once asked
    /// (`Elab::known_local`).
    pub known: std::cell::OnceCell<Option<Rc<Tm>>>,
    /// An `if`'s condition, which the `match` it is takes apart: its
    /// value is used where it is, never named by this local (to the
    /// prover, or in a type).
    pub in_place: bool,
}

/// A type application whose conditions on its parameters are asked later
/// (`Elab::ty_cond_defer`): with the context it was written in, whose locals
/// after the signature's are a function type's own parameters (#949).
#[derive(Clone)]
pub struct DeferredCond {
    pub span: Span,
    pub tid: TyId,
    pub env: Vec<Val>,
    pub cx: Cx,
}

#[derive(Clone, Default)]
pub struct Cx {
    /// The locals' values. Each part of a context is persistent, so a copy
    /// shares it: a context kept for later, as a constraint left until the
    /// module's bodies are checked keeps the one it was made in, costs
    /// nothing to keep however many locals are in scope.
    pub env: Env,
    pub locals: PVec<Rc<Local>>,
    /// The levels of the λ-bound locals (`Local::bound`), in order: what an
    /// unknown abstracts over, and where a dictionary in scope is, without
    /// a walk over every local.
    bound: PVec<usize>,
    /// The locals' names, kept apart so that a constraint left for later
    /// keeps them without a copy (`names`).
    names: Names,
    /// Elaborating a type position (after `~`): `Uname`s prefer the type namespace (#521).
    pub type_pos: bool,
    /// Facts in scope (§7.1), in order.
    pub facts: PVec<Fact>,
    /// The levels of the locals of each name, outermost first, so that a
    /// name is looked up in scope (`lookup`, `Scope::count`) in time
    /// logarithmic in the number of names, not linear in the locals.
    named: crate::pmap::PMap<Name, PVec<usize>>,
    /// The levels of the defined locals holding each value made of others
    /// (`crate::core::shared_node`), outermost first: a value one holds is
    /// quoted as its name (`held`), so a chain of `let`s isn't the whole
    /// chain again at each one.
    holding: crate::pmap::PMap<usize, PVec<usize>>,
    /// The levels of the defined locals holding each application, by its
    /// idents' hash (`crate::core::spine_idents`), outermost first: an
    /// application with more eliminations (`a1.count`) is the local with
    /// them (`held_part`).
    holding_apps: crate::pmap::PMap<u64, PVec<usize>>,
    /// In the proof of a lemma that concludes a `forall`, the levels of its
    /// variables (#635): the goal's fresh values, at which a `forall` in
    /// scope is given (#912).
    pub goal_vars: Vec<usize>,
    /// The levels of the type variables of polymorphic values being built
    /// (a dictionary's field for a class's function with type variables of
    /// its own, §9.8), in order: each call passes their descriptors (§9.11),
    /// as it does a function's type parameters.
    pub described: PVec<usize>,
    /// Values known to be a constructor here, for computing types (§5.2):
    /// an `if`'s condition is `True` in its `then` branch and `False` in
    /// its `else` branch, as a `match`'s arm sees the value matched as its
    /// constructor. Each value, then what it is.
    pub known_as: PVec<(Val, Val)>,
}

impl Scope for Cx {
    fn len(&self) -> usize {
        self.locals.len()
    }
    fn name(&self, level: usize) -> &Name {
        &self.locals[level].name
    }
    fn at(&self, level: usize) -> Option<u32> {
        self.locals[level].span.map(|s| s.start)
    }
    fn count(&self, x: &str) -> usize {
        self.named.get(x).map_or(0, |ls| ls.len())
    }
    fn unnamed(&self, level: usize) -> Option<crate::core::Unnamed> {
        if self.locals[level].name.starts_with('$') { self.names.unnamed(level) } else { None }
    }
}

impl Cx {
    pub fn lvl(&self) -> usize {
        self.locals.len()
    }
    pub fn env(&self) -> Env {
        self.env.clone()
    }
    /// The type a use of local `l` has: with the refinements that mention
    /// later parameters, for such a parameter (#102).
    pub fn ty_of(&self, l: usize) -> Val {
        self.locals[l].refined.clone().unwrap_or_else(|| self.locals[l].ty.clone())
    }
    /// The locals' names, outermost first.
    pub fn names(&self) -> Names {
        self.names.clone()
    }
    /// Local `l`, to change: this context's own copy of it (each local is
    /// shared, so that a copy of the context, an obligation's, costs a
    /// pointer per local it copies).
    pub fn local_mut(&mut self, l: usize) -> &mut Local {
        Rc::make_mut(&mut self.locals[l])
    }
    pub fn bind(&mut self, name: &str, ty: Val, mult: Mult) -> usize {
        let l = self.lvl();
        self.env.push(Val::var(l));
        self.bound.push(l);
        self.name_more(name, l);
        self.names.push(Rc::from(name));
        self.locals.push(Rc::new(Local { name: Rc::from(name), ty, mult, bound: true, param: None, sub: None, sub_cond: None, span: None, refined: None, def: None, part_of: None, known: Default::default(), in_place: false }));
        l
    }
    pub fn define(&mut self, name: &str, ty: Val, val: Val, mult: Mult) -> usize {
        self.define_holding(name, ty, val, mult, true)
    }
    /// `define`; where not `holds`, the value isn't quoted as this local
    /// (`held`): an `if`'s condition, which no name holds.
    pub fn define_holding(&mut self, name: &str, ty: Val, val: Val, mult: Mult, holds: bool) -> usize {
        let l = self.lvl();
        if let Some(k) = crate::core::shared_node(&val).filter(|_| holds) {
            let mut ls = self.holding.get(&k).cloned().unwrap_or_default();
            ls.push(l);
            self.holding.insert(k, ls);
        }
        if let Some(k) = crate::core::app_key(&val).filter(|_| holds) {
            let mut ls = self.holding_apps.get(&k).cloned().unwrap_or_default();
            ls.push(l);
            self.holding_apps.insert(k, ls);
        }
        self.env.push(val);
        self.name_more(name, l);
        self.names.push(Rc::from(name));
        self.locals.push(Rc::new(Local { name: Rc::from(name), ty, mult, bound: false, param: None, sub: None, sub_cond: None, span: None, refined: None, def: None, part_of: None, known: Default::default(), in_place: false }));
        l
    }
    /// `define`, by term `def` (over the locals before it) whose value is `val`.
    pub fn define_by(&mut self, name: &str, ty: Val, val: Val, mult: Mult, def: Tm) -> usize {
        let l = self.define(name, ty, val, mult);
        let def = Rc::new(levels::without_haves(def));
        // One the source doesn't name is shown as its definition.
        if name.starts_with('$') {
            self.say_of(l, crate::core::Of::Is(def.clone()));
        }
        self.local_mut(l).def = Some(def);
        l
    }
    /// The innermost local, at `l`, names another or is unnamed
    /// (`crate::core::Of`): how a message shows one the source doesn't name.
    pub fn say_of(&mut self, l: usize, of: crate::core::Of) {
        debug_assert_eq!(l + 1, self.lvl());
        self.names.pop();
        self.names.push_of(self.locals[l].name.clone(), of);
    }
    pub fn pop(&mut self) {
        let n = self.lvl().saturating_sub(1);
        self.truncate(n);
    }
    /// The local at `level` is named `name`.
    fn name_more(&mut self, name: &str, level: usize) {
        let mut ls = self.named.get(name).cloned().unwrap_or_default();
        ls.push(level);
        self.named.insert(Rc::from(name), ls);
    }
    pub fn truncate(&mut self, n: usize) {
        for l in n..self.lvl() {
            let name = self.locals[l].name.clone();
            let mut ls = self.named.get(&*name).cloned().unwrap_or_default();
            ls.pop();
            if ls.is_empty() {
                self.named.remove(&*name);
            } else {
                self.named.insert(name, ls);
            }
            if let Some(k) = crate::core::shared_node(&self.env[l]) {
                let mut ls = self.holding.get(&k).cloned().unwrap_or_default();
                if ls.last() == Some(&l) {
                    ls.pop();
                }
                if ls.is_empty() {
                    self.holding.remove(&k);
                } else {
                    self.holding.insert(k, ls);
                }
            }
            if let Some(k) = crate::core::app_key(&self.env[l]) {
                let mut ls = self.holding_apps.get(&k).cloned().unwrap_or_default();
                if ls.last() == Some(&l) {
                    ls.pop();
                }
                if ls.is_empty() {
                    self.holding_apps.remove(&k);
                } else {
                    self.holding_apps.insert(k, ls);
                }
            }
        }
        self.env.truncate(n);
        self.names.truncate(n);
        self.locals.truncate(n);
        while self.bound.last().is_some_and(|l| *l >= n) {
            self.bound.pop();
        }
        while self.described.last().is_some_and(|l| *l >= n) {
            self.described.pop();
        }
        // In order of the levels they were added at.
        while self.facts.last().is_some_and(|f| f.lvl > n) {
            self.facts.pop();
        }
    }
    /// The innermost defined local holding `v` itself (a copy of its
    /// value, not an equal one), if any.
    pub fn held(&self, v: &Val) -> Option<usize> {
        let k = crate::core::shared_node(v)?;
        self.holding.get(&k)?.last().copied()
    }
    /// `v` quoted at this context's level, each value a local holds in it
    /// as that local (`held`); `v` itself as it is, even if one holds it.
    pub fn quote_held(&self, g: &crate::core::Globals, v: &Val) -> Tm {
        crate::core::quote_by(g, self.lvl(), v, &Held { cx: self, own: crate::core::shared_node(v) })
    }
    /// The innermost defined local holding the longest proper prefix of
    /// the application of `h` to `sp` (a copy of each of its parts), with
    /// the prefix's length; not one holding `own`.
    fn held_part(&self, h: &Head, sp: &[crate::core::Elim], own: Option<usize>) -> Option<(usize, usize)> {
        crate::core::held_prefix(h, sp, own, |k| self.holding_apps.get(&k).into_iter().flat_map(|ls| ls.iter().copied()), |l| &self.env[l])
    }
    pub fn assume(&mut self, fact: Val) {
        self.facts.push(Fact { lvl: self.locals.len(), v: fact, by: By::Scope });
    }
    /// A `have`'s fact: a lemma's, or one it proves itself.
    pub fn assume_have(&mut self, fact: Val) {
        self.facts.push(Fact { lvl: self.locals.len(), v: fact, by: By::Have });
    }
    /// The level of the innermost local named `name`.
    pub fn lookup(&self, name: &str) -> Option<usize> {
        self.named.get(name).and_then(|ls| ls.last().copied())
    }
    pub fn var(&self, lvl: usize) -> Tm {
        Tm::Var(self.lvl() - lvl - 1)
    }
    /// The levels of the λ-bound locals, outermost first.
    pub fn bound(&self) -> impl DoubleEndedIterator<Item = usize> + '_ {
        self.bound.iter().copied()
    }
}

/// The values the locals of `cx` hold, for `Cx::quote_held`: not `own`.
struct Held<'a> {
    cx: &'a Cx,
    own: Option<usize>,
}

impl crate::core::Holds for Held<'_> {
    fn whole(&self, x: &Val) -> Option<usize> {
        self.cx.held(x).filter(|_| self.own.is_none() || crate::core::shared_node(x) != self.own)
    }
    fn part(&self, h: &Head, sp: &[crate::core::Elim]) -> Option<(usize, usize)> {
        self.cx.held_part(h, sp, self.own)
    }
}

/// A constraint on an operator's operand type, checked after the declaration (#528).
#[derive(Clone)]
pub struct Deferred {
    pub ty: Val,
    pub kind: OpClass,
    pub span: Span,
    pub what: Text,
    pub lvl: usize,
    pub names: Names,
    /// The function whose body this is in.
    pub owner: Option<DefId>,
    /// The type equations that hold there (#209).
    pub givens: Vec<tyeq::Given>,
    /// The context there, for `==`'s `Eq` (#1274): the dictionaries in
    /// scope.
    pub scope: Option<Cx>,
    /// A number literal's context and value: a type it is given later (by a
    /// use of a value holding it, `let xs = [0]` then `xs` as a `List Pos`)
    /// that is a refinement alias is one it must satisfy (§7.1).
    pub lit: Option<(Cx, Tm)>,
    /// An operator whose operands' type wasn't known where it is (§9.8):
    /// a number's or a class's function, decided once the type is known.
    pub site: Option<OpSite>,
    /// `==` or `!=` with `None` written as one side: the other side, as a
    /// diagnostic quotes it, and whether it is one term (an argument as it
    /// is, without parentheses), for the `help:` naming `is_some` or
    /// `is_none` where what the `Option` holds can't be compared (E0263).
    pub none_test: Option<(Text, bool)>,
}

/// An operator written where its operands' type isn't known (`\p -> p + p`):
/// its term is an unknown function, `meta` applied to the locals in scope,
/// applied to the operands. It is a class's function if the type has an
/// instance of the operator's class, else the built-in operator.
#[derive(Clone)]
pub struct OpSite {
    pub op: SiteOp,
    pub meta: MetaId,
    /// The unknown function's term in `cx`.
    pub head: Tm,
    pub cx: Cx,
    /// The operator, for the class's function's call.
    pub span: Span,
    /// The type of arithmetic's result (`+ - *`, negation), an unknown
    /// settled as a number's (`ArithResult`, or negation's when decided) or,
    /// for a class's function, its result.
    pub result: Option<Val>,
}

/// The operator an `OpSite` is: a binary one (`+`, `<`), or negation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SiteOp {
    Binary(crate::syntax::token::Op),
    Neg,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OpClass {
    Numeric,
    Ordered,
    Concat,
    HasLen,
    /// `==`/`!=` in compiled code: no functions (#614).
    Comparable,
    /// An operator decided to be a class's function (§9.8): nothing more
    /// to check.
    Class,
}

/// A use of a generic function in compiled code: its type parameters'
/// arguments, for the descriptors it needs (#170).
#[derive(Clone)]
pub struct Inst {
    pub caller: Option<DefId>,
    pub callee: DefId,
    /// The arguments of the callee's leading binders, by position: its
    /// leading implicit ones, and, where it is applied, those up to its
    /// last explicit type parameter given (`shown (pick b) x`).
    pub args: Vec<Val>,
    pub lvl: usize,
    pub names: Names,
    /// The levels of type variables, other than the caller's parameters,
    /// whose descriptors the caller is given (`Cx::described`).
    pub described: Vec<usize>,
    pub span: Span,
}

/// Why a function's type parameter must be described (#170): the function
/// that shows it, and that parameter's name.
#[derive(Clone)]
pub struct EqReq {
    pub root: DefId,
    pub param: Name,
}

/// A function parameter of a class's function, at a refinement alias,
/// that the instance may give values of the class's type to (#226), with
/// where it gives them, as a message says it.
#[derive(Clone, Debug, PartialEq)]
pub struct AliasParam {
    pub name: Text,
    /// What the instance may give it, at its first place where it isn't of
    /// the alias: `a value that isn't a `Nat``, `a function whose results
    /// aren't `Nat`s`.
    pub gives: Text,
    /// What it must be given instead: `` `Nat`s ``, `functions whose
    /// results are `Nat`s`.
    pub only: Text,
    /// The type of the values it is given at the base (`Int`, `Int ->
    /// Int`), and, where those aren't the alias itself, its type at the
    /// alias, a signature for it that would do.
    pub accepts: Text,
    pub example: Option<Text>,
}

/// Predicates recorded for the prover (M3).
/// What an obligation is for; decides how a failure is reported (§7.1).
#[derive(Clone, Debug, PartialEq)]
pub enum ObKind {
    Pre { callee: Text },
    Post { func: Text, at: Span },
    Invariant { con: Text },
    /// A condition on a type's parameters, where the type is applied (#136):
    /// the type's name and the application as written.
    TypeParams { ty: Text, written: Text },
    /// The same where a constructor of the type is used, its parameters
    /// found, not written: the type's name (`KeptOb::built`).
    BuiltParams { ty: Text },
    /// What a part of such a parameter's value must satisfy: the type's
    /// name and the parameter's type (`ns~List Nat`, `Elab::check_inferred`).
    BuiltInside { ty: Text, want: Text },
    /// The same of a parameter of a function called.
    PreInside { callee: Text, want: Text },
    /// A behaviour must hand back contents of the cown's refinement (§8.5).
    CownInvariant { alias: Text },
    /// A value checked against a refinement alias from a type argument (#554).
    Refined { alias: Text, value: Text },
    /// A refinement replaced by another in a type (#575, #579): for any value
    /// of `sub`, the predicates of `sup` hold. `exact`: in an invariant
    /// place, where the two must match, compared both ways.
    Weaken { role: WeakenRole, value: Text, sub: Text, sup: Text, callee: Option<Text>, exact: Option<Box<Exact>> },
    /// A wanted type equation's two sides have different refinements at a
    /// place (§9.3): for any value of `sub`, the predicates of `sup` hold.
    /// `why`: what needs the equation, and its sides here.
    TypeEq { why: Text, sub: Text, sup: Text },
    /// A `when`'s cowns differ (§8.5): two of them as written. `held`: the
    /// first's binder, where both are written the same. `caller`: the
    /// function, where both are its parameters. `unlike`: their types, as
    /// shown, where they differ here but may be equal (`Cown a`, `Cown
    /// Nat`): `!=` can't compare them.
    DistinctCowns { first: Text, second: Text, held: Option<Text>, caller: Option<Text>, unlike: Option<(Text, Text)> },
    NatSub,
    /// A recursive call must make the caller's `decreasing` measure smaller.
    /// `via`: for a call a use brings in with the conditions of what it
    /// uses (`spec_calls`), which those are and the call. `uneven`: the
    /// callee's measure, where it has another number of parts.
    Measure { func: Text, measure: Text, via: Option<Text>, uneven: Option<Uneven> },
    Div,
    Index,
    Lemma { name: Text },
    /// A predicate on a class's type, for every value of the type an
    /// instance gives it (#176): the class's type (`Encoding.Unit`) and the
    /// type given (`Nat`). `base`: or on a value inside it, where the
    /// class's type has a base type (`List U8`) that has one there.
    ClassType { name: Text, given: Text, base: Option<Text> },
    /// An instance's function with a signature of its own (#225): a
    /// precondition of it that the class's don't imply (`pre`), or a
    /// postcondition of the class's that the instance's don't imply. The
    /// class's declaration of the function, as written. `at`: a refinement
    /// inside a parameter's (`pre`) or the result's type: its name, its
    /// type in the instance, and in the class.
    Refines { class: Text, member: Text, pre: bool, declared: (String, Span), at: Option<(Text, Text, Text)> },
    /// A class used at a refinement alias runs the instance of the type the
    /// alias stands for (#226): a value of the class's type that instance
    /// gives must be of the alias. The class, the alias and its type, the
    /// class's function; where the use is a call, its text, else the
    /// function's parameter the instance may give values of the type to
    /// (`param`), or neither: a result, at any arguments. `inside`: a
    /// value inside the result (`Some`'s), not the result itself.
    /// `whole`: a part of the result checked as one (under a recursive
    /// type, or a function): its type at the alias and at the base.
    /// `inst`: the instance that runs, at its types (`Conv Bool Int`).
    AtAlias { class: Text, inst: Text, alias: Text, base: Text, member: Text, call: Option<Text>, param: Option<AliasParam>, inside: bool, whole: Option<(Text, Text)> },
    /// A call of a class's function at a known instance whose function
    /// requires less than the class's: a refinement of the class's result
    /// type (the alias, the result itself or a value `inside` it), which
    /// the class promises only where its preconditions (`pres`, as
    /// written) hold. The call, the instance (`Pos Box`), the function.
    KnownResult { call: Text, alias: Text, inside: bool, pres: Text, inst: Text, member: Text },
    Auto,
    Have,
    /// A case a `match` leaves out can't occur there (#633 e): its pattern.
    /// `binding`: the pattern of a `let`, a lambda's parameter or `<-`,
    /// not a `match`.
    Uncovered { case: Text, binding: bool },
}

/// Conditions asked whether they can all hold (E0457): a declaration's
/// preconditions, a type's conditions on its parameters, a constructor's
/// invariants, an alias's predicates. `ob` proves `false` from them, an
/// error when it is proved.
#[derive(Clone)]
pub struct Vacuity {
    pub ob: KeptOb,
    pub kind: VacuityKind,
    /// The declaration's name, and where it is written.
    pub name: Text,
    pub at: Span,
    /// Each fact of `ob` that is one of the conditions, as written.
    pub conds: Vec<Option<Text>>,
    /// A constructor's type, by its name's span: not reported when the
    /// type's conditions are.
    pub within: Option<Span>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum VacuityKind {
    /// A function's or lemma's preconditions; its explicit parameters.
    Pre { params: Vec<Text>, lemma: bool },
    TypeParams,
    Fields,
    /// A type alias's predicates on the name it binds.
    Alias { subject: Text },
    /// The predicates on a class's type (`type Unit : u~Unit, u < 256`).
    ClassType { subject: Text },
}

/// Where a branch was entered, asked whether it can be reached (#633 d).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeKind {
    /// A `match` arm, at its pattern.
    Arm,
    /// An `if`'s first branch, at its condition.
    Then,
    /// An `if`'s `else` branch, at its condition.
    Else,
    /// A `match` arm whose constructor's type equations may contradict the
    /// value's type by their refinements (§5.2), at its pattern: by those
    /// and the facts before it alone. What it says is its `ob`'s text.
    Types,
    /// A body whose type equations may contradict each other by their
    /// refinements (§9.3). What it says is its `ob`'s text.
    Body,
}

/// A branch to report if its facts contradict each other (W022).
#[derive(Clone)]
pub struct Probe {
    pub ob: KeptOb,
    pub kind: ProbeKind,
    /// The code the branch runs: a branch inside one reported isn't reported.
    pub region: Span,
    /// How many of the facts were in scope before the `match` or `if`.
    pub before: usize,
}

/// Where a refinement is weakened (#575, #579).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WeakenRole {
    /// The values a type holds (`List (n~Int, n >= 6)` as `List Big`).
    Element,
    /// A function's parameter: the function is given more than it accepts.
    Param,
    /// A function's result: it may return less than is promised.
    Result,
    /// The values a type marked `-` takes (`Sink Small` as `Sink Nat`): it
    /// is given more than it accepts.
    Taken,
}

/// Two refinements in an invariant place (§7.5): each must imply the
/// other. As shown: the found and the expected one, why they must match,
/// and how to fix it, if there is an obvious way.
#[derive(Clone, Debug, PartialEq)]
pub struct Exact {
    pub found: Text,
    pub expected: Text,
    pub note: Text,
    pub help: Option<Text>,
}

/// A local in an obligation's context.
#[derive(Clone, Copy)]
pub struct ObLocal<'a> {
    pub name: &'a Name,
    pub ty: &'a Val,
    /// The value of a `let`-bound local.
    pub def: Option<&'a Val>,
    /// Its type with refinements that mention later locals (#102).
    pub refined: Option<&'a Val>,
    /// Where its name is bound, if known.
    pub at: Option<u32>,
}

/// An obligation's locals, as the prover sees them (`ObLocal`): the
/// locals of the context it was made in and their values, shared with it.
#[derive(Clone, Default)]
pub struct ObLocals {
    env: Env,
    locals: PVec<Rc<Local>>,
}

impl ObLocals {
    pub fn len(&self) -> usize {
        self.locals.len()
    }

    pub fn is_empty(&self) -> bool {
        self.locals.is_empty()
    }

    /// Local `l`, as the prover sees it.
    pub fn get(&self, l: usize) -> Option<ObLocal<'_>> {
        Some(Self::local(self.locals.get(l)?, self.env.get(l)?))
    }

    fn local<'a>(x: &'a Local, v: &'a Val) -> ObLocal<'a> {
        ObLocal { name: &x.name, ty: &x.ty, refined: x.refined.as_ref(), def: if x.bound || x.in_place { None } else { Some(v) }, at: x.span.map(|s| s.start) }
    }

    /// Local `l`'s type.
    pub fn ty(&self, l: usize) -> &Val {
        &self.locals[l].ty
    }

    pub fn iter(&self) -> impl Iterator<Item = ObLocal<'_>> + '_ {
        self.locals.iter().zip(self.env.iter()).map(|(x, v)| Self::local(x, v))
    }
}

/// An obligation's facts, as the prover sees them: those of the context it
/// was made in, shared with it (the first `from` left out, after the first
/// `to` too), then any given it later.
#[derive(Clone)]
pub struct ObFacts {
    shared: PVec<Fact>,
    from: usize,
    to: usize,
    more: Vec<Val>,
}

impl ObFacts {
    fn new(shared: PVec<Fact>, more: Vec<Val>) -> ObFacts {
        ObFacts { to: shared.len(), shared, from: 0, more }
    }

    pub fn len(&self) -> usize {
        self.to - self.from + self.more.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn iter(&self) -> impl Iterator<Item = &Val> + Clone + '_ {
        self.shared.iter().skip(self.from).take(self.to - self.from).map(|f| &f.v).chain(&self.more)
    }

    /// Every fact known where the obligation was made that isn't a
    /// `have`'s, those left out too.
    pub fn scope(&self) -> impl Iterator<Item = &Val> + '_ {
        self.shared.iter().filter(|f| f.by == By::Scope).map(|f| &f.v).chain(&self.more)
    }

    /// Each with what it comes from.
    pub fn iter_by(&self) -> impl Iterator<Item = (&Val, By)> + Clone + '_ {
        self.shared.iter().skip(self.from).take(self.to - self.from).map(|f| (&f.v, f.by)).chain(self.more.iter().map(|v| (v, By::Scope)))
    }

    /// Only the first `n`.
    pub fn truncate(&mut self, n: usize) {
        let shared = self.to - self.from;
        if n <= shared {
            self.to = self.from + n;
            self.more.clear();
        } else {
            self.more.truncate(n - shared);
        }
    }

    /// Without the first `n`.
    pub fn skip(&mut self, n: usize) {
        let shared = self.to - self.from;
        if n <= shared {
            self.from += n;
        } else {
            self.from = self.to;
            self.more.drain(..n - shared);
        }
    }
}

impl Extend<Val> for ObFacts {
    fn extend<I: IntoIterator<Item = Val>>(&mut self, vs: I) {
        self.more.extend(vs);
    }
}

/// A call whose callee's measure has another number of parts than the
/// caller's (§5.3): the callee, its measure, its parts and the caller's.
#[derive(Clone, Debug, PartialEq)]
pub struct Uneven {
    pub callee: Text,
    pub measure: Text,
    pub parts: usize,
    pub of: usize,
}

/// `Γ ⊢ goal` (§7.1). Values are level-based over `ctx`.
#[derive(Clone)]
pub struct Obligation {
    pub module: String,
    pub span: Span,
    pub kind: ObKind,
    /// The predicate as written, for messages.
    pub text: Text,
    pub ctx: ObLocals,
    pub facts: ObFacts,
    pub goal: Val,
    /// Of a measure that is a parameter's `len`: the goal for its `size`
    /// (§5.3), over `ctx`, and that measure, suggested if it does hold.
    pub by_size: Option<Box<(Tm, Text)>>,
    /// What it is of, where it is about parameters found: shown once they
    /// are known.
    pub built: Option<Box<Built>>,
    /// Only an obligation if this type turns out to be `Nat` (subtraction).
    pub only_if_nat: Option<Val>,
    pub owner: Option<DefId>,
    /// Notes for its message: where an inherited predicate comes from.
    pub notes: Vec<Text>,
    /// Other places it concerns, each in its module, labelled.
    pub labels: Vec<(String, Span, Text)>,
    /// The type equations in scope (#209): each type with a representative,
    /// and it. The prover sees every such type as its representative.
    pub reps: Vec<(Val, Val)>,
    /// The levels of the values a `forall` goal is proved at, in the proof
    /// of a lemma that concludes one (`Cx::goal_vars`).
    pub fresh: Vec<usize>,
    /// The types its calls' postconditions are given at, of the functions
    /// whose postconditions have free types (§7.2), each a type for each
    /// unknown, over its locals (`verify::free`).
    pub post_types: Vec<PostAt>,
    /// What its facts' free types are known at (`verify::free`).
    pub free: FreeFacts,
}

/// The use an obligation about parameters found, not written, is of
/// (`inferred::Taken`): a constructor's, building a type, or a call.
#[derive(Clone)]
pub struct Built {
    /// The type a constructor builds.
    pub of: Option<TyId>,
    /// The parameters' names, and the arguments, over the obligation's
    /// locals.
    pub params: Vec<Name>,
    pub args: Vec<Val>,
    /// Those the condition is about, by position.
    pub about: Vec<usize>,
}

/// An obligation's facts whose statements have free types (§7.2), for its
/// message.
#[derive(Clone, Default)]
pub struct FreeFacts {
    /// Which of its facts are copies of others at other types: the first,
    /// and the one after the last.
    pub copies: (usize, usize),
    /// Each of its facts with free types, by index: the types it is given
    /// at, each a type for each unknown given one.
    pub at: Vec<(usize, Vec<TypesAt>)>,
}

/// A type for each of some unknowns.
pub type TypesAt = Vec<(MetaId, Tm)>;

/// A function, and the types put in for the unknowns of its postconditions.
pub type PostAt = (DefId, Vec<TypesAt>);

/// The names an obligation's diagnostic shows its locals by (§6 rule 8):
/// its context's, then the variables of the goal's `forall`s it is proved
/// at fresh values of (`smt::goal_vars`), each hiding a local of its name.
pub struct ObScope {
    pub names: Vec<Name>,
    at: Vec<Option<u32>>,
}

impl Scope for ObScope {
    fn len(&self) -> usize {
        self.names.len()
    }
    fn name(&self, level: usize) -> &Name {
        &self.names[level]
    }
    fn at(&self, level: usize) -> Option<u32> {
        self.at[level]
    }
}

impl Obligation {
    /// The names its diagnostic shows its locals by.
    pub fn scope(&self, g: &Globals) -> ObScope {
        let mut names: Vec<Name> = self.ctx.iter().map(|l| l.name.clone()).collect();
        let mut at: Vec<Option<u32>> = self.ctx.iter().map(|l| l.at).collect();
        let goal = quote_by(g, self.ctx.len(), &self.goal, &self.let_holds(g));
        let mut vars = Vec::new();
        crate::verify::smt::goal_vars(&g.well_known, &self.module, &goal, &mut vars);
        for (n, a) in vars {
            names.push(n);
            at.push(a);
        }
        ObScope { names, at }
    }

    /// The values this obligation's `let`s hold, for `quote_by`: each as
    /// its local, so that a chain of `let`s, each made of the ones before,
    /// is as big quoted as it is written (§7.3). Only a `let` of a value,
    /// not of a type or a function: the prover names such a local's value
    /// once, and the name is the value wherever it is used.
    pub fn let_holds(&self, g: &crate::core::Globals) -> crate::core::LetHolds {
        self.let_holds_where(g, |_| true)
    }

    /// `let_holds`, of the `let`s `keep` keeps (those a message can name).
    pub fn let_holds_where(&self, g: &crate::core::Globals, keep: impl Fn(&ObLocal) -> bool) -> crate::core::LetHolds {
        let mut holds = crate::core::LetHolds::default();
        for (l, x) in self.ctx.iter().enumerate() {
            if let Some(def) = x.def.filter(|_| keep(&x)) {
                if !matches!(crate::core::force(g, x.ty.clone()), Val::Univ(_) | Val::Pi(..)) {
                    holds.add(l, def);
                }
            }
        }
        holds
    }

    /// `v`, over the first `l` locals, quoted with each value a `let`
    /// holds as that local (`let_holds`).
    pub fn quote_held(&self, g: &crate::core::Globals, holds: &crate::core::LetHolds, l: usize, v: &Val) -> Tm {
        crate::core::quote_by(g, l, v, holds)
    }

    /// `vs`, over all the locals, quoted (`quote_held`), and the value of
    /// each `let` they reach, quoted over the locals before it: every term
    /// they are made of, each once, with the number of locals it is over.
    pub fn held_terms<'v>(&self, g: &crate::core::Globals, vs: impl IntoIterator<Item = &'v Val>) -> Vec<(usize, Tm)> {
        let holds = self.let_holds(g);
        let n = self.ctx.len();
        let mut out: Vec<(usize, Tm)> = vs.into_iter().map(|v| (n, self.quote_held(g, &holds, n, v))).collect();
        let mut seen = vec![false; n];
        let mut k = 0;
        while k < out.len() {
            let mut vars = std::collections::BTreeSet::new();
            crate::core::free_vars(&out[k].1, 0, &mut vars);
            let at = out[k].0;
            for i in vars {
                let Some(l) = at.checked_sub(i + 1) else { continue };
                if seen[l] {
                    continue;
                }
                seen[l] = true;
                if let Some(def) = self.ctx.get(l).and_then(|x| x.def) {
                    out.push((l, self.quote_held(g, &holds, l, def)));
                }
            }
            k += 1;
        }
        out
    }
}

/// A fact in scope (§7.1): a `Bool` value known to be true, and the
/// context's length where it was added.
#[derive(Clone)]
pub struct Fact {
    pub lvl: usize,
    pub v: Val,
    pub by: By,
}

/// What a fact comes from: a `have`'s holds at every type the `have` leaves
/// free (§7.2), any other of the types it names.
#[derive(Clone, Copy, PartialEq)]
pub enum By {
    /// A condition, a branch, a type: known of the scope it is in.
    Scope,
    /// A `have`, of a lemma or of a proposition it proves.
    Have,
}

/// The parts of a context an obligation is over (`KeptOb`): its locals,
/// their values and the facts in scope, each persistent, so a copy shares
/// them with the context; not the context's ways of finding its locals.
#[derive(Clone)]
pub struct ObCx {
    pub env: Env,
    pub locals: PVec<Rc<Local>>,
    pub facts: PVec<Fact>,
    /// The levels of a `forall` goal's fresh values (`Cx::goal_vars`).
    pub goal_vars: Vec<usize>,
}

impl ObCx {
    pub fn lvl(&self) -> usize {
        self.locals.len()
    }
}

impl From<&Cx> for ObCx {
    fn from(cx: &Cx) -> ObCx {
        ObCx { env: cx.env.clone(), locals: cx.locals.clone(), facts: cx.facts.clone(), goal_vars: cx.goal_vars.clone() }
    }
}

/// An obligation as kept until its module's proofs (§7.1), or until it
/// turns out to be one (a call's measure, an obligation only if
/// termination finds the call is recursion, §5.3). It keeps the context it
/// is in, which is persistent: a copy shares it, so keeping one costs the
/// same however many locals are in scope. Seen as the prover sees it, an
/// `Obligation` (`Elab::kept_obligation`), it still shares them.
#[derive(Clone)]
pub struct KeptOb {
    pub cx: ObCx,
    /// The type equations in scope (#209), until `cx` and `goal` are given
    /// their representatives (`Elab::with_reps`); then none.
    pub givens: Vec<tyeq::Given>,
    /// The type equations in scope once they are: each type with a
    /// representative, and it (`Obligation::reps`).
    pub reps: Vec<(Val, Val)>,
    pub module: String,
    pub owner: Option<DefId>,
    pub span: Span,
    pub kind: ObKind,
    pub text: Text,
    pub goal: Val,
    pub by_size: Option<Box<(Tm, Text)>>,
    /// What it is of, where it is about parameters found: shown once they
    /// are known.
    pub built: Option<Box<Built>>,
    /// Only an obligation if this type turns out to be `Nat` (subtraction).
    pub only_if_nat: Option<Val>,
    /// Facts given it after it was made (`Elab::rely_on_conditions`), as
    /// the prover sees them: after the context's.
    pub facts: Vec<Val>,
    /// Notes for its message: where an inherited predicate comes from.
    pub notes: Vec<Text>,
    /// Other places it concerns, each in its module, labelled.
    pub labels: Vec<(String, Span, Text)>,
    /// Proved already, before the proofs phase (`Elab::settle`), which
    /// takes it as proved. Kept in the obligation itself: others are
    /// dropped from `Elab::obligations`, so a position there doesn't last.
    pub proved: std::cell::Cell<bool>,
}

/// A predicate from a header, constructor or alias, as a term over its binders.
/// Arithmetic whose operands' type wasn't known yet (#616): its
/// result's type (a meta) is settled when it is.
pub struct ArithResult {
    pub result: Val,
    pub operands: Val,
    pub lvl: usize,
    pub op: Prim,
    /// Each operand's value, if it is a constant: all the result's type
    /// needs of the operand terms, which can be long (`1 + 1 + …`).
    pub left: Option<i128>,
    pub right: Option<i128>,
    /// Each operand's own type (#616).
    pub left_ty: Val,
    pub right_ty: Val,
    /// Where the arithmetic is, and its context: a type its uses give the
    /// result that is a refinement alias is one its range must satisfy.
    pub cx: Cx,
    pub span: Span,
    pub givens: Vec<tyeq::Given>,
    pub owner: Option<DefId>,
    /// From an operator whose operands' type wasn't known (`OpSite`): its
    /// unknown function. Not a number's result until that is decided.
    pub site: Option<MetaId>,
}

#[derive(Clone)]
pub struct Pred {
    pub tm: Tm,
    pub text: Text,
    pub span: Span,
    pub is_post: bool,
    /// From a refinement-alias type on binder `k` (`c~Char`), not a written predicate.
    pub alias: Option<(usize, DefId)>,
    /// The aliases from the one it is written in to the one it is about
    /// (`ChainPred::path`): more than one if inherited.
    pub via: refine::Chain,
}

/// The specification of a function or lemma. Predicates are terms over the
/// binders (implicit then explicit) followed by the result.
#[derive(Clone, Default)]
pub struct Spec {
    pub preds: Vec<Pred>,
    pub n_binders: usize,
    pub n_implicit: usize,
    /// A lemma's `let`s (each over the binders and earlier lets) and its `ensures`.
    pub lets: Vec<Tm>,
    pub ensures: Option<Pred>,
    /// `decreasing e` / `decreasing (a, b)`: components over the binders, its text and where it is.
    pub measure: Option<(Vec<Tm>, Text, Span)>,
    /// Which of the measure's components are sizes: the others are numbers.
    pub sized: Vec<bool>,
    /// Parameters whose refinements mention later parameters (#102).
    pub late: Vec<Late>,
    /// Explicit parameter `k` is a function whose precondition is a
    /// predicate relating its argument to explicit parameter `j`
    /// (`k~(x~A -> B, contains j x)`). Termination reads it as a promise to
    /// call `k` only with strict parts of `j` where that predicate is a
    /// membership, as its body shows (#102).
    pub elems: Vec<ElemPromise>,
    /// Implicit binders among the explicit ones (#161): see `Sig`.
    pub inner: Vec<usize>,
    /// Its type equations (#209), over the binders, and the binders' names.
    pub teqs: Vec<tyeq::TyEq>,
    /// Its parameters' types' equations, at any depth (#812): wanted at
    /// each call as its own are.
    pub ty_teqs: Vec<tyeq::TypeTeq>,
    pub binder_names: Vec<Name>,
}

/// A parameter whose type's refinements mention later parameters (#102).
#[derive(Clone, Debug)]
pub struct Late {
    /// Its binder (implicit ones counted).
    pub binder: usize,
    /// Its refined type, over all the binders (not the result).
    pub ty: Tm,
    /// The later binders the refinements mention.
    pub deps: Vec<usize>,
    /// The number of binders `ty` is over.
    pub n: usize,
}

/// A call of a class's function with preconditions, whose dictionary may
/// not be found yet (#225): the context, the call, and where it is.
/// `typed`: its type is its known instance's result type already
/// (`instance_call_type`).
pub struct PendingPre {
    pub cx: Cx,
    pub call: Tm,
    pub span: Span,
    pub owner: Option<DefId>,
    pub in_spec: usize,
    pub typed: bool,
    /// Its explicit arguments, as written.
    pub spans: Vec<Span>,
}

/// What each end of the body being checked must establish: where its value
/// is given, through every `if`, `match` and block (`check`'s `tail`).
#[derive(Clone)]
pub enum TailOwes {
    /// A function's, or a `when`'s: the postconditions of the value there.
    Posts(PostTarget),
    /// A proof's: `Elab::proof_goal`, so it is a step that proves it
    /// (`Elab::proof_end`), never a value.
    Goal,
}

/// The postconditions to check at each value the current function returns.
#[derive(Clone)]
pub struct PostTarget {
    pub posts: Vec<Pred>,
    pub func: Text,
    /// The values of the function's binders (its parameters).
    pub binders: Vec<Val>,
    /// The name of its result, which the postconditions are written with.
    pub result: String,
    /// In a `when` body: the refinements the new contents must satisfy (§8.5).
    pub invariants: Vec<CownInv>,
}

/// A cown's content refinement (`type Log = …, len entries <= 100`), to be
/// re-established by a behaviour.
#[derive(Clone)]
pub struct CownInv {
    pub alias: Text,
    /// The alias's predicates, each over its arguments and the subject
    /// (`alias_chain`).
    pub preds: Vec<(Pred, Vec<Val>)>,
    /// The component of the body's tuple, with several cowns, and whether
    /// it is the last (then the rest of the tuple, #673).
    pub proj: Option<(usize, bool)>,
}

/// An `admit` (§7.4): a fact assumed without a proof.
#[derive(Clone, Debug)]
pub struct Admit {
    pub module: String,
    pub span: Span,
    pub what: Text,
}

/// Where elaboration's records ended (`Elab::mark`).
pub struct Mark {
    /// How many sequences whose type wasn't known (`Elab::seq_sites`).
    seqs: usize,
    lens: [usize; 26],
    /// How many `mark_wants` there were.
    mark_wants: usize,
}

impl Mark {
    /// How many diagnostics there were at the mark.
    pub fn diags(&self) -> usize {
        self.lens[1]
    }
}

/// Each module's key (`verify::module_keys`), by module name.
pub type ModuleKeys = std::rc::Rc<HashMap<String, crate::verify::ModuleKey>>;

/// A loss of `own` found checking an argument, reported only if the
/// instance found later doesn't take that parameter `own`: the expected
/// type, the argument's, its term, its span, and whether it is in tail
/// position.
pub type OwnLost = (Val, Val, Tm, Span, bool);

/// An argument being checked (§8.4, E0401): where it is passed.
#[derive(Clone)]
pub struct ArgDest {
    pub span: Span,
    /// The function it is passed to, as written.
    pub callee: Text,
    /// The parameter's name, if it has one.
    pub param: Option<Text>,
    /// The function, if it is a constructor (`Tm::Con`) or a global
    /// function (`Tm::Def`): its parameter's type as declared.
    pub head: Option<Tm>,
    /// The argument's place among the call's explicit ones.
    pub k: usize,
}

/// A value given `own` (§8.4) where a type that decides nothing itself
/// has none: a callee's type parameter (`Some`'s `x~a`) decided by the
/// type expected of the call, an item of a tuple or a list, a lambda's
/// result. What holds it (the call, the tuple or list, the lambda) has
/// `own` there in turn, and the loss is reported there, at the type that
/// decided it; or here, if what holds it can't be.
pub struct OnceLift {
    /// The argument's place among the call's explicit ones; `None` for a
    /// part (an item, a lambda's result).
    pub k: Option<usize>,
    /// The argument's or part's span (an `if`'s, for its branch); a
    /// lambda's for its result.
    pub span: Span,
    /// Its type, at `cx`.
    pub given: Val,
    pub cx: Cx,
    /// What is reported here if what holds it can't be: the expected type,
    /// the given one, the term, its span, whether it is in tail position;
    /// where it is passed; whether a tail position is the function's result.
    pub lost: OwnLost,
    pub dest: Option<ArgDest>,
    pub fn_result: bool,
    /// Where it is: the `if` or `match` it is a branch of, if it is one.
    pub at: Span,
}

/// For each parameter of a definition, whether it is strictly positive,
/// whether it occurs only negatively, and whether a type it gives fixes it
/// (`TyInfo::fixed`) (`def_polarity`).
pub type ParamPolarity = (Vec<bool>, Vec<bool>, Vec<bool>);

pub struct Elab {
    /// The levels of the declarations that have any (SPEC §4).
    pub levels: levels::Levels,
    pub g: Globals,
    pub modules: HashMap<String, ModuleInfo>,
    /// The modules re-exporting each declaration (§6 rule 12), in the
    /// order they are loaded.
    pub reexporters: HashMap<Sym, Vec<String>>,
    pub sources: HashMap<String, SourceFile>,
    /// Each loaded module's file, absolute (for tools, §15.5).
    pub paths: HashMap<String, std::path::PathBuf>,
    /// The index of names in the module being checked (§15.5).
    pub index: Vec<index::NameUse>,
    /// That module.
    pub index_of: Option<String>,
    /// For `ckc index` (#648): every module of the package is indexed.
    pub index_all: Option<HashSet<String>>,
    /// Different for every elaborator a process makes (keys caches, #638).
    pub uid: u64,
    /// Where each global is declared: module and the span of its name.
    pub decl_at: HashMap<index::Target, (String, Span)>,
    /// Declarations whose name their module already declares (E0350): the
    /// name never refers to them, so diagnostics show them numbered (§6
    /// rule 8).
    pub redefined: HashSet<crate::core::Marked>,
    /// A declaration's header as written, for hover.
    pub decl_sig: HashMap<index::Target, String>,
    /// `function`, `lemma`, `constant` or `type` (an alias).
    pub def_class: HashMap<DefId, &'static str>,
    pub diags: Vec<(String, Diagnostic)>,
    /// The declaration being elaborated, if one is.
    pub(super) declaring: Option<Sym>,
    /// The declarations elaborated with an error, one for each error
    /// (`note_error`).
    pub(super) with_errors: Vec<Sym>,
    /// Where the module being elaborated gives a name it gave already, one
    /// that may be given once (`twice`).
    pub(super) given_twice: Vec<Span>,
    /// Definitions with such a name in them.
    pub(super) twice_in: HashSet<DefId>,
    /// Declarations with such a name among their parameters or fields: what
    /// they take isn't known, so a use of one is an error's.
    pub(super) takes_twice: HashSet<Sym>,
    /// Definitions and types that hold no code with a type error, nor
    /// reach any (`reaches_errors`).
    pub(super) error_free: std::cell::RefCell<HashSet<Sym>>,
    /// Each module's declarations: span and what they declare (#599).
    pub decl_spans: HashMap<String, Vec<(Span, Option<Sym>)>>,
    pub(super) seen: HashSet<(String, u32, u32, Text)>,
    pub cur: String,
    loading: Vec<String>,
    /// Where `import a.b` looks for `a/b.ck` (#548).
    pub base_dir: Option<std::path::PathBuf>,
    /// Imported program modules (not the standard library), dependencies first.
    pub user_modules: Vec<String>,
    /// Each module's imports, by name (for #628's keys; `add_import`).
    module_deps: HashMap<String, Vec<String>>,
    /// The modules of the instances each module's checking chose, other
    /// than its own (#628's keys, #272; `add_instance_dep`): an instance is
    /// found wherever its module is loaded, so it may be in a module not
    /// imported.
    instance_deps: HashMap<String, std::collections::BTreeSet<String>>,
    /// Changes whenever what modules' keys stand for may have changed: a
    /// module loaded, a dependency recorded, a module begun or finished
    /// (`deps_version`).
    deps_changes: usize,
    /// The package of each module of a dependency (#608); others are the
    /// program's own package, or `std`.
    pub module_pkg: HashMap<String, String>,
    pub deferred: Vec<Deferred>,
    /// The sequences written where their type wasn't known (§9.8), and
    /// the kind of each undecided type, with the level it is at. Empty
    /// between declarations.
    pub seq_sites: Vec<seq::SeqSite>,
    pub seq_kinds: Vec<(usize, Val)>,
    /// Results of arithmetic whose operands' type wasn't known yet:
    /// the result's type (a meta), the operands' type, the level.
    pub arith_results: Vec<ArithResult>,
    /// The anonymous refinement made for each range (#616).
    pub ranges: HashMap<(Option<i128>, Option<i128>), DefId>,
    /// Inferred `if`s and `match`es: the branches checked so far, whose
    /// types join (§7.5).
    pub joins: HashMap<MetaId, Vec<join::JoinBranch>>,
    /// The monad a join's branches are computations of, where it is given
    /// (a `do` block's line, §9.2): a call as a branch is a computation of
    /// it, giving a type of its own.
    pub join_monads: HashMap<MetaId, Val>,
    /// The type `check` inferred for what it checked, if it did.
    pub last_checked: Option<Val>,
    /// An arithmetic operation's operands' own types (#616).
    pub operand_types: Option<(Val, Val)>,
    pub fn_meta: HashMap<DefId, FnMeta>,
    pub cur_fn: Option<DefId>,
    /// The constant whose value is being checked: what it uses is part of
    /// its value, which can't need itself (`termination_verdict`).
    pub cur_const: Option<DefId>,
    pub calls: Vec<CallRec>,
    /// While a dictionary is found for an instance's context: the instances
    /// it is for, outermost first (`find_dict`).
    pub dict_for: Vec<DefId>,
    /// Uses whose conditions wait for a dictionary (`spec_calls`).
    pub pending_uses: Vec<PendingUse>,
    /// Every definition's references, of every module checked so far, each
    /// with where it is: whether a definition relies on a class's lemmas
    /// (`relies_on_lemmas`).
    pub def_refs: HashMap<DefId, Vec<(DefId, Span)>>,
    /// Definitions whose bodies are being elaborated in this module (termination groups).
    pub module_fns: Vec<DefId>,
    /// The obligations to prove, each kept with its context (`KeptOb`).
    pub obligations: Vec<KeptOb>,
    /// Branches to ask about (#633 d).
    pub probes: Vec<Probe>,
    pub vacuities: Vec<Vacuity>,
    /// The declaration the next `signature` is for, to ask whether its
    /// preconditions can hold (E0457).
    pub sig_vacuity: Option<(VacuityKind, String, Span)>,
    /// The interface being elaborated, whose names are checked to be at
    /// least as visible as its declaration (E0374).
    pub iface: Option<exposed::Iface>,
    /// The module checked, whose exported `main` is the program's (#517).
    pub root: Option<String>,
    /// References between declarations, for unused code (#633).
    pub refs: Vec<unused::Ref>,
    /// Values whose every field is observed: formatted, or compared with
    /// `==` (their type, solved later), for unused fields (#633).
    pub observed: Vec<(String, Span, Val)>,
    /// Elaborating a template's tag (#126: `format` there is no call).
    pub in_tag: bool,
    /// The context an instance needed and didn't find, while a dictionary
    /// was looked for: the class, the types, and the instance as written.
    pub ctx_missing: Option<(TyId, Vec<Val>, Text)>,
    /// The type `Eq` was looked for and not found, innermost first, and
    /// why (#1274).
    pub(super) eq_missing: Option<(Val, eq::Bad)>,
    /// The prelude's `Eq` (#1274), once declared.
    pub eq_tid: Option<TyId>,
    /// Calls of a template's tag outside a template (#126), by module and
    /// span: the help a type error there gets.
    pub tag_calls: HashMap<(String, u32, u32), Text>,
    /// Each program module's declarations, for unused code (#633).
    pub decl_table: HashMap<String, Vec<unused::Entry>>,
    /// Declarations found unused: their branches aren't asked about.
    pub dead: Vec<(String, Span)>,
    pub specs: HashMap<DefId, Spec>,
    /// Functions exported `transparent`: reflected into importers' queries (#506).
    pub transparent: HashSet<DefId>,
    /// Constructor invariants, over the type's parameters then the fields.
    pub con_invs: HashMap<ConId, Vec<Pred>>,
    /// Where each of a constructor's fields' types is written, in its module.
    pub field_types_at: HashMap<ConId, Vec<Option<Span>>>,
    /// Constructors' type equations (#209), over the type's parameters then
    /// the fields.
    pub con_teqs: HashMap<ConId, Vec<tyeq::TyEq>>,
    /// A class's type equations (§9.8), as its dictionary's constructor's
    /// `con_teqs`: the type each is declared on, and each side's class's
    /// type it starts from (its name and field) and, through clauses, the
    /// side as written.
    pub class_teqs: HashMap<ConId, Vec<tyeq::ClassTeq>>,
    /// An instance's dictionary's definition, by name: its header, and
    /// where it gives each of its class's types (§9.8).
    pub inst_type_spans: HashMap<String, (Span, Vec<(String, Span)>)>,
    /// The types that instances give, as types of their own (`dict_tys`), and
    /// each one's place: by the instance's function and the class's type.
    pub dict_tys: Vec<dict_tys::DictTy>,
    pub dict_ty_at: HashMap<(DefId, Option<usize>), usize>,
    /// The type equations that hold where elaboration is (#209).
    pub givens: Vec<tyeq::Given>,
    /// Type equations uses must meet, waiting for their types (#209).
    pub wanted: Vec<tyeq::Wanted>,
    /// A type's conditions on its parameters, over the parameters (#136):
    /// obligations where the type is applied, facts in its fields.
    pub ty_conds: HashMap<TyId, Vec<Pred>>,
    /// Types' type equations on their parameters (#209), over them: a
    /// condition on the type.
    pub ty_teqs: HashMap<TyId, Vec<tyeq::TyEq>>,
    /// A type's parameters' typings after the first (`n~Int, n~Nat`), with
    /// the span of each, until their refinements join its conditions.
    pub ty_param_typings: HashMap<TyId, Vec<(usize, Tm, usize, Span)>>,
    /// While a signature's types are elaborated, the type applications whose
    /// conditions are checked once all its preconditions are known (#136).
    pub ty_cond_defer: Option<Vec<DeferredCond>>,
    /// Elaborating a signature's types (`ty_cond_defer` is then set too).
    pub sig_types: bool,
    /// The class whose dictionary's fields' types are being elaborated.
    pub holder: Option<classes::Holder>,
    /// Refinement aliases' predicates, over the alias's parameters then its binder.
    pub alias_preds: HashMap<DefId, Vec<Pred>>,
    /// Functions' bounds from their signatures, for `Globals::bounds` once
    /// the program is proved.
    pub bounds: HashMap<DefId, Vec<Option<crate::range::Range>>>,
    /// Values known at compile time, by term (`known_value`).
    pub known_cache: std::cell::RefCell<HashMap<String, Option<Tm>>>,
    /// Definitions found to run at compile time (`runnable`).
    pub runnable_defs: std::cell::RefCell<HashSet<DefId>>,
    /// What was proved before the proofs phase, so that a module's own
    /// functions can run (§8.9, `settle`).
    pub early: std::cell::RefCell<settle::Early>,
    /// Each module's proofs once made (`verify::proved`): an imported
    /// module's functions run at compile time only once it is proved
    /// (§8.9).
    pub module_proofs: std::cell::RefCell<HashMap<String, crate::verify::Verified>>,
    /// Modules' keys (`verify::module_keys`), with the `deps_version` they
    /// were computed at.
    pub module_keys: std::cell::RefCell<Option<((usize, usize), ModuleKeys)>>,
    /// The modules being proved now: their functions don't run yet.
    pub proving: std::cell::RefCell<HashSet<String>>,
    /// Terms the prover's translator left out because their parts' sorts
    /// don't fit their places (§7.3): each is a type error reported, so a
    /// program without one has none.
    pub ill_sorted: std::cell::Cell<usize>,
    /// Type equations an inline refinement's alias carries (a function
    /// type's parameter's, SPEC §9.3): wanted of each value checked against
    /// it, never the prover's.
    pub alias_teqs: HashMap<DefId, Vec<tyeq::AliasTeq>>,
    /// The result type of a function whose result type isn't written.
    pub result_metas: HashMap<MetaId, DefId>,
    /// The function whose argument is being checked, for messages (#579).
    pub arg_of: Option<Text>,
    /// The functions a call's head that isn't a name can give (`inv` and
    /// `plain` in `(if c then inv else plain) 0`), each where it is: a
    /// precondition of the call shows each and what it requires (#888).
    pub head_fns: Vec<(Span, DefId)>,
    /// Inside a type or specification: no obligations (§7.1).
    pub in_spec: usize,
    /// Inside a lemma's proof, which is never compiled (#614).
    pub in_proof: usize,
    /// Inside an argument to a `ghost` parameter, or a type bound `ghost`:
    /// erased, so a `ghost` variable used there isn't used at run time.
    pub in_erased: usize,
    /// Inside a `have`'s fact: for the prover, never compiled.
    pub in_have: usize,
    /// Where each `ghost` local of a function is used outside a type, a
    /// specification, a proof or an erased argument, in order: the use a
    /// usage error (E0403) points at.
    pub ghost_uses: HashMap<(DefId, String), Vec<Span>>,
    /// The type parameters each function needs described (#170): the
    /// function its requirement comes from, and the parameter's name there.
    pub desc_reqs: HashMap<DefId, BTreeMap<usize, EqReq>>,
    /// This module's instances' dictionaries whose descriptors aren't yet
    /// found from their bodies: each is looked at once its body is known.
    pub dicts_to_describe: Vec<DefId>,
    /// This module's uses of generic functions, resolved after its bodies.
    pub insts: Vec<Inst>,
    /// This module's resolved uses, by the function each calls: looked at
    /// again when that function's requirement grows (`resolve_descs`).
    pub desc_uses: HashMap<DefId, Vec<Inst>>,
    /// The uses (span, parameter) already reported as E0293.
    pub desc_reported: HashSet<(u32, u32, usize)>,
    /// Each dictionary built from an instance in compiled code, as a use of
    /// the function building it with the instance's types (#170), with the
    /// unknown it solves where it is the one a use asked for (not one its
    /// instance's context needs).
    pub dict_insts: Vec<(Inst, Option<MetaId>)>,
    /// Each call of a class's function in compiled code, by the unknown of
    /// the dictionary it is given: where it is a call of a known instance's
    /// function (`known_instance`), that dictionary isn't built (§14), so the
    /// call is a use of the instance's function instead (§9.11).
    pub class_call_insts: Vec<(MetaId, usize, Tm)>,
    /// Signature promises whose predicate is a class's function at an
    /// instance found later (`Elab::elem_promises`): the function, the
    /// promise's index, and the predicate's term over its binders.
    pub elem_pending: Vec<(DefId, usize, Tm, usize)>,
    /// The module's functions whose bounds (`bounds`) are to be found at
    /// its end: each one's binders, result and conditions.
    pub pending_bounds: Vec<PendingBounds>,
    /// The last definition `sym_term` gave, for `insert` to record its use.
    pub pending_inst: Option<(DefId, Span)>,
    /// The use `insert` recorded of an application's head: its definition,
    /// where it is written, and its entry in `insts` if its implicit
    /// arguments made one. The application adds its explicit type
    /// arguments (`elab_app`).
    pub app_use: Option<(DefId, Span, Option<usize>, Option<usize>)>,
    /// Elaborating the head of an application: a bare function name gets its
    /// refined type only as a value (#579).
    pub in_app_head: bool,
    /// The name being checked is a value of a polymorphic function type (a
    /// class's dictionary's field): its type parameters are abstract there,
    /// and its type equations are wanted where the value is called.
    pub poly_use: bool,
    /// What is to be established where the current body ends (§7.1).
    pub tail_owes: Option<TailOwes>,
    /// The goal of the proof being elaborated (#547).
    pub proof_goal: Option<(Val, Text)>,
    pub admits: Vec<Admit>,
    /// An application checked against a type with a refinement inside: its
    /// result type is unified with this before its arguments are checked (#554).
    pub app_expected: Option<Val>,
    /// The function type a value checked now is given to (`Called::ty`).
    pub value_expected: Option<Val>,
    /// The argument being checked is for a parameter or field declared with a
    /// refinement alias, so the call's own obligations cover it (#554).
    pub alias_covered: bool,
    /// What `check` checks next is an operator's operand (`check_operand`).
    pub operand: bool,
    /// The names of the declaration being elaborated whose types aren't
    /// written, and the types they are used at (`names::Untyped`).
    pub untyped: names::Untyped,
    /// `alias_covered`, for the expression `check_inner` is checking.
    pub check_covered: bool,
    /// The head of the application being elaborated checks its arguments'
    /// refinement aliases (a function with a spec or a constructor with invariants).
    pub head_checks_aliases: bool,
    /// The type an expression checked by inference was found to have.
    pub last_inferred: Option<Val>,
    /// Measure obligations of calls (caller, callee); kept only for calls
    /// inside one recursive group once termination is analysed.
    pub measure_obs: Vec<(DefId, DefId, KeptOb)>,
    /// Calls between functions of this module with no measure, which may
    /// recurse: for guessing a measure (#641).
    pub rec_calls: Vec<termination::NotedCall>,
    /// The uses that bring calls in with the conditions of what they use
    /// (`spec_calls`): a note naming the first, for termination's
    /// diagnostics there.
    pub spec_vias: HashMap<(Span, DefId), Text>,
    /// For each function, `Seq.size` of what its sequence patterns take
    /// apart (§9.8): a term at a level, and its text; measures to guess.

    /// Recursive groups whose measure is guessed in the proofs phase (#641).
    pub guess_groups: Vec<termination::GuessGroup>,
    /// Their functions: terminating by a measure, as with `decreasing`.
    pub guessed: HashSet<DefId>,
    /// Functions recursing by `decreasing` that end without their
    /// preconditions, found while proving.
    pub ends_everywhere: std::sync::Mutex<HashSet<DefId>>,
    /// Heads of the calls written with all their arguments (recursion through
    /// a partial application can't have its measure checked, E0303).
    pub saturated_heads: HashSet<Span>,
    /// Closed lemmas whose statements run (§7.2): decided by running them.
    pub closed_lemmas: Vec<ClosedLemma>,
    /// `test` declarations (§17): module, definition and where its name
    /// is, in order. A test has no name in scope: no code refers to one.
    pub tests: Vec<(String, DefId, Span)>,
    /// Variables that are linear because of their type (#533): (function, name) → (span, type).
    pub resource_vars: HashMap<(DefId, String), (Span, Text)>,
    /// Where each named local of a function is bound, for usage messages
    /// about one that holds no resource (a one-shot closure, #658).
    pub local_spans: HashMap<(DefId, String), Span>,
    /// Where a lambda's or `let`'s variable is bound, by its name's
    /// allocation: two variables of one name are told apart (#658, #672 d). The
    /// name is kept so the address isn't reused.
    pub binder_spans: HashMap<usize, (Name, Span)>,
    /// A lambda's parameter checked against a function type that takes it
    /// `own`: its type and the level it was bound at, so the usage check
    /// can tell, once metas are solved, whether it may be a resource (#672 b).
    pub lam_domains: HashMap<usize, (Val, usize)>,
    /// A `match` arm's resource names, bound as ghosts for its guard: the
    /// guard's span, for E0408.
    pub guard_vars: HashMap<(DefId, String), Span>,
    /// The function result type when elaborating a tail position (for `try`).
    pub stdlib_mode: bool,
    /// A function value checked here is applied to a strict part of the
    /// caller's parameter (#102).
    pub map_elem_sub: Option<ElemSub>,
    /// A parameter of the current function used next, as a function called
    /// only with parts of these parameters (#102).
    pub use_ctx: Option<ParamUse>,
    /// Each parameter's uses in the module's function bodies (#102).
    pub param_uses: HashMap<(DefId, usize), Vec<ParamUse>>,
    /// The module's functions whose bodies were checked (#102).
    pub body_fns: Vec<DefId>,
    /// Conditions: any of these `(callee, k, j)` promises (#102).
    pub elem_conds: Vec<Vec<ElemAlt>>,
    /// A condition made at a call: the callee's text, and the container
    /// argument's text and position, for E0301's help (#102).
    pub elem_cond_at: HashMap<u32, (Text, Text, usize)>,
    /// The element promises read from each checked function's body:
    /// `(k, j)` as in `Spec::elems` (#102).
    pub body_elems: HashMap<DefId, Vec<(usize, usize)>>,
    /// `(pred, c, s)`: whether `pred` is a membership, true only where its
    /// explicit argument `s` equals a strict part of argument `c` (#102);
    /// for the module being checked.
    pub memberships: std::cell::RefCell<HashMap<(DefId, usize, usize), bool>>,
    /// The polarity of the parameters of each recursive function giving a
    /// type that strict positivity has met stuck (SPEC §5.2): strictly
    /// positive, and only negative, by parameter (`def_polarity`).
    pub def_polarity: std::cell::RefCell<HashMap<DefId, ParamPolarity>>,
    /// Span of the `match` being compiled (for exhaustiveness errors).
    pub match_span: Span,
    /// The `match` being checked is a binding's one pattern (a `let`, a
    /// lambda's parameter, `<-`).
    pub match_binding: bool,
    /// Exhaustiveness state of the `match` being compiled.
    pub pm: pattern::PatState,
    /// Classes (#615), by their dictionary's type.
    pub class_defs: HashMap<TyId, classes::ClassDef>,
    /// A class's types (#133): `C.Name`'s definition, by class and name.
    pub assoc_defs: HashMap<(TyId, String), DefId>,
    /// An instance's dictionary reading a type from another's (#133), to
    /// find cycles.
    pub assoc_edges: Vec<(DefId, DefId)>,
    /// A class's type's predicates (#176), by the dictionary's constructor
    /// and the type's field: over the class's parameters, the dictionary,
    /// then a value of the type. Every value of the type satisfies them.
    pub class_type_preds: HashMap<(ConId, usize), Vec<Pred>>,
    /// The lemmas checking a class's type's predicates at an instance or
    /// at the class's default (#176), by name: the class's type as written
    /// (`Encoding.Unit`) and the type given (`Nat`).
    pub class_type_checks: HashMap<String, (String, String)>,
    /// Each lemma's statement as elaborated once, before any body: the
    /// context with its hypotheses and `let`s, and its `ensures`. Its proof
    /// proves this statement, the one `have` uses, so a type nothing in it
    /// fixes is one type in both (§8.5: such a type may be any type).
    pub lemma_stmts: HashMap<DefId, (Cx, Pred)>,
    /// Those of a class's type with base types (#360), by lemma: the base
    /// types at the instance, the value's name, and whether it is the base
    /// types' own check.
    pub class_type_bases_at: HashMap<String, (Vec<ast::Expr>, String, bool)>,
    /// While a class's type's predicates are elaborated (#176): an operator
    /// on its values there needs a class function, not a clause.
    /// Elaborating a predicate on a class's type (#176): the `help:` for
    /// an operator on its values, which needs a base type (#360).
    pub in_class_type_pred: Option<Text>,
    /// Each instance member of the module being desugared, by its index:
    /// its class's name and its instance's types (#146, #145).
    pub member_heads: HashMap<usize, (String, Vec<ast::Expr>)>,
    /// The module's class members that don't mention a parameter of their
    /// class (E0368), by their spans (a default's body too): a use of the
    /// class inside one can't tell its instance, and that follows from the
    /// E0368, not reported again (E0285).
    pub unmentioned: Vec<Span>,
    /// Instances' functions with signatures of their own, by declaration
    /// (as `member_heads`), with the class's signature to refine (#225).
    pub inst_refines: HashMap<usize, classes::InstRefine>,
    /// Instances' functions marked `transparent`, by declaration (#249).
    pub transparent_members: HashSet<usize>,
    /// Classes' defaults (#338) of the module being desugared, by
    /// declaration: each one's `default_key`.
    pub default_decls: HashMap<usize, String>,
    /// The defaults instances of the module being desugared take, by
    /// declaration (#338).
    pub default_copies: HashMap<usize, classes::DefaultCopy>,
    /// Every class's default, checked as generic code: its `default_key`.
    pub default_defs: HashMap<DefId, String>,
    /// Every instance's function that is a default it takes (#338).
    pub copy_defs: HashMap<DefId, classes::DefaultCopy>,
    /// Where each default names the class's functions (`f`, `C.f`), by
    /// `default_key`: the span and the function (#338).
    pub default_ref_spans: HashMap<String, Vec<(Span, String)>>,
    /// The references of each default's check, in its class, whose
    /// dictionary is the class's own clause (at the class's parameter): its
    /// `default_key` and the reference's span.
    pub own_refs: HashSet<(String, Span)>,
    /// A copied default's spans (#338), by module and start: the default
    /// (its key), the span it copies, and the instance (its declaration's
    /// name, which its functions' names start with), for what the copy
    /// calls with no name written (a sequence pattern's `uncons`, §9.8).
    pub copied_from: HashMap<(String, u32), (String, Span, String)>,
    /// Each reference of a copied default to a class's function: its
    /// default's key, its span in the class, the instance's own function,
    /// and the class's (through the dictionary).
    pub default_refs: Vec<(String, Span, ast::Expr, ast::Expr)>,
    /// The defaults whose check, in their class, reported an error: their
    /// copies' errors would repeat it.
    pub failed_defaults: HashSet<String>,
    /// What checking the module's defaults' copies reported, kept until the
    /// module's defaults are checked (#338).
    pub copy_diags: Vec<(String, Vec<(String, Diagnostic)>)>,
    /// Instances' functions with signatures of their own (#225).
    pub refined_inst_fns: HashSet<DefId>,
    /// Calls of classes' functions with preconditions, to check once their
    /// dictionaries are found (#225).
    pub pending_class_pres: Vec<PendingPre>,
    /// `when`s naming two or more cowns, obliged once the module's bodies
    /// are checked (§8.5).
    pub pending_distinct: Vec<cowns::PendingDistinct>,
    /// Facts about new cowns decided once the module's types are known
    /// (§7.1).
    pub pending_new: Vec<cowns::PendingNew>,
    /// How many unknowns there were once the last module's bodies were
    /// checked: those of them still unsolved, nothing fixes (§7.1).
    pub settled_metas: usize,
    /// The components of `par`, each with its context and where it is
    /// written: checked to be pure once the module's bodies are checked and
    /// their types known (§8.6).
    pub pending_par: Vec<(Cx, Tm, Span)>,
    /// Calls of classes' functions, and dictionaries found through a
    /// refinement alias, to check at the end of the module (#226).
    pub class_calls: Vec<PendingPre>,
    pub alias_dicts: Vec<classes::AliasDict>,
    /// Uses of classes' functions as values (#252), by their dictionary's
    /// unknown: where, and whether compared there with the function type
    /// expected, at a known instance (through a refinement alias, that
    /// comparison is their check). A local defined as one: each call of
    /// it, a call of the class's function with that dictionary.
    pub class_value_uses: Vec<(MetaId, DefId, Span, bool)>,
    pub class_local_calls: Vec<(MetaId, PendingPre)>,
    /// The instance whose member's signature is being elaborated (#146).
    pub sig_inst: Option<classes::SigInst>,
    /// In the signature of an instance's function or dictionary: it (for
    /// messages: a missing clause goes in the instance's context).
    pub instance_sig: Option<DefId>,
    /// In the signature of an instance's function: its implied clauses
    /// are bound before its parameters (§9.8).
    pub inst_fn_sig: bool,
    /// Elaborating a lemma's signature: its parameters exist only for
    /// proofs, so `ghost` on one does nothing (E0410), nor `own` on one that
    /// takes no function.
    pub sig_lemma: bool,
    /// Each instance's dictionary's implied clauses (#385), the types of
    /// its implicit parameters after its context's: found as its context is.
    pub inst_implied: HashMap<DefId, Vec<Tm>>,
    /// Comparisons waiting for a dictionary (#133): level, expected,
    /// actual, where, the locals' names.
    pub waiting: Vec<(usize, Val, Val, Span, Names, Option<Text>)>,
    /// Those waiting for an instance's dictionary to be elaborated (#146).
    pub waiting_late: Vec<(usize, Val, Val, Span, Names, Option<Text>)>,
    /// Refinements waiting for the type they are in (`refine`).
    pub late_refinements: Vec<refine::LateRefinement>,
    /// Type constructors given where a kind with marks is asked (§5.2),
    /// checked once what they are made of is known (`Elab::check_marks`).
    pub mark_wants: Vec<marks::MarkWant>,
    /// This module's classes, until their types are registered.
    pub pending_classes: Vec<classes::PendingClass>,
    /// How many clauses on its parameters each class of this module has
    /// (#1272): its instances' dictionaries hold one field for each.
    pub local_class_supers: HashMap<String, usize>,
    /// A class function's parameters' multiplicities, by `module.Class.function`,
    /// when one is written `own` or `ghost`: its dictionary field takes an `own`
    /// one exactly once, so generic code can pass it a resource (#643 i), and a
    /// `ghost` one erased.
    pub class_mults: HashMap<String, Vec<Mult>>,
    /// Where an instance's head type stands for its class's parameter, by
    /// module and span start: an `own` there is the class's, not written.
    pub inst_heads: HashSet<(String, u32)>,
    /// Where a class's function's types, at an instance's that takes the
    /// class's signature, keep the class's spans, by module and span start:
    /// an `own` there is the class's, judged where the class declares it.
    pub class_types_at_inst: HashSet<(String, u32)>,
    /// Variables a field read or index of was reported for dropping part of
    /// them (E0406, E0407): the usage check says nothing more about them.
    pub part_reported: HashSet<(DefId, String)>,
    /// The argument being checked, and where it is passed.
    pub arg_dest: Option<ArgDest>,
    /// The item of a tuple or a list (or an operand of `::`) being checked
    /// against the type expected of it: its span.
    pub once_part: Option<Span>,
    /// A branch of an `if` or a `match`, or a block's result, and the
    /// expression it is the value of: it is where that expression is
    /// (an argument, an item), innermost last.
    pub once_through: Vec<(Span, Span)>,
    /// Checking a lambda's body against the type expected of it: the
    /// lambda's span. A tail position there is its result.
    pub lam_body: Option<Span>,
    /// Values given `own` where what holds them is to blame (`OnceLift`),
    /// innermost last.
    pub once_lifted: Vec<OnceLift>,
    /// A call checked against the type expected of it (`presolve_result`),
    /// one of whose arguments has `own` under a type parameter that type
    /// decided: its span, its type with that `own`, and the arguments.
    pub once_call: Option<(Span, Val, Vec<OnceLift>)>,
    /// Reporting a loss of `own` where it was found (`OnceLift`), not
    /// where what holds it is.
    pub no_lift: bool,
    /// The types of the values a `do` block's line's call of a named
    /// function is given, for what its parameter binds (§8.5).
    pub do_line_given: Option<Vec<Val>>,
    /// Where a `do` block's line's `bind` is visible to the prover: when it
    /// calls the rest of the block (`bind_calls`), the line's computation,
    /// and its type (§9.2).
    pub do_line_calls: Option<(Tm, Val, Val)>,
    /// An argument (its span) whose parameter a class's instance, not
    /// known yet, may take `own`, and the loss of `own` found checking it,
    /// reported only if the instance doesn't (`instance_own_param`).
    pub own_later: Option<(Span, Option<OwnLost>)>,
    /// In a function's body, the type variables (by level) of its `own`
    /// parameters: each may be a resource there (§8.4).
    pub own_tyvars: Vec<usize>,
    /// Constructors used in the declaration being checked that hide a type
    /// parameter, and cowns, asked once its types are known
    /// (`check_hidden`).
    pub resource_uses: Vec<hidden::ResourceUse>,
    /// Uses of generic functions in this module's code, asked once its
    /// bodies are done (`check_given`).
    pub call_uses: Vec<given::CallUse>,
    /// Calls that pass a variable to use exactly once where it may be
    /// copied or dropped, which the usage check reports: the function and
    /// the call's span.
    pub copied_in: Vec<(DefId, Span)>,
    /// Checking a function's body, outside the lambdas and behaviours in
    /// it: an expression in a tail position there is its result.
    pub fn_result: bool,
    /// A lambda about to be inferred as a branch of an `if` or `match`:
    /// the function type an earlier branch gave, for its parameters' types.
    pub lam_doms: Option<Val>,
    /// Resources named in the body being checked whose types are shown
    /// once it is (`own (_ -> Unit)` is `own (Unit -> Unit)` by then).
    pub resources_to_show: Vec<(DefId, String, Span, Cx, Val)>,
    /// Locals that may hold a resource only through the type of an `own`
    /// parameter (`p~Option a` for `x~own a`), or, `true`, of an `own`
    /// field whose constructor hides its type (`An x : x~own a`).
    pub own_generic: HashMap<(DefId, String), bool>,
    /// This module's instances, until their dictionary functions are registered.
    pub pending_insts: Vec<classes::PendingInst>,
    /// This module's types and their numbers of parameters, for instances' kinds (M25).
    pub local_ty_params: HashMap<String, usize>,
    /// This module's types' parameters and header constraints, for an
    /// instance's head that leaves open a parameter a clause mentions (§9.8).
    pub local_ty_headers: HashMap<String, (Vec<String>, Vec<ast::Expr>)>,
    /// This module's other names, and whether each is a type alias, for
    /// instances' heads: they are read before the module's declarations are
    /// registered.
    pub local_names: HashMap<String, bool>,
    /// Where each declaration of the module being checked came from.
    pub decl_origin: Vec<classes::Origin>,
    /// Classes' functions: their postconditions are the instances' to prove.
    pub class_methods: HashSet<DefId>,
    /// The class's functions whose own type variables are described (§9.11),
    /// once their bodies are known (`resolve_descs`).
    pub class_methods_described: HashSet<DefId>,
    /// Classes' lemmas: assumed, each instance proving them.
    pub class_lemmas: HashSet<DefId>,
    /// Functions building an instance's dictionary.
    pub dict_defs: HashSet<DefId>,
    /// Instances' functions: the class's specification is theirs, so they
    /// go into their dictionary without it (#615).
    pub inst_fns: HashSet<DefId>,
    /// Types a dependency cycle left unchecked (E0225): their constructors'
    /// fields are unknown, so a use of one, or of a constructor of one, has
    /// no type, quietly, rather than repeating the error.
    pub cycle_tys: HashSet<TyId>,
    /// Each instance member's dictionary function.
    pub inst_member_of: HashMap<DefId, DefId>,
    /// Instances, by class and the head of their type.
    pub instances: HashMap<(TyId, classes::HeadKey), Vec<classes::InstInfo>>,
    /// Dictionaries to find once types are known.
    pub inst_reqs: Vec<classes::InstReq>,
    /// The module's declarations checking a class's type, one an instance
    /// gives or a class's default, where it is written (§9.8), its place.
    pub(super) type_checks: HashMap<usize, Span>,
    /// By its place, the other places a default is put at: each instance's
    /// taking it, with the instance's types in it.
    pub(super) type_uses: HashMap<Span, Vec<Span>>,
    /// Declarations that come after such a check: the first after the second.
    pub(super) after_type_checks: Vec<(usize, usize)>,
    /// The places of those with an error, reported by their check: what is
    /// there is an error's type (§12).
    pub(super) wrong_types: HashSet<Span>,
    /// The places in the defaults for its class's types an instance takes:
    /// what they need is proved in the class, for every type it allows.
    pub(super) taken_defaults: HashSet<Span>,
    /// What the class asks of a type's default, by the declaration checking
    /// it (`classes::TypeDefault`).
    pub(super) type_defaults: HashMap<usize, classes::TypeDefault>,
    /// The checks at an instance of the values of a default it takes: the
    /// default's key and which check.
    pub(super) taken_checks: HashMap<String, (String, String)>,
    /// What an instance asks again of a default it takes, by its type
    /// (`C T.Name#`) and which of the class's constraints: the place errors
    /// in it are at, one of its own in `refill_at`.
    pub(super) refills: HashMap<String, Span>,
    /// Where the module's classes' defaults for their types name the class's
    /// other types by themselves.
    pub(super) default_names: HashSet<Span>,
    /// By module and synthetic place: a default asked about again, which a
    /// diagnostic there is about (`Elab::finish`).
    pub(super) refill_at: HashMap<(String, u32), classes::Refill>,
    /// What a class asks of a default's values that depends on the class's
    /// functions, proved at each instance: the default's key, which check.
    pub(super) left_to_instances: HashSet<(String, String)>,
    /// While a default is checked: the level of its class's dictionary.
    pub(super) default_dict: Option<usize>,
    /// While a signature's implied clauses are looked for (#385): each
    /// dictionary a type's header asks for where the type is written.
    pub type_dict_reqs: Option<Vec<classes::InstReq>>,
    /// Inside a named precondition: `forall` is allowed (#632).
    pub forall_ok: usize,
    /// The named preconditions of the function being checked (#632).
    pub cur_hyps: Vec<(String, Val)>,
    /// The span of the name being elaborated (for a dictionary's errors).
    pub name_span: Span,
    /// The monad of the `do` block being checked (#1008), for messages.
    pub do_monad: Option<Val>,
    /// Its last line, whose mismatch with the block's monad is E0235.
    pub do_last: Option<Span>,
    /// Text for spans standing for code written in another module (a class's
    /// signatures in an instance, #615): module, start, end → text.
    pub text_override: HashMap<(String, u32, u32), String>,
    /// Synthetic spans (beyond any file's text, from `SYNTHETIC`), each
    /// standing for the real span it is shown at: module, start → anchor.
    pub synthetic: HashMap<(String, u32), Span>,
    /// Unknowns in a reported type mismatch (#627 c).
    pub blamed: HashSet<MetaId>,
    /// What is known at the cursor, when completing (#626).
    pub completion: Option<complete::CompInfo>,
    /// Completing at this byte of this module: other bodies aren't checked.
    pub completing: Option<(String, u32)>,
}

/// Where synthetic spans start: past the end of any source file.
pub const SYNTHETIC: u32 = 0xC000_0000;

/// A function whose bounds are found at its module's end: its binders,
/// result and conditions.
pub type PendingBounds = (DefId, Vec<(Name, Mult, Icit, Tm)>, Tm, Vec<Pred>);

/// The built-in length's name in `std.core`, where only the instances of
/// `Seq` for lists, arrays and strings use it: everywhere else `len` is
/// `Seq.len`.
pub const BUILTIN_LEN: &str = "builtin_len";
/// The modules declaring the built-in sequence types, whose `Seq`
/// instances use `BUILTIN_LEN`.
pub const BUILTIN_LEN_MODULES: &[&str] = &["std.collection.array", "std.string"];
/// The standard library's modules always loaded: they declare the
/// well-known types (literals, sequence patterns, `main`'s signature).
pub const CORE_MODULES: &[&str] = &["std.core", "std.seq", "std.collection.list", "std.collection.array", "std.string", "std.cown", "std.future", "std.system"];

pub struct Failed;

impl Elab {
    pub fn new() -> Elab {
        Elab {
            levels: Default::default(),
            g: Globals::new(),
            modules: HashMap::new(),
            reexporters: HashMap::new(),
            sources: HashMap::new(),
            diags: Vec::new(),
            declaring: None,
            with_errors: Vec::new(),
            given_twice: Vec::new(),
            twice_in: HashSet::new(),
            takes_twice: HashSet::new(),
            error_free: std::cell::RefCell::new(HashSet::new()),
            decl_spans: HashMap::new(),
            seen: HashSet::new(),
            cur: String::new(),
            loading: Vec::new(),
            base_dir: None,
            user_modules: Vec::new(),
            module_pkg: HashMap::new(),
            deferred: Vec::new(),
            seq_sites: Vec::new(),
            seq_kinds: Vec::new(),
            arith_results: Vec::new(),
            ranges: HashMap::new(),
            joins: HashMap::new(),
            join_monads: HashMap::new(),
            last_checked: None,
            operand_types: None,
            fn_meta: HashMap::new(),
            cur_fn: None,
            calls: Vec::new(),
            dict_for: Vec::new(),
            cur_const: None,
            pending_uses: Vec::new(),
            def_refs: HashMap::new(),
            module_fns: Vec::new(),
            obligations: Vec::new(),
            probes: Vec::new(),
            vacuities: Vec::new(),
            sig_vacuity: None,
            iface: None,
            root: None,
            refs: Vec::new(),
            observed: Vec::new(),
            in_tag: false,
            ctx_missing: None,
            eq_missing: None,
            eq_tid: None,
            tag_calls: HashMap::new(),
            decl_table: HashMap::new(),
            dead: Vec::new(),
            paths: HashMap::new(),
            index: Vec::new(),
            index_of: None,
            index_all: None,
            uid: {
                static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
                NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            },
            decl_at: HashMap::new(),
            redefined: HashSet::new(),
            decl_sig: HashMap::new(),
            def_class: HashMap::new(),
            closed_lemmas: Vec::new(),
            tests: Vec::new(),
            specs: HashMap::new(),
            transparent: HashSet::new(),
            con_invs: HashMap::new(),
            field_types_at: HashMap::new(),
            con_teqs: HashMap::new(),
            class_teqs: HashMap::new(),
            dict_tys: Vec::new(),
            dict_ty_at: HashMap::new(),
            inst_type_spans: HashMap::new(),
            givens: Vec::new(),
            wanted: Vec::new(),
            ty_conds: HashMap::new(),
            ty_param_typings: HashMap::new(),
            ty_cond_defer: None,
            sig_types: false,
            holder: None,
            ty_teqs: HashMap::new(),
            alias_preds: HashMap::new(),
            bounds: HashMap::new(),
            known_cache: std::cell::RefCell::new(HashMap::new()),
            runnable_defs: std::cell::RefCell::new(HashSet::new()),
            early: Default::default(),
            module_proofs: std::cell::RefCell::new(HashMap::new()),
            module_keys: std::cell::RefCell::new(None),
            ill_sorted: std::cell::Cell::new(0),
            proving: std::cell::RefCell::new(HashSet::new()),
            alias_teqs: HashMap::new(),
            result_metas: HashMap::new(),
            arg_of: None,
            head_fns: Vec::new(),
            in_spec: 0,
            in_proof: 0,
            in_erased: 0,
            in_have: 0,
            ghost_uses: HashMap::new(),
            desc_reqs: HashMap::new(),
            dicts_to_describe: Vec::new(),
            insts: Vec::new(),
            desc_uses: HashMap::new(),
            desc_reported: HashSet::new(),
            dict_insts: Vec::new(),
            class_call_insts: Vec::new(),
            elem_pending: Vec::new(),
            pending_bounds: Vec::new(),
            pending_inst: None,
            app_use: None,
            in_app_head: false,
            poly_use: false,
            proof_goal: None,
            tail_owes: None,
            admits: Vec::new(),
            app_expected: None,
            value_expected: None,
            alias_covered: false,
            operand: false,
            untyped: Default::default(),
            check_covered: false,
            head_checks_aliases: false,
            last_inferred: None,
            measure_obs: Vec::new(),
            ends_everywhere: Default::default(),
            rec_calls: Vec::new(),
            spec_vias: HashMap::new(),
            guess_groups: Vec::new(),
            guessed: HashSet::new(),
            saturated_heads: HashSet::new(),
            resource_vars: HashMap::new(),
            local_spans: HashMap::new(),
            binder_spans: HashMap::new(),
            lam_domains: HashMap::new(),
            guard_vars: HashMap::new(),
            stdlib_mode: false,
            map_elem_sub: None,
            use_ctx: None,
            param_uses: HashMap::new(),
            body_fns: Vec::new(),
            elem_conds: Vec::new(),
            elem_cond_at: HashMap::new(),
            body_elems: HashMap::new(),
            memberships: Default::default(),
            def_polarity: Default::default(),
            match_span: Span::default(),
            match_binding: false,
            pm: Default::default(),
            class_defs: HashMap::new(),
            assoc_defs: HashMap::new(),
            assoc_edges: Vec::new(),
            member_heads: HashMap::new(),
            unmentioned: Vec::new(),
            inst_refines: HashMap::new(),
            transparent_members: HashSet::new(),
            default_decls: HashMap::new(),
            default_copies: HashMap::new(),
            default_defs: HashMap::new(),
            copy_defs: HashMap::new(),
            failed_defaults: HashSet::new(),
            default_ref_spans: HashMap::new(),
            own_refs: HashSet::new(),
            copied_from: HashMap::new(),
            default_refs: Vec::new(),
            copy_diags: Vec::new(),
            refined_inst_fns: HashSet::new(),
            pending_class_pres: Vec::new(),
            pending_distinct: Vec::new(),
            pending_new: Vec::new(),
            settled_metas: 0,
            pending_par: Vec::new(),
            class_calls: Vec::new(),
            alias_dicts: Vec::new(),
            class_value_uses: Vec::new(),
            class_local_calls: Vec::new(),
            sig_inst: None,
            instance_sig: None,
            inst_fn_sig: false,
            sig_lemma: false,
            inst_implied: HashMap::new(),
            waiting: Vec::new(),
            waiting_late: Vec::new(),
            late_refinements: Vec::new(),
            mark_wants: Vec::new(),
            pending_classes: Vec::new(),
            local_class_supers: HashMap::new(),
            class_type_preds: HashMap::new(),
            class_type_checks: HashMap::new(),
            lemma_stmts: HashMap::new(),
            class_type_bases_at: HashMap::new(),
            in_class_type_pred: None,
            class_mults: HashMap::new(),
            inst_heads: HashSet::new(),
            class_types_at_inst: HashSet::new(),
            part_reported: HashSet::new(),
            arg_dest: None,
            once_part: None,
            once_through: Vec::new(),
            lam_body: None,
            once_lifted: Vec::new(),
            once_call: None,
            no_lift: false,
            do_line_given: None,
            do_line_calls: None,
            own_later: None,
            own_tyvars: Vec::new(),
            resource_uses: Vec::new(),
            call_uses: Vec::new(),
            copied_in: Vec::new(),
            fn_result: false,
            lam_doms: None,
            resources_to_show: Vec::new(),
            own_generic: HashMap::new(),
            pending_insts: Vec::new(),
            local_ty_params: HashMap::new(),
            local_ty_headers: HashMap::new(),
            local_names: HashMap::new(),
            decl_origin: Vec::new(),
            class_methods: HashSet::new(),
            class_methods_described: HashSet::new(),
            inst_fns: HashSet::new(),
            cycle_tys: HashSet::new(),
            class_lemmas: HashSet::new(),
            dict_defs: HashSet::new(),
            inst_member_of: HashMap::new(),
            instances: HashMap::new(),
            inst_reqs: Vec::new(),
            type_checks: HashMap::new(),
            type_uses: HashMap::new(),
            after_type_checks: Vec::new(),
            wrong_types: HashSet::new(),
            taken_defaults: HashSet::new(),
            type_defaults: HashMap::new(),
            taken_checks: HashMap::new(),
            refills: HashMap::new(),
            default_names: HashSet::new(),
            refill_at: HashMap::new(),
            left_to_instances: HashSet::new(),
            default_dict: None,
            type_dict_reqs: None,
            forall_ok: 0,
            cur_hyps: Vec::new(),
            name_span: Span::default(),
            do_monad: None,
            do_last: None,
            text_override: HashMap::new(),
            synthetic: HashMap::new(),
            blamed: HashSet::new(),
            completion: None,
            completing: None,
            module_deps: HashMap::new(),
            instance_deps: HashMap::new(),
            deps_changes: 0,
        }
    }

    /// Module `m` imports module `dep`.
    pub fn add_import(&mut self, m: &str, dep: &str) {
        self.module_deps.entry(m.to_string()).or_default().push(dep.to_string());
        self.deps_changes += 1;
    }

    /// Module `m`'s checking chose an instance of module `dep`.
    pub fn add_instance_dep(&mut self, m: &str, dep: &str) {
        if self.instance_deps.entry(m.to_string()).or_default().insert(dep.to_string()) {
            self.deps_changes += 1;
        }
    }

    /// The modules `m` depends on directly: those it imports, and those of
    /// the instances its checking chose.
    pub fn deps_of<'a>(&'a self, m: &str) -> impl Iterator<Item = &'a String> + 'a {
        let imports = self.module_deps.get(m).into_iter().flatten();
        imports.chain(self.instance_deps.get(m).into_iter().flatten())
    }

    /// Is module `m` being loaded now? What it depends on isn't all known
    /// until it is loaded.
    pub fn is_loading(&self, m: &str) -> bool {
        self.loading.iter().any(|l| l == m)
    }

    /// Different whenever modules' keys (`verify::module_keys`) may be:
    /// more modules, a dependency recorded, a module begun or finished.
    pub fn deps_version(&self) -> (usize, usize) {
        (self.modules.len(), self.deps_changes)
    }

    /// Take back the diagnostics reported since there were `len`, as if
    /// they had never been: a later one like them is reported.
    pub fn forget_diags(&mut self, len: usize) {
        for (m, d) in self.diags.split_off(len) {
            let (start, end) = if d.code == "E0204" { (0, 0) } else { (d.span.start, d.span.end) };
            self.seen.remove(&(m, start, end, d.message));
        }
    }

    pub fn err(&mut self, d: Diagnostic) {
        // A type error at a call of a template's tag (#126).
        let mut d = d;
        if d.code == "E0201" && d.help.is_none() {
            if let Some(h) = self.tag_calls.get(&(self.cur.clone(), d.span.start, d.span.end)) {
                d.help = Some(h.clone());
            }
        }
        // An unknown name is reported at its first use only; the fix is the same for all.
        let (start, end) = if d.code == "E0204" { (0, 0) } else { (d.span.start, d.span.end) };
        let key = (self.cur.clone(), start, end, d.message.clone());
        if d.is_error() {
            self.note_error();
        }
        if self.seen.insert(key) {
            self.diags.push((self.cur.clone(), d));
        }
    }

    /// A value for a diagnostic: its globals marked, to be shown as the
    /// module refers to them when the diagnostic is filed (`qualify`).
    /// A class's type at a known instance is shown as the instance's
    /// (`Char` for `Seq.Elem String`).
    pub fn show_val(&self, cx: &Cx, v: &Val) -> Text {
        let t = self.reduce_assoc(cx.lvl(), &quote(&self.g, cx.lvl(), v));
        show_marked(&self.g, cx, &t)
    }

    pub fn eval(&self, cx: &Cx, t: &Tm) -> Val {
        eval(&self.g, &cx.env(), t)
    }

    pub fn force(&self, v: &Val) -> Val {
        let f = force(&self.g, v.clone());
        // A type with a representative in the type equations in scope
        // (#209) is seen as it.
        match self.rep_of(&f) {
            Some(r) => force(&self.g, r),
            None => f,
        }
    }

    /// A type headed by an alias (`type T = …`, a refinement or not).
    pub fn is_alias(&self, v: &Val) -> bool {
        matches!(v, Val::Neutral(Head::Def(d), _) if self.g.alias_subject.contains_key(d))
    }

    /// A type with type functions at its head computed (`values (Last ?a)`
    /// is `?a`), stopping at an alias, whose name carries facts (`Nat`):
    /// for the types of variables a pattern or `let` binds (#662).
    pub fn reduce_type(&self, v: &Val) -> Val {
        self.reduce_type_to(v, false)
    }

    /// `reduce_type`, stopping at any alias with `every_alias`, one
    /// without a refinement too (`Bytes`): how a message shows a type.
    pub(super) fn reduce_type_to(&self, v: &Val, every_alias: bool) -> Val {
        let mut v = crate::core::force_meta(&self.g, v.clone());
        // However many: unfolding ends (see `core::unfold`).
        while let Val::Neutral(Head::Def(d), _) = &v {
            if self.alias_preds.contains_key(d) || (every_alias && self.g.alias_subject.contains_key(d)) {
                break;
            }
            match crate::core::unfold(&self.g, &v) {
                Some(u) => {
                    let u = crate::core::force_cases(&self.g, u);
                    // Stuck on an unknown: keep the application, as written.
                    if matches!(&u, Val::Neutral(_, sp) if sp.iter().any(|e| matches!(e, Elim::Case(..)))) {
                        break;
                    }
                    // A class's type at a dictionary not known: as written
                    // (`Seq.Elem s`), not the dictionary's field.
                    if self.g.reads_type_field(&u) {
                        break;
                    }
                    v = u;
                }
                None => break,
            }
        }
        v
    }

    /// A fresh meta applied to the bound locals in scope.
    /// Where elaboration's records end now, to drop what a trial
    /// elaboration adds (`rollback`).
    pub fn mark(&self) -> Mark {
        Mark {
            mark_wants: self.mark_wants.len(),
            lens: [
                self.index.len(),
                self.diags.len(),
                self.deferred.len(),
                self.arith_results.len(),
                self.calls.len(),
                self.obligations.len(),
                self.probes.len(),
                self.vacuities.len(),
                self.refs.len(),
                self.observed.len(),
                self.wanted.len(),
                self.insts.len(),
                self.dict_insts.len(),
                self.class_call_insts.len(),
                self.elem_conds.len(),
                self.pending_class_pres.len(),
                self.class_calls.len(),
                self.alias_dicts.len(),
                self.class_value_uses.len(),
                self.class_local_calls.len(),
                self.ty_cond_defer.as_ref().map_or(0, |d| d.len()),
                self.g.postponed.borrow().len(),
                self.with_errors.len(),
                self.late_refinements.len(),
                self.pending_uses.len(),
                self.resource_uses.len(),
            ],
            seqs: self.seq_sites.len(),
        }
    }

    /// Drop what was recorded since `m`: a trial elaboration leaves no
    /// diagnostics, obligations or requests behind. (The unknowns it solved
    /// stay solved: elaborating the same text again solves them the same way.)
    pub fn rollback(&mut self, m: &Mark) {
        let [index, diags, deferred, arith, calls, obligations, probes, vacuities, refs, observed, wanted, insts, dict_insts, class_call_insts, elem_conds, class_pres, class_calls, alias_dicts, value_uses, local_calls, ty_cond, postponed, with_errors, late, uses, resource_uses] = m.lens;
        self.seq_sites.truncate(m.seqs);
        self.resource_uses.truncate(resource_uses);
        self.index.truncate(index);
        self.diags.truncate(diags);
        self.with_errors.truncate(with_errors);
        self.late_refinements.truncate(late);
        self.pending_uses.truncate(uses);
        self.deferred.truncate(deferred);
        self.arith_results.truncate(arith);
        self.calls.truncate(calls);
        self.obligations.truncate(obligations);
        self.probes.truncate(probes);
        self.vacuities.truncate(vacuities);
        self.refs.truncate(refs);
        self.observed.truncate(observed);
        self.wanted.truncate(wanted);
        self.insts.truncate(insts);
        self.dict_insts.truncate(dict_insts);
        self.class_call_insts.truncate(class_call_insts);
        self.elem_conds.truncate(elem_conds);
        self.pending_class_pres.truncate(class_pres);
        self.class_calls.truncate(class_calls);
        self.alias_dicts.truncate(alias_dicts);
        self.class_value_uses.truncate(value_uses);
        self.class_local_calls.truncate(local_calls);
        if let Some(d) = &mut self.ty_cond_defer {
            d.truncate(ty_cond);
        }
        self.mark_wants.truncate(m.mark_wants);
        self.g.postponed.borrow_mut().truncate(postponed);
    }

    /// Run `f` as a trial (#385): what it records is dropped after, and the
    /// requests waiting before it are set aside while it runs, so it neither
    /// sees nor settles them. Its names aren't indexed.
    pub fn trial<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let m = self.mark();
        let reqs = std::mem::take(&mut self.inst_reqs);
        let waiting = std::mem::take(&mut self.waiting);
        let waiting_late = std::mem::take(&mut self.waiting_late);
        let late_refinements = std::mem::take(&mut self.late_refinements);
        let index = (self.index_of.take(), self.index_all.take());
        // Its diagnostics are dropped, so they may be reported after.
        let seen = self.seen.clone();
        let r = f(self);
        self.rollback(&m);
        self.seen = seen;
        self.inst_reqs = reqs;
        self.waiting = waiting;
        self.waiting_late = waiting_late;
        self.late_refinements = late_refinements;
        (self.index_of, self.index_all) = index;
        r
    }

    pub fn fresh_meta(&mut self, cx: &Cx) -> Tm {
        let m = self.g.fresh_meta();
        let mut t = Tm::Meta(m);
        for lvl in cx.bound() {
            t = Tm::App(Rc::new(t), Rc::new(cx.var(lvl)), Icit::Expl, Mult::Many, crate::core::Pos::NONE);
        }
        t
    }

    /// An unknown that may depend on the type-level locals in scope (those
    /// whose type ends in `Type`), not on values.
    pub fn fresh_meta_over_types(&mut self, cx: &Cx) -> Tm {
        let m = self.g.fresh_meta();
        let mut t = Tm::Meta(m);
        for lvl in cx.bound() {
            if self.is_type_level(&cx.locals[lvl].ty) {
                t = Tm::App(Rc::new(t), Rc::new(cx.var(lvl)), Icit::Expl, Mult::Many, crate::core::Pos::NONE);
            }
        }
        t
    }

    /// Whether values of type `ty` are types or type constructors.
    fn is_type_level(&self, ty: &Val) -> bool {
        match self.force(ty) {
            Val::Univ(_) => true,
            Val::Pi(_, _, _, _, clo, _) => {
                let body = crate::core::apply_closure(&self.g, &clo, Val::Error);
                self.is_type_level(&body)
            }
            // Not yet known: may be a type.
            Val::Neutral(Head::Meta(_), _) => true,
            _ => false,
        }
    }

    /// Record that the unknown `mt` (from `fresh_meta`) stands for the
    /// implicit parameter `x` of the function `head` is (#627).
    pub fn name_meta(&mut self, cx: &Cx, mt: &Tm, x: &Name, dom: &Val, head: &Tm) {
        if x.starts_with('$') || x.is_empty() || &**x == "_" {
            return;
        }
        let mut h = mt;
        let mut spine = 0;
        while let Tm::App(f, ..) = h {
            spine += 1;
            h = f;
        }
        let Tm::Meta(m) = h else { return };
        let f = head.head();
        let owner = match f {
            Tm::Def(d) => Some(Marked::Def(*d)),
            Tm::Con(c) => Some(Marked::Con(*c)),
            _ => None,
        };
        let at = Some((Name::from(self.cur.as_str()), self.name_span.start));
        // A type (`Type`) or a type constructor (`Type -> Type`, M25).
        let mut arity = 0;
        let mut d = self.force(dom);
        let is_type = loop {
            match d {
                Val::Univ(_) => break true,
                Val::Pi(_, _, _, a, c, _) if matches!(self.force(&a), Val::Univ(_)) => {
                    arity += 1;
                    d = self.force(&apply_closure(&self.g, &c, Val::var(cx.lvl())));
                }
                _ => break false,
            }
        };
        self.g.meta_origins.borrow_mut().insert(*m, crate::core::MetaOrigin { name: x.clone(), owner, at, spine, is_type, arity });
    }

    pub fn fresh_meta_val(&mut self, cx: &Cx) -> Val {
        let t = self.fresh_meta(cx);
        self.eval(cx, &t)
    }

    /// A type for a message: computed (`BadPlaceholder`, not the call that
    /// gives it), but an alias by its name and arguments, as written
    /// (`Nat`, not `Int`; `Bytes`, not `Array U8`), the one a type
    /// function gives too.
    pub fn show_written(&self, cx: &Cx, v: &Val) -> Text {
        let r = self.reduce_type_to(v, true);
        if self.is_alias(&r) {
            return self.show_val(cx, &r);
        }
        match self.force(v) {
            // Stuck on an unknown: as written (`values s Int`), not `match s …`.
            Val::Neutral(_, sp) if sp.iter().any(|e| matches!(e, Elim::Case(..))) => self.show_val(cx, v),
            // A class's type at a type parameter (#133): `Display.Options a`.
            Val::Neutral(_, sp) if sp.iter().any(|e| matches!(e, Elim::Field(c, i) if self.g.is_type_field(*c, *i))) => self.show_val(cx, v),
            f => self.show_val(cx, &f),
        }
    }

    /// `actual`, a function type, with its parameters' `own` dropped where
    /// `expected` has none, to tell a mismatch only in `own` from others.
    fn own_as_many(&self, cx: &Cx, expected: &Val, actual: &Val) -> Option<Val> {
        fn relax(e: &Tm, a: &Tm) -> Option<Tm> {
            match (e, a) {
                (Tm::Pi(_, me, ie, _, eb, _), Tm::Pi(x, ma, ia, da, ab, o)) if ie == ia => {
                    let m = if *ma == Mult::One && *me == Mult::Many { Mult::Many } else { *ma };
                    let b = relax(eb, ab).unwrap_or_else(|| (**ab).clone());
                    Some(Tm::Pi(x.clone(), m, *ia, da.clone(), Rc::new(b), *o))
                }
                _ => None,
            }
        }
        let (Val::Pi(..), Val::Pi(..)) = (self.force(expected), self.force(actual)) else { return None };
        let l = cx.lvl();
        let t = relax(&quote(&self.g, l, expected), &quote(&self.g, l, actual))?;
        Some(eval(&self.g, &cx.env(), &t))
    }

    /// An instance's function `actual`, in its dictionary where the class's
    /// type `expected` is: a parameter whose type in the class is a
    /// function type without `own` may be `own` in the instance (§9.8). Its
    /// type with each such parameter as the class has it; `None` where
    /// there is none.
    pub fn own_params_as_class(&self, cx: &Cx, expected: &Val, actual: &Val) -> Option<Val> {
        let io_once = self.g.well_known.io_once;
        fn relax(e: &Tm, a: &Tm, changed: &mut bool, io_once: Option<TyId>) -> Tm {
            match (e, a) {
                (Tm::Pi(_, me, ie, de, eb, _), Tm::Pi(x, ma, ia, da, ab, o)) if ie == ia => {
                    let (m, d) = match (*ia, *me, *ma, &**de, &**da) {
                        (Icit::Expl, Mult::Many, Mult::One, Tm::Pi(.., Arrow::Fn), Tm::Pi(y, m, i, dd, db, Arrow::Once)) => {
                            *changed = true;
                            (Mult::Many, Rc::new(Tm::Pi(y.clone(), *m, *i, dd.clone(), db.clone(), Arrow::Fn)))
                        }
                        // An action to run exactly once (`own (Io a)`).
                        (Icit::Expl, Mult::Many, Mult::One, Tm::TyConApp(io, _), Tm::TyConApp(once, xs)) if *io != *once && io_once == Some(*once) => {
                            *changed = true;
                            (Mult::Many, Rc::new(Tm::TyConApp(*io, xs.clone())))
                        }
                        // Any other parameter used exactly once (`pure x`
                        // at `Io`).
                        (Icit::Expl, Mult::Many, Mult::One, _, _) => {
                            *changed = true;
                            (Mult::Many, da.clone())
                        }
                        _ => (*ma, da.clone()),
                    };
                    Tm::Pi(x.clone(), m, *ia, d, Rc::new(relax(eb, ab, changed, io_once)), *o)
                }
                _ => a.clone(),
            }
        }
        let (Val::Pi(..), Val::Pi(..)) = (self.force(expected), self.force(actual)) else { return None };
        let l = cx.lvl();
        let mut changed = false;
        let t = relax(&quote(&self.g, l, expected), &quote(&self.g, l, actual), &mut changed, io_once);
        changed.then(|| eval(&self.g, &cx.env(), &t))
    }

    /// `own` on a function type's parameter is implied by the parameter's
    /// type (#533), decided where the arrow is written: a type still being
    /// computed there (`values s a`) may be a resource, so it is `own`. Once
    /// the type is known not to hold one (`values One Int` is `Int`), `own`
    /// means nothing: both sides drop it (#672 b).
    fn moot_own(&self, cx: &Cx, expected: &Val, actual: &Val) -> Option<(Val, Val)> {
        fn go(e: &Elab, t: &Tm, changed: &mut bool) -> Tm {
            match t {
                Tm::Pi(x, m, i, a, b, o) => {
                    let a2 = go(e, a, changed);
                    let b2 = go(e, b, changed);
                    let m2 = if *m == Mult::One && e.never_linear(&a2) {
                        *changed = true;
                        Mult::Many
                    } else {
                        *m
                    };
                    Tm::Pi(x.clone(), m2, *i, Rc::new(a2), Rc::new(b2), *o)
                }
                _ => t.clone(),
            }
        }
        let (Val::Pi(..), Val::Pi(..)) = (self.force(expected), self.force(actual)) else { return None };
        let l = cx.lvl();
        let mut changed = false;
        let e = go(self, &quote(&self.g, l, expected), &mut changed);
        let a = go(self, &quote(&self.g, l, actual), &mut changed);
        changed.then(|| (eval(&self.g, &cx.env(), &e), eval(&self.g, &cx.env(), &a)))
    }

    /// A type known never to hold a resource: no variables or unsolved
    /// metas left to decide it, and not linear (#672 b).
    pub fn never_linear(&self, t: &Tm) -> bool {
        let mut fv = std::collections::BTreeSet::new();
        crate::core::free_vars(t, 0, &mut fv);
        fv.is_empty() && !has_meta(t) && !self.type_linear(t)
    }

    /// Unify, reporting a type mismatch on failure. Returns false on failure.
    pub fn unify_at(&mut self, cx: &Cx, expected: &Val, actual: &Val, span: Span, what: &'static str) -> bool {
        let mut r = unify(&self.g, cx.lvl(), expected, actual);
        // Modulo the type equations in scope (#209).
        if r.is_err() && !self.givens.is_empty() {
            let (e, a) = (self.rep_deep(cx.lvl(), expected), self.rep_deep(cx.lvl(), actual));
            r = unify(&self.g, cx.lvl(), &e, &a);
        }
        // With the values known here as what they are (§5.2): `x~pick b` is
        // an `Int` in the `then` branch of `if b`.
        if r.is_err() && !cx.known_as.is_empty() {
            let (e, a) = (self.known_type(cx, expected), self.known_type(cx, actual));
            if e.is_some() || a.is_some() {
                let e = e.unwrap_or_else(|| expected.clone());
                let a = a.unwrap_or_else(|| actual.clone());
                r = unify(&self.g, cx.lvl(), &e, &a);
            }
        }
        if r.is_err() {
            if let Some((e, a)) = self.moot_own(cx, expected, actual) {
                r = unify(&self.g, cx.lvl(), &e, &a);
            }
        }
        // The types differ only in `own`: a function taking a resource where
        // the type expected doesn't say its parameter is `own` (an instance
        // of a class whose function doesn't, at a resource type, #643 i).
        if r.is_err() {
            if let Some(relaxed) = self.own_as_many(cx, expected, actual) {
                if unify(&self.g, cx.lvl(), expected, &relaxed).is_ok() {
                    let (e, a) = (self.show_written(cx, expected), self.show_written(cx, actual));
                    self.err(
                        Diagnostic::error("E0201", text!("type mismatch: expected `{e}`, found `{a}`"), span)
                            .with_label(text!("this takes a resource, but `{e}` doesn't take its parameter as `own`"))
                            .with_help(text!("write `own` on that parameter where the type is declared (for a class's function, `{}` in the class)", self.prelude_example("x~own a", true))),
                    );
                    return false;
                }
            }
        }
        if r.is_ok() {
            self.note_postponed(cx.lvl(), expected, actual, span, cx.names(), what);
        } else {
            self.g.postponed.borrow_mut().clear();
        }
        match r {
            Ok(()) => {
                self.decide_sequences();
                true
            }
            Err(why) => {
                // Show computed types (`BadPlaceholder`, not the call that gives
                // it), but a refinement alias by its name (`U8`, not `Nat`).
                let (e, a) = (self.show_written(cx, expected), self.show_written(cx, actual));
                let (expected, actual) = (&self.force(expected), &self.force(actual));
                // A function checked later whose result type isn't written.
                let pending = [expected, actual].into_iter().find_map(|v| match v {
                    Val::Neutral(Head::Meta(m), _) => self.result_metas.get(m).copied(),
                    _ => None,
                });
                if let Some(f) = pending {
                    let name = self.named_def(f);
                    self.err(
                        Diagnostic::error("E0201", text!("the result type of `{name}` isn't known yet here"), span)
                            .with_label(text!("`{name}` is checked after this, since they call each other"))
                            .with_help(text!("write `{name}`'s result type in its signature (`-> {r} : …, {r}~{e}`)", r = crate::core::mark(crate::core::Marked::Local, "r"))),
                    );
                    return false;
                }
                // A mismatch about an unknown already in a reported one
                // follows from it (#627 c).
                let unknowns = {
                    let mut v = self.unknowns(cx.lvl(), expected);
                    for m in self.unknowns(cx.lvl(), actual) {
                        if !v.contains(&m) {
                            v.push(m);
                        }
                    }
                    v
                };
                if unknowns.iter().any(|m| self.follows_error(m)) {
                    return false;
                }
                // A `do` block's last line of another monad (#1008).
                if let (Some(last), Some(block)) = (self.do_last, self.do_monad.clone()) {
                    if last == span {
                        if let Some((line, _)) = self.split_monadic(cx, actual, span) {
                            if unify(&self.g, cx.lvl(), &block, &line).is_err() {
                                let d = self.monads_differ(cx, &line, &block, &a, span);
                                self.err(d);
                                return false;
                            }
                        }
                    }
                }
                self.blamed.extend(unknowns.iter().copied());
                // `Type` itself, in place of one of the types it holds.
                if let (Val::Univ(_), Val::Univ(_)) = (expected, actual) {
                    self.err(
                        Diagnostic::error("E0201", text!("`Type` can't be given where a type is expected"), span)
                            .with_label(text!("`Type` holds the types, and isn't one of those it holds")),
                    );
                    return false;
                }
                // A value where a type or a type constructor is expected (a
                // parameter `f~ghost (Type -> Type)` left out at a call):
                // say what to pass.
                if let Some(d) = self.value_for_kind(cx, expected, actual, &e, &a, span) {
                    self.err(d);
                    return false;
                }
                let mut d = Diagnostic::error("E0201", text!("type mismatch: expected `{e}`, found `{a}`"), span)
                    .with_label(text!("{} has type `{a}`", wording(what)));
                if let Some((n, uses)) = self.unknowns_note(&unknowns, why, &e, &a) {
                    d = d.with_note(n);
                    for (m, at, text) in uses {
                        d = d.with_secondary_in(&*m, at, text);
                    }
                }
                // A type computed from a variable can't be computed (§8.9):
                // say which, and how to make it known. Sealing isn't the
                // cause then.
                let on_var = [expected, actual].into_iter().find_map(|v| self.type_on_variable(cx, &quote(&self.g, cx.lvl(), v), 0));
                if let Some((subject, level)) = &on_var {
                    let shown = show_marked(&self.g, cx, subject);
                    let root = show_marked(&self.g, cx, &Tm::Var(cx.lvl() - 1 - level));
                    d = d.with_note(text!(
                        "the type can't be computed when compiling: it depends on `{shown}`, whose value is known only when the program runs"
                    ));
                    if let Some(at) = cx.locals[*level].span {
                        d = d.with_secondary(at, text!("the type depends on `{root}`, bound here"));
                    }
                    let few = self.subject_type(cx, subject).is_some_and(|t| match self.force(&t) {
                        Val::TyCon(id, _) => {
                            let ti = &self.g.tys[id.0 as usize];
                            !ti.is_record && !ti.is_abstract && !ti.ctors.is_empty()
                        }
                        _ => false,
                    });
                    d = d.with_help(if few {
                        text!("`match` on `{shown}`: in each arm its value is known, and so is the type")
                    } else {
                        text!("pass a literal or a constant instead of `{shown}`, so that its value is known when compiling")
                    });
                }
                // A sealed function in a type never unfolds outside its module (#537).
                let mut sealed = Vec::new();
                for v in [expected, actual] {
                    collect_sealed(&quote(&self.g, cx.lvl(), v), &self.g, &self.cur, &mut sealed);
                }
                if let (Some(s), None) = (sealed.first(), &on_var) {
                    let module = module_named(&self.g.defs[s.def.0 as usize].module);
                    d = d.with_help(match self.sealed_subject(&self.cur, s, cx) {
                        (subject, plural, true) => text!(
                            "{subject} {} a private function of `{module}`, where function bodies are sealed: its value isn't visible here",
                            if plural { text!("use") } else { text!("uses") }
                        ),
                        (subject, _, false) => text!(
                            "{subject} is defined in `{module}`, where function bodies are sealed: its value isn't visible here unless it is exported `transparent`"
                        ),
                    });
                }
                if crate::core::undecided(&self.g, actual).is_some() {
                    if let Some(h) = self.build_help(cx, expected) {
                        d = d.with_help(h);
                    }
                }
                self.err(d);
                false
            }
        }
    }

}

impl Elab {
    /// The variable a type computed from a value can't be computed for
    /// (§8.9): in `t` (under `depth` binders of its own), what computing it
    /// waits for (a `match`'s scrutinee, a primitive's or a function's
    /// argument) that is a local of `cx` holding a value (not a type, nor a
    /// clause's dictionary), or a field read from one: that subject, over
    /// `cx`, and the local's level.
    pub(crate) fn type_on_variable(&self, cx: &Cx, t: &Tm, depth: usize) -> Option<(Tm, usize)> {
        // What computing `t` waits for: a `match`'s scrutinee, a
        // primitive's or a function's arguments.
        let waits: Vec<&Tm> = match t {
            Tm::Case(s, _) => vec![&**s],
            Tm::PrimApp(_, args, _) => args.iter().collect(),
            _ => match t.spine() {
                (Tm::Def(_), args) => args.into_iter().map(|a| &**a).collect(),
                _ => Vec::new(),
            },
        };
        for a in waits {
            if let Some(found) = self.variable_subject(cx, a, depth) {
                return Some(found);
            }
        }
        let mut found = None;
        t.any_sub(|x, n| {
            found = self.type_on_variable(cx, x, depth + n);
            found.is_some()
        });
        found
    }

    /// `a` (under `depth` binders), if it is a local of `cx` holding a
    /// value, or a field read from one: over `cx`, with the local's level.
    fn variable_subject(&self, cx: &Cx, a: &Tm, depth: usize) -> Option<(Tm, usize)> {
        let level = match a {
            Tm::Var(i) if *i >= depth => cx.lvl().checked_sub(1 + i - depth)?,
            Tm::Field(x, ..) => return self.variable_subject(cx, x, depth).map(|(_, l)| (crate::core::rename_free(a, 0, &|v| v - depth), l)),
            _ => return None,
        };
        let holds_value = match self.force(&cx.locals[level].ty) {
            Val::Univ(_) | Val::Pi(..) => false,
            // A clause's dictionary (`Seq s`): nothing the program names or
            // passes.
            Val::TyCon(t, _) => !self.class_defs.contains_key(&t),
            _ => true,
        };
        holds_value.then(|| (Tm::Var(cx.lvl() - 1 - level), level))
    }

    /// The type of `t`, a local of `cx` or a field read from one, as far as
    /// known (an earlier field's value isn't).
    fn subject_type(&self, cx: &Cx, t: &Tm) -> Option<Val> {
        match t {
            Tm::Var(i) => Some(cx.locals[cx.lvl().checked_sub(1 + i)?].ty.clone()),
            Tm::Field(x, c, k, _) => {
                let Val::TyCon(_, args) = self.force(&self.subject_type(cx, x)?) else {
                    return None;
                };
                let f = self.g.cons.get(c.0 as usize)?.fields.get(*k)?;
                let mut env = args.to_vec();
                env.extend(std::iter::repeat_n(Val::Error, *k));
                Some(eval(&self.g, &crate::core::Env::from(env), &f.3))
            }
            _ => None,
        }
    }

    /// E0201 for a value of type `a` given where a type or a type
    /// constructor of kind `e` is expected: at a call, naming the
    /// parameter, with an example of what to pass.
    fn value_for_kind(&self, cx: &Cx, expected: &Val, actual: &Val, e: &Text, a: &Text, span: Span) -> Option<Diagnostic> {
        let kind = |v: &Val| match force(&self.g, v.clone()) {
            Val::Univ(_) => Some(0),
            v @ Val::Pi(..) => {
                let t = quote(&self.g, cx.lvl(), &v);
                let mut n = 0;
                let mut b = &t;
                while let Tm::Pi(_, _, _, _, c, _) = b {
                    n += 1;
                    b = c;
                }
                is_type_former(&t).then_some(n)
            }
            _ => None,
        };
        let n = kind(expected)?;
        if kind(actual).is_some() || matches!(force(&self.g, actual.clone()), Val::Error | Val::Neutral(Head::Meta(_), _)) {
            return None;
        }
        let what = if n == 0 { text!("a type") } else { text!("a type constructor (`{e}`)") };
        let mut d = Diagnostic::error("E0201", text!("type mismatch: expected {what}, found a value of type `{a}`"), span)
            .with_label(text!("this is a value of type `{a}`"));
        let example = match n {
            0 => Some(self.prelude_named("Int")),
            1 => Some(self.prelude_named("Option")),
            2 => Some(self.prelude_named("Result")),
            _ => None,
        };
        let such = example.map(|x| text!(", such as `{x}`")).unwrap_or_default();
        let one = if n == 0 { text!("a type") } else { text!("a type constructor") };
        if let Some(ArgDest { callee, param: Some(p), .. }) = self.arg_dest.clone().filter(|d| d.span == span) {
            d = d.with_help(text!("`{callee}`'s parameter `{p}` takes {one}{such}: pass one here"));
        } else {
            d = d.with_help(text!("pass {one} here{such}"));
        }
        Some(d)
    }

    /// The unknowns in `v` the checker hasn't worked out, in order.
    /// An unknown that is unknown because of an error already reported: one
    /// in a reported mismatch, a dictionary not found (#627 c), or one
    /// compared with an error (an argument that failed to check).
    pub fn follows_error(&self, m: &MetaId) -> bool {
        self.blamed.contains(m) || (self.g.errored.borrow().contains(m) && self.reported_error())
    }

    /// An error has been reported: an error in a term is one of its.
    pub fn reported_error(&self) -> bool {
        self.diags.iter().any(|(_, d)| d.severity == crate::diag::Severity::Error)
    }

    pub fn unknowns(&self, lvl: usize, v: &Val) -> Vec<MetaId> {
        fn go(g: &Globals, t: &Tm, lvl: usize, out: &mut Vec<MetaId>) {
            match t {
                Tm::Meta(m) => match g.meta(*m) {
                    Some(v) => go(g, &quote(g, lvl, &v), lvl, out),
                    None => {
                        if !out.contains(m) {
                            out.push(*m)
                        }
                    }
                },
                Tm::App(f, a, ..) => {
                    go(g, f, lvl, out);
                    go(g, a, lvl, out);
                }
                Tm::Pi(_, _, _, a, b, _) => {
                    go(g, a, lvl, out);
                    go(g, b, lvl + 1, out);
                }
                Tm::Lam(_, _, _, b) => go(g, b, lvl + 1, out),
                Tm::TyConApp(_, v) | Tm::ConApp(_, v) => v.iter().for_each(|x| go(g, x, lvl, out)),
                _ => {}
            }
        }
        let mut out = Vec::new();
        go(&self.g, &quote(&self.g, lvl, v), lvl, &mut out);
        out
    }

    /// What the named unknowns in a message stand for (#627): "`?f` is
    /// `doubled`'s type parameter `f`, a type constructor like `List`", and
    /// why `?f x` can't be the other type. Where one function is used more
    /// than once among them, each use's are said apart by a label there
    /// (module, place and text: "`?a1` is from this `nothing`"). The
    /// unknowns are marked, so the diagnostic tells apart two of one name
    /// (§6 rule 8).
    #[allow(clippy::type_complexity)]
    fn unknowns_note(
        &self,
        unknowns: &[MetaId],
        why: crate::core::UnifyError,
        e: &Text,
        a: &Text,
    ) -> Option<(Text, Vec<(Name, crate::source::Span, Text)>)> {
        let origins = self.g.meta_origins.borrow();
        let named: Vec<(MetaId, &crate::core::MetaOrigin)> = unknowns.iter().filter_map(|m| origins.get(m).map(|o| (*m, o))).collect();
        if named.is_empty() {
            return None;
        }
        let shown = |m: MetaId, o: &crate::core::MetaOrigin| text!("`?{}`", crate::core::mark(Marked::Meta(m), &o.name));
        // A function used more than once among them: its uses said apart.
        let apart = |o: &crate::core::MetaOrigin| o.owner.is_some() && named.iter().any(|(_, p)| p.owner == o.owner && p.at != o.at);
        // By function (and use, where said apart), in order of first appearance.
        type Group<'a> = (Option<Marked>, Option<(Name, u32)>, Vec<(MetaId, &'a crate::core::MetaOrigin)>);
        let mut groups: Vec<Group> = Vec::new();
        for &(m, o) in &named {
            let at = if apart(o) { o.at.clone() } else { None };
            match groups.iter_mut().find(|g| g.0 == o.owner && g.1 == at) {
                Some(g) => g.2.push((m, o)),
                None => groups.push((o.owner, at, vec![(m, o)])),
            }
        }
        let mut uses = Vec::new();
        let not_applied = match why {
            crate::core::UnifyError::NotApplied(m) => origins.get(&m).map(|_| {
                // The side without the unknown.
                if crate::core::marks(e).iter().any(|x| x.0 == Marked::Meta(m)) { a.clone() } else { e.clone() }
            }),
            crate::core::UnifyError::Mismatch => None,
        };
        let mut parts = Vec::new();
        for (owner, at, os) in &groups {
            let unk = os.iter().map(|(m, o)| shown(*m, o)).collect::<Vec<_>>();
            let params = os.iter().map(|(_, o)| text!("`{}`", local_named(&o.name))).collect::<Vec<_>>();
            let kind = if os.iter().all(|(_, o)| o.is_type) { text!("type parameter") } else { text!("implicit parameter") };
            let whose = match owner {
                Some(f) => text!("`{}`'s ", crate::core::mark(*f, &self.marked_name(*f))),
                None => Text::new(),
            };
            let mut p = if os.len() == 1 {
                text!("{} is {whose}{kind} {}", unk[0], params[0])
            } else {
                text!("{} are {whose}{kind}s {}", and_list(&unk), and_list(&params))
            };
            // The use, where it has a place in the source.
            if let (Some((m, start)), Some(f)) = (at, owner) {
                if let Some(sp) = self.name_span(m, *start) {
                    let f = crate::core::mark(*f, &self.marked_name(*f));
                    let are = if os.len() == 1 { text!("is") } else { text!("are") };
                    uses.push((m.clone(), sp, text!("{} {are} from this `{f}`", and_list(&unk))));
                }
            }
            if os.len() == 1 && os[0].1.arity > 0 {
                p += text!(", a type constructor like `{}`", self.prelude_named("List"));
            }
            parts.push(p);
        }
        let mut note = parts.joined("; ");
        if let Some(other) = not_applied {
            let one = named.len() == 1 && named[0].1.arity > 0;
            note += if one { text!("; `{other}` isn't one applied to a type") } else { text!("; `{other}` isn't a type constructor applied to a type") };
        }
        Some((note, uses))
    }

    /// `d` as a diagnostic names it: marked, so that filing it tells it
    /// apart from another declaration of its name (§6 rule 8). A
    /// diagnostic names a declaration only this way (`named_ty`,
    /// `named_con`, `show_marked`).
    pub(crate) fn named_def(&self, d: DefId) -> Text {
        crate::core::mark(Marked::Def(d), &self.g.defs[d.0 as usize].name)
    }

    /// The declaration `s` as a diagnostic names it (`named_def`).
    pub(crate) fn named_sym(&self, s: Sym) -> Text {
        match s {
            Sym::Def(d) => self.named_def(d),
            Sym::Ty(t) => self.named_ty(t),
            Sym::Con(c) => self.named_con(c),
            Sym::Len => crate::core::verbatim(BUILTIN_LEN),
            Sym::Univ => crate::core::verbatim("Type"),
        }
    }

    /// `t` as a diagnostic names it (`named_def`).
    pub(crate) fn named_ty(&self, t: TyId) -> Text {
        crate::core::mark(Marked::Ty(t), &self.g.tys[t.0 as usize].name)
    }

    /// `c` as a diagnostic names it (`named_def`).
    pub(crate) fn named_con(&self, c: ConId) -> Text {
        crate::core::mark(Marked::Con(c), &self.g.cons[c.0 as usize].name)
    }

    /// The name `m` is declared with.
    fn marked_name(&self, m: Marked) -> Name {
        match m {
            Marked::Def(d) => self.g.defs[d.0 as usize].name.clone(),
            Marked::Ty(t) => self.g.tys[t.0 as usize].name.clone(),
            Marked::Con(c) => self.g.cons[c.0 as usize].name.clone(),
            Marked::Var { .. } | Marked::Meta(_) | Marked::Written { .. } | Marked::Prelude { .. } | Marked::Local => Name::from(""),
        }
    }
}

/// `a`, `a and b`, `a, b and c`.
pub fn and_list(xs: &[Text]) -> Text {
    match xs {
        [] => Text::new(),
        [x] => x.clone(),
        [init @ .., last] => text!("{} and {last}", init.joined(", ")),
    }
}

/// A type constructor applied to arguments, in either shape the elaborator builds.
fn tycon_app(t: &Tm) -> Option<(TyId, Vec<&Tm>)> {
    match t {
        Tm::TyCon(id) => Some((*id, Vec::new())),
        Tm::TyConApp(id, args) => Some((*id, args.iter().collect())),
        Tm::App(..) => {
            let (h, args) = t.spine();
            match h {
                Tm::TyCon(id) => Some((*id, args.into_iter().map(|a| &**a).collect())),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether a type declaration holds a resource.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lin {
    No,
    Yes,
    Depends,
}

impl Lin {
    fn or(self, o: Lin) -> Lin {
        match (self, o) {
            (Lin::Yes, _) | (_, Lin::Yes) => Lin::Yes,
            (Lin::Depends, _) | (_, Lin::Depends) => Lin::Depends,
            _ => Lin::No,
        }
    }

    fn of(b: bool) -> Lin {
        if b { Lin::Yes } else { Lin::No }
    }
}

/// What `val_linear` is inside: a type whose field's type is computed, or
/// a stuck `match` (by its address), innermost first. In `LinFix`, a type
/// is its row.
#[derive(Clone, Copy, PartialEq)]
enum LinStep {
    Ty(TyId),
    Row(usize),
    Case(usize),
}

struct LinPath {
    step: LinStep,
    up: Option<Rc<LinPath>>,
}

/// Is a type a resource that holds itself at ever larger arguments (`Made f a`
/// holds a `Made (Twice f) a`)? A type is one when a type it holds is, so all
/// that matters of a type argument is when it makes a type a resource. A type
/// does or doesn't. A type constructor always does (given inputs that are
/// none), or does only where one of some of its inputs is one, an input that
/// is a constructor itself being one where it always makes one. So there are
/// finitely many type arguments, each written one way: a variable (`NONE`, or
/// `ONE`, a resource) applied to those inputs. A value that differs from the
/// one the type is inside is taken as unknown (`UNKNOWN`), and a type read
/// from it as a resource. A class's type read from an instance's dictionary
/// is one where a type the instance is for is, since no instance gives one
/// otherwise (`check_given_types`). The answer is the
/// least one that each type's fields agree with, reached in rounds from "no".
struct LinFix {
    rows: Vec<LinRow>,
    round: usize,
    changed: bool,
}

impl LinFix {
    /// Variables above any context's and below those `lin_work` makes.
    const NONE: usize = usize::MAX / 2 - 1;
    const ONE: usize = usize::MAX / 2 - 2;
    const UNKNOWN: usize = usize::MAX / 2 - 3;
    const KEY: usize = usize::MAX - (1 << 24);

    fn row(&self, step: LinStep, args: &[Tm]) -> Option<usize> {
        self.rows.iter().position(|r| r.step == step && r.args.len() == args.len() && r.args.iter().zip(args).all(|(a, b)| tm_eq(a, b)))
    }

    /// It is linear.
    fn learn(&mut self, step: LinStep, args: Vec<Tm>) {
        match self.row(step, &args) {
            Some(i) if self.rows[i].linear => return,
            Some(i) => self.rows[i].linear = true,
            None => self.rows.push(LinRow { step, args, linear: true, round: self.round }),
        }
        self.changed = true;
    }
}

/// What `LinFix` knows of a type at its arguments, or of a stuck `match`
/// (which has none); the round it was last looked into.
struct LinRow {
    step: LinStep,
    args: Vec<Tm>,
    linear: bool,
    round: usize,
}

impl LinPath {
    fn has(p: &Option<Rc<LinPath>>, step: LinStep) -> bool {
        let mut p = p.as_deref();
        while let Some(q) = p {
            if q.step == step {
                return true;
            }
            p = q.up.as_deref();
        }
        false
    }
}

impl Elab {
    /// A cown owns its contents; its handle may be shared (#533), and it can't
    /// hold a resource (#643 k). A future of a resource is a resource, joined
    /// exactly once (#643 l).
    /// An action (`Io a`) holds none of what it gives: it gives it when it
    /// runs (§8). Nor does an instance hold what its functions give: `nil`,
    /// at a list of files, is an empty list, given as often as it is used.
    fn is_owner(&self, t: TyId) -> bool {
        Some(t) == self.g.well_known.cown || Some(t) == self.g.well_known.io || self.class_defs.contains_key(&t)
    }

    /// Is a type declared with a resource in a constructor field (#533)? `Depends`
    /// when a field's type is computed from the parameters (`pipe_end ss.stdout`,
    /// #611): then it is a resource for some arguments and not others.
    fn ty_lin(&self, t: TyId, visiting: &mut Vec<TyId>) -> Lin {
        if self.g.tys[t.0 as usize].is_resource {
            return Lin::Yes;
        }
        if self.is_owner(t) || visiting.contains(&t) {
            return Lin::No;
        }
        visiting.push(t);
        let ti = &self.g.tys[t.0 as usize];
        let mut r = Lin::No;
        for c in &ti.ctors {
            for (k, f) in self.g.cons[c.0 as usize].fields.iter().enumerate() {
                if self.hides_own(*c, k) {
                    r = Lin::Yes;
                } else if f.1 != Mult::Zero {
                    r = r.or(self.field_lin(&f.3, visiting));
                }
            }
        }
        visiting.pop();
        r
    }

    /// A field's type, in the context of the parameters and earlier fields.
    fn field_lin(&self, t: &Tm, visiting: &mut Vec<TyId>) -> Lin {
        if let Some((id, args)) = tycon_app(t) {
            if self.is_owner(id) {
                return Lin::No;
            }
            return args.iter().fold(self.ty_lin(id, visiting), |r, a| r.or(self.field_lin(a, visiting)));
        }
        match t {
            Tm::TyCon(id) => self.ty_lin(*id, visiting),
            Tm::TyConApp(id, args) => {
                if self.is_owner(*id) {
                    return Lin::No;
                }
                args.iter().fold(self.ty_lin(*id, visiting), |r, a| r.or(self.field_lin(a, visiting)))
            }
            Tm::Meta(m) => match self.g.meta(*m) {
                Some(v) => Lin::of(self.val_linear(&v)),
                None => Lin::No,
            },
            // A function used exactly once (§8.4).
            Tm::Pi(.., Arrow::Once) => Lin::Yes,
            // A type variable: a generic container (#545), decided by its argument.
            Tm::Var(_) | Tm::Pi(..) | Tm::Univ(_) | Tm::Lit(_) | Tm::Error => Lin::No,
            // A type constructor that is a variable, applied (`f File`): it
            // depends on which it is.
            Tm::App(..) if matches!(t.head(), Tm::Var(_)) => Lin::Depends,
            // A proposition (a refinement field) or a value: never a resource.
            _ if !self.computes_type(t) => Lin::No,
            // Computed: an alias, an application, a match.
            _ => {
                let mut fv = std::collections::BTreeSet::new();
                crate::core::free_vars(t, 0, &mut fv);
                if fv.is_empty() {
                    self.val_lin(&eval(&self.g, &crate::core::Env::new(), t), visiting)
                } else {
                    Lin::Depends
                }
            }
        }
    }

    /// A computed field type's value (an alias unfolded), with the types
    /// being visited kept, so a type holding itself through an alias
    /// (`kids~Forest`, `type Forest = x~List Tree`) is seen once.
    fn val_lin(&self, v: &Val, visiting: &mut Vec<TyId>) -> Lin {
        match self.force(v) {
            Val::TyCon(id, args) => {
                if self.is_owner(id) {
                    return Lin::No;
                }
                args.iter().fold(self.ty_lin(id, visiting), |r, a| r.or(self.val_lin(a, visiting)))
            }
            other => Lin::of(self.val_linear(&other)),
        }
    }

    fn tm_linear(&self, t: &Tm, visiting: &mut Vec<TyId>) -> bool {
        if let Some((id, args)) = tycon_app(t) {
            if self.is_owner(id) {
                return false;
            }
            return match self.ty_lin(id, visiting) {
                Lin::Yes => true,
                Lin::No => args.iter().any(|a| self.tm_linear(a, visiting)),
                // Decided by the arguments: evaluate them if they are known.
                Lin::Depends => self.closed_linear(t),
            };
        }
        match t {
            Tm::TyCon(id) => self.ty_lin(*id, visiting) != Lin::No,
            Tm::TyConApp(id, args) => {
                if self.is_owner(*id) {
                    return false;
                }
                match self.ty_lin(*id, visiting) {
                    Lin::Yes => true,
                    Lin::No => args.iter().enumerate().any(|(k, a)| self.type_param(*id, k) && self.tm_linear(a, visiting)),
                    // Decided by the arguments: evaluate them if they are known.
                    Lin::Depends => self.closed_linear(t),
                }
            }
            Tm::Meta(m) => match self.g.meta(*m) {
                Some(v) => self.val_linear(&v),
                None => false,
            },
            Tm::Pi(.., arrow) => arrow.once(),
            Tm::Var(_) | Tm::Univ(_) | Tm::Lit(_) | Tm::Error => false,
            _ if !self.computes_type(t) => false,
            _ => self.closed_linear(t),
        }
    }

    /// A computed type: decided by evaluating it, its variables left
    /// unknown. One that can't be computed may be a resource (#611); one
    /// computed by a `match` on an unknown is one if an arm may be
    /// (`pipe_end s` may be a `File`; `values s Int` is never one, #672 e).
    fn closed_linear(&self, t: &Tm) -> bool {
        let mut fv = std::collections::BTreeSet::new();
        crate::core::free_vars(t, 0, &mut fv);
        let n = fv.iter().next_back().map_or(0, |m| m + 1);
        // Unknowns far above any context, as for fields (`field_lin`).
        let env: Vec<Val> = (0..n).map(|k| Val::var(usize::MAX / 4 + k)).collect();
        self.val_linear(&eval(&self.g, &crate::core::Env::from(env), t))
    }

    /// Is a value of this type linear (#533)? However deep the type: a
    /// worklist. A type holding itself at the same arguments is seen once;
    /// one whose field's type is computed (`Lin::Depends`) and that holds
    /// itself at other arguments holds types without end, which `LinFix`
    /// decides.
    pub fn val_linear(&self, v: &Val) -> bool {
        self.lin_work(v.clone(), None, None)
    }

    /// `val_linear`, inside `path`. With `fix`, one step of `LinFix`: `true`
    /// is final, `false` is "not that is known yet".
    fn lin_work(&self, v: Val, path: Option<Rc<LinPath>>, mut fix: Option<&mut LinFix>) -> bool {
        // Types are compared quoted at a level above every variable in
        // them, the fresh ones included.
        const KEY: usize = LinFix::KEY;
        let fresh = std::cell::Cell::new(usize::MAX / 2);
        let fresh = || {
            let l = fresh.get();
            fresh.set(l + 1);
            Val::var(l)
        };
        let mut seen: Vec<(TyId, Vec<Tm>)> = Vec::new();
        let mut work: Vec<(Val, Option<Rc<LinPath>>)> = vec![(v, path)];
        while let Some((v, path)) = work.pop() {
            // A class's type at an instance of this module, whose dictionary
            // may not be defined yet: as the instance gives it (§9.8).
            if let Some(t) = crate::core::class_type_at(&self.g, &v) {
                work.push((t, path));
                continue;
            }
            match self.force(&v) {
                Val::TyCon(id, args) => {
                    if self.is_owner(id) {
                        continue;
                    }
                    match self.ty_lin(id, &mut Vec::new()) {
                        Lin::Yes => return true,
                        Lin::No => work.extend(args.iter().enumerate().filter(|(k, _)| self.type_param(id, *k)).map(|(_, a)| (a.clone(), path.clone()))),
                        Lin::Depends => {
                            if let Some(fix) = fix.as_deref_mut() {
                                if self.lin_step(id, &args, &path, fix) {
                                    return true;
                                }
                                continue;
                            }
                            let key: Vec<Tm> = args.iter().map(|a| quote(&self.g, KEY, a)).collect();
                            if seen.iter().any(|(i, k)| *i == id && k.len() == key.len() && k.iter().zip(&key).all(|(a, b)| tm_eq(a, b))) {
                                continue;
                            }
                            if LinPath::has(&path, LinStep::Ty(id)) {
                                if self.lin_fix(id, &args) {
                                    return true;
                                }
                                continue;
                            }
                            seen.push((id, key));
                            let inner = Some(Rc::new(LinPath { step: LinStep::Ty(id), up: path }));
                            work.extend(self.fields_at(id, &args, &fresh).into_iter().map(|t| (t, inner.clone())));
                        }
                    }
                }
                // A function used exactly once (§8.4).
                Val::Pi(.., Arrow::Once) => return true,
                // The type an `own` field hides, read from its value.
                v @ Val::Neutral(..) if self.reads_own_type(&v) => return true,
                // A type constructor given to one that is a variable (`t f`):
                // one where it makes a resource of what is none.
                Val::Lam(_, _, _, c) => work.push((crate::core::apply_closure(&self.g, &c, Val::var(LinFix::NONE)), path)),
                // A type variable of an `own` parameter, in its function's
                // body, or a type computed from one (`f a`, a class's type
                // at `a`): it may be a resource (§8.4).
                Val::Neutral(Head::Var(l), sp) if !sp.iter().any(|e| matches!(e, Elim::Case(..))) => {
                    let read = l == LinFix::UNKNOWN && sp.iter().any(|e| matches!(e, Elim::Field(..)));
                    if l == LinFix::ONE || read || self.own_tyvars.contains(&l) {
                        return true;
                    }
                    // `f File`: as a type is by its arguments.
                    work.extend(sp.iter().filter_map(|e| match e {
                        Elim::App(a, ..) => Some((a.clone(), path.clone())),
                        _ => None,
                    }));
                }
                // A type variable is generic (#545); a stuck computation of a type may be a resource.
                Val::Neutral(Head::Def(d), _) => {
                    if self.def_gives_type(d) {
                        return true;
                    }
                }
                // A `match` stuck on an unknown: a resource if an arm may be
                // one (#672 e), given what the `match` is applied to.
                Val::Neutral(_, sp) if sp.iter().any(|e| matches!(e, Elim::Case(..))) => {
                    let at = sp.iter().rposition(|e| matches!(e, Elim::Case(..))).unwrap_or(0);
                    let then = &sp[at + 1..];
                    if let Elim::Case(c, env) = &sp[at] {
                        // A recursive type function meets its own `match`
                        // again: what it gives there is the same type, a
                        // resource only if a base arm is (`futures ts`
                        // recurses through `futures rest`).
                        let key = &**c as *const CaseTm as usize;
                        if LinPath::has(&path, LinStep::Case(key)) {
                            // What is known of it so far.
                            if fix.as_deref().is_some_and(|f| f.rows.iter().any(|r| r.linear && r.step == LinStep::Case(key))) {
                                return true;
                            }
                            // Which it may be given at another argument.
                            work.extend(then.iter().filter_map(|e| if let Elim::App(a, _) = e { Some((a.clone(), path.clone())) } else { None }));
                            continue;
                        }
                        let inner = Some(Rc::new(LinPath { step: LinStep::Case(key), up: path }));
                        let mut arms = Vec::new();
                        let mut arm = |n: usize, body: &Tm| {
                            let mut e = env.clone();
                            e.extend((0..n).map(|_| fresh()));
                            arms.push(then.iter().fold(eval(&self.g, &e, body), |v, e| crate::core::elim(&self.g, v, e.clone())));
                        };
                        for (_, n, b) in c.branches.iter() {
                            arm(*n, b);
                        }
                        for (_, b) in c.lits.iter() {
                            arm(0, b);
                        }
                        if let Some(b) = c.default.as_ref() {
                            arm(0, b);
                        }
                        let Some(fix) = fix.as_deref_mut() else {
                            work.extend(arms.into_iter().map(|t| (t, inner.clone())));
                            continue;
                        };
                        if arms.into_iter().any(|t| self.lin_work(t, inner.clone(), Some(fix))) {
                            fix.learn(LinStep::Case(key), Vec::new());
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// The types of `id`'s fields that may be resources, at these arguments.
    fn fields_at(&self, id: TyId, args: &[Val], fresh: &dyn Fn() -> Val) -> Vec<Val> {
        let mut out = Vec::new();
        for c in &self.g.tys[id.0 as usize].ctors {
            let mut env: Vec<Val> = args.to_vec();
            for f in self.g.cons[c.0 as usize].fields.iter() {
                if f.1 != Mult::Zero && self.field_lin(&f.3, &mut Vec::new()) != Lin::No {
                    out.push(eval(&self.g, &crate::core::Env::from(env.clone()), &f.3));
                }
                // Earlier fields are unknown here: fresh variables far above any context.
                env.push(fresh());
            }
        }
        out
    }

    /// Is `id` at `args` linear, a type that holds itself at ever larger
    /// arguments? See `LinFix`.
    fn lin_fix(&self, id: TyId, args: &[Val]) -> bool {
        let mut fix = LinFix { rows: Vec::new(), round: 0, changed: false };
        loop {
            fix.round += 1;
            fix.changed = false;
            if self.lin_step(id, args, &None, &mut fix) {
                return true;
            }
            if !fix.changed {
                return false;
            }
        }
    }

    /// One round of `lin_fix` at `id args`.
    fn lin_step(&self, id: TyId, args: &[Val], path: &Option<Rc<LinPath>>, fix: &mut LinFix) -> bool {
        let mut args: Vec<Val> = args.iter().enumerate().map(|(k, a)| self.lin_arg(id, k, a, path, fix)).collect();
        let mut key: Vec<Tm> = args.iter().map(|a| quote(&self.g, LinFix::KEY, a)).collect();
        // Inside itself at another value (`Count (n + 1)` in `Count n`).
        let mut up = path.as_deref();
        while let Some(p) = up {
            if let LinStep::Row(r) = p.step {
                if fix.rows[r].step == LinStep::Ty(id) {
                    for (k, a) in fix.rows[r].args.iter().enumerate() {
                        if self.lin_inputs(id, k).is_none() && !tm_eq(a, &key[k]) {
                            args[k] = Val::var(self.unknown_arg(id, k, &key));
                            key[k] = quote(&self.g, LinFix::KEY, &args[k]);
                        }
                    }
                }
            }
            up = p.up.as_deref();
        }
        let row = match fix.row(LinStep::Ty(id), &key) {
            Some(i) if fix.rows[i].linear || fix.rows[i].round == fix.round => return fix.rows[i].linear,
            Some(i) => i,
            None => {
                fix.rows.push(LinRow { step: LinStep::Ty(id), args: key.clone(), linear: false, round: 0 });
                fix.rows.len() - 1
            }
        };
        fix.rows[row].round = fix.round;
        let inner = Some(Rc::new(LinPath { step: LinStep::Row(row), up: path.clone() }));
        // An earlier field is unknown, and one variable stands for every
        // unknown: evaluation never takes two of them to be equal. A type
        // among them is no resource (`x~a` hides one only if it is `own`,
        // `ty_lin`).
        let fields = self.fields_at(id, &args, &|| Val::var(LinFix::NONE));
        let linear = fields.into_iter().any(|t| self.lin_work(t, inner.clone(), Some(fix)));
        if linear {
            fix.learn(LinStep::Ty(id), key);
        }
        linear
    }

    /// What an unknown argument for parameter `k` of `id` is taken as, given
    /// the others: a dictionary, as the types it is for.
    fn unknown_arg(&self, id: TyId, k: usize, args: &[Tm]) -> usize {
        let ty = &self.g.tys[id.0 as usize].params[k].1;
        if !matches!(ty.head(), Tm::TyCon(c) | Tm::TyConApp(c, _) if self.class_defs.contains_key(c)) {
            return LinFix::UNKNOWN;
        }
        let one = LinFix::KEY - 1 - LinFix::ONE;
        if (0..k).any(|j| decls::occurs_var(ty, k - 1 - j) && decls::occurs_var(&args[j], one)) { LinFix::ONE } else { LinFix::NONE }
    }

    /// The argument `a` for parameter `k` of `id`, as `LinFix` sees it.
    fn lin_arg(&self, id: TyId, k: usize, a: &Val, path: &Option<Rc<LinPath>>, fix: &mut LinFix) -> Val {
        let Some(inputs) = self.lin_inputs(id, k) else { return a.clone() };
        // `a` applied, its input `one` a resource, or making one.
        let mut at = |one: Option<usize>| {
            let v = inputs.iter().enumerate().fold(a.clone(), |v, (i, (icit, _))| {
                let x = if Some(i) == one { LinFix::ONE } else { LinFix::NONE };
                crate::core::app(&self.g, v, Val::var(x), *icit)
            });
            self.lin_work(v, path.clone(), Some(fix))
        };
        let n = inputs.len();
        let (head, uses) = if at(None) {
            (LinFix::ONE, Vec::new())
        } else {
            (LinFix::NONE, (0..n).filter(|i| inputs[*i].1 && at(Some(*i))).collect())
        };
        let body = uses.into_iter().fold(Tm::Var(n), |t, i| Tm::App(Rc::new(t), Rc::new(Tm::Var(n - 1 - i)), Icit::Expl, Mult::Zero, Default::default()));
        let t = inputs.iter().rev().fold(body, |t, (icit, _)| Tm::Lam("_".into(), Mult::Zero, *icit, Rc::new(t)));
        eval(&self.g, &crate::core::Env::from(vec![Val::var(head)]), &t)
    }

    /// The inputs of parameter `k` of `id`, if it is a type (none) or a type
    /// constructor (`f~Type -> Type`), and whether each is a type or a
    /// constructor. None for a value.
    fn lin_inputs(&self, id: TyId, k: usize) -> Option<Vec<(Icit, bool)>> {
        let mut t = &self.g.tys[id.0 as usize].params.get(k)?.1;
        let mut inputs = Vec::new();
        while let Tm::Pi(_, _, icit, dom, b, _) = t {
            inputs.push((*icit, crate::core::is_type_former(dom)));
            t = b;
        }
        matches!(t, Tm::Univ(_)).then_some(inputs)
    }

    /// Is parameter `k` of this type a type (`a~Type`, `f~Type -> Type`),
    /// rather than a value (`src~Bytes`)? Only a type argument can make a
    /// value a resource.
    fn type_param(&self, id: TyId, k: usize) -> bool {
        let mut t = match self.g.tys[id.0 as usize].params.get(k) {
            Some((_, t)) => t,
            None => return true,
        };
        while let Tm::Pi(_, _, _, _, b, _) = t {
            t = b;
        }
        matches!(t, Tm::Univ(_))
    }

    /// `type_linear` of a type just elaborated, which may read a class's
    /// type from a dictionary not found yet (`x~Seq.Elem Files`): found now,
    /// where the types known so far choose it.
    pub fn new_type_linear(&mut self, t: &Tm) -> bool {
        if !self.inst_reqs.is_empty() {
            let mut unknown = HashSet::new();
            crate::core::metas_in(t, &mut unknown);
            if unknown.iter().any(|m| self.g.meta(*m).is_none()) {
                self.solve_instances(false);
                self.retry_waiting(false);
            }
        }
        self.type_linear(t)
    }

    /// Might an arm of this stuck `match` be a resource type?
    pub fn type_linear(&self, t: &Tm) -> bool {
        self.tm_linear(t, &mut Vec::new())
    }

    /// Could this term (in a type position) compute a type, rather than a
    /// proposition or a value? Only an application of a definition whose
    /// result is a type, or something we can't see into (a field, a match).
    fn computes_type(&self, t: &Tm) -> bool {
        let h = t.head();
        match h {
            Tm::Def(d) => self.def_gives_type(*d),
            Tm::Field(..) | Tm::Case(..) | Tm::Let(..) => true,
            _ => false,
        }
    }

    /// Is `d`'s result (after all its parameters) a universe?
    fn def_gives_type(&self, d: DefId) -> bool {
        let mut t = &self.g.defs[d.0 as usize].ty;
        while let Tm::Pi(_, _, _, _, b, _) = t {
            t = b;
        }
        matches!(t, Tm::Univ(_))
    }

    /// A local that `t`, a closure under `depth` binders of its own, holds
    /// and that must be used exactly once (a resource, an `own` value, a
    /// closure that holds one): then the closure is a resource, called
    /// exactly once (§8.4).
    pub fn holds_once(&self, cx: &Cx, t: &Tm, depth: usize) -> Option<Text> {
        self.held_once(cx, t, depth).first().map(|l| crate::core::marked_local(cx, *l, &cx.locals[*l].name))
    }

    /// Every local (its level) that `t`, under `depth` binders of its own,
    /// holds and that must be used exactly once, in order.
    pub fn held_once(&self, cx: &Cx, t: &Tm, depth: usize) -> Vec<usize> {
        // What the value uses at run time: an erased argument (a type)
        // holds nothing, and neither does an unknown not solved yet (an
        // instance to find, a value to infer): its arguments are the locals
        // it may depend on, not what it uses (`pure ()` in a closure, its
        // `Monad` not known yet, holds nothing of the block it is in). A
        // solved one is what it was solved with.
        fn runtime(t: &Tm) -> Tm {
            match t {
                _ if matches!(t.head(), Tm::Meta(_)) => Tm::Error,
                Tm::App(f, _, i, Mult::Zero, p) => Tm::App(Rc::new(runtime(f)), Rc::new(Tm::Error), *i, Mult::Zero, *p),
                _ => t.map_sub(|x, _| runtime(x)),
            }
        }
        let t = crate::core::zonk_metas(&self.g, cx.lvl() + depth, t);
        let mut fv = std::collections::BTreeSet::new();
        crate::core::free_vars(&runtime(&t), depth, &mut fv);
        fv.into_iter()
            .filter_map(|i| cx.lvl().checked_sub(1 + i))
            .filter(|l| cx.locals[*l].mult == Mult::One)
            .collect()
    }

    /// A type written with free variables, evaluated with each unknown.
    pub fn eval_open(&self, t: &Tm) -> Val {
        let mut fv = std::collections::BTreeSet::new();
        crate::core::free_vars(t, 0, &mut fv);
        let n = fv.iter().next_back().map_or(0, |m| m + 1);
        let env: Vec<Val> = (0..n).map(|k| Val::var(usize::MAX / 4 + k)).collect();
        eval(&self.g, &crate::core::Env::from(env), t)
    }

    /// Could a value of this type hold a value that must be used exactly
    /// once? A resource could, and so could a type whose parts are decided
    /// by type variables or types not computed yet: a generic call's result
    /// may hold its argument.
    pub fn may_hold_linear(&self, v: &Val) -> bool {
        if self.val_linear(v) {
            return true;
        }
        let mut work = vec![v.clone()];
        while let Some(v) = work.pop() {
            match self.force(&v) {
                Val::TyCon(id, args) => {
                    if !self.is_owner(id) {
                        work.extend(args.iter().enumerate().filter(|(k, _)| self.type_param(id, *k)).map(|(_, a)| a.clone()));
                    }
                }
                Val::Neutral(Head::Var(_) | Head::Meta(_), _) => return true,
                Val::Neutral(Head::Def(d), _) if self.def_gives_type(d) => return true,
                Val::Neutral(_, sp) if sp.iter().any(|e| matches!(e, Elim::Case(..))) => return true,
                _ => {}
            }
        }
        false
    }

    /// The types of a constructor's fields, given the arguments of its type
    /// (unknown where `args` is `None`): earlier fields are unknown.
    pub fn con_field_types(&self, cid: ConId, args: Option<&[Val]>) -> Vec<(Mult, Val)> {
        let ci = &self.g.cons[cid.0 as usize];
        let np = self.g.arity_ty(ci.ty);
        let mut env: Vec<Val> = match args {
            Some(a) => a.to_vec(),
            None => (0..np).map(|k| Val::var(usize::MAX / 4 + k)).collect(),
        };
        let mut out = Vec::new();
        for (k, f) in ci.fields.iter().enumerate() {
            out.push((f.1, eval(&self.g, &crate::core::Env::from(env.clone()), &f.3)));
            env.push(Val::var(usize::MAX / 2 + k));
        }
        out
    }

    /// A binder's name, recorded with where it is bound (#672 d).
    pub fn binder_name(&mut self, name: &str, span: Span) -> Name {
        let n: Name = Rc::from(name);
        self.binder_spans.insert(Rc::as_ptr(&n) as *const u8 as usize, (n.clone(), span));
        n
    }

    /// `own` on this lambda parameter is moot: its type, now known, holds
    /// no resource (#672 b).
    pub fn lam_own_moot(&self, name: &Name) -> bool {
        self.lam_domains
            .get(&(Rc::as_ptr(name) as *const u8 as usize))
            .is_some_and(|(ty, lvl)| self.never_linear(&quote(&self.g, *lvl, ty)))
    }

    /// The resource type of this lambda parameter, once known (`File`).
    pub fn lam_resource(&self, name: &Name) -> Option<Text> {
        let (ty, lvl) = self.lam_domains.get(&(Rc::as_ptr(name) as *const u8 as usize))?;
        let t = quote(&self.g, *lvl, ty);
        let mut fv = std::collections::BTreeSet::new();
        crate::core::free_vars(&t, 0, &mut fv);
        (fv.is_empty() && !has_meta(&t) && self.type_linear(&t)).then(|| self.show_resource(&Cx::default(), ty))
    }

    pub fn binder_span(&self, name: &Name) -> Option<Span> {
        self.binder_spans.get(&(Rc::as_ptr(name) as *const u8 as usize)).map(|(_, s)| *s)
    }

    /// The multiplicity for a variable the program names: linear types make it `own` (#533).
    pub fn named_mult(&mut self, cx: &Cx, name: &str, ty: &Val, span: Span, declared: Mult) -> Mult {
        if let Some(f) = self.cur_fn {
            self.local_spans.insert((f, name.to_string()), span);
        }
        // A type parameter that a constructor's type equation decides
        // (`Efile f`, an `E (Option File)` by `t == Option a`): decided now.
        if declared == Mult::Many && !self.wanted.is_empty() && has_meta(&quote(&self.g, cx.lvl(), ty)) {
            self.solve_wanted(false);
        }
        if declared != Mult::Many || name == "_" || name.starts_with('$') || !self.val_linear(ty) {
            return declared;
        }
        if let Some(f) = self.cur_fn {
            let shown = self.show_resource(cx, ty);
            self.resource_vars.insert((f, name.to_string()), (span, shown));
            self.resources_to_show.push((f, name.to_string(), span, cx.clone(), ty.clone()));
            let tyvars = std::mem::take(&mut self.own_tyvars);
            let read = self.reads_own_type(&self.force(ty));
            if read || !self.val_linear(ty) {
                // Those a `match` bound, a constructor's fields.
                self.own_tyvars = tyvars.iter().copied().filter(|l| cx.locals[*l].part_of.is_some()).collect();
                let field = read || self.val_linear(ty);
                self.own_generic.insert((f, name.to_string()), field);
            }
            self.own_tyvars = tyvars;
        }
        Mult::One
    }

    /// `named_mult` for a name bound to the value of `from` (a term at the
    /// current level): a part of a parameter declared without `own` holds
    /// no resource through the type variables of `own` parameters, since
    /// its callers give it none (§8.4). Only a type that is a resource
    /// itself (`File`) makes it `own`.
    pub fn named_mult_from(&mut self, cx: &Cx, name: &str, ty: &Val, span: Span, declared: Mult, from: &Tm) -> Mult {
        if !part_of_plain_param(cx, from, cx.lvl()) {
            return self.named_mult(cx, name, ty, span, declared);
        }
        let tyvars = std::mem::take(&mut self.own_tyvars);
        let mult = self.named_mult(cx, name, ty, span, declared);
        self.own_tyvars = tyvars;
        mult
    }

    /// A resource's type for a message: a computed type (`pipe_end Pipe`) is
    /// shown as what it computes to (`File`); an alias keeps its name.
    pub fn show_resource(&self, cx: &Cx, ty: &Val) -> Text {
        let r = self.reduce_type_to(ty, true);
        if self.is_alias(&r) {
            return self.show_val(cx, &r);
        }
        match force_meta(&self.g, ty.clone()) {
            Val::Neutral(Head::Def(_), _) | Val::Neutral(Head::Prim(..), _) => {
                let f = self.force(ty);
                if matches!(f, Val::TyCon(..)) {
                    return self.show_val(cx, &f);
                }
                self.show_val(cx, ty)
            }
            _ => self.show_val(cx, ty),
        }
    }

    /// `own` written on a parameter, a result or a field of type `ty`. On a
    /// function type it makes a function used exactly once (`f~own (Unit ->
    /// a)` has the type `own (Unit -> a)`, §8.4); elsewhere `check_own`.
    pub fn own_type(&mut self, cx: &Cx, ty: Tm, span: Span) -> Tm {
        self.own_type_at(cx, ty, span, None)
    }

    /// `own_type`, where `own` on a type that is neither a function nor an
    /// action does nothing, even on a generic one (a result, a lemma's
    /// parameter: `place`): E0410 at the keyword `kw` where `check_own` has
    /// nothing to say.
    pub fn own_type_at(&mut self, cx: &Cx, ty: Tm, span: Span, place: Option<(Span, &'static str)>) -> Tm {
        if let Some(a) = self.action_type(cx, &ty) {
            return a;
        }
        match self.fn_type(cx, &ty) {
            Some(f) => f,
            None => {
                if !self.check_own(cx, &ty, span) {
                    if let Some((kw, place)) = place {
                        let tyv = self.eval(cx, &ty);
                        let shown = self.show_val(cx, &tyv);
                        let why = text!("`own` makes a function or an action one to use exactly once; `{shown}` is neither");
                        self.no_effect(ast::Mult::Own, kw, place, why, None);
                    }
                }
                ty
            }
        }
    }

    /// E0410: `ghost` or `own` written where it does nothing (`place`, such
    /// as "a type's parameter"; `why`, the reason, as the label).
    pub fn no_effect(&mut self, mult: ast::Mult, kw: Span, place: &'static str, why: Text, help: Option<Text>) {
        let word = match mult {
            ast::Mult::Ghost => text!("ghost"),
            ast::Mult::Own => text!("own"),
            ast::Mult::Many => return,
        };
        if kw.start >= SYNTHETIC || kw.start == kw.end {
            return;
        }
        self.err(
            Diagnostic::error("E0410", text!("`{word}` does nothing on {}", wording(place)), kw)
                .with_label(why)
                .with_help(help.unwrap_or_else(|| text!("remove `{word}`"))),
        );
    }

    /// Whether `ty` is an action, `Io a` or `own (Io a)`.
    pub fn is_action(&self, ty: &Val) -> bool {
        matches!(self.force(ty), Val::TyCon(t, _) if Some(t) == self.g.well_known.io || Some(t) == self.g.well_known.io_once)
    }

    /// `ty`, an action (`Io a`), run exactly once: `own (Io a)`; `None` if
    /// it isn't an action.
    pub fn action_type(&self, cx: &Cx, ty: &Tm) -> Option<Tm> {
        let once = self.g.well_known.io_once?;
        match self.force(&self.eval(cx, ty)) {
            Val::TyCon(t, args) if Some(t) == self.g.well_known.io || t == once => {
                Some(Tm::TyConApp(once, args.iter().map(|a| quote(&self.g, cx.lvl(), a)).collect()))
            }
            _ => None,
        }
    }

    /// `ty`, a function type (written, or named by an alias), used exactly
    /// once; `None` if it isn't a function type.
    pub fn fn_type(&self, cx: &Cx, ty: &Tm) -> Option<Tm> {
        match ty {
            Tm::Pi(_, _, Icit::Expl, ..) => Some(once_fn(ty)),
            Tm::Pi(..) => None,
            _ => match self.force(&self.eval(cx, ty)) {
                v @ Val::Pi(_, _, Icit::Expl, ..) => Some(once_fn(&quote(&self.g, cx.lvl(), &v))),
                _ => None,
            },
        }
    }

    /// #545: `own` belongs on generic parameters and functions. On a linear
    /// type it is implied (W010); on a type without type variables that isn't
    /// a function it means nothing useful (E0358).
    /// Whether it had something to say, or nothing should be said there.
    pub fn check_own(&mut self, cx: &Cx, ty: &Tm, span: Span) -> bool {
        // A class function's `own`, at an instance's type: not written there.
        if span.start >= SYNTHETIC || self.inst_heads.contains(&(self.cur.clone(), span.start)) {
            return true;
        }
        // The class's signature at an instance's type: its `own` is the
        // class's, whatever the instance's type holds.
        if self.instance_sig.is_some() && self.class_types_at_inst.contains(&(self.cur.clone(), span.start)) {
            return true;
        }
        if self.new_type_linear(ty) {
            let tyv = self.eval(cx, ty);
            let shown = self.show_val(cx, &tyv);
            // A type still to be computed (`futures s a`) may be one.
            let mut fv = std::collections::BTreeSet::new();
            crate::core::free_vars(ty, 0, &mut fv);
            let holds = if fv.is_empty() || !self.computes_type(ty) { text!("holds") } else { text!("may hold") };
            self.err(
                Diagnostic::warning("W010", text!("`own` is implied: `{shown}` {holds} a resource"), span)
                    .with_label(text!("this `own` can go"))
                    .with_help(text!("remove `own`; a resource is used exactly once anyway")),
            );
            true
        } else if !matches!(ty, Tm::Pi(..)) && !self.mentions_type_var(cx, ty, 0) {
            let tyv = self.eval(cx, ty);
            let shown = self.show_val(cx, &tyv);
            self.err(
                Diagnostic::error("E0358", text!("`own` on `{shown}`, which holds no resource"), span)
                    .with_label(text!("`own` has no use here"))
                    .with_help(text!("`own` is for generic parameters that may receive a resource, as in `{}`; remove it", self.prelude_example("v~own a", true))),
            );
            true
        } else {
            false
        }
    }

    /// Does some constructor of this type have a field that is a type?
    pub(crate) fn holds_types(&self, id: TyId) -> bool {
        // A class's dictionary holds its types (#133), but is passed and
        // found as a dictionary.
        !self.class_defs.contains_key(&id)
            && self.g.cons.iter().filter(|c| c.ty == id).any(|c| c.fields.iter().any(|f| matches!(f.3, Tm::Univ(_))))
    }

    fn mentions_type_var(&self, cx: &Cx, t: &Tm, under: usize) -> bool {
        match t {
            Tm::Var(i) if *i >= under => {
                let lvl = cx.lvl() + under - 1 - i;
                lvl < cx.locals.len() && {
                    // A type constructor (`m~Type -> Type`, a class's
                    // parameter) is as generic as a type variable: `m Int`
                    // may hold a resource.
                    let mut ty = self.force(&cx.locals[lvl].ty);
                    let mut at = cx.lvl();
                    while let Val::Pi(_, _, _, _, c, _) = ty {
                        ty = self.force(&apply_closure(&self.g, &c, Val::var(at)));
                        at += 1;
                    }
                    match ty {
                        Val::Univ(_) => true,
                        // A value holding types (`ts~Types`): a type computed
                        // from it is as generic as a type variable (#662).
                        Val::TyCon(id, _) => self.holds_types(id),
                        _ => false,
                    }
                }
            }
            Tm::App(f, a, ..) => self.mentions_type_var(cx, f, under) || self.mentions_type_var(cx, a, under),
            Tm::TyConApp(_, v) => v.iter().any(|a| self.mentions_type_var(cx, a, under)),
            Tm::Pi(_, _, _, a, b, _) => self.mentions_type_var(cx, a, under) || self.mentions_type_var(cx, b, under + 1),
            Tm::Meta(m) => self.g.meta(*m).is_none(),
            _ => false,
        }
    }

    /// A function used exactly once (§8.4) given at `span` where
    /// `expected`, a function type that may be called any number of times,
    /// is: E0401. `held`: what the closure holds, if it is one made here.
    /// `tail`: it is the function's result.
    pub fn once_into_many(&mut self, cx: &Cx, expected: &Val, given: &Val, t: &Tm, span: Span, tail: bool) {
        // A branch is where the `if` or `match` is.
        let mut at = span;
        while let Some(&(_, outer)) = self.once_through.iter().rev().find(|(b, _)| *b == at) {
            at = outer;
        }
        // What holds it, and so has `own` there in turn, may be to blame:
        // reported there (`OnceLift`).
        if !self.no_lift {
            let dest = self.arg_dest.clone().filter(|d| d.span == at);
            let lam = self.lam_body.filter(|_| tail && !self.fn_result);
            let holder = if let Some(lam) = lam {
                // A lambda's result (a curried lambda's inner one shares
                // its span: checked first).
                Some((None, lam, span))
            } else if let Some(d) = &dest {
                // An argument with `own` only under a type parameter of the
                // callee (`Some`'s `x~a`): what decided it is to blame.
                d.head.as_ref().filter(|h| self.param_once(h, d.k, given, cx).is_none()).map(|_| (Some(d.k), at, at))
            } else {
                (self.once_part == Some(at)).then_some((None, at, at))
            };
            if let Some((k, holder, at)) = holder {
                self.once_lifted.push(OnceLift {
                    k,
                    span: holder,
                    given: given.clone(),
                    cx: cx.clone(),
                    lost: (expected.clone(), given.clone(), t.clone(), span, tail),
                    dest,
                    fn_result: self.fn_result,
                    at,
                });
                return;
            }
        }
        let shown = self.show_val(cx, expected);
        // A closure made here: what it holds.
        let held = if matches!(t, Tm::Lam(..)) { self.holds_once(cx, t, 0) } else { None };
        // The type it needs: what was expected, `own` wherever it is.
        let once = {
            let q = self.or_once(cx.lvl(), expected, given);
            let v = self.eval(cx, &q);
            self.show_val(cx, &v)
        };
        // Where it is `own`: itself, a function's result, or a part.
        let (what, whose, runs, label) = match (held, self.force(given)) {
            (Some(x), _) => (
                text!("this closure uses `{}`, so it must be called exactly once", x),
                text!("which"),
                false,
                text!("it must be called exactly once"),
            ),
            (None, Val::TyCon(id, _)) if Some(id) == self.g.well_known.io_once => (
                text!("this is `{}`: an action to run exactly once, as it holds a resource", self.show_val(cx, given)),
                text!("which"),
                true,
                text!("it must be run exactly once"),
            ),
            (None, Val::Pi(_, _, _, _, _, Arrow::Once)) => (
                text!("this is `{}`: a function to call exactly once", self.show_val(cx, given)),
                text!("which"),
                false,
                text!("it must be called exactly once"),
            ),
            (None, Val::Pi(..)) => (
                text!("this is `{}`: what it gives is to be called exactly once", self.show_val(cx, given)),
                text!("whose result"),
                false,
                text!("what it gives must be called exactly once"),
            ),
            (None, _) => (
                text!("this is `{}`, which holds a function to call exactly once", self.show_val(cx, given)),
                text!("whose function"),
                false,
                text!("the function it holds must be called exactly once"),
            ),
        };
        // What the place may do with it: "which it may call any number of
        // times", or, of a field's or a result's value, "which may be called".
        let may = |it: Text| text!("{whose} {it} {} any number of times", if runs { text!("run") } else { text!("call") });
        let may_be = text!("{whose} may be {} any number of times", if runs { text!("run") } else { text!("called") });
        let dest = self.arg_dest.clone().filter(|d| d.span == at);
        let fname = self.cur_fn.and_then(|f| self.fn_meta.get(&f).map(|m| (self.named_def(f), m.result.clone())));
        let (place, help) = match (dest, tail && self.fn_result, fname) {
            (Some(ArgDest { callee, param, head, k, .. }), _, _) => {
                let p = param.unwrap_or_else(|| local_named("f"));
                // The message shows the parameter at this use's type; the
                // help, what to write in the declaration: the parameter as
                // declared (`Unit -> a` of `Later a`), with `own` where it
                // is needed (§8.4).
                let once = head.as_ref().and_then(|h| self.param_once(h, k, given, cx)).unwrap_or(once);
                if matches!(head, Some(Tm::Con(_))) {
                    (
                        text!("`{callee}`'s field `{p}` is `{shown}`, {may_be}"),
                        text!("declare the field `{p}~{once}`; then a `{callee}` holds a resource, used exactly once"),
                    )
                } else {
                    (
                        text!("`{callee}` takes `{shown}`, {}", may(text!("it may"))),
                        text!("if `{callee}` {} it at most once, declare that parameter `{p}~{once}`", if runs { text!("runs") } else { text!("calls") }),
                    )
                }
            }
            (None, true, Some((f, r))) => {
                let r = local_named(r.as_deref().unwrap_or("r"));
                (
                    text!("`{f}` returns `{shown}`, {}", may(text!("its caller may"))),
                    text!("declare the result `{r}~{once}`, so that the caller calls it exactly once"),
                )
            }
            _ => (text!("a `{shown}` is expected here, {may_be}"), text!("give it the type `{once}`")),
        };
        self.err(Diagnostic::error("E0401", text!("{what}, but {place}"), span).with_label(label).with_help(help));
        // What was given is reported here, not again by the usage check.
        if let Some(f) = self.cur_fn {
            let mut fv = std::collections::BTreeSet::new();
            crate::core::free_vars(t, 0, &mut fv);
            for l in fv.into_iter().filter_map(|i| cx.lvl().checked_sub(i + 1)) {
                if cx.locals[l].mult == Mult::One {
                    self.part_reported.insert((f, cx.locals[l].name.to_string()));
                }
            }
        }
    }

    /// The `k`th explicit parameter of `head` (a constructor's field, a
    /// global function's parameter) as declared, with `own` wherever
    /// `given`, the argument's type at `cx`, has it there: shown over the
    /// parameters before it (a type's parameters and earlier fields).
    /// `None` if the parameter as declared has no function type where
    /// `given` is `own`: it is lost under a type parameter (`Some`'s
    /// `x~a`).
    fn param_once(&self, head: &Tm, k: usize, given: &Val, cx: &Cx) -> Option<Text> {
        let sig = self.declared_type(head)?;
        let mut names: Vec<Name> = Vec::new();
        let mut t = &sig;
        let mut n = 0;
        let declared = loop {
            let Tm::Pi(x, _, i, d, b, _) = t else { return None };
            if *i == Icit::Expl {
                if n == k {
                    break d;
                }
                n += 1;
            }
            names.push(x.clone());
            t = b;
        };
        let given = quote(&self.g, cx.lvl(), given);
        let (shown, once) = (show_marked(&self.g, &names, declared), show_marked(&self.g, &names, &self.or_once_tm(declared, &given)));
        (shown != once).then_some(once)
    }

    /// The type of a constructor or a global function, as declared.
    fn declared_type(&self, head: &Tm) -> Option<Tm> {
        match head {
            Tm::Con(c) => Some(self.con_type(*c)),
            Tm::Def(d) => Some(self.g.defs[d.0 as usize].ty.clone()),
            _ => None,
        }
    }

    /// The type of `t`, a call of a constructor or a global function whose
    /// type is `ty`, with `own` wherever an argument of `lifted` has it
    /// under one of the callee's type parameters: the result type at the
    /// type parameters those arguments give (`Option (own (Unit -> Io
    /// Unit))` for `Some k`). `None` if that adds no `own`.
    pub fn lift_call(&self, cx: &Cx, t: &Tm, ty: &Val, lifted: &[OnceLift]) -> Option<Val> {
        let (head, spine) = t.spine();
        let sig = self.declared_type(head)?;
        let sig = eval(&self.g, &Env::new(), &sig);
        // Each parameter that isn't explicit stands for itself (a level
        // no local has) while the arguments' types are matched against
        // their parameters' as declared.
        let base = cx.lvl() + (1 << 32);
        let mut binds: Vec<Option<Val>> = vec![None; spine.len()];
        let mut cur = sig.clone();
        let mut k = 0;
        for (j, a) in spine.iter().enumerate() {
            let Val::Pi(_, _, i, dom, c, _) = self.force(&cur) else { return None };
            let v = if i == Icit::Expl {
                for l in lifted.iter().filter(|l| l.k == Some(k)) {
                    self.bind_params(cx, &dom, &l.given, cx.lvl(), base, &mut binds);
                }
                k += 1;
                self.eval(cx, a)
            } else {
                Val::var(base + j)
            };
            cur = apply_closure(&self.g, &c, v);
        }
        if binds.iter().all(Option::is_none) {
            return None;
        }
        let mut cur = sig;
        for (j, a) in spine.iter().enumerate() {
            let Val::Pi(_, _, _, _, c, _) = self.force(&cur) else { return None };
            let v = binds[j].clone().unwrap_or_else(|| self.eval(cx, a));
            cur = apply_closure(&self.g, &c, v);
        }
        let lifted = self.eval(cx, &self.or_once(cx.lvl(), ty, &cur));
        self.once_lost(cx.lvl(), &lifted, ty).then_some(lifted)
    }

    /// Match `declared`, a parameter's type over the callee's parameters
    /// (levels from `base`), against `given`, the argument's type: each
    /// parameter that `declared` is, somewhere, takes what `given` has
    /// there (into `binds`, by position).
    fn bind_params(&self, cx: &Cx, declared: &Val, given: &Val, lvl: usize, base: usize, binds: &mut [Option<Val>]) {
        match (self.force(declared), self.force(given)) {
            (Val::Neutral(Head::Var(l), sp), g) if sp.is_empty() && l >= base && l - base < binds.len() => {
                // Not what a binder inside the type gives (`a` of `x~a ->
                // a`, matched under it).
                if lvl > cx.lvl() {
                    let mut fv = BTreeSet::new();
                    crate::core::free_vars(&quote(&self.g, lvl, &g), 0, &mut fv);
                    if fv.iter().any(|i| lvl - 1 - i >= cx.lvl()) {
                        return;
                    }
                }
                let j = l - base;
                binds[j] = Some(match binds[j].take() {
                    Some(b) => self.eval(cx, &self.or_once(cx.lvl(), &b, &g)),
                    None => g,
                });
            }
            (Val::Pi(_, _, _, _, c1, _), Val::Pi(_, _, _, _, c2, _)) => {
                let v = Val::var(lvl);
                self.bind_params(cx, &apply_closure(&self.g, &c1, v.clone()), &apply_closure(&self.g, &c2, v), lvl + 1, base, binds);
            }
            (Val::TyCon(a, x1), Val::TyCon(b, x2)) if (a == b || self.g.same_action(a, b)) && x1.len() == x2.len() => {
                for (x, y) in x1.iter().zip(x2.iter()) {
                    self.bind_params(cx, x, y, lvl, base, binds);
                }
            }
            _ => {}
        }
    }

    /// `base` with `own` wherever one of `givens` has it.
    pub fn or_once_all(&self, cx: &Cx, base: &Val, givens: impl IntoIterator<Item = Val>) -> Val {
        givens.into_iter().fold(base.clone(), |acc, g| {
            let q = self.or_once(cx.lvl(), &acc, &g);
            self.eval(cx, &q)
        })
    }

    /// What holds the values of `lifted` (`OnceLift`): its type `given`,
    /// with `own` where they have it, where `expected` is expected. The
    /// loss is reported for it, or, if it has none, for each of them,
    /// where it was found.
    #[allow(clippy::too_many_arguments)]
    pub fn once_holder(&mut self, cx: &Cx, expected: &Val, given: &Val, t: &Tm, span: Span, tail: bool, lifted: Vec<OnceLift>) {
        if self.once_lost(cx.lvl(), given, expected) {
            self.once_into_many(cx, expected, given, t, span, tail);
        } else {
            self.once_unlifted(lifted);
        }
    }

    /// Report each of `lifted` where it was found (`OnceLift`).
    pub fn once_unlifted(&mut self, lifted: Vec<OnceLift>) {
        for l in lifted {
            let saved = (std::mem::replace(&mut self.arg_dest, l.dest), std::mem::replace(&mut self.fn_result, l.fn_result), std::mem::replace(&mut self.no_lift, true));
            let (expected, given, t, span, tail) = l.lost;
            // Where it was found: a branch is still where its `if` is.
            let through = self.once_through.len();
            if span != l.at {
                self.once_through.push((span, l.at));
            }
            self.once_into_many(&l.cx, &expected, &given, &t, span, tail);
            self.once_through.truncate(through);
            (self.arg_dest, self.fn_result, self.no_lift) = saved;
        }
    }

    /// `or_once` on terms: `a`, as written, with `own` wherever `b`, a type
    /// of the same shape, has it.
    fn or_once_tm(&self, a: &Tm, b: &Tm) -> Tm {
        match (a, b) {
            (Tm::Pi(x, m, i, d, c1, o1), Tm::Pi(_, _, _, _, c2, o2)) => Tm::Pi(x.clone(), *m, *i, d.clone(), Rc::new(self.or_once_tm(c1, c2)), o1.or_once(*o2)),
            (Tm::TyConApp(id, x1), Tm::TyConApp(id2, x2)) if (id == id2 || self.g.same_action(*id, *id2)) && x1.len() == x2.len() => {
                let id = if id != id2 { self.g.well_known.io_once.unwrap_or(*id) } else { *id };
                Tm::TyConApp(id, x1.iter().zip(x2.iter()).map(|(x, y)| self.or_once_tm(x, y)).collect())
            }
            // A type constructor applied as written (`Option (Unit -> Int)`).
            (Tm::App(..), Tm::TyConApp(id2, x2)) if a.spine().1.len() == x2.len() => self.or_once_app(a, *id2, x2).unwrap_or_else(|| a.clone()),
            _ => a.clone(),
        }
    }

    /// `or_once_tm` of `a`, a type constructor applied to `x2.len()`
    /// arguments as written, and the type constructor `id2` applied to
    /// `x2`.
    fn or_once_app(&self, a: &Tm, id2: TyId, x2: &[Tm]) -> Option<Tm> {
        let Tm::App(f, x, i, m, pos) = a else { return None };
        let (last, before) = x2.split_last()?;
        let f = match &**f {
            Tm::TyCon(id) if before.is_empty() && (*id == id2 || self.g.same_action(*id, id2)) => {
                Tm::TyCon(if *id != id2 { self.g.well_known.io_once.unwrap_or(*id) } else { *id })
            }
            f if !before.is_empty() => self.or_once_app(f, id2, before)?,
            _ => return None,
        };
        Some(Tm::App(Rc::new(f), Rc::new(self.or_once_tm(x, last)), *i, *m, *pos))
    }

    /// Is `given` a function to call exactly once (`own (a -> b)`, §8.4)
    /// somewhere `expected` has one that may be called any number of
    /// times: itself, a function's result (`a -> own (b -> c)`), or a type
    /// argument (`Option (own (a -> b))`)? A parameter's own type is
    /// compared by its multiplicity, which unification checks.
    pub fn once_lost(&self, lvl: usize, given: &Val, expected: &Val) -> bool {
        let mut work = vec![(given.clone(), expected.clone(), lvl)];
        while let Some((g, e, l)) = work.pop() {
            match (self.force(&g), self.force(&e)) {
                (Val::Pi(_, _, _, _, c1, o1), Val::Pi(_, _, _, _, c2, o2)) => {
                    if o1.once() && !o2.once() {
                        return true;
                    }
                    let v = Val::var(l);
                    let (r1, r2) = (apply_closure(&self.g, &c1, v.clone()), apply_closure(&self.g, &c2, v));
                    // A result that holds a resource where one that may
                    // not is expected: a call holds what the function and
                    // its arguments hold, so the caller's call of either
                    // holds it all the same (§8.4).
                    match (self.force(&r1), self.force(&r2)) {
                        (Val::TyCon(a, x1), Val::TyCon(b, x2)) if Some(a) == self.g.well_known.io_once && Some(b) == self.g.well_known.io => {
                            work.extend(x1.iter().zip(x2.iter()).map(|(x, y)| (x.clone(), y.clone(), l + 1)));
                        }
                        _ => work.push((r1, r2, l + 1)),
                    }
                }
                (Val::TyCon(a, x1), Val::TyCon(b, x2)) if (a == b || self.g.same_action(a, b)) && x1.len() == x2.len() => {
                    // An action to run exactly once where one that may be
                    // run any number of times is expected.
                    if a != b && Some(a) == self.g.well_known.io_once {
                        return true;
                    }
                    work.extend(x1.iter().zip(x2.iter()).map(|(x, y)| (x.clone(), y.clone(), l)));
                }
                _ => {}
            }
        }
        false
    }

    /// Is `given` an action holding a resource (`own (Io a)`) where
    /// `expected` is an action like it but for that, as a function's or a
    /// lambda's result? The action holds what the function is given or
    /// holds, and its caller's call holds that in turn (§8.4).
    pub fn held_by_caller(&self, lvl: usize, given: &Val, expected: &Val) -> bool {
        match (self.force(given), self.force(expected)) {
            (Val::TyCon(a, x1), Val::TyCon(b, x2)) if Some(a) == self.g.well_known.io_once && Some(b) == self.g.well_known.io => {
                x1.iter().zip(x2.iter()).all(|(x, y)| !self.once_lost(lvl, x, y))
            }
            _ => false,
        }
    }

    /// `a`, a function to call exactly once wherever `b` is one (the two
    /// types are the same otherwise), quoted at `lvl`.
    pub fn or_once(&self, lvl: usize, a: &Val, b: &Val) -> Tm {
        // Nothing to add here: `a` as written (`Nat`, not `Int`).
        if !self.once_lost(lvl, b, a) {
            return quote(&self.g, lvl, a);
        }
        match (self.force(a), self.force(b)) {
            (Val::Pi(x, m, i, d, c1, o1), Val::Pi(_, _, _, _, c2, o2)) => {
                let v = Val::var(lvl);
                let cod = self.or_once(lvl + 1, &apply_closure(&self.g, &c1, v.clone()), &apply_closure(&self.g, &c2, v));
                // Its parameter's name is shown only where the result mentions it.
                let mut fv = std::collections::BTreeSet::new();
                crate::core::free_vars(&cod, 0, &mut fv);
                let x = if fv.contains(&0) || m != Mult::Many { x } else { Rc::from("_") };
                Tm::Pi(x, m, i, Rc::new(quote(&self.g, lvl, &d)), Rc::new(cod), o1.or_once(o2))
            }
            (Val::TyCon(id, x1), Val::TyCon(id2, x2)) if (id == id2 || self.g.same_action(id, id2)) && x1.len() == x2.len() => {
                let id = if id != id2 { self.g.well_known.io_once.unwrap_or(id) } else { id };
                Tm::TyConApp(id, x1.iter().zip(x2.iter()).map(|(x, y)| self.or_once(lvl, x, y)).collect())
            }
            _ => quote(&self.g, lvl, a),
        }
    }

    /// Note that a field read or index of `t` was reported (E0406, E0407).
    pub fn part_reported_at(&mut self, cx: &Cx, t: &Tm) {
        if let (Tm::Var(ix), Some(f)) = (t, self.cur_fn) {
            if let Some(l) = cx.lvl().checked_sub(ix + 1) {
                self.part_reported.insert((f, cx.locals[l].name.to_string()));
            }
        }
    }

    /// E0404: a pattern or `_` that would drop a resource.
    pub fn report_dropped(&mut self, cx: &Cx, ty: &Val, span: Span) {
        let shown = self.show_val(cx, ty);
        self.err(
            Diagnostic::error("E0404", text!("this drops a resource of type `{shown}`"), span)
                .with_label(text!("a resource must be used exactly once"))
                .with_help(if crate::core::plain(&shown).starts_with("Future ") {
                    text!("bind it to a name, then join it: a future of a resource is one too")
                } else if crate::core::plain(&shown).starts_with("own (") {
                    text!("bind it to a name, then call it or pass it on")
                } else {
                    text!("bind it to a name, then close it or pass it on")
                }),
        );
    }

    // ── obligations (§7.1) ──────────────────────────────────────────────────

    /// Record `facts in cx ⊢ goal`, in a specification as in a body
    /// (§7.1): what isn't asked there, the prover would take to hold. A
    /// specification elaborated twice (a lemma's `ensures`) obliges once
    /// (`asked_since`); each of several conditions at one place is its own
    /// obligation.
    pub fn oblige(&mut self, cx: &Cx, span: Span, kind: ObKind, text: Text, goal: Val, only_if_nat: Option<Val>) {
        if self.proved_in_class(span, &kind) {
            return;
        }
        let o = KeptOb { only_if_nat, ..self.obligation(cx, span, kind, text, goal) };
        if self.in_spec == 0 || !self.asked_since(0, &o) {
            self.obligations.push(o);
        }
    }

    /// `oblige`, with notes for its message (where an inherited predicate
    /// comes from, `inherited`).
    pub fn oblige_noted(&mut self, cx: &Cx, span: Span, kind: ObKind, text: Text, goal: Val, from: refine::Inherited) {
        self.oblige_labelled(cx, span, kind, text, goal, from, Vec::new());
    }

    /// `oblige_noted`, with labelled places of the module.
    #[allow(clippy::too_many_arguments)]
    pub fn oblige_labelled(&mut self, cx: &Cx, span: Span, kind: ObKind, text: Text, goal: Val, from: refine::Inherited, labels: Vec<(Span, Text)>) {
        if self.proved_in_class(span, &kind) {
            return;
        }
        let o = self.obligation(cx, span, kind, text, goal);
        if self.in_spec == 0 || !self.asked_since(0, &o) {
            let cur = self.cur.clone();
            let mut labels: Vec<(String, Span, Text)> = labels.into_iter().map(|(at, t)| (cur.clone(), at, t)).collect();
            labels.extend(from.label);
            self.obligations.push(KeptOb { notes: from.notes, labels, ..o });
        }
    }

    /// Whether an obligation at `span` is proved in the class: in a class's
    /// default for its type, at an instance taking it.
    fn proved_in_class(&self, span: Span, kind: &ObKind) -> bool {
        self.taken_defaults.contains(&span) && !matches!(kind, ObKind::ClassType { .. }) && !matches!(self.declaring, Some(Sym::Def(d)) if self.type_default(d, true).is_some())
    }

    /// Whether an obligation made since the first `from` is `n`: of the same
    /// goal, where the same is known. Two at one place may read the same and
    /// differ (a pair of functions whose parameters have different types).
    pub(super) fn asked_since(&self, from: usize, n: &KeptOb) -> bool {
        let same = |lvl: usize, a: &Val, b: &Val| tm_eq(&quote(&self.g, lvl, a), &quote(&self.g, lvl, b));
        let lvl = n.cx.lvl();
        let equations = |a: &[tyeq::Given], b: &[tyeq::Given]| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(lvl, &a.a, &b.a) && same(lvl, &a.b, &b.b));
        self.obligations[from..].iter().any(|o| {
            o.span == n.span
                && o.module == n.module
                && o.kind == n.kind
                && o.text == n.text
                && o.cx.lvl() == lvl
                && o.cx.facts.len() == n.cx.facts.len()
                && o.reps.len() == n.reps.len()
                && same(lvl, &o.goal, &n.goal)
                && equations(&o.givens, &n.givens)
                && o.reps.iter().zip(&n.reps).all(|(a, b)| same(lvl, &a.0, &b.0) && same(lvl, &a.1, &b.1))
                && o.cx.locals.iter().zip(n.cx.locals.iter()).enumerate().all(|(l, (a, b))| {
                    same(l, &a.ty, &b.ty)
                        && match (&a.refined, &b.refined) {
                            (Some(a), Some(b)) => same(lvl, a, b),
                            (a, b) => a.is_none() && b.is_none(),
                        }
                        && same(lvl, &o.cx.env[l], &n.cx.env[l])
                })
                && o.cx.facts.iter().zip(n.cx.facts.iter()).all(|(a, b)| a.lvl == b.lvl && a.by == b.by && same(lvl, &a.v, &b.v))
        })
    }

    /// A constructor's use asks its type's conditions (`con_ty_conds`), but
    /// not where the type is written with them, which asks them there: in
    /// the signature of the function it is in (`r~Ordered lo hi`), or
    /// around it (`the (V 3) (V t)`). Those asked with the same goal, where
    /// no more was known, are left out, once every type is. So is what a
    /// call asks of a parameter it found (`f (V t)`, for `v~V n`), which the
    /// type of the value that gave it was asked.
    pub(super) fn drop_known_conds(&mut self) {
        let of_type = |o: &KeptOb| matches!(o.kind, ObKind::BuiltParams { .. } | ObKind::TypeParams { .. });
        let built = |o: &KeptOb| o.built.is_some() && matches!(o.kind, ObKind::BuiltParams { .. } | ObKind::Pre { .. } | ObKind::Invariant { .. });
        if !self.obligations.iter().any(|o| o.module == self.cur && built(o)) {
            return;
        }
        let asked: Vec<(usize, &KeptOb)> = self
            .obligations
            .iter()
            .enumerate()
            .filter(|(_, o)| o.module == self.cur && (of_type(o) || built(o)))
            .collect();
        // By the declaration it is in: each reports its own.
        let decls = self.decl_spans.get(&self.cur);
        let decl = |o: &KeptOb| {
            let at = self.real_span(&self.cur, o.span).start;
            decls.into_iter().flatten().position(|(d, _)| d.start <= at && at < d.end)
        };
        let mut dropped = HashSet::new();
        for &(i, o) in &asked {
            // One left out isn't what another relies on.
            if built(o) && asked.iter().any(|&(j, a)| i != j && of_type(a) && !dropped.contains(&j) && decl(a) == decl(o) && self.asked_with_less(a, o)) {
                dropped.insert(i);
            }
        }
        let mut k = 0;
        self.obligations.retain(|_| {
            k += 1;
            !dropped.contains(&(k - 1))
        });
    }

    /// Whether `a` asks what `o` does, knowing nothing `o` doesn't: the
    /// locals its goal and facts are about are the same ones.
    fn asked_with_less(&self, a: &KeptOb, o: &KeptOb) -> bool {
        let q = |l: usize, v: &Val| crate::core::zonk_metas(&self.g, l, &quote(&self.g, l, v));
        let (la, lo) = (a.cx.lvl(), o.cx.lvl());
        let mut used = Vec::new();
        let same = |x: &Val, y: &Val, used: &mut Vec<usize>| {
            let (x, y) = (q(la, x), q(lo, y));
            // Each local at its level, in whichever scope.
            let common = la.max(lo);
            let up = |t: &Tm, l: usize| crate::core::rename_free(t, 0, &|i| i + (common - l));
            let eq = tm_eq(&up(&x, la), &up(&y, lo));
            if eq {
                free_levels(&x, la, 0, used);
            }
            eq
        };
        // Computed with what has been solved since (`?n > 0`, `?n` now `-1`).
        let now = |l: usize, v: &Val| eval(&self.g, &self.g.id_env(l), &q(l, v));
        if !same(&now(la, &a.goal), &now(lo, &o.goal), &mut used) || !a.reps.is_empty() || !a.givens.is_empty() {
            return false;
        }
        for f in a.cx.facts.iter().map(|f| &f.v).chain(&a.facts) {
            if !o.cx.facts.iter().map(|g| &g.v).chain(&o.facts).any(|g| same(f, g, &mut used)) {
                return false;
            }
        }
        // What is known of a local is its type and its value.
        let mut seen = HashSet::new();
        while let Some(l) = used.pop() {
            if !seen.insert(l) {
                continue;
            }
            if l >= la || l >= lo {
                return false;
            }
            let (x, y) = (&a.cx.locals[l], &o.cx.locals[l]);
            if x.name != y.name || !same(&x.ty, &y.ty, &mut used) || !same(&a.cx.env[l], &o.cx.env[l], &mut used) {
                return false;
            }
        }
        true
    }

    /// A call in a typing (`r~Box (grow 1 k)`) may rely on every condition
    /// of the declaration, wherever it is written, except one that depends
    /// on it (§7.1). Types are elaborated before conditions, so the
    /// obligations made since `from` get those facts here. `typings`: each
    /// typing's type, and how many locals were in scope where it was
    /// elaborated (`None` for a name that isn't the declaration's); `conds`:
    /// each condition's span, its term over `cx`, and the typing it is a
    /// refinement of, if any (else it is written on its own, and relies on
    /// the conditions before it in `conds`).
    ///
    /// The conditions whose calls need facts form a graph: a typing's calls
    /// rely on every other condition, a written condition's on those before
    /// it. A condition with calls depends on what its calls rely on, so a
    /// typing's calls may not rely on a condition with calls that reaches
    /// the typing back, directly or through other conditions.
    ///
    /// What waits for its class's dictionary, or for a type, has its
    /// obligations made later (`class_call_obligations`,
    /// `alias_dict_obligations`, `retry_refinements`): the contexts kept for
    /// them get the facts, and a region with any counts as one with
    /// obligations.
    pub fn rely_on_conditions(&mut self, from: &Mark, typings: &[(Span, Option<usize>)], conds: &[(Span, Tm, Option<usize>)], cx: &Cx) {
        let [_index, _diags, _deferred, _arith, _calls, from, _probes, _vacuities, _refs, _observed, _wanted, _insts, _dict_insts, _class_call_insts, _elem_conds, pres, calls, dicts, _value_uses, local_calls, _ty_cond, _postponed, _with_errors, late, ..] = from.lens;
        let total = cx.lvl();
        let nt = typings.len();
        let within = |span: Span, at: Span| at.start <= span.start && span.end <= at.end;
        // Regions: the typings, then the written conditions.
        let region = |c: usize| conds[c].2.unwrap_or(nt + c);
        let mut obligations: Vec<Vec<usize>> = vec![Vec::new(); nt + conds.len()];
        for i in from..self.obligations.len() {
            let o = &self.obligations[i];
            if o.module != self.cur {
                continue;
            }
            let at = typings.iter().position(|(ty, _)| within(o.span, *ty)).or_else(|| {
                (0..conds.len()).find(|&c| conds[c].2.is_none() && within(o.span, conds[c].0)).map(|c| nt + c)
            });
            if let Some(r) = at {
                obligations[r].push(i);
            }
        }
        // The conditions each region's calls rely on.
        let uses = |r: usize| -> Vec<usize> {
            if r < nt {
                (0..conds.len()).filter(|&c| region(c) != r).collect()
            } else {
                (0..r - nt).collect()
            }
        };
        // Most dictionaries are known by now: one found otherwise than
        // through a refinement alias asks nothing.
        if !self.inst_reqs.is_empty() {
            self.solve_instances(false);
        }
        let waiting: Vec<Span> = (self.pending_class_pres[pres..].iter().map(|p| p.span))
            .chain(self.alias_dicts[dicts..].iter().map(|a| a.span))
            .chain(self.late_refinements[late..].iter().map(|r| r.span))
            .chain(self.inst_reqs.iter().filter(|r| r.cx.is_some()).map(|r| r.span))
            .collect();
        let asks: Vec<bool> = (0..nt + conds.len())
            .map(|r| {
                let at = if r < nt { typings[r].0 } else { conds[r - nt].0 };
                !obligations[r].is_empty() || waiting.iter().any(|s| within(*s, at))
            })
            .collect();
        let edges: Vec<Vec<usize>> = (0..nt + conds.len())
            .map(|r| {
                if !asks[r] {
                    return Vec::new();
                }
                let mut out: Vec<usize> = uses(r).into_iter().map(region).filter(|&q| asks[q]).collect();
                out.sort_unstable();
                out.dedup();
                out
            })
            .collect();
        let reaches = |from: usize, to: usize| {
            let mut seen = vec![false; edges.len()];
            let mut stack = vec![from];
            while let Some(r) = stack.pop() {
                if r == to {
                    return true;
                }
                if !std::mem::replace(&mut seen[r], true) {
                    stack.extend(edges[r].iter().copied());
                }
            }
            false
        };
        let conds: Vec<(Val, usize, usize)> = conds
            .iter()
            .enumerate()
            .map(|(c, (_, tm, _))| {
                let mut used = Vec::new();
                free_levels(tm, total, 0, &mut used);
                (self.eval(cx, tm), used.iter().max().map_or(0, |l| l + 1), region(c))
            })
            .collect();
        for (t, (at, base)) in typings.iter().enumerate() {
            let Some(base) = *base else { continue };
            let facts: Vec<(Val, usize)> = conds
                .iter()
                .filter(|(_, needs, r)| *r != t && *needs <= base && (!asks[*r] || !reaches(*r, t)))
                .map(|(v, needs, _)| (self.rep_deep(total, v), *needs))
                .collect();
            for &i in &obligations[t] {
                // Over the locals in scope where the typing was elaborated.
                let n = self.obligations[i].cx.lvl();
                self.obligations[i].facts.extend(facts.iter().filter(|(_, needs)| *needs <= n).map(|(v, _)| v.clone()));
            }
            let kept = (self.pending_class_pres[pres..].iter_mut().map(|p| (p.span, &mut p.cx)))
                .chain(self.class_calls[calls..].iter_mut().map(|p| (p.span, &mut p.cx)))
                .chain(self.class_local_calls[local_calls..].iter_mut().map(|(_, p)| (p.span, &mut p.cx)))
                .chain(self.alias_dicts[dicts..].iter_mut().map(|a| (a.span, &mut a.cx)))
                .chain(self.late_refinements[late..].iter_mut().map(|r| (r.span, &mut r.cx)))
                .chain(self.inst_reqs.iter_mut().filter_map(|r| r.cx.as_mut().map(|cx| (r.span, cx))));
            for (_, cx) in kept.filter(|(s, _)| within(*s, *at)) {
                let n = cx.lvl();
                for (v, _) in facts.iter().filter(|(_, needs)| *needs <= n) {
                    cx.assume(v.clone());
                }
            }
        }
    }

    /// `facts in cx ⊢ goal`, kept with its context (`KeptOb`).
    pub fn keep_obligation(&self, cx: &Cx, span: Span, kind: ObKind, text: Text, goal: Val) -> KeptOb {
        KeptOb {
            cx: ObCx::from(cx),
            givens: self.givens.clone(),
            module: self.cur.clone(),
            owner: self.cur_fn,
            span,
            kind,
            text,
            goal,
            by_size: None,
            built: None,
            only_if_nat: None,
            facts: Vec::new(),
            notes: Vec::new(),
            labels: Vec::new(),
            reps: Vec::new(),
            proved: Default::default(),
        }
    }

    /// `facts in cx ⊢ goal`, as the prover sees it (`with_reps`).
    pub fn obligation(&self, cx: &Cx, span: Span, kind: ObKind, text: Text, goal: Val) -> KeptOb {
        self.with_reps(self.keep_obligation(cx, span, kind, text, goal))
    }

    /// `k` with the type equations' representatives (#209), as the prover
    /// sees it: it never sees an equation. Its context is then its own,
    /// unless there are none.
    pub fn with_reps(&self, k: KeptOb) -> KeptOb {
        if k.givens.is_empty() {
            return k;
        }
        let KeptOb { cx, givens, goal, .. } = &k;
        let lvl = cx.lvl();
        let rep = |l: usize, v: &Val| self.rep_deep_in(givens, l, v);
        let mut env = cx.env.clone();
        let mut locals = cx.locals.clone();
        for l in 0..lvl {
            let x = Rc::make_mut(&mut locals[l]);
            x.ty = rep(l, &x.ty);
            x.refined = x.refined.as_ref().map(|r| rep(lvl, r));
            if !x.bound && !x.in_place {
                env[l] = rep(l, &cx.env[l]);
            }
        }
        let facts = cx.facts.iter().map(|f| Fact { v: self.rep_deep_in_as(givens, lvl, &f.v, true), ..f.clone() }).collect();
        let cx = ObCx { env, locals, facts, goal_vars: cx.goal_vars.clone() };
        let goal = rep(lvl, goal);
        KeptOb { reps: self.rep_pairs_in(givens), cx, goal, givens: Vec::new(), ..k }
    }

    /// The obligation `k` kept, as the prover sees it (`with_reps`): its
    /// context's locals and facts, shared with it.
    pub fn kept_obligation(&self, k: &KeptOb) -> Obligation {
        let k = if k.givens.is_empty() { std::borrow::Cow::Borrowed(k) } else { std::borrow::Cow::Owned(self.with_reps(k.clone())) };
        let KeptOb { cx, module, owner, span, kind, text, goal, by_size, built, only_if_nat, facts, notes, labels, reps, .. } = k.as_ref();
        Obligation {
            module: module.clone(),
            span: *span,
            kind: kind.clone(),
            text: text.clone(),
            ctx: ObLocals { env: cx.env.clone(), locals: cx.locals.clone() },
            facts: ObFacts::new(cx.facts.clone(), facts.clone()),
            goal: goal.clone(),
            by_size: by_size.clone(),
            built: built.clone(),
            only_if_nat: only_if_nat.clone(),
            owner: *owner,
            reps: reps.clone(),
            notes: notes.clone(),
            labels: labels.clone(),
            fresh: cx.goal_vars.clone(),
            post_types: Vec::new(),
            free: FreeFacts::default(),
        }
    }

    /// Whether the module being elaborated is the standard library loaded
    /// for the module checked: its warnings aren't reported, nor its uses
    /// recorded. A standard-library file checked by itself is the module
    /// checked, warned about as any other (its privileges, `__builtin`, are
    /// `stdlib_mode`'s).
    pub fn loaded_std(&self) -> bool {
        self.stdlib_mode && self.root.as_deref() != Some(self.cur.as_str())
    }

    /// Whether the module being elaborated is the program's own code, whose
    /// warnings are reported: the module checked, or another of its
    /// package's; not the standard library loaded for it, nor a dependency.
    pub fn own_code(&self) -> bool {
        self.root.as_deref() == Some(self.cur.as_str()) || !self.stdlib_mode && self.package_of(&self.cur) == "."
    }

    /// Whether a branch here is asked about (#633 d): the program's own
    /// code, written by its author; in a specification a `match`'s arms, as
    /// in a body, but not an `if`'s branches.
    fn probing(&self, span: Span, kind: ProbeKind) -> bool {
        (self.in_spec == 0 || matches!(kind, ProbeKind::Arm | ProbeKind::Types)) && !self.loaded_std() && self.completing.is_none() && span.start < SYNTHETIC && span.end > span.start
    }

    /// Ask, in the proofs phase, whether the conditions in `cx`'s facts can
    /// all hold (E0457). `conds`: the text of each fact that is one of the
    /// declaration's conditions, by its index; nothing is asked without one.
    pub fn ask_vacuity(&mut self, cx: &Cx, kind: VacuityKind, name: &str, at: Span, conds: Vec<Option<Text>>, within: Option<Span>) {
        if conds.iter().all(|c| c.is_none()) || self.completing.is_some() {
            return;
        }
        let f = self.false_val();
        let ob = self.obligation(cx, at, ObKind::Have, Text::new(), f);
        // Named as written in the module: a type's name in a type.
        let cur = self.cur.clone();
        let type_pos = !matches!(kind, VacuityKind::Pre { .. } | VacuityKind::Fields);
        let is_local = |w: &str| cx.lookup(w).is_some();
        let name = self.mark_written_by(&cur, name, type_pos, &is_local);
        let conds = conds.into_iter().map(|c| c.map(|t| self.mark_written_by(&cur, &t, false, &is_local))).collect();
        self.vacuities.push(Vacuity { ob, kind, name, at, conds, within });
    }

    /// Ask, in the proofs phase, whether the branch entered here can run.
    pub fn probe(&mut self, cx: &Cx, span: Span, kind: ProbeKind, region: Span, before: usize) {
        if !self.probing(span, kind) || cx.facts.is_empty() || !self.may_contradict(cx, before) {
            return;
        }
        let f = self.false_val();
        // An `if`'s condition, as its warning quotes it.
        let text = if matches!(kind, ProbeKind::Then | ProbeKind::Else) { self.src_marked(cx, span, false) } else { Text::new() };
        let ob = self.obligation(cx, span, ObKind::Have, text, f);
        self.probes.push(Probe { ob, kind, region, before });
    }

    /// Ask, in the proofs phase, whether the type equations assumed here can
    /// hold (`ProbeKind::Types`, `Body`); if not, `says` is the warning.
    pub fn probe_teqs(&mut self, cx: &Cx, span: Span, kind: ProbeKind, region: Span, before: usize, says: Text) {
        if !self.probing(span, kind) {
            return;
        }
        let f = self.false_val();
        let ob = self.obligation(cx, span, ObKind::Have, says, f);
        self.probes.push(Probe { ob, kind, region, before });
    }

    /// Whether the facts a branch adds (after the first `before`) can
    /// contradict anything: they mention a local that earlier facts, a `let`
    /// or a refined type constrain. Facts about locals nothing constrains
    /// are satisfiable, so the branch isn't asked about (most aren't).
    fn may_contradict(&self, cx: &Cx, before: usize) -> bool {
        // A fact may mention a local no longer in scope: quote high enough.
        let lvl = cx.lvl() + 1024;
        let levels = |v: &Val| {
            let mut out = Vec::new();
            free_levels(&quote(&self.g, lvl, v), lvl, 0, &mut out);
            out
        };
        // That a value is its type's only constructor, which has no
        // invariants, holds of every value: it contradicts nothing.
        let always = |v: &Val| match v {
            Val::Neutral(Head::Prim(Prim::Eq, args), sp) if sp.is_empty() && args.len() == 2 => match &args[1] {
                Val::Con(c, _) => {
                    let ty = self.g.cons[c.0 as usize].ty;
                    self.g.tys[ty.0 as usize].ctors.len() == 1 && self.con_invs.get(c).is_none_or(|i| i.is_empty()) && self.con_teqs.get(c).is_none_or(|q| q.is_empty())
                }
                _ => false,
            },
            _ => false,
        };
        let earlier: HashSet<usize> = cx.facts.iter().take(before).flat_map(|f| levels(&f.v)).collect();
        let own: Vec<usize> = cx.facts.iter().skip(before).filter(|f| !always(&f.v)).flat_map(|f| levels(&f.v)).collect();
        own.iter().any(|l| earlier.contains(l) || cx.locals.get(*l).is_some_and(|x| !x.bound || self.refined_ty(&x.ty)))
    }

    /// A type whose values the prover knows something about.
    fn refined_ty(&self, ty: &Val) -> bool {
        if crate::core::is_nat(&self.g, ty) {
            return true;
        }
        match self.force(ty) {
            Val::TyCon(id, args) => {
                self.g.tys[id.0 as usize].ctors.iter().any(|c| self.con_invs.get(c).is_some_and(|v| !v.is_empty()))
                    || args.iter().any(|a| self.refined_ty(a))
            }
            Val::Neutral(Head::Var(_), _) | Val::Pi(..) | Val::Univ(_) => false,
            _ => true,
        }
    }

    /// `False`, as a value.
    pub fn false_val(&self) -> Val {
        match self.g.well_known.false_con {
            Some(c) => Val::Con(c, vec![].into()),
            None => Val::Error,
        }
    }

    /// The postconditions hold of `v`, a value the function returns at `at`.
    /// #609 (c): `v` is a `Nat` by construction, with no obligation: a
    /// non-negative integer known at compile time (§8.9: a literal, a named
    /// constant, `math.pow 2 3`), a `Nat` local, `len`, `+`, `*`, `/` or `%`
    /// of such values, or a `Nat` subtraction (which has its own obligation).
    pub fn nat_by_closure(&self, cx: &Cx, v: &Val) -> bool {
        match crate::core::force_meta(&self.g, v.clone()) {
            Val::Lit(l @ (Lit::Num(_) | Lit::Big(_))) => l.is_nonneg_int(),
            Val::Neutral(Head::Var(l), sp) if sp.is_empty() => {
                cx.locals.get(l).is_some_and(|x| crate::core::is_nat(&self.g, &x.ty))
            }
            Val::Neutral(Head::Prim(p, args), sp) if sp.is_empty() => match p {
                Prim::Add | Prim::Mul | Prim::Div | Prim::Rem => args.iter().take(2).all(|a| self.nat_by_closure(cx, a)),
                Prim::Sub => args.get(2).is_some_and(|t| crate::core::is_nat(&self.g, t)),
                Prim::Len => true,
                _ => false,
            },
            v @ Val::Neutral(..) => {
                // An `if` or `match` whose every branch is a `Nat` (a branch's
                // own fields are unknown here, so one that uses them is not).
                if let Val::Neutral(_, sp) = &v {
                    if let Some(Elim::Case(ct, env)) = sp.last() {
                        let at = |n: usize, body: &crate::core::Tm| {
                            let mut e = env.clone();
                            e.extend(std::iter::repeat_n(Val::Error, n));
                            self.nat_by_closure(cx, &eval(&self.g, &e, body))
                        };
                        if ct.branches.iter().all(|(_, n, b)| at(*n, b))
                            && ct.lits.iter().all(|(_, b)| at(0, b))
                            && ct.default.as_ref().is_none_or(|d| at(0, d))
                        {
                            return true;
                        }
                    }
                }
                // A record field whose type is `Nat`.
                if let Val::Neutral(_, sp) = &v {
                    if let Some(Elim::Field(c, i)) = sp.last() {
                        let fty = &self.g.cons[c.0 as usize].fields[*i].3;
                        let np = self.g.arity_ty(self.g.cons[c.0 as usize].ty);
                        // Only a type that mentions no parameter or earlier field.
                        let mut free = std::collections::BTreeSet::new();
                        crate::core::free_vars(fty, 0, &mut free);
                        if free.is_empty() && crate::core::is_nat(&self.g, &eval(&self.g, &crate::core::Env::from(vec![Val::Error; np + i]), fty)) {
                            return true;
                        }
                    }
                }
                // A call of a function (global or local) whose result type is `Nat`.
                let call = match &v {
                    // Not a class's function with preconditions: at a known
                    // instance whose function requires less, the call meets
                    // only that function's, and the class promises a `Nat`
                    // only where its own hold (the prover knows so much).
                    Val::Neutral(Head::Def(d), _) if self.class_methods.contains(d) && self.specs.get(d).is_some_and(|s| s.preds.iter().any(|p| !p.is_post)) => false,
                    Val::Neutral(Head::Def(d), sp) => {
                        let ty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty);
                        self.returns_nat(&ty, sp)
                    }
                    Val::Neutral(Head::Var(l), sp) => cx.locals.get(*l).is_some_and(|x| self.returns_nat(&x.ty, sp)),
                    _ => false,
                };
                // Or what a `Nat` local stands for (`j` in `Some (n, j)`, a
                // `let` of a `match`), or a value known at compile time.
                call || {
                    let t = quote(&self.g, cx.lvl(), &v);
                    cx.locals.iter().zip(cx.env.iter()).any(|(x, e)| {
                        crate::core::is_nat(&self.g, &x.ty) && crate::core::tm_eq(&quote(&self.g, cx.lvl(), e), &t)
                    })
                } || self.known_in(cx, &v).is_some_and(|l| l.is_nonneg_int())
            }
            _ => false,
        }
    }

    /// Does a function of type `ty`, applied as `sp` says, return a `Nat`?
    fn returns_nat(&self, ty: &Val, sp: &[Elim]) -> bool {
        let mut t = ty.clone();
        for e in sp {
            let Elim::App(a, _) = e else { return false };
            match crate::core::force(&self.g, t) {
                Val::Pi(_, _, _, _, c, _) => t = apply_closure(&self.g, &c, a.clone()),
                _ => return false,
            }
        }
        crate::core::is_nat(&self.g, &t)
    }

    /// A predicate that only says "is a `Nat`" of a value that is one by
    /// construction (#609 c) needs no obligation.
    pub fn nat_pred_holds(&self, cx: &Cx, p: &Pred, v: &Val) -> bool {
        matches!(p.alias, Some((_, d)) if Some(d) == self.g.well_known.nat) && self.nat_by_closure(cx, v)
    }

    pub fn oblige_posts_at(&mut self, cx: &Cx, v: Val, at: Span) {
        self.oblige_posts_typed(cx, v, at, None)
    }

    /// The same, knowing the returned value's type: one already a `Nat`
    /// meets a `Nat` result (#609).
    pub fn oblige_posts_typed(&mut self, cx: &Cx, v: Val, at: Span, ty: Option<&Val>) {
        let Some(TailOwes::Posts(pt)) = self.tail_owes.clone() else { return };
        let mut env = pt.binders.clone();
        env.push(v.clone());
        let typed_nat = ty.is_some_and(|t| crate::core::is_nat(&self.g, t));
        for p in &pt.posts {
            let nat_pred = matches!(p.alias, Some((_, d)) if Some(d) == self.g.well_known.nat);
            if self.nat_pred_holds(cx, p, &v) || (nat_pred && typed_nat) {
                continue;
            }
            let goal = self.inst_pred(p, env.clone());
            // Written in the signature: its locals as the body names them.
            let text = self.text_marked(cx, pt.binders.len(), &p.text, false, &[&pt.result]);
            self.oblige_noted(cx, p.span, ObKind::Post { func: pt.func.clone(), at }, text, goal, refine::inherited(&p.text, &p.via, &self.g));
        }
        let v = env.pop().unwrap_or(Val::Error);
        for inv in &pt.invariants {
            let subject = match (inv.proj, &v) {
                (None, _) => v.clone(),
                (Some((k, last)), _) => eval(&self.g, &crate::core::Env::from(vec![v.clone()]), &crate::core::tuple_proj(&self.g, Tm::Var(0), k, last)),
            };
            for (p, args) in &inv.preds {
                let mut env = args.clone();
                env.push(subject.clone());
                let goal = self.inst_pred(p, env);
                self.oblige_noted(cx, at, ObKind::CownInvariant { alias: inv.alias.clone() }, p.text.clone(), goal, refine::inherited(&p.text, &p.via, &self.g));
            }
        }
    }

    /// A cown's content type as a refinement alias: its name, predicates and
    /// argument values (none if the type isn't an alias).
    pub fn cown_inv(&self, cx: &Cx, content: &Val, proj: Option<(usize, bool)>) -> Option<CownInv> {
        let ty = quote(&self.g, cx.lvl(), content);
        let (h, args) = ty.spine();
        let Tm::Def(d) = h else { return None };
        if !self.alias_preds.contains_key(d) {
            return None;
        }
        let env = cx.env();
        let args = args.iter().map(|a| eval(&self.g, &env, a)).collect();
        let preds = self.alias_chain(Some(cx), *d, args).into_iter().map(|c| (Pred { via: c.path, ..c.pred }, c.args)).collect();
        Some(CownInv { alias: self.named_def(*d), preds, proj })
    }

    pub fn prim_val(p: Prim, args: Vec<Val>) -> Val {
        Val::Neutral(Head::Prim(p, args.into()), Rc::new(Vec::new()))
    }

    pub fn bool_val(&self, b: bool) -> Val {
        let c = if b { self.g.well_known.true_con } else { self.g.well_known.false_con };
        match c {
            Some(c) => Val::Con(c, Rc::new([])),
            None => Val::Error,
        }
    }

    /// The fact `v == b` for a `Bool` value `v`.
    pub fn is_bool(&self, v: Val, b: bool) -> Val {
        Self::prim_val(Prim::Eq, vec![v, self.bool_val(b)])
    }

    /// The source text of a span in the current module.
    /// `span`'s source text, as a diagnostic quotes it: each name in it
    /// that is a declaration marked, as the current module resolves it,
    /// but for `cx`'s locals (`mark_written`). In a type when `type_pos`.
    pub fn src_marked(&self, cx: &Cx, span: Span, type_pos: bool) -> Text {
        let text = self.src_text(span);
        self.text_marked(cx, cx.lvl(), &text, type_pos, &[])
    }

    /// `text`, written in the current module where only the first `n`
    /// locals of `cx` are (a signature's, for a measure or a postcondition
    /// checked in the body), as a diagnostic at `cx` quotes it: each local
    /// it names marked as the one it means (`core::marked_local`), so that
    /// one a later local of `cx` hides is named as the rest of the
    /// diagnostic names it (`y1`); each declaration marked as the module
    /// resolves it (`mark_written`). `plain`: names of the text's context
    /// past `cx`'s (a postcondition's result), as written.
    pub fn text_marked(&self, cx: &Cx, n: usize, text: &str, type_pos: bool, plain: &[&str]) -> Text {
        let local = |w: &str| {
            if plain.contains(&w) {
                return Some(crate::core::mark(crate::core::Marked::Local, w));
            }
            let l = *cx.named.get(w)?.iter().rev().find(|l| **l < n)?;
            Some(crate::core::marked_local(cx, l, &cx.locals[l].name))
        };
        self.mark_written_with(&self.cur, text, type_pos, &local)
    }

    pub fn src_text(&self, span: Span) -> String {
        if let Some(t) = self.text_override.get(&(self.cur.clone(), span.start, span.end)) {
            return t.clone();
        }
        self.sources.get(&self.cur).map(|f| source_text(&f.text, span, false)).unwrap_or_default()
    }

    /// An expression's text, as `src_text`, keeping a block's lines (a
    /// `match` across several): what is shown of a predicate.
    pub fn expr_text(&self, e: &crate::syntax::ast::Expr) -> String {
        if let Some(t) = self.text_override.get(&(self.cur.clone(), e.span.start, e.span.end)) {
            return t.clone();
        }
        self.sources.get(&self.cur).map(|f| source_text(&f.text, e.span, has_block(e))).unwrap_or_default()
    }

    /// `expr_text` of `e`, an expression at `cx`, as a diagnostic quotes it.
    pub fn expr_marked(&self, cx: &Cx, e: &crate::syntax::ast::Expr) -> Text {
        self.text_marked(cx, cx.lvl(), &self.expr_text(e), false, &[])
    }

    /// If `ty`, a type term over the first `at` locals of `cx`, is a refinement
    /// alias (`U8`), its predicates about `subject` (#500, §7.1).
    /// Each with the alias it is written in, and the aliases from it to
    /// `ty`'s (`ChainPred::path`).
    pub fn alias_facts(&self, cx: &Cx, at: usize, ty: &Tm, subject: Val) -> Vec<(Val, Text, DefId, refine::Chain)> {
        let (h, args) = ty.spine();
        let Tm::Def(d) = h else { return Vec::new() };
        if !self.alias_preds.contains_key(d) {
            return Vec::new();
        }
        let prefix = cx.env.prefix(at);
        // The predicates as stated, of the arguments as written.
        let args: Vec<Val> = self.stated(|| args.iter().map(|a| eval(&self.g, &prefix, a)).collect());
        let shown = self.shown_operand(cx, &subject);
        self.alias_chain(Some(cx), *d, args)
            .into_iter()
            .map(|c| {
                // The predicates as written, in this use's names: `n <= hi` of
                // `type Bounded lo hi = n~Int, …` is `b <= 10` for `b~Bounded 0 10`.
                let text = rename_words(&c.pred.text, &self.alias_names(cx, c.alias, &c.args, &shown));
                let mut env = c.args;
                env.push(subject.clone());
                (self.fact_pred(&c.pred, env), text, c.alias, c.path)
            })
            .collect()
    }

    /// `alias_param_names`, with the alias's subject shown as `subject`.
    pub fn alias_names(&self, cx: &Cx, d: DefId, args: &[Val], subject: &Text) -> Vec<(String, Text)> {
        let mut names = self.alias_param_names(cx, d, args);
        if let Some(x) = self.g.alias_subject.get(&d) {
            names.push((x.to_string(), subject.clone()));
        }
        names
    }

    /// An alias's parameters and how to show the arguments given them, for
    /// `rename_words`: `[("lo", "0"), ("hi", "10")]` for `Bounded 0 10`.
    pub fn alias_param_names(&self, cx: &Cx, d: DefId, args: &[Val]) -> Vec<(String, Text)> {
        let mut names = Vec::new();
        let mut body = self.g.defs[d.0 as usize].body.as_ref();
        for v in args {
            let Some(Tm::Lam(x, _, _, b)) = body else { break };
            names.push((x.to_string(), self.shown_operand(cx, v)));
            body = Some(b);
        }
        names
    }

    /// A value as an operand in a predicate's text: parenthesized unless it
    /// is one word.
    fn shown_operand(&self, cx: &Cx, v: &Val) -> Text {
        let t = self.show_val(cx, v);
        if t.contains(' ') && !(t.starts_with('(') && t.ends_with(')')) {
            text!("({t})")
        } else {
            t
        }
    }

    /// Instantiate a predicate over `binders ++ [result]` with values.
    pub fn inst_pred(&self, p: &Pred, env: Vec<Val>) -> Val {
        eval(&self.g, &crate::core::Env::from(env), &p.tm)
    }

    /// A fact in scope (§7.1) is the proposition as stated: `f` (which
    /// evaluates it) run with no definition unfolded, so its calls stay
    /// calls. Computing it could make it its truth value: `steps c 100000
    /// == 100000` would be `True`, which tells the prover nothing. Forcing
    /// the fact still computes it, where the type checker needs its value.
    pub fn stated<T>(&self, f: impl FnOnce() -> T) -> T {
        crate::core::without_delta(&self.g, f)
    }

    /// Term `t`, over `cx`, as a fact: `stated`.
    pub fn fact(&self, cx: &Cx, t: &Tm) -> Val {
        self.stated(|| self.eval(cx, t))
    }

    /// Predicate `p` at `env`, as a fact: `stated`.
    pub fn fact_pred(&self, p: &Pred, env: Vec<Val>) -> Val {
        self.stated(|| self.inst_pred(p, env))
    }

    pub fn is_ty(&self, v: &Val, t: Option<TyId>) -> bool {
        matches!((self.force(v), t), (Val::TyCon(a, _), Some(b)) if a == b)
    }

    pub fn ty_val(&self, t: Option<TyId>, args: Vec<Val>) -> Val {
        match t {
            Some(t) => Val::TyCon(t, args.into()),
            None => Val::Error,
        }
    }

    /// The prelude's `size` (§5.3).
    pub fn size_fn(&self) -> Option<DefId> {
        self.g.defs.iter().position(|d| &*d.name == "size" && &*d.module == "std.core").map(|i| DefId(i as u32))
    }

    /// Whether `d` is the prelude's `size`.
    pub fn is_size_fn(&self, d: DefId) -> bool {
        self.g.is_size(d)
    }

    /// Whether `t` is a `size`, of anything (§5.3).
    pub fn is_size_tm(&self, t: &Tm) -> bool {
        matches!(t.head(), Tm::Def(d) if self.is_size_fn(*d))
    }

    /// Whether `ty` is a size, the prelude's `Size a`.
    pub fn is_size_ty(&self, ty: &Val) -> bool {
        matches!(self.force(ty), Val::TyCon(id, _) if Some(id) == self.g.well_known.size)
    }

    /// `Nat`, the prelude's refinement of `Int` (#609).
    pub fn nat(&self) -> Val {
        match self.g.well_known.nat {
            Some(d) => eval(&self.g, &crate::core::Env::new(), &Tm::Def(d)),
            None => self.int(),
        }
    }
    /// The prelude's `Char` (a refinement of `Nat`), the type of `c'…'` (#509).
    pub fn char_ty(&self) -> Val {
        self.core_alias("Char")
    }
    /// The prelude's `U8`, the type of `'x'` (#509).
    pub fn u8_ty(&self) -> Val {
        self.core_alias("U8")
    }
    fn core_alias(&self, name: &str) -> Val {
        let d = self.g.defs.iter().position(|i| i.module.as_ref() == "std.core" && i.name.as_ref() == name);
        match d {
            Some(d) => eval(&self.g, &crate::core::Env::new(), &Tm::Def(DefId(d as u32))),
            None => self.int(),
        }
    }
    pub fn int(&self) -> Val {
        self.ty_val(self.g.well_known.int, vec![])
    }
    pub fn bool_ty(&self) -> Val {
        self.ty_val(self.g.well_known.bool_ty, vec![])
    }
    pub fn string(&self) -> Val {
        self.ty_val(self.g.well_known.string, vec![])
    }

    /// Is the type of a literal of kind `kind` at `span` in scope (§6 rule
    /// 13)? Outside the standard library, always: the literal is of `std`'s
    /// type, whatever the module declares or imports, and one not loaded is
    /// a bug in checkers. Within it, only where the module declares the type
    /// or imports its module, directly or through the modules it imports.
    /// Else E0208 at the literal, and the literal's type is an error.
    pub fn literal_in_scope(&mut self, kind: LitKind, span: Span) -> bool {
        let (what, ty, home) = kind.parts();
        let declared = match kind {
            LitKind::Str => self.g.well_known.string.is_some(),
            LitKind::Bytes => self.g.well_known.bytes.is_some(),
            LitKind::List => self.g.well_known.list.is_some(),
            LitKind::Char | LitKind::Byte => self.g.defs.iter().any(|i| &*i.module == home && &*i.name == ty),
        };
        let cur = self.cur.clone();
        let (kind, module) = (wording(what), module_named(home));
        if self.package_of(&cur) != "std" {
            if !declared {
                self.err(
                    Diagnostic::error("internal", text!("the type of {kind}, `{}` of module `{module}`, isn't loaded", self.std_named(home, ty)), span)
                        .with_note(text!("this is a bug in checkers: every module outside the standard library has it")),
                );
            }
            return declared;
        }
        if declared && self.imports_reach(&cur, home) {
            return true;
        }
        let shown = self.std_named(home, ty);
        let mut d = Diagnostic::error("E0208", text!("`{shown}`, the type of {kind}, is declared in module `{module}`, which this module doesn't import"), span)
            .with_label(text!("a `{shown}`"));
        // Where that module imports this one, importing it would be a cycle.
        d = if stdlib::imports(home, &cur) {
            d.with_note(text!("module `{module}` imports this module, so this module can't import it"))
        } else {
            d.with_help(text!("add `import {module} ({})`", verbatim(ty)))
        };
        self.err(d);
        false
    }

    /// The type of a literal of kind `kind` at `span`, not a list (whose
    /// type its elements give): an error, reported, where it isn't in scope
    /// (`literal_in_scope`).
    pub fn lit_ty(&mut self, kind: LitKind, span: Span) -> Val {
        if !self.literal_in_scope(kind, span) {
            return Val::Error;
        }
        match kind {
            LitKind::Str => self.string(),
            LitKind::Bytes => self.bytes(),
            LitKind::Char => self.char_ty(),
            LitKind::Byte => self.u8_ty(),
            LitKind::List => unreachable!("a list literal's type is its elements'"),
        }
    }

    /// Does module `from` import module `to`, directly or through the
    /// modules it imports (or is it `to`)?
    pub fn imports_reach(&self, from: &str, to: &str) -> bool {
        if from == to {
            return true;
        }
        let mut seen: HashSet<&str> = HashSet::new();
        let mut todo = vec![from];
        while let Some(m) = todo.pop() {
            for d in self.module_deps.get(m).into_iter().flatten() {
                if d == to {
                    return true;
                }
                if seen.insert(d.as_str()) {
                    todo.push(d.as_str());
                }
            }
        }
        false
    }

    /// `Bytes`, the alias of `Array U8` (#624).
    pub fn bytes(&self) -> Val {
        match self.g.well_known.bytes {
            Some(d) => eval(&self.g, &crate::core::Env::new(), &Tm::Def(d)),
            None => Val::Error,
        }
    }
    pub fn array_of(&self, elem: Val) -> Val {
        self.ty_val(self.g.well_known.array, vec![elem])
    }
    pub fn unit(&self) -> Val {
        crate::core::unit_ty(&self.g)
    }

    /// The module of an abstract type declared in another module: its
    /// constructors and fields are private there (§6, #637).
    pub fn sealed_from(&self, t: TyId) -> Option<String> {
        let ti = &self.g.tys[t.0 as usize];
        (ti.is_abstract && *ti.module != *self.cur).then(|| ti.module.to_string())
    }

    /// E0247: a type's constructors or fields used outside its module, which
    /// exports it as abstract (#637).
    pub fn sealed_error(&self, t: TyId, what: &str, span: Span) -> Diagnostic {
        let ti = &self.g.tys[t.0 as usize];
        let m = module_named(&ti.module);
        let what = match what {
            "constructors" if ti.is_record => text!("constructor is"),
            "constructors" => text!("constructors are"),
            _ => text!("fields are"),
        };
        let name = self.named_ty(t);
        // An `internal abstract` type's functions are its package's (§6 rule 10).
        let gives = if self.modules.get(&*ti.module).is_some_and(|mi| mi.is_internal(&ti.name, true)) { text!("gives its package") } else { text!("exports") };
        Diagnostic::error("E0247", text!("`{name}` is abstract: its {what} private to module `{m}`"), span)
            .with_help(text!("use the functions module `{m}` {gives} for `{name}`"))
    }

    pub fn module(&self) -> &ModuleInfo {
        &self.modules[&self.cur]
    }

    /// Check deferred operator constraints and default unconstrained numerals to `Nat`.
    /// If `ty` is an unsolved type that an operator or literal requires to be a
    /// number, default it to `Nat` now and return true. Such a type can never
    /// be a function or `Unit`, so this only sharpens error messages.
    pub fn default_if_numeric(&mut self, ty: &Val) -> bool {
        let ty = self.force(ty);
        let Val::Neutral(Head::Meta(m), _) = ty else { return false };
        // The same type, not only the same unknown: `Seq.Elem s` and
        // `Seq.Piece s` of a dictionary not found yet are two.
        let same = |el: &Self, v: &Val| el.same_type(&el.force(v), &ty);
        // The result of arithmetic: settle its operands' type first.
        let pos = self.arith_results.iter().position(|a| same(self, &a.result) && !self.waits_at_top(&a.result));
        if let Some(pos) = pos {
            let others = self.numbers_by_type(&self.deferred, &self.arith_results);
            let a = self.arith_results.remove(pos);
            self.default_if_numeric(&a.operands);
            self.settle_arith(a, &others);
            return true;
        }
        let hit = self.deferred.iter().find_map(|d| {
            if !matches!(d.kind, OpClass::Numeric | OpClass::Ordered) {
                return None;
            }
            same(self, &d.ty).then(|| (d.ty.clone(), d.lvl))
        });
        match hit {
            Some((dty, lvl)) => {
                // Settled only if it is now known: a class's type at a
                // dictionary not found yet (`Seq.Elem ?s`) is compared once
                // it is, not now.
                let n = self.nat();
                unify(&self.g, lvl, &dty, &n).is_ok() && !matches!(self.force(&ty), Val::Neutral(Head::Meta(m2), _) if m2 == m)
            }
            None => false,
        }
    }

    /// Whether `ty` is unknown and may be a type other than a number's,
    /// one an operator may be a class's function on (§9.8): a literal of
    /// it, an operator only numbers have (`/`), or arithmetic's result,
    /// makes it a number's.
    pub fn maybe_class_type(&self, ty: &Val) -> bool {
        matches!(self.force(ty), Val::Neutral(Head::Meta(_), _)) && !self.unknown_number(ty)
    }

    /// Whether `ty` is unknown but a number's type, never a function's: a
    /// literal's, one of an operator only numbers have (`/`), or
    /// arithmetic's result.
    pub fn unknown_number(&self, ty: &Val) -> bool {
        let ty = self.force(ty);
        if !matches!(ty, Val::Neutral(Head::Meta(_), _)) {
            return false;
        }
        let is_ty = |v: &Val| self.same_type(&self.force(v), &ty);
        // The latest first: in a chain (`1 + 1 + …`) the left operand's type
        // is the last arithmetic's result.
        self.arith_results.iter().rev().any(|a| a.site.is_none() && is_ty(&a.result))
            || self.deferred.iter().rev().any(|d| matches!(d.kind, OpClass::Numeric | OpClass::Ordered) && d.site.is_none() && is_ty(&d.ty))
    }

    /// Each operator's or literal's number type in `ds` still unknown, but
    /// those in `except`, as `Nat`, and then what waited for them. One that
    /// a waiting comparison may give (`?t`, where a `Next ?s` is compared
    /// with a `List ?t`) is left for after the ones it waits for (`?s`). A
    /// class's type (`Next ?s`) isn't one: its instance says which it is.
    fn default_numeric(&mut self, ds: &[Deferred], except: &HashSet<MetaId>) {
        loop {
            let mut unknown: Vec<(MetaId, usize, Val)> = Vec::new();
            for d in ds.iter().filter(|d| matches!(d.kind, OpClass::Numeric | OpClass::Ordered)) {
                if let Val::Neutral(Head::Meta(m), _) = self.force(&d.ty) {
                    if !except.contains(&m) && !self.waits_at_top(&d.ty) {
                        unknown.push((m, d.lvl, d.ty.clone()));
                    }
                }
            }
            if unknown.is_empty() {
                return;
            }
            let mut given = Vec::new();
            for (l, a, b, ..) in &self.waiting {
                for t in [a, b] {
                    self.decided_by(&quote(&self.g, *l, t), &mut given);
                }
            }
            if unknown.iter().all(|(m, ..)| given.contains(m)) {
                unknown.truncate(1);
            } else {
                unknown.retain(|(m, ..)| !given.contains(m));
            }
            let n = self.nat();
            let mut decided = false;
            for (m, l, ty) in &unknown {
                let _ = unify(&self.g, *l, ty, &n);
                decided |= self.g.meta(*m).is_some();
            }
            if !decided || self.waiting.is_empty() && self.late_refinements.is_empty() {
                return;
            }
            self.solve_instances(false);
            self.retry_waiting(false);
        }
    }

    /// The type of `+ - * / %` on operands of type `ty`: `Nat` for
    /// `Nat` and its refinements, `Int` for any other number type.
    pub fn arith_base(&self, ty: &Val) -> Val {
        if crate::core::is_nat(&self.g, ty) {
            return self.nat();
        }
        match self.force(ty) {
            Val::TyCon(id, _) if Some(id) == self.g.well_known.int => self.int(),
            _ => ty.clone(),
        }
    }

    /// The type of `lt op rt` on operands of type `ty`, now or, if `ty`
    /// isn't known yet, once it is (#616).
    #[allow(clippy::too_many_arguments)]
    pub fn arith_result(&mut self, cx: &Cx, op: Prim, lt: &Tm, rt: &Tm, ty: &Val, lty: &Val, rty: &Val, span: Span) -> Val {
        let (lc, rc) = (self.known_int(cx, lt), self.known_int(cx, rt));
        if let Val::Neutral(Head::Meta(_), _) = self.force(ty) {
            let r = self.fresh_meta_val(cx);
            self.arith_results.push(ArithResult {
                result: r.clone(),
                operands: ty.clone(),
                lvl: cx.lvl(),
                op,
                left: lc,
                right: rc,
                left_ty: lty.clone(),
                right_ty: rty.clone(),
                cx: cx.clone(),
                span,
                givens: self.givens.clone(),
                owner: self.cur_fn,
                site: None,
            });
            return r;
        }
        self.arith_type(op, lc, rc, ty, lty, rty)
    }

    /// Whether every number literal and arithmetic on constants whose type
    /// is unknown type `m` is known, by evaluating its predicates, to
    /// satisfy refinement alias `alias` at `args`: true if there are none.
    pub fn numbers_satisfy(&self, m: MetaId, alias: DefId, args: &[Val]) -> bool {
        let Some(preds) = self.alias_preds.get(&alias) else { return true };
        let is_m = |v: &Val| matches!(self.force(v), Val::Neutral(Head::Meta(m2), _) if m2 == m);
        let mut values = Vec::new();
        for d in &self.deferred {
            if let (Some((cx, value)), true) = (&d.lit, is_m(&d.ty)) {
                values.push(self.eval(cx, value));
            }
        }
        for a in self.arith_results.iter().filter(|a| is_m(&a.result)) {
            let (Some(l), Some(r)) = (a.left, a.right) else { return false };
            let range = interval::combine(a.op.clone(), interval::Range::exact(l), interval::Range::exact(r), false);
            match (range.lo, range.hi) {
                (Some(lo), Some(hi)) if lo == hi => values.push(Val::Lit(Lit::Num(lo))),
                _ => return false,
            }
        }
        let wk = &self.g.well_known;
        values.iter().all(|v| {
            preds.iter().all(|p| {
                let mut env = args.to_vec();
                env.push(v.clone());
                let saved = self.g.fuel.replace(crate::core::DEFAULT_FUEL);
                let goal = crate::core::force(&self.g, self.inst_pred(p, env));
                self.g.fuel.set(saved);
                matches!(goal, Val::Con(c, _) if Some(c) == wk.true_con)
            })
        })
    }

    /// The obligations of a number literal whose type, decided after it was
    /// inferred, is a refinement alias: its predicates, of the literal,
    /// where the literal is.
    fn literal_refined(&mut self, d: &Deferred, cx: &Cx, value: &Tm) {
        let saved = std::mem::replace(&mut self.givens, d.givens.clone());
        if let Some((alias, args)) = self.refinement_at(cx, &d.ty) {
            let owner = std::mem::replace(&mut self.cur_fn, d.owner);
            let v = self.eval(cx, value);
            self.refined_obligation(cx, alias, args, v, d.span);
            self.cur_fn = owner;
        }
        self.givens = saved;
    }

    /// What the literals in `ds` and the arithmetic in `results` whose type
    /// isn't known yet can be, by that type: a hull of the literals' values,
    /// and how many are arithmetic.
    fn numbers_by_type(&self, ds: &[Deferred], results: &[ArithResult]) -> HashMap<MetaId, (Option<interval::Range>, usize)> {
        let mut out: HashMap<MetaId, (Option<interval::Range>, usize)> = HashMap::new();
        let unknown = |v: &Val| match self.force(v) {
            Val::Neutral(Head::Meta(m), _) => Some(m),
            _ => None,
        };
        for d in ds {
            let Some((cx, value)) = &d.lit else { continue };
            if let Some(m) = unknown(&d.ty) {
                let r = self.known_int(cx, value).map_or(interval::Range::ANY, interval::Range::exact);
                let e = out.entry(m).or_default();
                e.0 = Some(e.0.map_or(r, |h| h.hull(r)));
            }
        }
        for m in results.iter().filter_map(|a| unknown(&a.result)) {
            out.entry(m).or_default().1 += 1;
        }
        out
    }

    /// Arithmetic's result, its operands' type known: that type, or the
    /// range they give it. `others`: the numbers whose type its own type is
    /// too (`numbers_by_type`; itself, where it is one of them).
    fn settle_arith(&mut self, a: ArithResult, others: &HashMap<MetaId, (Option<interval::Range>, usize)>) {
        let mut t = self.arith_type(a.op, a.left, a.right, &a.operands, &a.left_ty, &a.right_ty);
        // A range that isn't also theirs isn't the type they share (`5` in
        // `1 + 1 == 5` is no `(n~Nat, n == 2)`): its base is.
        if let Val::Neutral(Head::Meta(m), _) = self.force(&a.result) {
            let theirs = others.get(&m).is_none_or(|(lits, n)| *n <= 1 && lits.is_none_or(|l| self.type_range(&t).is_none_or(|r| r.holds(l))));
            if !theirs {
                t = self.arith_base(&t);
            }
        }
        // A use made the result a refinement alias (`let xs = [1 - 1]`, then
        // `xs` as a `List Pos`): every value of its range must be one.
        let saved = std::mem::replace(&mut self.givens, a.givens.clone());
        if let Some((alias, args)) = self.refinement_at(&a.cx, &a.result) {
            let owner = std::mem::replace(&mut self.cur_fn, a.owner);
            let mut cx = a.cx.clone();
            let l = cx.lvl();
            cx.bind(&self.src_text(a.span), t.clone(), Mult::Zero);
            self.refined_obligation(&cx, alias, args, Val::var(l), a.span);
            self.cur_fn = owner;
        }
        self.givens = saved;
        let _ = unify(&self.g, a.lvl, &a.result, &t);
    }

    /// Decide each operator whose operands' type wasn't known where it is
    /// and now has an instance of its class: the class's function (§9.8).
    /// Again while deciding one makes another's type known.
    fn decide_class_operators(&mut self) {
        loop {
            let mut decided = false;
            for i in 0..self.deferred.len() {
                let d = &self.deferred[i];
                let Some(site) = d.site.clone().filter(|_| matches!(d.kind, OpClass::Numeric | OpClass::Ordered)) else { continue };
                let d = d.clone();
                if self.operator_is_class(&d, &site) {
                    self.deferred[i].kind = OpClass::Class;
                    self.decide_operator(&d, &site, true);
                    decided = true;
                }
            }
            if !decided {
                break;
            }
            self.solve_wanted(false);
            self.solve_instances(false);
            self.retry_waiting(false);
        }
    }

    /// Whether operator `site`'s operands' type, now, has an instance of
    /// its class (or a dictionary of it is in scope there).
    fn operator_is_class(&mut self, d: &Deferred, site: &OpSite) -> bool {
        let saved = std::mem::replace(&mut self.givens, d.givens.clone());
        let t = self.force(&d.ty);
        let found = match site.op {
            SiteOp::Binary(op) => self.has_class_operator(&site.cx, op, &t),
            SiteOp::Neg => self.operator_method(&site.cx, "Neg", "neg", &t).is_some(),
        };
        self.givens = saved;
        found
    }

    /// Fill in operator `site`'s unknown function: the class's function,
    /// or the built-in operator on numbers. An arithmetic's result is then
    /// the class function's, not a number's.
    fn decide_operator(&mut self, d: &Deferred, site: &OpSite, class: bool) {
        let givens = std::mem::replace(&mut self.givens, d.givens.clone());
        let owner = std::mem::replace(&mut self.cur_fn, d.owner);
        let mut cx = site.cx.clone();
        let l = cx.lvl();
        let ty = self.force(&d.ty);
        let arity = if site.op == SiteOp::Neg { 1 } else { 2 };
        for name in ["x", "y"].into_iter().take(arity) {
            cx.bind(name, ty.clone(), Mult::Many);
        }
        let (x, y) = (cx.var(l), cx.var(l + arity - 1));
        let tm = match (class, site.op) {
            (true, op) => {
                let call = match op {
                    SiteOp::Binary(op) => self.class_operator_tms(&mut cx, op, x, y, &ty, site.span),
                    SiteOp::Neg => self.operator_method(&cx, "Neg", "neg", &ty).map(|m| {
                        let (f, fty) = self.sym_term(&cx, Sym::Def(m), site.span);
                        self.name_span = site.span;
                        let (f, fty) = self.insert(&cx, f, fty);
                        let (t, ty) = self.apply_tm(&cx, f, fty, x, &ty, site.span);
                        self.implied_call(&cx, &t, site.span);
                        (t, ty)
                    }),
                };
                match call {
                    Some((t, rty)) => {
                        if let Some(r) = &site.result {
                            self.arith_results.retain(|a| a.site != Some(site.meta));
                            let _ = unify(&self.g, cx.lvl(), r, &rty);
                        }
                        t
                    }
                    None => Tm::Error,
                }
            }
            (false, SiteOp::Neg) => {
                if let Some(r) = &site.result {
                    let rty = self.neg_type(&ty);
                    let _ = unify(&self.g, cx.lvl(), r, &rty);
                }
                Tm::PrimApp(Prim::Neg, vec![x], crate::core::Pos::NONE)
            }
            (false, SiteOp::Binary(op)) => self.binary_prim(op, x, y, &ty, cx.lvl()),
        };
        let head = self.eval(&site.cx, &site.head);
        let f = (l..l + arity).fold(head, |f, k| app(&self.g, f, Val::var(k), Icit::Expl));
        let v = self.eval(&cx, &tm);
        let solved = unify(&self.g, cx.lvl(), &f, &v);
        debug_assert!(solved.is_ok(), "an operator's function is its unknown's solution");
        self.givens = givens;
        self.cur_fn = owner;
    }

    /// The built-in operator `op` on numbers `x` and `y` of type `ty`.
    fn binary_prim(&self, op: crate::syntax::token::Op, x: Tm, y: Tm, ty: &Val, lvl: usize) -> Tm {
        {
            let prim = match op {
                crate::syntax::token::Op::Add => Prim::Add,
                crate::syntax::token::Op::Sub => Prim::Sub,
                crate::syntax::token::Op::Mul => Prim::Mul,
                crate::syntax::token::Op::Lt => Prim::Lt,
                crate::syntax::token::Op::Le => Prim::Le,
                crate::syntax::token::Op::Gt => Prim::Gt,
                crate::syntax::token::Op::Ge => Prim::Ge,
                _ => unreachable!("only a class's operator waits for its type"),
            };
            let mut args = vec![x, y];
            // The runtime and the evaluator tell `Nat` subtraction by its type.
            if prim == Prim::Sub {
                args.push(quote(&self.g, lvl, ty));
            }
            Tm::PrimApp(prim, args, crate::core::Pos::NONE)
        }
    }

    pub fn solve_deferred(&mut self) {
        self.solve_wanted(false);
        self.solve_instances(false);
        self.retry_waiting(false);
        self.solve_wanted(false);
        self.solve_instances(false);
        self.decide_sequences();
        // A sequence nothing has decided is a `List` (§9.8).
        if self.default_sequences() {
            self.solve_instances(false);
            self.retry_waiting(false);
            self.solve_wanted(false);
            self.solve_instances(false);
        }
        self.seq_sites.clear();
        self.decide_class_operators();
        let mut ds = std::mem::take(&mut self.deferred);
        // A number literal whose type its uses made a refinement alias
        // satisfies it; one whose type is still unknown is a `Nat` below,
        // or what that makes known.
        let mut unknown_lits: Vec<Deferred> = Vec::new();
        for d in &ds {
            let Some((cx, value)) = &d.lit else { continue };
            if matches!(self.force(&d.ty), Val::Neutral(Head::Meta(_), _)) {
                unknown_lits.push(d.clone());
            } else {
                self.literal_refined(d, cx, value);
            }
        }
        // An unknown number type is a `Nat`, unless it is arithmetic's
        // result: that is its operands' range or type, settled first.
        let results: HashSet<MetaId> = self
            .arith_results
            .iter()
            .filter_map(|a| match self.force(&a.result) {
                Val::Neutral(Head::Meta(m), _) => Some(m),
                _ => None,
            })
            .collect();
        // Negation's operand never known is an `Int`, as negation gives.
        for d in &ds {
            if d.site.as_ref().is_some_and(|s| s.op == SiteOp::Neg) && d.kind == OpClass::Numeric {
                if let Val::Neutral(Head::Meta(_), _) = self.force(&d.ty) {
                    let int = self.int();
                    let _ = unify(&self.g, d.lvl, &d.ty, &int);
                }
            }
        }
        self.default_numeric(&ds, &results);
        let (later, now): (Vec<ArithResult>, Vec<ArithResult>) = std::mem::take(&mut self.arith_results).into_iter().partition(|a| self.waits_at_top(&a.result));
        let others = self.numbers_by_type(&ds, &now);
        for a in now {
            self.settle_arith(a, &others);
        }
        self.default_numeric(&ds, &HashSet::new());
        // The operators still waiting: their type is a number's, or one
        // with no instance of their class (reported below), or never known.
        for d in &mut ds {
            let Some(site) = d.site.clone().filter(|_| matches!(d.kind, OpClass::Numeric | OpClass::Ordered)) else { continue };
            let class = self.operator_is_class(d, &site);
            if class {
                d.kind = OpClass::Class;
            }
            self.decide_operator(d, &site, class);
        }
        self.default_class_types();
        self.solve_instances(true);
        self.retry_waiting(true);
        self.solve_wanted(true);
        // Those of a class's type, its instance found now.
        for a in later {
            self.settle_arith(a, &HashMap::new());
        }
        for d in unknown_lits {
            let Some((cx, value)) = &d.lit else { continue };
            // Every literal is a `Nat`, itself, not a refinement of it.
            if self.refinement_at(cx, &d.ty).is_some_and(|(alias, _)| Some(alias) != self.g.well_known.nat) {
                self.literal_refined(&d, cx, value);
            }
        }
        let mut failed: Vec<(Span, Text, Diagnostic)> = Vec::new();
        for d in ds {
            if d.kind == OpClass::Comparable {
                self.solve_comparable(&d);
                continue;
            }
            if d.kind == OpClass::Class {
                continue;
            }
            // Seen through the type equations where the operator is (#209).
            let saved = std::mem::replace(&mut self.givens, d.givens.clone());
            let t = self.force(&d.ty);
            self.givens = saved;
            let wk = &self.g.well_known;
            let ok = match (&t, d.kind) {
                (Val::Error, _) => true,
                (Val::Neutral(Head::Meta(_), _), _) => true,
                (Val::TyCon(id, _), OpClass::Numeric) => Some(*id) == wk.int,
                // Sizes compare, and do nothing else (§5.3).
                (Val::TyCon(id, _), OpClass::Ordered) => Some(*id) == wk.int || Some(*id) == wk.size,
                (Val::TyCon(id, _), OpClass::Concat | OpClass::HasLen) => {
                    Some(*id) == wk.string || Some(*id) == wk.array || Some(*id) == wk.list
                }
                _ => false,
            };
            if !ok {
                // An alias by its name (`Small`, not `Nat`), as in E0201.
                let declared = quote(&self.g, d.lvl, &d.ty);
                let shown_tm = match crate::core::head_def(&declared) {
                    Some(a) if self.g.alias_subject.contains_key(&a) => declared,
                    // A class's type as written (`Seq.Elem s`), not its dictionary's field.
                    _ if self.g.reads_type_field(&t) => declared,
                    _ => quote(&self.g, d.lvl, &t),
                };
                let shown = crate::core::show_marked(&self.g, &d.names.scope(), &shown_tm);
                let s = |n: &str| self.prelude_named(n);
                let need = match d.kind {
                    OpClass::Numeric => text!("numbers (`{}` or `{}`)", s("Nat"), s("Int")),
                    OpClass::Ordered => text!("numbers (`{}` or `{}`) to compare", s("Nat"), s("Int")),
                    OpClass::Concat | OpClass::HasLen => text!("a `{}`, `{}` or `{}`", s("String"), s("List"), s("Array")),
                    OpClass::Comparable | OpClass::Class => unreachable!(),
                };
                // A number where a class's type with a base type is expected
                // (#360): its values are numbers, but not every number.
                if let (Some(base), true) = (crate::core::class_type_base(&self.g, &t), d.what == text!("a number literal")) {
                    let b = crate::core::show_marked(&self.g, &d.names.scope(), &quote(&self.g, d.lvl, &base));
                    failed.push((
                        d.span,
                        shown.clone(),
                        Diagnostic::error("E0201", text!("type mismatch: expected `{shown}`, found a number"), d.span)
                            .with_label(text!("this is a number"))
                            .with_note(text!("`{shown}` is a type of its own: its values are `{b}`s, but numbers aren't known to be its values"))
                            .with_help(text!("use a value of `{shown}`, such as one the class's functions give")),
                    ));
                    continue;
                }
                let mut diag = Diagnostic::error("E0210", text!("{} needs {need}, but this is `{shown}`", d.what), d.span)
                    .with_label(text!("has type `{shown}`"));
                // A size only compares (§5.3).
                if d.kind == OpClass::Numeric && matches!(&t, Val::TyCon(id, _) if Some(*id) == wk.size) {
                    diag = diag.with_help(text!("a size can only be compared with another (`<`, `<=`, `==`)"));
                }
                // A class's type (#176): an operator needs its class as a clause.
                if matches!(d.kind, OpClass::Numeric | OpClass::Ordered) && self.g.reads_type_field(&t) {
                    let class = match d.what.plain().as_str() {
                        _ if self.in_class_type_pred.is_some() => None,
                        "`+`" => Some("Add"),
                        "`-`" => Some("Sub"),
                        "`*`" => Some("Mul"),
                        "`<`" | "`<=`" | "`>`" | "`>=`" => Some("Ord"),
                        _ => None,
                    };
                    let arg = if shown.contains(' ') { text!("({shown})") } else { shown.clone() };
                    diag = diag.with_help(match (class, &self.in_class_type_pred) {
                        (_, Some(help)) => help.clone(),
                        (Some(c), None) => text!(
                            "`{shown}` is a type of its own, not a number: {} on it needs the clause `{} {arg}`, in the signature or on the class's type",
                            d.what,
                            self.prelude_named(c)
                        ),
                        (None, None) => text!("`{shown}` is a type of its own, not a number: reach a number through its class's functions"),
                    });
                }
                if d.what == text!("`+`") && matches!(&t, Val::TyCon(id, _) if Some(*id) == wk.string || Some(*id) == wk.array || Some(*id) == wk.list) {
                    diag = diag.with_help(text!("to join strings, lists or arrays, use `++`"));
                }
                failed.push((d.span, shown, diag));
            }
        }
        // An operand of an operator that failed on the same type fails for
        // the same reason (`256` of `u < 256`): reported once, at the operator.
        for (k, (span, shown, diag)) in failed.iter().enumerate() {
            let within = failed.iter().enumerate().any(|(j, (s2, sh2, _))| {
                j != k && sh2 == shown && s2.start <= span.start && span.end <= s2.end && (s2.start, s2.end) != (span.start, span.end)
            });
            if !within {
                self.err(diag.clone());
            }
        }
    }

    /// The value of a number literal's text, of any size: `Int` and `Nat`
    /// have no fixed size. The lexer gives only decimal or `0x` hex digits.
    pub fn number(&self, s: &str) -> num_bigint::BigInt {
        let r = match s.strip_prefix("0x") {
            Some(h) => num_bigint::BigInt::parse_bytes(h.as_bytes(), 16),
            None => num_bigint::BigInt::parse_bytes(s.as_bytes(), 10),
        };
        r.expect("the lexer gives only digits")
    }
}

impl Default for Elab {
    fn default() -> Self {
        Self::new()
    }
}

/// Where module `name`'s program is (#548): `dir`, the directory of its file,
/// or the directory its name is relative to when `dir` ends with the name's
/// leading parts (`tools/ck`, of `ck.syntax`, is in `tools`), so that its
/// imports of the program's modules resolve when it is checked by itself.
pub fn program_root(dir: &std::path::Path, name: &str) -> std::path::PathBuf {
    let parts: Vec<&str> = name.split('.').collect();
    let leading = &parts[..parts.len().saturating_sub(1)];
    let mut root = dir.to_path_buf();
    for p in leading.iter().rev() {
        if root.file_name().is_some_and(|f| f.to_string_lossy() == *p) {
            root.pop();
        } else {
            return dir.to_path_buf();
        }
    }
    root
}

/// Elaborate a user module (and the standard library modules it needs).
pub fn check_module(name_hint: &str, file: &SourceFile, m: &ast::Module, dir: Option<&std::path::Path>) -> Elab {
    check_module_at(name_hint, file, m, dir, None)
}

/// `check_module`; completing at byte `at` (#626), only the body there is
/// checked, and other modules' signatures.
pub fn check_module_at(name_hint: &str, file: &SourceFile, m: &ast::Module, dir: Option<&std::path::Path>, at: Option<u32>) -> Elab {
    let name = m.name.as_ref().map(|q| q.dotted()).unwrap_or_else(|| {
        // A file's name isn't a module's path: `std.x.ck` isn't `std.x`.
        name_hint.rsplit('.').next().unwrap_or(name_hint).to_string()
    });
    let base = dir.map(|d| program_root(d, &name));
    // A standard-library file, checked by itself, is the standard library
    // (#629); it may be one of the core modules loaded next, so it is
    // indexed from the start.
    let is_std = stdlib::is_std_file(&name, std::path::Path::new(&file.name));
    let fresh = || {
        let mut e = Elab::new();
        if let Some(at) = at {
            e.completing = Some((name.clone(), at));
        }
        e.base_dir = base.clone();
        e.root = Some(name.clone());
        if is_std {
            e.index_of = Some(name.clone());
        }
        // Core stdlib modules are always loaded: they define well-known types.
        for core in CORE_MODULES {
            e.load_stdlib(core);
        }
        e.index_of = Some(name.clone());
        e
    };
    // A program's imports are loaded first, as its checking would load them
    // (`preload`): the state after each step is kept for the next build, and
    // reused by it, from the last step whose state is kept and made from
    // the texts there now (#1401). Not while completing, which loads other
    // modules' signatures only.
    let mut e = if is_std || at.is_some() {
        fresh()
    } else {
        let (mut e, from) = kept::restore(&name, m, base.as_deref()).unwrap_or_else(|| (fresh(), 0));
        let mut keep = |e: &Elab, steps: usize| kept::keep(e, &name, m, base.as_deref(), steps);
        match e.preload(&name, m, from, &mut keep) {
            Some(_) => {
                // The module is elaborated over what its imports left.
                e.release_metas();
                if std::env::var_os("CHECKERS_ELAB_ROUNDTRIP").is_some() {
                    if let Some(back) = kept::round_trip(&e) {
                        e = back;
                    }
                }
                e
            }
            // An import cycle through the module: checked as before.
            None => fresh(),
        }
    };
    if is_std && e.modules.contains_key(&name) {
        e.release_metas();
        return e;
    }
    // A program of tests (§17) is made of `std.testing` too.
    if TESTING.with(|t| t.get()) {
        e.load_stdlib("std.testing");
    }
    e.sources.insert(name.clone(), SourceFile::new(file.name.clone(), file.text.clone()));
    e.elab_module(&name, m, is_std);
    // Checks and proofs read the state, and make no unknowns of their own.
    e.release_metas();
    e
}

thread_local! {
    /// Whether the module is checked to build its tests (§17).
    static TESTING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `f`, checking modules to build their tests: `std.testing` is loaded
/// with each.
pub fn with_testing<T>(f: impl FnOnce() -> T) -> T {
    let was = TESTING.with(|t| t.replace(true));
    let r = f();
    TESTING.with(|t| t.set(was));
    r
}

/// A function sealed by another module (#537) that a term depends on, and
/// what the term calls to reach it (§6 rule 9): the function itself
/// (`None`), or the outermost class's function at a known instance whose
/// `transparent` instance function's body it is in.
pub struct Sealed {
    pub def: DefId,
    pub via: Option<Tm>,
    /// The class's function a call of which at a known instance is `def`:
    /// the prover is given its postconditions there too.
    pub class_fn: Option<DefId>,
}

/// The functions sealed by another module (#537) that `t` depends on: in
/// `t`, and in the bodies of the `transparent` instance functions of other
/// modules it calls (a class's function at a known instance), each once.
pub fn collect_sealed(t: &Tm, g: &Globals, cur: &str, out: &mut Vec<Sealed>) {
    sealed_in(t, g, cur, None, out, &mut Vec::new());
}

/// `collect_sealed` under `via`, with the transparent instance functions
/// whose bodies were looked into.
fn sealed_in(t: &Tm, g: &Globals, cur: &str, via: Option<&Tm>, out: &mut Vec<Sealed>, seen: &mut Vec<DefId>) {
    let push = |d: DefId, class_fn: Option<DefId>, out: &mut Vec<Sealed>| {
        if !out.iter().any(|s| s.def == d) {
            out.push(Sealed { def: d, via: via.cloned(), class_fn });
        }
    };
    if let Tm::Def(d) = t {
        let info = &g.defs[d.0 as usize];
        if info.sealed && *info.module != *cur {
            push(*d, None, out);
        }
    }
    // A class's function at a known instance is that instance's function,
    // which may be sealed (#249).
    if matches!(t, Tm::App(..)) {
        if let Some(direct) = crate::native::ir::known_instance(g, t) {
            if let (Tm::Def(f), _) = direct.spine() {
                let info = &g.defs[f.0 as usize];
                if info.sealed && *info.module != *cur {
                    let class_fn = match t.head() {
                        Tm::Def(c) => Some(*c),
                        _ => None,
                    };
                    push(*f, class_fn, out);
                } else if !info.sealed && *info.module != *cur {
                    // A `transparent` one's body: what it calls of its
                    // module may be sealed (#246), reached through this call.
                    if let (Some(b), false) = (&info.body, seen.contains(f)) {
                        seen.push(*f);
                        sealed_in(b, g, cur, Some(via.unwrap_or(t)), out, seen);
                    }
                }
            }
        }
    }
    t.each_sub(|x, _| sealed_in(x, g, cur, via, out, seen));
}

/// The levels of the locals `t` mentions (for termination, #641).
pub(super) fn free_levels_pub(t: &Tm, lvl: usize, depth: usize, out: &mut Vec<usize>) {
    free_levels(t, lvl, depth, out)
}

/// The levels of the locals `t` mentions; `t` is under `depth` binders of
/// its own, at level `lvl`.
fn free_levels(t: &Tm, lvl: usize, depth: usize, out: &mut Vec<usize>) {
    match t {
        Tm::Var(i) => {
            if *i >= depth && *i - depth < lvl {
                out.push(lvl - 1 - (*i - depth));
            }
        }
        _ => t.each_sub(|x, n| free_levels(x, lvl, depth + n, out)),
    }
}

/// `text` with each whole word that `names` maps replaced: identifiers,
/// not parts of them, and nothing inside a string literal.
/// The source text at `span`: one line with its whitespace collapsed, or,
/// with `lines`, its lines as written (less the first's indentation), when
/// it has several.
pub fn source_text(src: &str, span: Span, lines: bool) -> String {
    let Some(t) = src.get(span.start as usize..span.end as usize) else { return String::new() };
    if !lines || !t.contains('\n') {
        return t.split_whitespace().collect::<Vec<_>>().join(" ");
    }
    let line_start = src[..span.start as usize].rfind('\n').map_or(0, |i| i + 1);
    let col = src[line_start..span.start as usize].chars().count();
    let mut out: Vec<&str> = Vec::new();
    for (k, l) in t.lines().enumerate() {
        let l = l.trim_end();
        if l.trim().is_empty() {
            continue;
        }
        let lead = l.len() - l.trim_start().len();
        out.push(if k == 0 { l } else { &l[lead.min(col)..] });
    }
    out.join("\n")
}

/// Is `e` a layout block, or one of its branches: written on several lines
/// whose breaks are part of it?
pub fn has_block(e: &crate::syntax::ast::Expr) -> bool {
    use crate::syntax::ast::ExprKind;
    match &e.kind {
        ExprKind::Match(..) | ExprKind::Block(_) | ExprKind::Do(_) | ExprKind::When(_) => true,
        ExprKind::If(_, t, f) => has_block(t) || has_block(f),
        _ => false,
    }
}

/// A predicate's text for a one-line message: its first line, with `…` for
/// the rest of a block.
pub fn first_line(text: &Text) -> Text {
    match text.find('\n') {
        Some(i) => text!("{} …", text.part(..i)),
        None => text.clone(),
    }
}

/// Does a term mention a metavariable?
pub(crate) fn has_meta(t: &Tm) -> bool {
    matches!(t, Tm::Meta(_)) || t.any_sub(|x, _| has_meta(x))
}

/// A function type used exactly once (`own (a -> b)`, §8.4), with each
/// arrow after the first that is written with it: `own (a -> b -> c)`.
pub fn once_fn(t: &Tm) -> Tm {
    match t {
        Tm::Pi(x, m, Icit::Expl, a, b, _) => Tm::Pi(x.clone(), *m, Icit::Expl, a.clone(), Rc::new(once_fn(b)), Arrow::Once),
        other => other.clone(),
    }
}

/// Whether `t`, a term at level `at`, is a parameter of the current
/// function declared without `own`, or a part of one: a field read of it,
/// a part a `match` on it takes, a `let` of either.
fn part_of_plain_param(cx: &Cx, t: &Tm, at: usize) -> bool {
    match t {
        Tm::Var(i) => {
            let Some(l) = at.checked_sub(1 + i) else { return false };
            let local = &cx.locals[l];
            if local.mult != Mult::Many {
                return false;
            }
            match (&local.part_of, &local.def) {
                (Some(whole), _) => part_of_plain_param(cx, whole, l),
                (None, _) if local.bound => local.param.is_some(),
                (None, Some(def)) => part_of_plain_param(cx, def, l),
                (None, None) => false,
            }
        }
        Tm::Field(x, ..) => part_of_plain_param(cx, x, at),
        _ => false,
    }
}

/// A literal whose type a module of the standard library declares (§6 rule 13).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LitKind {
    /// `"…"`: `std.string`'s `String`.
    Str,
    /// `b"…"`: `std.collection.array`'s `Bytes`.
    Bytes,
    /// `[…]`: `std.collection.list`'s `List`.
    List,
    /// `c'…'`: `std.core`'s `Char`.
    Char,
    /// `'…'`: `std.core`'s `U8`.
    Byte,
}

impl LitKind {
    /// What it is, as a diagnostic says it; its type's name; the module declaring it.
    pub fn parts(self) -> (&'static str, &'static str, &'static str) {
        match self {
            LitKind::Str => ("a string literal", "String", "std.string"),
            LitKind::Bytes => ("a byte-string literal", "Bytes", "std.collection.array"),
            LitKind::List => ("a list literal", "List", "std.collection.list"),
            LitKind::Char => ("a character literal", "Char", "std.core"),
            LitKind::Byte => ("a byte literal", "U8", "std.core"),
        }
    }
}
