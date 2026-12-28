//! Specialization by dictionary and by function (SPEC §14): an optimization over core
//! terms, applied as `ir::Compiler` erases a call. A call of a definition's
//! function that passes a known instance's dictionary (built by an
//! instance, maybe from other known instances through its context: `Ord
//! (List Int)` from `Ord Int`), with no variables in it, calls a copy of
//! the function in which that parameter is that dictionary. The copy's
//! class functions are then at a known instance, so `ir` calls the
//! instance's functions directly, and its own calls passing the dictionary
//! on are specialized in turn. The call's closed erased arguments (types,
//! proofs) are put into the copy too, so that a dictionary built from them
//! inside it has no variables either.
//!
//! The copy doesn't take the parameters put into it (unless it uses one as
//! a value, `keeps`, or that would leave it none), and a call doesn't pass
//! them: a type or a dictionary put in costs nothing at run time. Building
//! a dictionary computes nothing but the dictionary, so the copy gives
//! exactly the results, failures and effects of the call it replaces. A
//! runtime error in it names the function it copies.
//!
//! A call passing a known function (`known_fn`: a lambda, or a definition's
//! function applied to fewer arguments than it takes, each computing
//! nothing) gets a copy in the same way, in which that parameter is the
//! function: its calls there are direct calls (a lambda applied is compiled
//! as `let`s), whose results come back as their parts (`unbox`), and its
//! calls passing it on are specialized in turn. The function's free
//! variables become parameters of the copy, after the arguments it is made
//! for, and the call passes them; so one copy serves every call passing
//! the same function, and recursion passing it on (`fix`'s `self`) reuses
//! it. A lambda's body is marked as code of the definition it is written
//! in (`AT`), so that a runtime error in it names that definition wherever
//! its code is copied. A `let` or a lambda's parameter bound to a known
//! function stays known (`known`): `ir` calls the function where the
//! variable is called and makes the copy for it where it is passed, and
//! uses the variable, its one closure, anywhere else. A copy keeps a
//! parameter it uses as a value in that way too (`keeps`): the call
//! passes the closure as well. Such a variable inside a function put into
//! a copy is replaced by its function unless the copy uses it as a value
//! (`settle`), so the caller isn't made to build its closure.
//!
//! A literal or a value known at compile time (§8.9) passed to a function
//! is put into a copy too, so the code using it is computed when compiling
//! (`fold`). That is done where the call is folded (`specialize_folded`),
//! so an argument that becomes static data only once the code around it
//! is folded (`len [1, 2, 3]`) is put in as a literal is, into
//! the same copy. The copy is the callee's erased code with the static
//! arguments put in (`Body::Folded`), inlined and folded in turn like any
//! other definition's, so a call in it passing such a value on gets its
//! copy as well: specialization and folding reach a fixed point, within
//! the recursion rule below.
//!
//! **Recursion (`ends`).** One copy is made per function and arguments
//! put into it (memoized, so recursion passing the same values on reuses
//! the copy), with no limit on their size or number. A copy is made in
//! the code of a definition or copy (its `parent`), so each has a chain
//! of copies that led to it. A call whose function has a copy in that
//! chain is a step of recursion, however it is reached (directly, through
//! other functions, or through a function passed along). It gets a copy
//! of its own only if the values put in show that the recursion ends
//! (`ends`): where the function has a `decreasing` measure (§5.3) that
//! the values known in both copies compute, that measure is smaller than
//! at the nearest such copy; otherwise each value known in the new copy
//! was known there too, none is larger (`magnitude`: a number's distance
//! from zero, any other value's parts), and one is smaller. Both orders
//! have no infinite descending chain, and a chain of copies of one
//! function can only change from the first to the second once, so every
//! chain of copies is finite, and so is their tree: unrolling ends.
//! `power 3 x` (`decreasing n`) unrolls to three multiplications; a call
//! whose known value grows at each step (`walk (k + 1) src (i + 1)`,
//! where the recursion ends on `i`, a value known only at run time) calls
//! the general function, a loop. A copy for a known instance's dictionary
//! or a known function (`Body::Term`) is made at a step of recursion only
//! if it is the same copy (memoized): those values don't end recursion.
//! The values known in a copy include those put into the variables of a
//! function put into a copy (`captured`), compared only with the same
//! variable's in the same copy. A copy made for a known function, called
//! with static data that gets no copy of its own, runs its code in place
//! of the call in a release build (`runs_in_place`), so the data reaches
//! the calls in it of the function it was made for, whose copies decide
//! the recursion: a call of the copy of `bind` made in `count` for
//! `act = print_line "step" term` and a continuation calling `count (n -
//! 1) term`, in the copy of `bind` made for `main`'s continuation, is a
//! step of `bind`'s recursion; in place, it calls `count 2 term`, a step
//! of `count`'s.
//!
//! The function of a lambda known when compiling, with the values it
//! captured put in, is on the chain too (`Specs::lambda`). One is made
//! unless the values grew: none is smaller than in an earlier one of the
//! same lambda in the chain, and one is larger. So a dictionary whose
//! function gives an ever larger one is read when the program runs.
//!
//! A release build also unrolls only a linear recursion, and only where
//! it pays (§8.9 *Unrolling*): `linear_only` writes the steps of a
//! recursion that some path through a function's folded code steps twice
//! as calls of the general function, and a copy made at a step whose
//! folded code is the general function's, folded and given the values, is
//! that function's call (`lower::Lowerer::pays`).
//! `CHECKERS_NO_SPEC=1` turns specialization off, to measure it.

use crate::core::{max_var, DefId, Globals, Mult, Tm};
use crate::native::ir::Ir;
use crate::native::lower::LamCode;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

/// In a development build (§8.9 *Code size*), the largest argument put
/// into a copy: nodes of its term. A dictionary growing at each call
/// (polymorphic recursion) stops being specialized.
pub const MAX_ARG: usize = 64;

/// In a development build, how many copies deep copies are made.
pub const MAX_DEPTH: usize = 16;

/// In a development build, the most copies in a program.
pub const MAX_COPIES: usize = 4096;

thread_local! {
    static STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// One step of deciding copies: a copy looked at on another's chain, or
/// among the copies one copies (`CHECKERS_SPEC_STEPS`, so a test can see
/// the work grow faster than the copies without timing it).
fn step() {
    STEPS.with(|s| s.set(s.get() + 1));
}

/// The steps taken on this thread so far.
pub fn steps() -> u64 {
    STEPS.with(|s| s.get())
}

/// A function's copy: the function, its body with the arguments put in,
/// and the definition or copy whose code made it.
#[derive(Clone)]
pub struct Copy {
    pub of: DefId,
    pub body: Body,
    pub parent: Option<u32>,
    /// The arguments put in, as `ckc stage` shows them (`power[n = 2]`).
    pub label: String,
    /// For each parameter of the copy, the binder of `of` it is, or for a
    /// variable of a function put in, `captured`'s (`None`: unknown).
    pub binders: Vec<Option<usize>>,
    /// The definition a runtime error in its code names: `of`, unless that
    /// is private to another package than the program's (`report`).
    pub owner: Option<DefId>,
    /// Whether it is made for a known function (`Body::Term`): a call of it
    /// passing static data that gets no copy of its own runs its code in
    /// place (`runs_in_place`).
    pub for_fn: bool,
    /// Its chain: the copy, then the copy or definition whose code made it
    /// (`parent`), and so on; as `Specs::nearest` and `Specs::chain_len`
    /// ask about it.
    pub lineage: Lineage,
}

/// What a copy's chain holds: how many it is, and for each function, the
/// nearest copy of it. Each copy's shares its parent's, so making a copy
/// and asking about its chain take time in proportion to the logarithm of
/// the copies, not to how deep the copy is: a chain of copies one inside
/// the next, as unrolling makes, is made in time proportional to it.
#[derive(Clone, Default)]
pub struct Lineage {
    /// How many functions it is: a lambda's code (`Body::Lambda`) is not
    /// one more.
    len: usize,
    nearest: crate::pmap::PMap<u32, u32>,
    /// The least sizes of the values put into each lambda's code
    /// (`Specs::lam_codes`), in the copies of it (`Specs::lambda`).
    lams: crate::pmap::PMap<u32, Arc<Vec<Sizes>>>,
}

/// A copy's code.
#[derive(Clone)]
pub enum Body {
    /// A core term, compiled as the function's body is: made where a call
    /// is erased.
    Term(Tm),
    /// Erased code: that of definition `from` (a copy itself, maybe) with
    /// the static data `put` (one per parameter, `None` for those the copy
    /// takes) in place of its parameters, made where a call is folded.
    Folded { from: u32, put: Vec<Option<Arc<Ir>>>, code: Arc<Ir> },
    /// The function of a lambda known when compiling, with the values it
    /// captured put into its code (`Specs::lambda`).
    /// No code names it as a definition: it is on the chain of the copies
    /// made in its code.
    Lambda,
}

/// The binder (`Copy::binders`) of variable `j` of the functions put into
/// copy `copy` (`Body::Term`): past every binder of a function, so that a
/// value known for it is compared (`ends`) only with the values known for
/// the same variable of the same copy.
pub fn captured(copy: u32, j: usize) -> usize {
    (1 << 40) + ((copy as usize) << 16) + j
}

/// The copies made so far; copy `i` is definition `base + i`.
pub struct Specs {
    pub base: u32,
    memo: HashMap<String, u32>,
    pub copies: Vec<Copy>,
    /// Each lambda's code copied (`Body::Lambda`), numbered.
    lam_codes: HashMap<Arc<LamCode>, u32>,
    /// How many of `copies` are lambdas'.
    lams: usize,
    /// Whether a function's parameter is used as a value (`kept`).
    kept: HashMap<(u32, usize), bool>,
    /// How many parameters each definition's native function takes
    /// (`arity`), as found so far.
    arities: HashMap<u32, Option<usize>>,
    /// Whether copies are made for literals and known values (§8.9): for a
    /// program's code, not for code compiled to run when compiling.
    pub for_values: bool,
    /// Whether copies get their labels (`Copy::label`): for `ckc stage`.
    pub labels: bool,
    /// Whether copies are limited (`MAX_ARG`, `MAX_DEPTH`, `MAX_COPIES`): in
    /// a development build, so it stays fast; a release build has none.
    pub limited: bool,
    /// A mirror of another program's copies (`mirror`): it makes none of
    /// its own, so their numbers stay the other program's.
    pub frozen: bool,
    /// The definitions no runtime error names (`Globals::hidden`), as the
    /// program was when this table was made.
    hidden: std::collections::HashSet<u32>,
}

impl Specs {
    pub fn new(base: u32, hidden: std::collections::HashSet<u32>) -> Specs {
        Specs {
            base,
            memo: HashMap::new(),
            copies: Vec::new(),
            lam_codes: HashMap::new(),
            lams: 0,
            kept: HashMap::new(),
            arities: HashMap::new(),
            for_values: false,
            labels: false,
            limited: true,
            frozen: false,
            hidden,
        }
    }

    /// The copy definition `d` is, if it is one.
    pub fn copy(&self, d: u32) -> Option<&Copy> {
        d.checked_sub(self.base).and_then(|i| self.copies.get(i as usize))
    }

    /// The chain (`Copy::lineage`) of code `parent`.
    fn chain(&self, parent: Option<u32>) -> Lineage {
        match parent {
            None => Lineage::default(),
            Some(p) => self.copy(p).map_or_else(|| Lineage { len: 1, ..Lineage::default() }, |c| c.lineage.clone()),
        }
    }

    /// The chain of a copy `id` of `of` made in the code of `parent`.
    fn lineage(&self, id: u32, of: DefId, parent: Option<u32>) -> Lineage {
        let mut l = self.chain(parent);
        l.len += 1;
        l.nearest.insert(of.0, id);
        l
    }

    /// The nearest copy of definition `of` on the chain of `d` (`Copy::lineage`),
    /// `d` itself included.
    pub fn nearest(&self, d: u32, of: u32) -> Option<u32> {
        step();
        self.copy(d).and_then(|c| c.lineage.nearest.get(&of).copied())
    }

    /// How many the chain of `d` is (`Copy::lineage`): 1 for a definition.
    fn chain_len(&self, d: u32) -> usize {
        step();
        self.copy(d).map_or(1, |c| c.lineage.len)
    }

    /// The copy of a lambda's `code` with the values `caps` it captured put
    /// in, found in the code of `here`; its code is `owner`'s. `None` where
    /// the values grew from those of a copy of that code in the chain of
    /// `here` (`grew`): they are then read when the program runs. The caller
    /// keeps one per code and values, so a chain has no two alike.
    ///
    /// So a chain has finitely many copies of each lambda's code: of
    /// infinitely many, there would be infinitely many each at least as
    /// large in every value as the one before (Dickson's lemma), so of one
    /// size, as none grew; but only finitely many values are of one size
    /// (`magnitude`). It has finitely many of each function too (`ends`), a
    /// program has finitely many functions and lambdas, and each copy's
    /// code leads to finitely many others, so the tree of copies is finite.
    /// A lambda's code comes from a definition's (`eval::lam_code`), never
    /// with values put in, so that there are finitely many.
    pub fn lambda(&mut self, here: u32, code: &Arc<LamCode>, caps: &[Arc<Ir>], owner: Option<DefId>) -> Option<u32> {
        let next = self.lam_codes.len() as u32;
        let k = *self.lam_codes.entry(code.clone()).or_insert(next);
        let mut lineage = self.chain(Some(here));
        let sizes: Sizes = caps.iter().map(|c| magnitude(c)).collect();
        // The least of the sizes before: one that grew from any grew from
        // one of these.
        let mut least: Vec<Sizes> = Vec::new();
        for before in lineage.lams.get(&k).into_iter().flat_map(|l| l.iter()) {
            step();
            if grew(before, &sizes) {
                return None;
            }
            if !grew(&sizes, before) {
                least.push(before.clone());
            }
        }
        least.push(sizes);
        lineage.lams.insert(k, Arc::new(least));
        let id = self.base + self.copies.len() as u32;
        let of = owner.unwrap_or(DefId(crate::native::lower::NO_OWNER));
        self.copies.push(Copy { of, body: Body::Lambda, parent: Some(here), label: String::new(), binders: Vec::new(), owner, for_fn: false, lineage });
        self.lams += 1;
        Some(id)
    }

    /// Take on the copies of `other` made since the last call: this
    /// table's become a frozen mirror of its.
    pub fn mirror(&mut self, other: &Specs) {
        self.frozen = true;
        self.copies.extend(other.copies[self.copies.len().min(other.copies.len())..].iter().cloned());
    }

    /// The definition whose code `d` is: itself, or the one it copies.
    pub fn origin(&self, d: u32) -> u32 {
        self.copy(d).map_or(d, |c| c.of.0)
    }

    /// The definition a runtime error in `d`'s code names (`None`: no
    /// definition's, as in a closed lemma, or a constant no runtime error names,
    /// which `report` doesn't copy).
    pub fn owner(&self, d: u32) -> Option<DefId> {
        match self.copy(d) {
            Some(c) => c.owner,
            None => (!self.hidden(DefId(d))).then_some(DefId(d)),
        }
    }

    /// Whether `d` is private to another package than the program's, so
    /// that no runtime error names it (§6 rule 9).
    pub fn hidden(&self, d: DefId) -> bool {
        self.hidden.contains(&d.0)
    }
}

/// The function to call for `f` in code whose runtime errors name `owner`:
/// `f`, or if `f` is private to another package than the program's (§6
/// rule 9), its copy whose own runtime errors name `owner` too. In the
/// copy, `f`'s calls of such functions call their copies for `owner` in
/// turn, and its lambdas, and functions put into copies made in it, are
/// code of `owner` (`ir::Compiler::owner`). So a runtime error names the
/// function the program can refer to whose call led to it: the one its
/// own code called, of the package `f` is in. One copy per function and
/// owner (memoized): recursion uses the copy.
pub fn report(g: &Globals, cx: SpecCx, owner: Option<DefId>, f: DefId) -> DefId {
    let mut t = cx.table.borrow_mut();
    if !t.hidden(f) || t.frozen {
        return f;
    }
    let key = format!("report|{}|{:?}", f.0, owner.map(|o| o.0));
    if let Some(id) = t.memo.get(&key) {
        return DefId(*id);
    }
    // A builtin has no code of its own: its errors name its caller already.
    let Some(body) = crate::native::ir::body_of(g, f) else { return f };
    let mut n = 0;
    let mut b = &body;
    while let Tm::Lam(_, _, _, x) = b {
        n += 1;
        b = x;
    }
    // A constant is computed once, so it isn't copied: no runtime error
    // in its code names a function (`Specs::owner`).
    if n == 0 {
        return f;
    }
    let id = t.base + t.copies.len() as u32;
    let lineage = t.lineage(id, f, cx.here);
    t.copies.push(Copy { of: f, body: Body::Term(body), parent: cx.here, label: String::new(), binders: (0..n).map(Some).collect(), owner, for_fn: false, lineage });
    t.memo.insert(key, id);
    DefId(id)
}

/// Where a `Compiler` makes copies: the table, and the definition or
/// copy whose code is being compiled (none: code of no definition).
#[derive(Clone, Copy)]
pub struct SpecCx<'a> {
    pub table: &'a std::cell::RefCell<Specs>,
    pub here: Option<u32>,
}

/// A closed type whose arrays are packed (`Bytes`'s `U8`): code indexing
/// an array of it reads the element in place at that layout, rather than
/// asking the array's header, so a function given it gets a copy.
fn packed_type(g: &Globals, t: &Tm) -> bool {
    crate::core::layout_of(g, &crate::core::eval(g, &Default::default(), t)).is_ok_and(|l| l != checkers_rt::array::Layout::Words as u8)
}

/// A dictionary built by instances' functions from types and other such
/// dictionaries, with no variables: a known instance's.
fn closed_dict(g: &Globals, t: &Tm) -> bool {
    fn known(g: &Globals, t: &Tm) -> bool {
        match t.spine() {
            (Tm::Def(b), args) if g.well_known.dict_fns.contains(b) => {
                let mut built = g.defs.get(b.0 as usize).and_then(|i| i.body.as_ref());
                args.iter().all(|a| match built {
                    Some(Tm::Lam(_, m, _, x)) => {
                        built = Some(x);
                        *m == Mult::Zero || known(g, a)
                    }
                    _ => false,
                })
            }
            _ => false,
        }
    }
    max_var(t).is_none() && known(g, t)
}

/// A call's copy: the copy, which arguments it has put in (passed as
/// nothing), which of those it doesn't take (not passed), and the
/// variables of the functions put in, passed to it as parameters of their
/// own after the first `at` arguments.
pub struct Spec {
    pub id: DefId,
    pub put: Vec<bool>,
    pub gone: Vec<bool>,
    pub at: usize,
    pub caps: Vec<usize>,
}

/// The name of the `let` marking code of definition `d` (its value,
/// `Tm::Def(d)`, or `Tm::Error` for none) put into another's copy: a
/// lambda's body, so that a runtime error in it names `d` (`ir`).
pub const AT: &str = "\u{0}at";

/// The marked code: `Some(o)` if `t` is a marker `let`, with its body.
pub fn marked(t: &Tm) -> Option<(Option<DefId>, &Tm)> {
    match t {
        Tm::Let(x, Mult::Zero, _, v, b) if &**x == AT => Some((if let Tm::Def(d) = **v { Some(d) } else { None }, b)),
        _ => None,
    }
}

/// The name of the `let` marking a variable bound to a known function:
/// its type is the variable, its value the function (`ir`).
pub const KNOWN: &str = "\u{0}known";

/// Variable `v`, bound to the known function `f`: a call of it calls `f`
/// directly, and a copy is made for `f` where it is passed (`ir`); any
/// other use is the variable, so the closure it holds is built once.
pub fn known(v: Tm, f: Tm) -> Tm {
    Tm::Let(KNOWN.into(), Mult::Zero, Rc::new(v), Rc::new(f), Rc::new(Tm::Error))
}

/// The variable and the function, if `t` is a variable bound to a known
/// function.
pub fn known_var(t: &Tm) -> Option<(&Tm, &Tm)> {
    match t {
        Tm::Let(x, Mult::Zero, v, f, _) if &**x == KNOWN => Some((v, f)),
        _ => None,
    }
}

/// The functions known to be bound to the variables of code being
/// compiled (`ir`): one entry per binder, innermost first. Extending it
/// shares what is there, so code of n nested `let`s is compiled in time
/// and memory in proportion to n.
pub type Fns = crate::pvec::PVec<Option<Rc<Bound>>>;

/// A variable bound to a known function.
pub struct Bound {
    /// The function, over the variables outside the variable's binder.
    pub f: Tm,
    /// Whether the code compiled so far uses the variable itself, so its
    /// closure is built.
    pub used: std::cell::Cell<bool>,
}

/// `t`, under `depth` binders of code where `fns` is known, with each
/// variable bound to a known function marked as bound to it (`known`).
pub fn know(t: &Tm, fns: &Fns, depth: usize) -> Tm {
    match t {
        Tm::Var(v) if *v >= depth => match (v - depth).checked_add(1).and_then(|k| fns.len().checked_sub(k)).and_then(|l| fns.get(l)) {
            Some(Some(b)) => known(Tm::Var(*v), crate::core::rename_free(&b.f, 0, &|x| x + v + 1)),
            _ => t.clone(),
        },
        _ if known_var(t).is_some() => t.clone(),
        _ => t.map_sub(|x, n| know(x, fns, depth + n)),
    }
}

/// A known function with each lambda's body (under all its parameters)
/// marked as code of `owner`, unless it is marked already; and each
/// definition's function no runtime error names (`hidden`), so that the
/// copy calls that function's copy for `owner` (`report`), as the code
/// passing it would.
fn mark(t: &Tm, owner: Option<DefId>, hidden: &dyn Fn(DefId) -> bool) -> Tm {
    match t {
        Tm::Lam(..) => mark_body(t, owner),
        Tm::Def(d) if hidden(*d) => mark_body(t, owner),
        Tm::App(f, a, i, m, at) => Tm::App(Rc::new(mark(f, owner, hidden)), Rc::new(mark(a, owner, hidden)), *i, *m, *at),
        _ => t.clone(),
    }
}

fn mark_body(t: &Tm, owner: Option<DefId>) -> Tm {
    match t {
        Tm::Lam(x, m, i, b) => Tm::Lam(x.clone(), *m, *i, Rc::new(mark_body(b, owner))),
        _ if marked(t).is_some() => t.clone(),
        _ => Tm::Let(
            AT.into(),
            Mult::Zero,
            Rc::new(Tm::Error),
            Rc::new(owner.map_or(Tm::Error, Tm::Def)),
            Rc::new(crate::core::rename_free(t, 0, &|v| v + 1)),
        ),
    }
}

/// How many parameters `d`'s native function takes, if it is a function:
/// its erased code's lambdas, and in a program's code (`for_values`)
/// those of the function its body computes when computing that is cheap
/// (`inline::eta`), as native code takes them (a builtin: its
/// parameters). A call with fewer arguments computes nothing but a
/// closure. Erased here without specialization, which doesn't change what
/// code computes: so native code takes at least these.
pub fn arity(g: &Globals, cx: SpecCx, d: DefId) -> Option<usize> {
    if let Some(n) = cx.table.borrow().arities.get(&d.0) {
        return *n;
    }
    let Some(body) = crate::native::ir::body_of(g, d) else {
        let n = builtin_arity(g, d);
        cx.table.borrow_mut().arities.insert(d.0, n);
        return n;
    };
    let mut n = 0;
    let mut b = &body;
    while let Tm::Lam(_, _, _, x) = b {
        n += 1;
        b = x;
    }
    // Recursion asks for it again: the lambdas written, until it is known.
    cx.table.borrow_mut().arities.insert(d.0, (n > 0).then_some(n));
    let code = crate::native::ir::Compiler::new(g, Some(d)).definition(Some(d), &body);
    let more = if cx.table.borrow().for_values { crate::native::inline::eta(&code, &|f| arity(g, cx, DefId(f))) } else { None };
    let code = more.map_or(code, Arc::new);
    let n = Some(crate::native::lower::lams(&code).0).filter(|n| *n > 0);
    cx.table.borrow_mut().arities.insert(d.0, n);
    n
}

/// How many arguments builtin `d` takes, if it is a function implemented
/// in the runtime: all its parameters, and the world for one with an
/// effect.
fn builtin_arity(g: &Globals, d: DefId) -> Option<usize> {
    let info = g.defs.get(d.0 as usize)?;
    checkers_rt::builtins::symbol(&format!("{}.{}", info.module, info.name))?;
    let mut v = crate::core::eval(g, &crate::core::Env::new(), &info.ty);
    let mut k = 0;
    while let crate::core::Val::Pi(_, _, _, _, c, _) = crate::core::force(g, v.clone()) {
        v = crate::core::apply_closure(g, &c, crate::core::Val::var(k));
        k += 1;
    }
    // One with an effect takes the world too (§8.1).
    if matches!(crate::core::force(g, v), crate::core::Val::TyCon(t, _) if Some(t) == g.well_known.io) {
        k += 1;
    }
    (k > 0).then_some(k)
}

/// A known function: a lambda, or a definition's function applied to fewer
/// arguments than it takes, each a variable, a literal, an erased
/// argument, a known dictionary or a known function. Computing one
/// computes nothing but a closure.
pub fn known_fn(g: &Globals, cx: SpecCx, t: &Tm) -> bool {
    if let Some((_, f)) = known_var(t) {
        return known_fn(g, cx, f);
    }
    let mut args = Vec::new();
    let mut h = t;
    while let Tm::App(f, a, _, m, _) = h {
        args.push((a, *m));
        h = f;
    }
    // A definition's function marked as code of the one passing it (`mark`).
    let h = marked(h).map_or(h, |(_, x)| x);
    match h {
        Tm::Lam(..) => args.is_empty(),
        Tm::Def(d) if !g.well_known.dict_fns.contains(d) => {
            arity(g, cx, *d).is_some_and(|n| args.len() < n)
                && args.iter().all(|(a, m)| {
                    *m == Mult::Zero
                        || crate::native::ir::inert(g, a)
                        || crate::native::ir::known_dict(g, a)
                        || known_fn(g, cx, a)
                })
        }
        _ => false,
    }
}

/// Nodes of `t`, counting up to `limit + 1`. A variable bound to a known
/// function counts as the function, which its calls are.
fn size(t: &Tm, limit: usize) -> usize {
    if let Some((_, f)) = known_var(t) {
        return size(f, limit);
    }
    let mut n = 1;
    t.any_sub(|x, _| {
        n += size(x, limit - n.min(limit));
        n > limit
    });
    n
}

/// Whether `t` is marked for the known functions bound to its variables
/// all at once (`ir`'s `know`), rather than as its parts are compiled: the
/// same marks, at once only for a small term, so a large one isn't walked
/// again for each part.
pub fn small(t: &Tm) -> bool {
    const AT_ONCE: usize = 64;
    size(t, AT_ONCE) <= AT_ONCE
}

/// A known function, which may be put into a copy or a `let`'s body.
pub fn small_fn(g: &Globals, cx: SpecCx, t: &Tm) -> bool {
    known_fn(g, cx, known_var(t).map_or(t, |(_, f)| f))
}

fn off() -> bool {
    static OFF: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *OFF.get_or_init(|| std::env::var_os("CHECKERS_NO_SPEC").is_some())
}

/// Whether known functions are substituted for the variables bound to
/// them (`ir`): with specialization, so that they stay known.
pub fn substitutes_fns() -> bool {
    !off()
}

/// The free variables of `t`, each once, in the order they occur.
fn free_in_order(t: &Tm, depth: usize, out: &mut Vec<usize>) {
    match t {
        Tm::Var(v) if *v >= depth => {
            if !out.contains(&(v - depth)) {
                out.push(v - depth);
            }
        }
        _ => t.each_sub(|x, n| free_in_order(x, depth + n, out)),
    }
}

/// The copy of `f` to call with `args` (each with its multiplicity), if
/// one passes a known instance's dictionary or a known function, in code
/// of `owner`. A literal or a known value is put in where the call is
/// folded (`specialize_folded`), with the values folding finds.
pub fn specialize(g: &Globals, cx: SpecCx, owner: Option<DefId>, f: DefId, args: &[(&Rc<Tm>, Mult)]) -> Option<Spec> {
    if off() || cx.table.borrow().frozen {
        return None;
    }
    let wk = &g.well_known;
    // A class's function at a known instance is a direct call already
    // (`ir`); an instance's dictionary is only built.
    if wk.class_fns.contains(&f) || wk.dict_fns.contains(&f) {
        return None;
    }
    let fun = |a: &Tm| small_fn(g, cx, a);
    // Which parameters are types (the rest of the erased ones are proofs,
    // never evaluated here).
    let mut types = Vec::new();
    let mut ty = g.defs.get(f.0 as usize).map(|i| &i.ty);
    while let Some(Tm::Pi(_, _, _, dom, cod, _)) = ty {
        let env = (0..types.len()).map(crate::core::Val::var).collect();
        types.push(matches!(crate::core::force_meta(g, crate::core::eval(g, &env, dom)), crate::core::Val::Univ(_)));
        ty = Some(cod);
    }
    let packed = |j: usize, a: &Tm| types.get(j) == Some(&true) && max_var(a).is_none() && packed_type(g, a);
    if !args.iter().enumerate().any(|(j, (a, m))| if *m == Mult::Zero { packed(j, a) } else { closed_dict(g, a) || fun(a) }) {
        return None;
    }
    let body = crate::native::ir::body_of(g, f)?;
    let mut n = 0;
    let mut b = &body;
    while let Tm::Lam(_, _, _, x) = b {
        n += 1;
        b = x;
    }
    let k = n.min(args.len());
    // A function's variables become the copy's parameters after the first
    // `k`: `caps`, the caller's variables, in the order they occur.
    // A function the copy uses as a value is passed to it too (`keeps`).
    let mut caps = Vec::new();
    let mut kept = vec![false; k];
    let mut pick: Vec<Option<Tm>> = args[..k]
        .iter()
        .enumerate()
        .map(|(j, (a, m))| match m {
            Mult::Zero => max_var(a).is_none().then(|| (***a).clone()),
            _ if closed_dict(g, a) => Some((***a).clone()),
            _ if fun(a) => {
                let a = settle(g, cx, known_var(a).map_or(&***a, |(_, f)| f));
                let a = &a;
                free_in_order(a, 0, &mut caps);
                kept[j] = keeps(g, cx, f, j);
                Some(mark(a, owner, &|d| cx.table.borrow().hidden(d)))
            }
            _ => None,
        })
        .collect();
    if !pick.iter().zip(args).enumerate().any(|(j, (p, (a, m)))| p.is_some() && (*m != Mult::Zero || packed(j, a))) {
        return None;
    }
    // Cap `j` is variable `m - 1 - j` under the copy's `m` parameters for them.
    let m = caps.len();
    for p in pick.iter_mut().flatten() {
        *p = crate::core::rename_free(p, 0, &|v| m - 1 - caps.iter().position(|c| *c == v).unwrap_or(0));
    }
    // The copy doesn't take the parameters put into it (not kept), and the
    // call doesn't pass them; unless that would leave it no parameters,
    // which would make it a constant.
    let put: Vec<bool> = pick.iter().zip(&kept).map(|(p, kept)| p.is_some() && !kept).collect();
    let mut gone = put.clone();
    if m == 0 && n == k && gone.iter().all(|p| *p) {
        gone[k - 1] = false;
    }
    let mut t = cx.table.borrow_mut();
    // A function no runtime error names: a copy for each owner (`report`).
    let named = if t.hidden(f) { owner } else { Some(f) };
    let key = format!("{}|{}|{:?}|{:?}", f.0, m, pick, named.map(|o| o.0));
    let id = match t.memo.get(&key) {
        Some(id) => *id,
        None => {
            // A step of recursion passing other values: they don't end it.
            // A development build has its limits instead (§8.9 *Code size*).
            if !t.limited && cx.here.is_some_and(|h| t.nearest(h, f.0).is_some()) {
                return None;
            }
            let largest = pick.iter().flatten().map(|p| size(p, MAX_ARG)).max().unwrap_or(0);
            if t.past_limits(cx.here, largest) {
                return None;
            }
            let id = t.base + t.copies.len() as u32;
            let picked: Vec<Option<&Tm>> = pick.iter().map(Option::as_ref).collect();
            let label = if !t.labels {
                String::new()
            } else {
                let names = param_names(g, f);
                let shown: Vec<String> = pick
                    .iter()
                    .zip(args)
                    .enumerate()
                    .filter(|(_, (p, (_, m)))| p.is_some() && *m != Mult::Zero)
                    .map(|(j, (p, _))| {
                        let caps: Vec<crate::core::Name> = (0..m).map(|_| "_".into()).collect();
                        format!("{} = {}", names.get(j).map_or("_", |n| n.as_str()), crate::core::show(g, &caps[..], &unmarked(p.as_ref().expect("picked"))))
                    })
                    .collect();
                shown.join(", ")
            };
            // The parameters not put in, the variables' (`caps`), then those
            // after the first `k`.
            let binders = (0..k).filter(|j| !gone[*j]).map(Some).chain((0..m).map(|j| Some(captured(id, j)))).chain((k..n).map(Some)).collect();
            let for_fn = pick.iter().zip(args).any(|(p, (a, m))| p.is_some() && *m != Mult::Zero && !closed_dict(g, a));
            let lineage = t.lineage(id, f, cx.here);
            t.copies.push(Copy { of: f, body: Body::Term(put_in(&body, &picked, &kept, &gone, m)), parent: cx.here, label, binders, owner: named, for_fn, lineage });
            t.memo.insert(key, id);
            id
        }
    };
    Some(Spec { id: DefId(id), put, gone, at: k, caps })
}

/// Whether parameter `j` of `f`, given a known function, is used as a
/// value: anywhere but called or passed to a parameter of a definition's
/// function (whose copy is made for it) that is not used as a value in
/// turn. Then `f`'s copy keeps the parameter, the call passes the
/// function's closure, and the copy uses that closure wherever it uses the
/// function as a value, rather than building it again at each use.
fn keeps(g: &Globals, cx: SpecCx, f: DefId, j: usize) -> bool {
    if let Some(k) = cx.table.borrow().kept.get(&(f.0, j)) {
        return *k;
    }
    // Parameters the function is passed on to, each looked at once.
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![(f, j)];
    let mut kept = false;
    while let Some((h, i)) = todo.pop() {
        if !seen.insert((h, i)) {
            continue;
        }
        let Some(body) = crate::native::ir::body_of(g, h) else {
            kept = true;
            break;
        };
        let mut n = 0;
        let mut b = &body;
        while let Tm::Lam(_, _, _, x) = b {
            n += 1;
            b = x;
        }
        if i >= n || used_as_value(g, cx, b, n - 1 - i, &mut todo) {
            kept = true;
            break;
        }
    }
    cx.table.borrow_mut().kept.insert((f.0, j), kept);
    kept
}

/// A known function put into a copy, with each variable in it bound to a
/// known function (`known`) that it only calls or passes to parameters not
/// used as values replaced by that function: the copy needs no closure for
/// it, so the caller isn't made to keep one.
fn settle(g: &Globals, cx: SpecCx, t: &Tm) -> Tm {
    let un = |a: &Tm| known_var(a).map(|(_, f)| settle(g, cx, f));
    match t {
        Tm::App(..) => {
            let mut args = Vec::new();
            let mut h = t;
            while let Tm::App(f, a, i, m, _) = h {
                args.push((a, *i, *m));
                h = f;
            }
            args.reverse();
            let wk = &g.well_known;
            let callee = match h {
                Tm::Def(d) if !wk.class_fns.contains(d) && !wk.dict_fns.contains(d) => arity(g, cx, *d).map(|n| (*d, n)),
                _ => None,
            };
            let head = un(h).unwrap_or_else(|| settle(g, cx, h));
            args.iter().enumerate().fold(head, |c, (j, (a, i, m))| {
                let a = match callee {
                    Some((d, n)) if *m != Mult::Zero && j < n && known_var(a).is_some() && !keeps(g, cx, d, j) => un(a).unwrap_or(Tm::Error),
                    _ if known_var(a).is_some() => (***a).clone(),
                    _ => settle(g, cx, a),
                };
                Tm::App(Rc::new(c), Rc::new(a), *i, *m, crate::core::Pos::NONE)
            })
        }
        _ if known_var(t).is_some() => t.clone(),
        _ => t.map_sub(|x, _| settle(g, cx, x)),
    }
}

/// Whether variable `v` is used as a value in `t` (`keeps`); the
/// parameters it is passed to are added to `todo`.
fn used_as_value(g: &Globals, cx: SpecCx, t: &Tm, v: usize, todo: &mut Vec<(DefId, usize)>) -> bool {
    match t {
        Tm::Var(x) => *x == v,
        Tm::App(..) => {
            let mut args = Vec::new();
            let mut h = t;
            while let Tm::App(f, a, _, m, _) = h {
                args.push((a, *m));
                h = f;
            }
            args.reverse();
            // Called through the one field it is stored as: called.
            let h = crate::native::ir::stored(g, h);
            let wk = &g.well_known;
            let callee = match h {
                Tm::Def(d) if !wk.class_fns.contains(d) && !wk.dict_fns.contains(d) => arity(g, cx, *d).map(|n| (*d, n)),
                _ => None,
            };
            let is_v = |a: &Tm| matches!(a, Tm::Var(x) if *x == v);
            // A lambda applied binds its parameter to it: as a value.
            if matches!(h, Tm::Lam(..)) && args.iter().any(|(a, _)| is_v(a)) {
                return true;
            }
            if !is_v(h) && used_as_value(g, cx, h, v, todo) {
                return true;
            }
            args.iter().enumerate().any(|(j, (a, m))| match callee {
                _ if *m == Mult::Zero => false,
                Some((d, n)) if j < n && is_v(a) => {
                    todo.push((d, j));
                    false
                }
                _ => used_as_value(g, cx, a, v, todo),
            })
        }
        // An erased `let` (a type, a proof, `AT`) computes nothing.
        Tm::Let(_, Mult::Zero, _, _, b) => used_as_value(g, cx, b, v + 1, todo),
        // Another name for it.
        Tm::Let(_, _, _, x, b) if matches!(**x, Tm::Var(y) if y == v) => {
            used_as_value(g, cx, b, 0, todo) || used_as_value(g, cx, b, v + 1, todo)
        }
        _ => t.any_sub(|x, n| used_as_value(g, cx, x, v + n, todo)),
    }
}

/// `t`, a function's body, with its first `pick.len()` parameters' lambdas
/// left out where `put`, the picked parameters replaced by their
/// arguments, and `m` parameters for those arguments' variables after the
/// first parameters.
fn put_in(t: &Tm, pick: &[Option<&Tm>], kept: &[bool], put: &[bool], m: usize) -> Tm {
    let mut lams = Vec::new();
    let mut b = t;
    for _ in 0..pick.len() {
        let Tm::Lam(x, mu, ic, x_b) = b else { unreachable!("a copy is made for parameters the function takes") };
        lams.push((x.clone(), *mu, *ic));
        b = x_b;
    }
    // Where each of the first parameters is among those the copy takes.
    let mut at = Vec::new();
    let mut r = 0;
    for p in put {
        at.push((!p).then_some(r));
        r += usize::from(!p);
    }
    let body = (0..m).fold(replace(b, pick, kept, &at, r, m, 0), |b, _| Tm::Lam("cap".into(), Mult::Many, crate::core::Icit::Expl, Rc::new(b)));
    lams.into_iter().zip(put).rev().fold(body, |b, ((x, mu, ic), p)| if *p { b } else { Tm::Lam(x, mu, ic, Rc::new(b)) })
}

/// `t` without the marks of whose code it is (`AT`) and of variables bound
/// to known functions (`KNOWN`), as `ckc stage` shows it.
fn unmarked(t: &Tm) -> Tm {
    if let Some((_, f)) = known_var(t) {
        return unmarked(f);
    }
    if let Some((_, b)) = marked(t) {
        return crate::core::rename_free(&unmarked(b), 0, &|v| v - 1);
    }
    t.map_sub(|x, _| unmarked(x))
}

/// A kept parameter stays, marked as bound to its function (`known`).
/// Parameter `j` the copy takes is its `at[j]`th of `r`, before the `m`
/// parameters for the variables.
fn replace(t: &Tm, pick: &[Option<&Tm>], kept: &[bool], at: &[Option<usize>], r: usize, m: usize, depth: usize) -> Tm {
    let k = pick.len();
    match t {
        Tm::Var(v) if *v >= depth && v - depth < k => {
            let j = k - 1 - (v - depth);
            let var = || Tm::Var(depth + m + r - 1 - at[j].expect("a parameter the copy uses is one it takes"));
            match pick[j] {
                Some(c) if kept[j] => known(var(), crate::core::rename_free(c, 0, &|x| x + depth)),
                Some(c) => crate::core::rename_free(c, 0, &|x| x + depth),
                None => var(),
            }
        }
        Tm::Var(v) if *v >= depth => Tm::Var(v - k + r + m),
        _ => t.map_sub(|x, n| replace(x, pick, kept, at, r, m, depth + n)),
    }
}

/// A call folded (§8.9): of definition `h`, whose erased code is
/// `code[h]`, with `args`, some of them static data (`static_data`) and
/// some not, in code of definition or copy `here`. The copy of `h` with
/// that data put in, and the arguments the call then passes; `None` where
/// none is made (as for `specialize`, and for a step of recursion whose
/// values don't show that it ends, `ends`: it calls the general function
/// unless a copy for those values exists already). `measure` computes a
/// function's `decreasing` measure at the values known for its binders.
#[allow(clippy::too_many_arguments)]
pub fn specialize_folded(
    g: &Globals,
    table: &std::cell::RefCell<Specs>,
    code: &HashMap<u32, Arc<Ir>>,
    here: u32,
    h: u32,
    args: &[Arc<Ir>],
    static_data: &dyn Fn(&Ir) -> bool,
    key: &dyn Fn(&Ir) -> Option<String>,
    measure: &mut MeasureFn,
) -> Option<(DefId, Vec<Arc<Ir>>)> {
    let t = table.borrow();
    if off() || t.frozen || !t.for_values {
        return None;
    }
    let of = t.origin(h);
    let wk = &g.well_known;
    if wk.class_fns.contains(&DefId(of)) || wk.dict_fns.contains(&DefId(of)) {
        return None;
    }
    let body = code.get(&h)?;
    let mut n = 0;
    let mut b = &**body;
    while let Ir::Lam(_, x) = b {
        n += 1;
        b = x;
    }
    let k = n.min(args.len());
    // What is put in: static data, which a key names.
    let mut put: Vec<Option<(Arc<Ir>, String)>> =
        args[..k].iter().map(|a| static_data(a).then(|| key(a).map(|s| (a.clone(), s))).flatten()).chain((k..n).map(|_| None)).collect();
    if !put.iter().flatten().any(|(a, _)| !matches!(**a, Ir::Erased)) {
        return None;
    }
    // A copy that would take no parameters keeps the last, so that it stays
    // a function and isn't made a constant.
    if put.iter().all(Option::is_some) {
        put[n - 1] = None;
    }
    let from: Vec<Option<usize>> = match t.copy(h) {
        Some(c) => c.binders.clone(),
        None => (0..n).map(Some).collect(),
    };
    let memo_key = |put: &[Option<(Arc<Ir>, String)>]| {
        format!("folded|{h}|{}", put.iter().map(|p| p.as_ref().map_or("-", |(_, s)| s.as_str())).collect::<Vec<_>>().join("|"))
    };
    let rest =
        |put: &[Option<(Arc<Ir>, String)>]| args.iter().enumerate().filter(|(j, _)| *j >= k || put[*j].is_none()).map(|(_, a)| a.clone()).collect::<Vec<_>>();
    if let Some(id) = t.memo.get(&memo_key(&put)) {
        return Some((DefId(*id), rest(&put)));
    }
    // The values known for `of`'s binders in the copy: those of `h`, and
    // those put in now.
    let inherited = t.known_binders(h);
    let known_with = |put: &[Option<(Arc<Ir>, String)>]| {
        let mut known = inherited.clone();
        known.extend(put.iter().enumerate().filter_map(|(j, p)| Some((from.get(j).copied().flatten()?, p.as_ref()?.0.clone()))));
        known
    };
    let mut known = known_with(&put);
    // A step of recursion: the values must show that it ends. Where they
    // don't, the copy is made for those values unchanged from the copy
    // before, if that is fewer values than it has (`ends`).
    // A step of recursion, however it is reached (directly, through other
    // functions or copies of them): the chain has a copy of `of`.
    let before = t.nearest(here, of);
    // A development build doesn't unroll (§8.9 *Unrolling*): the step
    // calls the function, unless a copy for those values exists already.
    if t.limited && before.is_some() {
        return None;
    }
    let before = before.map(|c| t.known_binders(c));
    drop(t);
    if let Some(before) = before {
        if !ends(g, of, &before, &known, measure) {
            let same = |b: usize, v: &Ir| before.iter().any(|(x, w)| *x == b && key(w).is_some_and(|w| key(v).is_some_and(|v| v == w)));
            if !inherited.iter().all(|(b, v)| same(*b, v)) {
                return None;
            }
            for (j, p) in put.iter_mut().enumerate() {
                if p.as_ref().is_some_and(|(v, _)| !from.get(j).copied().flatten().is_some_and(|b| same(b, v))) {
                    *p = None;
                }
            }
            known = known_with(&put);
            let fewer = known.len() < before.len();
            if !fewer || !put.iter().flatten().any(|(a, _)| !matches!(**a, Ir::Erased)) {
                return None;
            }
            if let Some(id) = table.borrow().memo.get(&memo_key(&put)) {
                return Some((DefId(*id), rest(&put)));
            }
        }
    }
    let memo_key = memo_key(&put);
    let rest = rest(&put);
    let put: Vec<Option<Arc<Ir>>> = put.into_iter().map(|p| p.map(|(a, _)| a)).collect();
    let mut t = table.borrow_mut();
    let largest = put.iter().flatten().map(|a| ir_size(a, MAX_ARG)).max().unwrap_or(0);
    if t.past_limits(Some(here), largest) {
        return None;
    }
    let id = t.base + t.copies.len() as u32;
    let binders = (0..n).filter(|j| put[*j].is_none()).map(|j| from.get(j).copied().flatten()).collect();
    let label = if !t.labels {
        String::new()
    } else {
        let names = param_names(g, DefId(of));
        let mut shown: Vec<String> = t.copy(h).map(|c| c.label.clone()).into_iter().filter(|l| !l.is_empty()).collect();
        shown.extend(put.iter().enumerate().filter(|(_, p)| p.as_ref().is_some_and(|v| !matches!(**v, Ir::Erased))).map(|(j, p)| {
            let name = from.get(j).copied().flatten().and_then(|b| names.get(b)).map_or("_", |n| n.as_str());
            format!("{name} = {}", crate::native::ir::show_code(g, p.as_ref().expect("put in"), &mut Vec::new(), 0))
        }));
        shown.join(", ")
    };
    let code = Arc::new(put_in_code(body, &put));
    let owner = t.owner(h);
    let lineage = t.lineage(id, DefId(of), Some(here));
    t.copies.push(Copy { of: DefId(of), body: Body::Folded { from: h, put, code }, parent: Some(here), label, binders, owner, for_fn: false, lineage });
    t.memo.insert(memo_key, id);
    Some((DefId(id), rest))
}

/// Whether a call of `h` passing static data, in the code of `here`, that
/// gets no copy of its own (`specialize_folded`) runs `h`'s code in its
/// place, in a release build: where `h` is a copy made for a known function
/// (`bind` for `act = sum _ _ _`), so the static data reaches the calls in
/// it of the function put in (`sum 1 2 sched`), whose own copies then
/// decide how far the recursion unrolls. Never inside `h`'s own code: not
/// where `here` is `h` or a copy of it, nor inside code of `h` put in place
/// already (`active`), so this ends.
pub fn runs_in_place(table: &std::cell::RefCell<Specs>, here: u32, h: u32, active: &[u32]) -> bool {
    let t = table.borrow();
    if off() || t.frozen || !t.for_values || t.limited || active.contains(&h) || !t.copy(h).is_some_and(|c| c.for_fn) {
        return false;
    }
    let mut at = here;
    loop {
        step();
        if at == h {
            return false;
        }
        match t.copy(at) {
            Some(Copy { body: Body::Folded { from, .. }, .. }) => at = *from,
            _ => return true,
        }
    }
}

impl Specs {
    /// Whether a call of copy `c` (made where calls were folded) in the
    /// code of `here` is a step of recursion: `here`'s chain holds a copy
    /// of the function `c` copies (`specialize_folded`).
    pub fn step(&self, here: u32, c: u32) -> bool {
        matches!(self.copy(c), Some(Copy { body: Body::Folded { .. }, .. })) && {
            self.nearest(here, self.origin(c)).is_some()
        }
    }

    /// Whether copy `d` was made at a step of recursion (`step`).
    pub fn made_at_step(&self, d: u32) -> bool {
        self.copy(d).and_then(|c| c.parent).is_some_and(|p| self.step(p, d))
    }
}

/// `code`, the folded code of `here`, with each call of a copy that is a
/// step of a branching recursion written as the call of the general
/// function it replaces, the values put in passed again: a recursion of
/// which some path through `code` makes two or more steps (§8.9
/// *Unrolling*: only a linear recursion unrolls). `None` if there is none.
pub fn linear_only(code: &Ir, here: u32, specs: &Specs) -> Option<Ir> {
    let step = |c: u32| specs.step(here, c).then(|| specs.origin(c));
    let mut most = HashMap::new();
    steps_on_a_path(code, &step, &mut most);
    let branching: std::collections::HashSet<u32> = most.into_iter().filter(|(_, n)| *n >= 2).map(|(of, _)| of).collect();
    if branching.is_empty() {
        return None;
    }
    Some(general_calls(code, &|c| step(c).is_some_and(|of| branching.contains(&of)), specs))
}

/// The most steps of each recursion (`step` gives a call's) that one path
/// through `ir` makes, added to `out`: a `match`'s arms are paths of their
/// own, everything else (a lambda's body too) is on the path.
fn steps_on_a_path(ir: &Ir, step: &dyn Fn(u32) -> Option<u32>, out: &mut HashMap<u32, usize>) {
    match ir {
        Ir::Call(h, args) => {
            if let Ir::Global(c) = &**h {
                if let Some(of) = step(c.0) {
                    *out.entry(of).or_insert(0) += 1;
                }
            }
            steps_on_a_path(h, step, out);
            for a in args {
                steps_on_a_path(a, step, out);
            }
        }
        Ir::Case(s, c) => {
            steps_on_a_path(s, step, out);
            let mut most: HashMap<u32, usize> = HashMap::new();
            let arms = c.branches.iter().map(|(_, _, b)| b).chain(c.lits.iter().map(|(_, b)| b)).chain(c.default.iter());
            for arm in arms {
                let mut here = HashMap::new();
                steps_on_a_path(arm, step, &mut here);
                for (of, n) in here {
                    let m = most.entry(of).or_insert(0);
                    *m = (*m).max(n);
                }
            }
            for (of, n) in most {
                *out.entry(of).or_insert(0) += n;
            }
        }
        _ => {
            for (x, _) in ir.subterms() {
                steps_on_a_path(x, step, out);
            }
        }
    }
}

/// `ir` with each call of a copy `chosen` picks, given at least the
/// arguments it takes, written as the call of the general function it
/// replaces: past every copy made where calls were folded, the values put
/// in passed again.
fn general_calls(ir: &Ir, chosen: &dyn Fn(u32) -> bool, specs: &Specs) -> Ir {
    if let Ir::Call(h, args) = ir {
        if let Ir::Global(c) = &**h {
            if chosen(c.0) {
                let mut args: Vec<Arc<Ir>> = args.iter().map(|a| Arc::new(general_calls(a, chosen, specs))).collect();
                let mut at = c.0;
                while let Some(Copy { body: Body::Folded { from, put, .. }, .. }) = specs.copy(at) {
                    step();
                    let takes = put.iter().filter(|p| p.is_none()).count();
                    if args.len() < takes {
                        break;
                    }
                    let mut given = args[..takes].iter();
                    let mut all: Vec<Arc<Ir>> = put.iter().map(|p| p.clone().unwrap_or_else(|| given.next().expect("an argument the copy takes").clone())).collect();
                    all.extend(args[takes..].iter().cloned());
                    args = all;
                    at = *from;
                }
                return Ir::Call(Arc::new(Ir::Global(DefId(at))), args);
            }
        }
    }
    ir.map_subterms(|x, _| general_calls(x, chosen, specs))
}

/// Folds closed code that computes numbers (`measure_code`, `size_code`):
/// the numbers, if folding computes them.
pub type MeasureFn<'m> = dyn FnMut(Arc<Ir>) -> Option<Vec<num_bigint::BigInt>> + 'm;

/// Nodes of erased code, counting up to `limit + 1`; static data counts as
/// one (a known value, §14).
fn ir_size(ir: &Ir, limit: usize) -> usize {
    let mut n = 1;
    for (x, _) in ir.subterms() {
        if n > limit {
            break;
        }
        n += ir_size(x, limit - n.min(limit));
    }
    n
}

/// The names of `f`'s binders, implicit ones too, as its type gives them.
pub fn param_names(g: &Globals, f: DefId) -> Vec<String> {
    let mut out = Vec::new();
    let mut ty = g.defs.get(f.0 as usize).map(|i| &i.ty);
    while let Some(Tm::Pi(x, _, _, _, b, _)) = ty {
        out.push(x.to_string());
        ty = Some(b);
    }
    out
}

impl Specs {
    /// Whether a copy made in the code of `here`, with an argument of
    /// `arg_size` nodes put in, is past the limits of a development build.
    fn past_limits(&self, here: Option<u32>, arg_size: usize) -> bool {
        self.limited && (arg_size > MAX_ARG || self.copies.len() - self.lams >= MAX_COPIES || here.map_or(0, |h| self.chain_len(h)) > MAX_DEPTH)
    }

    /// The static data known for the binders of the function definition
    /// or copy `d` is code of: put into it, or into the copies it copies.
    pub fn known_binders(&self, d: u32) -> Vec<(usize, Arc<Ir>)> {
        step();
        match self.copy(d) {
            Some(Copy { body: Body::Folded { from, put, .. }, .. }) => {
                let mut out = self.known_binders(*from);
                let from_binders = self.copy(*from).map(|c| c.binders.clone());
                for (j, p) in put.iter().enumerate() {
                    let b = match &from_binders {
                        Some(bs) => bs.get(j).copied().flatten(),
                        None => Some(j),
                    };
                    if let (Some(b), Some(v)) = (b, p) {
                        out.push((b, v.clone()));
                    }
                }
                out
            }
            _ => Vec::new(),
        }
    }
}

/// Whether a step of recursion of `of`, from a copy whose binders' known
/// values are `before` to one whose are `after`, shows that the recursion
/// ends (module documentation): by `of`'s `decreasing` measure where both
/// compute it, else by the values themselves.
fn ends(g: &Globals, of: u32, before: &[(usize, Arc<Ir>)], after: &[(usize, Arc<Ir>)], measure: &mut MeasureFn) -> bool {
    let has = |known: &[(usize, Arc<Ir>)], b: usize| known.iter().any(|(x, _)| *x == b);
    if let Some(comps) = &g.defs[of as usize].measure {
        let nb = param_names(g, DefId(of)).len();
        let mut needs = std::collections::BTreeSet::new();
        for c in comps {
            crate::core::free_vars(c, 0, &mut needs);
        }
        let needs: Vec<usize> = needs.into_iter().filter(|v| *v < nb).map(|v| nb - 1 - v).collect();
        if needs.iter().all(|b| has(before, *b) && has(after, *b)) {
            let mut at = |known: &[(usize, Arc<Ir>)]| measure_code(g, of, known).and_then(&mut *measure);
            return match (at(before), at(after)) {
                (Some(m0), Some(m1)) => m1 < m0,
                _ => false,
            };
        }
    }
    let mut smaller = false;
    for (b, v) in after {
        if matches!(**v, Ir::Erased) {
            continue;
        }
        let Some((_, w)) = before.iter().find(|(x, _)| x == b) else {
            return false;
        };
        // The size §5.3 gives a value of the binder's type, where the type
        // has no variables; else how large the value is laid out.
        let (m1, m0) = match (size_code(g, of, *b, v), size_code(g, of, *b, w)) {
            (Some(c1), Some(c0)) => match (measure(c1), measure(c0)) {
                (Some(m1), Some(m0)) => (m1, m0),
                _ => return false,
            },
            _ => (vec![magnitude(v)], vec![magnitude(w)]),
        };
        if m1 > m0 {
            return false;
        }
        smaller |= m1 < m0;
    }
    smaller
}

/// `size` (§5.3, the prelude's) of `v`, a value of binder `b` of `of`, as
/// closed code to fold: where the binder's type has no variables, so its
/// size is the language's.
pub fn size_code(g: &Globals, of: u32, b: usize, v: &Arc<Ir>) -> Option<Arc<Ir>> {
    let size = g.defs.iter().position(|d| &*d.name == "size" && &*d.module == "std.core")?;
    let mut ty = &g.defs.get(of as usize)?.ty;
    for _ in 0..b {
        let Tm::Pi(_, _, _, _, rest, _) = ty else { return None };
        ty = rest;
    }
    let Tm::Pi(_, _, _, dom, _, _) = ty else { return None };
    if max_var(dom).is_some() {
        return None;
    }
    let app = |f: Tm, a: Tm, i: crate::core::Icit, m: Mult| Tm::App(Rc::new(f), Rc::new(a), i, m, crate::core::Pos::NONE);
    let call = app(app(Tm::Def(DefId(size as u32)), (**dom).clone(), crate::core::Icit::Impl, Mult::Zero), Tm::Var(0), crate::core::Icit::Expl, Mult::Many);
    let lam = Tm::Lam("x".into(), Mult::Many, crate::core::Icit::Expl, Rc::new(call));
    let ir = crate::native::ir::Compiler::new(g, None).compile(&lam);
    if crate::native::lower::lams(&ir).0 != 1 {
        return None;
    }
    Some(Arc::new(crate::native::ir::apply_closed(&ir, std::slice::from_ref(v))))
}

/// How large each value a lambda captured is (`magnitude`).
pub type Sizes = Vec<num_bigint::BigInt>;

/// Whether values of sizes `after`, captured by a lambda, grew from those
/// of sizes `before`, captured by the same one: none is smaller, and one is
/// larger.
pub fn grew(before: &Sizes, after: &Sizes) -> bool {
    before != after && before.iter().zip(after).all(|(b, a)| b <= a)
}

/// How large static data is, for `ends`: a number's distance from zero, a
/// string's or bytes' length, and any other value's parts, each once, and
/// an array's or tuple's length.
/// Finitely many values are as large as a given one, but for functions'
/// copies.
pub fn magnitude(ir: &Ir) -> num_bigint::BigInt {
    use num_bigint::BigInt;
    use num_traits::Signed;
    match ir {
        Ir::Lit(crate::native::ir::Lit::Num(n)) => BigInt::from(*n).abs(),
        Ir::Lit(crate::native::ir::Lit::Big(s)) => s.parse::<BigInt>().map(|n| n.abs()).unwrap_or_default(),
        Ir::Lit(crate::native::ir::Lit::Str(s)) => BigInt::from(s.len()),
        Ir::Lit(crate::native::ir::Lit::Bytes(b)) => BigInt::from(b.len()),
        Ir::Static(v, id) => v.magnitude(*id),
        Ir::At(_, x) => magnitude(x),
        _ => {
            let mut n = BigInt::from(if let Ir::Tuple(xs) = ir { 1 + xs.len() } else { 1 });
            for (x, _) in ir.subterms() {
                n += magnitude(x);
            }
            n
        }
    }
}

/// `of`'s `decreasing` measure as closed code to fold, at `known`, the
/// values known for its binders (any other binder the measure doesn't
/// use): its components, a tuple of more than one.
pub fn measure_code(g: &Globals, of: u32, known: &[(usize, Arc<Ir>)]) -> Option<Arc<Ir>> {
    let info = g.defs.get(of as usize)?;
    let comps = info.measure.as_ref()?;
    let mut binders = Vec::new();
    let mut ty = &info.ty;
    while let Tm::Pi(x, m, i, _, b, _) = ty {
        binders.push((x.clone(), *m, *i));
        ty = b;
    }
    let comps: Vec<Tm> = comps.iter().map(|c| crate::core::zonk_metas(g, binders.len(), c)).collect();
    let body = crate::core::tuple_tm(g, vec![Tm::Error; comps.len()], comps);
    let t = binders.iter().rev().fold(body, |b, (x, m, i)| Tm::Lam(x.clone(), *m, *i, Rc::new(b)));
    let ir = crate::native::ir::Compiler::new(g, Some(DefId(of))).compile(&t);
    let put: Vec<Option<Arc<Ir>>> =
        (0..binders.len()).map(|b| Some(known.iter().find(|(x, _)| *x == b).map_or_else(|| Arc::new(Ir::Erased), |(_, v)| v.clone()))).collect();
    if crate::native::lower::lams(&ir).0 < binders.len() {
        return None;
    }
    Some(Arc::new(put_in_code(&ir, &put)))
}

/// The integers a measure folded to static data compares by, in order: a
/// component that is a `Nat` is one, a size two, its parts and then its
/// numbers.
pub fn nats(ir: &Ir) -> Option<Vec<num_bigint::BigInt>> {
    match ir {
        Ir::Lit(crate::native::ir::Lit::Num(n)) => Some(vec![num_bigint::BigInt::from(*n)]),
        Ir::Lit(crate::native::ir::Lit::Big(s)) => Some(vec![s.parse().ok()?]),
        Ir::Static(v, id) => v.ints(*id),
        Ir::At(_, x) => nats(x),
        Ir::Tuple(xs) => {
            let mut out = Vec::new();
            for x in xs {
                out.extend(nats(x)?);
            }
            Some(out)
        }
        _ => None,
    }
}

/// `ir` with each call of a copy made where a call was folded
/// (`Body::Folded`) written as the call it replaced: of the function it
/// copies, with the static data put into it passed again. Folding makes
/// such copies in a program's code only, so this is the code every program
/// compiles alike (a lambda's known code, `eval::lam_code`). A copy given
/// fewer arguments than it takes is a lambda taking the rest.
pub fn unfolded(ir: &Ir, specs: &Specs) -> Ir {
    let folded = |d: DefId| match specs.copy(d.0) {
        Some(Copy { body: Body::Folded { from, put, code }, .. }) => Some((*from, put, code)),
        _ => None,
    };
    match ir {
        Ir::Call(h, args) => {
            let args: Vec<Arc<Ir>> = args.iter().map(|a| Arc::new(unfolded(a, specs))).collect();
            if let Ir::Global(d) = &**h {
                if let Some((from, put, _)) = folded(*d) {
                    let takes = put.iter().filter(|p| p.is_none()).count();
                    if args.len() >= takes {
                        let mut given = args[..takes].iter();
                        let mut all: Vec<Arc<Ir>> = put.iter().map(|p| p.clone().unwrap_or_else(|| given.next().expect("an argument the copy takes").clone())).collect();
                        all.extend(args[takes..].iter().cloned());
                        return unfolded(&Ir::Call(Arc::new(Ir::Global(DefId(from))), all), specs);
                    }
                }
            }
            Ir::Call(Arc::new(unfolded(h, specs)), args)
        }
        Ir::Global(d) => match folded(*d) {
            Some((_, put, code)) => {
                // `\x1 … xr -> c x1 … xr`, the call then unfolded.
                let r = put.iter().filter(|p| p.is_none()).count();
                let mut owners = Vec::new();
                let mut b = &**code;
                while let (true, Ir::Lam(o, x)) = (owners.len() < r, b) {
                    owners.push(*o);
                    b = x;
                }
                let call = Ir::Call(Arc::new(Ir::Global(*d)), (0..r).map(|i| Arc::new(Ir::Var(r - 1 - i))).collect());
                let body = unfolded(&call, specs);
                owners.iter().rev().fold(body, |b, o| Ir::Lam(*o, Arc::new(b)))
            }
            None => Ir::Global(*d),
        },
        _ => ir.map_subterms(|x, _| unfolded(x, specs)),
    }
}

/// Erased code of a function of `put.len()` parameters, with the static
/// data `put` (closed) in place of the parameters it gives, and lambdas
/// for the others, in order.
pub fn put_in_code(code: &Ir, put: &[Option<Arc<Ir>>]) -> Ir {
    let n = put.len();
    let mut lams = Vec::new();
    let mut b = code;
    for _ in 0..n {
        let Ir::Lam(o, x) = b else { unreachable!("a copy is made for parameters the function takes") };
        lams.push(*o);
        b = x;
    }
    // Where each parameter is among the `r` the copy takes.
    let mut at = Vec::new();
    let mut r = 0;
    for p in put {
        at.push(p.is_none().then_some(r));
        r += usize::from(p.is_none());
    }
    fn go(ir: &Ir, put: &[Option<Arc<Ir>>], at: &[Option<usize>], r: usize, depth: usize) -> Ir {
        let n = put.len();
        match ir {
            Ir::Var(v) if *v >= depth && v - depth < n => {
                let j = n - 1 - (v - depth);
                match (&put[j], at[j]) {
                    (Some(c), _) => crate::native::ir::shift(c, 0, 0),
                    (None, Some(i)) => Ir::Var(depth + r - 1 - i),
                    (None, None) => unreachable!("a parameter not put in is taken"),
                }
            }
            Ir::Var(v) if *v >= depth => Ir::Var(v - n + r),
            _ => ir.map_subterms(|x, k| go(x, put, at, r, depth + k)),
        }
    }
    let body = go(b, put, &at, r, 0);
    lams.into_iter().zip(put).rev().fold(body, |b, (o, p)| if p.is_some() { b } else { Ir::Lam(o, Arc::new(b)) })
}
