//! Maximal partial evaluation (§8.9): each function's code, once small
//! functions are inlined and calls specialized, is folded from the inside
//! out. An operation on static data alone is computed when compiling and
//! replaced by its value, as static data: a primitive, a field or
//! component, a `match` on a constructor (its arm), a `let` of static data
//! (its value), and a call of a function or builtin with all its
//! arguments (given more, that call, its value then applied to the rest).
//! The compiler computes arithmetic and comparisons of numbers
//! itself; anything else runs as compile-time evaluation runs code
//! (`eval`), once per operation and arguments, and its value is kept
//! across builds as the type checker's known values are
//! (`known_cache`).
//!
//! An operation that can't be computed is *kept*, with the reason: it
//! fails (its runtime error stays the program's, at the same point), its
//! value has no static form yet, its function is `partial` or reaches an
//! effect, or the program relies on an `admit`, so its calls
//! might be outside their preconditions. `check` verifies that every
//! operation on static data alone that is left was kept so
//! (`CHECKERS_RESIDUAL_CHECK=1`); `CHECKERS_NATIVE_DUMP=1` lists those kept.
//! `CHECKERS_NO_FOLD=1` turns folding off, to measure it and to test the
//! check.

use super::ir::{shift, Ir, IrCase, Lit, Op};
use super::lower::{LamCode, SNode, Static};
use crate::core::{DefId, Globals, Tm};
use crate::native::spec::{grew, magnitude, Sizes, Specs};
use checkers_rt::word as w;
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;

/// Why an operation on static data alone is left to run.
#[derive(Clone, Debug)]
pub enum Kept {
    /// Computing it fails: a runtime error, which stays the program's.
    Fails(String),
    /// Its value has no static form yet.
    NoForm,
    /// It calls a `partial` function, which may not end.
    Partial,
    /// It reaches a builtin that runs only when the program does: one with
    /// effects, or `blackbox` (§8.9).
    RunTime,
    /// The program relies on an `admit`: a call might be outside
    /// its function's preconditions.
    Unproved,
}

impl Kept {
    pub fn why(&self) -> String {
        match self {
            Kept::Fails(e) => format!("fails when compiling ({e})"),
            Kept::NoForm => "its value has no static form yet".into(),
            Kept::Partial => "it calls a `partial` function".into(),
            Kept::RunTime => "it reaches a builtin that runs only when the program does (one with effects, or `blackbox`)".into(),
            Kept::Unproved => "the program relies on an `admit`".into(),
        }
    }
}

/// Whether folding is on: off with `CHECKERS_NO_FOLD=1`.
pub fn off() -> bool {
    std::env::var_os("CHECKERS_NO_FOLD").is_some()
}

/// Whether the check is on (`CHECKERS_RESIDUAL_CHECK=1`).
pub fn checking() -> bool {
    std::env::var_os("CHECKERS_RESIDUAL_CHECK").is_some()
}

/// What a call of a definition passing static arguments becomes
/// (`Folder::fold_def`), given the definitions whose code is put in place
/// of a call where it is (outermost first).
pub type CopyFn<'a> = dyn FnMut(u32, &[Arc<Ir>], &[u32]) -> Option<Copied> + 'a;

/// A call of a definition passing static arguments, made anew.
pub enum Copied {
    /// A call of the copy for them, passing these arguments.
    Copy(DefId, Vec<Arc<Ir>>),
    /// The definition's code (a function of its parameters), put in place
    /// of the call: a runtime error in it names the definition given
    /// (`spec::runs_in_place`).
    InPlace(Arc<Ir>, Option<DefId>),
}

/// How many arguments a definition's native function takes, if it is a
/// function (a builtin: its parameters).
pub type ArityFn<'a> = dyn Fn(u32) -> Option<usize> + 'a;

/// What folding a definition's code needs: the program's copies, how to
/// make one, and how many arguments each definition's function takes.
struct Cx<'a, 'b> {
    specs: &'a RefCell<Specs>,
    copy: &'a mut CopyFn<'b>,
    arity: &'a ArityFn<'b>,
}

/// Folds code: one per program, so each operation is computed once.
pub struct Folder<'g> {
    g: &'g Globals,
    /// Runs calls; made when the first one is folded.
    ev: Option<crate::native::eval::Evaluator<'g>>,
    /// Each operation computed, by its key: its value, or why it is kept.
    memo: HashMap<String, Result<Arc<Ir>, Kept>>,
    /// Values kept across builds.
    disk: crate::known_cache::KnownCache,
    /// Whether each definition reaches neither an effect nor a `partial`
    /// function (`Ok`), or which it reaches.
    pure: HashMap<DefId, Result<(), Kept>>,
    /// The operations kept in the code folded last: each node, and why.
    pub kept: Vec<(Arc<Ir>, Kept)>,
    /// The definition whose code is being folded (`here`), then those whose
    /// code was put into it (`Ir::At`), innermost last.
    owners: Vec<Option<DefId>>,
    /// The definitions whose code is put in place of a call where folding
    /// is (`Copied::InPlace`), outermost first.
    in_place: Vec<u32>,
    /// The lambdas known when compiling whose code is put in place of a
    /// call where folding is (`opened`), outermost first: each closure, its
    /// code, and the sizes of the values it captured.
    open: Vec<(crate::known::Name, Arc<LamCode>, Sizes)>,
    /// The operations found to fail when they run (§8.9 *Failures*): the
    /// definition whose code each is, where it is written, and the runtime
    /// error.
    pub failed: Vec<Failed>,
}

/// An operation found to fail when it runs, its values known when compiling
/// (§8.9 *Failures*): the definition whose code it is, where it is written
/// (an operation the type checker wrote has no place), and the runtime
/// error.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Failed {
    pub owner: Option<DefId>,
    pub at: Option<crate::source::Span>,
    pub why: String,
}

impl<'g> Folder<'g> {
    pub fn new(g: &'g Globals) -> Folder<'g> {
        Folder { g, ev: None, memo: HashMap::new(), disk: Default::default(), pure: HashMap::new(), kept: Vec::new(), owners: Vec::new(), in_place: Vec::new(), open: Vec::new(), failed: Vec::new() }
    }

    /// `ir` folded, for a program whose copies are `specs`. A call of a
    /// definition passing static data and other values calls the copy
    /// `copy` gives for that data, if any, passing the arguments it gives
    /// (§8.9, `spec::specialize_folded`). `arity` says how many arguments
    /// each definition's function takes, so that a call with more is that
    /// call, then its value applied to the rest.
    pub fn fold_def(&mut self, ir: &Arc<Ir>, specs: &RefCell<Specs>, copy: &mut CopyFn, arity: &ArityFn) -> Arc<Ir> {
        self.fold_def_of(None, ir, specs, copy, arity)
    }

    /// `fold_def`, of code of definition `here`: a failing operation in it
    /// (`failed`) is that definition's, unless code of another was put there.
    pub fn fold_def_of(&mut self, here: Option<DefId>, ir: &Arc<Ir>, specs: &RefCell<Specs>, copy: &mut CopyFn, arity: &ArityFn) -> Arc<Ir> {
        self.kept.clear();
        self.owners = vec![here];
        self.open.clear();
        if let Some(ev) = &mut self.ev {
            ev.mirror(&specs.borrow());
        }
        self.fold(ir, &mut Cx { specs, copy, arity })
    }

    fn fold(&mut self, ir: &Arc<Ir>, specs: &mut Cx) -> Arc<Ir> {
        let g = self.g;
        match &**ir {
            Ir::Var(_) | Ir::Global(_) | Ir::Erased | Ir::Lit(_) | Ir::ConFn(_) | Ir::Fail(_) | Ir::Static(..) => ir.clone(),
            Ir::Lam(o, b) => Arc::new(Ir::Lam(*o, self.fold(b, specs))),
            Ir::At(o, x) => {
                self.owners.push(*o);
                let x = self.fold(x, specs);
                self.owners.pop();
                // Static data can't fail: it has no error to name.
                if is_static(g, &x) {
                    return x;
                }
                Arc::new(Ir::At(*o, x))
            }
            Ir::Let(v, b) => {
                let v = self.fold(v, specs);
                if is_static(g, &v) {
                    return self.fold(&Arc::new(subst0(b, &v)), specs);
                }
                Arc::new(Ir::Let(v, self.fold(b, specs)))
            }
            Ir::Tuple(xs) => Arc::new(Ir::Tuple(xs.iter().map(|x| self.fold(x, specs)).collect())),
            Ir::Con(c, xs) => Arc::new(Ir::Con(*c, xs.iter().map(|x| self.fold(x, specs)).collect())),
            Ir::Par(xs) => Arc::new(Ir::Par(xs.iter().map(|x| self.fold(x, specs)).collect())),
            Ir::Proj(e, i, rest) => {
                let e = self.fold(e, specs);
                match components(g, &e) {
                    Some(xs) if !*rest && *i < xs.len() => xs[*i].clone(),
                    _ => Arc::new(Ir::Proj(e, *i, *rest)),
                }
            }
            Ir::Field(e, i) => {
                let e = self.fold(e, specs);
                match con_fields(g, &e) {
                    Some((_, xs)) if *i < xs.len() => xs[*i].clone(),
                    _ => Arc::new(Ir::Field(e, *i)),
                }
            }
            Ir::Case(s, c) => {
                let s = self.fold(s, specs);
                if let Some(arm) = choose(g, &s, c) {
                    return self.fold(&Arc::new(arm), specs);
                }
                let branches = c.branches.iter().map(|(con, n, b)| (*con, *n, self.fold(b, specs))).collect();
                let lits = c.lits.iter().map(|(l, b)| (l.clone(), self.fold(b, specs))).collect();
                let default = c.default.as_ref().map(|d| self.fold(d, specs));
                Arc::new(Ir::Case(s, Arc::new(IrCase { branches, lits, default })))
            }
            Ir::Prim(op, args, nat, pos) => {
                let args: Vec<Arc<Ir>> = args.iter().map(|a| self.fold(a, specs)).collect();
                let node = Arc::new(Ir::Prim(*op, args, *nat, *pos));
                let Ir::Prim(_, args, _, _) = &*node else { unreachable!() };
                if !foldable_op(*op) || !args.iter().all(|a| is_static(g, a)) {
                    return node;
                }
                let r = match arith(self.g, *op, args, *nat) {
                    Some(r) => r,
                    None => self.run(&node, &specs.specs.borrow()),
                };
                if let Err(Kept::Fails(why)) = &r {
                    self.failing(pos.span(), why);
                }
                self.settle(node, r)
            }
            Ir::Call(h, args) => {
                let h = self.fold(h, specs);
                let mut args: Vec<Arc<Ir>> = args.iter().map(|a| self.fold(a, specs)).collect();
                // More arguments than the definition's function takes
                // (`adder 3 x`): the call with those it takes, whose value
                // is then applied to the rest.
                if let Some(n) = over_applied(&h, args.len(), specs.arity) {
                    let rest = args.split_off(n);
                    let inner = self.call(h, args, specs);
                    return self.call(inner, rest, specs);
                }
                self.call(h, args, specs)
            }
        }
    }

    /// The call of folded `h` on folded `args`, folded.
    fn call(&mut self, h: Arc<Ir>, args: Vec<Arc<Ir>>, specs: &mut Cx) -> Arc<Ir> {
        let g = self.g;
        // Code folded to a `let` or a mark, applied: the application taken
        // into it (`applied`), which may then be a call folded in turn.
        let simple = args.iter().all(|a| matches!(**a, Ir::Var(_) | Ir::Lit(_) | Ir::Static(..) | Ir::Erased | Ir::Global(_)));
        if simple && matches!(&*h, Ir::Let(..) | Ir::At(..)) {
            return self.fold(&Arc::new(applied(shift(&h, 0, 0), args)), specs);
        }
        let node = Arc::new(Ir::Call(h, args));
        let Ir::Call(h, args) = &*node else { unreachable!() };
        // The definitions the function runs: a definition's, or
        // those a closure known when compiling holds.
        let defs = match &**h {
            Ir::Global(d) => vec![d.0],
            Ir::Static(v, id) => match v.globals(*id) {
                Some(ds) => ds,
                None => return node,
            },
            Ir::ConFn(_) => Vec::new(),
            _ => return node,
        };
        if !args.iter().all(|a| is_static(g, a)) {
            // A closure known when compiling, given arguments that aren't:
            // its code, with what it captured and the arguments put in.
            // Not a lambda inside its own code, with the same values or
            // ones that grew: so this ends (`Specs::lambda`).
            if let Ir::Static(v, id) = &**h {
                let lam = lambda(v, *id);
                let lam = lam.map(|(code, caps)| (Static::name(v, *id), code, caps.iter().map(|c| magnitude(c)).collect::<Sizes>()));
                let ends = lam.as_ref().is_none_or(|(name, code, sizes)| {
                    !self.open.iter().any(|(n, c, before)| c == code && (n == name || grew(before, sizes)))
                });
                if let Some(open) = ends.then(|| opened(v, *id, args)).flatten() {
                    let n = self.open.len();
                    self.open.extend(lam);
                    let out = self.fold(&Arc::new(open), specs);
                    self.open.truncate(n);
                    return out;
                }
            }
            // Some arguments are static data: the copy for them.
            if let Ir::Global(d) = &**h {
                if args.iter().any(|a| is_static(g, a)) {
                    match (specs.copy)(d.0, args, &self.in_place) {
                        Some(Copied::Copy(c, rest)) => return Arc::new(Ir::Call(Arc::new(Ir::Global(c)), rest)),
                        Some(Copied::InPlace(code, owner)) => {
                            if let Some(open) = in_place(&code, args, true) {
                                self.in_place.push(d.0);
                                let out = self.fold(&Arc::new(Ir::At(owner, Arc::new(open))), specs);
                                self.in_place.pop();
                                return out;
                            }
                        }
                        None => {}
                    }
                }
            }
            return node;
        }
        let r = match self.g.fold_work.get() {
            None => Err(Kept::Unproved),
            Some(_) => match defs.iter().try_for_each(|d| self.pure_def(DefId(specs.specs.borrow().origin(*d)))) {
                Err(k) => Err(k),
                Ok(()) => self.run(&node, &specs.specs.borrow()),
            },
        };
        if let Err(Kept::Fails(why)) = &r {
            self.failing(None, why);
        }
        self.settle(node, r)
    }

    /// A failure found where an operation runs (`failed`), unless it is only
    /// the work limit a development build gives a value (§8.9), which isn't
    /// the program's.
    fn failing(&mut self, at: Option<crate::source::Span>, why: &str) {
        if why.contains(checkers_rt::prog::WORK_LIMIT) {
            return;
        }
        let owner = self.owners.iter().rev().flatten().next().copied();
        let f = Failed { owner, at, why: why.to_string() };
        if !self.failed.contains(&f) {
            self.failed.push(f);
        }
    }

    /// `node`'s value where it has one, else `node`, kept.
    fn settle(&mut self, node: Arc<Ir>, r: Result<Arc<Ir>, Kept>) -> Arc<Ir> {
        match r {
            Ok(v) => v,
            Err(k) => {
                self.kept.push((node.clone(), k));
                node
            }
        }
    }

    /// The value of closed `node`, computed by running it.
    fn run(&mut self, node: &Ir, specs: &crate::native::spec::Specs) -> Result<Arc<Ir>, Kept> {
        // Code with a part a key can't name exactly isn't remembered.
        let key = key(node);
        if let Some(r) = key.as_ref().and_then(|k| self.memo.get(k)) {
            return r.clone();
        }
        let work = self.g.fold_work.get().unwrap_or(crate::elab::CODEGEN_WORK);
        let g = self.g;
        // Kept from an earlier build, if nothing it can run has changed.
        let program = crate::known_cache::Program { g, specs: Some(specs) };
        let disk = crate::verify::cache_dir().and_then(|_| self.disk.code_key(&program, node));
        if let Some((s, id)) = disk.as_ref().and_then(|d| self.disk.recall_static(g, d)) {
            let r = Ok(Arc::new(Static::ir(&s, id)));
            if let Some(key) = key {
                self.memo.insert(key, r.clone());
            }
            return r;
        }
        if std::env::var_os("CHECKERS_KNOWN_TRACE").is_some() {
            eprintln!("known value computed: {}, folded", describe(g, Some(specs), node));
        }
        let ev = self.ev.get_or_insert_with(|| {
            let mut ev = crate::native::eval::Evaluator::for_folding(g);
            ev.mirror(specs);
            ev
        });
        let r = match ev.eval_ir_limited(node, work) {
            Ok(v) => {
                let out = ev.within_program(|| from_word(v, &mut ev.closure_reader()));
                ev.release(v);
                match out {
                    Some((s, id)) => {
                        let s = Arc::new(s);
                        if let Some(d) = &disk {
                            self.disk.store_static(&program, d, &s, id);
                        }
                        Ok(Arc::new(Static::ir(&s, id)))
                    }
                    None => Err(Kept::NoForm),
                }
            }
            Err(e) => Err(Kept::Fails(e)),
        };
        if let Some(key) = key {
            self.memo.insert(key, r.clone());
        }
        r
    }

    /// Whether definition `d` and every definition it reaches can run when
    /// compiling: none is `partial` or a builtin that runs only when the
    /// program does, and no code waits on a cown.
    fn pure_def(&mut self, d: DefId) -> Result<(), Kept> {
        if let Some(r) = self.pure.get(&d) {
            return r.clone();
        }
        let g = self.g;
        let mut todo = vec![d];
        let mut seen = std::collections::HashSet::new();
        let mut r = Ok(());
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            if let Some(known) = self.pure.get(&x) {
                if known.is_err() {
                    r = known.clone();
                    break;
                }
                continue;
            }
            let body = crate::native::ir::body_of(g, x);
            let Some(info) = g.defs.get(x.0 as usize) else {
                // A generated definition: its body's.
                if let Some(b) = &body {
                    crate::core::defs_in(b, &mut todo);
                }
                continue;
            };
            if info.opaque && info.body.is_some() {
                r = Err(Kept::Partial);
                break;
            }
            if g.run_time_only.borrow().contains(&x) {
                r = Err(Kept::RunTime);
                break;
            }
            if let Some(b) = &body {
                if waits(b) {
                    r = Err(Kept::RunTime);
                    break;
                }
                crate::core::defs_in(b, &mut todo);
            }
        }
        self.pure.insert(d, r.clone());
        r
    }
}

/// How many of a call's `n` arguments definition `h`'s function takes, if
/// the call passes more: the rest are applied to its value.
fn over_applied(h: &Ir, n: usize, arity: &ArityFn) -> Option<usize> {
    match h {
        Ir::Global(d) => arity(d.0).filter(|k| *k < n),
        _ => None,
    }
}

/// Does `t` wait on a cown (`when`)?
fn waits(t: &Tm) -> bool {
    matches!(t, Tm::PrimApp(crate::core::Prim::When, _, _)) || t.any_sub(|x, _| waits(x))
}

/// Primitives computed when compiling: all but running in parallel,
/// waiting on cowns and building descriptors.
fn foldable_op(op: Op) -> bool {
    !matches!(op, Op::Par | Op::When | Op::TypeApply)
}

/// A lambda known when compiling: its code, and the values it captured.
type Lambda = (Arc<LamCode>, Vec<Arc<Ir>>);

/// The lambda whose closure node `id` of `v` is, if it is one's.
fn lambda(v: &Arc<Static>, id: u32) -> Option<Lambda> {
    match v.node(id) {
        SNode::Lam(code) if code.captured == 0 => Some((code.clone(), Vec::new())),
        SNode::Obj { kind, fields, .. } if *kind == w::K_PAP => match v.node(fields[0]) {
            SNode::Lam(code) if code.captured == fields.len() - 1 => Some((code.clone(), fields[1..].iter().map(|f| Arc::new(Static::ir(v, *f))).collect())),
            _ => None,
        },
        _ => None,
    }
}

/// The call of closure `id` of `v` (static data) with `args`, as the code
/// it runs: a lambda's code with the values it captured put in and its
/// parameters bound to the arguments by `let`s, in order (each computed
/// once, before the body, as for the call), the rest applied to its
/// result; a definition's function given arguments, its call with them
/// and these. `None` for any other value, or a lambda given fewer
/// arguments than it takes.
fn opened(v: &Arc<Static>, id: u32, args: &[Arc<Ir>]) -> Option<Ir> {
    if let Some((code, caps)) = lambda(v, id) {
        return in_place(&crate::native::ir::apply_closed(&code.ir, &caps), args, false);
    }
    match v.node(id) {
        SNode::Global(d) => Some(Ir::Call(Arc::new(Ir::Global(DefId(*d))), args.to_vec())),
        SNode::Obj { kind, fields, .. } if *kind == w::K_PAP => {
            let given: Vec<Arc<Ir>> = fields[1..].iter().map(|f| Arc::new(Static::ir(v, *f))).collect();
            match v.node(fields[0]) {
                SNode::Global(d) => Some(Ir::Call(Arc::new(Ir::Global(DefId(*d))), given.into_iter().chain(args.iter().cloned()).collect())),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The call of `code`, a function's closed code, with `args` (folded), as
/// the code it runs: its body with its parameters bound to the arguments by
/// `let`s, in order (each computed once, before the body, as for the
/// call), or with `vars`, those that are variables put in; the rest applied
/// to its result. `None` if it is given fewer arguments than it takes.
fn in_place(code: &Ir, args: &[Arc<Ir>], vars: bool) -> Option<Ir> {
    let (n, _) = crate::native::lower::lams(code);
    if n == 0 || args.len() < n {
        return None;
    }
    let body = shift(crate::native::lower::under_lams(code, n), 0, 0);
    let (now, rest) = args.split_at(n);
    let mut out = body;
    for (k, a) in now.iter().enumerate().rev() {
        out = Ir::Let(Arc::new(shift(a, k, 0)), Arc::new(out));
    }
    // Each `let` of a variable, outermost first: the variable put in.
    fn put_vars(ir: Ir, n: usize) -> Ir {
        match ir {
            Ir::Let(v, b) if n > 0 => match &*v {
                Ir::Var(_) => put_vars(subst0(&b, &v), n - 1),
                _ => Ir::Let(v, Arc::new(put_vars(shift(&b, 0, 0), n - 1))),
            },
            ir => ir,
        }
    }
    if vars {
        out = put_vars(out, now.len());
    }
    Some(applied(out, rest.to_vec()))
}

/// `ir` applied to `args`, the application taken past its `let`s and
/// marks into a call there, whose arguments it adds to: `(let v in f x) y`
/// is `let v in f x y`. Each computes `ir` and then the arguments, as the
/// application did, since the arguments are variables or static data
/// (`opened`'s rest: arguments of a call, which compute nothing again).
fn applied(ir: Ir, args: Vec<Arc<Ir>>) -> Ir {
    if args.is_empty() {
        return ir;
    }
    let simple = args.iter().all(|a| matches!(**a, Ir::Var(_) | Ir::Lit(_) | Ir::Static(..) | Ir::Erased | Ir::Global(_)));
    match ir {
        Ir::Let(v, b) if simple => {
            let shifted = args.iter().map(|a| Arc::new(shift(a, 1, 0))).collect();
            Ir::Let(v, Arc::new(applied(shift(&b, 0, 0), shifted)))
        }
        Ir::At(o, x) if simple => Ir::At(o, Arc::new(applied(shift(&x, 0, 0), args))),
        Ir::Call(h, mut xs) => {
            xs.extend(args);
            Ir::Call(h, xs)
        }
        _ => Ir::Call(Arc::new(ir), args),
    }
}

/// Data known when compiling: a literal, static data, an erased value, a
/// definition's or constructor's function (whose closure is static data),
/// or a constructor or tuple of such.
pub fn is_static(g: &Globals, ir: &Ir) -> bool {
    match ir {
        Ir::Lit(_) | Ir::Static(..) | Ir::Erased | Ir::ConFn(_) => true,
        Ir::Global(d) => g.defs.get(d.0 as usize).is_some_and(|i| matches!(i.ty, Tm::Pi(..)) && i.body.as_ref().is_none_or(|b| matches!(b, Tm::Lam(..)))),
        Ir::Con(_, xs) | Ir::Tuple(xs) => xs.iter().all(|x| is_static(g, x)),
        Ir::At(_, x) => is_static(g, x),
        _ => false,
    }
}

/// A static tuple's slots as it is laid out at run time, which a
/// projection's index counts: a last component that is a tuple is laid
/// out in place (`(a, (b, c))` is `(a, b, c)`).
fn components(g: &Globals, e: &Arc<Ir>) -> Option<Vec<Arc<Ir>>> {
    match &**e {
        Ir::Tuple(xs) if xs.iter().all(|x| is_static(g, x)) => {
            let mut out = xs.clone();
            // A static tuple of two or more as the last: its own slots.
            while let Some(more) = out.last().and_then(|l| match &**l {
                Ir::Tuple(ys) if ys.len() >= 2 => Some(ys.clone()),
                Ir::Static(v, id) => match v.node(*id) {
                    SNode::Obj { kind, fields, .. } if *kind == w::K_TUPLE && fields.len() >= 2 => {
                        Some(fields.iter().map(|f| Arc::new(Static::ir(v, *f))).collect())
                    }
                    _ => None,
                },
                _ => None,
            }) {
                out.pop();
                out.extend(more);
            }
            Some(out)
        }
        Ir::Static(v, id) => match v.node(*id) {
            SNode::Obj { kind, fields, .. } if *kind == w::K_TUPLE => Some(fields.iter().map(|f| Arc::new(Static::ir(v, *f))).collect()),
            _ => None,
        },
        _ => None,
    }
}

/// A static constructor's constructor and fields.
fn con_fields(g: &Globals, e: &Arc<Ir>) -> Option<(crate::core::ConId, Vec<Arc<Ir>>)> {
    match &**e {
        Ir::Con(c, xs) if xs.iter().all(|x| is_static(g, x)) => Some((*c, xs.clone())),
        Ir::Static(v, id) => Static::open_con(v, *id),
        _ => None,
    }
}

/// The arm of `match s` that static `s` takes, its fields bound in order.
fn choose(g: &Globals, s: &Arc<Ir>, c: &IrCase) -> Option<Ir> {
    if let Some((con, fields)) = con_fields(g, s) {
        return Some(match c.branches.iter().find(|(b, _, _)| *b == con) {
            Some((_, n, arm)) if *n == fields.len() => {
                let mut out = shift(arm, 0, 0);
                for (j, x) in fields.iter().enumerate().rev() {
                    out = Ir::Let(Arc::new(shift(x, j, 0)), Arc::new(out));
                }
                out
            }
            Some(_) => return None,
            None => shift(c.default.as_ref()?, fields.len(), 0),
        });
    }
    let v = scalar(s)?;
    let arm = c.lits.iter().find(|(x, _)| lit_scalar(x).as_ref() == Some(&v)).map(|(_, b)| b).or(c.default.as_ref())?;
    Some(shift(arm, 0, 0))
}

/// A number, or a string's or bytes' bytes: what a literal pattern
/// compares, whichever form the value has (a literal, or static data such
/// as a number past a word that folding computed).
#[derive(PartialEq)]
enum Scalar<'a> {
    Num(num_bigint::BigInt),
    Bytes(&'a [u8]),
}

fn lit_scalar(l: &Lit) -> Option<Scalar<'_>> {
    Some(match l {
        Lit::Num(n) => Scalar::Num((*n).into()),
        Lit::Big(d) => Scalar::Num(d.parse().ok()?),
        Lit::Str(x) => Scalar::Bytes(x.as_bytes()),
        Lit::Bytes(x) => Scalar::Bytes(x),
    })
}

/// Static `s` as a literal pattern compares it, if it is a number, a
/// string or bytes.
fn scalar(s: &Ir) -> Option<Scalar<'_>> {
    match s {
        Ir::Lit(l) => lit_scalar(l),
        Ir::Static(v, id) => match v.node(*id) {
            SNode::Word(x) if w::is_int(*x) => Some(Scalar::Num(w::int_of(*x).into())),
            SNode::Big(n) => Some(Scalar::Num(n.clone())),
            SNode::Bytes(b) => Some(Scalar::Bytes(b)),
            _ => None,
        },
        _ => None,
    }
}

/// Arithmetic and comparisons of numbers that fit in `i128`, computed
/// here; `None` for anything else (run instead).
fn arith(g: &Globals, op: Op, args: &[Arc<Ir>], nat: bool) -> Option<Result<Arc<Ir>, Kept>> {
    let num = |x: &Arc<Ir>| match &**x {
        Ir::Lit(Lit::Num(n)) => Some(*n),
        _ => None,
    };
    let wk = &g.well_known;
    let boolean = |b: bool| Some(Ok(Arc::new(Ir::Con(if b { wk.true_con? } else { wk.false_con? }, Vec::new()))));
    let n = |v: Option<i128>| v.map(|v| Ok(Arc::new(Ir::Lit(Lit::Num(v)))));
    match (op, args) {
        (Op::Neg, [a]) => n(num(a)?.checked_neg()),
        (_, [a, b]) => {
            let (a, b) = (num(a)?, num(b)?);
            match op {
                Op::Add => n(a.checked_add(b)),
                Op::Sub if nat && a < b => Some(Err(Kept::Fails(format!("`-` on `Nat` would go below zero ({a} - {b})")))),
                Op::Sub => n(a.checked_sub(b)),
                Op::Mul => n(a.checked_mul(b)),
                Op::Eq => boolean(a == b),
                Op::Ne => boolean(a != b),
                Op::Lt => boolean(a < b),
                Op::Le => boolean(a <= b),
                Op::Gt => boolean(a > b),
                Op::Ge => boolean(a >= b),
                _ => None,
            }
        }
        _ => None,
    }
}

/// `b` with variable 0 replaced by `v`, static data or a variable.
fn subst0(b: &Ir, v: &Arc<Ir>) -> Ir {
    fn go(b: &Ir, v: &Arc<Ir>, depth: usize) -> Ir {
        match b {
            Ir::Var(i) if *i == depth => shift(v, depth, 0),
            Ir::Var(i) if *i > depth => Ir::Var(i - 1),
            Ir::Var(i) => Ir::Var(*i),
            _ => b.map_subterms(|s, k| go(s, v, depth + k)),
        }
    }
    go(b, v, 0)
}

/// A key for closed code: equal keys, equal code. `None` for code with a
/// part it doesn't name exactly.
pub fn key(ir: &Ir) -> Option<String> {
    let mut out = String::new();
    write_key(ir, &mut out).then_some(out)
}

fn write_key(ir: &Ir, out: &mut String) -> bool {
    use std::fmt::Write;
    match ir {
        Ir::Lit(Lit::Num(n)) => write!(out, "{n}").unwrap(),
        Ir::Lit(Lit::Big(s)) => write!(out, "{s}").unwrap(),
        Ir::Lit(Lit::Str(s)) => write!(out, "{s:?}").unwrap(),
        Ir::Lit(Lit::Bytes(b)) => write!(out, "b{b:?}").unwrap(),
        Ir::Static(v, id) => write!(out, "#{}", crate::native::lower::Static::name(v, *id)).unwrap(),
        Ir::Erased => out.push('_'),
        Ir::Global(d) => write!(out, "g{}", d.0).unwrap(),
        Ir::Con(c, xs) => {
            write!(out, "c{}(", c.0).unwrap();
            for x in xs {
                if !write_key(x, out) {
                    return false;
                }
                out.push(',');
            }
            out.push(')');
        }
        Ir::Tuple(xs) => {
            out.push('(');
            for x in xs {
                if !write_key(x, out) {
                    return false;
                }
                out.push(',');
            }
            out.push(')');
        }
        Ir::At(_, x) => return write_key(x, out),
        Ir::Prim(op, xs, nat, _) => {
            write!(out, "{op:?}{nat}(").unwrap();
            for x in xs {
                if !write_key(x, out) {
                    return false;
                }
                out.push(',');
            }
            out.push(')');
        }
        Ir::Call(h, xs) => {
            if !write_key(h, out) {
                return false;
            }
            out.push('(');
            for x in xs {
                if !write_key(x, out) {
                    return false;
                }
                out.push(',');
            }
            out.push(')');
        }
        Ir::ConFn(c) => write!(out, "f{}", c.0).unwrap(),
        // Only closed code of the forms above is remembered.
        _ => return false,
    }
    true
}

/// A runtime value as static data, where it has a static form: numbers,
/// bytes, arrays, constructors and tuples of such, and functions: a
/// closure whose code `code` names (a definition's, a constructor's, or a
/// lambda's with the values it captured), or one given some of its
/// arguments. Walked with a stack of its own, so a value of any depth
/// takes the same stack.
pub fn from_word(v: w::W, code: &mut dyn FnMut(w::W) -> Option<crate::known::Code>) -> Option<(Static, u32)> {
    use crate::known::Code;
    let mut s = Static::default();
    let mut done: HashMap<w::W, u32> = HashMap::new();
    // Each object's parts, as first read.
    let mut parts: HashMap<w::W, Vec<w::W>> = HashMap::new();
    let mut stack: Vec<(w::W, bool)> = vec![(v, false)];
    while let Some((x, ready)) = stack.pop() {
        if done.contains_key(&x) {
            continue;
        }
        if !w::is_ptr(x) {
            done.insert(x, s.add(SNode::Word(x)));
            continue;
        }
        let k = w::kind(x);
        let id = match k {
            w::K_BYTES => s.add(SNode::Bytes(Arc::from(w::blob(x)))),
            w::K_BIG => {
                let n = checkers_rt::obj::num_of(x);
                let big: num_bigint::BigInt = n.to_string().parse().ok()?;
                s.add(SNode::Big(big))
            }
            w::K_CON | w::K_TUPLE => {
                let n = w::nfields(x);
                let part = |i: usize| if k == w::K_CON { w::field(x, i) } else { w::slot(x, i) };
                if !ready {
                    let ps: Vec<w::W> = (0..n).map(part).collect();
                    stack.push((x, true));
                    stack.extend(ps.iter().copied().filter(|p| !done.contains_key(p)).map(|p| (p, false)));
                    parts.insert(x, ps);
                    continue;
                }
                let fields: Box<[u32]> = parts[&x].iter().map(|p| done[p]).collect();
                let tag = if k == w::K_CON { w::con_of(x)? as u64 } else { 0 };
                s.add(SNode::Obj { kind: k, tag, fields })
            }
            // A size, its numbers all added.
            w::K_SIZE => {
                let int = |s: &mut Static, n: checkers_rt::num::Num| -> Option<u32> {
                    let n: num_bigint::BigInt = n.to_string().parse().ok()?;
                    Some(match i64::try_from(&n).ok().filter(|i| w::fits(*i as i128)) {
                        Some(i) => s.add(SNode::Word(w::mk_int(i))),
                        None => s.add(SNode::Big(n)),
                    })
                };
                let parts = int(&mut s, checkers_rt::obj::num_of(w::slot(x, 0)))?;
                let numbers = int(&mut s, checkers_rt::size::numbers(x))?;
                s.size(parts, numbers)
            }
            checkers_rt::array::K_ARRAY => {
                use checkers_rt::array as a;
                let (layout, n) = (a::layout(x), a::len(x));
                let words = layout == a::Layout::Words;
                // An array of words that is a slice of another: no static form.
                if words && a::is_slice(x) {
                    return None;
                }
                // Each element: a word held (not a new reference), or a
                // packed element's word.
                // (Read once: a packed element past a word is a new object
                // each time it is read.)
                let part = |i: usize| if words { w::slot(x, i + 2) } else { a::get(x, i) };
                if !ready {
                    let ps: Vec<w::W> = (0..n).map(part).collect();
                    stack.push((x, true));
                    stack.extend(ps.iter().copied().filter(|p| !done.contains_key(p)).map(|p| (p, false)));
                    parts.insert(x, ps);
                    continue;
                }
                let elems: Box<[u32]> = parts[&x].iter().map(|p| done[p]).collect();
                s.add(SNode::Array { layout: layout as u8, elems })
            }
            // A lambda's closure capturing values is its code given them,
            // as a partial application's is its function given arguments.
            w::K_CLO => match code(x)? {
                Code::Def(d) => s.add(SNode::Global(d.0)),
                Code::Con(c) => s.add(SNode::ConFn(c.0)),
                Code::Lam(lam) if lam.captured == 0 => s.add(SNode::Lam(lam)),
                Code::Lam(lam) => {
                    if !ready {
                        let ps: Vec<w::W> = (1..=lam.captured).map(|i| w::slot(x, i)).collect();
                        stack.push((x, true));
                        stack.extend(ps.iter().copied().filter(|p| !done.contains_key(p)).map(|p| (p, false)));
                        parts.insert(x, ps);
                        continue;
                    }
                    let f = s.add(SNode::Lam(lam));
                    let fields: Box<[u32]> = std::iter::once(f).chain(parts[&x].iter().map(|p| done[p])).collect();
                    s.add(SNode::Obj { kind: w::K_PAP, tag: 0, fields })
                }
            },
            // Its function, then the arguments it holds.
            w::K_PAP => {
                if !ready {
                    let ps: Vec<w::W> = (0..=w::nfields(x)).map(|i| w::slot(x, i)).collect();
                    stack.push((x, true));
                    stack.extend(ps.iter().copied().filter(|p| !done.contains_key(p)).map(|p| (p, false)));
                    parts.insert(x, ps);
                    continue;
                }
                let fields: Box<[u32]> = parts[&x].iter().map(|p| done[p]).collect();
                s.add(SNode::Obj { kind: w::K_PAP, tag: 0, fields })
            }
            _ => return None,
        };
        done.insert(x, id);
    }
    let root = done[&v];
    Some((s, root))
}

/// Each operation in `ir` on static data alone that `kept` doesn't keep:
/// a primitive computed when compiling; a call of a definition or of
/// another function known when compiling, or of a definition with more
/// arguments than its function (`arity`) takes, those it takes static; a
/// `match` on static data; a field or component of it.
pub fn residuals<'i>(g: &Globals, ir: &'i Ir, kept: &[(Arc<Ir>, Kept)], arity: &ArityFn, out: &mut Vec<&'i Ir>) {
    let is_kept = |x: &Ir| kept.iter().any(|(k, _)| std::ptr::eq(x, Arc::as_ptr(k)));
    let mut stack = vec![ir];
    while let Some(x) = stack.pop() {
        let operation = match x {
            Ir::Prim(op, args, _, _) => foldable_op(*op) && args.iter().all(|a| is_static(g, a)),
            // A builtin that runs only when the program does is never computed.
            Ir::Call(h, args) => {
                let computed = match &**h {
                    Ir::Global(d) => !g.run_time_only.borrow().contains(d),
                    Ir::Static(..) | Ir::ConFn(_) => true,
                    _ => false,
                };
                let n = over_applied(h, args.len(), arity).unwrap_or(args.len());
                computed && args[..n].iter().all(|a| is_static(g, a))
            }
            Ir::Case(s, _) => is_static(g, s),
            Ir::Field(e, _) => is_static(g, e),
            Ir::Proj(e, _, false) => is_static(g, e),
            _ => false,
        };
        if operation && !is_kept(x) {
            out.push(x);
        }
        stack.extend(x.subterms().into_iter().map(|(s, _)| s));
    }
}

/// An operation, for messages: its operator or function (a copy's by the
/// definition it copies) and its operands.
pub fn describe(g: &Globals, specs: Option<&crate::native::spec::Specs>, ir: &Ir) -> String {
    let arg = |a: &Ir| match a {
        Ir::Lit(Lit::Num(n)) => n.to_string(),
        Ir::Lit(Lit::Big(s)) => s.to_string(),
        Ir::Lit(Lit::Str(s)) => format!("{s:?}"),
        Ir::Con(c, xs) if xs.is_empty() => format!("`{}`", g.cons[c.0 as usize].name),
        Ir::ConFn(c) => format!("`{}`", g.cons[c.0 as usize].name),
        Ir::Static(..) => match scalar(a) {
            Some(Scalar::Num(n)) => n.to_string(),
            Some(Scalar::Bytes(b)) => format!("{:?}", String::from_utf8_lossy(b)),
            None => "…".to_string(),
        },
        _ => "…".to_string(),
    };
    match ir {
        Ir::Prim(op, args, _, _) => {
            let sym = match op {
                Op::Add => "+",
                Op::Sub => "-",
                Op::Mul => "*",
                Op::Div => "/",
                Op::Rem => "%",
                Op::Neg => "-",
                Op::Eq => "==",
                Op::Ne => "!=",
                Op::Lt => "<",
                Op::Le => "<=",
                Op::Gt => ">",
                Op::Ge => ">=",
                Op::Concat => "++",
                Op::Len => "len",
                Op::Index => "indexing",
                Op::Par => "par",
                Op::When => "when",
                Op::TypeApply => "a type's descriptor",
                Op::ArrayOf => "an array",
                Op::StringOf => "a string",
            };
            match &args[..] {
                [a, b] if !matches!(op, Op::Index) && sym.len() <= 2 => format!("`{} {sym} {}`", arg(a), arg(b)),
                [a] if matches!(op, Op::Neg) => format!("`-{}`", arg(a)),
                _ => format!("`{sym}` of {}", args.iter().map(|a| arg(a)).collect::<Vec<_>>().join(", ")),
            }
        }
        Ir::Call(h, args) => {
            let f = match &**h {
                Ir::Global(d) => {
                    let d = specs.map_or(d.0, |s| s.origin(d.0));
                    format!("`{}`", g.defs.get(d as usize).map_or_else(|| format!("#{d}"), |i| i.name.to_string()))
                }
                _ => "a closure".to_string(),
            };
            format!("a call of {f} on {}", args.iter().map(|a| arg(a)).collect::<Vec<_>>().join(", "))
        }
        Ir::Case(s, _) => format!("a `match` on {}", arg(s)),
        Ir::Field(e, i) => format!("field {i} of {}", arg(e)),
        Ir::Proj(e, i, _) => format!("component {i} of {}", arg(e)),
        _ => "an operation".to_string(),
    }
}
