//! Compile-time evaluation as native code (#555, §14): closed lemmas
//! (#532) and the values staging computes (§8.9).
//!
//! One in-memory module per program: each closed term becomes a function
//! of no arguments added to it, together with the definitions it needs
//! that aren't compiled yet. It runs on a thread of its own; a runtime
//! error comes back as a message instead of ending the process.

use super::called::Called;
use super::codegen::Gen;
use super::lower::{Lowerer, Program};
use crate::core::{mark, verbatim, wording, ConId, Globals, Lit, Marked, Text, Tm};
use crate::known::{Builder, Node};
use checkers_rt::word::{self as w, W};
use cranelift_jit::JITModule;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

pub struct Evaluator<'g> {
    g: &'g Globals,
    gen: Gen<'g, JITModule>,
    /// This program's descriptor and `Debug` instances: its own, as other
    /// programs are evaluated at the same time on other threads. Each call
    /// into the runtime is made `within` it.
    prog: &'static checkers_rt::prog::Prog,
    /// Each lambda function's code, closed (`lam_code`), once asked for.
    lam_codes: std::cell::RefCell<HashMap<u32, Option<Arc<super::lower::LamCode>>>>,
    /// The constructor of each name, but for a name of several
    /// (`runtime_shown`).
    con_named: std::cell::OnceCell<HashMap<Rc<str>, Option<ConId>>>,
    /// What the runtime may call of the program's code (`may_call`), and
    /// what it has been given (`install`).
    may_call: Called,
    given: Called,
    /// The prelude's `size`.
    size: Option<crate::core::DefId>,
    /// The descriptors of the types met while showing a value (owned).
    described: HashMap<String, W>,
}

impl<'g> Evaluator<'g> {
    /// An evaluator for closed terms: closed lemmas, staging, and the values the
    /// type checker knows at compile time (§8.9).
    pub fn new(g: &'g Globals) -> Evaluator<'g> {
        let module = super::jit_module();
        let mut gen = Gen::importing_invoke(module, Program::new(g), g);
        gen.probe = true;
        gen.p.keep_lambdas = true;
        let invoke = super::shared_invoke();
        let prog = checkers_rt::prog::make(&super::descriptor(g, &gen.p), invoke);
        Evaluator { g, gen, prog, lam_codes: Default::default(), con_named: Default::default(), may_call: Called::default(), given: Called::default(), size: size_fn(g), described: Default::default() }
    }

    /// An evaluator for a program's own code as native code compiles it
    /// (`fold`, §8.9): its staged definitions, and the copies the program
    /// makes (`mirror`), with the same numbers; it makes none of its own.
    pub fn for_folding(g: &'g Globals) -> Evaluator<'g> {
        let module = super::jit_module();
        let mut gen = Gen::importing_invoke(module, Program::new(g), g);
        gen.probe = true;
        // A folded operation's value may be a lambda's closure.
        gen.p.keep_lambdas = true;
        let invoke = super::shared_invoke();
        let prog = checkers_rt::prog::make(&super::descriptor(g, &gen.p), invoke);
        gen.p.specs.borrow_mut().frozen = true;
        Evaluator { g, gen, prog, lam_codes: Default::default(), con_named: Default::default(), may_call: Called::all(g), given: Called::default(), size: size_fn(g), described: Default::default() }
    }

    /// The runtime may call `called` from here on, which whoever runs code
    /// has found that it may reach (`called::Reach`) and may run (§12).
    pub fn may_call(&mut self, called: Called) {
        self.may_call.add(called);
    }

    /// Give the runtime the functions it may call, those it hasn't yet: a
    /// value shown when compiling is shown as when the program runs (§9.11,
    /// §8.9). Done when code that shows a value (`shows`), or shows or
    /// measures one, is about to run, and before this evaluator shows one
    /// itself.
    fn install(&mut self, shows: bool) {
        let g = self.g;
        let c = super::ir::Compiler::new(g, None);
        if shows && self.may_call.insts.iter().any(|d| !self.given.insts.contains(d)) {
            for (k, (_, d)) in g.shown_by().enumerate() {
                if self.may_call.insts.contains(d) && self.given.insts.insert(*d) {
                    if let Ok(f) = self.eval_ir(&c.go_pub(&Tm::Def(*d))) {
                        self.within(|| checkers_rt::prog::set_instance(k, f));
                    }
                }
            }
        }
        if self.may_call.fields.iter().any(|f| !self.given.fields.contains(f)) {
            for (i, (con, k, t)) in super::field_fns(g).into_iter().enumerate() {
                if self.may_call.fields.contains(&(con, k)) && self.given.fields.insert((con, k)) {
                    if let Ok(f) = self.eval_ir(&c.field_type_fn(con, k, &t)) {
                        self.within(|| checkers_rt::prog::set_field_type(i, f));
                    }
                }
            }
        }
    }

    /// `f`, with this program's runtime: for reading its values.
    pub fn within_program<R>(&self, f: impl FnOnce() -> R) -> R {
        self.within(f)
    }

    /// Take on the copies `specs` has made since the last call.
    pub fn mirror(&mut self, specs: &super::spec::Specs) {
        self.gen.p.specs.borrow_mut().mirror(specs);
    }

    /// Closed code's value, stopping after `work` function entries and
    /// loop iterations: an owned word, or the runtime error.
    pub fn eval_ir_limited(&mut self, ir: &super::ir::Ir, work: u64) -> Result<W, String> {
        self.run(ir, work)
    }

    /// `f`, calling into the runtime for this program.
    fn within<R>(&self, f: impl FnOnce() -> R) -> R {
        checkers_rt::prog::within(self.prog, f)
    }

    /// The value of a closed term: an owned word, or the runtime error.
    pub fn eval(&mut self, t: &Tm) -> Result<W, String> {
        self.eval_limited(t, u64::MAX)
    }

    /// `eval`, stopping with a runtime error after `work` function entries
    /// and loop iterations (`checkers_rt::prog::eval_limited`).
    pub fn eval_limited(&mut self, t: &Tm, work: u64) -> Result<W, String> {
        let spec = super::spec::SpecCx { table: &self.gen.p.specs, here: None };
        let ir = super::ir::Compiler::specializing(self.g, None, spec).compile(t);
        self.run(&ir, work)
    }

    /// The value of closed code: an owned word, or the runtime error.
    pub fn eval_ir(&mut self, ir: &super::ir::Ir) -> Result<W, String> {
        self.run(ir, u64::MAX)
    }

    fn run(&mut self, ir: &super::ir::Ir, work: u64) -> Result<W, String> {
        let f = Lowerer::new(self.g, &mut self.gen.p).add_closed_ir(ir);
        // The printer or `size` may run: they call the program's own code.
        let has = |d: Option<crate::core::DefId>| d.is_some_and(|d| self.gen.p.defs.contains_key(&d.0));
        let shows = has(self.g.well_known.debug);
        if shows || has(self.size) {
            self.install(shows);
        }
        super::rc_new(self.g, &mut self.gen.p);
        self.gen.define_new();
        self.gen.m.finalize_definitions().map_err(|e| format!("compiling: {e}"))?;
        let code = self.gen.m.get_finalized_function(self.gen.func_id(f)) as u64;
        let invoke = self.prog.invoke;
        self.within(|| checkers_rt::prog::eval_limited(work, move || invoke(code, w::ERASED, std::ptr::null(), 0)))
    }

    pub fn is_false(&self, v: W) -> bool {
        self.g.well_known.false_con.is_some_and(|c| v == w::nullary(c.0))
    }

    /// In the derived form `debug` has (#126), whatever a type's own
    /// `Debug` says: what a false closed lemma shows.
    pub fn show(&mut self, v: W) -> String {
        // A field's type computed from earlier fields is the program's code.
        self.install(true);
        self.within(|| checkers_rt::ops::show_derived(v, 0))
    }

    /// `v` shown as a value of type `ty` where the type tells more than the
    /// value does: a `Char` as `c'a'`, not its code. Elsewhere as `show`.
    /// For a message: the constructors it names marked (`core::mark`).
    pub fn show_as(&mut self, v: W, ty: Option<&Tm>) -> Text {
        match ty {
            Some(ty) => {
                self.install(true);
                let prog = self.prog;
                checkers_rt::prog::within(prog, || {
                    let s = self.show_typed(v, ty, 0);
                    self.described.drain().for_each(|(_, d)| w::drop_w(d));
                    s
                })
            }
            None => {
                let s = self.show(v);
                self.runtime_shown(&s)
            }
        }
    }

    /// `s`, a value as the runtime shows it, which has the constructors'
    /// names alone: each marked as the constructor of that name, where the
    /// program has one.
    fn runtime_shown(&self, s: &str) -> Text {
        Text::quoted(s, &mut |w| {
            let cons = self.con_named.get_or_init(|| {
                let mut cons: HashMap<Rc<str>, Option<ConId>> = HashMap::new();
                for (i, c) in self.g.cons.iter().enumerate() {
                    cons.entry(c.name.clone()).and_modify(|c| *c = None).or_insert(Some(ConId(i as u32)));
                }
                cons
            });
            Some(match cons.get(w.name) {
                Some(Some(c)) => mark(Marked::Con(*c), w.name),
                _ => verbatim(w.name),
            })
        })
    }

    /// What is left to write is a list on the heap, not the stack: a long
    /// value takes no more stack than a short one (§13.3).
    fn show_typed(&mut self, v: W, ty: &Tm, p: u8) -> Text {
        let mut out = Text::new();
        let mut todo = vec![Shown::Val(v, p, Rc::new(ty.clone()))];
        while let Some(next) = todo.pop() {
            match next {
                Shown::Text(t) => out.push(&wording(t)),
                Shown::Derived(v) => out.push(&self.runtime_shown(&checkers_rt::ops::show_derived(v, 1))),
                Shown::List(l, elem, first) => {
                    if w::con_of(l) == self.g.well_known.cons.map(|c| c.0) && !w::is_nullary(l) {
                        if !first {
                            out.push(&text!(", "));
                        }
                        todo.push(Shown::List(w::field(l, 1), elem.clone(), false));
                        todo.push(Shown::Val(w::field(l, 0), 0, elem));
                    }
                }
                Shown::Val(v, p, ty) => self.show_step(v, &ty, p, &mut out, &mut todo),
                Shown::Release(v) => w::drop_w(v),
            }
        }
        out
    }

    /// Write `v`, a value of type `ty`, onto `out`, leaving its parts in `todo`.
    fn show_step(&mut self, v: W, ty: &Tm, p: u8, out: &mut Text, todo: &mut Vec<Shown>) {
        let g = self.g;
        // What this function doesn't handle itself: by the type's descriptor.
        let mut rt = |out: &mut Text| {
            let s = self.show_by_descriptor(v, ty, p);
            out.push(&self.runtime_shown(&s))
        };
        if let Some(t) = picked(g, ty) {
            todo.push(Shown::Val(v, p, Rc::new(t)));
            return;
        }
        match ty {
            Tm::Def(d) => {
                let info = &g.defs[d.0 as usize];
                if info.module.as_ref() == "std.core" && info.name.as_ref() == "Char" && checkers_rt::obj::is_num(v) {
                    let n = checkers_rt::obj::num_of(v);
                    match n.to_string().parse::<u32>().ok().and_then(char::from_u32) {
                        Some(c) => out.push(&verbatim(char_literal(c))),
                        None => rt(out),
                    }
                    return;
                }
                // An alias: the type it names.
                match unfolded(g, ty) {
                    Some(t) => todo.push(Shown::Val(v, p, Rc::new(t))),
                    None => rt(out),
                }
            }
            Tm::TyConApp(id, ts) if Some(*id) == g.well_known.pair && ts.len() == 2 && w::is_ptr(v) && w::kind(v) == w::K_TUPLE => {
                // The type's components, flat as the value is: a last one
                // that is a pair is its components, as `(a, (b, c))` is
                // `(a, b, c)`. With fewer than the value has words, the last
                // is the rest of them: a last component whose value is a
                // tuple is laid out in place, whatever its type (§14).
                let n = w::nfields(v);
                let mut parts = ts.to_vec();
                while parts.len() < n {
                    let last = parts.last().cloned().map(|t| unfolded(g, &t).unwrap_or(t));
                    match last {
                        Some(Tm::TyConApp(id, us)) if Some(id) == g.well_known.pair && us.len() == 2 => {
                            parts.pop();
                            parts.extend(us.iter().cloned());
                        }
                        _ => break,
                    }
                }
                if parts.len() < 2 || parts.len() > n {
                    return rt(out);
                }
                out.push(&text!("("));
                todo.push(Shown::Text(")"));
                let m = parts.len();
                for (i, t) in parts.into_iter().enumerate().rev() {
                    if i + 1 == m && m < n {
                        let rest = checkers_rt::ops::ck_tuple_rest(v, i as W);
                        todo.push(Shown::Release(rest));
                        todo.push(Shown::Val(rest, 0, Rc::new(t)));
                    } else {
                        todo.push(Shown::Val(w::slot(v, i), 0, Rc::new(t)));
                    }
                    if i > 0 {
                        todo.push(Shown::Text(", "));
                    }
                }
            }
            // A string as a string literal, as a `Char` is written `c'a'`:
            // a false closed lemma may be in a module that doesn't load
            // `std.string`, whose `Debug String` writes it the same way.
            Tm::TyConApp(id, _) if Some(*id) == g.well_known.string && w::is_ptr(v) && w::kind(v) == w::K_BYTES => {
                out.push(&verbatim(string_literal(w::str_of(v))))
            }
            Tm::TyConApp(id, args) => {
                // Stored as its one kept field (#170): the value is that field.
                if let Some((c, k)) = unboxed_con(g, *id) {
                    let ci = &g.cons[c.0 as usize];
                    let (_, m, icit, _) = &ci.fields[k];
                    if *icit != crate::core::Icit::Expl || *m == crate::core::Mult::Zero {
                        out.push(&mark(Marked::Con(c), &ci.name));
                        return;
                    }
                    if p > 0 {
                        out.push(&text!("("));
                        todo.push(Shown::Text(")"));
                    }
                    out.push(&mark(Marked::Con(c), &ci.name));
                    out.push(&text!(" "));
                    match self.field_type_at(c, k, args, &|_| w::ERASED) {
                        Some(t) => todo.push(Shown::Val(v, 1, Rc::new(t))),
                        None => out.push(&self.runtime_shown(&checkers_rt::ops::show_derived(v, 1))),
                    }
                    return;
                }
                // A plain product, flat (§14): by its constructor, its last
                // field the rest of the words where that is laid out in place.
                if let Some(c) = g.plain_con(*id).filter(|_| w::is_ptr(v) && w::kind(v) == w::K_TUPLE) {
                    let ci = &g.cons[c.0 as usize];
                    let (nf, n) = (ci.fields.len(), w::nfields(v));
                    if n < nf {
                        return rt(out);
                    }
                    let mut parts = Vec::new();
                    for i in 0..nf {
                        let rest = (i + 1 == nf && n > nf).then(|| checkers_rt::ops::ck_tuple_rest(v, i as W));
                        let fv = rest.unwrap_or_else(|| w::slot(v, i));
                        parts.push(Shown::Text(" "));
                        parts.push(match self.field_type_at(c, i, args, &|j| w::slot(v, j)) {
                            Some(t) => Shown::Val(fv, 1, Rc::new(t)),
                            None => Shown::Derived(fv),
                        });
                        // Released once shown.
                        parts.extend(rest.map(Shown::Release));
                    }
                    if p > 0 {
                        out.push(&text!("("));
                        todo.push(Shown::Text(")"));
                    }
                    out.push(&mark(Marked::Con(c), &ci.name));
                    todo.extend(parts.into_iter().rev());
                    return;
                }
                let Some(c) = w::con_of(v) else { return rt(out) };
                let wk = &g.well_known;
                if Some(*id) == wk.list && (Some(ConId(c)) == wk.nil || Some(ConId(c)) == wk.cons) {
                    let Some(elem) = args.first() else { return rt(out) };
                    out.push(&text!("["));
                    todo.push(Shown::Text("]"));
                    todo.push(Shown::List(v, Rc::new(elem.clone()), true));
                    return;
                }
                let ci = &g.cons[c as usize];
                if ci.ty != *id || (!w::is_nullary(v) && w::nfields(v) != ci.fields.len()) {
                    return rt(out);
                }
                let mut parts = Vec::new();
                for (i, (_, m, icit, _)) in ci.fields.iter().enumerate() {
                    if *icit != crate::core::Icit::Expl || *m == crate::core::Mult::Zero {
                        continue;
                    }
                    let fv = w::field(v, i);
                    parts.push(Shown::Text(" "));
                    parts.push(match self.field_type_at(ConId(c), i, args, &|j| w::field(v, j)) {
                        Some(t) => Shown::Val(fv, 1, Rc::new(t)),
                        None => Shown::Derived(fv),
                    });
                }
                if parts.is_empty() {
                    out.push(&mark(Marked::Con(ConId(c)), &ci.name));
                    return;
                }
                if p > 0 {
                    out.push(&text!("("));
                    todo.push(Shown::Text(")"));
                }
                out.push(&mark(Marked::Con(ConId(c)), &ci.name));
                todo.extend(parts.into_iter().rev());
            }
            _ => rt(out),
        }
    }

    /// `v` shown by the runtime's printer, by the descriptor of the closed
    /// type `ty` (#170).
    fn show_by_descriptor(&mut self, v: W, ty: &Tm, p: u8) -> String {
        /// The runtime's type, if no code need run to describe it.
        fn plain(d: &crate::core::Desc) -> Option<checkers_rt::desc::Ty> {
            match d {
                crate::core::Desc::Known(tag, args) => Some(checkers_rt::desc::Ty::Con { tag: *tag, args: args.iter().map(plain).collect::<Option<_>>()? }),
                _ => None,
            }
        }
        let tv = crate::core::eval(self.g, &crate::core::Env::new(), ty);
        if let Some(t) = plain(&crate::core::desc_of(self.g, &tv)) {
            return checkers_rt::ops::show_typed_derived(v, &t, p);
        }
        // Compiled and run once for each type a value shown holds.
        let key = format!("{ty:?}");
        let d = match self.described.get(&key) {
            Some(d) => *d,
            None => {
                let d = self.eval_ir(&super::ir::Compiler::new(self.g, None).descriptor(ty)).unwrap_or(w::ERASED);
                self.described.insert(key, d);
                d
            }
        };
        checkers_rt::ops::show_typed_derived(v, &checkers_rt::desc::Ty::of_word(d), p)
    }

    /// Field `k`'s type, of a value of constructor `c`'s type at `args`
    /// (closed) whose fields' words `field` gives: closed, with the earlier
    /// fields it is computed from read back; `None` where one isn't kept.
    fn field_type_at(&self, c: ConId, k: usize, args: &[Tm], field: &dyn Fn(usize) -> W) -> Option<Tm> {
        let g = self.g;
        if matches!(crate::core::field_type(g, c, k), crate::core::FieldType::NotKept(_)) {
            return None;
        }
        let ci = &g.cons[c.0 as usize];
        let t = &ci.fields[k].3;
        let mut free = std::collections::BTreeSet::new();
        crate::core::free_vars(t, 0, &mut free);
        let empty = crate::core::Env::new();
        let mut env: Vec<crate::core::Val> = args.iter().map(|a| crate::core::eval(g, &empty, a)).collect();
        for j in 0..k {
            env.push(if free.contains(&(k - 1 - j)) && g.is_runtime_field(c, j) {
                if crate::core::is_type_former(&ci.fields[j].3) {
                    return None;
                }
                let before = self.field_type_at(c, j, args, field);
                crate::core::eval(g, &empty, &self.reify_typed(field(j), before.as_ref())?)
            } else {
                // Not mentioned, or where it says nothing of how a value is
                // stored or shown (`Vec a m`'s `m`).
                crate::core::Val::Univ(0)
            });
        }
        Some(crate::core::quote(g, 0, &crate::core::eval(g, &crate::core::Env::from(env), t)))
    }

    pub fn release(&self, v: W) {
        self.within(|| w::drop_w(v))
    }

    /// The code of each definition's and constructor's function as a value
    /// (a global closure's), and of each lambda's function, by its address:
    /// what a known closure is.
    fn codes(&self) -> HashMap<u64, Whose> {
        use crate::known::Code;
        let p = &self.gen.p;
        let mut out = HashMap::new();
        let mut add = |f: u32, c: Whose| {
            for f in [f, p.entries.get(&f).copied().unwrap_or(f)] {
                if (f as usize) < p.funcs.len() {
                    out.insert(self.gen.m.get_finalized_function(self.gen.func_id(f)) as u64, c.clone());
                }
            }
        };
        for (d, shape) in &p.defs {
            match shape {
                super::lower::DefShape::Fn { func, .. } => add(*func, Whose::Known(Code::Def(crate::core::DefId(*d)))),
                super::lower::DefShape::Builtin { wrap, .. } => add(*wrap, Whose::Known(Code::Def(crate::core::DefId(*d)))),
                _ => {}
            }
        }
        for (c, f) in &p.con_wraps {
            add(*f, Whose::Known(Code::Con(ConId(*c))));
        }
        for f in p.lambdas.keys() {
            add(*f, Whose::Lambda(*f));
        }
        out
    }

    /// The code closure `v` (a `K_CLO`) runs, where a value can name it:
    /// a definition's or a constructor's, capturing nothing, or a lambda's
    /// (`lam_code`), the closure holding the values it captured after its
    /// code's address. `codes` is `codes()`, made since the closure was.
    fn closure_code(&self, codes: &HashMap<u64, Whose>, v: W) -> Option<crate::known::Code> {
        match codes.get(&w::slot(v, 0))? {
            Whose::Known(c) if w::nfields(v) == 0 => Some(c.clone()),
            Whose::Known(_) => None,
            Whose::Lambda(f) => {
                let lam = self.lam_code(*f)?;
                (lam.captured == w::nfields(v)).then_some(crate::known::Code::Lam(lam))
            }
        }
    }

    /// Reads closures' code (`closure_code`) for values this evaluator
    /// made: the code of each function compiled so far, gathered when the
    /// first closure is read.
    pub fn closure_reader(&self) -> impl FnMut(W) -> Option<crate::known::Code> + '_ {
        let mut codes = None;
        move |v| {
            let codes = codes.get_or_insert_with(|| self.codes());
            self.closure_code(codes, v)
        }
    }

    /// The code of lambda function `f`, closed (`LamCode`), if it has a
    /// form every program can compile: each variable it uses is one its
    /// closure holds, and it refers to definitions only (a copy, `spec`,
    /// is this program's: a call of one made where a call was folded is
    /// the call it replaced, and another's code, compiled from its body, is
    /// put in its place), so equal closures read back alike whichever
    /// program made them.
    fn lam_code(&self, f: u32) -> Option<Arc<super::lower::LamCode>> {
        use super::ir::Ir;
        if let Some(c) = self.lam_codes.borrow().get(&f) {
            return c.clone();
        }
        let p = &self.gen.p;
        let r = (|| {
            let src = p.lambdas.get(&f)?;
            let Ir::Lam(o, _) = &*src.ir else { return None };
            let mut free = std::collections::BTreeSet::new();
            super::ir::free_vars(&src.ir, &mut free);
            if !free.iter().all(|x| src.captured.contains(x)) {
                return None;
            }
            let m = src.captured.len();
            let body = super::ir::rename(&src.ir, &|x| m - 1 - src.captured.iter().position(|c| *c == x).expect("a captured variable"));
            let ir = (0..m).fold(body, |b, _| Ir::Lam(*o, Arc::new(b)));
            let specs = p.specs.borrow();
            // A copy made where a call was folded is this program's: the
            // call it replaced is put back.
            let ir = super::spec::unfolded(&ir, &specs);
            let mut gs = Vec::new();
            super::ir::globals_in(&ir, &mut gs);
            if gs.iter().any(|d| specs.copy(d.0).is_none() && d.0 as usize >= self.g.defs.len()) {
                return None;
            }
            let ir = super::ir::map_globals(&ir, &|d| {
                specs.copy(d.0).map(|c| match &c.body {
                    super::spec::Body::Term(t) => super::ir::Compiler::new(self.g, c.owner).go_pub(t),
                    super::spec::Body::Folded { .. } => unreachable!("put back above"),
                    super::spec::Body::Lambda => unreachable!("no code names a lambda's copy"),
                })
            });
            if !first_order_free(&ir) {
                return None;
            }
            Some(Arc::new(super::lower::LamCode::new(Arc::new(ir), m)))
        })();
        self.lam_codes.borrow_mut().insert(f, r.clone());
        r
    }

    /// A value of type `ty` (a closed type) as a term, where it has one
    /// (staging, §8.9). The type tells what the value alone doesn't: a
    /// type stored as its one kept field (#170) is that field, a string is
    /// its bytes.
    pub fn reify_as(&self, v: W, ty: &Tm) -> Option<Tm> {
        self.reify_typed(v, Some(ty))
    }

    /// A value as a term, where it has one (staging, §8.9).
    pub fn reify(&self, v: W) -> Option<Tm> {
        self.reify_typed(v, None)
    }

    /// A literal, `()`, or a known value (`Tm::Known`): a graph built by a
    /// depth-first walk with a stack of its own, so a value of any depth
    /// takes the same stack, and each object and type it is read at once.
    fn reify_typed(&self, v: W, ty: Option<&Tm>) -> Option<Tm> {
        let mut r = Reifier { ev: self, b: Builder::default(), types: Vec::new(), type_ids: HashMap::new(), field_types: HashMap::new(), done: Default::default(), held: Vec::new(), codes: None };
        let t = ty.map(|t| r.intern(t.clone()));
        let root = r.run((v, t));
        for x in std::mem::take(&mut r.held) {
            self.release(x);
        }
        let root = root?;
        let k = Arc::new(r.b.finish());
        Some(match k.node(root) {
            Node::Unit | Node::Erased | Node::Con(..) | Node::Tuple(_) | Node::Array(..) | Node::Closure(_) | Node::Pap(_) | Node::Size(_) => Tm::Known(crate::known::Value::new(k, root)),
            _ => Tm::Lit(k.lit(root)?),
        })
    }
}

/// A word, and the type it is read at (an index into `Reifier::types`), if
/// one is known.
type Key = (W, Option<usize>);

/// What a word read at a type is made of: a node at once, or parts to read
/// first and how to make its node from theirs.
enum Step {
    Leaf(Node),
    Parts(Make, Vec<Key>),
}

enum Make {
    /// The same value at another type (an alias, unfolded).
    Same,
    Con(ConId),
    /// A type stored as its field `k` of `n`: its constructor, the others
    /// erased.
    Kept(ConId, usize, usize),
    Tuple,
    /// An array laid out by this layout's code.
    Array(u8),
    Pap,
    /// A size: its parts and its numbers.
    Size,
    /// A lambda's closure: its code given the values it captured.
    Lam(Arc<super::lower::LamCode>),
}

/// Whose code a function's address is: a definition's or a constructor's
/// (a known closure's code), or lambda function `f`'s.
#[derive(Clone)]
enum Whose {
    Known(crate::known::Code),
    Lambda(u32),
}

/// Whether code's static data holds no function of a program's
/// first-order code (`SNode::Code`), which another program can't name.
fn first_order_free(ir: &super::ir::Ir) -> bool {
    match ir {
        super::ir::Ir::Static(v, id) => v.reachable(*id).iter().all(|x| !matches!(v.node(*x), super::lower::SNode::Code(_))),
        _ => ir.subterms().iter().all(|(x, _)| first_order_free(x)),
    }
}

struct Reifier<'a, 'g> {
    ev: &'a Evaluator<'g>,
    b: Builder,
    /// Types met, by index; `type_ids` finds one by its `Debug` form.
    types: Vec<Tm>,
    type_ids: HashMap<String, usize>,
    /// A field's type at a type: by constructor, the type's index, field.
    /// Only one not computed from the earlier fields.
    field_types: HashMap<(ConId, usize, usize), Option<usize>>,
    /// The node of each word read at each type.
    done: crate::known::FxMap<Key, u32>,
    /// Elements read from arrays (new references), released at the end:
    /// alive until then, so no word read stands for two values.
    held: Vec<W>,
    /// Whose code each code address is (`Evaluator::codes`), once needed.
    codes: Option<HashMap<u64, Whose>>,
}

impl Reifier<'_, '_> {
    fn intern(&mut self, t: Tm) -> usize {
        let key = format!("{t:?}");
        if let Some(&i) = self.type_ids.get(&key) {
            return i;
        }
        self.types.push(t);
        self.type_ids.insert(key, self.types.len() - 1);
        self.types.len() - 1
    }

    /// Field `k` of constructor `c`'s type at type `t`, for a value whose
    /// fields' words `field` gives, where it is known.
    fn field_type(&mut self, c: ConId, t: usize, k: usize, field: &dyn Fn(usize) -> W) -> Option<usize> {
        if let Some(r) = self.field_types.get(&(c, t, k)) {
            return *r;
        }
        let Tm::TyConApp(_, args) = &self.types[t] else { return None };
        let args = args.clone();
        let ft = self.ev.field_type_at(c, k, &args, field).map(|ft| self.intern(ft));
        let mut free = std::collections::BTreeSet::new();
        crate::core::free_vars(&self.ev.g.cons[c.0 as usize].fields[k].3, 0, &mut free);
        if free.iter().all(|i| *i >= k) {
            self.field_types.insert((c, t, k), ft);
        }
        ft
    }

    /// The graph's node of `root`: a depth-first walk, its stack a vector.
    fn run(&mut self, root: Key) -> Option<u32> {
        struct Frame {
            key: Key,
            make: Make,
            parts: Vec<Key>,
            next: usize,
        }
        let mut stack: Vec<Frame> = Vec::new();
        let visit = |me: &mut Self, key: Key, stack: &mut Vec<Frame>| -> Option<()> {
            if me.done.contains_key(&key) {
                return Some(());
            }
            match me.step(key)? {
                Step::Leaf(n) => {
                    let id = me.b.add(n);
                    me.done.insert(key, id);
                }
                Step::Parts(make, parts) => stack.push(Frame { key, make, parts, next: 0 }),
            }
            Some(())
        };
        visit(self, root, &mut stack)?;
        while let Some(top) = stack.last_mut() {
            if top.next < top.parts.len() {
                let key = top.parts[top.next];
                top.next += 1;
                visit(self, key, &mut stack)?;
                continue;
            }
            let f = stack.pop().expect("a frame");
            let ids: Vec<u32> = f.parts.iter().map(|k| self.done[k]).collect();
            let id = match f.make {
                Make::Same => ids[0],
                Make::Con(c) => self.b.add(Node::Con(c, ids.into())),
                Make::Kept(c, k, n) => {
                    let unit = self.b.add(Node::Unit);
                    let fields: Vec<u32> = (0..n).map(|j| if j == k { ids[0] } else { unit }).collect();
                    self.b.add(Node::Con(c, fields.into()))
                }
                Make::Tuple if ids.is_empty() => self.b.add(Node::Unit),
                Make::Tuple => self.b.add(Node::Tuple(ids.into())),
                Make::Array(l) => self.b.add(Node::Array(l, ids.into())),
                Make::Pap => self.b.add(Node::Pap(ids.into())),
                Make::Size => self.b.add(Node::Size(ids.into())),
                Make::Lam(code) => {
                    let clo = self.b.add(Node::Closure(crate::known::Code::Lam(code)));
                    let parts: Vec<u32> = std::iter::once(clo).chain(ids).collect();
                    self.b.add(Node::Pap(parts.into()))
                }
            };
            self.done.insert(f.key, id);
        }
        self.done.get(&root).copied()
    }

    /// What `v` read at type `t` is made of; `None` if it has no term.
    fn step(&mut self, (v, t): Key) -> Option<Step> {
        let g = self.ev.g;
        if let Some(t) = t {
            if let Some(u) = picked(g, &self.types[t]) {
                return Some(Step::Parts(Make::Same, vec![(v, Some(self.intern(u)))]));
            }
            match self.types[t].clone() {
                Tm::Def(_) => {
                    return Some(match unfolded(g, &self.types[t]) {
                        Some(u) => Step::Parts(Make::Same, vec![(v, Some(self.intern(u)))]),
                        None => Step::Parts(Make::Same, vec![(v, None)]),
                    });
                }
                // A plain product with no fields: `()`'s word (§14).
                Tm::TyConApp(id, _) if v == w::UNIT && g.plain_con(id).is_some_and(|c| g.cons[c.0 as usize].fields.is_empty()) => {
                    return Some(Step::Leaf(Node::Con(g.plain_con(id).expect("a plain product"), Box::new([]))));
                }
                // A plain product, flat (§14): its fields, the last the rest
                // of its words where that is laid out in place (a new
                // reference, held until the end).
                Tm::TyConApp(id, _) if w::is_ptr(v) && w::kind(v) == w::K_TUPLE && g.plain_con(id).is_some() => {
                    let c = g.plain_con(id).expect("a plain product");
                    let nf = g.cons[c.0 as usize].fields.len();
                    let n = w::nfields(v);
                    if n >= nf {
                        let mut parts: Vec<Key> = (0..nf - 1).map(|i| (w::slot(v, i), self.field_type(c, t, i, &|j| w::slot(v, j)))).collect();
                        let last = if n == nf {
                            w::slot(v, nf - 1)
                        } else {
                            let rest = checkers_rt::ops::ck_tuple_rest(v, (nf - 1) as W);
                            self.held.push(rest);
                            rest
                        };
                        parts.push((last, self.field_type(c, t, nf - 1, &|j| w::slot(v, j))));
                        return Some(Step::Parts(Make::Con(c), parts));
                    }
                }
                // A string is stored as its bytes (#170).
                Tm::TyConApp(id, _) if Some(id) == g.well_known.string && w::is_ptr(v) && w::kind(v) == w::K_BYTES => {
                    return Some(Step::Leaf(Node::Str(Box::from(w::str_of(v)))));
                }
                Tm::TyConApp(id, args) if Some(id) == g.well_known.array && w::is_ptr(v) && w::kind(v) == checkers_rt::array::K_ARRAY && args.len() == 1 => {
                    let elem = self.intern(args[0].clone());
                    return Some(self.array(v, Some(elem)));
                }
                Tm::TyConApp(id, _) => {
                    if let Some((c, k)) = unboxed_con(g, id) {
                        if g.is_dict_type_field(c, k) {
                            return None;
                        }
                        let n = g.cons[c.0 as usize].fields.len();
                        let ft = self.field_type(c, t, k, &|_| w::ERASED);
                        return Some(Step::Parts(Make::Kept(c, k, n), vec![(v, ft)]));
                    }
                    if let Some(c) = w::con_of(v) {
                        let ci = &g.cons[c as usize];
                        if ci.ty == id && (w::is_nullary(v) || w::nfields(v) == ci.fields.len()) {
                            let c = ConId(c);
                            if w::is_nullary(v) {
                                return Some(Step::Leaf(Node::Con(c, Box::new([]))));
                            }
                            let parts = (0..w::nfields(v)).map(|i| (w::field(v, i), self.field_type(c, t, i, &|j| w::field(v, j)))).collect();
                            return Some(Step::Parts(Make::Con(c), parts));
                        }
                    }
                }
                _ => {}
            }
            // What the type doesn't tell: by the value.
            return Some(Step::Parts(Make::Same, vec![(v, None)]));
        }
        if checkers_rt::obj::is_num(v) {
            let n = checkers_rt::obj::num_of(v);
            let lit = Lit::int(n.to_string().parse().ok()?);
            return Some(Step::Leaf(match lit {
                Lit::Num(n) => Node::Int(n),
                Lit::Big(n) => Node::Big((*n).clone()),
                _ => unreachable!("a number"),
            }));
        }
        if v == w::ERASED {
            return Some(Step::Leaf(Node::Erased));
        }
        if v == w::UNIT {
            return Some(Step::Leaf(Node::Unit));
        }
        if let Some(c) = w::con_of(v) {
            let c = ConId(c);
            if w::is_nullary(v) {
                return Some(Step::Leaf(Node::Con(c, Box::new([]))));
            }
            return Some(Step::Parts(Make::Con(c), (0..w::nfields(v)).map(|i| (w::field(v, i), None)).collect()));
        }
        if !w::is_ptr(v) {
            return None;
        }
        match w::kind(v) {
            w::K_BYTES => Some(Step::Leaf(Node::Bytes(Box::from(w::blob(v))))),
            w::K_TUPLE => Some(Step::Parts(Make::Tuple, (0..w::nfields(v)).map(|i| (w::slot(v, i), None)).collect())),
            checkers_rt::array::K_ARRAY => Some(self.array(v, None)),
            // A definition's or a constructor's function, with no free
            // variables, by its code; a lambda's closure, by its code and
            // the values it captured.
            w::K_CLO => {
                let codes = self.codes.get_or_insert_with(|| self.ev.codes());
                match self.ev.closure_code(codes, v)? {
                    crate::known::Code::Lam(lam) if lam.captured > 0 => {
                        Some(Step::Parts(Make::Lam(lam), (0..w::nfields(v)).map(|i| (w::slot(v, i + 1), None)).collect()))
                    }
                    c => Some(Step::Leaf(Node::Closure(c))),
                }
            }
            // Its parts and its numbers, all added.
            w::K_SIZE => {
                let numbers = checkers_rt::obj::of_num(checkers_rt::size::numbers(v));
                self.held.push(numbers);
                Some(Step::Parts(Make::Size, vec![(w::slot(v, 0), None), (numbers, None)]))
            }
            // Its function, then the arguments it holds.
            w::K_PAP => Some(Step::Parts(Make::Pap, (0..=w::nfields(v)).map(|i| (w::slot(v, i), None)).collect())),
            _ => None,
        }
    }

    /// An array's elements (`K_ARRAY`), each read at type `elem`.
    fn array(&mut self, v: W, elem: Option<usize>) -> Step {
        let items = self.ev.within(|| checkers_rt::array::items(v));
        let parts = items.iter().map(|x| (*x, elem)).collect();
        self.held.extend(items);
        Step::Parts(Make::Array(checkers_rt::array::layout(v) as u8), parts)
    }
}

/// What showing a value (`Evaluator::show_typed`) has left to write.
enum Shown {
    /// A value of the type, in argument position if the number is not 0.
    Val(W, u8, Rc<Tm>),
    /// A value shown by the runtime, in argument position.
    Derived(W),
    Text(&'static str),
    /// A list's elements from this cell on; `first`: none written yet.
    List(W, Rc<Tm>, bool),
    /// A new reference, held until what came before it is written.
    Release(W),
}

/// The constructor of type `id` and its one kept field, if the type is
/// stored as that field (#170).
fn unboxed_con(g: &Globals, id: crate::core::TyId) -> Option<(ConId, usize)> {
    let ctors = &g.tys[id.0 as usize].ctors;
    let c = *ctors.first()?;
    g.unboxed_field(c).map(|k| (c, k))
}

/// The type an alias names, as a closed term, if `ty` unfolds.
fn unfolded(g: &Globals, ty: &Tm) -> Option<Tm> {
    let v = crate::core::eval(g, &crate::core::Env::new(), ty);
    let u = crate::core::unfold(g, &v)?;
    Some(crate::core::quote(g, 0, &crate::core::force(g, u)))
}

/// A string literal as the lexer reads it, escaped as `std.string`'s
/// `Debug String` escapes it.
fn string_literal(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if (c as u32) < 0x20 || (0x7f..0xa0).contains(&(c as u32)) => out.push_str(&format!("\\u{{{:x}}}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A character literal as the lexer reads it.
fn char_literal(c: char) -> String {
    let body = match c {
        '\'' => "\\'".to_string(),
        '\\' => "\\\\".to_string(),
        '\n' => "\\n".to_string(),
        '\t' => "\\t".to_string(),
        '\r' => "\\r".to_string(),
        c if c.is_control() => format!("\\u{{{:x}}}", c as u32),
        c => c.to_string(),
    };
    format!("c'{body}'")
}

/// The prelude's `size`.
fn size_fn(g: &Globals) -> Option<crate::core::DefId> {
    (0..g.defs.len() as u32).map(crate::core::DefId).find(|d| g.is_size(*d))
}

/// The type a closed `ty` computes to, where it is a call of a function
/// giving one (`pick True`) or a `match`: a type, or an alias's name.
/// Whatever its functions' modules hide (§6): it is what the value is
/// stored as.
fn picked(g: &Globals, ty: &Tm) -> Option<Tm> {
    if !matches!(ty, Tm::App(..) | Tm::Case(..) | Tm::Let(..) | Tm::Field(..)) {
        return None;
    }
    crate::core::with_all_open(g, || {
        let mut v = crate::core::force_cases(g, crate::core::eval(g, &crate::core::Env::new(), ty));
        while matches!(&v, crate::core::Val::Neutral(crate::core::Head::Def(_), sp) if !sp.is_empty()) {
            v = crate::core::force_cases(g, crate::core::unfold(g, &v)?);
        }
        let t = crate::core::quote(g, 0, &v);
        matches!(t, Tm::Def(_) | Tm::TyCon(_) | Tm::TyConApp(..) | Tm::Pi(..)).then_some(t)
    })
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, Barrier};

    /// A thread that makes the evaluator for program `src`, reaches `made`,
    /// then at `go` runs the program's own closed lemmas: the ones false.
    fn checks_of(src: &'static str, made: Arc<Barrier>, go: Arc<Barrier>) -> std::thread::JoinHandle<Vec<String>> {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn(move || {
                let (c, e) = crate::elaborate("prog.ck", src, std::path::Path::new(""));
                assert_eq!(c.errors(), 0, "{}", c.report());
                let (e, user) = e.unwrap();
                let mut ev = super::Evaluator::new(&e.g);
                made.wait();
                go.wait();
                let mut out = Vec::new();
                for l in e.closed_lemmas.iter().filter(|l| l.module == user) {
                    let tm = crate::core::zonk_metas(&e.g, 0, &l.tm);
                    ev.may_call(e.may_run(&l.module, l.span, l.def, &[&tm], &mut Default::default()).unwrap());
                    let v = ev.eval(&tm).unwrap();
                    if ev.is_false(v) {
                        out.push(format!("{user}: the lemma at {}..{} is false", l.span.start, l.span.end));
                    }
                    ev.release(v);
                }
                out
            })
            .unwrap()
    }

    /// Two programs checked at the same time in one process (the unit
    /// tests, a language server): the second's evaluator is made while the
    /// first's is in use, and each still shows values with its own
    /// constructors and `Debug` instances.
    #[test]
    fn each_program_evaluates_with_its_own_descriptor() {
        const A: &str = "module a\n\nimport std.string (debug)\n\nrecord Apple\n    n~Int\n\nlemma debug_apple\n    ensures debug (Apple 1) == \"Apple 1\"\n\nlemma debug_string\n    ensures debug \"ab\" == \"\\\"ab\\\"\"\n";
        const B: &str = "module b\n\nimport std.string (debug)\n\nrecord Berry\n    n~Int\n\nrecord Cherry\n    n~Int\n\nlemma debug_records\n    ensures debug (Berry 1) == \"Berry 1\" and debug (Cherry 2) == \"Cherry 2\"\n\nlemma debug_string\n    ensures debug \"ab\" == \"\\\"ab\\\"\"\n";
        let (a_made, b_made, go) = (Arc::new(Barrier::new(2)), Arc::new(Barrier::new(2)), Arc::new(Barrier::new(2)));
        // `a` makes its evaluator, then `b` its own, then both evaluate.
        let a = checks_of(A, a_made.clone(), go.clone());
        a_made.wait();
        let b = checks_of(B, b_made.clone(), go);
        b_made.wait();
        let (a, b) = (a.join().unwrap(), b.join().unwrap());
        assert!(a.is_empty() && b.is_empty(), "{a:?} {b:?}");
    }
}
