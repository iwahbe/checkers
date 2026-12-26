//! Arithmetic keeps constant bounds (#616): the result of `+ - * / %` on
//! operands whose bounds are constants is that range, an anonymous
//! refinement `(n~Nat, 1 <= n, n <= 256)`, laid out in arrays by the
//! narrowest layout that holds it (#624 e).

use super::*;
use crate::native::called::{Called, Reach, Reached};
pub use crate::range::{combine, Range};
use checkers_rt::array::Layout;

/// The narrowest array layout holding `r` (#616 d), as `Layout`'s code.
pub fn layout_for(r: Range) -> u8 {
    let (Some(lo), Some(hi)) = (r.lo, r.hi) else { return Layout::Words as u8 };
    let fits = |a: i128, b: i128| a <= lo && hi <= b;
    let l = if fits(0, 255) {
        Layout::U8
    } else if fits(-128, 127) {
        Layout::I8
    } else if fits(0, 65535) {
        Layout::U16
    } else if fits(0, u32::MAX as i128) {
        Layout::U32
    } else if fits(i32::MIN as i128, i32::MAX as i128) {
        Layout::I32
    } else if fits(0, u64::MAX as i128) {
        Layout::U64
    } else if fits(i64::MIN as i128, i64::MAX as i128) {
        Layout::I64
    } else {
        Layout::Words
    };
    l as u8
}

/// What a predicate says of the bounds of `Var(subject)`: a comparison of
/// it with a constant, an integer known at compile time (`constant`).
pub(super) fn subject_range(t: &Tm, subject: usize, constant: &dyn Fn(&Tm) -> Option<i128>) -> Range {
    let Tm::PrimApp(p, args, _) = t else { return Range::ANY };
    let (Some(a), Some(b)) = (args.first(), args.get(1)) else { return Range::ANY };
    let subject = |x: &Tm| matches!(x, Tm::Var(v) if *v == subject);
    // Put it as `n op c`.
    let constant = |x: &Tm| if subject(x) { None } else { constant(x) };
    let (op, c) = match (subject(a), subject(b), constant(a), constant(b)) {
        (true, _, _, Some(c)) => (p.clone(), c),
        (_, true, Some(c), _) => (
            match p {
                Prim::Lt => Prim::Gt,
                Prim::Le => Prim::Ge,
                Prim::Gt => Prim::Lt,
                Prim::Ge => Prim::Le,
                other => other.clone(),
            },
            c,
        ),
        _ => return Range::ANY,
    };
    match op {
        Prim::Lt => Range { lo: None, hi: c.checked_sub(1) },
        Prim::Le => Range { lo: None, hi: Some(c) },
        Prim::Gt => Range { lo: c.checked_add(1), hi: None },
        Prim::Ge => Range { lo: Some(c), hi: None },
        Prim::Eq => Range::exact(c),
        _ => Range::ANY,
    }
}

/// The predicates saying a number `n` (variable 0) is in `r`, with their
/// text: `n == c` for one value, else `lo <= n` and `n <= hi` for the
/// bounds there are (no `0 <= n` of a `Nat`, `nat`).
pub(super) fn range_preds(r: Range, nat: bool) -> Vec<(Tm, Text)> {
    // `n < 0` is `-(-n)`, and `-i128::MIN` is a `Big` literal.
    let lit = |n: i128| if n < 0 { Tm::PrimApp(Prim::Neg, vec![Tm::Lit(Lit::int(-num_bigint::BigInt::from(n)))], crate::core::Pos::NONE) } else { Tm::Lit(Lit::Num(n)) };
    let mut preds = Vec::new();
    match (r.lo, r.hi) {
        // One value: `n == c`.
        (Some(lo), Some(hi)) if lo == hi => preds.push((Tm::PrimApp(Prim::Eq, vec![Tm::Var(0), lit(lo)], crate::core::Pos::NONE), text!("n == {lo}"))),
        _ => {
            if let Some(lo) = r.lo.filter(|l| !nat || *l > 0) {
                preds.push((Tm::PrimApp(Prim::Le, vec![lit(lo), Tm::Var(0)], crate::core::Pos::NONE), text!("{lo} <= n")));
            }
            if let Some(hi) = r.hi {
                preds.push((Tm::PrimApp(Prim::Le, vec![Tm::Var(0), lit(hi)], crate::core::Pos::NONE), text!("n <= {hi}")));
            }
        }
    }
    preds
}

/// The most function entries and loop iterations native code may make in a
/// development build computing a constant that only code generation wants
/// (§8.9, `checkers_rt::prog::ck_tick`): a cost bound, which changes only
/// the code generated. Types and proofs compute their values to completion.
pub const CODEGEN_WORK: u64 = 10_000_000;

impl Elab {
    /// The constant bounds of a number type, if it is one: its aliases'
    /// predicates, down to `Int`.
    pub fn type_range(&self, ty: &Val) -> Option<Range> {
        let mut r = Range::ANY;
        let mut v = crate::core::force_meta(&self.g, ty.clone());
        // However many aliases: unfolding them ends (see `core::unfold`).
        loop {
            if let Val::Neutral(Head::Def(d), sp) = &v {
                if sp.is_empty() {
                    if let Some(preds) = self.alias_preds.get(d) {
                        for p in preds {
                            r = r.meet(subject_range(&p.tm, 0, &|t| self.constant(t)));
                        }
                    }
                }
            }
            match crate::core::unfold(&self.g, &v) {
                Some(u) => v = crate::core::force_meta(&self.g, u),
                None => break,
            }
        }
        match v {
            Val::TyCon(id, _) if Some(id) == self.g.well_known.int => Some(r),
            _ => None,
        }
    }

    /// The constant bounds of each of a function signature's binders, then
    /// of its result (`Globals::bounds`): its type's, met with what its
    /// preconditions (postconditions, for the result) say of it alone.
    /// `preds` are over the binders and then the result.
    pub fn signature_bounds(&self, binders: &[(Name, Mult, Icit, Tm)], result: &Tm, preds: &[Pred]) -> Vec<Option<Range>> {
        let nb = binders.len();
        (0..=nb)
            .map(|k| {
                let ty = if k < nb { &binders[k].3 } else { result };
                let env = (0..k).map(Val::var).collect::<crate::core::Env>();
                let mut r = self.type_range(&eval(&self.g, &env, ty))?;
                for p in preds.iter().filter(|p| p.is_post == (k == nb)) {
                    r = r.meet(subject_range(&p.tm, nb - k, &|t| self.constant(t)));
                }
                (r != Range::ANY).then_some(r)
            })
            .collect()
    }

    /// An operand's value as a constant, in context `cx`: an integer known
    /// at compile time (§8.9). An operation's range is its type's (#616):
    /// it isn't evaluated again, which would walk every operator chained
    /// below it.
    pub fn known_int(&self, cx: &Cx, t: &Tm) -> Option<i128> {
        match t {
            Tm::Lit(Lit::Num(n)) => Some(*n),
            Tm::PrimApp(Prim::Neg, a, _) => self.known_int(cx, a.first()?).and_then(|n| n.checked_neg()),
            Tm::PrimApp(..) | Tm::Lit(_) => None,
            // A `let` bound to a known value stands for it.
            _ => match &*self.known_partly(cx, cx.lvl(), t)? {
                Tm::Lit(Lit::Num(n)) => Some(*n),
                _ => None,
            },
        }
    }

    /// What local `l` is known to be at compile time (§8.9), as a term over
    /// the locals before it: a literal, a closed term, or a tuple,
    /// constructor or function whose parts are known as far as they are;
    /// `None` if it depends on a runtime value some other way. Decided once,
    /// from the term that defined it (`Local::def`), and kept
    /// (`Local::known`): what a local is known to be takes work in
    /// proportion to its term, not to its value, which may hold every
    /// value computed before it.
    pub fn known_local(&self, cx: &Cx, l: usize) -> Option<Rc<Tm>> {
        // Each local undecided that `l`'s term reaches, lowest first: one's
        // term mentions only locals before it, decided by then. A loop, not
        // recursion, however long the chain of locals.
        let mut todo = vec![l];
        let mut undecided = std::collections::BTreeSet::new();
        while let Some(m) = todo.pop() {
            let local = &cx.locals[m];
            if local.known.get().is_some() || !undecided.insert(m) {
                continue;
            }
            if let Some(t) = &local.def {
                let mut free = std::collections::BTreeSet::new();
                crate::core::free_vars(t, 0, &mut free);
                todo.extend(free.into_iter().filter_map(|i| m.checked_sub(1 + i)));
            }
        }
        for m in undecided {
            let local = &cx.locals[m];
            let known = match &local.def {
                Some(t) => self.known_partly(cx, m, t),
                // A parameter, or a variable a `match` binds.
                None if local.bound => None,
                // Defined by a value alone.
                None => self.known_in(cx, &cx.env[m]).map(|l| Rc::new(Tm::Lit(l))),
            };
            let _ = local.known.set(known);
        }
        cx.locals[l].known.get().cloned().flatten()
    }

    /// What `t`, a term over the first `depth` locals, is known to be at
    /// compile time, as `known_local` says of a local: `t` with each local
    /// it mentions replaced by what that is known to be, evaluated with the
    /// rest as variables. A value that depends on a runtime value is never
    /// looked into, nor is a call on one.
    fn known_partly(&self, cx: &Cx, depth: usize, t: &Tm) -> Option<Rc<Tm>> {
        fn subst(t: &Tm, n: usize, f: &dyn Fn(usize, usize) -> Tm) -> Tm {
            match t {
                Tm::Var(i) if *i >= n => f(i - n, n),
                _ => t.map_sub(|x, k| subst(x, n + k, f)),
            }
        }
        // A known local's term is over the locals before it: under `n`
        // binders of `t`, its variables move out past `i + 1` locals.
        let t = subst(t, 0, &|i, n| match depth.checked_sub(1 + i).and_then(|m| self.known_local(cx, m)) {
            Some(k) => crate::core::rename_free(&k, 0, &|x| x + i + 1 + n),
            None => Tm::Var(i + n),
        });
        // The variables left, renumbered `0..k`: evaluating needs `k`
        // values, not one for every local in scope.
        let mut free = std::collections::BTreeSet::new();
        crate::core::free_vars(&t, 0, &mut free);
        let levels: Vec<usize> = free.iter().rev().map(|i| depth - 1 - i).collect();
        let k = levels.len();
        let dense = |i: usize| k - 1 - levels.binary_search(&(depth - 1 - i)).unwrap();
        let env = (0..k).map(Val::var).collect::<crate::core::Env>();
        // With variables left, no definition is unfolded: a call is known
        // only on known values (§8.9), and one on a runtime value would
        // unfold every function below it, once for each path to it. A call
        // on known values alone is computed below, by `known_value`.
        let reduce = || {
            let v = eval(&self.g, &env, &crate::core::rename_free(&t, 0, &dense));
            match crate::core::known_lit(&self.g, v.clone()) {
                Some(l) => Err(l),
                None => Ok(quote(&self.g, k, &v)),
            }
        };
        let t = match if k > 0 { crate::core::without_delta(&self.g, reduce) } else { reduce() } {
            Err(l) => return Some(Rc::new(Tm::Lit(l))),
            Ok(t) => t,
        };
        if let Some(l) = self.known_value(&t) {
            return Some(Rc::new(Tm::Lit(l)));
        }
        if let Some(c) = runtime_closed(&self.g, &t) {
            return Some(Rc::new(c));
        }
        // Open, but a structure: a part of it may be known.
        match t.head() {
            Tm::ConApp(..) | Tm::Con(_) | Tm::Lam(..) => {
                Some(Rc::new(crate::core::rename_free(&t, 0, &|j| depth - 1 - levels[k - 1 - j])))
            }
            _ => None,
        }
    }

    /// A closed term's value as a constant: an integer known at compile time.
    pub fn constant(&self, t: &Tm) -> Option<i128> {
        match t {
            Tm::Lit(Lit::Num(n)) => Some(*n),
            Tm::PrimApp(Prim::Neg, a, _) => self.constant(a.first()?).and_then(|n| n.checked_neg()),
            _ => match self.known_value(t)? {
                Lit::Num(n) => Some(n),
                _ => None,
            },
        }
    }

    /// The literal value `v` (in context `cx`) is known to be at compile
    /// time, if it depends on no runtime value (`known_value`).
    pub fn known_in(&self, cx: &Cx, v: &Val) -> Option<Lit> {
        if let Some(l) = crate::core::known_lit(&self.g, v.clone()) {
            return Some(l);
        }
        self.known_value(&quote(&self.g, cx.lvl(), v))
    }

    /// The literal a closed term is known to be at compile time (§8.9): a
    /// literal, a named constant, or a call of total functions on known
    /// values, sealed or not. The type checker's evaluation computes it
    /// where it can, within its steps; else it runs as native code, as
    /// staging runs compile-time code, once every function it reaches is
    /// total and its module proved, and the preconditions of the calls in
    /// `t` hold: then it ends (§8.9). A computation that fails, or that
    /// can't run yet, isn't known: never an error. Results are kept per
    /// term (per function and arguments).
    pub fn known_value(&self, t: &Tm) -> Option<Lit> {
        self.known_value_within(t, u64::MAX)
    }

    /// `known_value`, giving up after `work` function entries and loop
    /// iterations of native code (`CODEGEN_WORK`); a value given up on
    /// isn't kept, so it is computed again if asked for without a limit.
    pub fn known_value_within(&self, t: &Tm, work: u64) -> Option<Lit> {
        match self.known_term_within(t, None, work)? {
            Tm::Lit(l) => Some(l),
            _ => None,
        }
    }

    /// The value closed term `t` is known to be at compile time, of any
    /// type that has a term (§8.9): a literal, `()`, or a known value
    /// (`Tm::Known`). `ty`, the closed type it has where it is known, tells
    /// how to read it back (a type stored as its one field, a string). As
    /// `known_value` computes it; `work` as `known_value_within`.
    pub fn known_term_within(&self, t: &Tm, ty: Option<&Tm>, work: u64) -> Option<Tm> {
        self.known_term_in(t, ty, work, &mut None)
    }

    /// `known_term_within`, running native code in `ev` (made on first
    /// use): many values computed together share its compiled code.
    pub fn known_term_in<'g>(&'g self, t: &Tm, ty: Option<&Tm>, work: u64, ev: &mut Option<crate::native::eval::Evaluator<'g>>) -> Option<Tm> {
        if let Tm::Lit(_) | Tm::Known(_) = t {
            return Some(t.clone());
        }
        let t = &runtime_closed(&self.g, t)?;
        let key = format!("{t:?}|{ty:?}");
        if let Some(k) = self.known_cache.borrow().get(&key) {
            return k.clone();
        }
        if !self.functions_proved(t) {
            // Not known yet, however it would be computed: a function it
            // calls runs only once its module is proved.
            return None;
        }
        if let Some(l) = crate::core::known_lit(&self.g, eval(&self.g, &crate::core::Env::new(), t)) {
            self.known_cache.borrow_mut().insert(key, Some(Tm::Lit(l.clone())));
            return Some(Tm::Lit(l));
        }
        // Not known yet otherwise: a function it needs may be checked later.
        let called = self.runnable(t)?;
        if !self.preconditions_hold(t, 0, work) {
            // A total function ends where its preconditions hold: outside
            // them its value isn't known, and the call's precondition is
            // reported where it is proved.
            self.known_cache.borrow_mut().insert(key, None);
            return None;
        }
        // Kept from an earlier build, if nothing it can run has changed.
        let disk = crate::verify::cache_dir().map(|_| self.g.known_disk.borrow_mut().key(&self.g, t, ty));
        if let Some(v) = disk.as_ref().and_then(|d| self.g.known_disk.borrow_mut().recall(&self.g, d)) {
            self.known_cache.borrow_mut().insert(key, Some(v.clone()));
            return Some(v);
        }
        if std::env::var_os("CHECKERS_KNOWN_TRACE").is_some() {
            eprintln!("known value computed: {}", crate::core::show(&self.g, &[], t));
        }
        let ev = ev.get_or_insert_with(|| crate::native::eval::Evaluator::new(&self.g));
        ev.may_call(called);
        let k = match ev.eval_limited(t, work) {
            Ok(v) => {
                let r = match ty {
                    Some(ty) => ev.reify_as(v, ty),
                    None => ev.reify(v),
                };
                ev.release(v);
                r
            }
            Err(e) if e.contains(checkers_rt::prog::WORK_LIMIT) => return None,
            // A runtime error: not known.
            Err(_) => None,
        };
        if let (Some(d), Some(v)) = (&disk, &k) {
            self.g.known_disk.borrow_mut().store(&self.g, d, v);
        }
        self.known_cache.borrow_mut().insert(key, k.clone());
        k
    }

    /// Do the preconditions of every call in closed term `t` (outside
    /// lambdas: those calls' preconditions are their caller's to prove)
    /// hold for its arguments, as values known at compile time? `depth`
    /// counts preconditions of preconditions; `work`, as `known_value_within`.
    fn preconditions_hold(&self, t: &Tm, depth: usize, work: u64) -> bool {
        fn calls(t: &Tm, out: &mut Vec<Tm>) {
            match t {
                Tm::App(..) => {
                    let (h, args) = t.spine();
                    if let Tm::Def(_) = h {
                        out.push(t.clone());
                    }
                    for a in args {
                        calls(a, out);
                    }
                }
                Tm::Lam(..) => {}
                _ => t.each_sub(|x, n| {
                    if n == 0 {
                        calls(x, out)
                    }
                }),
            }
        }
        let mut found = Vec::new();
        calls(t, &mut found);
        let empty = crate::core::Env::new();
        for c in &found {
            let (h, args) = c.spine();
            let Tm::Def(d) = h else { continue };
            let Some(spec) = self.specs.get(d) else { continue };
            if args.len() < spec.n_binders {
                continue;
            }
            // The spine's arguments, first to last; the result isn't
            // mentioned by a precondition.
            let mut env: Vec<Val> = args.iter().take(spec.n_binders).map(|a| eval(&self.g, &empty, a)).collect();
            env.push(Val::Error);
            for p in spec.preds.iter().filter(|p| !p.is_post) {
                let goal = quote(&self.g, 0, &self.inst_pred(p, env.clone()));
                if self.known_bool(&goal, depth, work) != Some(true) {
                    return false;
                }
            }
        }
        true
    }

    /// The truth of closed `t` at compile time, computed as `known_value`
    /// computes a number.
    fn known_bool(&self, t: &Tm, depth: usize, work: u64) -> Option<bool> {
        match self.truth(t, depth, work) {
            Truth::Known(b) => Some(b),
            Truth::Open | Truth::Unknown => None,
        }
    }

    /// `known_bool`, telling where `t` has none because running it looks at
    /// what isn't known.
    fn truth(&self, t: &Tm, depth: usize, work: u64) -> Truth {
        // Two `ghost` values not known aren't known to be equal.
        if reads_open(&self.g, t) {
            return Truth::Open;
        }
        let wk = &self.g.well_known;
        let saved = self.g.fuel.replace(crate::core::DEFAULT_FUEL);
        let forced = crate::core::force(&self.g, eval(&self.g, &crate::core::Env::new(), t));
        self.g.fuel.set(saved);
        match forced {
            Val::Con(c, _) if Some(c) == wk.true_con => return Truth::Known(true),
            Val::Con(c, _) if Some(c) == wk.false_con => return Truth::Known(false),
            _ => {}
        }
        let Some(t) = &runtime_closed(&self.g, t) else { return Truth::Unknown };
        if depth > 8 {
            return Truth::Unknown;
        }
        let Some(called) = self.runnable(t) else { return Truth::Unknown };
        if !self.preconditions_hold(t, depth + 1, work) {
            return Truth::Unknown;
        }
        let mut ev = crate::native::eval::Evaluator::new(&self.g);
        ev.may_call(called);
        match ev.eval_limited(t, work) {
            Ok(v) => {
                let b = !ev.is_false(v);
                ev.release(v);
                Truth::Known(b)
            }
            Err(e) if looked_at_open(&e) => Truth::Open,
            Err(_) => Truth::Unknown,
        }
    }

    /// Is module `m` proved, with no errors (§8.9)? An imported module is
    /// proved the first time one of its functions would run; the module
    /// being checked, or being proved, isn't yet.
    pub fn module_proved(&self, m: &str) -> bool {
        // A module with errors isn't proved: its broken declarations'
        // obligations are set aside only once the program is checked.
        if self.is_loading(m) || self.proving.borrow().contains(m) || self.diags.iter().any(|(at, d)| at == m && d.is_error()) {
            return false;
        }
        !crate::verify::proved(self, m).diags.iter().any(|d| d.is_error())
    }

    /// Is definition `d` proved (§8.9)? One of a module being checked or
    /// proved, the module checked or an imported one, once it and everything
    /// it reaches are, on demand (`settle`); one of another module, once
    /// that module is proved with no errors (`module_proved`).
    pub fn def_proved(&self, d: DefId) -> bool {
        let m = &self.g.defs[d.0 as usize].module;
        if self.on_demand(m) {
            return self.settle(d);
        }
        self.module_proved(m)
    }

    /// Is module `m` being checked or proved, so that what is proved of it
    /// is proved on demand (`settle`)?
    pub(super) fn on_demand(&self, m: &str) -> bool {
        (*m == *self.cur && self.loading.iter().any(|l| l == m)) || self.proving.borrow().contains(m)
    }

    /// Is every function `t` reaches, through constants and functions'
    /// bodies, proved (`def_proved`, §8.9)? Constants, and
    /// builtins, which have no body, needn't be. Nor what the runtime calls
    /// (`runnable`): the type checker's own evaluation runs no builtin.
    fn functions_proved(&self, t: &Tm) -> bool {
        let mut todo = Vec::new();
        crate::core::defs_in(t, &mut todo);
        let mut seen = HashSet::new();
        while let Some(d) = todo.pop() {
            if self.runnable_defs.borrow().contains(&d) || !seen.insert(d) {
                continue;
            }
            let Some(info) = self.g.defs.get(d.0 as usize) else { return false };
            let Some(b) = &info.body else { continue };
            if matches!(info.ty, Tm::Pi(..)) && !self.def_proved(d) {
                return false;
            }
            crate::core::defs_in(b, &mut todo);
        }
        true
    }

    /// Can `t` run at compile time now? Every definition it reaches has
    /// code (a body, or a builtin of the runtime), is total (not
    /// `partial`), and is proved (`def_proved`), so it ends and calls only
    /// what its callees accept; and nothing in it waits on a cown. So for
    /// what the runtime calls to show and measure the values it does
    /// (`Reach`), which is returned for the evaluator to give it.
    /// Nor does it reach code with a type error, whether or not one is
    /// reported (§12).
    fn runnable(&self, t: &Tm) -> Option<Called> {
        if has_when(t) {
            return None;
        }
        let mut reach = Reach::new(&self.g, Default::default());
        reach.run(t);
        while let Some(x) = reach.next_reached() {
            let d = match x {
                Reached::Def(d) => d,
                Reached::Field(c, k) if self.field_proved(c, k) => continue,
                Reached::Field(..) => return None,
            };
            if self.runnable_defs.borrow().contains(&d) {
                reach.pass(d);
                continue;
            }
            let info = self.g.defs.get(d.0 as usize)?;
            // A `partial` function has a body and is opaque; a builtin has
            // none (its code is the runtime's).
            if info.opaque && info.body.is_some() || self.g.run_time_only.borrow().contains(&d) || !self.def_proved(d) {
                return None;
            }
            match &info.body {
                Some(b) => {
                    if has_when(b) {
                        return None;
                    }
                }
                None => {
                    let full = format!("{}.{}", info.module, info.name);
                    if checkers_rt::builtins::symbol(&full).is_none() && !is_type_former(&info.ty) {
                        return None;
                    }
                }
            }
            reach.enter(d);
        }
        // Each definition reached is in a proved module: it stays runnable.
        // Unless one reached is the printer or `size`: what those call
        // depends on what else runs.
        let stays = (!reach.calls()).then(|| reach.defs().clone());
        let called = reach.called();
        if self.reaches_errors(t, &called) {
            return None;
        }
        self.runnable_defs.borrow_mut().extend(stays.into_iter().flatten());
        Some(called)
    }

    /// An operand's bounds: a constant's own, else its type's.
    pub fn operand_range(&self, c: Option<i128>, ty: &Val) -> Option<Range> {
        match c {
            Some(c) => Some(Range::exact(c)),
            None => self.type_range(ty),
        }
    }

    /// The type of a range (#616 c): `Nat`, `Int`, or an anonymous
    /// refinement of one, made once per range.
    pub fn range_type(&mut self, r: Range) -> Val {
        let nat = r.lo.is_some_and(|l| l >= 0);
        if r == (Range { lo: if nat { Some(0) } else { None }, hi: None }) {
            return if nat { self.nat() } else { self.int() };
        }
        if let Some(d) = self.ranges.get(&(r.lo, r.hi)) {
            return eval(&self.g, &crate::core::Env::new(), &Tm::Def(*d));
        }
        let (base, base_text) = match (nat, self.g.well_known.nat, self.g.well_known.int) {
            (true, Some(n), _) => (Tm::Def(n), self.named_def(n)),
            (_, _, Some(i)) => (Tm::TyCon(i), self.named_ty(i)),
            _ => return self.int(),
        };
        // Its subject a local, as a diagnostic shows it.
        let n = crate::core::mark(crate::core::Marked::Local, "n");
        let local = |t: &Text| crate::core::rename_words(t, &[("n".to_string(), n.clone())]);
        let preds: Vec<Pred> = range_preds(r, nat).into_iter().map(|(tm, text)| Pred { tm, text: local(&text), span: Span::default(), is_post: false, alias: None, via: Default::default() }).collect();
        let marked = text!("({n}~{base_text}, {})", preds.iter().map(|p| p.text.clone()).collect::<Vec<_>>().joined(", "));
        let did = self.new_def(&crate::core::plain(&marked));
        self.g.alias_text.insert(did, marked);
        let info = &mut self.g.defs[did.0 as usize];
        info.body = Some(base);
        info.ty = Tm::Univ(0);
        info.free = true;
        self.alias_preds.insert(did, preds);
        self.g.alias_subject.insert(did, Rc::from("n"));
        self.g.well_known.layouts.push((did, layout_for(r)));
        self.ranges.insert((r.lo, r.hi), did);
        eval(&self.g, &crate::core::Env::new(), &Tm::Def(did))
    }

    /// The join placeholder `expected` is, if it is one (before the first
    /// branch decides it).
    pub fn join_of(&self, expected: &Val) -> Option<MetaId> {
        match expected {
            Val::Neutral(Head::Meta(m), _) if self.joins.contains_key(m) => Some(*m),
            _ => None,
        }
    }

    /// Is `ty` a range this rule made (#616)?
    pub fn is_range(&self, ty: &Val) -> bool {
        matches!(crate::core::force_meta(&self.g, ty.clone()), Val::Neutral(Head::Def(d), _) if self.ranges.values().any(|r| *r == d))
    }

    /// The type an operator's other operand is checked against: a range's
    /// base, so ranges don't spread through it (#616).
    pub fn shared_operand_type(&self, ty: &Val) -> Val {
        if self.is_range(ty) {
            return self.arith_base(ty);
        }
        // A class's type with a base type (#360): its operators are the base's.
        crate::core::class_type_base(&self.g, ty).unwrap_or_else(|| ty.clone())
    }

    /// The type of `lt op rt` (#616): `ty` is the operands' shared
    /// type, `lty` and `rty` their own.
    /// The type of `-x` for a number `x` of type `ty`: its bounds, negated.
    pub fn neg_type(&mut self, ty: &Val) -> Val {
        match self.type_range(ty) {
            Some(r) if r.lo.is_some() || r.hi.is_some() => {
                let neg = |b: Option<i128>| b.and_then(|b| b.checked_neg());
                self.range_type(Range { lo: neg(r.hi), hi: neg(r.lo) })
            }
            _ => self.int(),
        }
    }

    pub fn arith_type(&mut self, op: Prim, lc: Option<i128>, rc: Option<i128>, ty: &Val, lty: &Val, rty: &Val) -> Val {
        let nat_sub = op == Prim::Sub && crate::core::is_nat(&self.g, ty);
        match (self.operand_range(lc, lty), self.operand_range(rc, rty)) {
            (Some(a), Some(b)) => {
                let r = combine(op, a, b, nat_sub);
                // Never wider than the base number type: `Nat` stays `Nat`.
                let base_nat = crate::core::is_nat(&self.g, ty);
                let r = if base_nat { r.meet(Range { lo: Some(0), hi: None }) } else { r };
                self.range_type(r)
            }
            _ => self.arith_base(ty),
        }
    }
}

/// Does `t` wait on a cown (`when`), which compile time can't?
fn has_when(t: &Tm) -> bool {
    matches!(t, Tm::PrimApp(Prim::When, _, _)) || t.any_sub(|x, _| has_when(x))
}

/// `t` as a closed term, if what it computes depends on no variable: its
/// solved unknowns filled in, and in each erased argument (a type, a
/// `ghost` value) that mentions a variable or an unknown, `OPEN_TYPE` for
/// what isn't known (a call's type arguments may still be unknowns while a
/// signature is checked). The value it computes is so whatever that is, or
/// it has none: a run that looks at it ends (`checkers_rt::desc::OPEN`),
/// and a term that would read it isn't closed (`reads_open`), as a
/// precondition does that compares a `ghost` parameter.
fn runtime_closed(g: &Globals, t: &Tm) -> Option<Tm> {
    fn erase(g: &Globals, l: usize, t: &Tm, depth: usize) -> Tm {
        if let Tm::ConApp(c, args) = t {
            // Its type's arguments, which a value doesn't hold.
            let n = g.arity_ty(g.cons[c.0 as usize].ty);
            return Tm::ConApp(*c, args.iter().enumerate().map(|(k, a)| if k < n { open_type(g, l, a, depth) } else { erase(g, l, a, depth) }).collect());
        }
        let Tm::App(..) = t else { return t.map_sub(|x, n| erase(g, l, x, depth + n)) };
        let (h, args) = runtime_spine(g, t);
        let mut out = erase(g, l, h, depth);
        for (a, i, m, at) in args {
            let a = if m == Mult::Zero && !is_closed(a, depth) { open_type(g, l, a, depth) } else { erase(g, l, a, depth) };
            out = Tm::App(Rc::new(out), Rc::new(a), i, m, at);
        }
        out
    }
    let l = crate::core::max_var(t).map_or(0, |m| m + 1);
    let t = crate::core::zonk_metas(g, l, t);
    if reads_open(g, &t) {
        return None;
    }
    let t = erase(g, l, &t, 0);
    is_closed(&t, 0).then_some(t)
}

/// An application's head and arguments, each with the multiplicity its
/// definition's parameter says (quoting doesn't keep them).
#[allow(clippy::type_complexity)]
fn runtime_spine<'a>(g: &Globals, t: &'a Tm) -> (&'a Tm, Vec<(&'a Rc<Tm>, crate::core::Icit, Mult, crate::core::Pos)>) {
    let mut args = Vec::new();
    let mut h = t;
    while let Tm::App(f, a, i, m, at) = h {
        args.push((a, *i, *m, *at));
        h = f;
    }
    args.reverse();
    let mut ty = match h {
        Tm::Def(d) => g.defs.get(d.0 as usize).map(|i| &i.ty),
        _ => None,
    };
    for (_, _, m, _) in &mut args {
        let Some(Tm::Pi(_, pm, _, _, b, _)) = ty else { break };
        *m = *pm;
        ty = Some(b);
    }
    (h, args)
}

/// Whether `t` mentions no variable from `depth` on, and no unknown.
fn is_closed(t: &Tm, depth: usize) -> bool {
    let mut free = std::collections::BTreeSet::new();
    crate::core::free_vars(t, depth, &mut free);
    free.is_empty() && !has_unknown(t)
}

/// An erased argument that isn't closed, under `depth` binders over `l`
/// locals: a type with `OPEN_TYPE` for each part not known, so that code
/// given its descriptor (§9.11) can still look at the rest; anything else,
/// that whole.
fn open_type(g: &Globals, l: usize, a: &Tm, depth: usize) -> Tm {
    if is_closed(a, depth) {
        return a.clone();
    }
    let open = Tm::Univ(crate::core::OPEN_TYPE);
    // A type a function gives, or a class's type, is the type it is.
    let n = l + depth;
    let Tm::TyConApp(id, args) = crate::core::quote(g, n, &crate::core::force(g, eval(g, &g.id_env(n), a))) else { return open };
    let params = &g.tys[id.0 as usize].params;
    let mut out = Vec::with_capacity(args.len());
    for (k, x) in args.iter().enumerate() {
        if params.get(k).is_some_and(|(_, t)| crate::core::is_type_former(t)) {
            out.push(open_type(g, l, x, depth));
        } else if is_closed(x, depth) {
            out.push(x.clone());
        } else {
            return open;
        }
    }
    Tm::TyConApp(id, out)
}

/// Whether running `t` would read `OPEN_TYPE`, there in place of something
/// not known: it is where a value is, not in an erased argument or the type
/// a value is of.
pub(super) fn reads_open(g: &Globals, t: &Tm) -> bool {
    match t {
        Tm::Univ(crate::core::OPEN_TYPE) => true,
        Tm::App(..) => {
            let (h, args) = runtime_spine(g, t);
            reads_open(g, h) || args.iter().any(|(a, _, m, _)| *m != Mult::Zero && reads_open(g, a))
        }
        Tm::ConApp(c, args) => args.iter().skip(g.arity_ty(g.cons[c.0 as usize].ty)).any(|a| reads_open(g, a)),
        Tm::PrimApp(Prim::Eq | Prim::Ne, args, _) => args.iter().take(2).any(|a| reads_open(g, a)),
        Tm::Let(_, _, _, d, b) => reads_open(g, d) || reads_open(g, b),
        _ => t.any_sub(|x, _| reads_open(g, x)),
    }
}

fn has_unknown(t: &Tm) -> bool {
    matches!(t, Tm::Meta(_)) || t.any_sub(|x, _| has_unknown(x))
}

/// `t`, solved unknowns put in, with `OPEN_TYPE` for those nothing fixes.
fn unknowns_open(t: &Tm) -> Tm {
    match t.head() {
        Tm::Meta(_) => Tm::Univ(crate::core::OPEN_TYPE),
        _ => t.map_sub(|x, _| unknowns_open(x)),
    }
}

/// The truth of a closed term (`Elab::truth`).
enum Truth {
    Known(bool),
    /// Running it looks at a type or a `ghost` value not known.
    Open,
    Unknown,
}

/// Whether runtime error `e` is that of a run that looked at `OPEN_TYPE`.
pub(super) fn looked_at_open(e: &str) -> bool {
    e.contains(checkers_rt::desc::OPEN_READ)
}

impl Elab {
    /// Does nothing fix a type (or a `ghost` value) in `t`, over any locals?
    pub fn unfixed(&self, t: &Tm) -> bool {
        let l = crate::core::max_var(t).map_or(0, |m| m + 1);
        has_unknown(&crate::core::zonk_metas(&self.g, l, t))
    }

    /// `t`, over any locals, as it runs, the types nothing fixes in it left
    /// open (`OPEN_TYPE`).
    pub fn left_open(&self, t: &Tm) -> Tm {
        let l = crate::core::max_var(t).map_or(0, |m| m + 1);
        unknowns_open(&crate::core::zonk_metas(&self.g, l, t))
    }

    /// Does `t` mention no local (but in what stands for a type nothing
    /// fixes), and can running it not tell its truth, since that looks at
    /// such a type?
    pub fn truth_by_type(&self, t: &Tm) -> bool {
        let open = self.left_open(t);
        self.unfixed(t) && crate::core::max_var(&open).is_none() && matches!(self.truth(&open, 0, CODEGEN_WORK), Truth::Open)
    }
}
