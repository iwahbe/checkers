//! Type parameters given resources (SPEC §8.4): `a` of `twice act : act~Io
//! a` at `twice (files.open path fs)`, where no argument is one.
//!
//! A function's signature says what may be given to it. A type parameter
//! that an `own` parameter's type mentions may be a resource's type: the
//! function's body uses each `a` exactly once (`own_tyvars`). So may one
//! that the function can get no `a` of (`gets`): then there is none for it
//! to copy or drop. Any other may not, and a use that gives it one is E0401,
//! whether the use shows it (`dup f`) or not (`act~Io a`).
//!
//! The function that a call of a class's function runs decides, where the
//! instance is known; so does each function of an instance whose dictionary
//! is passed. An instance itself gives no resource's type for a class's type.
//!
//! Asked once the module's bodies are done: an instance used in one may be
//! declared after it.

use super::{eval, Cx, Elab};
use crate::core::{field_named, local_named, zonk_metas, ConId, DefId, Env, Icit, Lit, Mult, Name, Pos, Tm, TyId, Val};
use crate::diag::Diagnostic;
use crate::source::Span;
use std::collections::BTreeSet;
use std::rc::Rc;

/// A function with type parameters, used in code.
#[derive(Clone)]
pub struct CallUse {
    pub def: DefId,
    pub cx: Cx,
    /// The arguments it is given there, implicit ones included.
    pub args: Vec<Tm>,
    /// Where each explicit one is.
    pub spans: Vec<Span>,
    /// Its name.
    pub span: Span,
    /// The `bind` of a `do` block's line, which no name shows.
    pub line: bool,
    pub owner: DefId,
    pub givens: Vec<super::tyeq::Given>,
    pub own_tyvars: Vec<usize>,
}

/// A function's binders, and its result's type.
struct Signature {
    binders: Vec<(Name, Mult, Icit, Tm)>,
    result: Tm,
}

/// Where a function can get an `a` from, by its signature.
#[derive(Clone, Copy)]
enum Source {
    /// A parameter, by its place among the binders.
    Param(usize),
    /// A class's functions, at an instance it is given.
    Clause,
    /// A function it makes, which is given one.
    Result,
}

/// Why a use can't give a type parameter what it does.
enum Why {
    /// The function can get one, and doesn't say that it uses it once.
    Gets(Source),
    /// The function says so, but not of this parameter, given one.
    Plain(usize),
}

struct Refused {
    /// The function, and its type parameter.
    def: DefId,
    param: usize,
    ty: Val,
    /// Its values are resources, not only values that may be.
    itself: bool,
    why: Why,
    /// The instance whose function it is, where one is passed.
    within: Option<DefId>,
}

/// What a use is asked in.
struct At<'a> {
    cx: &'a Cx,
    own: &'a [usize],
}

impl Signature {
    /// Does an `own` parameter's type mention binder `j`?
    fn says_own(&self, j: usize) -> bool {
        (j + 1..self.binders.len()).any(|k| self.binders[k].1 == Mult::One && self.binders[k].2 == Icit::Expl && self.mentions(k, j))
    }

    /// Does the type of binder `k` mention binder `j`?
    fn mentions(&self, k: usize, j: usize) -> bool {
        k > j && super::decls::occurs_var(&self.binders[k].3, k - 1 - j)
    }
}

impl Elab {
    /// Note a use of `callee`, `t` once given its implicit arguments, for
    /// `check_given`: where in `resource_uses`.
    pub(super) fn note_type_args(&mut self, cx: &Cx, callee: DefId, t: &Tm, span: Span) -> Option<usize> {
        let owner = self.cur_fn?;
        if self.in_spec > 0 || self.in_proof > 0 || self.in_erased > 0 || cx.type_pos {
            return None;
        }
        // One that makes a cown is asked of what it holds (`note_new_cown`).
        if self.makes_cown(callee).is_some() {
            return None;
        }
        // Its type parameters are most often implicit.
        if matches!(t, Tm::Def(_)) && self.type_former_binders(callee).is_empty() {
            return None;
        }
        self.resource_uses.push(super::hidden::ResourceUse::Call(CallUse {
            def: callee,
            cx: cx.clone(),
            args: t.spine().1.into_iter().map(|a| Tm::clone(a)).collect(),
            spans: Vec::new(),
            span,
            line: false,
            owner,
            givens: self.givens.clone(),
            own_tyvars: self.own_tyvars.clone(),
        }));
        Some(self.resource_uses.len() - 1)
    }

    /// The arguments given to `def` at the use noted at `at`: `line` for a
    /// `do` block's line.
    pub(super) fn note_call_args(&mut self, at: Option<usize>, def: DefId, args: &[Rc<Tm>], spans: Vec<Span>, line: bool) {
        let Some(super::hidden::ResourceUse::Call(u)) = at.and_then(|k| self.resource_uses.get_mut(k)) else { return };
        if u.def == def {
            u.args = args.iter().map(|a| Tm::clone(a)).collect();
            (u.spans, u.line) = (spans, line);
        }
    }

    /// Each use of a function with type parameters in this module's code:
    /// E0401 where one is given a resource's type and may not be. Then the
    /// types that its instances, built by `dicts`, give.
    pub(super) fn check_given(&mut self, dicts: &[DefId]) {
        let (givens, own) = (std::mem::take(&mut self.givens), std::mem::take(&mut self.own_tyvars));
        let copied = std::mem::take(&mut self.copied_in);
        let fuel = self.g.fuel.get();
        for u in std::mem::take(&mut self.call_uses) {
            // The usage check reports a variable passed there.
            if copied.iter().any(|(d, at)| *d == u.def && at.start <= u.span.start && u.span.end <= at.end) {
                continue;
            }
            self.givens = u.givens.clone();
            self.g.fuel.set(crate::core::DEFAULT_FUEL);
            self.check_call_use(&u);
        }
        self.givens = Vec::new();
        for d in dicts {
            self.g.fuel.set(crate::core::DEFAULT_FUEL);
            self.check_given_types(*d);
        }
        self.g.fuel.set(fuel);
        (self.givens, self.own_tyvars) = (givens, own);
    }

    fn check_call_use(&mut self, u: &CallUse) {
        // Most give none.
        let sig = self.binders_of(u.def);
        let given = |e: &mut Elab, k: usize| {
            let v = e.eval(&u.cx, &u.args[k]);
            let v = e.rep_deep(u.cx.lvl(), &v);
            e.linear_with(&v, &u.own_tyvars)
        };
        if !(0..u.args.len().min(sig.binders.len())).any(|k| crate::core::is_type_former(&sig.binders[k].3) && given(self, k)) {
            return;
        }
        let args: Vec<Tm> = u.args.iter().map(|a| zonk_metas(&self.g, u.cx.lvl(), a)).collect();
        let (def, args) = self.instance_function(u.def, &args).unwrap_or((u.def, args));
        let at = At { cx: &u.cx, own: &u.own_tyvars };
        if let Some(r) = self.refused(&at, def, &args, &mut Vec::new()) {
            self.report_given(u, &r);
        }
    }

    fn binders_of(&self, d: DefId) -> Signature {
        let mut ty = zonk_metas(&self.g, 0, &self.g.defs[d.0 as usize].ty);
        let mut binders = Vec::new();
        while let Tm::Pi(x, m, i, a, b, _) = ty {
            binders.push((x, m, i, (*a).clone()));
            ty = (*b).clone();
        }
        Signature { binders, result: ty }
    }

    /// The function a use of a class's function, `d` given `args`, runs,
    /// and what that one is given: where the instance is known.
    fn instance_function(&self, d: DefId, args: &[Tm]) -> Option<(DefId, Vec<Tm>)> {
        self.method_layout(d)?;
        let sig = self.binders_of(d);
        let mut t = Tm::Def(d);
        for (k, (_, m, i, _)) in sig.binders.iter().enumerate() {
            // Any argument not given yet.
            let a = args.get(k).cloned().unwrap_or(Tm::Lit(Lit::Num(0)));
            t = Tm::App(Rc::new(t), Rc::new(a), *i, *m, Pos::NONE);
        }
        let call = crate::native::ir::known_instance(&self.g, &t)?;
        let (Tm::Def(f), given) = call.spine() else { return None };
        let n = given.len().checked_sub(sig.binders.len().saturating_sub(args.len()))?;
        Some((*f, given[..n].iter().map(|a| Tm::clone(a)).collect()))
    }

    /// Why `def` can't be given `args`, if it can't: a resource's type for
    /// a type parameter that may not be one. `seen`: the instances looked
    /// into on the way here.
    fn refused(&mut self, at: &At, def: DefId, args: &[Tm], seen: &mut Vec<DefId>) -> Option<Refused> {
        let sig = self.binders_of(def);
        // A class's function at an instance not known: the class's own types
        // are the instance's, which was asked where it was known.
        let layout = self.method_layout(def);
        let lvl = at.cx.lvl();
        let mut env: Vec<Val> = args.iter().map(|a| self.eval(at.cx, a)).collect();
        env.truncate(sig.binders.len());
        for j in 0..env.len() {
            if !crate::core::is_type_former(&sig.binders[j].3) || layout.as_ref().is_some_and(|l| l.class_type(j).is_some()) {
                continue;
            }
            let ty = self.rep_deep(lvl, &env[j]);
            let itself = self.linear_with(&ty, &[]);
            if !itself && !self.linear_with(&ty, at.own) {
                continue;
            }
            let why = if sig.says_own(j) { self.given_plainly(at, &sig, j, args, &env) } else { self.can_get(at, &sig, j, args, &env, itself).map(Why::Gets) };
            if let Some(why) = why {
                return Some(Refused { def, param: j, ty, itself, why, within: None });
            }
        }
        // The functions of each instance it is given.
        (0..env.len()).find_map(|k| if self.is_dict_type(&sig.binders[k].3) { self.dict_refused(at, &args[k], seen) } else { None })
    }

    fn is_dict_type(&self, ty: &Tm) -> bool {
        matches!(ty.head(), Tm::TyCon(id) | Tm::TyConApp(id, _) if self.class_defs.contains_key(id))
    }

    /// `refused`, of the functions of `dict`, an instance's dictionary, and
    /// of the dictionaries that it holds.
    fn dict_refused(&mut self, at: &At, dict: &Tm, seen: &mut Vec<DefId>) -> Option<Refused> {
        let (Tm::Def(d), args) = dict.spine() else { return None };
        let (d, args) = (*d, args.into_iter().map(|a| Tm::clone(a)).collect::<Vec<_>>());
        let con = *self.g.tys[self.dict_class(d)?.0 as usize].ctors.first()?;
        if args.is_empty() || seen.contains(&d) {
            return None;
        }
        seen.push(d);
        let mut found = None;
        for k in 0..self.g.cons[con.0 as usize].fields.len() {
            let Some(mut f) = crate::native::ir::known_dict_field(&self.g, dict, con, k) else { continue };
            if self.g.cons[con.0 as usize].fields[k].1 == Mult::Zero {
                continue;
            }
            // A clause's dictionary, made when asked for.
            let clause = matches!(&f, Tm::Lam(_, _, Icit::Expl, b) if matches!(b.head(), Tm::Def(e) if self.dict_class(*e).is_some()));
            if clause {
                let Tm::Lam(_, _, _, b) = &f else { continue };
                f = crate::native::ir::subst(b, &[Tm::Error], 0);
            }
            let (Tm::Def(m), given) = f.spine() else { continue };
            let (m, given) = (*m, given.into_iter().map(|a| Tm::clone(a)).collect::<Vec<_>>());
            found = if clause {
                self.dict_refused(at, &f, seen)
            } else {
                self.refused(at, m, &given, seen).map(|r| Refused { within: r.within.or(Some(d)), ..r })
            };
            if found.is_some() {
                break;
            }
        }
        seen.pop();
        // What it was itself given.
        found.or_else(|| args.iter().find_map(|a| self.dict_refused(at, a, seen)))
    }

    /// An explicit parameter without `own`, of a function whose `own`
    /// parameters say that type parameter `j` may be a resource's: given
    /// one, it could copy or drop it.
    fn given_plainly(&mut self, at: &At, sig: &Signature, j: usize, args: &[Tm], env: &[Val]) -> Option<Why> {
        let lvl = at.cx.lvl();
        let mut all = env.to_vec();
        for (k, (_, m, i, dom)) in sig.binders.iter().enumerate() {
            if *m == Mult::Many && *i == Icit::Expl && sig.mentions(k, j) {
                let ty = eval(&self.g, &Env::from(all[..k].to_vec()), dom);
                let ty = self.rep_deep(lvl, &ty);
                let itself = self.linear_with(&ty, &[]);
                let holds = itself || self.linear_with(&ty, at.own);
                if holds && !args.get(k).is_some_and(|a| self.holds_none(at, a, &ty, !itself)) {
                    return Some(Why::Plain(k));
                }
            }
            if k >= all.len() {
                all.push(Val::var(lvl + k));
            }
        }
        None
    }

    /// Where the function can get a value of type parameter `j`, first of
    /// all. `itself`: it is a resource's type; else it is one only where an
    /// `own` parameter's type is, so what a parameter declared without
    /// `own` holds is none.
    fn can_get(&mut self, at: &At, sig: &Signature, j: usize, args: &[Tm], env: &[Val], itself: bool) -> Option<Source> {
        for (k, (_, m, i, dom)) in sig.binders.iter().enumerate() {
            if *m == Mult::Zero || !sig.mentions(k, j) || crate::core::is_type_former(dom) {
                continue;
            }
            if self.is_dict_type(dom) {
                return Some(Source::Clause);
            }
            let dom = self.unfold_types(dom, k, &mut Vec::new());
            if !self.gets(&dom, k - 1 - j, true) {
                continue;
            }
            if !itself && *i == Icit::Expl && k < args.len() && self.holds_only_data(&dom) {
                let ty = eval(&self.g, &Env::from(env[..k].to_vec()), &dom);
                if self.holds_none(at, &args[k], &ty, true) {
                    continue;
                }
            }
            return Some(Source::Param(k));
        }
        let n = sig.binders.len();
        let result = self.unfold_types(&sig.result, n, &mut Vec::new());
        self.gets(&result, n - 1 - j, false).then_some(Source::Result)
    }

    /// Can a function get a value of the type variable `idx` through a value
    /// of type `t`: one it is given (`given`), or one that it makes? What it
    /// is given holds one or gives one when called; what it makes is given
    /// one where a function in it takes one. Anything that isn't known not
    /// to be a way is one.
    fn gets(&self, t: &Tm, idx: usize, given: bool) -> bool {
        if !super::decls::occurs_var(t, idx) {
            return false;
        }
        if let Some((id, args)) = super::positivity::type_at(t) {
            let uses = self.uses(id);
            let is = |of: &[bool], k: usize| of.get(k) == Some(&true);
            return args.iter().enumerate().any(|(k, a)| {
                if is(uses.positive, k) {
                    self.gets(a, idx, given)
                } else if is(uses.negative, k) {
                    self.gets(a, idx, !given)
                } else {
                    super::decls::occurs_var(a, idx)
                }
            });
        }
        match t {
            Tm::Var(_) => given,
            Tm::Pi(_, _, _, a, b, _) => self.gets(a, idx, !given) || self.gets(b, idx + 1, given),
            _ => true,
        }
    }

    /// Does a value of type `t` (its aliases unfolded) hold what it holds as
    /// it is, with no function or action in it that could give more?
    fn holds_only_data(&self, t: &Tm) -> bool {
        fn within(el: &Elab, t: &Tm, seen: &mut BTreeSet<TyId>, todo: &mut Vec<TyId>) -> bool {
            match t {
                Tm::Pi(..) => return false,
                Tm::TyCon(id) | Tm::TyConApp(id, _) if seen.insert(*id) => todo.push(*id),
                Tm::App(..) if matches!(t.head(), Tm::Def(_) | Tm::Var(_)) => return false,
                Tm::Def(_) | Tm::Field(..) | Tm::Case(..) => return false,
                _ => {}
            }
            !t.any_sub(|x, _| !within(el, x, seen, todo))
        }
        let (mut seen, mut todo) = (BTreeSet::new(), Vec::new());
        if !within(self, t, &mut seen, &mut todo) {
            return false;
        }
        while let Some(id) = todo.pop() {
            if Some(id) == self.g.well_known.io || Some(id) == self.g.well_known.io_once {
                return false;
            }
            let ti = &self.g.tys[id.0 as usize];
            for c in &ti.ctors {
                let fields = &self.g.cons[c.0 as usize].fields;
                for (k, f) in fields.iter().enumerate() {
                    let ty = self.unfold_types(&f.3, ti.params.len() + k, &mut Vec::new());
                    if !crate::core::is_type_former(&ty) && !within(self, &ty, &mut seen, &mut todo) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Does `t`, of type `ty`, show that it holds no resource, though its
    /// type may: `None`, `(1, [])`? With `plain`, so does a part of a
    /// parameter declared without `own`, which is given none.
    fn holds_none(&mut self, at: &At, t: &Tm, ty: &Val, plain: bool) -> bool {
        let ty = self.rep_deep(at.cx.lvl(), ty);
        if !self.linear_with(&ty, at.own) {
            return true;
        }
        if plain && super::part_of_plain_param(at.cx, t, at.cx.lvl()) {
            return true;
        }
        let (con, args): (ConId, Vec<Tm>) = match (t, t.spine()) {
            (Tm::ConApp(c, v), _) => (*c, v.clone()),
            (_, (Tm::Con(c), args)) => (*c, args.into_iter().map(|a| Tm::clone(a)).collect()),
            _ => return false,
        };
        let ci = &self.g.cons[con.0 as usize];
        let (np, fields) = (self.g.arity_ty(ci.ty), ci.fields.clone());
        if args.len() < np + fields.len() {
            return false;
        }
        let env: Vec<Val> = args.iter().map(|a| self.eval(at.cx, a)).collect();
        fields.iter().enumerate().all(|(k, f)| {
            let ty = eval(&self.g, &Env::from(env[..np + k].to_vec()), &f.3);
            f.1 == Mult::Zero || self.holds_none(at, &args[np + k], &ty, plain)
        })
    }

    /// E0401 for each type that the instance built by `d` gives for its
    /// class's that is a resource's.
    fn check_given_types(&mut self, d: DefId) {
        let Some(con) = self.dict_class(d).and_then(|c| self.g.tys[c.0 as usize].ctors.first().copied()) else { return };
        let sig = self.binders_of(d);
        let n = sig.binders.len();
        let mut dict = Tm::Def(d);
        for (k, (_, m, i, _)) in sig.binders.iter().enumerate() {
            dict = Tm::App(Rc::new(dict), Rc::new(Tm::Var(n - 1 - k)), *i, *m, Pos::NONE);
        }
        let value = crate::core::force(&self.g, eval(&self.g, &self.g.id_env(n), &dict));
        if matches!(value, Val::Neutral(..) | Val::Error) {
            return;
        }
        let Some((header, given)) = self.inst_type_spans.get(&*self.g.defs[d.0 as usize].name).cloned() else { return };
        for k in 0..self.g.cons[con.0 as usize].fields.len() {
            if !self.g.is_type_field(con, k) {
                continue;
            }
            let ty = crate::core::elim(&self.g, value.clone(), crate::core::Elim::Field(con, k));
            if !self.linear_with(&ty, &[]) {
                continue;
            }
            let mut cx = Cx::default();
            for (k, b) in sig.binders.iter().enumerate() {
                let ty = eval(&self.g, &self.g.id_env(k), &b.3);
                cx.bind(&b.0, ty, b.1);
            }
            let name = self.g.cons[con.0 as usize].fields[k].0.trim_start_matches('$').to_string();
            let at = given.iter().find(|(n, _)| *n == name).map_or(header, |(_, s)| *s);
            let class = self.dict_class(d).map(|c| self.named_ty(c)).unwrap_or_default();
            let (field, shown) = (field_named(&name), self.show_resource(&cx, &ty));
            let before = self.cur_fn.replace(d);
            self.err(
                Diagnostic::error("E0401", text!("`{field}` is `{shown}` here, a resource, which an instance can't give for a class's type"), at)
                    .with_note(text!("a function for any instance of `{class}` can't tell that a `{class}.{field}` is a resource, so it could copy or drop one"))
                    .with_help(text!("leave the resource out of the class: use it in functions whose types name it")),
            );
            self.cur_fn = before;
        }
    }

    fn report_given(&mut self, u: &CallUse, r: &Refused) {
        let sig = self.binders_of(r.def);
        let nth = |k: usize| sig.binders[..k].iter().filter(|b| b.2 == Icit::Expl).count();
        let shown = self.show_resource(&u.cx, &r.ty);
        let (f, a) = (self.named_def(r.def), local_named(&sig.binders[r.param].0));
        let is = if self.surely_linear(&r.ty, &[]) {
            text!("a resource")
        } else if r.itself {
            text!("which may be a resource, as far as its type says")
        } else { text!("which may be a resource, since an `own` parameter's type mentions it") };
        let meta = self.fn_meta.get(&r.def).cloned().unwrap_or_default();
        let param = |k: usize| {
            let (name, _, at) = meta.params.get(nth(k))?.clone();
            Some((local_named(&name), at))
        };
        let module = self.g.defs[r.def.0 as usize].module.to_string();
        let mut label = None;
        let (message, at) = match r.why {
            Why::Plain(k) => {
                let (p, declared) = param(k).unwrap_or((local_named(&sig.binders[k].0), meta.span));
                label = Some((declared, text!("`{p}` isn't `own`")));
                (text!("`{f}`'s parameter `{p}` isn't `own`, but may be given a resource here (`{a}` is `{shown}`), which `{f}` could copy or drop"), u.spans.get(nth(k)).copied())
            }
            Why::Gets(from) => {
                match from {
                    Source::Param(k) => {
                        if let Some((p, declared)) = param(k) {
                            label = Some((declared, text!("`{f}` can get values of type `{a}` from `{p}`")));
                        }
                    }
                    Source::Clause => label = Some((meta.span, text!("`{f}` can get values of type `{a}` from a class's functions"))),
                    Source::Result => label = Some((meta.span, text!("what `{f}` gives has a function that takes values of type `{a}`"))),
                }
                (text!("`{f}`'s type parameter `{a}` is `{shown}` here, {is}, but no `own` parameter of `{f}` says that it may be, so `{f}` could copy or drop one"), None)
            }
        };
        let mut d = Diagnostic::error("E0401", message, at.unwrap_or(u.span));
        if u.line {
            d = d.with_label(text!("this line of the `do` block is run by `{f}`"));
        }
        if let Some(i) = r.within {
            let (inst, callee) = (self.named_def(i), self.named_def(u.def));
            d = d.with_note(text!("`{callee}` is given the instance `{inst}`, whose function this is"));
        }
        if let Some((sp, text)) = label.filter(|l| l.0 != Span::default()) {
            d = if module == self.cur { d.with_secondary(sp, text) } else { d.with_secondary_in(module.clone(), sp, text) };
        }
        let own = match r.why {
            Why::Plain(k) | Why::Gets(Source::Param(k)) if self.can_change(&module) => param(k).map(|p| p.0),
            _ => None,
        };
        let instead = text!("write what `{f}` does as a function whose types name `{shown}`, where each one is used exactly once");
        d = d.with_help(match own {
            _ if u.line => text!("take the values apart with `match` instead: only a line of a `do` block of `{}` may give a resource", self.std_named("std.io", "Io")),
            Some(p) => text!("if `{f}` uses `{p}` exactly once, declare it `own`; otherwise {instead}"),
            None => instead,
        });
        let before = self.cur_fn.replace(u.owner);
        self.err(d);
        self.cur_fn = before;
    }
}
