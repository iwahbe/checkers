//! Whether the value inference finds for a parameter is one of the
//! parameter's type (SPEC §7.1), below the type's top: `ns~List Nat`, given
//! `[-1]` because an argument is a `Tg [-1]` (`Tg ns : ns~List Int`).
//! Unification compares types without their refinements, and no argument is
//! written for the value to be checked at, so the value itself is walked, as
//! checking what it was elaborated from against the type would.

use super::refine::LateCheck;
use super::{Built, Cx, Elab, ObKind};
use crate::core::{ConId, Elim, Head, Mult, Prim, Tm, Val, apply_closure, elim, eval, force_meta, quote, rename_words};
use crate::source::Span;
use std::rc::Rc;

/// What the walk says of an obligation it makes.
#[derive(Clone)]
pub struct Asked {
    pub span: Span,
    pub kind: ObKind,
    pub built: Option<Box<Built>>,
}

/// A value, the type it is known to have, and the one it must have.
struct Part {
    v: Val,
    has: Val,
    want: Val,
}

impl Elab {
    /// That `v`, inferred for parameter `k` of type `ty`, whose type at the
    /// arguments before it is `want`, is a `want` below its top (its top is
    /// among the type's conditions). `has`: the type it is known to have. It
    /// waits until `v` is known.
    pub(super) fn check_inferred(&mut self, cx: &Cx, v: &Val, has: &Val, want: &Val, asked: &Asked) {
        if super::has_meta(&crate::core::zonk_metas(&self.g, cx.lvl(), &quote(&self.g, cx.lvl(), v))) {
            let check = LateCheck::Inferred { v: v.clone(), asked: Box::new(asked.clone()) };
            self.check_late(cx, want, Some(has), asked.span, check);
            return;
        }
        let made = self.obligations.len();
        self.fits(&mut cx.clone(), Part { v: v.clone(), has: has.clone(), want: want.clone() }, true, asked);
        for o in &mut self.obligations[made..] {
            o.built = asked.built.clone();
        }
    }

    /// The arguments `args` of a constructor of type `tid`, for its
    /// parameters, against the parameters' types. Their values were found
    /// from the types of the fields, where each has another type.
    pub(super) fn con_params_fit(&mut self, cx: &Cx, c: ConId, args: &[Rc<Tm>], span_of: impl Fn(&Elab, &[usize]) -> Span) {
        let tid = self.g.cons[c.0 as usize].ty;
        let np = self.g.arity_ty(tid);
        // Types have no parts: most types' parameters are types.
        if self.g.tys[tid.0 as usize].params.iter().all(|(_, ty)| matches!(ty, Tm::Univ(_))) {
            return;
        }
        let params: Vec<Val> = args[..np].iter().map(|a| self.eval(cx, a)).collect();
        for k in 0..np {
            let (name, ty) = self.g.tys[tid.0 as usize].params[k].clone();
            let want = eval(&self.g, &crate::core::Env::from(params[..k].to_vec()), &ty);
            // What it is: a type, or a number or other value with no parts.
            if matches!(self.force(&want), Val::Univ(_)) {
                continue;
            }
            let Some((at, has)) = self.taken_as(cx, c, args, &params, k, &name, &want) else { continue };
            if self.same_type(&has, &want) || !self.refined_inside(&want, cx.lvl()) && !self.refined_inside(&has, cx.lvl()) {
                continue;
            }
            let asked = Asked {
                span: span_of(self, &[k]),
                kind: ObKind::BuiltInside { ty: self.named_ty(tid), want: self.show_val(cx, &want) },
                built: Some(Box::new(Built { ty: tid, args: params.clone(), about: vec![k] })),
            };
            self.check_inferred(at.as_ref().unwrap_or(cx), &params[k], &has, &want, &asked);
        }
    }

    /// The type a constructor's fields' types take parameter `k` at, as
    /// `Tg` takes the `ns` of `tag~Tg ns`: any value it is given there is
    /// one. With it, the context it is over where that isn't `cx` alone (a
    /// type under a function type's parameter, which it mentions). `None`
    /// where no field's type mentions it: what fixes it is then the type
    /// written.
    #[allow(clippy::too_many_arguments)]
    fn taken_as(&self, cx: &Cx, c: ConId, args: &[Rc<Tm>], params: &[Val], k: usize, name: &str, want: &Val) -> Option<(Option<Cx>, Val)> {
        let np = params.len();
        let mut inner = cx.clone();
        // A local in its place, looked for in the fields' types.
        let mark = inner.bind(name, want.clone(), Mult::Zero);
        let mut env = params.to_vec();
        env[k] = Val::var(mark);
        let fields: Vec<(String, Tm)> = self.g.cons[c.0 as usize].fields.iter().map(|f| (f.0.to_string(), f.3.clone())).collect();
        for (i, (x, ty)) in fields.into_iter().enumerate() {
            let ty = eval(&self.g, &crate::core::Env::from(env.clone()), &ty);
            if let Some((at, found)) = self.taken_in(&mut inner, &ty, mark) {
                let mut used = Vec::new();
                let found = quote(&self.g, at.lvl(), &found);
                super::free_levels(&found, at.lvl(), 0, &mut used);
                // The local is the parameter's value.
                let of = |l: usize| if l == mark { params[k].clone() } else { Val::var(l) };
                let found = eval(&self.g, &(0..at.lvl()).map(of).collect::<crate::core::Env>(), &found);
                let alone = used.iter().all(|l| *l <= mark);
                return Some(((!alone).then_some(at), found));
            }
            env.push(match args.get(np + i) {
                Some(a) => self.eval(cx, a),
                None => Val::var(inner.bind(&x, ty, Mult::Zero)),
            });
        }
        None
    }

    /// The type `v` takes the local at level `mark` at, where it is an
    /// argument of something in it, and the context there.
    fn taken_in(&self, cx: &mut Cx, v: &Val, mark: usize) -> Option<(Cx, Val)> {
        let is_it = |a: &Val| matches!(force_meta(&self.g, a.clone()), Val::Neutral(Head::Var(l), sp) if l == mark && sp.is_empty());
        // An argument, at the type it is taken at.
        let arg = |cx: &mut Cx, a: &Val, ty: Val| if is_it(a) { Some((cx.clone(), ty)) } else { self.taken_in(cx, a, mark) };
        match force_meta(&self.g, v.clone()) {
            Val::TyCon(t, args) => {
                let params = &self.g.tys[t.0 as usize].params;
                (0..args.len()).find_map(|j| arg(cx, &args[j], eval(&self.g, &crate::core::Env::from(args[..j].to_vec()), &params[j].1)))
            }
            Val::Con(c, args) => {
                let info = &self.g.cons[c.0 as usize];
                let np = self.g.arity_ty(info.ty);
                (np..args.len()).find_map(|j| arg(cx, &args[j], eval(&self.g, &crate::core::Env::from(args[..j].to_vec()), &info.fields[j - np].3)))
            }
            Val::Pi(x, _, _, a, c, _) => {
                if let Some(found) = self.taken_in(cx, &a, mark) {
                    return Some(found);
                }
                let l = cx.bind(&x, (*a).clone(), Mult::Zero);
                let found = self.taken_in(cx, &apply_closure(&self.g, &c, Val::var(l)), mark);
                cx.pop();
                found
            }
            Val::Neutral(Head::Prim(_, args), _) => args.iter().find_map(|a| self.taken_in(cx, a, mark)),
            Val::Neutral(h, sp) => (0..sp.len()).find_map(|j| match &sp[j] {
                Elim::App(a, _) => {
                    let f = self.neutral_type(cx, &h, &sp[..j]).map(|t| self.force(&t));
                    match f {
                        Some(Val::Pi(_, _, _, dom, _, _)) => arg(cx, a, (*dom).clone()),
                        _ => self.taken_in(cx, a, mark),
                    }
                }
                _ => None,
            }),
            _ => None,
        }
    }

    /// The type of what is stuck on a local or a definition: of it applied,
    /// or of a field of it. `None` for what has no type to be read (a
    /// `match`, an operation).
    fn neutral_type(&self, cx: &Cx, h: &Head, sp: &[Elim]) -> Option<Val> {
        let mut ty = match h {
            Head::Var(l) => cx.ty_of(*l),
            Head::Def(d) => eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty),
            _ => return None,
        };
        for (k, e) in sp.iter().enumerate() {
            ty = match (e, self.force(&ty)) {
                (Elim::App(a, _), Val::Pi(_, _, _, _, c, _)) => apply_closure(&self.g, &c, a.clone()),
                (Elim::Field(c, i), Val::TyCon(t, args)) if t == self.g.cons[c.0 as usize].ty => {
                    let mut env = args.to_vec();
                    let whole = Val::Neutral(h.clone(), Rc::new(sp[..k].to_vec()));
                    env.extend((0..*i).map(|j| elim(&self.g, whole.clone(), Elim::Field(*c, j))));
                    eval(&self.g, &crate::core::Env::from(env), &self.g.cons[c.0 as usize].fields[*i].3)
                }
                _ => return None,
            };
        }
        Some(ty)
    }

    /// Ask what makes `part` fit: with `top`, all but what its type asks at
    /// its top. A list's elements are its parts, so they are kept in a list
    /// of their own, not walked by recursion: only a function's body and a
    /// `match`'s arms, as deep as they are written, are.
    fn fits(&mut self, cx: &mut Cx, part: Part, top: bool, asked: &Asked) {
        let mut work = vec![(part, top)];
        while let Some((Part { v, has, want }, top)) = work.pop() {
            let v = force_meta(&self.g, v);
            // A constructor's own type says more than where it is.
            let has = match &v {
                Val::Con(c, args) if !args.iter().take(self.g.arity_ty(self.g.cons[c.0 as usize].ty)).any(|a| matches!(a, Val::Univ(_))) => {
                    let t = self.g.cons[c.0 as usize].ty;
                    Val::TyCon(t, args[..self.g.arity_ty(t)].into())
                }
                Val::Neutral(h, sp) => match self.neutral_type(cx, h, sp) {
                    Some(ty) => {
                        let t = quote(&self.g, cx.lvl(), &v);
                        self.refined_fn_type(cx, &t, ty)
                    }
                    None => has,
                },
                _ => has,
            };
            if self.same_type(&has, &want) {
                continue;
            }
            let (has, want) = (self.computed_at(cx, &has), self.computed_at(cx, &want));
            if !top && !self.gives_refinement(cx, &has, &want) {
                if let Some((d, args)) = self.refined_alias(&want) {
                    self.fits_alias(cx, d, args, &v, asked);
                }
            }
            if !self.refined_inside(&want, cx.lvl()) && !self.refined_inside(&has, cx.lvl()) {
                continue;
            }
            match (&v, self.base(&want), self.base(&has)) {
                (Val::Con(c, args), Val::TyCon(t, wants), Val::TyCon(u, hass)) if t == u && t == self.g.cons[c.0 as usize].ty => {
                    let np = self.g.arity_ty(t);
                    let fields: Vec<Tm> = self.g.cons[c.0 as usize].fields.iter().map(|f| f.3.clone()).collect();
                    let at = |e: &Elab, params: &[Val], i: usize| {
                        let env: Vec<Val> = params.iter().chain(&args[np..np + i]).cloned().collect();
                        eval(&e.g, &crate::core::Env::from(env), &fields[i])
                    };
                    // The first is looked at first.
                    for i in (0..args.len() - np).rev() {
                        work.push((Part { v: args[np + i].clone(), has: at(self, &hass, i), want: at(self, &wants, i) }, false));
                    }
                }
                (Val::Lam(x, _, _, body), Val::Pi(_, _, _, dom, cod, _), Val::Pi(_, _, _, dom2, cod2, _)) => {
                    // It is called with any `dom`, and takes `dom2`s.
                    let from = self.obligations.len();
                    if !self.refined_implies(cx, &dom2, &dom, asked.span, asked.kind.clone()) {
                        self.gained_inferred(cx, &dom2, &dom, asked);
                    }
                    if self.obligations.len() > from {
                        let (any, takes) = (self.show_val(cx, &dom), self.show_val(cx, &dom2));
                        let (a, one) = (crate::core::article(&any), crate::core::article(&takes));
                        for o in &mut self.obligations[from..] {
                            o.notes.push(text!("it may be called with {a} `{any}`, and is known only to take {one} `{takes}`"));
                        }
                    }
                    let l = cx.bind(x, (*dom).clone(), Mult::Many);
                    let x = Val::var(l);
                    let body = apply_closure(&self.g, body, x.clone());
                    let part = Part { v: body, has: apply_closure(&self.g, &cod2, x.clone()), want: apply_closure(&self.g, &cod, x) };
                    self.fits(cx, part, false, asked);
                    cx.pop();
                }
                (Val::Neutral(h, sp), _, _) if matches!(sp.last(), Some(Elim::Case(..))) => {
                    let of = Val::Neutral(h.clone(), Rc::new(sp[..sp.len() - 1].to_vec()));
                    let Some(Elim::Case(case, env)) = sp.last().cloned() else { unreachable!("matched above") };
                    let ty = match &of {
                        Val::Neutral(h, sp) => self.neutral_type(cx, h, sp).map(|t| self.force(&t)),
                        _ => None,
                    };
                    let known = cx.facts.len();
                    let (start, part) = (cx.lvl(), |v: Val| Part { v, has: has.clone(), want: want.clone() });
                    for (c, n, body) in &case.branches {
                        let info = &self.g.cons[c.0 as usize];
                        let (t, fields) = (info.ty, info.fields.clone());
                        let params: Rc<[Val]> = match &ty {
                            Some(Val::TyCon(u, args)) if *u == t => args.clone(),
                            _ if self.g.arity_ty(t) == 0 => Rc::new([]),
                            // Of a type not known, nothing is known of them.
                            _ => vec![Val::Error; self.g.arity_ty(t)].into(),
                        };
                        let mut all = params.to_vec();
                        let mut inner = env.clone();
                        for f in fields.iter().take(*n) {
                            let ty = eval(&self.g, &crate::core::Env::from(all.clone()), &f.3);
                            let x = Val::var(cx.bind(&f.0, ty, Mult::Many));
                            all.push(x.clone());
                            inner.push(x);
                        }
                        cx.assume(Self::prim_val(Prim::Eq, vec![of.clone(), Val::Con(*c, all.clone().into())]));
                        for inv in self.con_invs.get(c).cloned().unwrap_or_default() {
                            let f = self.fact_pred(&inv, all.clone());
                            cx.assume(f);
                        }
                        let v = eval(&self.g, &inner, body);
                        self.fits(cx, part(v), top, asked);
                        cx.truncate(start);
                        cx.facts.truncate(known);
                    }
                    for (l, body) in &case.lits {
                        cx.assume(Self::prim_val(Prim::Eq, vec![of.clone(), Val::Lit(l.clone())]));
                        let v = eval(&self.g, &env, body);
                        self.fits(cx, part(v), top, asked);
                        cx.facts.truncate(known);
                    }
                    if let Some(body) = &case.default {
                        for (l, _) in &case.lits {
                            cx.assume(Self::prim_val(Prim::Ne, vec![of.clone(), Val::Lit(l.clone())]));
                        }
                        let v = eval(&self.g, &env, body);
                        self.fits(cx, part(v), top, asked);
                        cx.facts.truncate(known);
                    }
                }
                _ => {
                    if self.refined_implies_inside(cx, &want, &has, asked.span, asked.kind.clone()).is_some() {
                        self.gained_inferred(cx, &want, &has, asked);
                    }
                }
            }
        }
    }

    /// What refinement alias `d` asks of `v`.
    fn fits_alias(&mut self, cx: &Cx, d: crate::core::DefId, args: Vec<Val>, v: &Val, asked: &Asked) {
        let shown = self.show_val(cx, v);
        let shown = if shown.contains(' ') { text!("({shown})") } else { shown };
        for c in self.alias_chain(Some(cx), d, args) {
            if Some(c.alias) == self.g.well_known.nat && self.nat_by_closure(cx, v) {
                continue;
            }
            let text = rename_words(&c.pred.text, &self.alias_names(cx, c.alias, &c.args, &shown));
            let notes = c.notes(&text, &self.g);
            let mut env = c.args;
            env.push(v.clone());
            let goal = self.inst_pred(&c.pred, env);
            self.oblige_noted(cx, asked.span, asked.kind.clone(), text, goal, notes);
        }
    }

    /// A value of a type `has` that would have to be of a class's type of
    /// its own (E0262), or of a type that isn't the same one.
    fn gained_inferred(&mut self, cx: &Cx, want: &Val, has: &Val, asked: &Asked) {
        if let Some(g) = self.refined_mismatch(cx, want, has, asked.span) {
            self.report_gained(cx, want, has, &g, asked.span, "this argument");
        }
    }
}
