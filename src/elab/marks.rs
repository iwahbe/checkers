//! The variance marks of a kind (§5.2, §7.5): `f~(+Type -> Type)` is a type
//! constructor that only holds values of its argument, `-Type -> Type` one
//! that only takes them. A mark is a promise, checked wherever a type
//! constructor is given for one of a marked kind (E0382), and relied on
//! where a type of that kind is applied: by strict positivity
//! (`Elab::open_marks`) and where refinements inside types are compared
//! (`Elab::head_variances`).
//!
//! What a type constructor does with its argument is known once the types it
//! is made of are, and which one is given once the unknowns are solved, so
//! each check waits (`MarkWant`) for the end of the declarations being
//! elaborated together, or of the module.

use super::decls::occurs_var;
use super::index::Target;
use super::refine::Variance;
use super::*;

/// A type constructor given where a kind with marks is asked.
#[derive(Clone)]
pub struct MarkWant {
    pub cx: Cx,
    pub value: Val,
    pub kind: Val,
    pub span: Span,
    /// What asks, if nothing at `span` says so: the implicit parameter it
    /// is given for, as a clause (``as `f` of `fmap` ``).
    pub asked: Option<Text>,
    pub givens: Vec<super::tyeq::Given>,
    pub owner: Option<DefId>,
}

/// Why a type constructor isn't of a kind.
struct Breach {
    /// The mark it doesn't keep.
    mark: Arrow,
    why: Why,
}

enum Why {
    /// The argument is to the left of an `->` (or for `-`, not only there).
    Place,
    /// Which type it is depends on the argument.
    Computed,
    /// The argument is given to a type constructor that promises nothing of
    /// it: a variable of the scope, by level, or one computed.
    Head(Option<usize>),
    /// The argument is given to an abstract type whose parameter isn't
    /// marked.
    Abstract(TyId),
    /// The argument is given to a definition or a class's type that
    /// promises nothing of it.
    Def(DefId),
    /// A value fixes the argument: a clause that says which.
    Fixed(Text),
    /// Field `field` of constructor `con` uses its type's parameter `param`
    /// so.
    Field { con: ConId, field: usize, param: usize, why: Box<Why> },
    /// It asks more of its own parameter, a type constructor, than the kind
    /// gives.
    Inner,
}

/// A type that holds what each of `parts` does, each where that one does: a
/// `match` that may give any of them.
fn any_of(parts: Vec<Tm>) -> Tm {
    let lits = parts.into_iter().enumerate().map(|(k, t)| (Lit::Num(k as i128), t)).collect();
    Tm::Case(Rc::new(Tm::Error), Rc::new(crate::core::CaseTm { branches: Vec::new(), lits, default: None, moot: Vec::new(), arms: Vec::new(), names: Default::default() }))
}

/// `kind` with the marks of `asked` where it has none.
fn with_marks(kind: &Tm, asked: &[Arrow]) -> Tm {
    match (kind, asked) {
        (Tm::Pi(x, m, i, a, b, own), [mark, rest @ ..]) => {
            let arrow = if own.is_mark() || !mark.is_mark() { *own } else { *mark };
            Tm::Pi(x.clone(), *m, *i, a.clone(), Rc::new(with_marks(b, rest)), arrow)
        }
        _ => kind.clone(),
    }
}

impl Elab {
    /// The marks a class clause asks of the variables it is applied to:
    /// `Functor f` asks `+` of `f`'s argument. `ty` is the clause's
    /// dictionary's type, over `lvl` variables; each variable with its
    /// marks, by level.
    fn clause_marks(&self, lvl: usize, ty: &Val) -> Vec<(usize, Vec<Arrow>)> {
        let Val::TyCon(class, args) = force(&self.g, ty.clone()) else { return Vec::new() };
        if !self.class_defs.contains_key(&class) {
            return Vec::new();
        }
        let params = &self.g.tys[class.0 as usize].params;
        args.iter()
            .zip(params)
            .enumerate()
            .filter_map(|(k, (a, (_, kind)))| {
                let env = args[..k].iter().cloned().collect::<crate::core::Env>();
                let arrows = self.kind_arrows(eval(&self.g, &env, kind), lvl);
                let l = self.constructor_var(lvl, a)?;
                arrows.iter().any(|a| a.is_mark()).then_some((l, arrows))
            })
            .collect()
    }

    /// The variable `v`, a type constructor, is: `f`, or `\y -> f y`.
    fn constructor_var(&self, lvl: usize, v: &Val) -> Option<usize> {
        let mut v = force(&self.g, v.clone());
        let mut under = 0;
        while let Val::Lam(_, _, _, c) = &v {
            v = force(&self.g, apply_closure(&self.g, c, Val::var(lvl + under)));
            under += 1;
        }
        let Val::Neutral(Head::Var(l), sp) = &v else { return None };
        let own = |k: usize, e: &Elim| matches!(e, Elim::App(a, _) if matches!(force(&self.g, a.clone()), Val::Neutral(Head::Var(x), s) if x == lvl + k && s.is_empty()));
        (*l < lvl && sp.len() == under && sp.iter().enumerate().all(|(k, e)| own(k, e))).then_some(*l)
    }

    /// A class clause with dictionary type `ty` is in scope from here: the
    /// kinds of the type constructors it is about have the marks it asks,
    /// written or not (§9.8). Those of `cx` that `may` change; the levels
    /// changed.
    pub fn mark_by_clause(&mut self, cx: &mut Cx, ty: &Val, may: &dyn Fn(&Cx, usize) -> bool) -> Vec<usize> {
        let mut out = Vec::new();
        for (l, arrows) in self.clause_marks(cx.lvl(), ty) {
            if may(cx, l) {
                self.mark_local(cx, l, &arrows);
                out.push(l);
            }
        }
        out
    }

    /// Local `l` of `cx` has these marks too, in the checks that wait as
    /// well, which were asked for where it is the same local.
    fn mark_local(&mut self, cx: &mut Cx, l: usize, arrows: &[Arrow]) {
        let kind = self.local_kind(cx, l);
        let marked = eval(&self.g, &self.g.id_env(l), &with_marks(&kind, arrows));
        let was = cx.locals[l].clone();
        cx.local_mut(l).ty = marked.clone();
        for w in &mut self.mark_wants {
            if l < w.cx.lvl() && Rc::ptr_eq(&w.cx.locals[l], &was) {
                w.cx.local_mut(l).ty = marked.clone();
            }
        }
        self.index_retyped(cx, l, &was.ty);
    }

    /// The kind of local `l`, over the locals before it.
    pub fn local_kind(&self, cx: &Cx, l: usize) -> Tm {
        crate::core::zonk_metas(&self.g, l, &quote(&self.g, l, &force(&self.g, cx.locals[l].ty.clone())))
    }

    /// The type constructors of `cx` whose kinds were worked out from their
    /// uses (`inferred`) have the marks that what was elaborated since
    /// `from` asks of them. The levels changed.
    pub fn mark_by_uses(&mut self, cx: &mut Cx, from: usize, inferred: &dyn Fn(usize) -> bool) -> Vec<usize> {
        let mut out = Vec::new();
        for k in from..self.mark_wants.len() {
            let w = &self.mark_wants[k];
            let lvl = w.cx.lvl();
            let Some(l) = self.constructor_var(lvl, &w.value).filter(|l| inferred(*l)) else { continue };
            let arrows = self.kind_arrows(w.kind.clone(), lvl);
            self.mark_local(cx, l, &arrows);
            if !out.contains(&l) {
                out.push(l);
            }
        }
        out
    }

    /// Each class's parameters have the marks the clauses on them ask:
    /// `class Monad m : Applicative m` says of `m` what `Applicative` does,
    /// which says what `Functor` does. `tys` are the module's types.
    pub(super) fn mark_class_params(&mut self, tys: &[TyId]) {
        loop {
            let mut changed = false;
            for t in tys {
                let Some(def) = self.class_defs.get(t) else { continue };
                for (s, at, _) in def.supers.clone() {
                    for (k, p) in at.iter().enumerate() {
                        let Some((_, asked)) = self.g.tys[s.0 as usize].params.get(k) else { continue };
                        let mut arrows = Vec::new();
                        let mut kind = asked;
                        while let Tm::Pi(_, _, _, _, b, a) = kind {
                            arrows.push(*a);
                            kind = b;
                        }
                        let Some((_, own)) = self.g.tys[t.0 as usize].params.get(*p) else { continue };
                        let marked = with_marks(own, &arrows);
                        if !crate::core::tm_eq(&marked, own) {
                            self.g.tys[t.0 as usize].params[*p].1 = marked;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        // The functions that read a class's types take its parameters.
        let readers: Vec<(TyId, DefId)> = self.assoc_defs.iter().filter(|((t, _), _)| tys.contains(t)).map(|((t, _), d)| (*t, *d)).collect();
        for (t, d) in readers {
            fn put(ty: &Tm, params: &[(Name, Tm)]) -> Tm {
                match (ty, params) {
                    (Tm::Pi(x, m, i, _, b, o), [(_, kind), rest @ ..]) => Tm::Pi(x.clone(), *m, *i, Rc::new(kind.clone()), Rc::new(put(b, rest)), *o),
                    _ => ty.clone(),
                }
            }
            let ty = put(&self.g.defs[d.0 as usize].ty, &self.g.tys[t.0 as usize].params);
            self.g.defs[d.0 as usize].ty = ty;
        }
    }

    /// The types of `cx`'s locals, by level.
    fn local_tys(&self, cx: &Cx) -> Vec<Val> {
        cx.locals.iter().map(|l| l.ty.clone()).collect()
    }

    /// The type of a type-level neutral value, where it can be read off its
    /// head: `tys` are the types of the variables, by level.
    fn stuck_type(&self, tys: &[Val], h: &Head, sp: &[Elim]) -> Option<Val> {
        let mut ty = match h {
            Head::Var(l) => tys.get(*l)?.clone(),
            Head::Def(d) => eval(&self.g, &crate::core::Env::new(), &self.g.defs[d.0 as usize].ty),
            Head::Meta(_) | Head::Prim(..) => return None,
        };
        for (k, e) in sp.iter().enumerate() {
            ty = match (force(&self.g, ty), e) {
                (Val::Pi(_, _, _, _, c, _), Elim::App(a, _)) => apply_closure(&self.g, &c, a.clone()),
                (Val::TyCon(_, params), Elim::Field(con, i)) => {
                    // Over the type's parameters and the fields before it.
                    let of = Val::Neutral(h.clone(), Rc::new(sp[..k].to_vec()));
                    let before = (0..*i).map(|j| crate::core::field(&self.g, of.clone(), *con, j));
                    let env = params.iter().cloned().chain(before).collect::<crate::core::Env>();
                    eval(&self.g, &env, &self.g.cons[con.0 as usize].fields[*i].3)
                }
                _ => return None,
            };
        }
        Some(ty)
    }

    /// Is `v`, over `lvl` variables, `Type` or a kind?
    pub fn is_kind(&self, v: &Val, lvl: usize) -> bool {
        match force(&self.g, v.clone()) {
            Val::Univ(_) => true,
            Val::Pi(_, _, _, _, c, _) => self.is_kind(&apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1),
            _ => false,
        }
    }

    /// The arrows of a kind, outermost first, over `lvl` variables.
    fn kind_arrows(&self, kind: Val, lvl: usize) -> Vec<Arrow> {
        let mut out = Vec::new();
        let mut k = force(&self.g, kind);
        while let Val::Pi(_, _, _, _, c, arrow) = k {
            k = force(&self.g, apply_closure(&self.g, &c, Val::var(lvl + out.len())));
            out.push(arrow);
        }
        out
    }

    /// The variance of each of the `n` arguments of a type whose head is
    /// `head`, not a known type (`applied_args`): what the marks of its kind
    /// say, invariant where there is none.
    pub fn head_variances(&self, cx: &Cx, head: &Val, n: usize) -> Vec<Variance> {
        let kind = match head {
            Val::Neutral(h, sp) => self.stuck_type(&self.local_tys(cx), h, sp),
            _ => None,
        };
        let mut arrows = kind.map(|k| self.kind_arrows(k, cx.lvl())).unwrap_or_default();
        arrows.resize(n, Arrow::Fn);
        arrows
            .into_iter()
            .map(|a| match a {
                Arrow::Pos => Variance::Co,
                Arrow::Neg => Variance::Contra,
                Arrow::Fn | Arrow::Once => Variance::Inv,
            })
            .collect()
    }

    /// The kind that says that `head`, a type constructor whose kind the
    /// source writes, only holds values of its arguments: its own with `+`
    /// where it has no mark.
    pub fn holding_kind(&self, cx: &Cx, head: &Val) -> Option<Text> {
        let Val::Neutral(h @ Head::Var(_), sp) = head else { return None };
        let kind = quote(&self.g, cx.lvl(), &self.stuck_type(&self.local_tys(cx), h, sp)?);
        let mut arrows = Vec::new();
        let mut at = &kind;
        while let Tm::Pi(_, _, _, _, b, _) = at {
            arrows.push(Arrow::Pos);
            at = b;
        }
        (!arrows.is_empty()).then(|| show_marked(&self.g, cx, &with_marks(&kind, &arrows)))
    }

    /// The kind (or type) of the parameter each of `args` is given for, at
    /// `head`, not a known type (`applied_args`), where it is known.
    pub fn arg_kinds<'a>(&self, cx: &Cx, head: &Val, args: impl Iterator<Item = &'a Val>) -> Vec<Option<Val>> {
        let mut of = match head {
            Val::Neutral(h, sp) => self.stuck_type(&self.local_tys(cx), h, sp),
            _ => None,
        };
        args.map(|a| match of.take().map(|k| force(&self.g, k)) {
            Some(Val::Pi(_, _, _, dom, c, _)) => {
                of = Some(apply_closure(&self.g, &c, a.clone()));
                Some((*dom).clone())
            }
            _ => None,
        })
        .collect()
    }

    /// `f` on each immediate subterm of `t`, with the types of the variables
    /// it is under (`Val::Error` where they aren't known) pushed on `tys`.
    fn map_typed(&self, t: &Tm, tys: &mut Vec<Val>, f: &mut dyn FnMut(&Tm, &mut Vec<Val>) -> Tm) -> Tm {
        let outer = tys.len();
        let value = |tys: &[Val], t: &Tm| eval(&self.g, &self.g.id_env(tys.len()), t);
        let mut branches = match t {
            // The types of the fields each branch binds.
            Tm::Case(s, c) => {
                let of = match force(&self.g, value(tys, s)) {
                    Val::Neutral(h, sp) => self.stuck_type(tys, &h, &sp).map(|t| force(&self.g, t)),
                    _ => None,
                };
                c.branches.iter().map(|(con, n, _)| self.branch_types(of.as_ref(), *con, *n, outer)).collect::<Vec<_>>()
            }
            _ => Vec::new(),
        }
        .into_iter();
        let mut seen = 0;
        t.map_sub(|x, n| {
            match t {
                Tm::Pi(_, _, _, a, _, _) if n == 1 => {
                    let a = value(tys, a);
                    tys.push(a);
                }
                // The scrutinee comes first, then the branches in order.
                Tm::Case(_, c) if seen > 0 && seen <= c.branches.len() => tys.extend(branches.next().unwrap_or_default()),
                _ => {}
            }
            seen += 1;
            tys.resize(outer + n, Val::Error);
            let r = f(x, tys);
            tys.truncate(outer);
            r
        })
    }

    /// The types of the `n` fields a branch for `con` binds, at levels from
    /// `lvl`, of a value of type `of`.
    fn branch_types(&self, of: Option<&Val>, con: ConId, n: usize, lvl: usize) -> Vec<Val> {
        let Some(Val::TyCon(_, params)) = of else { return Vec::new() };
        let fields = &self.g.cons[con.0 as usize].fields;
        if fields.len() != n {
            return Vec::new();
        }
        (0..n)
            .map(|k| {
                let env = params.iter().cloned().chain((0..k).map(|j| Val::var(lvl + j))).collect::<crate::core::Env>();
                eval(&self.g, &env, &fields[k].3)
            })
            .collect()
    }

    /// `t`, a type over variables of types `tys`, with each type applied to
    /// an argument its kind marks replaced by one that holds the argument
    /// as the mark says: `f a` with `f~(+Type -> Type)` by one that
    /// may be `f` or `a`, and with `f~(-Type -> Type)` by `a -> f`. So
    /// whatever looks at where types occur in `t` sees what every `f` of
    /// that kind may do with its argument. An unmarked argument stays where
    /// it is, where anything may be done with it.
    pub(super) fn open_marks(&self, t: &Tm, tys: &mut Vec<Val>) -> Tm {
        if matches!(t, Tm::App(..)) && !matches!(t.spine().0, Tm::TyCon(_) | Tm::TyConApp(..)) {
            let (_, args) = t.spine();
            let lvl = tys.len();
            // The application itself, evaluated: its arguments are the last
            // ones of the value's.
            let arrows = match force(&self.g, eval(&self.g, &self.g.id_env(lvl), t.head())) {
                Val::Neutral(h, sp) => self.stuck_type(tys, &h, &sp).map(|k| self.kind_arrows(k, lvl)).unwrap_or_default(),
                _ => Vec::new(),
            };
            if arrows.iter().take(args.len()).any(|a| a.is_mark()) {
                let mut head = self.open_marks(t.head(), tys);
                let (mut held, mut taken) = (Vec::new(), Vec::new());
                let mut at = t;
                let mut parts = Vec::new();
                while let Tm::App(f, a, i, m, p) = at {
                    parts.push((a, *i, *m, *p));
                    at = f;
                }
                for (k, (a, i, m, p)) in parts.into_iter().rev().enumerate() {
                    let a = self.open_marks(a, tys);
                    match arrows.get(k) {
                        Some(Arrow::Pos) => held.push(a),
                        Some(Arrow::Neg) => taken.push(a),
                        _ => head = Tm::App(Rc::new(head), Rc::new(a), i, m, p),
                    }
                }
                let mut out = if held.is_empty() { head } else { any_of(std::iter::once(head).chain(held).collect()) };
                for a in taken {
                    let under = crate::core::rename_free(&out, 0, &|j| j + 1);
                    out = Tm::Pi(Rc::from("_"), Mult::Many, Icit::Expl, Rc::new(a), Rc::new(under), Arrow::Fn);
                }
                return out;
            }
        }
        self.map_typed(t, tys, &mut |x, tys| self.open_marks(x, tys))
    }

    /// The type constructor among `params` whose kind says `-` of an
    /// argument holding `me` in `t`, by name.
    pub(super) fn marked_taker(&self, t: &Tm, tys: &mut Vec<Val>, me: TyId, params: &[(Name, Tm)]) -> Option<Text> {
        if let (Tm::Var(i), args) = t.spine() {
            let lvl = tys.len() - 1 - i;
            let arrows = self.kind_arrows(tys[lvl].clone(), tys.len());
            if let Some((name, _)) = params.get(lvl).filter(|_| args.iter().zip(&arrows).any(|(a, m)| *m == Arrow::Neg && super::positivity::occurs_ty(a, me))) {
                return Some(local_named(name));
            }
        }
        let mut found = None;
        self.map_typed(t, tys, &mut |x, tys| {
            found = found.take().or_else(|| self.marked_taker(x, tys, me, params));
            Tm::Error
        });
        found
    }

    /// Can a type constructor of `kind`'s shape fail to be of it? With a
    /// mark; or where an argument is a type constructor itself, of which
    /// one given for it may ask a mark that `kind` doesn't promise.
    fn asks_marks(&self, kind: &Val, lvl: usize) -> bool {
        match force(&self.g, kind.clone()) {
            // Most types asked for are no kinds.
            Val::Pi(_, _, _, a, c, arrow) => {
                (arrow.is_mark() || matches!(force(&self.g, (*a).clone()), Val::Pi(..)) || self.asks_marks(&apply_closure(&self.g, &c, Val::var(lvl)), lvl + 1))
                    && self.is_kind(kind, lvl)
            }
            _ => false,
        }
    }

    /// `value` is given where a type of kind `kind` is asked, at `span`: its
    /// marks are checked once what it is made of is known (`check_marks`).
    pub fn want_marks(&mut self, cx: &Cx, value: &Val, kind: &Val, span: Span, asked: Option<Text>) {
        if !self.asks_marks(kind, cx.lvl()) {
            return;
        }
        self.mark_wants.push(MarkWant {
            cx: cx.clone(),
            value: value.clone(),
            kind: kind.clone(),
            span,
            asked,
            givens: self.givens.clone(),
            owner: self.cur_fn,
        });
    }

    /// Check the marks asked for so far. One of a type constructor not
    /// known yet waits, unless this is the module's `end`: then what left
    /// it unknown is an error of its own.
    pub fn check_marks(&mut self, end: bool) {
        let mut wants = std::mem::take(&mut self.mark_wants);
        // What is written before what is worked out from it.
        wants.sort_by_key(|w| w.asked.is_some());
        for w in wants {
            if has_meta(&quote(&self.g, w.cx.lvl(), &w.value)) {
                if !end {
                    self.mark_wants.push(w);
                }
                continue;
            }
            let givens = std::mem::replace(&mut self.givens, w.givens.clone());
            let owner = std::mem::replace(&mut self.cur_fn, w.owner);
            let saved = self.g.fuel.replace(crate::core::DEFAULT_FUEL);
            let tys = self.local_tys(&w.cx);
            let breach = self.breach(&tys, &w.value, &w.kind).and_then(|b| {
                // One type by the equations in scope (§9.3) is as good.
                let same = self.rep_deep(w.cx.lvl(), &w.value);
                self.breach(&tys, &same, &w.kind).map(|_| b)
            });
            match breach {
                // How some types hold their parameters is known only at the
                // end: what the module's instances give is part of it.
                Some(_) if !end => self.mark_wants.push(w.clone()),
                Some(b) => self.report_breach(&w, b),
                None => {}
            }
            self.g.fuel.set(saved);
            self.cur_fn = owner;
            self.givens = givens;
        }
    }

    /// Why `value`, a type constructor over variables of types `tys`, isn't
    /// of kind `kind`, if it isn't: applied to one variable for each
    /// parameter, it must hold the marked ones as their marks say.
    fn breach(&self, tys: &[Val], value: &Val, kind: &Val) -> Option<Breach> {
        let mut tys = tys.to_vec();
        let base = tys.len();
        let (mut body, mut kind) = (value.clone(), force(&self.g, kind.clone()));
        let mut arrows = Vec::new();
        let mut inner = false;
        while let Val::Pi(_, _, i, dom, c, arrow) = kind {
            let x = Val::var(tys.len());
            inner |= matches!(force(&self.g, (*dom).clone()), Val::Pi(..));
            arrows.push(arrow);
            tys.push((*dom).clone());
            body = crate::core::app(&self.g, body, x.clone(), i);
            kind = force(&self.g, apply_closure(&self.g, &c, x));
        }
        let lvl = tys.len();
        // A class's type that an instance gives is the type it gives.
        let body = self.given_types(&quote(&self.g, lvl, &body), lvl);
        let arm = self.arm_of(&body, &tys);
        let body = self.unfold_types(&body, lvl, &mut Vec::new());
        // Its parameter that is a type constructor is of the kind asked,
        // which may promise less than its own.
        if inner && self.asks_more(&body, &mut tys) {
            let mark = arrows.iter().copied().find(|a| a.is_mark()).unwrap_or(Arrow::Pos);
            return Some(Breach { mark, why: Why::Inner });
        }
        arrows.iter().enumerate().filter(|(_, a)| a.is_mark()).find_map(|(k, mark)| {
            let v = base + k;
            self.arm_breaks(&arm, 0, v, *mark, true).then(|| Breach { mark: *mark, why: self.why_breaks(&body, &mut tys.clone(), lvl - 1 - v, *mark, true) })
        })
    }

    /// Does `t`, its marks opened, hold variable `idx` other than `mark`
    /// says?
    fn breaks(&self, t: &Tm, idx: usize, mark: Arrow, pos: bool) -> bool {
        let keeps = match mark {
            Arrow::Neg => self.var_negative(t, idx, pos),
            _ => self.var_positive(t, idx),
        };
        !keeps || self.var_fixed(t, idx)
    }

    /// Does `t` give a type constructor to a parameter whose kind asks more
    /// than it is?
    fn asks_more(&self, t: &Tm, tys: &mut Vec<Val>) -> bool {
        let lvl = tys.len();
        let value = |t: &Tm| eval(&self.g, &self.g.id_env(lvl), t);
        let mut found = false;
        // The arguments, each with the kind of the parameter it is given to.
        let mut given: Vec<(Val, Val)> = Vec::new();
        if let Tm::TyConApp(id, args) = t {
            let args: Vec<Val> = args.iter().map(&value).collect();
            for (k, (_, ty)) in self.g.tys[id.0 as usize].params.iter().enumerate().take(args.len()) {
                let env = args[..k].iter().cloned().collect::<crate::core::Env>();
                given.push((args[k].clone(), eval(&self.g, &env, ty)));
            }
        } else if let (Tm::App(..), Val::Neutral(h, sp)) = (t, force(&self.g, value(t.head()))) {
            let mut kind = self.stuck_type(tys, &h, &sp);
            for a in t.spine().1 {
                let Some(Val::Pi(_, _, _, dom, c, _)) = kind.map(|k| force(&self.g, k)) else { break };
                let a = value(a);
                kind = Some(apply_closure(&self.g, &c, a.clone()));
                given.push((a, (*dom).clone()));
            }
        }
        for (a, kind) in given {
            found |= self.asks_marks(&kind, lvl) && self.breach(tys, &a, &kind).is_some();
        }
        if !found {
            self.map_typed(t, tys, &mut |x, tys| {
                found |= self.asks_more(x, tys);
                Tm::Error
            });
        }
        found
    }

    /// What in `t`, which `breaks` `mark` at variable `idx`, does.
    fn why_breaks(&self, t: &Tm, tys: &mut Vec<Val>, idx: usize, mark: Arrow, pos: bool) -> Why {
        let broken = |t: &Tm, tys: &mut Vec<Val>, idx: usize, pos: bool| self.breaks(&self.open_marks(t, tys), idx, mark, pos);
        // Where an argument is, by how what it is given to uses it: `pos`
        // for it, or nothing where that alone breaks `mark`.
        let side = |held: bool, taken: bool| match () {
            () if held => Some(pos),
            () if taken && mark == Arrow::Neg => Some(!pos),
            () => None,
        };
        match t {
            Tm::Pi(_, _, _, a, b, _) => {
                if mark == Arrow::Pos && occurs_var(a, idx) {
                    return Why::Place;
                }
                if broken(a, tys, idx, !pos) {
                    return self.why_breaks(a, tys, idx, mark, !pos);
                }
                tys.push(eval(&self.g, &self.g.id_env(tys.len()), a));
                let why = if broken(b, tys, idx + 1, pos) { self.why_breaks(b, tys, idx + 1, mark, pos) } else { Why::Place };
                tys.pop();
                why
            }
            Tm::TyConApp(id, args) => {
                let ti = &self.g.tys[id.0 as usize];
                for (k, a) in args.iter().enumerate().filter(|(_, a)| occurs_var(a, idx)) {
                    let is = |v: &[bool]| v.get(k).copied().unwrap_or(false);
                    if is(&ti.fixed) {
                        return self.fixed_by(*id, k).map_or(Why::Place, Why::Fixed);
                    }
                    match side(is(&ti.positive), is(&ti.negative)) {
                        // No value of the type holds it.
                        _ if is(&ti.positive) && is(&ti.negative) => {}
                        Some(pos) if broken(a, tys, idx, pos) => return self.why_breaks(a, tys, idx, mark, pos),
                        Some(_) => {}
                        None if ti.ctors.is_empty() || ti.is_abstract => return Why::Abstract(*id),
                        None => return self.why_field(*id, k, mark),
                    }
                }
                // Else in a type that one of its dictionaries gives.
                let inst = |a: &Tm| match a.spine().0 {
                    Tm::Def(d) if occurs_var(a, idx) && self.dict_class(*d).is_some() => Some(*d),
                    _ => None,
                };
                args.iter().find_map(inst).map_or(Why::Place, Why::Def)
            }
            Tm::App(..) => {
                let (h, args) = t.spine();
                let lvl = tys.len();
                if let Tm::Def(d) = h {
                    let (held, taken, _) = self.def_polarity(*d);
                    for (k, a) in args.iter().enumerate().filter(|(_, a)| occurs_var(a, idx)) {
                        let is = |v: &[bool]| v.get(k).copied().unwrap_or(false);
                        match side(is(&held), is(&taken)) {
                            Some(pos) if broken(a, tys, idx, pos) => return self.why_breaks(a, tys, idx, mark, pos),
                            Some(_) => {}
                            None => return Why::Def(*d),
                        }
                    }
                    return Why::Def(*d);
                }
                let v = force(&self.g, eval(&self.g, &self.g.id_env(lvl), h));
                let arrows = match &v {
                    Val::Neutral(h, sp) => self.stuck_type(tys, h, sp).map(|k| self.kind_arrows(k, lvl)).unwrap_or_default(),
                    _ => Vec::new(),
                };
                for (k, a) in args.iter().enumerate().filter(|(_, a)| occurs_var(a, idx)) {
                    let arrow = arrows.get(k).copied().unwrap_or(Arrow::Fn);
                    match side(arrow == Arrow::Pos, arrow == Arrow::Neg) {
                        Some(pos) if broken(a, tys, idx, pos) => return self.why_breaks(a, tys, idx, mark, pos),
                        Some(_) => {}
                        None if arrow == Arrow::Neg => return Why::Place,
                        // Named where it is a variable of the scope.
                        None => return Why::Head(if let Tm::Var(i) = h { Some(lvl - 1 - i) } else { None }),
                    }
                }
                Why::Place
            }
            Tm::Case(s, _) if occurs_var(s, idx) => Why::Computed,
            Tm::Case(..) => {
                let mut why = None;
                self.map_typed(t, &mut tys.clone(), &mut |x, inner| {
                    let at = idx + (inner.len() - tys.len());
                    if why.is_none() && broken(x, inner, at, pos) {
                        why = Some(self.why_breaks(x, inner, at, mark, pos));
                    }
                    Tm::Error
                });
                why.unwrap_or(Why::Place)
            }
            _ => Why::Place,
        }
    }

    /// The field of a constructor of `id`, not abstract, that holds the
    /// type's parameter `p` other than `mark` says.
    fn why_field(&self, id: TyId, p: usize, mark: Arrow) -> Why {
        for c in &self.g.tys[id.0 as usize].ctors {
            let arm = self.arm(*c);
            if let Some(k) = (0..self.g.cons[c.0 as usize].fields.len()).find(|k| self.arm_breaks(&arm, *k, p, mark, false)) {
                let mut tys = self.con_tys(*c);
                let idx = tys.len() - 1 - p;
                let field = self.unfold_types(&self.field_in_all(*c, k), tys.len(), &mut Vec::new());
                let why = if self.breaks(&self.open_marks(&field, &mut tys), idx, mark, true) { self.why_breaks(&field, &mut tys, idx, mark, true) } else { Why::Place };
                return Why::Field { con: *c, field: k, param: p, why: Box::new(why) };
            }
        }
        Why::Place
    }

    /// The types of constructor `c`'s type's parameters, then of its
    /// fields, by level.
    pub(super) fn con_tys(&self, c: ConId) -> Vec<Val> {
        let ci = &self.g.cons[c.0 as usize];
        let params = self.g.tys[ci.ty.0 as usize].params.iter().map(|(_, t)| t);
        params.chain(ci.fields.iter().map(|f| &f.3)).enumerate().map(|(k, t)| eval(&self.g, &self.g.id_env(k), t)).collect()
    }

    /// The type of field `k` of `c`, over its type's parameters and all the
    /// fields.
    pub(super) fn field_in_all(&self, c: ConId, k: usize) -> Tm {
        let ci = &self.g.cons[c.0 as usize];
        let n = ci.fields.len();
        crate::core::rename_free(&ci.fields[k].3, 0, &|j| j + (n - k))
    }

    /// `v`, a type constructor, as a message shows it: `Pair k`, not
    /// `\\y -> Pair k y`.
    fn show_constructor(&self, cx: &Cx, v: &Val) -> Text {
        fn short(g: &crate::core::Globals, t: &Tm) -> Tm {
            let t = t.map_sub(|x, _| short(g, x));
            let Tm::Lam(_, _, i, b) = &t else { return t };
            let last = |a: &Tm| matches!(a, Tm::Var(0));
            let down = |t: &Tm| crate::core::rename_free(t, 0, &|j| j - 1);
            match &**b {
                Tm::App(f, a, j, _, _) if i == j && last(a) && !occurs_var(f, 0) => down(f),
                // Written to its last argument: what it takes is what comes
                // after those it is given.
                Tm::TyConApp(id, args) if g.ty_order(*id).last().is_some_and(|k| args.get(*k).is_some_and(last) && args.iter().enumerate().all(|(j, a)| j == *k || !occurs_var(a, 0))) => {
                    let order = g.ty_order(*id);
                    order[..order.len() - 1].iter().fold(Tm::TyCon(*id), |f, k| {
                        let icit = if g.is_ty_dict(*id, *k) { Icit::Impl } else { Icit::Expl };
                        Tm::App(Rc::new(f), Rc::new(down(&args[*k])), icit, Mult::Many, crate::core::Pos::NONE)
                    })
                }
                _ => t,
            }
        }
        show_marked(&self.g, cx, &short(&self.g, &self.reduce_assoc(cx.lvl(), &quote(&self.g, cx.lvl(), v))))
    }

    /// E0382: a type constructor given where a kind asks more of it.
    fn report_breach(&mut self, w: &MarkWant, b: Breach) {
        // One without the instance a clause asks for is that error.
        let at = self.real_span(&self.cur, w.span);
        let here = |d: &Diagnostic| d.is_error() && d.span.start < at.end && at.start < d.span.end;
        if self.diags.iter().any(|(m, d)| *m == self.cur && here(d)) {
            return;
        }
        let kind = self.show_val(&w.cx, &w.kind);
        let shown = self.show_constructor(&w.cx, &w.value);
        // One worked out from a type its declaration writes, where the
        // error is already.
        if w.asked.is_some() {
            let holds = |s: &Span, x: Span| s.start <= x.start && x.end <= s.end;
            let decls = self.decl_spans.get(&self.cur).into_iter().flatten().map(|(s, _)| s).filter(|s| holds(s, at));
            let name = format!("`{}`", shown.plain());
            let said = |d: &Diagnostic| d.code == "E0382" && (holds(&at, d.span) || decls.clone().any(|s| holds(s, d.span))) && d.message.plain().contains(&name);
            if self.diags.iter().any(|(m, d)| *m == self.cur && said(d)) {
                return;
            }
        }
        let own = self.constructor_var(w.cx.lvl(), &w.value);
        let mut diag = if let Some(l) = own {
            // The variable itself: its kind is where to say it.
            let has = self.show_val(&w.cx, &w.cx.locals[l].ty);
            Diagnostic::error("E0382", text!("`{shown}` is of kind `{has}`, but `{kind}` is needed here"), w.span)
                .with_note(text!("a type constructor of kind `{has}` may use its argument in any way"))
                .with_help(text!("give `{shown}` the kind `{kind}` where it is declared"))
        } else {
            Diagnostic::error("E0382", text!("`{shown}` is not of kind `{kind}`"), w.span)
        };
        if let Some(asked) = &w.asked {
            diag = diag.with_label(text!("`{shown}` is given as {asked}"));
        }
        if own.is_none() {
            let names: Vec<Text> = (0..w.cx.lvl()).map(|l| marked_local(&w.cx, l, &w.cx.locals[l].name)).collect();
            diag = self.explain(diag, b.mark, &b.why, &names);
        }
        self.err(diag);
    }

    /// `diag` with why the type constructor doesn't keep `mark`: a label at
    /// each field on the way, then what the mark asks. `names` are the
    /// variables' of its scope, by level.
    fn explain(&self, mut diag: Diagnostic, mark: Arrow, why: &Why, names: &[Text]) -> Diagnostic {
        let asks = match mark {
            Arrow::Neg => text!("`-` asks that a type constructor only takes values of its argument: they are to the left of an `->`"),
            _ => text!("`+` asks that a type constructor only holds values of its argument: none is to the left of an `->`"),
        };
        let (mut why, mut names) = (why, names.to_vec());
        while let Why::Field { con, field, param, why: inner } = why {
            let ci = &self.g.cons[con.0 as usize];
            let ti = &self.g.tys[ci.ty.0 as usize];
            let (f, x) = (field_named(&ci.fields[*field].0), local_named(&ti.params[*param].0));
            names = ti.params.iter().map(|(n, _)| local_named(n)).chain(ci.fields.iter().map(|f| field_named(&f.0))).collect();
            let label = match &**inner {
                Why::Place if mark == Arrow::Neg => text!("`{f}` has `{x}` outside the left of an `->`"),
                Why::Place => text!("`{f}` has `{x}` to the left of an `->`"),
                Why::Computed => text!("which type `{f}` has depends on `{x}`"),
                Why::Head(Some(l)) if *l < names.len() => text!("`{f}` gives `{x}` to `{}`, whose kind has no mark", names[*l]),
                Why::Head(_) => text!("`{f}` gives `{x}` to a type constructor whose kind has no mark"),
                Why::Abstract(t) => text!("`{f}` gives `{x}` to `{}`, whose parameter has no mark", self.named_ty(*t)),
                Why::Def(d) if self.dict_class(*d).is_some() => text!("`{f}` holds a type that `instance {}` gives", self.named_def(*d)),
                Why::Def(d) => text!("`{f}` gives `{x}` to `{}`", self.named_def(*d)),
                Why::Field { con, .. } => text!("`{f}` gives `{x}` to `{}`", self.named_ty(self.g.cons[con.0 as usize].ty)),
                Why::Fixed(_) | Why::Inner => text!("`{f}` holds `{x}` here"),
            };
            let at = [Target::Field(*con, *field), Target::Con(*con), Target::Ty(ci.ty)].iter().find_map(|t| self.decl_at.get(t));
            diag = match at {
                Some((m, span)) => diag.with_secondary_in(m.clone(), *span, label),
                None => diag.with_note(label),
            };
            why = inner;
        }
        let note = match why {
            Why::Place | Why::Computed | Why::Field { .. } => asks,
            Why::Head(l) => match l.and_then(|l| names.get(l)) {
                Some(f) => text!("`{f}`'s kind has no mark, so it may use its argument in any way"),
                None => text!("a type constructor whose kind has no mark may use its argument in any way"),
            },
            Why::Abstract(t) => {
                let (name, ti) = (self.named_ty(*t), &self.g.tys[t.0 as usize]);
                let sign = if mark == Arrow::Neg { text!("-") } else { text!("+") };
                if self.can_change(&ti.module) {
                    diag = diag.with_help(text!("`{name}`'s module can mark its parameter `{sign}`, if its fields allow it"));
                }
                text!("`{name}` is abstract, and its parameter has no mark, so it may use it in any way")
            }
            Why::Def(d) if self.dict_class(*d).is_some() => {
                let does = if mark == Arrow::Neg { text!("take") } else { text!("hold") };
                text!("a type that `instance {}` gives doesn't only {does} values of the argument", self.named_def(*d))
            }
            Why::Def(d) => text!("`{}` may use its argument in any way", self.named_def(*d)),
            Why::Fixed(by) => text!("{by}, so a value says which type the argument is, and it must match exactly"),
            Why::Inner => text!("it asks a mark of the type constructor it is given, and this kind promises none"),
        };
        diag.with_note(note)
    }
}
