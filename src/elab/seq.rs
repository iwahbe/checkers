//! Building sequences (§9.8): `[]`, `x :: xs` and `[x, y]` at any type with
//! an instance of `Build`. A `List` is built in, of its constructors. The
//! type expected decides which sequence is built; where it isn't known yet,
//! the value's type is `undecided kind elem` (`WellKnown::undecided`), and
//! its term an unknown function of its parts, filled in once something
//! decides it: a `List` where nothing does.

use super::expr::JoinArg;
use super::*;
use crate::core::undecided;
use crate::syntax::ast::Expr;

/// How values of a sequence's type are built.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SeqKind {
    /// Of `List`'s constructors.
    List,
    /// Not known yet.
    Undecided,
    /// By its instance of `Build`, or its clause's; the parameter that is
    /// its elements' type, if one is (`Globals::build_param`).
    Class(Option<usize>),
}

/// A sequence's type that `[]`, `x :: xs` and `[x, y]` build.
pub struct SeqView {
    pub ty: Val,
    pub elem: Val,
    pub kind: SeqKind,
}

/// The parts of a sequence written: its elements, then `rest`, or nothing.
#[derive(Clone)]
pub struct SeqParts {
    pub items: Vec<(Tm, Span)>,
    pub rest: Option<Tm>,
}

/// A sequence written where its type isn't known.
#[derive(Clone)]
pub struct SeqSite {
    cx: Cx,
    givens: Vec<tyeq::Given>,
    owner: Option<DefId>,
    /// `in_spec`, `in_proof` and `in_erased` there.
    within: (usize, usize, usize),
    span: Span,
    /// The unknown function's term in `cx`.
    head: Tm,
    ty: Val,
    elem: Val,
    parts: SeqParts,
    done: bool,
}

/// `Build`'s functions at one type, as terms, with `cons`'s parameters'
/// multiplicities.
struct Builder {
    nil: Tm,
    cons: Tm,
    mults: (Mult, Mult),
}

impl Elab {
    /// Instance `def`, of `class` at type `key`: whether its type can be
    /// built, or which parameter is its elements' type (`types`: what it
    /// gives for its class's types).
    pub(super) fn note_sequence(&mut self, def: DefId, types: &[Option<Tm>]) {
        let Some(core) = self.modules.get(super::qualify::prelude_home("Seq")) else { return };
        let Some(Sym::Ty(seq)) = core.types.get("Seq").copied() else { return };
        let Some((key, vars)) = self.instances.iter().filter(|((c, _), _)| *c == seq).find_map(|((_, key), is)| {
            let i = is.iter().find(|i| i.def == def)?;
            match i.pats.first()? {
                super::classes::InstPat::Head(_, vars) => Some((*key, vars.clone())),
                super::classes::InstPat::Var(_) => None,
            }
        }) else {
            return;
        };
        // `Elem`, the class's first type, a function of the instance's
        // variables.
        let Some(Some(t)) = types.first() else { return };
        let mut t = t;
        let mut n = 0;
        while let Tm::Lam(_, _, _, b) = t {
            t = b;
            n += 1;
        }
        let Tm::Var(i) = t else { return };
        if let Some(k) = vars.iter().position(|v| *v == n - 1 - i) {
            self.g.seq_params.insert(key, k);
        }
    }

    /// Is `t` the prelude's class `Build`?
    pub fn is_build(&self, t: TyId) -> bool {
        let ti = &self.g.tys[t.0 as usize];
        &*ti.name == "Build" && *ti.module == *super::qualify::prelude_home("Build")
    }

    /// Is `d` a function of an instance of `Build`?
    pub fn builds_member(&self, d: DefId) -> bool {
        self.inst_member_of.get(&d).is_some_and(|dict| {
            let mut t = &self.g.defs[dict.0 as usize].ty;
            while let Tm::Pi(_, _, _, _, b, _) = t {
                t = b;
            }
            match t {
                Tm::TyConApp(c, _) | Tm::TyCon(c) => self.is_build(*c),
                _ => matches!(t.head(), Tm::TyCon(c) if self.is_build(*c)),
            }
        })
    }

    /// A sequence's type, if values of `ty` can be built (§9.8).
    pub fn seq_view(&mut self, cx: &Cx, ty: &Val, span: Span) -> Option<SeqView> {
        self.find_type_dicts(ty);
        let ty = self.force(ty);
        let (elem, kind) = match &ty {
            Val::TyCon(id, args) if Some(*id) == self.g.well_known.list => (args[0].clone(), SeqKind::List),
            Val::TyCon(id, args) if Some(*id) == self.g.well_known.undecided => (args[1].clone(), SeqKind::Undecided),
            _ => {
                self.operator_method(cx, "Build", "cons", &ty)?;
                let param = match &ty {
                    Val::TyCon(id, _) => self.g.build_param(*id),
                    _ => None,
                };
                let elem = match (&ty, param) {
                    (Val::TyCon(_, args), Some(k)) => args[k].clone(),
                    _ => {
                        let (_, cons_ty) = self.build_fn(cx, "cons", &ty, span)?;
                        let Val::Pi(_, _, _, dom, _, _) = self.force(&cons_ty) else { return None };
                        self.find_type_dicts(&dom);
                        crate::core::class_type_at(&self.g, &dom).unwrap_or_else(|| (*dom).clone())
                    }
                };
                (elem, SeqKind::Class(param))
            }
        };
        Some(SeqView { ty, elem, kind })
    }

    /// The type of a sequence as `view`'s, of elements of type `elem`.
    pub fn seq_of(&self, view: &SeqView, elem: Val) -> Val {
        let at = match view.kind {
            SeqKind::List => 0,
            SeqKind::Undecided => 1,
            SeqKind::Class(Some(k)) => k,
            SeqKind::Class(None) => return view.ty.clone(),
        };
        match &view.ty {
            Val::TyCon(t, args) => Val::TyCon(*t, args.iter().enumerate().map(|(k, a)| if k == at { elem.clone() } else { a.clone() }).collect()),
            _ => view.ty.clone(),
        }
    }

    /// The type of a sequence of `elem`s that nothing has decided yet.
    pub fn undecided_seq(&mut self, cx: &Cx, elem: Val) -> Val {
        if self.g.well_known.undecided.is_none() {
            return self.ty_val(self.g.well_known.list, vec![elem]);
        }
        let kind = self.fresh_meta_val(cx);
        self.seq_kinds.push((cx.lvl(), kind.clone()));
        self.ty_val(self.g.well_known.undecided, vec![kind, elem])
    }

    /// `Build`'s function `name` at type `ty`, its dictionary asked for, and
    /// its type.
    fn build_fn(&mut self, cx: &Cx, name: &str, ty: &Val, span: Span) -> Option<(Tm, Val)> {
        let m = self.operator_method(cx, "Build", name, ty)?;
        let (f, fty) = self.sym_term(cx, Sym::Def(m), span);
        self.pending_inst = None;
        let Val::Pi(_, m, i, _, c, _) = self.force(&fty) else { return None };
        let f = Tm::App(Rc::new(f), Rc::new(quote(&self.g, cx.lvl(), ty)), i, m, crate::core::Pos::new(span));
        self.name_span = span;
        Some(self.insert(cx, f, apply_closure(&self.g, &c, ty.clone())))
    }

    fn builder(&mut self, cx: &Cx, ty: &Val, span: Span) -> Option<Builder> {
        let (nil, _) = self.build_fn(cx, "nil", ty, span)?;
        let (cons, cons_ty) = self.build_fn(cx, "cons", ty, span)?;
        let Val::Pi(_, first, _, _, c, _) = self.force(&cons_ty) else { return None };
        let Val::Pi(_, rest, ..) = self.force(&apply_closure(&self.g, &c, Val::Error)) else { return None };
        Some(Builder { nil, cons, mults: (first, rest) })
    }

    /// `x1 :: … :: rest` (`[x1, …]` with no `rest`), where a `view` is
    /// expected.
    pub(super) fn check_seq(&mut self, cx: &mut Cx, expected: &Val, view: &SeqView, items: &[&Expr], rest: Option<&Expr>, (span, tail): (Span, bool)) -> Tm {
        // Checked, so that the elements' type is the expected one (#554).
        let start = self.once_lifted.len();
        let exprs: Vec<&Expr> = items.iter().copied().chain(rest).collect();
        let tys: Vec<Val> = items.iter().map(|_| view.elem.clone()).chain(rest.map(|_| view.ty.clone())).collect();
        let mut ts = self.check_parts(cx, &exprs, &tys);
        let rest_tm = rest.and_then(|_| ts.pop());
        let parts = SeqParts { items: ts.into_iter().zip(items.iter().map(|it| it.span)).collect(), rest: rest_tm };
        let t = self.seq_tm(cx, view, parts, span);
        let lifted = self.once_lifted.split_off(start);
        if !lifted.is_empty() {
            let of = |p: &&OnceLift| rest.is_some_and(|r| p.span == r.span);
            let elem = self.or_once_all(cx, &view.elem, lifted.iter().filter(|p| !of(p)).map(|p| p.given.clone()));
            let given = self.or_once_all(cx, &self.seq_of(view, elem), lifted.iter().filter(of).map(|p| p.given.clone()));
            self.once_holder(cx, expected, &given, &t, span, tail, lifted);
        }
        t
    }

    /// `check_seq`, a branch of an `if` or `match` whose type is inferred
    /// (§7.5): its elements are branches of their own join, as in a
    /// sequence whose type is inferred.
    pub(super) fn check_seq_branch(&mut self, cx: &mut Cx, expected: &Val, view: &SeqView, items: &[&Expr], rest: Option<&Expr>, span: Span) -> Tm {
        // An empty sequence's elements may be of any type: it says nothing
        // of the join's, which the other values decide.
        let (ts, elem) = if items.is_empty() {
            (Vec::new(), self.fresh_meta_val(cx))
        } else {
            let facts = cx.facts.len();
            let (p, m) = self.join_placeholder(cx, Some(&view.elem));
            let ts: Vec<(Tm, Span)> = items.iter().map(|it| (self.check(cx, it, &p, false), it.span)).collect();
            (ts, self.joined_type(cx, facts, m, &p))
        };
        let own = SeqView { ty: self.seq_of(view, elem.clone()), elem, kind: view.kind };
        // `x :: xs` holds what `[x]` and `xs` do: their join.
        let (own, rest) = match rest {
            None => (own, None),
            Some(r) => {
                let facts = cx.facts.len();
                let (q, n) = self.join_placeholder(cx, Some(&view.ty));
                let rt = self.check(cx, r, &q, false);
                let rest = self.joined_type(cx, facts, n, &q);
                let ty = self.join_types(cx, &own.ty, &rest);
                (self.seq_view(cx, &ty, span).unwrap_or(own), Some(rt))
            }
        };
        let t = self.seq_tm(cx, &own, SeqParts { items: ts, rest }, span);
        self.branch_of_parts(cx, expected, t, own.ty, span)
    }

    /// A sequence of parts already checked against its type `ty`, one not
    /// decided when it was made: its term and type.
    pub(super) fn infer_seq(&mut self, cx: &Cx, ty: Val, parts: SeqParts, span: Span) -> (Tm, Val) {
        match self.seq_view(cx, &ty, span) {
            Some(view) if view.kind != SeqKind::Class(None) => (self.seq_tm(cx, &view, parts, span), ty),
            // Decided by its rest, of a type whose elements are compared
            // with its own (`decide_site`).
            _ => {
                let Val::TyCon(_, args) = &ty else { return (Tm::Error, Val::Error) };
                let view = SeqView { ty: ty.clone(), elem: args.last().cloned().unwrap_or(Val::Error), kind: SeqKind::Undecided };
                (self.seq_tm(cx, &view, parts, span), ty)
            }
        }
    }

    /// The sequence of type `view` with these parts, each of the type it
    /// needs.
    pub fn seq_tm(&mut self, cx: &Cx, view: &SeqView, parts: SeqParts, span: Span) -> Tm {
        match view.kind {
            SeqKind::Undecided => self.seq_site(cx, view, parts, span),
            SeqKind::List => self.list_of(cx.lvl(), &view.elem, parts),
            SeqKind::Class(_) => match self.builder(cx, &view.ty, span) {
                Some(b) => b.chain(parts),
                None => Tm::Error,
            },
        }
    }

    fn list_of(&self, lvl: usize, elem: &Val, parts: SeqParts) -> Tm {
        let (Some(nil), Some(cons)) = (self.g.well_known.nil, self.g.well_known.cons) else { return Tm::Error };
        let et = quote(&self.g, lvl, elem);
        let rest = parts.rest.unwrap_or_else(|| Tm::ConApp(nil, vec![et.clone()]));
        parts.items.into_iter().rev().fold(rest, |t, (x, _)| Tm::ConApp(cons, vec![et.clone(), x, t]))
    }

    fn seq_site(&mut self, cx: &Cx, view: &SeqView, parts: SeqParts, span: Span) -> Tm {
        let head = self.fresh_meta(cx);
        let Tm::Meta(meta) = head.head() else { unreachable!() };
        self.g.op_metas.borrow_mut().insert(*meta);
        let args = parts.items.iter().map(|(t, _)| t).chain(&parts.rest);
        let t = args.fold(head.clone(), |f, a| Tm::App(Rc::new(f), Rc::new(a.clone()), Icit::Expl, Mult::Many, crate::core::Pos::new(span)));
        self.seq_sites.push(SeqSite {
            cx: cx.clone(),
            givens: self.givens.clone(),
            owner: self.cur_fn,
            within: (self.in_spec, self.in_proof, self.in_erased),
            span,
            head,
            ty: view.ty.clone(),
            elem: view.elem.clone(),
            parts,
            done: false,
        });
        // A part of it may have decided its type: `ys` of `x :: ys`.
        if undecided(&self.g, &self.force(&view.ty)).is_none() {
            self.g.seq_decided.set(true);
            self.decide_sequences();
        }
        t
    }

    /// Build the sequences whose types have become known.
    pub fn decide_sequences(&mut self) {
        while self.g.seq_decided.replace(false) {
            for k in 0..self.seq_sites.len() {
                if self.seq_sites[k].done || undecided(&self.g, &self.force(&self.seq_sites[k].ty)).is_some() {
                    continue;
                }
                self.seq_sites[k].done = true;
                let site = self.seq_sites[k].clone();
                self.decide_site(site);
            }
        }
    }

    fn decide_site(&mut self, site: SeqSite) {
        let givens = std::mem::replace(&mut self.givens, site.givens.clone());
        let owner = std::mem::replace(&mut self.cur_fn, site.owner);
        let within = (self.in_spec, self.in_proof, self.in_erased);
        (self.in_spec, self.in_proof, self.in_erased) = site.within;
        let cx = &site.cx;
        let l = cx.lvl();
        let n = site.parts.items.len() + site.parts.rest.is_some() as usize;
        // The parts, after `cx`'s locals.
        let var = |k: usize| Tm::Var(n - 1 - k);
        let vars = SeqParts { items: site.parts.items.iter().enumerate().map(|(k, (_, s))| (var(k), *s)).collect(), rest: site.parts.rest.as_ref().map(|_| var(n - 1)) };
        let tm = match self.seq_view(cx, &site.ty, site.span) {
            Some(view) => {
                if view.kind == SeqKind::Class(None) {
                    let args = site.parts.items.iter().map(|(t, span)| JoinArg { span: *span, dom: view.elem.clone(), own: site.elem.clone(), tm: t.clone(), metas: Vec::new() }).collect();
                    self.join_args(cx, &[], args, &[]);
                }
                match view.kind {
                    SeqKind::Class(_) => match self.builder(cx, &view.ty, site.span) {
                        Some(b) => b.shifted(n).chain(vars),
                        None => Tm::Error,
                    },
                    _ => self.list_of(l + n, &view.elem, vars),
                }
            }
            None => {
                let elem = site.elem.clone();
                let list = self.ty_val(self.g.well_known.list, vec![elem]);
                let d = self.not_built(cx, &site.ty, &list, site.span);
                self.err(d);
                Tm::Error
            }
        };
        let head = self.eval(cx, &site.head);
        let f = (l..l + n).fold(head, |f, k| app(&self.g, f, Val::var(k), Icit::Expl));
        let env = cx.env().iter().cloned().chain((l..l + n).map(Val::var)).collect::<crate::core::Env>();
        let v = eval(&self.g, &env, &tm);
        let solved = unify(&self.g, l + n, &f, &v);
        debug_assert!(solved.is_ok(), "a sequence's function is its unknown's solution");
        self.givens = givens;
        self.cur_fn = owner;
        (self.in_spec, self.in_proof, self.in_erased) = within;
    }

    /// The sequences nothing decided are `List`s (§9.8). Whether there were
    /// any.
    pub fn default_sequences(&mut self) -> bool {
        let mut any = false;
        for (lvl, kind) in std::mem::take(&mut self.seq_kinds) {
            any |= self.kind_is_list(lvl, &kind);
        }
        // All of them, whatever was noted when each was decided: one left
        // out would be a hole in the program compiled.
        self.g.seq_decided.set(true);
        self.decide_sequences();
        assert!(self.seq_sites.iter().all(|s| s.done), "every sequence is built once the undecided ones are lists");
        any
    }

    fn kind_is_list(&mut self, lvl: usize, kind: &Val) -> bool {
        let Some(list) = self.g.well_known.list else { return false };
        if !matches!(force_meta(&self.g, kind.clone()), Val::Neutral(Head::Meta(_), _)) {
            return false;
        }
        let f = Tm::Lam(Rc::from("y"), Mult::Many, Icit::Expl, Rc::new(Tm::TyConApp(list, vec![Tm::Var(0)])));
        let f = eval(&self.g, &crate::core::Env::new(), &f);
        self.g.seq_decided.set(true);
        crate::core::set_kind(&self.g, lvl, kind, &f).is_ok()
    }

    /// `ty`, forced, where what it is must be known now: a sequence not
    /// decided yet is a `List`.
    pub fn settled(&mut self, lvl: usize, ty: &Val) -> Val {
        let v = self.force(ty);
        let Some((kind, _)) = undecided(&self.g, &v) else { return v };
        self.kind_is_list(lvl, &kind);
        self.decide_sequences();
        self.force(&v)
    }

    /// `ty`, a class's type read from a dictionary not found yet
    /// (`Seq.Elem s`), where what it is must be known now: the dictionary
    /// is for sequences not decided yet, which are `List`s.
    pub(super) fn settle_dict(&mut self, ty: &Val) {
        let Val::Neutral(Head::Meta(m), sp) = self.force(ty) else { return };
        if !sp.iter().any(|e| matches!(e, Elim::Field(..))) {
            return;
        }
        let asked: Vec<(usize, Val)> = self
            .inst_reqs
            .iter()
            .filter(|r| matches!(force_meta(&self.g, r.meta.clone()), Val::Neutral(Head::Meta(x), _) if x == m))
            .flat_map(|r| r.tys.iter().map(|t| (r.lvl, t.clone())))
            .filter(|(_, t)| undecided(&self.g, &self.force(t)).is_some())
            .collect();
        if asked.is_empty() {
            return;
        }
        for (l, t) in asked {
            self.settled(l, &t);
        }
        self.solve_instances(false);
        self.retry_waiting(false);
    }

    /// `[]`, `x :: xs` or `[x, y]`, a `found` if nothing else is expected,
    /// where a type with no instance of `Build` is.
    fn not_built(&mut self, cx: &Cx, expected: &Val, found: &Val, span: Span) -> Diagnostic {
        let (e, a) = (self.show_written(cx, expected), self.show_written(cx, found));
        let d = Diagnostic::error("E0201", text!("type mismatch: expected `{e}`, found `{a}`"), span).with_label(text!("this expression has type `{a}`"));
        match self.build_help(cx, expected) {
            Some(h) => d.with_help(h),
            None => d,
        }
    }

    /// How to make a value of `ty`, a type `[]` and `::` don't build: its
    /// module's `from`, or the clause that lets them.
    pub(super) fn build_help(&self, cx: &Cx, ty: &Val) -> Option<Text> {
        let shown = self.show_written(cx, ty);
        match self.force(ty) {
            Val::TyCon(t, _) => {
                let module = self.g.tys[t.0 as usize].module.to_string();
                let info = self.modules.get(&module).filter(|m| m.exported_values.contains("from"))?;
                let Sym::Def(from) = *info.values.get("from")? else { return None };
                let mut result = &self.g.defs[from.0 as usize].ty;
                while let Tm::Pi(_, _, _, _, r, _) = result {
                    result = r;
                }
                if !matches!(result.head(), Tm::TyConApp(r, _) | Tm::TyCon(r) if *r == t) {
                    return None;
                }
                let from = self.named_def(from);
                Some(text!("`[…]` and `::` don't build a `{shown}`: make one from its elements with `{from} […]`"))
            }
            Val::Neutral(Head::Var(_), _) => {
                self.operator_method(cx, "Seq", "uncons", ty)?;
                let class = self.prelude_named("Build");
                Some(text!("`[…]` and `::` build a `{shown}` where `{class} {shown}` is known: add that clause to the signature"))
            }
            _ => None,
        }
    }
}

impl Builder {
    /// `x1 :: … :: xn :: rest`.
    fn chain(self, parts: SeqParts) -> Tm {
        let cons = Rc::new(self.cons);
        let app = |f: Rc<Tm>, a: Tm, m: Mult, at: Span| Tm::App(f, Rc::new(a), Icit::Expl, m, crate::core::Pos::new(at));
        parts.items.into_iter().rev().fold(parts.rest.unwrap_or(self.nil), |t, (x, at)| {
            let first = app(cons.clone(), x, self.mults.0, at);
            app(Rc::new(first), t, self.mults.1, at)
        })
    }

    /// Under `n` more locals.
    fn shifted(self, n: usize) -> Builder {
        Builder { nil: crate::core::shift(&self.nil, n, 0), cons: crate::core::shift(&self.cons, n, 0), mults: self.mults }
    }
}
