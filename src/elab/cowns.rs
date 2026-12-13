//! Distinct cowns (§8.5, §7.1): a `when` naming two or more cowns has the
//! obligation that they differ, and a call tells the prover which cowns
//! it returns are new.
//!
//! A call can return only cowns it made and cowns it can reach: there are
//! no globals, and making a cown needs a `Sched`. So each cown in the value
//! of a call with effects (`effects.rs`), of a type no argument can hold,
//! differs from every cown of that type in scope.

use super::*;

/// A cown in a value, or a list of cowns: the value and the cown's
/// content type.
enum Held {
    Cown(Val, Val),
    List(Val, Val),
}

/// The walk for `can_hold`.
struct CanHold<'a> {
    hit: &'a dyn Fn(&Elab, &Val) -> bool,
    unknown: bool,
    by_head: bool,
    /// Whether an unknown left is a type no value has (`reaches_cown`).
    settled: bool,
}

impl super::reach::Holds for CanHold<'_> {
    fn look(&self, e: &Elab, t: &Val) -> super::reach::Look {
        use super::reach::Look;
        let maybe = if self.unknown { Look::Hit } else { Look::Leaf };
        if (self.hit)(e, t) {
            return Look::Hit;
        }
        match t {
            Val::Pi(..) | Val::Error => maybe,
            // A built-in type: what its type arguments can hold.
            Val::TyCon(id, args) if e.g.tys[id.0 as usize].ctors.is_empty() => Look::Parts(args.to_vec()),
            Val::TyCon(id, args) => Look::Fields(*id, args.to_vec()),
            // An unknown that only a number can solve (a literal's type).
            Val::Neutral(Head::Meta(m), _) if self.settled || e.numeric_meta(*m) => Look::Leaf,
            Val::Neutral(..) => maybe,
            _ => Look::Leaf,
        }
    }

    fn field(&self, e: &Elab, c: ConId, k: usize) -> bool {
        e.g.cons[c.0 as usize].fields[k].1 != Mult::Zero
    }

    fn by_head(&self) -> bool {
        self.by_head
    }
}

/// A cown a `when` names: its binder, the cown as written, whether it is a
/// parameter of the function, its value and its content type.
pub(super) struct HeldCown {
    name: String,
    text: String,
    span: Span,
    param: bool,
    val: Val,
    ty: Val,
}

/// A `when` naming two or more cowns, whose obligations wait until the
/// types are known: where it is, and its cowns.
pub struct PendingDistinct {
    cx: Cx,
    owner: Option<DefId>,
    span: Span,
    held: Vec<HeldCown>,
}

/// A fact about a new cown and one in scope (or a list of them) whose
/// content types weren't known where the call is: the unknown `fact`
/// stands for it, and becomes it once the module's types are known, if
/// it holds then, or `True`. `lvl`: the context's length; `stated`: the
/// fact; `new`, `held`: the two content types; `given`: the types of the
/// values given to the call.
pub struct PendingNew {
    fact: MetaId,
    lvl: usize,
    stated: Val,
    new: Val,
    held: Val,
    given: Vec<Val>,
}

impl Elab {
    /// Whether types `a` and `b` differ for every instantiation of the type
    /// variables and unknowns in them.
    pub(super) fn types_apart(&self, a: &Val, b: &Val) -> bool {
        match (self.force(a), self.force(b)) {
            (Val::TyCon(i, xs), Val::TyCon(j, ys)) => i != j || xs.iter().zip(ys.iter()).any(|(x, y)| self.types_apart(x, y)),
            (Val::UnitTy, Val::UnitTy) => false,
            (Val::Con(c, xs), Val::Con(d, ys)) => c != d || xs.iter().zip(ys.iter()).any(|(x, y)| self.types_apart(x, y)),
            (Val::Lit(x), Val::Lit(y)) => x != y,
            (Val::Pi(..), Val::Pi(..)) => false,
            // A number literal's type, not known yet, is a number's.
            (Val::Neutral(Head::Meta(m), _), t) | (t, Val::Neutral(Head::Meta(m), _)) if self.numeric_meta(m) => match t {
                Val::TyCon(id, _) => Some(id) != self.g.well_known.int,
                Val::UnitTy | Val::Pi(..) => true,
                _ => false,
            },
            (Val::TyCon(..) | Val::UnitTy | Val::Pi(..), Val::TyCon(..) | Val::UnitTy | Val::Pi(..)) => true,
            _ => false,
        }
    }

    /// Whether a value of type `ty` can hold a value of a type `hit`
    /// accepts: as itself, a part, a field, an element or a cown's
    /// contents. What a function, a type variable or an unknown can hold
    /// is `unknown`, and so is what a type holding types without end,
    /// computed from its arguments, can (`reach`). `by_head`: whether
    /// `hit` looks only at a type's head.
    pub(super) fn can_hold(&self, lvl: usize, ty: &Val, hit: &dyn Fn(&Elab, &Val) -> bool, unknown: bool, by_head: bool) -> bool {
        match self.reach(&CanHold { hit, unknown, by_head, settled: false }, lvl, ty).0 {
            super::reach::Found::Nothing => false,
            super::reach::Found::Hit(_) => true,
            super::reach::Found::Unsure(_) | super::reach::Found::Unknown(..) => unknown,
        }
    }

    /// Whether `a` and `b` are one type, so that cowns holding them can be
    /// compared: a number literal's type, not known yet, is `Int`'s or a
    /// refinement of it, as is any type built on `Int`. Types with unknowns
    /// left in them are one type only if they are the same, unknown for
    /// unknown: none is solved here.
    fn one_cown_type(&self, lvl: usize, a: &Val, b: &Val) -> bool {
        let number = |v: &Val| match self.force(v) {
            Val::Neutral(Head::Meta(m), _) => self.numeric_meta(m),
            Val::TyCon(id, _) => Some(id) == self.g.well_known.int,
            _ => false,
        };
        if number(a) && number(b) {
            return true;
        }
        let (qa, qb) = (quote(&self.g, lvl, a), quote(&self.g, lvl, b));
        if has_meta(&qa) || has_meta(&qb) {
            let z = |q: &Tm| crate::core::zonk_metas(&self.g, lvl, q);
            return tm_eq(&z(&qa), &z(&qb));
        }
        unify(&self.g, lvl, a, b).is_ok()
    }

    /// Whether the unknown `m` is the type of a number (#528).
    fn numeric_meta(&self, m: MetaId) -> bool {
        self.deferred.iter().any(|d| d.kind == OpClass::Numeric && matches!(self.force(&d.ty), Val::Neutral(Head::Meta(m2), _) if m2 == m))
    }

    fn is_cown(&self, t: &Val) -> Option<Val> {
        match t {
            Val::TyCon(id, args) if Some(*id) == self.g.well_known.cown => args.first().cloned(),
            _ => None,
        }
    }

    /// Whether a value of type `ty` can reach a cown holding a `u`.
    /// `settled`: the module's types are known, so an unknown left in `ty`
    /// is a type nothing in the program fixes, which no value has: it
    /// reaches nothing.
    fn reaches_cown(&self, lvl: usize, ty: &Val, u: &Val, settled: bool) -> bool {
        let hit = |e: &Elab, t: &Val| e.is_cown(t).is_some_and(|w| !e.types_apart(&w, u));
        match self.reach(&CanHold { hit: &hit, unknown: true, by_head: false, settled }, lvl, ty).0 {
            super::reach::Found::Nothing => false,
            super::reach::Found::Hit(_) | super::reach::Found::Unsure(_) | super::reach::Found::Unknown(..) => true,
        }
    }

    /// The cowns, and lists of cowns, in value `v` of type `ty`: itself, the
    /// parts of a tuple, the fields of a record. `lists`: lists of cowns too.
    ///
    /// However deep: a worklist. A record that holds itself through
    /// records and tuples alone has no values, so it is not looked into
    /// again.
    fn held(&self, v: &Val, ty: &Val, lists: bool, out: &mut Vec<Held>) {
        let mut work: Vec<(Val, Val, Rc<Vec<TyId>>)> = vec![(v.clone(), ty.clone(), Rc::new(Vec::new()))];
        while let Some((v, ty, inside)) = work.pop() {
            let t = self.force(&ty);
            if let Some(u) = self.is_cown(&t) {
                out.push(Held::Cown(v, u));
                continue;
            }
            match t {
                Val::TyCon(id, args) if lists && Some(id) == self.g.well_known.list => {
                    if let Some(u) = args.first().and_then(|a| self.is_cown(&self.force(a))) {
                        out.push(Held::List(v, u));
                    }
                }
                // A plain product's fields (§14), however deeply it nests:
                // it holds nothing of its own type, so it isn't one to enter
                // once (a tuple's parts, §9.5).
                Val::TyCon(id, args) if self.g.plain_con(id).is_some() => {
                    let c = self.g.plain_con(id).expect("a plain product");
                    for (i, p) in self.g.plain_params(c).into_iter().enumerate().rev() {
                        let f = crate::core::elim(&self.g, v.clone(), Elim::Field(c, i));
                        work.push((f, args[p].clone(), inside.clone()));
                    }
                }
                Val::TyCon(id, args) => {
                    let ti = &self.g.tys[id.0 as usize];
                    let [c] = ti.ctors[..] else { continue };
                    if !ti.is_record || inside.contains(&id) {
                        continue;
                    }
                    let mut within = (*inside).clone();
                    within.push(id);
                    let within = Rc::new(within);
                    let fields = self.g.cons[c.0 as usize].fields.clone();
                    let mut env = args.to_vec();
                    let mut parts = Vec::new();
                    for (i, f) in fields.iter().enumerate() {
                        let x = crate::core::elim(&self.g, v.clone(), Elim::Field(c, i));
                        if f.1 != Mult::Zero {
                            let fty = eval(&self.g, &crate::core::Env::from(env.clone()), &f.3);
                            parts.push((x.clone(), fty, within.clone()));
                        }
                        env.push(x);
                    }
                    work.extend(parts.into_iter().rev());
                }
                _ => {}
            }
        }
    }

    /// A `when`'s cowns (`cowns`, holding `tys`) differ, each pair whose
    /// types don't differ for every instantiation (§8.5). Decided once the
    /// module's bodies are checked, when the types are known
    /// (`distinct_cown_obligations`).
    pub(super) fn oblige_distinct_cowns(&mut self, cx: &Cx, w: &ast::When, cowns: &[Tm], tys: &[Val]) {
        if cowns.len() < 2 || self.in_spec > 0 {
            return;
        }
        // Both the function's own parameters: the caller can be asked.
        let param = |e: &ast::Expr| match &e.kind {
            ast::ExprKind::Var(n) => cx.lookup(n).is_some_and(|l| cx.locals[l].param.is_some()),
            _ => false,
        };
        let held = w
            .binds
            .iter()
            .zip(cowns.iter().zip(tys))
            .map(|((n, e), (c, t))| HeldCown { name: n.name.clone(), text: self.expr_text(e), span: e.span, param: param(e), val: self.eval(cx, c), ty: t.clone() })
            .collect();
        let end = w.binds.last().map_or(w.span.end, |(_, e)| e.span.end);
        let span = Span { start: w.span.start, end };
        self.pending_distinct.push(PendingDistinct { cx: cx.clone(), owner: self.cur_fn, span, held });
    }

    /// The obligations of the `when`s `oblige_distinct_cowns` put off, and
    /// the facts about new cowns `assume_new_cowns` put off, once the
    /// module's bodies are checked.
    ///
    /// An unknown still in a cown's content type then is one nothing in the
    /// program fixes, so any type will do: a `when`'s two cowns whose types
    /// may be one type are made one type, solving such unknowns, and must
    /// differ, as any two of one type must; two that have the same unknown
    /// are one type already. The facts about new cowns are then decided on
    /// the types as they are.
    pub(super) fn distinct_cown_obligations(&mut self) {
        let pending = std::mem::take(&mut self.pending_distinct);
        for PendingDistinct { cx, held, .. } in &pending {
            for j in 1..held.len() {
                for i in 0..j {
                    let (a, b) = (&held[i].ty, &held[j].ty);
                    let unknown = has_meta(&quote(&self.g, cx.lvl(), a)) || has_meta(&quote(&self.g, cx.lvl(), b));
                    if unknown && !self.types_apart(a, b) {
                        let _ = unify(&self.g, cx.lvl(), a, b);
                    }
                }
            }
        }
        self.decide_new_cowns();
        let saved = self.cur_fn;
        for PendingDistinct { cx, owner, span, held } in pending {
            self.cur_fn = owner;
            let func = owner.map(|d| self.named_def(d));
            let lvl = cx.lvl();
            let shown = |t: &String| if t.contains(' ') { format!("({t})") } else { t.clone() };
            for j in 1..held.len() {
                for i in 0..j {
                    let (a, b) = (&held[i], &held[j]);
                    let (qa, qb) = (quote(&self.g, lvl, &a.ty), quote(&self.g, lvl, &b.ty));
                    if self.types_apart(&a.ty, &b.ty) {
                        continue;
                    }
                    // Types that may be equal but aren't here (`Cown a`,
                    // `Cown Nat`): `!=` can't compare the cowns, so nothing
                    // proves it.
                    let unlike = !self.one_cown_type(lvl, &a.ty, &b.ty);
                    let goal = if unlike { self.false_val() } else { Self::prim_val(Prim::Ne, vec![a.val.clone(), b.val.clone()]) };
                    let same = a.text == b.text;
                    let cown = |q: &Tm| show(&self.g, &cx, &Tm::TyConApp(self.g.well_known.cown.unwrap(), vec![q.clone()]));
                    let kind = ObKind::DistinctCowns {
                        first: a.text.clone(),
                        second: b.text.clone(),
                        held: same.then(|| a.name.clone()),
                        caller: func.clone().filter(|_| a.param && b.param),
                        unlike: unlike.then(|| (cown(&qa), cown(&qb))),
                    };
                    let text = format!("{} != {}", shown(&a.text), shown(&b.text));
                    self.oblige(&cx, if same { b.span } else { span }, kind, text, goal, None);
                }
            }
        }
        self.cur_fn = saved;
    }

    /// The facts `assume_new_cowns` put off, now that the module's types
    /// are known: each the fact it states if no value given to the call can
    /// reach a cown of the new one's type and the two are one type, or else
    /// `True`.
    pub(super) fn decide_new_cowns(&mut self) {
        for PendingNew { fact, lvl, stated, new, held, given } in std::mem::take(&mut self.pending_new) {
            let holds = !given.iter().any(|g| self.reaches_cown(lvl, g, &new, true)) && self.one_cown_type(lvl, &new, &held);
            let v = if holds { stated } else { self.bool_val(true) };
            self.g.metas.borrow_mut()[fact.0 as usize] = crate::core::MetaEntry::Solved(v);
        }
    }

    /// The facts about `v`, of type `ty`, what a `do` block's line binds of
    /// the action a call made given values of types `given` (§8.5): each
    /// cown in it of a type no value given can reach differs from every cown
    /// of its type in the first `scope` locals, those in scope at the line.
    ///
    /// Where a type in question still has an unknown in it, the fact waits
    /// for the module's types to be known (`decide_new_cowns`): an unknown
    /// in an argument's type may turn out to be a cown's, and two content
    /// types may turn out to be one. An unknown for it stands in the facts
    /// in scope until then.
    pub(super) fn assume_new_cowns(&mut self, cx: &mut Cx, v: &Val, ty: &Val, given: &[Val], scope: usize) {
        let lvl = cx.lvl();
        let unknown = |e: &Elab, t: &Val| has_meta(&quote(&e.g, lvl, t));
        let mut mine = Vec::new();
        self.held(v, ty, false, &mut mine);
        let given_unknown = given.iter().any(|g| unknown(self, g));
        let new: Vec<(Val, Val, bool)> = mine
            .into_iter()
            .filter_map(|m| match m {
                Held::Cown(x, u) => {
                    let later = given_unknown || unknown(self, &u);
                    (later || !given.iter().any(|g| self.reaches_cown(lvl, g, &u, false))).then_some((x, u, later))
                }
                Held::List(..) => None,
            })
            .collect();
        if new.is_empty() {
            return;
        }
        let scope_lvl = scope;
        let mut scope = Vec::new();
        for k in 0..scope_lvl {
            if matches!(self.force(&cx.locals[k].ty), Val::Univ(_) | Val::Pi(..)) {
                continue;
            }
            self.held(&cx.env[k].clone(), &cx.ty_of(k), true, &mut scope);
        }
        // A list's `contains`: `Seq (List a)`'s.
        let contains = self.g.defs.iter().position(|d| &*d.module == "std.collection.list" && &*d.name == "Seq (List a).contains").map(|i| DefId(i as u32));
        let mut seen: Vec<Tm> = Vec::new();
        for (x, u, later) in &new {
            for s in &scope {
                let w = match s {
                    Held::Cown(_, w) | Held::List(_, w) => w,
                };
                let later = *later || unknown(self, w);
                if if later { self.types_apart(u, w) } else { !self.one_cown_type(lvl, u, w) } {
                    continue;
                }
                let fact = match s {
                    Held::Cown(k, _) => Self::prim_val(Prim::Ne, vec![x.clone(), k.clone()]),
                    Held::List(ks, w) => {
                        let Some(c) = contains else { continue };
                        let cown = self.ty_val(self.g.well_known.cown, vec![w.clone()]);
                        let f = eval(&self.g, &crate::core::Env::new(), &Tm::Def(c));
                        // `Eq`'s dictionary at it, which holds nothing.
                        let dict = eval(&self.g, &self.g.id_env(lvl), &self.eq_dict(lvl, &cown));
                        let f = crate::core::app(&self.g, f, cown, Icit::Impl);
                        let f = crate::core::app(&self.g, f, dict, Icit::Impl);
                        let f = crate::core::app(&self.g, f, ks.clone(), Icit::Expl);
                        let f = crate::core::app(&self.g, f, x.clone(), Icit::Expl);
                        self.is_bool(f, false)
                    }
                };
                let q = quote(&self.g, lvl, &fact);
                if seen.iter().any(|s| tm_eq(s, &q)) {
                    continue;
                }
                seen.push(q);
                if later {
                    let m = self.g.fresh_meta();
                    self.pending_new.push(PendingNew { fact: m, lvl, stated: fact, new: u.clone(), held: w.clone(), given: given.to_vec() });
                    cx.assume(Val::Neutral(Head::Meta(m), Rc::new(Vec::new())));
                } else {
                    cx.assume(fact);
                }
            }
        }
    }
}

/// Does `t` mention an unknown?
fn has_meta(t: &Tm) -> bool {
    matches!(t, Tm::Meta(_)) || t.any_sub(|s, _| has_meta(s))
}
