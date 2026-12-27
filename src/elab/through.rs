//! Recursion through instances (§9.8 *Termination*): a class's function at
//! a known instance of the module is that instance's own, so a use of it is
//! a use of the instance's, in a signature as anywhere (§5.3).

use super::*;
use crate::core::Pos;

/// What a class's function or lemma applied to a dictionary is
/// (`Elab::own_member_call`).
pub(super) enum OwnCall {
    /// No instance of this module's.
    Other,
    /// Its dictionary, or the instance's signature, isn't known yet.
    Waits,
    /// The instance's own member, applied; `None` where its arguments can't
    /// be told.
    Own(DefId, Option<Tm>),
}

/// What a declaration's checking needs known (`order::Node`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Need {
    /// Its signature, or a type's fields and conditions.
    Head(Sym),
    /// A function's body: where its value is computed, in a type or in a
    /// constant's value.
    Body(DefId),
}

/// A declaration another mentions, and where, if only through an instance
/// of the module: the order declarations are checked in (`order::plan`),
/// which goes by names, doesn't see it.
struct Mention {
    to: Sym,
    dict: Through,
}

/// The instance's dictionary something is mentioned through, and where it
/// is used.
type Through = Option<(DefId, Option<Span>)>;

impl Elab {
    /// Whether the module declares instances.
    pub(super) fn has_instances(&self) -> bool {
        !self.pending_insts.is_empty()
    }

    /// Whether `d` is a class's function or lemma.
    pub(super) fn is_class_member(&self, d: DefId) -> bool {
        self.class_methods.contains(&d) || self.class_lemmas.contains(&d)
    }

    /// Whether `d` builds the dictionary of an instance of this module.
    pub(super) fn is_own_dict(&self, d: DefId) -> bool {
        self.dict_defs.contains(&d) && *self.g.defs[d.0 as usize].module == *self.cur
    }

    /// Instance `dict`'s own function or lemma for the class's `member`, or
    /// that of an instance whose dictionary it holds.
    pub(super) fn own_member(&self, dict: DefId, member: DefId) -> Option<DefId> {
        let short = |d: DefId| self.g.defs[d.0 as usize].name.rsplit('.').next().map(str::to_string);
        let (name, lemma) = (short(member), self.is_lemma(member));
        self.dicts_held(dict).into_iter().find_map(|dict| {
            self.inst_member_of.iter().find(|(m, i)| **i == dict && self.is_lemma(**m) == lemma && short(**m) == name).map(|(m, _)| *m)
        })
    }

    /// `dict` and the dictionaries it holds.
    fn dicts_held(&self, dict: DefId) -> Vec<DefId> {
        let mut dicts = vec![dict];
        let mut k = 0;
        while k < dicts.len() {
            let mut used = Vec::new();
            if let Some(b) = &self.g.defs[dicts[k].0 as usize].body {
                crate::core::defs_in(b, &mut used);
            }
            for u in used {
                if self.dict_defs.contains(&u) && !dicts.contains(&u) {
                    dicts.push(u);
                }
            }
            k += 1;
        }
        dicts
    }

    /// Which binder of a class's function or lemma `d` is its class's
    /// dictionary.
    fn member_dict(&self, d: DefId) -> Option<usize> {
        if let Some(l) = self.class_methods.contains(&d).then(|| self.method_layout(d)).flatten() {
            return Some(l.dict);
        }
        let info = &self.g.defs[d.0 as usize];
        let short = info.name.rsplit('.').next().unwrap_or("");
        let of_class = |t: &TyId| self.class_defs.get(t).is_some_and(|c| c.module == *info.module && c.members.iter().any(|m| m.name().name == short));
        let mut t = &info.ty;
        let mut i = 0;
        while let Tm::Pi(_, _, _, dom, b, _) = t {
            let head = match &**dom {
                Tm::TyConApp(c, _) => Some(*c),
                x => match x.head() {
                    Tm::TyCon(c) => Some(*c),
                    _ => None,
                },
            };
            if head.as_ref().is_some_and(of_class) {
                return Some(i);
            }
            t = b;
            i += 1;
        }
        None
    }

    /// What `app`, over the locals of `cx`, is: its unknowns put in.
    pub(super) fn own_member_call(&mut self, cx: &Cx, app: &Tm) -> OwnCall {
        let (Tm::Def(m), args) = app.spine() else { return OwnCall::Other };
        if !self.is_class_member(*m) {
            return OwnCall::Other;
        }
        let Some(k) = self.member_dict(*m) else { return OwnCall::Other };
        let Some(dict) = args.get(k) else { return OwnCall::Other };
        let mut dict = (***dict).clone();
        self.held_known(&mut dict);
        let d = match dict.head() {
            Tm::Def(d) if self.is_own_dict(*d) => *d,
            // An instance's whose own body isn't checked yet.
            Tm::Field(x, ..) if !self.dicts_given_by(x).is_empty() => return OwnCall::Waits,
            Tm::Meta(_) => return OwnCall::Waits,
            _ => return OwnCall::Other,
        };
        let Some(own) = self.own_member(d, *m) else { return OwnCall::Other };
        if !self.specs.contains_key(&own) {
            return OwnCall::Waits;
        }
        let app = &with_arg(app, k, dict);
        let direct = crate::native::ir::known_instance(&self.g, app).filter(|t| matches!(t.head(), Tm::Def(f) if *f == own));
        OwnCall::Own(own, direct.or_else(|| self.own_applied(cx, own, *m, k, app)))
    }

    /// `own`, an instance's member, applied as `app` applies the class's
    /// `member`, whose dictionary is its argument `k`: the explicit
    /// arguments are `app`'s, the types are told by them, and the
    /// dictionaries are the instance's context's or `app`'s own.
    fn own_applied(&mut self, cx: &Cx, own: DefId, member: DefId, k: usize, app: &Tm) -> Option<Tm> {
        let ty_of = |e: &Self, d: DefId| eval(&e.g, &crate::core::Env::new(), &e.g.defs[d.0 as usize].ty);
        // `f` applied to `args`: each parameter's type, and which it is.
        let along = |e: &Self, f: DefId, args: &[Val]| {
            let mut ty = ty_of(e, f);
            let mut out = Vec::new();
            for a in args {
                let Val::Pi(_, _, i, dom, c, _) = e.force(&ty) else { break };
                out.push(((*dom).clone(), i, a.clone()));
                ty = apply_closure(&e.g, &c, a.clone());
            }
            out
        };
        let args: Vec<Val> = app.spine().1.iter().map(|a| self.eval(cx, a)).collect();
        let (Tm::Def(d), given) = app.spine().1.get(k)?.spine() else { return None };
        let given: Vec<Val> = given.iter().map(|a| self.eval(cx, a)).collect();
        let theirs = along(self, member, &args);
        let is_dict = |e: &Self, t: &Val| matches!(e.force(t), Val::TyCon(c, _) if e.class_defs.contains_key(&c));
        let mut dicts: Vec<(Val, Val)> = along(self, *d, &given).into_iter().filter(|(t, ..)| is_dict(self, t)).map(|(t, _, a)| (t, a)).collect();
        dicts.extend(theirs.iter().enumerate().filter(|(i, (t, ..))| *i != k && is_dict(self, t)).map(|(_, (t, _, a))| (t.clone(), a.clone())));
        let mut explicit = theirs.into_iter().filter(|(_, i, _)| *i == Icit::Expl);
        let lvl = cx.lvl();
        let mut ty = ty_of(self, own);
        let mut out: Vec<(Val, Icit, Mult)> = Vec::new();
        let mut asked: Vec<(usize, Val)> = Vec::new();
        while let Val::Pi(_, m, i, dom, c, _) = self.force(&ty) {
            let a = if i == Icit::Expl {
                let Some((t, _, a)) = explicit.next() else { break };
                unify(&self.g, lvl, &dom, &t).ok()?;
                a
            } else {
                let a = self.fresh_meta_val(cx);
                if is_dict(self, &dom) {
                    asked.push((out.len(), (*dom).clone()));
                }
                a
            };
            out.push((a.clone(), i, m));
            ty = apply_closure(&self.g, &c, a);
        }
        let text = |e: &Self, v: &Val| format!("{:?}", crate::core::zonk_metas(&e.g, lvl, &quote(&e.g, lvl, &e.force(v))));
        for (at, t) in asked {
            let want = text(self, &t);
            let (_, a) = dicts.iter().find(|(t, _)| text(self, t) == want)?;
            out[at].0 = a.clone();
        }
        let mut t = Tm::Def(own);
        for (a, i, m) in out {
            t = Tm::App(Rc::new(t), Rc::new(quote(&self.g, lvl, &a)), i, m, Pos::NONE);
        }
        let t = crate::core::zonk_metas(&self.g, lvl, &t);
        (!unsolved(&t)).then_some(t)
    }

    /// `t`, a dictionary, where it is one an instance's holds (its class's
    /// parameter's clause, or a class's type's): that one.
    fn held_known(&self, t: &mut Tm) {
        while let Tm::App(f, ..) = &*t {
            let Tm::Field(x, con, i, _) = &**f else { return };
            let mut x = (**x).clone();
            self.held_known(&mut x);
            // Made when asked for: `\_ -> d`.
            let Some(Tm::Lam(_, _, _, b)) = crate::native::ir::known_dict_field(&self.g, &x, *con, *i) else { return };
            *t = crate::core::rename_free(&b, 0, &|i| i.saturating_sub(1));
        }
    }

    /// The dictionaries of this module's instances that `app` gives what it
    /// applies, or builds those it gives from, each with what it is given
    /// to (`CallRec::used`). Not the one a class's member is called at, nor
    /// one a class's type is read from.
    pub(super) fn dicts_given(&self, app: &Tm) -> Vec<(DefId, Vec<DefId>)> {
        let (h, args) = app.spine();
        let mut out = Vec::new();
        if let Tm::Def(d) = h {
            if !self.dict_defs.contains(d) && self.g.assoc_def(*d).is_none() {
                let own = self.is_class_member(*d).then(|| self.member_dict(*d)).flatten();
                for (i, a) in args.iter().enumerate() {
                    let start = out.len();
                    self.dicts_in(a, &[*d], &mut out);
                    if own == Some(i) {
                        let mut k = 0;
                        out.retain(|(_, by)| {
                            k += 1;
                            k <= start || by.len() > 1
                        });
                    }
                }
            }
        }
        out
    }

    /// The module's dictionaries in `t`, a dictionary given to `by`.
    fn dicts_in(&self, t: &Tm, by: &[DefId], out: &mut Vec<(DefId, Vec<DefId>)>) {
        let mut t = t.clone();
        self.held_known(&mut t);
        let (h, args) = t.spine();
        match h {
            Tm::Def(d) if self.dict_defs.contains(d) => {
                if self.is_own_dict(*d) {
                    out.push((*d, by.to_vec()));
                }
                let by: Vec<DefId> = by.iter().copied().chain([*d]).collect();
                args.iter().for_each(|a| self.dicts_in(a, &by, out));
            }
            Tm::Field(x, ..) => self.dicts_in(x, by, out),
            _ => {}
        }
    }

    fn dicts_given_by(&self, x: &Tm) -> Vec<(DefId, Vec<DefId>)> {
        let mut out = Vec::new();
        self.dicts_in(x, &[], &mut out);
        out
    }

    /// The functions of instance `dict`'s, and of the dictionaries it
    /// holds, that `by` may use of it: those whose class's function one of
    /// `by` mentions, itself or through what it uses in turn. Of
    /// dictionaries it holds alone, where `held`.
    pub(super) fn functions_used(&self, dict: DefId, by: &[DefId], held: bool, refs: &Refs) -> Vec<DefId> {
        let mut dicts = self.dicts_held(dict).split_off(held as usize);
        dicts.retain(|d| self.is_own_dict(*d));
        let mut out = self.members_used(&dicts, by, refs);
        out.retain(|d| !self.is_lemma(*d));
        out
    }

    /// The functions and lemmas of `dicts` that `by` may use of them.
    fn members_used(&self, dicts: &[DefId], by: &[DefId], refs: &Refs) -> Vec<DefId> {
        let theirs: Vec<DefId> = dicts.iter().flat_map(|d| refs.members.get(d)).flatten().copied().collect();
        if theirs.is_empty() {
            return theirs;
        }
        let named = |d: DefId| (self.g.defs[d.0 as usize].name.rsplit('.').next().unwrap_or("").to_string(), self.is_lemma(d));
        let members: HashSet<(String, bool)> = self.members_reached(by, refs).into_iter().map(named).collect();
        let mut out: Vec<DefId> = theirs.into_iter().filter(|m| members.contains(&named(*m))).collect();
        out.sort_by_key(|d| d.0);
        out.dedup();
        out
    }

    /// What may use a dictionary given to `path` (`CallRec::used`): the
    /// definition it is given to, or, of an instance whose dictionary is
    /// built from it, the functions and lemmas used in turn.
    pub(super) fn users(&self, path: &[DefId], refs: &Refs) -> Vec<DefId> {
        let Some((first, within)) = path.split_first() else { return Vec::new() };
        within.iter().fold(vec![*first], |by, d| self.members_used(&self.dicts_held(*d), &by, refs))
    }

    /// The classes' functions and lemmas `from` mention, themselves or
    /// through what they use in turn.
    fn members_reached(&self, from: &[DefId], refs: &Refs) -> Vec<DefId> {
        let mut seen: HashSet<Sym> = from.iter().map(|d| Sym::Def(*d)).collect();
        let mut todo: Vec<Sym> = seen.iter().copied().collect();
        let mut out = Vec::new();
        while let Some(s) = todo.pop() {
            let mut next: Vec<Sym> = Vec::new();
            match s {
                Sym::Def(d) if self.is_class_member(d) => {
                    out.push(d);
                    continue;
                }
                Sym::Def(d) if self.dict_defs.contains(&d) => next.extend(refs.members.get(&d).into_iter().flatten().map(|m| Sym::Def(*m))),
                Sym::Def(d) => {
                    next.extend(self.def_refs.get(&d).into_iter().chain(refs.calls.get(&d)).flatten().map(|(x, _)| Sym::Def(*x)));
                    self.head_terms(s, |_, t| syms_in(&self.g, t, &mut next));
                }
                _ => self.head_terms(s, |_, t| syms_in(&self.g, t, &mut next)),
            }
            todo.extend(next.into_iter().filter(|x| seen.insert(*x)));
        }
        out
    }

    /// What `members_reached` follows: `calls`, the module's references
    /// not yet among `def_refs`.
    pub(super) fn refs<'a>(&self, calls: impl Iterator<Item = &'a CallRec>) -> Refs {
        let mut refs = Refs::default();
        for c in calls {
            refs.calls.entry(c.caller).or_default().push((c.callee, c.span));
        }
        for (m, d) in &self.inst_member_of {
            refs.members.entry(*d).or_default().push(*m);
        }
        refs
    }

    /// The terms `s` is declared with: a signature or statement, an alias's
    /// or a type's conditions and fields, a constant's value.
    fn head_terms(&self, s: Sym, mut f: impl FnMut(&Self, &Tm)) {
        match s {
            Sym::Def(d) => {
                let info = &self.g.defs[d.0 as usize];
                f(self, &info.ty);
                self.alias_preds.get(&d).into_iter().flatten().for_each(|p| f(self, &p.tm));
                if let Some(s) = self.specs.get(&d) {
                    s.preds.iter().chain(&s.ensures).for_each(|p| f(self, &p.tm));
                    s.lets.iter().chain(s.measure.iter().flat_map(|m| &m.0)).for_each(|t| f(self, t));
                } else if !self.is_class_member(d) && !self.dict_defs.contains(&d) {
                    info.body.iter().for_each(|b| f(self, b));
                }
            }
            Sym::Ty(t) => {
                let info = &self.g.tys[t.0 as usize];
                self.ty_conds.get(&t).into_iter().flatten().for_each(|p| f(self, &p.tm));
                for c in &info.ctors {
                    self.con_invs.get(c).into_iter().flatten().for_each(|p| f(self, &p.tm));
                    self.g.cons[c.0 as usize].fields.iter().for_each(|x| f(self, &x.3));
                }
            }
            _ => {}
        }
    }

    /// The declarations of this module `t` mentions.
    fn mentions(&self, t: &Tm, refs: &Refs, out: &mut Vec<Mention>) {
        self.mentions_in(&zonked(&self.g, t), refs, out);
    }

    fn mentions_in(&self, t: &Tm, refs: &Refs, out: &mut Vec<Mention>) {
        let mut plain = |to: Sym| out.push(Mention { to, dict: None });
        match t {
            Tm::App(..) | Tm::Def(_) => {
                let (h, args) = t.spine();
                let at = app_span(t);
                match h {
                    Tm::Def(d) if self.dict_defs.contains(d) => return,
                    Tm::Def(d) => {
                        let own = self.is_class_member(*d).then(|| self.member_dict(*d)).flatten().and_then(|k| {
                            let mut x = (***args.get(k)?).clone();
                            self.held_known(&mut x);
                            match x.head() {
                                Tm::Def(x) if self.is_own_dict(*x) => Some((*x, self.own_member(*x, *d)?)),
                                _ => None,
                            }
                        });
                        match own {
                            Some((x, m)) => out.push(Mention { to: Sym::Def(m), dict: Some((x, at)) }),
                            None if *self.g.defs[d.0 as usize].module == *self.cur => plain(Sym::Def(*d)),
                            None => {}
                        }
                        for (x, by) in self.dicts_given(t) {
                            for m in self.functions_used(x, &self.users(&by, refs), false, refs) {
                                out.push(Mention { to: Sym::Def(m), dict: Some((x, at)) });
                            }
                        }
                    }
                    Tm::TyCon(c) => plain(Sym::Ty(*c)),
                    Tm::Con(c) => plain(Sym::Ty(self.g.cons[c.0 as usize].ty)),
                    _ => self.mentions_in(h, refs, out),
                }
                for a in args {
                    self.mentions_in(a, refs, out);
                }
            }
            _ => {
                match t {
                    Tm::TyCon(c) | Tm::TyConApp(c, _) => plain(Sym::Ty(*c)),
                    Tm::Con(c) | Tm::ConApp(c, _) => plain(Sym::Ty(self.g.cons[c.0 as usize].ty)),
                    _ => {}
                }
                t.any_sub(|x, _| {
                    self.mentions_in(x, refs, out);
                    false
                });
            }
        }
    }

    /// What the module's declarations need known of each other
    /// (`order::plan`), instances' dictionaries seen through: every
    /// declaration's needs, in the module's order.
    fn needs(&self, refs: &Refs) -> Vec<(Need, Vec<(Need, Through)>)> {
        let mut nodes = Vec::new();
        for s in self.decl_spans.get(&self.cur).into_iter().flatten().filter_map(|(_, s)| *s) {
            match s {
                Sym::Def(d) if !self.dict_defs.contains(&d) => {
                    nodes.push(Need::Head(s));
                    if self.fn_meta.get(&d).is_some_and(|m| m.is_fn) {
                        nodes.push(Need::Body(d));
                    }
                }
                Sym::Ty(_) => nodes.push(Need::Head(s)),
                _ => {}
            }
        }
        let mut out = Vec::new();
        for n in nodes {
            let mut found = Vec::new();
            // Whether it computes with the functions it mentions.
            let mut computed = false;
            match n {
                Need::Head(s) => {
                    self.head_terms(s, |e, t| e.mentions(t, refs, &mut found));
                    // A constant's value.
                    computed = matches!(s, Sym::Def(d) if !self.specs.contains_key(&d) && !crate::core::is_type_former(&self.g.defs[d.0 as usize].ty));
                }
                Need::Body(d) => {
                    if let Some(b) = &self.g.defs[d.0 as usize].body {
                        self.mentions(b, refs, &mut found);
                    }
                }
            }
            let mut to = Vec::new();
            for m in found {
                to.push((Need::Head(m.to), m.dict));
                if let Sym::Def(d) = m.to {
                    if computed || crate::core::is_type_former(&self.g.defs[d.0 as usize].ty) {
                        to.push((Need::Body(d), m.dict));
                    }
                }
            }
            out.push((n, to));
        }
        out
    }

    /// The functions the signature of each function of the module's
    /// instances uses, at any depth: the prover assumes their
    /// postconditions wherever it assumes that one's (§5.3), so what uses it
    /// through a dictionary calls them too.
    pub(super) fn member_brings(&self, refs: &Refs) -> HashMap<DefId, Vec<DefId>> {
        if !self.has_instances() {
            return HashMap::new();
        }
        let needs: HashMap<Need, Vec<Need>> = self.needs(refs).into_iter().map(|(n, to)| (n, to.into_iter().map(|t| t.0).collect())).collect();
        let mut out = HashMap::new();
        for m in self.inst_member_of.iter().filter(|(m, d)| self.is_own_dict(**d) && !self.is_lemma(**m)).map(|(m, _)| *m) {
            let mut seen = vec![Need::Head(Sym::Def(m))];
            let mut k = 0;
            while k < seen.len() {
                for n in needs.get(&seen[k]).into_iter().flatten() {
                    if matches!(n, Need::Head(_)) && !seen.contains(n) {
                        seen.push(*n);
                    }
                }
                k += 1;
            }
            let is_fn = |x: &DefId| *x != m && self.fn_meta.get(x).is_some_and(|m| m.is_fn) && !self.is_class_member(*x);
            let mut fns: Vec<DefId> = seen.iter().filter_map(|n| if let Need::Head(Sym::Def(x)) = n { Some(*x) } else { None }).filter(is_fn).collect();
            fns.sort_by_key(|x| x.0);
            out.insert(m, fns);
        }
        out
    }

    /// A type, signature or constant that needs itself through an instance
    /// of the module (E0225), as one that does by name (`order::plan`).
    /// Those on such a cycle.
    pub(super) fn check_needs(&mut self) -> HashSet<DefId> {
        let mut told = HashSet::new();
        if !self.has_instances() {
            return told;
        }
        let needs = self.needs(&self.refs(self.calls.iter()));
        let index: HashMap<Need, usize> = needs.iter().enumerate().map(|(i, (n, _))| (*n, i)).collect();
        let edges: Vec<Vec<(usize, Through)>> = needs.iter().map(|(_, to)| to.iter().filter_map(|(n, d)| Some((*index.get(n)?, *d))).collect()).collect();
        let plain: Vec<Vec<usize>> = edges.iter().map(|e| e.iter().map(|x| x.0).collect()).collect();
        let mut errors = Vec::new();
        for mut scc in super::order::sccs(&plain) {
            scc.sort_unstable();
            // The first use of an instance on a cycle, and the shortest
            // way back from what it needs.
            let found = scc.iter().find_map(|&a| {
                let (b, (dict, at)) = edges[a].iter().find_map(|(b, d)| Some((*b, (*d)?)).filter(|(b, _)| scc.contains(b)))?;
                Some((a, b, dict, at))
            });
            let Some((a, b, dict, at)) = found else { continue };
            told.extend(scc.iter().filter_map(|&i| match needs[i].0 {
                Need::Head(Sym::Def(d)) | Need::Body(d) => Some(d),
                _ => None,
            }));
            let mut from: HashMap<usize, usize> = HashMap::from([(b, b)]);
            let mut queue = std::collections::VecDeque::from([b]);
            while let Some(x) = queue.pop_front() {
                if x == a {
                    break;
                }
                for &y in plain[x].iter().filter(|y| scc.contains(y)) {
                    if let std::collections::hash_map::Entry::Vacant(e) = from.entry(y) {
                        e.insert(x);
                        queue.push_back(y);
                    }
                }
            }
            let mut back = vec![a];
            let mut x = a;
            while x != b {
                x = from[&x];
                back.push(x);
            }
            // `a`, then from `b` back to `a`.
            back.reverse();
            let sym = |i: usize| match needs[i].0 {
                Need::Head(s) => s,
                Need::Body(d) => Sym::Def(d),
            };
            let mut chain = vec![sym(a)];
            for i in back {
                if *chain.last().unwrap() != sym(i) {
                    chain.push(sym(i));
                }
            }
            errors.push((chain, dict, at));
        }
        for (chain, dict, at) in errors {
            let mut d = self.depends_on_itself(&chain);
            if let Some(at) = at {
                d = d.with_secondary(at, text!("uses `instance {}` here", self.named_def(dict)));
            }
            self.err(d);
        }
        told
    }

    /// E0225: `chain`'s first, which needs itself by the others.
    pub(super) fn depends_on_itself(&self, chain: &[Sym]) -> Diagnostic {
        let name = self.named_sym(chain[0]);
        let msg = if chain.len() <= 2 {
            text!("`{name}` depends on itself")
        } else {
            text!("`{name}` depends on itself: {}", chain.iter().map(|s| text!("`{}`", self.named_sym(*s))).collect::<Vec<_>>().joined(" → "))
        };
        Diagnostic::error("E0225", msg, self.needing_span(chain[0])).with_help(text!(
            "a type, signature or constant can't need its own value; break the chain (recursion between function bodies is fine)"
        ))
    }

    /// Where `s`, of this module, is named; an instance's header for a
    /// default it takes.
    fn needing_span(&self, s: Sym) -> Span {
        if let Sym::Def(d) = s {
            if let Some(c) = self.copy_defs.get(&d) {
                return c.header;
            }
            if let Some(m) = self.fn_meta.get(&d) {
                return m.span;
            }
        }
        let target = match s {
            Sym::Def(d) => index::Target::Def(d),
            Sym::Ty(t) => index::Target::Ty(t),
            _ => return Span::default(),
        };
        self.decl_at.get(&target).map(|(_, at)| *at).unwrap_or_default()
    }
}

/// What declarations refer to, for `Elab::functions_used`.
#[derive(Default)]
pub(super) struct Refs {
    /// The module's references not yet among `Elab::def_refs`.
    pub(super) calls: HashMap<DefId, Vec<(DefId, Span)>>,
    /// Each instance's functions and lemmas, by its dictionary.
    members: HashMap<DefId, Vec<DefId>>,
}

/// `t`, its solved unknowns put in.
fn zonked(g: &Globals, t: &Tm) -> Tm {
    let mut fv = BTreeSet::new();
    crate::core::free_vars(t, 0, &mut fv);
    crate::core::zonk_metas(g, fv.last().map_or(0, |i| i + 1), t)
}

/// The definitions and types `t` mentions.
fn syms_in(g: &Globals, t: &Tm, out: &mut Vec<Sym>) {
    fn go(g: &Globals, t: &Tm, out: &mut Vec<Sym>) {
        match t {
            Tm::Def(d) => out.push(Sym::Def(*d)),
            Tm::TyCon(c) | Tm::TyConApp(c, _) => out.push(Sym::Ty(*c)),
            Tm::Con(c) | Tm::ConApp(c, _) => out.push(Sym::Ty(g.cons[c.0 as usize].ty)),
            _ => {}
        }
        t.any_sub(|x, _| {
            go(g, x, out);
            false
        });
    }
    go(g, &zonked(g, t), out);
}

/// `app` with argument `k` replaced by `a`.
fn with_arg(app: &Tm, k: usize, a: Tm) -> Tm {
    fn go(t: &Tm, after: usize, a: Tm) -> Tm {
        match t {
            Tm::App(f, _, i, m, p) if after == 0 => Tm::App(f.clone(), Rc::new(a), *i, *m, *p),
            Tm::App(f, x, i, m, p) => Tm::App(Rc::new(go(f, after - 1, a)), x.clone(), *i, *m, *p),
            _ => t.clone(),
        }
    }
    go(app, app.spine().1.len() - 1 - k, a)
}

/// Where an application is written: where its first implicit argument is
/// put in, the name applied.
fn app_span(t: &Tm) -> Option<Span> {
    let mut at = None;
    let mut t = t;
    while let Tm::App(f, _, i, _, p) = t {
        if *i == Icit::Impl {
            at = p.span().or(at);
        }
        t = f;
    }
    at
}

/// Whether an unknown is left in `t`, its solved ones put in.
pub(super) fn unsolved(t: &Tm) -> bool {
    matches!(t, Tm::Meta(_)) || t.any_sub(|x, _| unsolved(x))
}

/// Whether an implicit argument of `app`'s own, a dictionary perhaps, isn't
/// known yet.
pub(super) fn dictionary_unsolved(app: &Tm) -> bool {
    let mut t = app;
    while let Tm::App(f, a, i, _, _) = t {
        if *i == Icit::Impl && unsolved(a) {
            return true;
        }
        t = f;
    }
    false
}
