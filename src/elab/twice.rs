//! Names given twice where each may be given once (SPEC §5.1 *Names given
//! once*): the fields of a constructor, the parameters of a header, the
//! members of a class or an instance, the variables of a pattern. Each is
//! E0350 at the later one, reported before the module is elaborated.
//!
//! What such a name means isn't known, so the module is elaborated as if
//! nothing were known of it, and no error follows from the duplicate: a
//! field, a parameter or a variable given twice has an error's type; a
//! member given twice is the first one, but a type an instance gives twice
//! is an error's.

use super::*;
use crate::syntax::ast::{self, Block, ClassMember, Constraint, DeclKind, Expr, ExprKind, Ident, InstMember, PatKind, Pattern, Stmt, TemplatePiece};

/// What holds the names, as a message says it: made only for an error.
type Holder<'a> = &'a dyn Fn(&Elab) -> Text;

/// Names given twice, each with where it was last given.
type Twice = Vec<Ident>;

impl Elab {
    /// `m`, with every name given twice reported and nothing known of it.
    pub(super) fn names_once(&mut self, m: &ast::Module) -> ast::Module {
        self.given_twice.clear();
        let mut m = m.clone();
        for d in &mut m.decls {
            self.once_decl(&mut d.kind);
        }
        m
    }

    /// Declarations with a name given twice (§5.1): `id` is `d`'s. Which of
    /// the two a use means isn't known in its code (`twice_in`), nor what
    /// it takes, if they are its parameters or its fields (`takes_twice`).
    pub(super) fn note_twice(&mut self, d: &ast::Decl, id: Option<Sym>) {
        let twice = |n: &Ident| self.given_twice.contains(&n.span);
        if self.given_twice.is_empty() {
            return;
        }
        let mut takes = Vec::new();
        match (&d.kind, id) {
            (DeclKind::Fn { params, result, .. }, Some(id)) if params.iter().chain(result).any(twice) => takes.push(id),
            (DeclKind::Lemma { params, .. } | DeclKind::Alias { params, .. }, Some(id)) if params.iter().any(twice) => takes.push(id),
            (DeclKind::Enum { params, ctors, .. }, Some(Sym::Ty(t))) => {
                let all = params.iter().any(|p| twice(&p.name));
                takes.extend(all.then_some(Sym::Ty(t)));
                let cons = &self.g.tys[t.0 as usize].ctors;
                takes.extend(ctors.iter().zip(cons).filter(|(c, _)| all || c.params.iter().any(twice)).map(|(_, c)| Sym::Con(*c)));
            }
            (DeclKind::Record { params, fields, .. }, Some(Sym::Ty(t))) => {
                let all = params.iter().any(|p| twice(&p.name));
                takes.extend(all.then_some(Sym::Ty(t)));
                if all || fields.iter().any(|f| twice(&f.name)) {
                    takes.extend(self.g.tys[t.0 as usize].ctors.iter().map(|c| Sym::Con(*c)));
                }
            }
            _ => {}
        }
        self.takes_twice.extend(takes);
        if let Some(Sym::Def(f)) = id {
            if self.given_twice.iter().any(|s| d.span.start <= s.start && s.end <= d.span.end) {
                self.twice_in.insert(f);
            }
        }
    }

    /// Report each of `names` given before among them, and return those
    /// names. `_` names nothing.
    fn once<'a>(&mut self, names: impl IntoIterator<Item = &'a Ident>, holder: Holder) -> Twice {
        let mut first: HashMap<&str, Span> = HashMap::new();
        let mut twice = Twice::new();
        for n in names {
            if n.name == "_" || Self::is_cursor(&n.name) {
                continue;
            }
            match first.get(n.name.as_str()) {
                None => {
                    first.insert(&n.name, n.span);
                }
                Some(&at) => {
                    let said = text!("`{}` is defined twice in {}", local_named(&n.name), holder(self));
                    self.report_twice(said, n.span, at);
                    twice.retain(|t| t.name != n.name);
                    twice.push(n.clone());
                }
            }
        }
        twice
    }

    fn report_twice(&mut self, said: Text, at: Span, first: Span) {
        self.given_twice.push(at);
        self.err(Diagnostic::error("E0350", said, at).with_secondary(first, text!("first defined here")));
    }

    // ── declarations ────────────────────────────────────────────────────────

    fn once_decl(&mut self, d: &mut DeclKind) {
        match d {
            DeclKind::Fn { test, name, params, result, constraints, decreasing, body, .. } => {
                let (n, test) = (name.name.clone(), *test);
                // A test's name is in no scope (§17).
                let holder = |e: &Elab| text!("the header of `{}`", if test { verbatim(&n) } else { e.mark_written(&e.cur, &n, false, &[]) });
                self.once_header(params, result.as_ref(), Some(constraints), &holder);
                decreasing.iter_mut().for_each(|e| self.once_expr(e));
                self.once_block(body);
            }
            DeclKind::Lemma { name, params, constraints, decreasing, lets, ensures, proof } => {
                let n = name.name.clone();
                self.once_header(params, None, Some(constraints), &|e| text!("the header of `{}`", e.mark_written(&e.cur, &n, false, &[])));
                decreasing.iter_mut().for_each(|e| self.once_expr(e));
                lets.iter_mut().for_each(|(_, e)| self.once_expr(e));
                self.once_expr(ensures);
                proof.iter_mut().for_each(|b| self.once_block(b));
            }
            DeclKind::Enum { name, params, constraints, ctors, .. } => {
                self.once_type_header(name, params, constraints);
                for c in ctors {
                    let n = c.name.name.clone();
                    self.once_header(&c.params, None, Some(&mut c.constraints), &|e| text!("constructor `{}`", e.mark_written(&e.cur, &n, false, &[])));
                }
            }
            DeclKind::Record { name, params, constraints, fields } => {
                self.once_type_header(name, params, constraints);
                let n = name.name.clone();
                let twice = self.once(fields.iter().map(|f| &f.name), &|e| text!("record `{}`", e.mark_written(&e.cur, &n, true, &[])));
                for f in fields {
                    self.once_expr(&mut f.ty);
                    f.preds.iter_mut().for_each(|p| self.once_expr(p));
                    if twice.iter().any(|t| t.name == f.name.name) {
                        f.mult = ast::Mult::Many;
                        unknown(&mut f.ty);
                    }
                }
            }
            DeclKind::Alias { name, params, constraints } => {
                let n = name.name.clone();
                self.once(&*params, &|e| text!("the header of `{}`", e.mark_written(&e.cur, &n, true, &[])));
                self.once_constraints(constraints);
            }
            DeclKind::Const { value, .. } => self.once_expr(value),
            DeclKind::Class { name, params, kinds, context, members } => {
                let n = name.name.clone();
                let class = |e: &Elab| text!("class `{}`", e.mark_written(&e.cur, &n, true, &[]));
                self.once(&*params, &class);
                self.once_constraints(kinds);
                context.iter_mut().for_each(|e| self.once_expr(e));
                self.members_once(members, |m| (m.name(), matches!(m, ClassMember::Type { .. })), &class);
                members.iter_mut().for_each(|m| self.once_class_member(m));
            }
            DeclKind::Instance { class, tys, context, members } => {
                let head = class.span.to(tys.last().map_or(class.span, |t| t.span));
                let head = |e: &Elab| text!("`instance {}`", e.head_shown(&e.cur, e.src_text(head).trim()));
                tys.iter_mut().chain(context).for_each(|e| self.once_expr(e));
                let twice = self.members_once(members, |m| (m.name(), matches!(m, InstMember::Type { .. })), &head);
                members.iter_mut().for_each(|m| self.once_inst_member(m, &twice));
            }
        }
    }

    /// The members of a class or an instance, each given once: the first of
    /// each name is kept. Those given twice.
    fn members_once<M>(&mut self, members: &mut Vec<M>, name: impl Fn(&M) -> (&Ident, bool), holder: Holder) -> Twice {
        let mut first: HashMap<String, Span> = HashMap::new();
        let mut twice = Twice::new();
        members.retain(|m| {
            let (n, is_type) = name(m);
            let Some(&at) = first.get(&n.name) else {
                first.insert(n.name.clone(), n.span);
                return true;
            };
            let said = text!("`{}` is defined twice in {}", self.mark_written(&self.cur, &n.name, is_type, &[]), holder(self));
            self.report_twice(said, n.span, at);
            twice.push(n.clone());
            false
        });
        twice
    }

    fn once_class_member(&mut self, m: &mut ClassMember) {
        let n = m.name().name.clone();
        let header = |e: &Elab| text!("the header of `{}`", e.mark_written(&e.cur, &n, false, &[]));
        match m {
            ClassMember::Type { default, constraints, .. } => {
                default.iter_mut().for_each(|e| self.once_expr(e));
                self.once_constraints(constraints);
            }
            ClassMember::Fn { params, result, constraints, default, .. } => {
                self.once_header(params, result.as_ref(), Some(constraints), &header);
                if let Some(d) = default {
                    d.decreasing.iter_mut().for_each(|e| self.once_expr(e));
                    self.once_block(&mut d.body);
                }
            }
            ClassMember::Lemma { params, constraints, lets, ensures, .. } => {
                self.once_header(params, None, Some(constraints), &header);
                lets.iter_mut().for_each(|(_, e)| self.once_expr(e));
                self.once_expr(ensures);
            }
        }
    }

    /// `twice`: the names the instance gives twice.
    fn once_inst_member(&mut self, m: &mut InstMember, twice: &Twice) {
        let n = m.name().name.clone();
        let header = |e: &Elab| text!("the header of `{}`", e.mark_written(&e.cur, &n, false, &[]));
        match m {
            InstMember::Type { name, ty, .. } => {
                self.once_expr(ty);
                if twice.iter().any(|t| t.name == name.name) {
                    unknown(ty);
                }
            }
            InstMember::Fn { params, sig, decreasing, body, .. } => {
                let (result, constraints) = match sig {
                    Some((r, cs)) => (r.as_ref(), Some(cs)),
                    None => (None, None),
                };
                let given = constraints.is_some();
                let dup = self.once_header(params, result, constraints, &header);
                if !given {
                    apart(&dup, params);
                }
                decreasing.iter_mut().for_each(|e| self.once_expr(e));
                self.once_block(body);
                decreasing.iter_mut().for_each(|e| unknown_in(&dup, e));
                unknown_in_block(&dup, body);
            }
            InstMember::Lemma { params, decreasing, proof, .. } => {
                let dup = self.once_header(params, None, None, &header);
                apart(&dup, params);
                decreasing.iter_mut().for_each(|e| {
                    self.once_expr(e);
                    unknown_in(&dup, e);
                });
                proof.iter_mut().for_each(|b| {
                    self.once_block(b);
                    unknown_in_block(&dup, b);
                });
            }
        }
    }

    fn once_type_header(&mut self, name: &Ident, params: &[ast::Param], constraints: &mut Vec<Constraint>) {
        let params: Vec<Ident> = params.iter().map(|p| p.name.clone()).collect();
        self.once_header(&params, None, Some(constraints), &|e| text!("the header of `{}`", e.mark_written(&e.cur, &name.name, true, &[])));
    }

    /// The names a header gives: its parameters, its result and its named
    /// preconditions (`have x` in the body means a parameter `x` before a
    /// precondition). A parameter or a result given twice has an error's
    /// type; without constraints (an instance's function that takes the
    /// class's), making its uses so is the caller's part.
    fn once_header(&mut self, params: &[Ident], result: Option<&Ident>, constraints: Option<&mut Vec<Constraint>>, holder: Holder) -> Twice {
        let conds = constraints.iter().flat_map(|cs| cs.iter()).filter_map(|c| if let Constraint::Named(n, _) = c { Some(n) } else { None });
        let mut twice = self.once(params.iter().chain(result).chain(conds), holder);
        twice.retain(|t| params.iter().chain(result).any(|p| p.name == t.name));
        if let Some(cs) = constraints {
            self.once_constraints(cs);
            unknown_typings(&twice, cs);
        }
        twice
    }

    fn once_constraints(&mut self, cs: &mut [Constraint]) {
        for c in cs {
            match c {
                Constraint::Typed { ty: e, .. } | Constraint::Pred(e) | Constraint::Named(_, e) => self.once_expr(e),
            }
        }
    }

    // ── patterns and expressions ────────────────────────────────────────────

    /// The variables patterns bind together (a lambda's parameters), each
    /// once: those given twice. A `|` pattern's alternatives each bind
    /// their own.
    fn once_patterns<'p>(&mut self, ps: impl IntoIterator<Item = &'p Pattern>, what: &'static str) -> Twice {
        let mut twice = Twice::new();
        let mut seen: HashMap<String, Span> = HashMap::new();
        for p in ps {
            self.once_pattern(p, what, &mut seen, &mut twice);
        }
        twice
    }

    fn once_pattern(&mut self, p: &Pattern, what: &'static str, seen: &mut HashMap<String, Span>, twice: &mut Twice) {
        match &p.kind {
            PatKind::Var(n) => {
                if Self::is_cursor(n) {
                    return;
                }
                let Some(&at) = seen.get(n) else {
                    seen.insert(n.clone(), p.span);
                    return;
                };
                self.report_twice(text!("`{}` is defined twice in {}", local_named(n), wording(what)), p.span, at);
                twice.retain(|t| t.name != *n);
                twice.push(Ident { name: n.clone(), span: p.span });
            }
            PatKind::Con(_, ps) | PatKind::Tuple(ps) | PatKind::List(ps) => ps.iter().for_each(|q| self.once_pattern(q, what, seen, twice)),
            PatKind::Cons(h, t) => [h, t].into_iter().for_each(|q| self.once_pattern(q, what, seen, twice)),
            PatKind::Or(alts) => {
                let before = seen.clone();
                for q in alts {
                    let mut own = before.clone();
                    self.once_pattern(q, what, &mut own, twice);
                    for (n, at) in own {
                        seen.entry(n).or_insert(at);
                    }
                }
            }
            PatKind::Record(_, fs) => {
                let mut fields: HashMap<&str, Span> = HashMap::new();
                for (f, q) in fs {
                    if let Some(&at) = fields.get(f.name.as_str()) {
                        let said = text!("field `{}` is given twice in {}", field_named(&f.name), wording(what));
                        self.given_twice.push(f.span);
                        self.err(Diagnostic::error("E0350", said, f.span).with_secondary(at, text!("first given here")));
                        // `{ a, a }` binds one field's value, `a`.
                        if q.span == f.span {
                            continue;
                        }
                    }
                    fields.entry(&f.name).or_insert(f.span);
                    self.once_pattern(q, what, seen, twice);
                }
            }
            PatKind::Wild | PatKind::Lit(_) | PatKind::Neg(_) | PatKind::Unit => {}
        }
    }

    fn once_block(&mut self, b: &mut Block) {
        let mut known = Vec::with_capacity(b.stmts.len());
        for mut s in std::mem::take(&mut b.stmts) {
            let twice = match &mut s {
                Stmt::Let(p, e) | Stmt::Bind(p, e) => {
                    self.once_expr(e);
                    self.once_patterns([&*p], "this pattern")
                }
                Stmt::Have(e) | Stmt::HaveType(_, e) | Stmt::Expr(e) | Stmt::Then(e) | Stmt::GhostLet(_, e) => {
                    self.once_expr(e);
                    Twice::new()
                }
            };
            known.push(s);
            known.extend(twice.iter().map(unknown_let));
        }
        b.stmts = known;
        self.once_expr(&mut b.result);
    }

    fn once_expr(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Var(_)
            | ExprKind::Con(_)
            | ExprKind::Lit(_)
            | ExprKind::Unit
            | ExprKind::OpRef(_)
            | ExprKind::Auto
            | ExprKind::Admit
            | ExprKind::Error => {}
            ExprKind::Neg(a) | ExprKind::Own(a) | ExprKind::SectionL(_, a) | ExprKind::SectionR(_, a) | ExprKind::Field(a, _) => self.once_expr(a),
            ExprKind::App(a, b) | ExprKind::Binary(_, a, b) | ExprKind::Arrow(_, a, b) | ExprKind::Index(a, b) => {
                self.once_expr(a);
                self.once_expr(b);
            }
            ExprKind::If(a, b, c) => [a, b, c].into_iter().for_each(|x| self.once_expr(x)),
            ExprKind::Tuple(xs) | ExprKind::List(xs) | ExprKind::Par(xs) => xs.iter_mut().for_each(|x| self.once_expr(x)),
            ExprKind::Match(s, arms) => {
                self.once_expr(s);
                for arm in arms {
                    let twice = self.once_patterns([&arm.pat], "this pattern");
                    for x in arm.guard.iter_mut().chain([&mut arm.body]) {
                        self.once_expr(x);
                        unknown_in(&twice, x);
                    }
                }
            }
            ExprKind::Lambda(ps, body) => {
                let twice = self.once_patterns(&*ps, "this lambda");
                self.once_expr(body);
                unknown_in(&twice, body);
            }
            ExprKind::Block(b) | ExprKind::Do(b) => self.once_block(b),
            ExprKind::When(w) => {
                w.binds.iter_mut().for_each(|(_, c)| self.once_expr(c));
                let twice = self.once(w.binds.iter().map(|(n, _)| n), &|_| text!("this `when`"));
                self.once_block(&mut w.body);
                unknown_in_block(&twice, &mut w.body);
            }
            ExprKind::Refine(r) => {
                let result = r.arrow.as_ref().and_then(|(n, _)| n.as_ref());
                let twice = self.once(r.param.iter().chain(result), &|_| text!("this function type"));
                let arrow = r.arrow.as_mut().map(|(_, t)| t);
                for t in [&mut r.dom].into_iter().chain(arrow) {
                    self.once_expr(t);
                    if !twice.is_empty() {
                        unknown(t);
                    }
                }
                r.preds.iter_mut().for_each(|p| self.once_expr(p));
            }
            ExprKind::Forall(vs, cs) => {
                let twice = self.once(&*vs, &|_| text!("this `forall`"));
                self.once_constraints(cs);
                unknown_typings(&twice, cs);
            }
            ExprKind::Template(tag, pieces) => {
                self.once_expr(tag);
                for p in pieces {
                    if let TemplatePiece::Hole { value, options, .. } = p {
                        value.iter_mut().chain(options).for_each(|x| self.once_expr(x));
                    }
                }
            }
        }
    }
}

/// `t` as a type nothing is known of. Its names are still resolved, as an
/// argument of what failed to check.
fn unknown(t: &mut Expr) {
    let span = t.span;
    let error = Expr { kind: ExprKind::Error, span };
    let written = std::mem::replace(t, error.clone());
    t.kind = ExprKind::App(Box::new(error), Box::new(written));
}

/// Each name of `twice` given a type nothing is known of, whatever types
/// its typings give.
fn unknown_typings(twice: &Twice, cs: &mut Vec<Constraint>) {
    for t in twice {
        let mut typed = false;
        for c in cs.iter_mut() {
            if let Constraint::Typed { name, mult, ty, .. } = c {
                if name.name == t.name {
                    *mult = ast::Mult::Many;
                    unknown(ty);
                    typed = true;
                }
            }
        }
        if !typed {
            let ty = Expr { kind: ExprKind::Error, span: t.span };
            cs.push(Constraint::Typed { name: t.clone(), mult: ast::Mult::Many, kw: Span::empty_at(t.span.start), ty });
        }
    }
}

/// The parameters of an instance's member that takes the class's signature,
/// told apart: each has the class's type for it, not both types.
fn apart(twice: &Twice, params: &mut [Ident]) {
    for t in twice {
        let again = params.iter_mut().filter(|p| p.name == t.name).skip(1);
        again.enumerate().for_each(|(k, p)| p.name = format!("{}'{}", t.name, k + 2));
    }
}

/// `let x = ` what failed to check: nothing is known of `x` after it.
fn unknown_let(x: &Ident) -> Stmt {
    let pat = Pattern { kind: PatKind::Var(x.name.clone()), span: x.span };
    Stmt::Let(pat, Expr { kind: ExprKind::Error, span: x.span })
}

fn unknown_in_block(twice: &Twice, b: &mut Block) {
    b.stmts.splice(0..0, twice.iter().map(unknown_let));
}

fn unknown_in(twice: &Twice, e: &mut Expr) {
    if twice.is_empty() {
        return;
    }
    if let ExprKind::Block(b) = &mut e.kind {
        return unknown_in_block(twice, b);
    }
    let span = e.span;
    let body = std::mem::replace(e, Expr { kind: ExprKind::Error, span });
    e.kind = ExprKind::Block(Block { stmts: twice.iter().map(unknown_let).collect(), result: Box::new(body), span });
}
