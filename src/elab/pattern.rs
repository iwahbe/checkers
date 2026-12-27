//! `match`: compile nested patterns to case trees and check exhaustiveness (#498).
//!
//! A classic clause-matrix compiler. Each row is a list of (occurrence, pattern)
//! pairs; occurrences are locals. Arm bodies are elaborated at the leaves (a
//! body can be reached from several leaves; diagnostics are de-duplicated).

use super::expr::ArmBody;
use super::*;
use crate::syntax::ast::{Expr, ExprKind, PatKind, Pattern};

#[derive(Clone)]
pub struct Row<'a> {
    pats: Vec<(usize, Pattern)>,
    /// The arm's whole pattern, for errors about it.
    span: Span,
    /// Names bound, the occurrence each names, and where it is written.
    binds: Vec<(String, usize, Span)>,
    guard: Option<&'a Expr>,
    body: ArmBody<'a>,
    /// The alternatives of the arm's `|` patterns this row takes.
    alts: Vec<Span>,
}

enum Column {
    Tuple,
    /// `()`: matches every value of type `()`, and only that type.
    Unit,
    Con,
    Lit,
    /// `[]` and `x :: rest` on a sequence that isn't a list: a `match` on
    /// `Seq.uncons`'s result (§9.8).
    Seq(DefId),
}

/// The names of `Option`'s constructors in the patterns a sequence pattern
/// becomes: no program can write them, so no declaration shadows them.
const SEQ_NONE: &str = "$None";
const SEQ_SOME: &str = "$Some";
/// `Bool`'s constructors, as an `if`'s branches match them: names no
/// module can shadow.
const BOOL_TRUE: &str = "$True";
const BOOL_FALSE: &str = "$False";
/// `std.core`'s `Pair`, as a tuple pattern takes a value apart (§9.5):
/// a name no module can shadow.
const TUPLE_PAIR: &str = "$Pair";
/// `std.core`'s `Unit`, as `()` matches it (§9.5).
const UNIT_CON: &str = "$Unit";

/// The value a `match` takes apart: an expression, or an `if`'s
/// condition, already checked to be a `Bool` (its term), with the
/// branches' probes asked at the condition (`ProbeKind::Then`, `Else`).
pub enum Scrut<'e> {
    Expr(&'e Expr),
    If { cond: Tm, span: Span, then: Span },
}

/// How a value on the current decision path was taken apart.
#[derive(Clone, Debug)]
enum Frame {
    Ctor(ConId, Vec<usize>),
    /// A sequence taken apart by `uncons`, its result at this occurrence.
    Seq(usize),
}

/// Exhaustiveness bookkeeping for one `match`.
#[derive(Default)]
pub struct PatState {
    /// The occurrences being matched (several for `match (a, b)` on locals).
    roots: Vec<usize>,
    /// Constructors chosen so far on the current path, by occurrence.
    frames: Vec<(usize, Frame)>,
    /// Uncovered values, as patterns.
    missing: Vec<Text>,
    /// A pattern was ill-formed; don't also report missing cases.
    bad: bool,
    /// Arms already reported for dropping a resource (each arm once).
    dropped: Vec<Span>,
    /// Cases left out, each an obligation that it can't occur (#633 e).
    uncovered: Vec<KeptOb>,
    /// The arms some value reaches (the others are W021).
    reached: Vec<Span>,
    /// Each row that reached its arm's body: the arm, and the alternatives
    /// of its `|` patterns taken, in order of their spans.
    reached_rows: Vec<(Span, Vec<Span>)>,
    /// Each arm whose body a value reaches, as it is reached, from its
    /// pattern to the end of its body: what a branch of the case tree
    /// leads to (`CaseTm::arms`).
    leaves: Vec<Span>,
    /// Checking rows no value reaches (`check_unreached`): there is no
    /// case left out, and the body of an arm already checked is skipped.
    unreached: bool,
    /// Arms whose bodies have been checked.
    bodies: Vec<Span>,
    /// The facts in scope before the `match`.
    facts_before: usize,
    /// For an `if`, its condition and its `then` branch: the branches'
    /// probes are at the condition (§7.1).
    as_if: Option<(Span, Span)>,
}

/// What to do about a case a binding's pattern (`let y :: _ = l`) leaves
/// out: it has no arms to add.
pub const BINDING_HELP: &str =
    "take it apart with a `match` that handles that case too, or make the facts here rule it out (a precondition, an `if`)";

impl Elab {
    fn pat_err(&mut self, d: Diagnostic) {
        self.pm.bad = true;
        self.err(d);
    }

    /// Render occurrence `o` as a pattern, from the constructors chosen on the current path.
    fn render_occ(&self, o: usize) -> Text {
        let Some((_, f)) = self.pm.frames.iter().rev().find(|(x, _)| *x == o) else { return text!("_") };
        let wrap = |s: Text| if s.contains(' ') && !s.starts_with('(') { text!("({s})") } else { s };
        match f {
            Frame::Seq(u) => {
                let wk = &self.g.well_known;
                let Some((_, Frame::Ctor(c, fs))) = self.pm.frames.iter().rev().find(|(x, _)| x == u) else { return text!("_") };
                if Some(*c) == wk.none {
                    return text!("[]");
                }
                let Some((_, Frame::Ctor(_, parts))) = fs.first().and_then(|p| self.pm.frames.iter().rev().find(|(x, _)| x == p)) else {
                    return text!("_ :: _");
                };
                text!("{} :: {}", wrap(self.render_occ(parts[0])), self.render_occ(parts[1]))
            }
            // A tuple (§9.5), flat: a last part that is a pair is its parts.
            Frame::Ctor(c, fs) if Some(*c) == self.g.well_known.pair_con && fs.len() == 2 => {
                let mut parts = vec![self.render_occ(fs[0])];
                let mut rest = fs[1];
                while let Some((_, Frame::Ctor(d, gs))) = self.pm.frames.iter().rev().find(|(x, _)| *x == rest) {
                    if Some(*d) != self.g.well_known.pair_con || gs.len() != 2 {
                        break;
                    }
                    parts.push(self.render_occ(gs[0]));
                    rest = gs[1];
                }
                parts.push(self.render_occ(rest));
                text!("({})", parts.joined(", "))
            }
            Frame::Ctor(c, fs) => {
                let wk = &self.g.well_known;
                if Some(*c) == wk.nil {
                    return text!("[]");
                }
                if Some(*c) == wk.cons && fs.len() == 2 {
                    return text!("{} :: {}", wrap(self.render_occ(fs[0])), self.render_occ(fs[1]));
                }
                let mut s = self.named_con(*c);
                for f in fs {
                    s += text!(" {}", wrap(self.render_occ(*f)));
                }
                s
            }
        }
    }

    fn render_path(&self) -> Text {
        match self.pm.roots.as_slice() {
            [r] => self.render_occ(*r),
            rs => text!("({})", rs.iter().map(|r| self.render_occ(*r)).collect::<Vec<_>>().joined(", ")),
        }
    }

    fn note_missing(&mut self, item: Text) {
        if !self.pm.missing.contains(&item) {
            self.pm.missing.push(item);
        }
    }

    /// A case the arms leave out (#633 e): an obligation that it can't
    /// occur here, in a specification as in a body (SPEC §5.2).
    fn uncovered(&mut self, cx: &Cx, item: Text) {
        if self.pm.unreached {
            return;
        }
        if self.completing.is_some() {
            self.note_missing(item);
            return;
        }
        let f = self.false_val();
        let span = self.match_span;
        let o = self.obligation(cx, span, ObKind::Uncovered { case: item, binding: self.match_binding }, Text::new(), f);
        self.pm.uncovered.push(o);
    }

    /// Report the uncovered values of the `match` that just finished, as one
    /// error; record the obligations for cases left out; W021 for arms no
    /// value reaches.
    fn report_missing(&mut self, span: Span, arms: &[Span]) {
        let uncovered = std::mem::take(&mut self.pm.uncovered);
        if !self.pm.bad {
            for o in uncovered {
                // A specification elaborated twice obliges once.
                let again = self.in_spec > 0 && self.obligations.iter().any(|p| p.span == o.span && p.module == o.module && p.kind == o.kind);
                if !again {
                    self.obligations.push(o);
                }
            }
            // The standard library and dependencies aren't reported (#633).
            let own = self.own_code();
            for a in arms.iter().filter(|_| own) {
                if !self.pm.reached.contains(a) && a.start < SYNTHETIC {
                    self.err(
                        Diagnostic::warning("W021", text!("this arm never matches"), *a)
                            .with_label(text!("the arms above already match every value it would"))
                            .with_help(text!("remove it")),
                    );
                }
            }
        }
        let missing = std::mem::take(&mut self.pm.missing);
        if missing.is_empty() || self.pm.bad {
            return;
        }
        let shown: Vec<Text> = missing.iter().take(3).cloned().collect();
        let mut list = match shown.len() {
            1 => shown[0].clone(),
            2 => text!("{} or {}", shown[0], shown[1]),
            _ => text!("{}, {} or {}", shown[0], shown[1], shown[2]),
        };
        if missing.len() > 3 {
            list = text!("{}, {}, {} and {} more", shown[0], shown[1], shown[2], missing.len() - 3);
        }
        let help = match missing.as_slice() {
            _ if self.match_binding => wording(BINDING_HELP),
            [one] if one.starts_with('`') && one.ends_with('`') && !one.contains(" when ") && !one.contains(" for ") => {
                text!("add an arm `{} -> …`, or a catch-all `_ -> …`", one.part(1..one.len() - 1))
            }
            [_] => text!("add an arm for it, or a catch-all `_ -> …`"),
            _ => text!("add arms for these, or a catch-all `_ -> …`"),
        };
        let what = if self.match_binding { text!("pattern") } else { text!("`match`") };
        self.err(
            Diagnostic::error("E0240", text!("this {what} does not cover {list}"), span)
                .with_label(text!("not exhaustive"))
                .with_help(help),
        );
    }

    pub fn elab_match<'a>(
        &mut self,
        cx: &mut Cx,
        scrut: Scrut<'_>,
        arms: Vec<(Pattern, Option<&'a Expr>, ArmBody<'a>)>,
        expected: Option<&Val>,
        tail: bool,
        span: Span,
    ) -> (Tm, Val) {
        let saved_span = std::mem::replace(&mut self.match_span, span);
        let saved_pm = std::mem::take(&mut self.pm);
        self.pm.facts_before = cx.facts.len();
        if let Scrut::If { span, then, .. } = &scrut {
            self.pm.as_if = Some((*span, *then));
        }
        let arm_spans: Vec<Span> = arms.iter().map(|(p, _, _)| p.span).collect();
        let binding = arm_spans.len() == 1 && arm_spans[0] == span;
        let saved_binding = std::mem::replace(&mut self.match_binding, binding);
        let r = self.elab_match_inner(cx, scrut, arms, expected, tail);
        self.report_missing(span, &arm_spans);
        self.pm = saved_pm;
        self.match_span = saved_span;
        self.match_binding = saved_binding;
        r
    }

    /// W011: a `match` on `Seq.uncons e` whose arms sequence patterns on
    /// `e` can write (§9.8): `None` is `[]` and `Some (p, q)` is `p :: q`.
    /// Not for a `let`'s or a lambda's pattern, nor where the sequence's
    /// type isn't known yet (there `[]` and `::` would be a list's).
    fn lint_uncons_match(&mut self, cx: &Cx, scrut: &Expr, st: &Tm, sty: &Val, arms: &[(Pattern, Option<&Expr>, ArmBody<'_>)]) {
        if self.match_binding || !self.own_code() || scrut.span.start >= SYNTHETIC {
            return;
        }
        let ExprKind::App(_, arg) = &scrut.kind else { return };
        let Some(Sym::Def(uncons)) = self.modules.get("std.seq").and_then(|m| m.values.get("uncons").copied()) else { return };
        if !matches!(st.head(), Tm::Def(d) if *d == uncons) {
            return;
        }
        // `Option (Elem, s)`: `s` must be known.
        let known = match self.force(sty) {
            Val::TyCon(_, args) => match args.first().map(|a| self.force(a)) {
                Some(Val::TyCon(p, xs)) if Some(p) == self.g.well_known.pair && xs.len() == 2 => !matches!(self.force(&xs[1]), Val::Neutral(Head::Meta(_), _) | Val::Error),
                _ => false,
            },
            _ => false,
        };
        if !known {
            return;
        }
        let Some(pats) = arms.iter().map(|(p, _, _)| self.seq_pattern_text(p)).collect::<Option<Vec<Text>>>() else { return };
        // An argument's span has its parentheses, which `match` doesn't need.
        let written = self.src_marked(cx, arg.span, false);
        let seq = match written.strip_prefix('(').and_then(|t| t.strip_suffix(')')) {
            Some(t) if !matches!(arg.kind, ExprKind::Tuple(_) | ExprKind::Unit) => written.part(1..1 + t.len()),
            _ => written.clone(),
        };
        let rewrites: Vec<Text> = arms
            .iter()
            .zip(&pats)
            .filter_map(|((p, _, _), q)| {
                let was = self.pattern_shown(p);
                (was.plain() != q.plain()).then(|| text!("`{q}` for `{was}`"))
            })
            .collect();
        let help = if rewrites.is_empty() {
            text!("write `match {seq}`")
        } else {
            text!("write `match {seq}`, with {}", and_list(&rewrites))
        };
        self.err(
            Diagnostic::warning("W011", text!("match on `{seq}` itself, not on `{} {written}`", self.prelude_example("Seq.uncons", false)), scrut.span)
                .with_label(text!("`[]` and `{}` take a sequence apart with `{}`", self.prelude_example("x :: rest", false), self.prelude_example("Seq.uncons", false)))
                .with_help(help),
        );
    }

    /// A pattern as a message quotes it: its constructors marked; a
    /// lowercase name in it binds.
    fn pattern_shown(&self, p: &Pattern) -> Text {
        let text = self.src_text(p.span);
        let binders: Vec<&str> = text.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '\'').filter(|w| w.starts_with(|c: char| c.is_lowercase() || c == '_')).collect();
        self.mark_written(&self.cur, &text, false, &binders)
    }

    /// A pattern on `Seq.uncons`'s result written as a sequence pattern, if
    /// it can be: `None` is `[]`, `Some (p, q)` is `p :: q`. They are
    /// `Option`'s, whatever those names mean here (§5.2).
    fn seq_pattern_text(&self, p: &Pattern) -> Option<Text> {
        let wk = &self.g.well_known;
        let option = wk.none.map(|c| self.g.cons[c.0 as usize].ty);
        let con = |n: &ast::Ident| self.pattern_con(&n.name, option);
        match &p.kind {
            PatKind::Wild => Some(text!("_")),
            PatKind::Con(n, args) if args.is_empty() && con(n).is_some() && con(n) == wk.none => Some(text!("[]")),
            PatKind::Con(n, args) if args.len() == 1 && con(n).is_some() && con(n) == wk.some => match &args[0].kind {
                PatKind::Wild => Some(text!("_ :: _")),
                PatKind::Tuple(xs) if xs.len() == 2 => {
                    let side = |q: &Pattern, left: bool| {
                        let t = self.pattern_shown(q);
                        if matches!(q.kind, PatKind::Or(_)) || (left && matches!(q.kind, PatKind::Cons(..))) {
                            text!("({t})")
                        } else {
                            t
                        }
                    };
                    Some(text!("{} :: {}", side(&xs[0], true), side(&xs[1], false)))
                }
                _ => None,
            },
            PatKind::Or(alts) => alts.iter().map(|a| self.seq_pattern_text(a)).collect::<Option<Vec<_>>>().map(|v| v.joined(" | ")),
            _ => None,
        }
    }

    fn elab_match_inner<'a>(
        &mut self,
        cx: &mut Cx,
        scrut: Scrut<'_>,
        arms: Vec<(Pattern, Option<&'a Expr>, ArmBody<'a>)>,
        expected: Option<&Val>,
        tail: bool,
    ) -> (Tm, Val) {
        let expected = match expected {
            Some(e) => e.clone(),
            None => self.fresh_meta_val(cx),
        };
        let start = cx.lvl();
        // `match (a, b)` on local variables matches the variables directly, so
        // structural recursion on either of them is still recognised.
        if let Scrut::Expr(Expr { kind: ExprKind::Tuple(items), .. }) = &scrut {
            let locals: Option<Vec<usize>> = items
                .iter()
                .map(|it| match &it.kind {
                    ExprKind::Var(n) => cx.lookup(n),
                    _ => None,
                })
                .collect();
            let all_tuple_pats = arms.iter().all(|(p, _, _)| match &p.kind {
                PatKind::Tuple(ps) => ps.len() == items.len(),
                PatKind::Wild => true,
                _ => false,
            });
            if let (Some(locals), true) = (locals, all_tuple_pats) {
                let rows: Vec<Row> = arms
                    .into_iter()
                    .map(|(p, guard, body)| {
                        let p_span = p.span;
                        let pats = match p.kind {
                            PatKind::Tuple(ps) => locals.iter().copied().zip(ps).collect(),
                            _ => vec![],
                        };
                        Row { pats, span: p_span, binds: vec![], guard, body, alts: vec![] }
                    })
                    .collect();
                self.pm.roots = locals;
                let arms: Vec<Row> = rows.clone();
                let t = self.compile(cx, rows, &expected, tail);
                self.check_unreached(cx, arms, &expected, tail);
                return (t, expected);
            }
        }
        let (occ, wrap) = match scrut {
            Scrut::Expr(Expr { kind: ExprKind::Var(n), .. }) if cx.lookup(n).is_some() => (cx.lookup(n).unwrap(), None),
            // An `if` on a local matches the local itself.
            Scrut::If { cond: Tm::Var(i), .. } => (cx.lvl() - 1 - i, None),
            scrut => {
                let (st, sty) = match scrut {
                    Scrut::Expr(e) => {
                        let (st, sty) = self.infer(cx, e);
                        self.lint_uncons_match(cx, e, &st, &sty, &arms);
                        (st, sty)
                    }
                    Scrut::If { cond, .. } => (cond, self.bool_ty()),
                };
                let v = self.eval(cx, &st);
                let tyt = quote(&self.g, cx.lvl(), &sty);
                // An `if`'s condition: no local stands for it, to the
                // prover or in a type (it is tested where it is written).
                let l = if self.pm.as_if.is_some() {
                    let l = cx.define_holding("$s", sty, v, Mult::Many, false);
                    cx.say_of(l, crate::core::Of::Is(Rc::new(st.clone())));
                    cx.local_mut(l).in_place = true;
                    l
                } else {
                    cx.define_by("$s", sty, v, Mult::Many, st.clone())
                };
                (l, Some((st, tyt)))
            }
        };
        // Completing a pattern (#626): the type matched.
        if arms.iter().any(|(p, _, _)| matches!(&p.kind, PatKind::Var(n) if Self::is_cursor(n))) {
            let ty = cx.ty_of(occ);
            self.note_scrutinee(cx, &ty);
        }
        let rows: Vec<Row> = arms
            .into_iter()
            .map(|(p, guard, body)| Row { span: p.span, pats: vec![(occ, p)], binds: vec![], guard, body, alts: vec![] })
            .collect();
        self.pm.roots = vec![occ];
        let arms: Vec<Row> = rows.clone();
        let t = self.compile(cx, rows, &expected, tail);
        self.check_unreached(cx, arms, &expected, tail);
        cx.truncate(start);
        let t = match wrap {
            // An `if` tests its condition itself: no local holds it.
            Some((st, _)) if self.pm.as_if.is_some() => unbind(&t, occ, &st),
            Some((st, tyt)) => Tm::Let(Rc::from("$s"), Mult::Many, Rc::new(tyt), Rc::new(st), Rc::new(t)),
            None => t,
        };
        (t, expected)
    }

    /// Check the rows of `arms` that no value reached when the `match` was
    /// compiled (an arm the arms above cover, an alternative of a `|`
    /// pattern the others cover), each alone: its pattern against the type
    /// of the value matched, its guard and body against theirs, as if it
    /// were the only arm. No value reaches them, so the facts there are
    /// `False`: what they would have to prove holds.
    fn check_unreached<'a>(&mut self, cx: &mut Cx, arms: Vec<Row<'a>>, expected: &Val, tail: bool) {
        let rows: Vec<Row<'a>> = arms
            .into_iter()
            .flat_map(Self::expand_all)
            .filter(|r| {
                let mut alts = r.alts.clone();
                alts.sort_by_key(|a| a.start);
                !self.pm.reached_rows.iter().any(|(s, a)| *s == r.span && *a == alts)
            })
            .collect();
        if rows.is_empty() {
            return;
        }
        let bad = self.pm.bad;
        let facts = cx.facts.len();
        // Code no value reaches never runs: termination doesn't see its
        // calls or its uses of parameters (§5.3).
        let (calls, measure_obs, rec_calls) = (self.calls.len(), self.measure_obs.len(), self.rec_calls.len());
        let param_uses = self.param_uses.clone();
        let f = self.false_val();
        cx.assume(f);
        self.pm.unreached = true;
        for r in rows {
            self.compile(cx, vec![r], expected, tail);
        }
        self.pm.unreached = false;
        cx.facts.truncate(facts);
        self.calls.truncate(calls);
        self.measure_obs.truncate(measure_obs);
        self.rec_calls.truncate(rec_calls);
        self.param_uses = param_uses;
        // Whether the arms cover every case was decided by the `match`.
        self.pm.bad = bad;
    }

    /// Every row a row's `|` patterns make, at every depth.
    fn expand_all<'a>(row: Row<'a>) -> Vec<Row<'a>> {
        let pats: Vec<Pattern> = row.pats.iter().map(|(_, p)| p.clone()).collect();
        Self::expand_seq(&pats)
            .into_iter()
            .map(|(ps, alts)| {
                let mut r = row.clone();
                r.pats = r.pats.iter().map(|(o, _)| *o).zip(ps).collect();
                r.alts.extend(alts);
                r
            })
            .collect()
    }

    /// Each choice of alternatives in `ps`: the patterns without `|`, and
    /// the alternatives taken.
    fn expand_seq(ps: &[Pattern]) -> Vec<(Vec<Pattern>, Vec<Span>)> {
        let mut out: Vec<(Vec<Pattern>, Vec<Span>)> = vec![(vec![], vec![])];
        for p in ps {
            let mut next = Vec::new();
            for (qs, alts) in &out {
                for (q, more) in Self::expand_pat(p) {
                    let mut qs = qs.clone();
                    qs.push(q);
                    let mut alts = alts.clone();
                    alts.extend(more);
                    next.push((qs, alts));
                }
            }
            out = next;
        }
        out
    }

    fn expand_pat(p: &Pattern) -> Vec<(Pattern, Vec<Span>)> {
        let span = p.span;
        let with = |kind: PatKind| Pattern { kind, span };
        match &p.kind {
            PatKind::Or(alts) => alts
                .iter()
                .flat_map(|a| {
                    Self::expand_pat(a).into_iter().map(move |(q, mut more)| {
                        more.insert(0, a.span);
                        (q, more)
                    })
                })
                .collect(),
            PatKind::Con(n, ps) => {
                Self::expand_seq(ps).into_iter().map(|(qs, a)| (with(PatKind::Con(n.clone(), qs)), a)).collect()
            }
            PatKind::Tuple(ps) => Self::expand_seq(ps).into_iter().map(|(qs, a)| (with(PatKind::Tuple(qs)), a)).collect(),
            PatKind::List(ps) => Self::expand_seq(ps).into_iter().map(|(qs, a)| (with(PatKind::List(qs)), a)).collect(),
            PatKind::Cons(h, t) => Self::expand_seq(&[(**h).clone(), (**t).clone()])
                .into_iter()
                .map(|(mut qs, a)| {
                    let t = qs.pop().unwrap();
                    let h = qs.pop().unwrap();
                    (with(PatKind::Cons(Box::new(h), Box::new(t))), a)
                })
                .collect(),
            PatKind::Record(n, fs) => {
                let ps: Vec<Pattern> = fs.iter().map(|(_, p)| p.clone()).collect();
                Self::expand_seq(&ps)
                    .into_iter()
                    .map(|(qs, a)| {
                        let fs = fs.iter().map(|(f, _)| f.clone()).zip(qs).collect();
                        (with(PatKind::Record(n.clone(), fs)), a)
                    })
                    .collect()
            }
            _ => vec![(p.clone(), vec![])],
        }
    }

    fn expand_or<'a>(row: Row<'a>) -> Vec<Row<'a>> {
        for (i, (occ, p)) in row.pats.iter().enumerate() {
            if let PatKind::Or(alts) = &p.kind {
                let mut out = Vec::new();
                for a in alts {
                    let mut r = row.clone();
                    r.pats[i] = (*occ, a.clone());
                    r.alts.push(a.span);
                    out.extend(Self::expand_or(r));
                }
                return out;
            }
        }
        vec![row]
    }

    fn simplify(row: Row) -> Row {
        let mut r = row;
        let mut pats = Vec::new();
        for (occ, p) in r.pats.drain(..) {
            match p.kind {
                PatKind::Wild => {}
                PatKind::Var(n) => r.binds.push((n, occ, p.span)),
                _ => pats.push((occ, p)),
            }
        }
        r.pats = pats;
        r
    }

    fn compile(&mut self, cx: &mut Cx, rows: Vec<Row>, expected: &Val, tail: bool) -> Tm {
        let rows: Vec<Row> = rows.into_iter().flat_map(Self::expand_or).map(Self::simplify).collect();
        if rows.is_empty() {
            return Tm::Error;
        }
        if rows[0].pats.is_empty() {
            return self.leaf(cx, rows, expected, tail);
        }
        let (occ, pat) = rows[0].pats[0].clone();
        // A class's type at a dictionary not found yet (`Seq.Piece s` of
        // `take n xs`): the instance's type is what is taken apart, so find
        // the dictionaries the types known so far choose before the
        // patterns ask anything of it. Otherwise the first pattern's use
        // would decide it (`List Nat` for a `List U8`).
        self.find_type_dicts(&cx.ty_of(occ));
        // A test of a `ghost` value (a `ghost` field's, §2): where the
        // usage check says it is used, if the test runs.
        if let (Mult::Zero, Some(f)) = (cx.locals[occ].mult, self.cur_fn) {
            if self.in_spec == 0 && self.in_proof == 0 && self.in_erased == 0 {
                self.ghost_uses.entry((f, cx.locals[occ].name.to_string())).or_default().push(pat.span);
            }
        }
        // A tuple pattern in any row (§9.5), among `Pair` patterns too.
        let tuple = rows.iter().flat_map(|r| r.pats.iter()).find(|(o, p)| *o == occ && matches!(p.kind, PatKind::Tuple(_))).map(|(_, p)| p.clone());
        let col = match &pat.kind {
            PatKind::Tuple(_) => Column::Tuple,
            PatKind::Con(..) if tuple.is_some() => Column::Tuple,
            PatKind::Unit => Column::Unit,
            // `()` among `Unit` patterns.
            PatKind::Con(..) if rows.iter().flat_map(|r| r.pats.iter()).any(|(o, p)| *o == occ && matches!(p.kind, PatKind::Unit)) => Column::Unit,
            PatKind::Lit(_) | PatKind::Neg(_) => Column::Lit,
            _ => match self.seq_column(cx, &rows, occ) {
                // Literals among sequence patterns: the literals are tested
                // first, and the sequence patterns in each of their cases.
                Some(_) if Self::any_lit(&rows, occ) => Column::Lit,
                Some(m) => Column::Seq(m),
                None => Column::Con,
            },
        };
        match col {
            Column::Tuple => {
                let tuple = tuple.unwrap_or(pat);
                self.compile_tuple(cx, rows, occ, &tuple, expected, tail)
            }
            Column::Unit => self.compile_unit(cx, rows, occ, &pat, expected, tail),
            Column::Lit => self.compile_lit(cx, rows, occ, expected, tail),
            Column::Con => self.compile_con(cx, rows, occ, &pat, expected, tail),
            Column::Seq(m) => {
                if self.mixed_seq(cx, &rows, occ) {
                    return Tm::Error;
                }
                self.compile_seq(cx, rows, occ, m, expected, tail)
            }
        }
    }

    /// The arms reached since `pm.leaves` had `from` of them, each once.
    fn leaves_from(&self, from: usize) -> Vec<Span> {
        let mut out: Vec<Span> = Vec::new();
        for s in &self.pm.leaves[from..] {
            if !out.contains(s) {
                out.push(*s);
            }
        }
        out
    }

    fn leaf(&mut self, cx: &mut Cx, rows: Vec<Row>, expected: &Val, tail: bool) -> Tm {
        let row = rows[0].clone();
        if self.pm.unreached {
            // A row no value reaches: its pattern is checked; its guard and
            // body once for the arm.
            if self.pm.bodies.contains(&row.span) {
                return Tm::Error;
            }
        } else {
            if !self.pm.reached.contains(&row.span) {
                self.pm.reached.push(row.span);
            }
            let mut alts = row.alts.clone();
            alts.sort_by_key(|a| a.start);
            self.pm.reached_rows.push((row.span, alts));
            let region = match row.body {
                ArmBody::Expr(e) => e.span,
                ArmBody::Rest(_, r) => r.span,
            };
            let before = self.pm.facts_before;
            self.pm.leaves.push(row.span.to(region));
            match self.pm.as_if {
                // An `if`'s branch, at its condition (`then` before `else`).
                Some((cond, then)) => {
                    let kind = if row.span == then { ProbeKind::Then } else { ProbeKind::Else };
                    self.probe(cx, cond, kind, region, before);
                }
                None => self.probe(cx, row.span, ProbeKind::Arm, row.span.to(region), before),
            }
            self.check_dropped(cx, &row);
        }
        if !self.pm.bodies.contains(&row.span) {
            self.pm.bodies.push(row.span);
        }
        let start = cx.lvl();
        let mut lets = Vec::new();
        for (name, occ, at) in &row.binds {
            let ty = cx.ty_of(*occ);
            let v = cx.env[*occ].clone();
            let tyt = quote(&self.g, cx.lvl(), &ty);
            let t = cx.var(*occ);
            // A `ghost` field's value is `ghost` under any name (§2).
            let declared = if cx.locals[*occ].mult == Mult::Zero { Mult::Zero } else { Mult::Many };
            let mult = self.named_mult_from(cx, name, &ty, *at, declared, &t);
            let l = cx.define_by(name, ty, v, mult, t.clone());
            if cx.locals[*occ].name.starts_with('$') {
                cx.say_of(l, crate::core::Of::Names(*occ));
            }
            cx.local_mut(l).sub = cx.locals[*occ].sub;
            cx.local_mut(l).sub_cond = cx.locals[*occ].sub_cond;
            cx.local_mut(l).param = cx.locals[*occ].param;
            self.bound_at(cx, l, *at);
            lets.push((self.binder_name(name, *at), mult, tyt, t));
        }
        let wrap = |lets: &[(crate::core::Name, Mult, Tm, Tm)], body: Tm| {
            let mut t = body;
            for (n, mult, tyt, v) in lets.iter().rev() {
                t = Tm::Let(n.clone(), *mult, Rc::new(tyt.clone()), Rc::new(v.clone()), Rc::new(t));
            }
            t
        };
        match row.guard {
            None => {
                let body = self.arm_body(cx, row.body, expected, tail);
                cx.truncate(start);
                wrap(&lets, body)
            }
            Some(g) => {
                let b = self.bool_ty();
                let gt = self.check(cx, g, &b, false);
                let gv = self.fact(cx, &gt);
                let saved = cx.facts.len();
                cx.assume(self.is_bool(gv.clone(), true));
                let bt = self.arm_body(cx, row.body, expected, tail);
                cx.facts.truncate(saved);
                // The arm's names are bound twice: for the guard and for the
                // body, so that when the guard is false the next arms see the
                // value unused. A resource bound for the guard is ghost there:
                // the guard can't use it up before the body runs.
                cx.truncate(start);
                cx.assume(self.is_bool(gv, false));
                let rest: Vec<Row> = rows[1..].to_vec();
                let et = if rest.is_empty() {
                    let w = self.render_path();
                    self.uncovered(cx, if w == text!("_") {
                        text!("the case where the guard is false")
                    } else {
                        text!("`{w}` when the guard is false")
                    });
                    Tm::Error
                } else {
                    self.compile(cx, rest, expected, tail)
                };
                cx.facts.truncate(saved);
                if let Some(f) = self.cur_fn {
                    for (n, m, _, _) in &lets {
                        if *m == Mult::One {
                            self.guard_vars.insert((f, n.to_string()), g.span);
                        }
                    }
                }
                let guard_lets: Vec<(crate::core::Name, Mult, Tm, Tm)> = lets
                    .iter()
                    .map(|(n, m, tyt, v)| (n.clone(), if *m == Mult::One { Mult::Zero } else { *m }, tyt.clone(), v.clone()))
                    .collect();
                self.if_tm(wrap(&guard_lets, gt), wrap(&lets, bt), et)
            }
        }
    }

    /// E0404: at a leaf, every resource reached by the match must be taken
    /// apart further or bound to a name.
    fn check_dropped(&mut self, cx: &Cx, row: &Row) {
        let mut occs: Vec<usize> = self.pm.roots.iter().copied().filter(|r| cx.locals[*r].name.starts_with('$')).collect();
        for (_, f) in &self.pm.frames {
            match f {
                Frame::Ctor(_, fs) => occs.extend(fs.iter().copied()),
                Frame::Seq(u) => occs.push(*u),
            }
        }
        // A part of a value bound whole (`other` in a later arm) isn't dropped.
        let parent = |o: usize| {
            self.pm.frames.iter().find_map(|(p, f)| match f {
                Frame::Ctor(_, fs) => fs.contains(&o).then_some(*p),
                Frame::Seq(u) => (*u == o).then_some(*p),
            })
        };
        let bound = |o: usize| row.binds.iter().any(|(_, x, _)| *x == o);
        let within_bound = |mut o: usize| loop {
            if bound(o) {
                return true;
            }
            match parent(o) {
                Some(p) => o = p,
                None => return false,
            }
        };
        for o in occs {
            let taken_apart = self.pm.frames.iter().any(|(x, _)| *x == o);
            if !taken_apart && !within_bound(o) && o < cx.locals.len() {
                let ty = cx.ty_of(o);
                if self.val_linear(&ty) {
                    if !self.pm.dropped.contains(&row.span) {
                        self.pm.dropped.push(row.span);
                        self.report_dropped(cx, &ty, row.span);
                    }
                    return;
                }
            }
        }
    }

    /// `let (x, fs) = op fs` where `fs` holds no resource: an operation on
    /// an authority (`Fs`, `Term`, …) returns only its result (#658).
    fn authority_hint(&mut self, cx: &Cx, pat: &Pattern, ps: &[Pattern], occ: usize) {
        let Some(PatKind::Var(name)) = ps.last().map(|p| &p.kind) else { return };
        let Some(l) = cx.lookup(name) else { return };
        if l >= occ || self.val_linear(&cx.locals[l].ty.clone()) {
            return;
        }
        let first = match ps.first().map(|p| &p.kind) {
            Some(PatKind::Var(x)) if ps.len() == 2 => local_named(x),
            _ => local_named("x"),
        };
        // In a `do` block's line, the pattern is bound with `<-`.
        let after = self.sources.get(&self.cur).and_then(|f| f.text.get(pat.span.end as usize..)).map(|t| t.trim_start().starts_with("<-")).unwrap_or(false);
        let bound = if after { text!("{first} <- …") } else { text!("let {first} = …") };
        if let Some((_, d)) = self.diags.last_mut() {
            if d.code == "E0201" && d.span == pat.span && d.help.is_none() {
                d.help = Some(text!("`{}` is not a resource, so an operation on it returns only its result: `{bound}`", crate::core::marked_local(cx, l, &cx.locals[l].name)));
            }
        }
    }

    /// `()`, the pattern of `Unit`'s constructor (§9.5): every `()` at
    /// `occ` becomes it, and the rows are compiled as constructors'.
    fn compile_unit(&mut self, cx: &mut Cx, rows: Vec<Row>, occ: usize, pat: &Pattern, expected: &Val, tail: bool) -> Tm {
        let ty = cx.ty_of(occ);
        let unit = self.unit();
        if !self.unify_at(cx, &ty, &unit, pat.span, "this pattern") {
            self.pm.bad = true;
            return Tm::Error;
        }
        let as_con = |span: Span| Pattern { kind: PatKind::Con(crate::syntax::ast::Ident { name: UNIT_CON.into(), span }, Vec::new()), span };
        let rows = rows
            .into_iter()
            .map(|mut r| {
                for (o, p) in r.pats.iter_mut() {
                    if *o == occ && matches!(p.kind, PatKind::Unit) {
                        *p = as_con(p.span);
                    }
                }
                r
            })
            .collect();
        self.compile_con(cx, rows, occ, &as_con(pat.span), expected, tail)
    }

    /// A tuple pattern (§9.5): every tuple pattern at `occ` becomes the
    /// `Pair` of its first part and the rest (`(x, y, z)` is
    /// `Pair x (y, z)`), and the rows are compiled as constructors'.
    fn compile_tuple(&mut self, cx: &mut Cx, rows: Vec<Row>, occ: usize, pat: &Pattern, expected: &Val, tail: bool) -> Tm {
        let PatKind::Tuple(ps) = &pat.kind else { unreachable!() };
        // Rows may take the tuple apart into different numbers of parts:
        // the type must have the fewest.
        let n = rows
            .iter()
            .flat_map(|r| r.pats.iter())
            .filter_map(|(o, p)| match &p.kind {
                PatKind::Tuple(qs) if *o == occ && qs.len() >= 2 => Some(qs.len()),
                _ => None,
            })
            .min()
            .unwrap_or(ps.len());
        let ty = self.force(&cx.ty_of(occ));
        if crate::core::is_unit_ty(&self.g, &ty) {
            // `()` has no parts at all.
            self.pat_err(
                Diagnostic::error("E0246", text!("this pattern has {n} parts, but `()` has none"), pat.span)
                    .with_help(text!("match `()` with the pattern `()`, or `_`")),
            );
            return Tm::Error;
        }
        if crate::core::tuple_ty_split(&self.g, &ty, n).is_none() {
            // A tuple type with fewer parts than the pattern, ending in a
            // type that isn't a tuple: the pattern has too many parts.
            if let Some(parts) = crate::core::tuple_ty_parts(&self.g, &ty).filter(|ts| !matches!(self.force(&ts[ts.len() - 1]), Val::Neutral(..))) {
                let shown = self.show_val(cx, &ty);
                self.pat_err(
                    Diagnostic::error("E0246", text!("this pattern has {n} parts, but `{shown}` has {}", parts.len()), pat.span)
                        .with_help(text!("take it apart into {} parts, or fewer: the last part is then the rest", parts.len())),
                );
                return Tm::Error;
            }
            // The occurrence's type can't depend on the occurrence itself.
            let mut outer = cx.clone();
            outer.truncate(occ);
            let metas = (0..n).map(|_| self.fresh_meta_val(&outer)).collect();
            let want = crate::core::tuple_ty(&self.g, metas);
            if !self.unify_at(cx, &ty, &want, pat.span, "this pattern") {
                self.authority_hint(cx, pat, ps, occ);
                self.pm.bad = true;
                return Tm::Error;
            }
        }
        let rows = rows
            .into_iter()
            .map(|mut r| {
                for (o, p) in r.pats.iter_mut() {
                    if *o == occ {
                        if let PatKind::Tuple(qs) = &mut p.kind {
                            *p = Self::tuple_as_pair(std::mem::take(qs), p.span);
                        }
                    }
                }
                r
            })
            .collect();
        self.compile_con(cx, rows, occ, &Self::tuple_as_pair(ps.clone(), pat.span), expected, tail)
    }

    /// A tuple pattern of two or more parts as the `Pair` of its first
    /// part and the rest.
    fn tuple_as_pair(mut qs: Vec<Pattern>, span: Span) -> Pattern {
        let rest = match qs.len() {
            0 | 1 => return qs.pop().unwrap_or(Pattern { kind: PatKind::Unit, span }),
            2 => qs.pop().expect("two parts"),
            _ => {
                let tail = qs.split_off(1);
                let at = tail[0].span.to(tail[tail.len() - 1].span);
                Pattern { kind: PatKind::Tuple(tail), span: at }
            }
        };
        let first = qs.pop().expect("a first part");
        Pattern { kind: PatKind::Con(crate::syntax::ast::Ident { name: TUPLE_PAIR.into(), span }, vec![first, rest]), span }
    }

    fn lit_of(&mut self, p: &Pattern) -> Option<(Lit, Val)> {
        Some(match &p.kind {
            PatKind::Lit(ast::Lit::Int(s)) => {
                let n = self.number(s);
                (Lit::int(n), Val::Error)
            }
            PatKind::Neg(s) => {
                let n = self.number(s);
                (Lit::int(-n), self.int())
            }
            PatKind::Lit(ast::Lit::Byte(b)) => (Lit::Num(*b as i128), self.nat()),
            PatKind::Lit(ast::Lit::Char(c)) => (Lit::Num(*c as i128), self.nat()),
            PatKind::Lit(ast::Lit::Str(s)) => (Lit::Str(Rc::from(s.as_str())), self.lit_ty(LitKind::Str, p.span)),
            PatKind::Lit(ast::Lit::Bytes(b)) => (Lit::Bytes(Rc::from(b.as_slice())), self.lit_ty(LitKind::Bytes, p.span)),
            _ => return None,
        })
    }

    /// Does a row match occurrence `occ` with a literal?
    fn any_lit(rows: &[Row], occ: usize) -> bool {
        rows.iter().flat_map(|r| r.pats.iter()).any(|(o, p)| *o == occ && matches!(p.kind, PatKind::Lit(_) | PatKind::Neg(_)))
    }

    /// Test occurrence `occ` against the rows' literals. On a type with a
    /// `Seq` instance, rows may match it with sequence patterns too (§9.8):
    /// those rows stay, with their patterns, in every case (each literal's
    /// and the default), and are tested there, in their order among the
    /// rows, after the literal.
    fn compile_lit(&mut self, cx: &mut Cx, rows: Vec<Row>, occ: usize, expected: &Val, tail: bool) -> Tm {
        let occ_ty = cx.ty_of(occ);
        let mut lits: Vec<Lit> = Vec::new();
        let mut others: Vec<Pattern> = Vec::new();
        for r in &rows {
            if let Some((_, p)) = r.pats.iter().find(|(o, _)| *o == occ) {
                match self.lit_of(p) {
                    Some((l, ty)) => {
                        let ty = match ty {
                            Val::Error => {
                                // A plain number: Nat or Int, whichever the value is.
                                match self.force(&occ_ty) {
                                    Val::TyCon(id, _) if Some(id) == self.g.well_known.int => self.int(),
                                    _ => self.nat(),
                                }
                            }
                            t => t,
                        };
                        self.unify_at(cx, &occ_ty, &ty, p.span, "this pattern");
                        if !lits.contains(&l) {
                            lits.push(l);
                        }
                    }
                    None => others.push(p.clone()),
                }
            }
        }
        // Known now that the literals have given the value its type.
        let seq = self.seq_column(cx, &rows, occ).is_some();
        let is_seq = |p: &Pattern| seq && matches!(p.kind, PatKind::List(_) | PatKind::Cons(..));
        // Any other pattern is of another type: its row is in no case, so
        // `check_unreached` checks it alone and reports the mismatch, once.
        if others.iter().any(|p| !is_seq(p)) {
            self.pm.bad = true;
        }
        // Rows in every case: those that don't test `occ`, and those that
        // test it with a sequence pattern, kept.
        let every = |r: &Row| match r.pats.iter().find(|(o, _)| *o == occ) {
            None => true,
            Some((_, p)) => is_seq(p),
        };
        let mut branches = Vec::new();
        let mut arms = Vec::new();
        for lit in &lits {
            let mut rs = Vec::new();
            for r in &rows {
                let mut r = r.clone();
                if every(&r) {
                    rs.push(r);
                    continue;
                }
                let i = r.pats.iter().position(|(o, _)| *o == occ).unwrap();
                let same = self.lit_of(&r.pats[i].1).map(|(l, _)| l == *lit).unwrap_or(false);
                if same {
                    r.pats.remove(i);
                    rs.push(r);
                }
            }
            let saved = cx.facts.len();
            let occ_val = cx.env[occ].clone();
            cx.assume(Self::prim_val(Prim::Eq, vec![occ_val, Val::Lit(lit.clone())]));
            let leaves = self.pm.leaves.len();
            let body = if rs.is_empty() { Tm::Error } else { self.compile(cx, rs, expected, tail) };
            arms.push(self.leaves_from(leaves));
            cx.facts.truncate(saved);
            branches.push((lit.clone(), body));
        }
        let saved = cx.facts.len();
        for lit in &lits {
            let occ_val = cx.env[occ].clone();
            cx.assume(Self::prim_val(Prim::Ne, vec![occ_val, Val::Lit(lit.clone())]));
        }
        let defaults: Vec<Row> = rows.iter().filter(|r| every(r)).cloned().collect();
        let leaves = self.pm.leaves.len();
        let default = if defaults.is_empty() {
            let w = self.render_path();
            let tyname = self.show_written(cx, &occ_ty);
            self.uncovered(cx, if w == text!("_") {
                text!("every other `{tyname}`")
            } else {
                text!("`{w}` for other values of that `{tyname}`")
            });
            Tm::Error
        } else {
            self.compile(cx, defaults, expected, tail)
        };
        arms.push(self.leaves_from(leaves));
        cx.facts.truncate(saved);
        Tm::Case(Rc::new(cx.var(occ)), Rc::new(CaseTm { branches: vec![], lits: branches, default: Some(default), moot: Vec::new(), arms, names: Default::default() }))
    }

    /// The constructor a pattern's name means: one of the type of the value
    /// matched (`hint`), whether or not it is imported; else one in scope.
    /// An abstract type of another module shows no constructors (#637).
    fn pattern_con(&self, name: &str, hint: Option<TyId>) -> Option<ConId> {
        if let Some(t) = hint.filter(|t| self.sealed_from(*t).is_none()) {
            let ti = &self.g.tys[t.0 as usize];
            if let Some(c) = ti.ctors.iter().find(|c| *self.g.cons[c.0 as usize].name == *name) {
                return Some(*c);
            }
        }
        match self.resolve(name, false) {
            Some(Sym::Con(c)) => Some(c),
            _ => None,
        }
    }

    /// The constructor a pattern names, and its sub-patterns (None for record patterns).
    /// `typed`: the type matched on has no error.
    fn pat_ctor(&mut self, p: &Pattern, hint: Option<TyId>, typed: bool) -> Option<(ConId, Option<Vec<Pattern>>)> {
        let wk = self.g.well_known.clone();
        let unknown = |this: &mut Self, name: &ast::Ident| {
            // A constructor of an abstract type of another module (#637).
            if let Some(t) = hint.filter(|t| this.sealed_from(*t).is_some()) {
                let ti = &this.g.tys[t.0 as usize];
                let d = if ti.ctors.iter().any(|c| *this.g.cons[c.0 as usize].name == *name.name) {
                    this.sealed_error(t, "constructors", name.span)
                } else {
                    Diagnostic::error("E0244", text!("unknown constructor `{}`", this.mark_written(&this.cur.clone(), &name.name, false, &[])), name.span)
                };
                this.pat_err(d);
                return;
            }
            // Looked for in a type with an error, or in an import with one.
            if !typed || hint.is_none() && this.unread_name(&name.name) {
                this.pm.bad = true;
                return;
            }
            let mut d = Diagnostic::error("E0244", text!("unknown constructor `{}`", this.mark_written(&this.cur.clone(), &name.name, false, &[])), name.span);
            if let Some(t) = hint.filter(|t| !this.g.tys[t.0 as usize].ctors.is_empty()) {
                if Some(t) == this.g.well_known.proof {
                    this.pat_err(d.with_help(text!("a proof has no constructors to match: name it, as in `let p = …`, or match it with `_`")));
                    return;
                }
                let ti = &this.g.tys[t.0 as usize];
                let names: Vec<Text> = ti.ctors.iter().map(|c| text!("`{}`", this.named_con(*c))).collect();
                d = d.with_help(text!("the constructors of `{}` are {}", this.named_ty(t), names.joined(", ")));
            }
            this.pat_err(d);
        };
        match &p.kind {
            PatKind::Con(name, args) if name.name == SEQ_NONE => Some((wk.none?, Some(args.clone()))),
            PatKind::Con(name, args) if name.name == SEQ_SOME => Some((wk.some?, Some(args.clone()))),
            PatKind::Con(name, args) if name.name == BOOL_TRUE => Some((wk.true_con?, Some(args.clone()))),
            PatKind::Con(name, args) if name.name == BOOL_FALSE => Some((wk.false_con?, Some(args.clone()))),
            PatKind::Con(name, args) if name.name == TUPLE_PAIR => Some((wk.pair_con?, Some(args.clone()))),
            PatKind::Con(name, args) if name.name == UNIT_CON => Some((wk.unit_con?, Some(args.clone()))),
            PatKind::Con(name, args) => match self.pattern_con(&name.name, hint) {
                Some(c) => {
                    self.index_pattern(name.span, index::Target::Con(c));
                    Some((c, Some(args.clone())))
                }
                _ => {
                    unknown(self, name);
                    None
                }
            },
            PatKind::Record(name, _) => match self.pattern_con(&name.name, hint) {
                Some(c) => {
                    self.index_pattern(name.span, index::Target::Con(c));
                    Some((c, None))
                }
                _ => {
                    unknown(self, name);
                    None
                }
            },
            PatKind::List(items) => {
                if items.is_empty() {
                    Some((wk.nil?, Some(vec![])))
                } else {
                    let rest = Pattern { kind: PatKind::List(items[1..].to_vec()), span: p.span };
                    Some((wk.cons?, Some(vec![items[0].clone(), rest])))
                }
            }
            PatKind::Cons(h, t) => Some((wk.cons?, Some(vec![(**h).clone(), (**t).clone()]))),
            _ => None,
        }
    }

    fn compile_con(&mut self, cx: &mut Cx, rows: Vec<Row>, occ: usize, pat: &Pattern, expected: &Val, tail: bool) -> Tm {
        let occ_ty = self.force(&cx.ty_of(occ));
        let hint = match &occ_ty {
            Val::TyCon(t, _) => Some(*t),
            _ => None,
        };
        let Some((c0, _)) = self.pat_ctor(pat, hint, !matches!(occ_ty, Val::Error)) else { return Tm::Error };
        let tid = self.g.cons[c0.0 as usize].ty;
        // Its type was left unchecked by a cycle, which E0225 reports.
        if self.cycle_tys.contains(&tid) {
            self.pm.bad = true;
            return Tm::Error;
        }
        let params = match occ_ty {
            Val::TyCon(t, ps) if t == tid => ps,
            Val::Error => {
                self.pm.bad = true;
                return Tm::Error;
            }
            other => {
                let n = self.g.arity_ty(tid);
                let mut outer = cx.clone();
                outer.truncate(occ);
                let metas: Rc<[Val]> = (0..n).map(|_| self.fresh_meta_val(&outer)).collect();
                let want = Val::TyCon(tid, metas.clone());
                if unify(&self.g, cx.lvl(), &other, &want).is_err() {
                    // As written (`Nat`), not what it unfolds to.
                    let shown = self.show_written(cx, &cx.ty_of(occ));
                    let cname = crate::core::mark(Marked::Con(c0), &self.g.cons[c0.0 as usize].name);
                    let tname = crate::core::mark(Marked::Ty(tid), &self.g.tys[tid.0 as usize].name);
                    let mut d = Diagnostic::error(
                        "E0241",
                        text!("`{cname}` is a constructor of `{tname}`, but the value being matched has type `{shown}`"),
                        pat.span,
                    )
                    .with_label(text!("expected {} `{shown}` pattern", super::tyeq::article(&shown)));
                    if matches!(pat.kind, PatKind::List(_) | PatKind::Cons(..)) {
                        d = d.with_help(text!(
                            "`[]` and `{}` take apart a list, or a value of a type with a `{}` instance; `{shown}` has none",
                            self.prelude_example("x :: rest", false),
                            self.prelude_named("Seq")
                        ));
                    }
                    self.pat_err(d);
                    return Tm::Error;
                }
                metas
            }
        };
        let scrut = cx.var(occ);
        let declared = self.g.tys[tid.0 as usize].ctors.clone();
        // An `if`'s branches are checked in the order they are written:
        // `then` first.
        let ctors: Vec<ConId> = if self.pm.as_if.is_some() { declared.iter().rev().copied().collect() } else { declared.clone() };
        let mut branches = Vec::new();
        // Per arm, the variables that hold no resource there (#664).
        let mut moot = Vec::new();
        // Per branch, the arms it leads to.
        let mut arms = Vec::new();
        // The value matched, where it is known to be built by a constructor:
        // each field the pattern binds is that argument (`(next 7, k)`'s
        // first part is `next 7`).
        let built = match crate::core::force_meta(&self.g, self.eval(cx, &scrut)) {
            Val::Known(k) => crate::core::known_open(&self.g, &k),
            v => v,
        };
        // Per branch, the names of its fields (`ArmNames`).
        let mut names: Vec<Vec<crate::core::Name>> = Vec::new();
        for c in ctors {
            let start = cx.lvl();
            let fields = self.g.cons[c.0 as usize].fields.clone();
            let given: Option<Rc<[Val]>> = match &built {
                Val::Con(b, args) if *b == c && args.len() == self.g.arity_ty(tid) + fields.len() => Some(args.clone()),
                _ => None,
            };
            let mut env: Vec<Val> = params.to_vec();
            let mut lvls = Vec::new();
            names.push(Vec::new());
            let sub = cx.locals[occ].sub.or(cx.locals[occ].param);
            let sub_cond = if cx.locals[occ].sub.is_some() { cx.locals[occ].sub_cond } else { None };
            for (k, (n, m, _, fty)) in fields.iter().enumerate() {
                // A field's type a function computes (`values ts`, a tuple's
                // part) is the type it computes, as far as its aliases.
                let ty = self.reduce_type_to(&eval(&self.g, &crate::core::Env::from(env.clone()), fty), true);
                let mult = if *m == Mult::Zero { Mult::Zero } else { Mult::Many };
                let whole = Rc::new(cx.var(occ));
                let l = match &given {
                    Some(args) => cx.define(&format!("${n}"), ty, args[self.g.arity_ty(tid) + k].clone(), mult),
                    None => cx.bind(&format!("${n}"), ty, mult),
                };
                // Unless a pattern names it, the field of the value matched.
                cx.say_of(l, crate::core::Of::Is(Rc::new(Tm::Field(whole.clone(), c, k, crate::core::Pos::NONE))));
                cx.local_mut(l).part_of = Some(whole);
                cx.local_mut(l).sub = sub;
                cx.local_mut(l).sub_cond = sub_cond;
                env.push(match &given {
                    Some(args) => args[self.g.arity_ty(tid) + k].clone(),
                    None => Val::var(l),
                });
                lvls.push(l);
            }
            // The types an `own` field hides may be resources in the arm
            // (§8.4), as an `own` parameter's are in its function's body.
            let own_before = self.own_tyvars.len();
            let hidden: Vec<usize> = (0..fields.len()).filter(|k| self.own_type_field(c, *k)).map(|k| lvls[k]).collect();
            self.own_tyvars.extend(hidden);
            let explicit: Vec<usize> =
                fields.iter().zip(&lvls).filter(|(f, _)| f.2 == Icit::Expl).map(|(_, l)| *l).collect();
            let mut rs = Vec::new();
            // Where a row names this constructor.
            let mut named: Vec<(Span, Span)> = Vec::new();
            for r in &rows {
                let mut r = r.clone();
                let Some(i) = r.pats.iter().position(|(o, _)| *o == occ) else {
                    rs.push(r);
                    continue;
                };
                let p = r.pats[i].1.clone();
                let Some((pc, args)) = self.pat_ctor(&p, Some(tid), true) else { continue };
                if self.g.cons[pc.0 as usize].ty != tid {
                    let shown = crate::core::mark(Marked::Ty(tid), &self.g.tys[tid.0 as usize].name);
                    let cname = crate::core::mark(Marked::Con(pc), &self.g.cons[pc.0 as usize].name);
                    self.pat_err(Diagnostic::error(
                        "E0241",
                        text!("`{cname}` is not a constructor of `{shown}`"),
                        p.span,
                    ));
                    continue;
                }
                if pc != c {
                    continue;
                }
                named.push((p.span, r.span.to(match r.body {
                    ArmBody::Expr(e) => e.span,
                    ArmBody::Rest(_, b) => b.span,
                })));
                r.pats.remove(i);
                let mut sub_pats: Vec<(usize, Pattern)> = match (args, &p.kind) {
                    (Some(args), _) => {
                        if args.len() != explicit.len() {
                            // Two fields of one name (E0350): how many it
                            // was to have isn't known.
                            if self.takes_twice.contains(&Sym::Con(c)) {
                                self.pm.bad = true;
                                continue;
                            }
                            let cname = self.named_con(c);
                            self.pat_err(Diagnostic::error(
                                "E0242",
                                text!(
                                    "`{cname}` has {} field{}, but this pattern gives {}",
                                    explicit.len(),
                                    if explicit.len() == 1 { text!("") } else { text!("s") },
                                    args.len()
                                ),
                                p.span,
                            ));
                            continue;
                        }
                        let expl_k = fields.iter().enumerate().filter(|(_, f)| f.2 == Icit::Expl).map(|(k, _)| k);
                        for (k, a) in expl_k.zip(&args) {
                            if !matches!(a.kind, PatKind::Wild) {
                                self.reference(a.span, index::Target::Field(c, k), super::unused::RefKind::Read);
                            }
                        }
                        explicit.iter().copied().zip(args).collect()
                    }
                    (None, PatKind::Record(_, fps)) => {
                        let mut v = Vec::new();
                        for (fname, fp) in fps {
                            match fields.iter().position(|f| f.0.as_ref() == fname.name) {
                                Some(k) => {
                                    if !matches!(fp.kind, PatKind::Wild) {
                                        self.reference(fname.span, index::Target::Field(c, k), super::unused::RefKind::Read);
                                    }
                                    v.push((lvls[k], fp.clone()))
                                }
                                None => {
                                    let cname = self.named_con(c);
                                    self.pat_err(Diagnostic::error(
                                        "E0243",
                                        text!("`{cname}` has no field `{}`", field_named(&fname.name)),
                                        fname.span,
                                    ));
                                }
                            }
                        }
                        v
                    }
                    _ => vec![],
                };
                sub_pats.append(&mut r.pats);
                r.pats = sub_pats;
                rs.push(r);
            }
            // The names the arm gives the fields, as written: by the first
            // row that names each by a variable (for diagnostics).
            for l in &lvls {
                let named = rs.iter().find_map(|r| {
                    r.pats.iter().find_map(|(o, p)| match &p.kind {
                        PatKind::Var(n) if o == l => Some((n.clone(), p.span)),
                        _ => None,
                    })
                });
                names.last_mut().unwrap().push(match named {
                    Some((n, at)) => self.binder_name(&n, at),
                    None => Rc::from("_"),
                });
            }
            self.pm.frames.push((occ, Frame::Ctor(c, explicit.clone())));
            // In this arm the value is this constructor, and its invariants hold (§7.1).
            let saved = cx.facts.len();
            let fvals: Vec<Val> = lvls.iter().map(|l| cx.env[*l].clone()).collect();
            let all: Rc<[Val]> = params.iter().cloned().chain(fvals).collect();
            let occ_val = cx.env[occ].clone();
            cx.assume(Self::prim_val(Prim::Eq, vec![occ_val.clone(), Val::Con(c, all.clone())]));
            for inv in self.con_invs.get(&c).cloned().unwrap_or_default() {
                let f = self.fact_pred(&inv, all.to_vec());
                cx.assume(f);
            }
            // Its type equations (#209), at this value's type: they hold in
            // the arm, unless the type contradicts them, and then the case
            // can't occur.
            let givens_before = self.givens.len();
            let mut never = false;
            if let Some(teqs) = self.con_teqs.get(&c).cloned() {
                let env = crate::core::Env::from(all.to_vec());
                let eqs = teqs.iter().map(|q| (eval(&self.g, &env, &q.lhs), eval(&self.g, &env, &q.rhs), q.text.clone())).collect();
                let assumed = cx.facts.len();
                self.assume_teqs_in(cx, eqs);
                never = self.contradiction().is_some();
                // Types of one shape whose refinements may still differ: the
                // prover says (SPEC §5.2).
                let by_types = !never && cx.facts.len() > assumed;
                if (never || by_types) && !named.is_empty() {
                    let built = self.built_type(cx, c, &teqs, &all);
                    let here = self.show_val(cx, &Val::TyCon(tid, params.clone()));
                    let cname = self.named_con(c);
                    let says = text!(
                        "this arm never runs: `{cname}` builds {} `{built}`, and this is {} `{here}`",
                        super::tyeq::article(&built),
                        super::tyeq::article(&here)
                    );
                    if never {
                        for (at, _) in &named {
                            self.err(Diagnostic::warning("W022", says.clone(), *at).with_label(text!("this case can't occur")));
                        }
                    } else {
                        // By what the equations say and what was known before.
                        let mut by = cx.clone();
                        by.facts.truncate(saved);
                        cx.facts.iter().skip(assumed).for_each(|f| by.assume(f.v.clone()));
                        for (at, region) in &named {
                            self.probe_teqs(&by, *at, ProbeKind::Types, *region, self.pm.facts_before, says.clone());
                        }
                    }
                }
                if never {
                    self.givens.truncate(givens_before);
                }
            }
            // Dependent matching: where the matched value is a variable, the
            // expected type sees it as this constructor (`f~format_type ps`
            // becomes `f~format_type []` in the `[]` arm).
            // Only a type that mentions the variable, and has no unknowns
            // left (an unknown abstracts over the variable itself).
            // Where it is another value (a field, a call), each type
            // computed from that value sees it as this constructor.
            let known = cx.known_as.len();
            if !cx.locals[occ].bound && matches!(occ_val, Val::Neutral(..)) {
                self.know_as(cx, occ_val.clone(), Val::Con(c, all.clone()));
            }
            let as_known = |e: &Self, t: &Val| {
                if !cx.locals[occ].bound {
                    return e.known_type(cx, t).unwrap_or_else(|| t.clone());
                }
                let tm = quote(&e.g, cx.lvl(), t);
                if !super::has_meta(&tm) && mentions_var(&tm, cx.lvl() - 1 - occ) {
                    let mut env = cx.env.to_vec();
                    env[occ] = Val::Con(c, all.clone());
                    eval(&e.g, &crate::core::Env::from(env), &tm)
                } else {
                    t.clone()
                }
            };
            let refined = as_known(self, expected);
            // And the type of a proof of the goal, which `auto` has.
            let goal_ty = self.proof_goal.as_ref().map(|g| as_known(self, &g.2));
            let goal_ty = self.proof_goal.as_mut().zip(goal_ty).map(|(g, t)| std::mem::replace(&mut g.2, t));
            // So do the types of the variables in scope (#664): `x~futures s a`
            // is a `Future a` in the `One` arm of `match s`, as in Agda and
            // Idris. Only the type changes; the variable is the same.
            // A type that still mentions the fields (`p~(x~a -> Bool,
            // contains xs x)` in the `x :: rest` arm) mentions locals
            // bound after the variable: it is the type its uses have
            // (`refined`), and `ty` stays over the locals before it.
            let mut retyped: Vec<(usize, Val, Option<Val>)> = Vec::new();
            if cx.locals[occ].bound {
                let i = cx.lvl() - 1 - occ;
                for l in 0..start {
                    if l == occ {
                        continue;
                    }
                    let tm = quote(&self.g, cx.lvl(), &cx.ty_of(l));
                    if !super::has_meta(&tm) && mentions_var(&tm, i) {
                        let mut env = cx.env.to_vec();
                        env[occ] = Val::Con(c, all.clone());
                        let ty = eval(&self.g, &crate::core::Env::from(env), &tm);
                        let new = quote(&self.g, cx.lvl(), &ty);
                        if self.type_linear(&tm) && self.never_linear(&new) {
                            moot.push((c, l));
                        }
                        let saved = (cx.locals[l].ty.clone(), cx.locals[l].refined.clone());
                        if mentions_level_from(&new, cx.lvl(), l) {
                            cx.local_mut(l).refined = Some(ty);
                        } else {
                            cx.local_mut(l).ty = ty;
                            cx.local_mut(l).refined = None;
                        }
                        retyped.push((l, saved.0, saved.1));
                    }
                }
            }
            let leaves = self.pm.leaves.len();
            let body = if rs.is_empty() {
                // A case its type equations rule out needn't be covered (#209).
                if !never {
                    let w = self.render_path();
                    self.uncovered(cx, text!("`{w}`"));
                }
                Tm::Error
            } else {
                self.compile(cx, rs, &refined, tail)
            };
            if let Some((g, t)) = self.proof_goal.as_mut().zip(goal_ty) {
                g.2 = t;
            }
            arms.push(self.leaves_from(leaves));
            cx.known_as.truncate(known);
            self.givens.truncate(givens_before);
            self.own_tyvars.truncate(own_before);
            for (l, ty, refined) in retyped {
                cx.local_mut(l).ty = ty;
                cx.local_mut(l).refined = refined;
            }
            cx.facts.truncate(saved);
            self.pm.frames.pop();
            cx.truncate(start);
            branches.push((c, fields.len(), body));
        }
        // The case tree's branches in the type's order.
        if self.pm.as_if.is_some() {
            branches.reverse();
            arms.reverse();
            names.reverse();
        }
        let names = crate::core::ArmNames(names.into_iter().flatten().collect());
        Tm::Case(Rc::new(scrut), Rc::new(CaseTm { branches, lits: vec![], default: None, moot, arms, names }))
    }
}

/// The pattern of an `if`'s branch at `span`: `True` or `False`.
pub fn bool_pattern(b: bool, span: Span) -> Pattern {
    let name = if b { BOOL_TRUE } else { BOOL_FALSE };
    Pattern { kind: PatKind::Con(crate::syntax::ast::Ident { name: name.into(), span }, vec![]), span }
}

impl Elab {
    /// In an arm where value `v` is constructor value `c`: `v` is known as
    /// `c` (`known_as`), and so is what follows from it (§5.2). Where `v`
    /// is a `match` (`case s of …`, unevaluated as `s` is unknown) and only
    /// one arm, of a constructor with no fields of a type with no
    /// parameters, can give `c` (each other
    /// gives another constructor), `s` is that constructor and that arm's
    /// value is `c`: `a and b` is `True` only where `a` is `True` and `b`
    /// is, `a or b` `False` only where both are, `not a` `True` where `a`
    /// is `False`, however nested. A call is seen through once, as its
    /// body. Nothing is computed to find out.
    pub fn know_as(&self, cx: &mut Cx, v: Val, c: Val) {
        let mut work = vec![(v, c)];
        while let Some((v, c)) = work.pop() {
            let Val::Neutral(h, sp) = &v else { continue };
            let Val::Con(want, _) = &c else { continue };
            cx.known_as.push((v.clone(), c.clone()));
            // A call: its body, once, nothing else computed (`not a` is a
            // `match` on `a`); not a sealed or `partial` one's (§6).
            if let Head::Def(d) = h {
                let info = &self.g.defs[d.0 as usize];
                if !info.opaque && !crate::core::sealed_here(&self.g, info) {
                    if let Some(u) = crate::core::unfold_head(&self.g, &v) {
                        if matches!(&u, Val::Neutral(_, sp) if matches!(sp.last(), Some(crate::core::Elim::Case(..)))) {
                            work.push((u, c.clone()));
                        }
                    }
                }
                continue;
            }
            let Some(crate::core::Elim::Case(case, env)) = sp.last() else { continue };
            if !case.lits.is_empty() || case.default.is_some() {
                continue;
            }
            // An arm with fields may give anything (its value isn't looked at).
            let mut can = case.branches.iter().filter(|(_, n, body)| {
                *n > 0 || !matches!(eval(&self.g, env, body), Val::Con(k, _) if k != *want)
            });
            let (Some((k, 0, body)), None) = (can.next(), can.next()) else { continue };
            // A whole value only of a type with no parameters (`Bool`).
            if self.g.arity_ty(self.g.cons[k.0 as usize].ty) != 0 {
                continue;
            }
            let scrut = Val::Neutral(h.clone(), Rc::new(sp[..sp.len() - 1].to_vec()));
            work.push((eval(&self.g, env, body), c.clone()));
            work.push((scrut, Val::Con(*k, Rc::new([]))));
        }
    }

    /// Type `ty` as computed where the values `cx.known_as` holds are what
    /// it says (§5.2): `pick b` is `Int` in the `then` branch of `if b`.
    /// `None` where none of them is in it.
    pub fn known_type(&self, cx: &Cx, ty: &Val) -> Option<Val> {
        if cx.known_as.is_empty() {
            return None;
        }
        let lvl = cx.lvl();
        let mut tm = quote(&self.g, lvl, ty);
        // A type with an unknown left isn't (the unknown may stand for
        // the value itself), as in a `match` on a variable.
        if super::has_meta(&tm) {
            return None;
        }
        let locals = |t: &Tm| {
            let mut free = std::collections::BTreeSet::new();
            crate::core::free_vars(t, 0, &mut free);
            free
        };
        let mut free = locals(&tm);
        let mut changed = false;
        for (v, c) in cx.known_as.iter() {
            // A value read from a local the type doesn't mention isn't in it.
            if matches!(v, Val::Neutral(Head::Var(x), _) if lvl.checked_sub(x + 1).is_some_and(|i| !free.contains(&i))) {
                continue;
            }
            let (w, by) = (quote(&self.g, lvl, v), quote(&self.g, lvl, c));
            if let Some(t) = replace_value(&tm, &w, &by) {
                tm = t;
                free = locals(&tm);
                changed = true;
            }
        }
        changed.then(|| eval(&self.g, &cx.env(), &tm))
    }
}

impl Elab {
    /// `Seq.uncons`, if the rows take occurrence `occ` apart with `[]` or
    /// `x :: rest` and its type isn't a list but has a `Seq` instance or a
    /// clause in scope (§9.8). A list, or a type not known yet, is matched
    /// as a list, built in.
    fn seq_column(&mut self, cx: &Cx, rows: &[Row], occ: usize) -> Option<DefId> {
        let any_seq = rows
            .iter()
            .flat_map(|r| r.pats.iter())
            .any(|(o, p)| *o == occ && matches!(p.kind, PatKind::List(_) | PatKind::Cons(..)));
        if !any_seq {
            return None;
        }
        let ty = self.force(&cx.ty_of(occ));
        if matches!(&ty, Val::TyCon(t, _) if Some(*t) == self.g.well_known.list) {
            return None;
        }
        self.operator_method(cx, "Seq", "uncons", &ty)
    }

    /// E0248 if the rows mix sequence patterns with the type's own
    /// constructors at `occ`.
    fn mixed_seq(&mut self, cx: &Cx, rows: &[Row], occ: usize) -> bool {
        let Some(con) = rows
            .iter()
            .flat_map(|r| r.pats.iter())
            .find(|(o, p)| *o == occ && matches!(p.kind, PatKind::Con(..) | PatKind::Record(..)))
            .map(|(_, p)| p.span)
        else {
            return false;
        };
        let shown = self.show_written(cx, &cx.ty_of(occ));
        self.pat_err(
            Diagnostic::error("E0248", text!("this `match` takes a `{shown}` apart both with `[]` or `::` and with its constructors"), con)
                .with_label(text!("a constructor of `{shown}`"))
                .with_note(text!(
                    "`[]` and `{}` take a `{shown}` apart with `{}`, not with its constructors",
                    self.prelude_example("x :: rest", false),
                    self.prelude_example("Seq.uncons", false)
                ))
                .with_help(text!("use one kind of pattern in each `match`")),
        );
        true
    }

    /// E0201 at a tuple pattern or `()` for occurrence `occ`, whose type
    /// is neither, as if it were the first arm's.
    fn mismatched_pattern(&mut self, cx: &Cx, occ: usize, p: &Pattern) {
        let ty = cx.ty_of(occ);
        let want = match &p.kind {
            PatKind::Unit => self.unit(),
            PatKind::Tuple(ps) => {
                let mut outer = cx.clone();
                outer.truncate(occ);
                let metas = ps.iter().map(|_| self.fresh_meta_val(&outer)).collect();
                crate::core::tuple_ty(&self.g, metas)
            }
            _ => Val::Error,
        };
        if self.unify_at(cx, &ty, &want, p.span, "this pattern") {
            // Unreachable: `occ` has a type with a `Seq` instance.
            self.pat_err(Diagnostic::error("E0201", text!("this pattern doesn't match the type of the value"), p.span));
        }
        self.pm.bad = true;
    }


    /// Take occurrence `occ` apart with `uncons` (`m`): bind its result
    /// once, and match `None` for `[]` and `Some (p, q)` for `p :: q`
    /// (§9.8). Rest patterns are taken apart again in the same way.
    fn compile_seq(&mut self, cx: &mut Cx, rows: Vec<Row>, occ: usize, m: DefId, expected: &Val, tail: bool) -> Tm {
        let span = self.match_span;
        let occ_ty = cx.ty_of(occ);
        // In a default an instance takes (#338): where the class's check
        // found `uncons` at the class's parameter, the instance's own, as for
        // one written there.
        let own = self.copied_from.get(&(self.cur.clone(), span.start)).filter(|(key, orig, _)| self.own_refs.contains(&(key.clone(), *orig))).and_then(|(_, _, inst)| {
            match self.resolve(&format!("{inst}.uncons"), false) {
                Some(Sym::Def(d)) => Some(d),
                _ => None,
            }
        });
        let m = own.unwrap_or(m);
        let (f, fty) = self.sym_term(cx, Sym::Def(m), span);
        self.name_span = span;
        let (f, fty) = self.insert(cx, f, fty);
        let (call, rty) = self.apply_tm(cx, f, fty, cx.var(occ), &occ_ty, span);
        self.implied_call(cx, &call, span);
        // At a known instance its dictionary, found now, gives the element
        // type (`Char` for a string), which the patterns' variables have.
        self.solve_instances(false);
        let rty = self.reduce_type(&rty);
        let start = cx.lvl();
        let v = self.eval(cx, &call);
        let tyt = quote(&self.g, cx.lvl(), &rty);
        let u = cx.define_by("$uncons", rty, v, Mult::Many, call.clone());
        let mut new_rows = Vec::new();
        for mut r in rows {
            if let Some(i) = r.pats.iter().position(|(o, _)| *o == occ) {
                let (_, p) = r.pats.remove(i);
                let con = |name: &str, args: Vec<Pattern>| Pattern {
                    kind: PatKind::Con(ast::Ident { name: name.to_string(), span: p.span }, args),
                    span: p.span,
                };
                let pair = |h: Pattern, t: Pattern| {
                    let span = h.span.to(t.span);
                    con(SEQ_SOME, vec![Pattern { kind: PatKind::Tuple(vec![h, t]), span }])
                };
                let q = match p.kind {
                    PatKind::List(ref items) if items.is_empty() => con(SEQ_NONE, vec![]),
                    PatKind::List(ref items) => {
                        let rest = Pattern { kind: PatKind::List(items[1..].to_vec()), span: p.span };
                        pair(items[0].clone(), rest)
                    }
                    PatKind::Cons(ref h, ref t) => pair((**h).clone(), (**t).clone()),
                    // Literals were tested before (`compile_lit`), constructors
                    // are E0248: a tuple or `()`, of another type.
                    _ => {
                        self.mismatched_pattern(cx, occ, &p);
                        continue;
                    }
                };
                r.pats.insert(i, (u, q));
            }
            new_rows.push(r);
        }
        self.pm.frames.push((occ, Frame::Seq(u)));
        let body = self.compile(cx, new_rows, expected, tail);
        self.pm.frames.pop();
        cx.truncate(start);
        Tm::Let(Rc::from("$uncons"), Mult::Many, Rc::new(tyt), Rc::new(call), Rc::new(body))
    }
}

/// Does `t`, a term over `total` locals, mention a local at level `from`
/// or above?
fn mentions_level_from(t: &Tm, total: usize, from: usize) -> bool {
    let mut free = std::collections::BTreeSet::new();
    crate::core::free_vars(t, 0, &mut free);
    free.iter().any(|i| *i < total && total - 1 - i >= from)
}

/// Does `t` mention variable `i` (de Bruijn, at its top)?
fn mentions_var(t: &Tm, i: usize) -> bool {
    match t {
        Tm::Var(j) => *j == i,
        _ => t.any_sub(|x, n| mentions_var(x, i + n)),
    }
}

/// `t` with each part that is `what` replaced by `by`: terms over the same
/// locals, `t` at depth `k` below them (§5.2, a value known to be a
/// constructor). `None` where `t` has no such part.
pub(super) fn replace_value(t: &Tm, what: &Tm, by: &Tm) -> Option<Tm> {
    fn go(t: &Tm, what: &Tm, by: &Tm, k: usize, changed: &mut bool) -> Tm {
        if same_at(t, what, k, 0) {
            *changed = true;
            return shift(by, k, 0);
        }
        t.map_sub(|x, n| go(x, what, by, k + n, changed))
    }
    let mut changed = false;
    let r = go(t, what, by, 0, &mut changed);
    changed.then_some(r)
}

/// `t` with its locals from `cut` on `k` further out.
fn shift(t: &Tm, k: usize, cut: usize) -> Tm {
    match t {
        Tm::Var(i) if *i >= cut => Tm::Var(i + k),
        _ if k == 0 => t.clone(),
        _ => t.map_sub(|x, n| shift(x, k, cut + n)),
    }
}

/// Is `t` the term `w`, `k` binders further in (`w`'s locals from `cut` on
/// are the outer ones)? Only the forms a value a type is computed from
/// takes (a local, a field, a call); any other is never the same.
fn same_at(t: &Tm, w: &Tm, k: usize, cut: usize) -> bool {
    let same = |a: &Tm, b: &Tm| same_at(a, b, k, cut);
    let all = |a: &[Tm], b: &[Tm]| a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same(x, y));
    match (t, w) {
        (Tm::Var(i), Tm::Var(j)) => *i == if *j >= cut { j + k } else { *j },
        (Tm::Def(a), Tm::Def(b)) => a == b,
        (Tm::TyCon(a), Tm::TyCon(b)) => a == b,
        (Tm::Con(a), Tm::Con(b)) => a == b,
        (Tm::Lit(a), Tm::Lit(b)) => a == b,
        (Tm::App(f, a, i, _, _), Tm::App(g, b, j, _, _)) => i == j && same(f, g) && same(a, b),
        (Tm::Field(x, c, i, _), Tm::Field(y, d, j, _)) => c == d && i == j && same(x, y),
        (Tm::ConApp(c, a), Tm::ConApp(d, b)) => c == d && all(a, b),
        (Tm::TyConApp(c, a), Tm::TyConApp(d, b)) => c == d && all(a, b),
        (Tm::PrimApp(p, a, _), Tm::PrimApp(q, b, _)) => p == q && all(a, b),
        _ => false,
    }
}

/// `t`, over the locals to `at` inclusive, with local `at` (the last) put
/// in as `v` (a term over the ones before it). Its `match`es keep what the
/// usage check reads of them (`CaseTm::moot`, `arms`).
fn unbind(t: &Tm, at: usize, v: &Tm) -> Tm {
    let lvl = |l: usize| if l > at { l - 1 } else { l };
    let var = |i: usize, d: usize| match i {
        0 => rebuild(v, 0, &|j, d2| Tm::Var(j + d + d2), &|l| l),
        _ => Tm::Var(i - 1 + d),
    };
    rebuild(t, 0, &var, &lvl)
}

/// `t` under `depth` binders, with each free local (its index from the
/// outside) made `var` of it and the depth, and each level a `match`
/// keeps for the usage check made `lvl` of it.
fn rebuild(t: &Tm, depth: usize, var: &dyn Fn(usize, usize) -> Tm, lvl: &dyn Fn(usize) -> usize) -> Tm {
    match t {
        Tm::Var(i) if *i >= depth => var(i - depth, depth),
        Tm::Case(sc, c) => Tm::Case(
            Rc::new(rebuild(sc, depth, var, lvl)),
            Rc::new(crate::core::CaseTm {
                branches: c.branches.iter().map(|(k, n, b)| (*k, *n, rebuild(b, depth + n, var, lvl))).collect(),
                lits: c.lits.iter().map(|(l, b)| (l.clone(), rebuild(b, depth, var, lvl))).collect(),
                default: c.default.as_ref().map(|b| rebuild(b, depth, var, lvl)),
                moot: c.moot.iter().map(|(k, l)| (*k, lvl(*l))).collect(),
                arms: c.arms.clone(),
                names: c.names.clone(),
            }),
        ),
        _ => t.map_sub(|x, n| rebuild(x, depth + n, var, lvl)),
    }
}

impl PatState {
    /// Whether no `match` is being compiled: the state between modules.
    pub fn is_initial(&self) -> bool {
        let PatState { roots, frames, missing, bad, dropped, uncovered, reached, reached_rows, leaves, unreached, bodies, facts_before, as_if } = self;
        roots.is_empty()
            && frames.is_empty()
            && missing.is_empty()
            && !bad
            && dropped.is_empty()
            && uncovered.is_empty()
            && reached.is_empty()
            && reached_rows.is_empty()
            && leaves.is_empty()
            && !unreached
            && bodies.is_empty()
            && *facts_before == 0
            && as_if.is_none()
    }
}
