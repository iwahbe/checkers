//! Usage checking (QTT, §2 and §4): `own` values are used exactly once on
//! every path; `ghost` values never at runtime.

use crate::core::{field_named, local_named, module_named, Text, CaseTm, ConId, DefId, Mult, Prim, Tm};
use crate::diag::Diagnostic;
use crate::source::Span;
use crate::elab::Elab;
use std::collections::{BTreeMap, BTreeSet};

/// Uses, in increasing order: a path that uses a variable more takes the
/// larger, so the largest of a `match`'s arms stands for them all.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Count {
    Zero,
    /// Of a variable being matched on, inside the `match`: its parts (the
    /// fields its arm binds, theirs in turn) are used, any number of them,
    /// any number of times. Together they use it once (§8.4).
    Part,
    One,
    Many,
}

impl Count {
    fn add(self, o: Count) -> Count {
        match (self, o) {
            (Count::Zero, x) | (x, Count::Zero) => x,
            (Count::Part, Count::Part) => Count::Part,
            _ => Count::Many,
        }
    }
    fn scale(self, m: Mult) -> Count {
        match (self, m) {
            (_, Mult::Zero) | (Count::Zero, _) => Count::Zero,
            (c, Mult::One) => c,
            // The parts' own uses are their binders'.
            (Count::Part, Mult::Many) => Count::Part,
            (_, Mult::Many) => Count::Many,
        }
    }
}

struct Binder {
    name: String,
    mult: Mult,
    /// Where it is bound, if the elaborator recorded it (#672 d).
    span: Option<Span>,
    /// A lambda's parameter: `own` comes from the function type it is
    /// checked against, not from anything written.
    lambda: bool,
    /// A lambda parameter's resource type, when known (`File`).
    resource: Option<Text>,
    /// A constructor's field, bound by a `match`: its constructor and index.
    field: Option<(ConId, usize)>,
    /// A field bound by a `match` on a variable: that variable, or the one
    /// it is a part of in turn (its level). A use of the field is a use of
    /// the variable's parts.
    part_of: Option<usize>,
}

struct U<'a> {
    e: &'a mut Elab,
    did: DefId,
    binders: Vec<Binder>,
    reported: bool,
    /// Binder level → a function it was passed to whose parameter isn't `own` (#545).
    /// The function each `own` binder is passed to as a parameter that isn't
    /// `own`, with its module and the call's span.
    copied_by: std::collections::HashMap<usize, (Text, String, Option<Span>)>,
    /// Whether a definition's result may hold one of its arguments: asked
    /// at each call `carried` looks through.
    result_holds: std::cell::RefCell<std::collections::HashMap<DefId, bool>>,
    /// Each `ghost` field read seen: its constructor, its index and the read.
    ghost_reads: Vec<(ConId, usize, Option<Span>)>,
    /// The variables (levels) being matched on by the `match`es whose arms
    /// are being checked: whether their parts are used is decided at each
    /// one's `match`, not in a `match` inside its arm.
    matching: BTreeSet<usize>,
    /// For an E0402: where the arms that don't use the binder reported are.
    unused_in: Vec<Span>,
}

/// What a term uses at run time.
#[derive(Default)]
struct Counts {
    /// Each binder's uses, by level: only the binders used at all, so that
    /// a term's counts take room for the variables it mentions, not for
    /// every binder in scope.
    uses: BTreeMap<usize, Count>,
    /// The `ghost` fields it reads (indices into `U::ghost_reads`): an
    /// error unless the term is erased.
    ghost: BTreeSet<usize>,
}

fn add(a: &mut Counts, b: &Counts) {
    for (l, y) in &b.uses {
        let x = a.uses.entry(*l).or_insert(Count::Zero);
        *x = x.add(*y);
    }
    a.ghost.extend(&b.ghost);
}

/// The uses of the binder at `lvl`.
fn count(c: &Counts, lvl: usize) -> Count {
    c.uses.get(&lvl).copied().unwrap_or(Count::Zero)
}

/// Each use made `m` times: none at all if `m` is `ghost`.
fn scaled(c: Counts, m: Mult) -> Counts {
    if m == Mult::Zero {
        return Counts::default();
    }
    let uses = c.uses.into_iter().map(|(l, x)| (l, x.scale(m))).filter(|(_, x)| *x != Count::Zero).collect();
    Counts { uses, ghost: c.ghost }
}

impl U<'_> {
    fn zero(&self) -> Counts {
        Counts::default()
    }

    fn report(&mut self, lvl: usize, c: Count, mixed: bool) {
        let b = &self.binders[lvl];
        // A field read or index that would drop part of it was reported (E0406, E0407).
        if self.e.part_reported.contains(&(self.did, b.name.to_string())) {
            return;
        }
        let meta = self.e.fn_meta.get(&self.did).cloned().unwrap_or_default();
        let resource = match (&b.resource, b.span) {
            (Some(t), Some(s)) => Some((s, t.clone())),
            _ => self.e.resource_vars.get(&(self.did, b.name.clone())).cloned(),
        };
        let span = match (&resource, b.span) {
            (_, Some(s)) => s,
            (Some((s, _)), None) => *s,
            (None, None) => meta
                .params
                .iter()
                .find(|p| p.0 == b.name)
                .map(|p| p.2)
                .or_else(|| self.e.local_spans.get(&(self.did, b.name.to_string())).copied())
                .unwrap_or(meta.span),
        };
        let fname = self.e.named_def(self.did);
        let (name, key) = (local_named(&b.name), b.name.clone());
        if let (Some((_, ty)), Mult::One) = (&resource, b.mult) {
            // A function used exactly once (`own (Unit -> Unit)`, §8.4): a
            // closure that holds a resource.
            let func = crate::core::plain(ty).starts_with("own (");
            // An action holding a resource (`own (Io a)`): to run exactly once.
            let action = crate::core::plain(ty).starts_with("own (Io ");
            let generic = self.e.own_generic.get(&(self.did, key.clone())).copied();
            let (held, what, verb, verbs) = if action {
                (text!("`{name}` is `{ty}`"), text!("`{name}` is `{ty}`, an action that holds a resource, to run exactly once"), text!("run"), text!("runs"))
            } else if func {
                (text!("`{name}` is `{ty}`"), text!("`{name}` is `{ty}`, a function to call exactly once"), text!("call"), text!("calls"))
            } else if let Some(field) = generic {
                let of = if field { text!("field") } else { text!("parameter") };
                (
                    text!("`{name}` (`{ty}`) may hold a resource"),
                    text!("`{name}` (`{ty}`) may hold a resource, since an `own` {of}'s type may be one, so it must be used exactly once"),
                    text!("use"),
                    text!("uses"),
                )
            } else {
                (text!("`{name}` holds a resource (`{ty}`)"), text!("`{name}` holds a resource (`{ty}`), so it must be used exactly once"), text!("use"), text!("uses"))
            };
            let d = match (mixed, c) {
                (true, _) => {
                    let unused = std::mem::take(&mut self.unused_in);
                    unused
                        .into_iter()
                        .fold(Diagnostic::error("E0402", text!("{held}, but `{fname}` {verbs} it on some paths and not on others"), span), |d, at| {
                            d.with_secondary(at, text!("`{fname}` doesn't {verb} `{name}` here"))
                        })
                        .with_help(if func {
                        if action { text!("run it exactly once on every path") } else { text!("call it exactly once on every path") }
                    } else {
                        text!("a resource must be used exactly once on every path, e.g. closed in every branch")
                    })
                }
                (false, Count::Zero) => Diagnostic::error("E0401", text!("{what}, but `{fname}` never {verbs} it"), span).with_help(
                    if action {
                        text!("run it in a `do` block, or pass it on")
                    } else if func {
                        text!("call it, or pass it on")
                    } else if crate::core::plain(ty).contains("own (") {
                        text!("call the function it holds, or pass it on")
                    } else if crate::core::plain(ty).starts_with("Future ") {
                        text!("join it: a future of a resource is one too, joined exactly once")
                    } else {
                        text!("close it, or pass it on")
                    },
                ),
                _ => {
                    let d = Diagnostic::error("E0401", text!("{what}, but `{fname}` may {verb} it more than once"), span);
                    match self.copied_by.get(&lvl) {
                        // A cown can't hold a resource (#643 k).
                        Some((_, module, _)) if self.cown_target(lvl).is_some() => {
                            let what = self.cown_target(lvl).unwrap_or_default();
                            let short = module_named(module.trim_start_matches("std."));
                            // At the call that puts it there.
                            let span = self.copied_at(lvl).unwrap_or(span);
                            Diagnostic::error(
                                "E0405",
                                text!("`{name}` holds a resource (`{ty}`), which can't be put in {what}"),
                                span,
                            )
                            .with_note(text!(
                                "`{name}` is passed to `{short}.new`; a cown's handle can be shared, so nothing would make sure what it holds is closed"
                            ))
                            .with_help(text!(
                                "keep the resource with one owner, passing it on through calls, `{}` and `{}`; a cown may hold the rest of the state",
                                self.e.std_named("std.future", "fork"),
                                self.e.std_named("std.future", "join")
                            ))
                        }
                        Some((callee, ..)) => d
                            .with_note(text!("`{name}` is passed to `{callee}`, whose parameter is not `own`, so `{callee}` may copy or drop it"))
                            .with_help(text!("mark that parameter of `{callee}` with `own` (as in `{}`) so it can take a resource", self.e.prelude_example("x~own a", true))),
                        None if action => d.with_help(text!("an action of type `own ({} …)` is used up when it runs", self.e.std_named("std.io", "Io"))),
                        None if func => d.with_help(text!("a function of type `own (…)` is used up by its call")),
                        None if generic.is_some() => d.with_help(text!("a value built from an `own` value is used up by its use, as the `own` value is")),
                        None if crate::core::plain(ty).contains("own (") => {
                            d.with_help(text!("a value holding a function of type `own (…)` is used up by its use, as the function is by its call"))
                        }
                        None if crate::core::plain(ty).starts_with("Future ") => {
                            d.with_help(text!("join it once: a future of a resource is one too, joined exactly once"))
                        }
                        None => d.with_help(text!("a resource can't be copied: each operation on it gives back the one to use next, `{}`", self.e.prelude_example("(x, f) <- op f", false))),
                    }
                }
            };
            self.e.err(d);
            self.reported = true;
            return;
        }
        let guard = self.e.guard_vars.get(&(self.did, key.clone())).copied();
        let d = match (b.mult, mixed, c) {
            (Mult::Zero, _, _) if guard.is_some() => Diagnostic::error(
                "E0408",
                text!("this guard uses `{name}`, a resource, which the arm's body needs"),
                guard.unwrap_or(span),
            )
            .with_label(text!("the guard runs before the body, so it can't use the resource"))
            .with_help(text!("test `{name}` inside the arm's body instead, with `if` or another `match`")),
            (Mult::Zero, _, _) if b.field.is_some() => {
                let Some((con, i)) = b.field else { return };
                let ci = &self.e.g.cons[con.0 as usize];
                let field = &ci.fields[i].0;
                let (is_field, field, cname) = (key == **field, field_named(field), self.e.named_con(con));
                // Where it is used at run time, if the elaborator saw it.
                let used = self.e.ghost_uses.get(&(self.did, key.clone())).and_then(|v| v.first().copied());
                let (message, label) = if key.starts_with('$') {
                    // Tested by a pattern.
                    (
                        text!("`{field}` is a `ghost` field of `{cname}`: it may only appear in types and constraints, but `{fname}` matches on it at runtime"),
                        text!("matched at runtime here"),
                    )
                } else {
                    let what = if is_field { text!("`{name}` is a") } else { text!("`{name}` is the") };
                    let which = if is_field { Text::new() } else { text!(" `{field}`") };
                    (
                        text!("{what} `ghost` field{which} of `{cname}`: it may only appear in types and constraints, but `{fname}` uses it at runtime"),
                        text!("used at runtime here"),
                    )
                };
                let d = Diagnostic::error("E0403", message, used.unwrap_or(span));
                match used {
                    Some(_) => d.with_label(label),
                    None => d,
                }
                    .with_help(text!("remove `ghost` from the field if the value is needed at runtime"))
            }
            (Mult::Zero, _, _) => {
                // Where it is used at run time, if the elaborator saw it.
                let used = self.e.ghost_uses.get(&(self.did, key.clone())).and_then(|v| v.first().copied());
                let d = Diagnostic::error(
                    "E0403",
                    text!("`{name}` is `ghost`: it may only appear in types and constraints, but `{fname}` uses it at runtime"),
                    used.unwrap_or(span),
                );
                match used {
                    Some(_) => d.with_label(text!("used at runtime here")),
                    None => d,
                }
                .with_help(text!("remove `ghost` if the value is needed at runtime"))
            }
            (_, true, _) => std::mem::take(&mut self.unused_in)
                .into_iter()
                .fold(
                    Diagnostic::error("E0402", text!("`{name}` is `own`, but `{fname}` uses it on some paths and not on others"), span),
                    |d, at| d.with_secondary(at, text!("`{fname}` doesn't use `{name}` here")),
                )
                .with_help(text!("an `own` value must be used exactly once on every path")),
            (_, false, c) if b.lambda && b.span.is_some() && resource.is_none() && self.cown_target(lvl).is_none() => Diagnostic::error(
                "E0401",
                text!(
                    "this closure's parameter `{name}` must be used exactly once, but the closure {}",
                    if c == Count::Zero { text!("never uses it") } else { text!("may use it more than once") }
                ),
                span,
            )
            .with_notes(self.copied_by.get(&lvl).map(|(callee, ..)| {
                text!("`{name}` is passed to `{callee}`, whose parameter is not `own`, so `{callee}` may copy or drop it")
            }))
            .with_help(text!("the closure's type takes `{name}` as `own`, since its type may be a resource: use it exactly once")),
            (_, false, Count::Zero) => Diagnostic::error(
                "E0401",
                text!("`{name}` is `own`, so it must be used exactly once, but `{fname}` never uses it"),
                span,
            )
            .with_help(text!("`own` promises a single use, so the argument may be a resource that must not be dropped; use it, or remove `own`")),
            _ if self.cown_target(lvl).is_some() => Diagnostic::error(
                "E0405",
                text!("`{name}` is `own`, so it may be a resource, which can't be put in {}", self.cown_target(lvl).unwrap_or_default()),
                self.copied_at(lvl).unwrap_or(span),
            )
            .with_help(text!("remove `own`: a cown holds only values that aren't resources")),
            _ => match self.copied_by.get(&lvl).cloned() {
                // At the call that passes it where it may be copied or dropped.
                Some((callee, _, at)) => Diagnostic::error(
                    "E0401",
                    text!("`{name}` is `own`, so it must be used exactly once, but `{fname}` passes it to `{callee}`, which may use it any number of times"),
                    at.unwrap_or(span),
                )
                .with_note(text!("the parameter of `{callee}` is not `own`, so `{callee}` may copy or drop what it is given"))
                .with_help(text!("mark that parameter of `{callee}` with `own` (as in `{}`)", self.e.prelude_example("x~own a", true))),
                None => Diagnostic::error(
                    "E0401",
                    text!("`{name}` is `own`, so it must be used exactly once, but `{fname}` may use it more than once"),
                    span,
                )
                .with_help(text!("`own` promises a single use, so the argument may be a resource; remove `own` if the value must be used twice")),
            },
        };
        self.e.err(d);
        self.reported = true;
    }

    /// Check a binder's own usage when it goes out of scope.
    fn close(&mut self, counts: &Counts) {
        let lvl = self.binders.len() - 1;
        let c = count(counts, lvl);
        match self.binders[lvl].mult {
            Mult::One if c != Count::One => self.report(lvl, c, false),
            Mult::Zero if c != Count::Zero => self.report(lvl, c, false),
            _ => {}
        }
    }

    fn under(&mut self, name: &crate::core::Name, mult: Mult, body: &Tm, lambda: bool) -> Counts {
        self.under_field(name, mult, body, lambda, None)
    }

    /// `under`, for a binder that names a constructor's field.
    fn under_field(&mut self, name: &crate::core::Name, mult: Mult, body: &Tm, lambda: bool, field: Option<(ConId, usize)>) -> Counts {
        let span = self.e.binder_span(name);
        let resource = if lambda { self.e.lam_resource(name) } else { None };
        self.binders.push(Binder { name: name.to_string(), mult, span, lambda, resource, field, part_of: None });
        let c = self.go(body);
        self.close(&c);
        self.binders.pop();
        let mut c = c;
        c.uses.remove(&self.binders.len());
        c
    }

    /// The call that passes a binder to a parameter that isn't `own`, if
    /// it came from the source.
    fn copied_at(&self, lvl: usize) -> Option<Span> {
        self.copied_by.get(&lvl).and_then(|c| c.2)
    }

    /// What a binder passed to `cown.new` or `actor.new` would be put in: a
    /// cown can't hold a resource (#643 k).
    fn cown_target(&self, lvl: usize) -> Option<Text> {
        let plain = |c: &str| crate::core::plain(c);
        match self.copied_by.get(&lvl).map(|(c, m, _)| (plain(c), m.as_str())).as_ref().map(|(c, m)| (c.as_str(), *m)) {
            Some(("new", "std.cown")) => Some(text!("a cown")),
            Some(("new", "std.actor")) => Some(text!("an actor's state")),
            _ => None,
        }
    }

    fn go(&mut self, t: &Tm) -> Counts {
        match t {
            Tm::Var(i) => {
                let lvl = self.binders.len() - 1 - i;
                let mut uses = BTreeMap::from([(lvl, Count::One)]);
                if let Some(whole) = self.binders[lvl].part_of {
                    uses.insert(whole, Count::Part);
                }
                Counts { uses, ghost: BTreeSet::new() }
            }
            // An unsolved meta (an error was reported) uses nothing.
            Tm::App(..) if head_is_meta(t) => self.zero(),
            Tm::App(..) => self.app(t, None),
            Tm::Lam(x, m, _, b) => {
                let m = &if *m == Mult::One && self.e.lam_own_moot(x) { Mult::Many } else { *m };
                // A closure that holds what must be used exactly once is
                // itself, by its type (§8.4): what it captures is used once,
                // when it is. One that holds nothing of the kind may run any
                // number of times, which changes nothing for what it uses.
                self.under(x, *m, b, true)
            }
            Tm::Let(x, m, _, v, b) => {
                let scale = if *m == Mult::Zero { Mult::Zero } else { Mult::One };
                let mut c = scaled(self.go(v), scale);
                // A pattern's name for a `ghost` field's value.
                let field = match &**v {
                    Tm::Var(i) if *m == Mult::Zero => self.binders[self.binders.len() - 1 - i].field,
                    _ => None,
                };
                let cb = self.under_field(x, *m, b, false, field);
                add(&mut c, &cb);
                c
            }
            Tm::ConApp(cid, v) => {
                let g = &self.e.g;
                let ci = &g.cons[cid.0 as usize];
                let np = g.arity_ty(ci.ty);
                let mults: Vec<Mult> =
                    std::iter::repeat_n(Mult::Zero, np).chain(ci.fields.iter().map(|f| f.1)).collect();
                let mut c = self.zero();
                for (x, m) in v.iter().zip(mults) {
                    let cx = scaled(self.go(x), if m == Mult::Zero { Mult::Zero } else { Mult::One });
                    add(&mut c, &cx);
                }
                c
            }
            Tm::PrimApp(p, v, _) => {
                let mut c = self.zero();
                // The type `Nat` subtraction and indexing carry is erased.
                let n = if matches!(p, Prim::Sub | Prim::Index | Prim::Eq | Prim::Ne) { 2 } else { v.len() };
                for x in v.iter().take(n) {
                    let cx = self.go(x);
                    add(&mut c, &cx);
                }
                c
            }
            Tm::Field(x, con, i, at) => {
                let mut c = self.go(x);
                // A `ghost` field disappears at erasure (§13.1): reading it
                // is a use at run time unless what reads it is erased too.
                if self.e.g.cons[con.0 as usize].fields[*i].1 == Mult::Zero {
                    c.ghost.insert(self.ghost_reads.len());
                    self.ghost_reads.push((*con, *i, at.span()));
                }
                c
            }
            // A `match` on a variable uses it in each arm, taken apart or
            // whole (§8.4): not once before them.
            Tm::Case(s, c) => match &**s {
                Tm::Var(i) if self.binders[self.binders.len() - 1 - i].mult != Mult::Zero => {
                    let lvl = self.binders.len() - 1 - i;
                    self.case(c, Some(lvl))
                }
                _ => {
                    let mut cs = self.go(s);
                    let cb = self.case(c, None);
                    add(&mut cs, &cb);
                    cs
                }
            },
            // Types and globals are erased or contain no locals.
            _ => self.zero(),
        }
    }

    /// The binders (levels) whose value may be part of the value of `t`: the
    /// variables it is built from, everything a closure or partial application
    /// captures, and the arguments of a call whose result may be a resource.
    /// When unsure, every variable `t` mentions.
    fn carried(&self, t: &Tm) -> std::collections::BTreeSet<usize> {
        let mut out = std::collections::BTreeSet::new();
        self.carried_into(t, 0, &mut out);
        out
    }

    /// May the value of `t` hold every variable `t` uses? So `carried` has
    /// them all, without walking `t`: a call whose arguments are calls in
    /// turn (`x :: y :: …`, §9.8) would be walked once for each.
    fn carries_all(&self, t: &Tm) -> bool {
        match t {
            Tm::App(..) => {
                let mut head = t;
                let mut n = 0;
                while let Tm::App(f, ..) = head {
                    n += 1;
                    head = f;
                }
                match head {
                    Tm::Con(_) => false,
                    Tm::Def(d) => self.holds_arguments(*d, n),
                    _ => true,
                }
            }
            Tm::Lam(..) | Tm::Case(..) => true,
            _ => false,
        }
    }

    /// May a call of `d` with `n` arguments hold them? A partial
    /// application does; a saturated call only if its result may.
    fn holds_arguments(&self, d: DefId, n: usize) -> bool {
        let ty = &self.e.g.defs[d.0 as usize].ty;
        // A result that is a function adds to the Π-type's binders: a
        // definition's own are its parameters.
        let arity = self.e.fn_meta.get(&d).map_or_else(|| pi_arity(ty).0, |m| m.n_binders());
        n < arity || *self.result_holds.borrow_mut().entry(d).or_insert_with(|| self.e.may_hold_linear(&self.e.eval_open(pi_peel(ty, arity))))
    }

    /// `depth`: binders `t` is under that aren't in `self.binders`.
    fn carried_into(&self, t: &Tm, depth: usize, out: &mut std::collections::BTreeSet<usize>) {
        let all = |t: &Tm, depth: usize, out: &mut std::collections::BTreeSet<usize>| {
            let mut fv = std::collections::BTreeSet::new();
            crate::core::free_vars(t, depth, &mut fv);
            for i in fv {
                if let Some(l) = self.binders.len().checked_sub(1 + i) {
                    out.insert(l);
                }
            }
        };
        match t {
            Tm::Var(i) if *i >= depth => {
                if let Some(l) = self.binders.len().checked_sub(1 + (i - depth)) {
                    out.insert(l);
                }
            }
            Tm::Var(_) | Tm::Lit(_) | Tm::Known(_) | Tm::Def(_) | Tm::Con(_) | Tm::Univ(_) | Tm::TyCon(_) | Tm::Error => {}
            Tm::ConApp(_, v) => v.iter().for_each(|x| self.carried_into(x, depth, out)),
            Tm::Field(x, _, _, _) => self.carried_into(x, depth, out),
            Tm::Let(_, _, _, v, b) => {
                self.carried_into(v, depth, out);
                self.carried_into(b, depth + 1, out);
            }
            Tm::App(..) => {
                // Erased arguments (types, `ghost` values) carry nothing.
                let mut head = t;
                let mut args = Vec::new();
                let mut n = 0;
                while let Tm::App(f, a, _, m, _) = head {
                    if *m != Mult::Zero {
                        args.push(&**a);
                    }
                    n += 1;
                    head = f;
                }
                match head {
                    // A constructor stores its arguments.
                    Tm::Con(_) => args.into_iter().for_each(|x| self.carried_into(x, depth, out)),
                    Tm::Def(d) => {
                        if self.holds_arguments(*d, n) {
                            args.into_iter().for_each(|x| all(x, depth, out));
                        }
                    }
                    _ => {
                        all(head, depth, out);
                        args.into_iter().for_each(|x| all(x, depth, out));
                    }
                }
            }
            // Numbers, truth values, strings: nothing is carried.
            Tm::PrimApp(
                Prim::Add
                | Prim::Sub
                | Prim::Mul
                | Prim::Div
                | Prim::Rem
                | Prim::Neg
                | Prim::Eq
                | Prim::Ne
                | Prim::Lt
                | Prim::Le
                | Prim::Gt
                | Prim::Ge
                | Prim::Concat
                | Prim::Len,
                _,
                _,
            ) => {}
            // A closure, a match, an element, a builtin: everything they mention.
            _ => all(t, depth, out),
        }
    }

    /// An application. `whole`: the span of the call `t` is the function
    /// of, if it is one.
    fn app(&mut self, t: &Tm, whole: Option<Span>) -> Counts {
        let Tm::App(f, a, _, m, at) = t else { return self.go(t) };
        // The whole call, for a message about passing `a` (`cown.new f s`,
        // not `cown.new f`).
        let call = whole.or(at.span());
        let mut c = match &**f {
            // The rest of this call.
            Tm::App(..) if !head_is_meta(f) => self.app(f, call),
            _ => self.go(f),
        };
        // A constructor stores its argument: one use, like a saturated `ConApp`.
        let m = if *m != Mult::Zero && head_is_con(f) { Mult::One } else { *m };
        let used = self.go(a);
        // Arguments are evaluated once, before the call: only what can be
        // part of the argument's value is used as often as the parameter
        // allows; a use inside it (`f` in `g (close f)`) happens once.
        let carried = if self.carries_all(a) { used.uses.keys().copied().collect() } else { self.carried(a) };
        if m == Mult::Many {
            if let Some(callee) = head_def(f).map(|d| (self.e.named_def(d), self.e.g.defs[d.0 as usize].module.to_string(), call)) {
                for (lvl, c) in &used.uses {
                    if *c != Count::Zero && self.binders[*lvl].mult == Mult::One && carried.contains(lvl) {
                        self.copied_by.entry(*lvl).or_insert_with(|| callee.clone());
                        self.e.copied_in.extend(head_def(f).zip(call));
                    }
                }
            }
        }
        // An erased argument (a type, a ghost value) uses nothing at all,
        // even what it only computes from (`a` in `wrap s a`).
        let uses = used
            .uses
            .into_iter()
            .map(|(lvl, x)| (lvl, if m == Mult::Zero || carried.contains(&lvl) { x.scale(m) } else { x }))
            .filter(|(_, x)| *x != Count::Zero)
            .collect();
        let ghost = if m == Mult::Zero { BTreeSet::new() } else { used.ghost };
        add(&mut c, &Counts { uses, ghost });
        c
    }

    /// A `match`'s arms. `on`: the variable matched on, if it is one (its
    /// level). Each arm uses it once by taking it apart (using its parts,
    /// or nothing of it: matching consumes it), and as often as it uses it
    /// whole besides, whatever the other arms do (§8.4).
    fn case(&mut self, c: &CaseTm, on: Option<usize>) -> Counts {
        // The variable whose parts the fields bound here are: a field's
        // fields are parts of the variable the field is a part of.
        let whole = on.map(|l| self.binders[l].part_of.unwrap_or(l));
        let outer = on.is_some_and(|l| self.matching.insert(l));
        let mut results: Vec<Counts> = Vec::new();
        // Per result, the variables that hold no resource in that arm.
        let mut moots: Vec<Vec<usize>> = Vec::new();
        // Per result, where its arm is in the source, if known.
        let mut arms: Vec<Vec<Span>> = Vec::new();
        let arm_at = |k: usize| c.arms.get(k).cloned().unwrap_or_default();
        for (k, (con, n, body)) in c.branches.iter().enumerate() {
            if matches!(body, Tm::Error) {
                continue;
            }
            let start = self.binders.len();
            // Variables whose type, refined in this arm, holds no resource
            // (#664): used any number of times here, as if exactly once.
            let moot: Vec<usize> =
                c.moot.iter().filter(|(k, l)| k == con && *l < start && self.binders[*l].mult == Mult::One).map(|(_, l)| *l).collect();
            for l in &moot {
                self.binders[*l].mult = Mult::Many;
            }
            // A `ghost` field's value, bound here, is `ghost` too (§2).
            // Named as the elaborator names it (`$g`), for where it is used.
            let fields: Vec<(String, Mult)> = self.e.g.cons[con.0 as usize].fields.iter().map(|f| (format!("${}", f.0), f.1)).collect();
            for k in 0..*n {
                let (name, m) = fields.get(k).cloned().unwrap_or_else(|| (format!("$field{k}"), Mult::Many));
                let mult = if m == Mult::Zero { Mult::Zero } else { Mult::Many };
                self.binders.push(Binder { name, mult, span: None, lambda: false, resource: None, field: Some((*con, k)), part_of: whole });
            }
            let mut r = self.go(body);
            for lvl in start..self.binders.len() {
                if self.binders[lvl].mult == Mult::Zero && count(&r, lvl) != Count::Zero {
                    self.report(lvl, count(&r, lvl), false);
                }
            }
            self.binders.truncate(start);
            r.uses.split_off(&start);
            for l in &moot {
                self.binders[*l].mult = Mult::One;
            }
            results.push(r);
            moots.push(moot);
            arms.push(arm_at(k));
        }
        for (k, (_, body)) in c.lits.iter().enumerate() {
            if !matches!(body, Tm::Error) {
                results.push(self.go(body));
                moots.push(Vec::new());
                arms.push(arm_at(c.branches.len() + k));
            }
        }
        if let Some(d) = c.default.as_ref().filter(|d| !matches!(d, Tm::Error)) {
            results.push(self.go(d));
            moots.push(Vec::new());
            arms.push(arm_at(c.branches.len() + c.lits.len()));
        }
        if let Some(on) = on.filter(|_| outer) {
            self.matching.remove(&on);
            // Taken apart, or not used at all: once, by this `match`.
            for r in &mut results {
                if count(r, on) <= Count::Part {
                    r.uses.insert(on, Count::One);
                }
            }
        }
        // Branches without code (errors already reported) don't constrain usage.
        let mut out = self.zero();
        if results.is_empty() {
            return out;
        }
        // A `ghost` field read in any arm is read at run time if the match is.
        out.ghost = results.iter().flat_map(|r| r.ghost.iter().copied()).collect();
        // Only a binder some arm uses, or holds no resource in, can count
        // as other than unused.
        let used: BTreeSet<usize> = results.iter().flat_map(|r| r.uses.keys()).chain(moots.iter().flatten()).copied().collect();
        for lvl in used {
            let mult = self.binders[lvl].mult;
            // An arm where it holds no resource doesn't constrain it (#664);
            // if none does, it counts as used once.
            let all: Vec<Count> =
                results.iter().zip(&moots).filter(|(_, m)| !m.contains(&lvl)).map(|(r, _)| count(r, lvl)).collect();
            let Some(first) = all.first().copied() else {
                out.uses.insert(lvl, Count::One);
                continue;
            };
            // A variable matched on outside: its arms decide (§8.4).
            if mult == Mult::One && all.iter().any(|x| *x != first) && !self.reported && !self.matching.contains(&lvl) {
                let has_one = all.contains(&Count::One);
                let has_zero = all.contains(&Count::Zero);
                if has_one && has_zero {
                    self.unused_in = unused_arms(lvl, &results, &moots, &arms);
                    self.report(lvl, Count::One, true);
                    self.unused_in.clear();
                }
            }
            let k = all.iter().copied().max().unwrap_or(Count::Zero);
            if k != Count::Zero {
                out.uses.insert(lvl, k);
            }
        }
        out
    }
}

/// Where the arms of a `match` whose arms differ in using the binder at
/// `lvl` that don't use it are, if that is known of each of them.
fn unused_arms(lvl: usize, results: &[Counts], moots: &[Vec<usize>], arms: &[Vec<Span>]) -> Vec<Span> {
    let mut out = Vec::new();
    for ((r, m), at) in results.iter().zip(moots).zip(arms) {
        if count(r, lvl) == Count::Zero && !m.contains(&lvl) {
            if at.is_empty() {
                return Vec::new();
            }
            out.extend(at.iter().copied());
        }
    }
    out
}

fn head_def(t: &Tm) -> Option<DefId> {
    match t.head() {
        Tm::Def(d) => Some(*d),
        _ => None,
    }
}

/// The number of parameters of a function type, and its result.
fn pi_arity(mut t: &Tm) -> (usize, &Tm) {
    let mut n = 0;
    while let Tm::Pi(_, _, _, _, b, _) = t {
        t = b;
        n += 1;
    }
    (n, t)
}

/// A Π-type after `n` of its parameters.
fn pi_peel(mut t: &Tm, n: usize) -> &Tm {
    for _ in 0..n {
        match t {
            Tm::Pi(_, _, _, _, b, _) => t = b,
            _ => break,
        }
    }
    t
}

fn head_is_con(t: &Tm) -> bool {
    matches!(t.head(), Tm::Con(_))
}

/// Check the body (a λ over the function's parameters) of `did`.
pub fn check_fn(e: &mut Elab, did: DefId, body: &Tm) {
    let mut u = U { e, did, binders: Vec::new(), reported: false, copied_by: Default::default(), result_holds: Default::default(), ghost_reads: Vec::new(), matching: BTreeSet::new(), unused_in: Vec::new() };
    // The function's own parameters; a lambda after them is a closure it
    // returns, which may be called any number of times (#658).
    let limit = u.e.fn_meta.get(&did).map_or(usize::MAX, |m| m.n_binders());
    let mut t = body;
    let mut n = 0;
    // An instance's function takes a parameter its class says is `own` at
    // the instance's type: where that never holds a resource (`Char`), it is
    // used as any value is (§9.8).
    let member = u.e.fn_meta.get(&did).is_some_and(|m| m.member);
    let sig = u.e.g.defs[did.0 as usize].ty.clone();
    let mut sig = &sig;
    while let (Tm::Lam(x, m, _, b), true) = (t, n < limit) {
        let mut m = *m;
        if let Tm::Pi(_, _, _, a, r, _) = sig {
            if member && m == Mult::One && !u.e.may_hold_linear(&u.e.eval_open(a)) {
                m = Mult::Many;
            }
            sig = r;
        }
        u.binders.push(Binder { name: x.to_string(), mult: m, span: u.e.binder_span(x), lambda: false, resource: None, field: None, part_of: None });
        t = b;
        n += 1;
    }
    let c = u.go(t);
    for lvl in (0..n).rev() {
        let mult = u.binders[lvl].mult;
        let k = count(&c, lvl);
        let bad = match mult {
            Mult::One => k != Count::One,
            Mult::Zero => k != Count::Zero,
            Mult::Many => false,
        };
        if bad && !u.reported {
            u.report(lvl, k, false);
        }
    }
    let meta = u.e.fn_meta.get(&did).cloned().unwrap_or_default();
    let mut seen = BTreeSet::new();
    for k in c.ghost {
        let (con, i, at) = u.ghost_reads[k];
        let span = at.unwrap_or(meta.span);
        if !seen.insert((span.start, span.end)) {
            continue;
        }
        let ci = &u.e.g.cons[con.0 as usize];
        let d = Diagnostic::error(
            "E0403",
            text!(
                "`{}` is a `ghost` field of `{}`: it may only appear in types and constraints, but `{}` reads it at runtime",
                field_named(&ci.fields[i].0),
                u.e.named_con(con),
                u.e.named_def(did)
            ),
            span,
        )
        .with_label(text!("read at runtime here"))
        .with_help(text!("remove `ghost` from the field if the value is needed at runtime"));
        u.e.err(d);
    }
}

fn head_is_meta(t: &Tm) -> bool {
    let h = t.head();
    matches!(h, Tm::Meta(_))
}

/// Does the closed term `t`, of declaration `did`, use a `ghost` value
/// where it would run (a `ghost` field read outside erased code), or break
/// a usage rule? Then it has no compiled form (§7.2): nothing is reported.
pub fn has_no_compiled_form(e: &mut Elab, did: DefId, t: &Tm) -> bool {
    let before = e.diags.len();
    let mut u = U { e, did, binders: Vec::new(), reported: false, copied_by: Default::default(), result_holds: Default::default(), ghost_reads: Vec::new(), matching: BTreeSet::new(), unused_in: Vec::new() };
    let c = u.go(t);
    let found = !c.ghost.is_empty() || u.reported;
    e.forget_diags(before);
    found
}
