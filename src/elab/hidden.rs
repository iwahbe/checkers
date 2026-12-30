//! Resources behind a type parameter a constructor hides (SPEC §8.4): `x~a`
//! of `enum An` with `An x : x~a`, whose type `An` doesn't say what `a` is.
//!
//! A field declared `own` may hold one: then every value of the type is a
//! resource (`hides_own`, read by `ty_lin`), and what a `match` takes out of
//! it may be one (`own_type_field`). Any other field may not: a constructor
//! given one there is E0401 (`check_hidden`).
//!
//! A cown can't hold a resource (§8.5): one made or held at a type that is
//! one is E0405, asked with those (`CownUse`).
//!
//! What a function's type parameter may be given is in `given.rs`.

use super::{eval, Cx, Elab};
use crate::core::{field_named, local_named, quote, show_marked, text::Text, Arrow, ConId, DefId, Elim, Env, Head, Mult, Name, Tm, TyId, Val};
use crate::diag::Diagnostic;
use crate::source::Span;
use std::rc::Rc;

/// A constructor given arguments, one of whose fields' types mentions a
/// type parameter it hides: asked once the types of the declaration it is
/// in are known.
#[derive(Clone)]
pub struct ConUse {
    pub con: ConId,
    pub cx: Cx,
    /// Its type's arguments, then its fields'.
    pub args: Vec<Tm>,
    /// Where each of its explicit fields' arguments is.
    pub spans: Vec<Span>,
    pub span: Span,
    pub owner: DefId,
    pub givens: Vec<super::tyeq::Given>,
    pub own_tyvars: Vec<usize>,
}

/// A cown made (`cown.new None s`) or held by a `when`: the type of what it
/// holds isn't a resource.
#[derive(Clone)]
pub struct CownUse {
    pub cx: Cx,
    /// What it holds, by type.
    pub ty: Tm,
    /// The value it is made with, unless a `when` holds it: a local that is
    /// a resource is reported there (`usage`).
    pub made: Option<Tm>,
    /// Made by `actor.new`.
    pub actor: bool,
    pub span: Span,
    pub owner: DefId,
    pub givens: Vec<super::tyeq::Given>,
    pub own_tyvars: Vec<usize>,
}

/// What is asked of a use once the types of the declaration it is in are
/// known.
#[derive(Clone)]
pub enum ResourceUse {
    Con(ConUse),
    Cown(CownUse),
    Call(super::given::CallUse),
}

impl Elab {
    /// The fields of `c`, by position, that the type of its field `k`
    /// mentions and that are types, type constructors or hold types: type
    /// parameters that the type of the constructor's values doesn't have.
    fn hidden_in(&self, c: ConId, k: usize) -> Vec<usize> {
        let fields = &self.g.cons[c.0 as usize].fields;
        let mut fv = std::collections::BTreeSet::new();
        crate::core::free_vars(&fields[k].3, 0, &mut fv);
        fv.into_iter()
            .filter_map(|i| k.checked_sub(1 + i))
            .filter(|j| {
                let ty = &fields[*j].3;
                crate::core::is_type_former(ty) || super::tycon_app(ty).is_some_and(|(id, _)| self.holds_types(id))
            })
            .collect()
    }

    /// Is field `k` of `c` declared `own` at a type parameter `c` hides
    /// (`x~own a`)? Then it may hold a resource, and so may each value of
    /// `c`'s type, for all its type says.
    pub fn hides_own(&self, c: ConId, k: usize) -> bool {
        self.g.cons[c.0 as usize].fields[k].1 == Mult::One && !self.hidden_in(c, k).is_empty()
    }

    /// Is field `j` of `c` a type parameter `c` hides that a field declared
    /// `own` mentions? A value whose type mentions it may be a resource.
    pub fn own_type_field(&self, c: ConId, j: usize) -> bool {
        let fields = &self.g.cons[c.0 as usize].fields;
        (j + 1..fields.len()).any(|k| fields[k].1 == Mult::One && self.hidden_in(c, k).contains(&j))
    }

    /// Does `v`, a stuck type, read a type parameter an `own` field hides
    /// (`r.a`, the type of `r.x`)?
    pub fn reads_own_type(&self, v: &Val) -> bool {
        matches!(v, Val::Neutral(_, sp) if sp.iter().any(|e| matches!(e, Elim::Field(c, j) if self.own_type_field(*c, *j))))
    }

    /// Note a use of the constructor `con`, given `args`, for
    /// `check_hidden`. `spans`: where the explicit ones are.
    pub fn note_con_use(&mut self, cx: &Cx, con: ConId, args: &[Rc<Tm>], spans: &[Span], span: Span) {
        let Some(owner) = self.cur_fn else { return };
        if self.in_spec > 0 || self.in_proof > 0 || self.in_erased > 0 || cx.type_pos {
            return;
        }
        let ci = &self.g.cons[con.0 as usize];
        // A class's dictionary is passed and found as one, never a value.
        if self.class_defs.contains_key(&ci.ty) || !(0..ci.fields.len()).any(|k| ci.fields[k].1 != Mult::Zero && !self.hidden_in(con, k).is_empty()) {
            return;
        }
        self.resource_uses.push(ResourceUse::Con(ConUse {
            con,
            cx: cx.clone(),
            args: args.iter().map(|a| (**a).clone()).collect(),
            spans: spans.to_vec(),
            span,
            owner,
            givens: self.givens.clone(),
            own_tyvars: self.own_tyvars.clone(),
        }));
    }

    /// Is `d` `cown.new` (`Some(false)`) or `actor.new` (`Some(true)`)?
    pub(super) fn makes_cown(&self, d: DefId) -> Option<bool> {
        let info = &self.g.defs[d.0 as usize];
        match (&*info.module, &*info.name) {
            ("std.cown", "new") => Some(false),
            ("std.actor", "new") => Some(true),
            _ => None,
        }
    }

    /// Note a call of `cown.new` or `actor.new`, given `args`.
    pub fn note_new_cown(&mut self, cx: &Cx, d: DefId, args: &[Rc<Tm>], span: Span) {
        let Some(actor) = self.makes_cown(d) else { return };
        if let [ty, v, ..] = args {
            self.note_cown(cx, (**ty).clone(), Some((**v).clone()), actor, span);
        }
    }

    /// Note a cown that holds a `ty`, for `check_hidden`.
    pub fn note_cown(&mut self, cx: &Cx, ty: Tm, made: Option<Tm>, actor: bool, span: Span) {
        let Some(owner) = self.cur_fn else { return };
        if self.in_spec > 0 || self.in_proof > 0 || self.in_erased > 0 || cx.type_pos {
            return;
        }
        let (givens, own_tyvars) = (self.givens.clone(), self.own_tyvars.clone());
        self.resource_uses.push(ResourceUse::Cown(CownUse { cx: cx.clone(), ty, made, actor, span, owner, givens, own_tyvars }));
    }

    fn check_cown_use(&mut self, u: &CownUse) {
        if u.made.as_ref().is_some_and(|v| self.holds_once(&u.cx, v, 0).is_some()) {
            return;
        }
        let ty = self.eval(&u.cx, &u.ty);
        let ty = self.rep_deep(u.cx.lvl(), &ty);
        let itself = self.linear_with(&ty, &[]);
        if !itself && !self.linear_with(&ty, &u.own_tyvars) {
            return;
        }
        let shown = self.show_resource(&u.cx, &ty);
        let what = if u.actor { text!("an actor's state") } else { text!("a cown") };
        let message = match (itself, u.made.is_some()) {
            (true, true) => text!("`{shown}` is the type of a resource, which can't be put in {what}"),
            (false, true) => text!("`{shown}` may be the type of a resource, since an `own` parameter's type mentions it, and a resource can't be put in {what}"),
            (true, false) => text!("this cown's contents are of type `{shown}`, a resource, which a cown can't hold"),
            (false, false) => {
                text!("this cown's contents are of type `{shown}`, which may be a resource, since an `own` parameter's type mentions it, and a cown can't hold one")
            }
        };
        let d = Diagnostic::error("E0405", message, u.span)
            .with_note(text!("a cown's handle can be shared, so nothing would make sure what it holds is closed"))
            .with_help(text!(
                "keep the resource with one owner, passing it on through calls, `{}` and `{}`; a cown may hold the rest of the state",
                self.std_named("std.future", "fork"),
                self.std_named("std.future", "join")
            ));
        let before = self.cur_fn.replace(u.owner);
        self.err(d);
        self.cur_fn = before;
    }

    /// Each constructor used in the declaration just checked: given a
    /// resource its type hides, E0401. Each cown: holding one, E0405.
    pub fn check_hidden(&mut self) {
        let (givens, own) = (std::mem::take(&mut self.givens), std::mem::take(&mut self.own_tyvars));
        for u in std::mem::take(&mut self.resource_uses) {
            match u {
                // Asked at the module's end (`check_given`).
                ResourceUse::Call(u) => self.call_uses.push(u),
                ResourceUse::Con(u) => {
                    self.givens = u.givens.clone();
                    self.check_con_use(&u);
                }
                ResourceUse::Cown(u) => {
                    self.givens = u.givens.clone();
                    self.check_cown_use(&u);
                }
            }
        }
        (self.givens, self.own_tyvars) = (givens, own);
    }

    fn check_con_use(&mut self, u: &ConUse) {
        let (con_ty, fields) = self.con_parts(u.con);
        let np = self.g.arity_ty(con_ty);
        let lvl = u.cx.lvl();
        let env: Vec<Val> = u.args.iter().map(|a| self.eval(&u.cx, a)).collect();
        if env.len() < np {
            return;
        }
        let built = self.rep_deep(lvl, &Val::TyCon(con_ty, env[..np].to_vec().into()));
        let mut found: Option<(usize, Val, bool)> = None;
        // A field not given yet is asked where it is given: the function's
        // parameter isn't `own`.
        for k in 0..fields.len().min(env.len() - np) {
            if fields[k].1 == Mult::Zero || self.hidden_in(u.con, k).is_empty() {
                continue;
            }
            let ty = eval(&self.g, &Env::from(env[..np + k].to_vec()), &fields[k].3);
            let ty = self.rep_deep(lvl, &ty);
            // A type that is a resource itself, and one only where an `own`
            // parameter's type is.
            let itself = self.linear_with(&ty, &[]);
            if self.surely_linear(&built, &[]) {
                return;
            }
            let hides = itself
                || (!super::part_of_plain_param(&u.cx, &u.args[np + k], lvl)
                    && u.own_tyvars.iter().any(|l| self.linear_with(&ty, &[*l]) && !self.surely_linear(&built, &[*l])));
            // The one a resource is given to, if it is known which: of
            // `An Yes f`, `f`, not the proof `Yes` that `f` is a `File`.
            let given = hides && self.holds_once(&u.cx, &u.args[np + k], 0).is_some();
            if given || hides && found.is_none() {
                found = Some((k, ty, itself));
            }
            if given {
                break;
            }
        }
        if let Some((k, ty, itself)) = found {
            self.report_hidden(u, k, &ty, itself);
        }
    }

    /// A constructor's type, and its fields.
    #[allow(clippy::type_complexity)]
    fn con_parts(&self, c: ConId) -> (TyId, Vec<(Name, Mult, crate::core::Icit, Tm)>) {
        let ci = &self.g.cons[c.0 as usize];
        (ci.ty, ci.fields.clone())
    }

    /// `val_linear`, where the type variables `own` may be resources.
    pub(super) fn linear_with(&mut self, ty: &Val, own: &[usize]) -> bool {
        let saved = std::mem::replace(&mut self.own_tyvars, own.to_vec());
        let r = self.val_linear(ty);
        self.own_tyvars = saved;
        r
    }

    /// Does a type say, whatever its variables but `own` are, that its
    /// values are resources? `val_linear` says that they may be.
    pub(super) fn surely_linear(&mut self, ty: &Val, own: &[usize]) -> bool {
        match self.force(ty) {
            Val::Pi(.., arrow) => arrow == Arrow::Once,
            Val::Neutral(Head::Var(l), _) => own.contains(&l),
            Val::TyCon(id, args) => {
                if self.is_owner(id) {
                    return false;
                }
                match self.ty_lin(id, &mut Vec::new()) {
                    super::Lin::Yes => true,
                    super::Lin::No => (0..args.len()).any(|k| self.type_param(id, k) && self.surely_linear(&args[k], own)),
                    // Decided by its arguments, if they are all known.
                    super::Lin::Depends => {
                        let mut fv = std::collections::BTreeSet::new();
                        let at = own.iter().max().map_or(0, |m| m + 1).max(self.locals_end(ty));
                        crate::core::free_vars(&quote(&self.g, at, ty), 0, &mut fv);
                        fv.is_empty() && self.linear_with(ty, own)
                    }
                }
            }
            _ => false,
        }
    }

    fn report_hidden(&mut self, u: &ConUse, k: usize, ty: &Val, itself: bool) {
        let (tid, fields) = self.con_parts(u.con);
        let nth = fields[..k].iter().filter(|f| f.2 == crate::core::Icit::Expl).count();
        let at = u.spans.get(nth).copied().unwrap_or(u.span);
        let (cname, tname, field) = (self.named_con(u.con), self.named_ty(tid), field_named(&fields[k].0));
        let shown = self.show_resource(&u.cx, ty);
        let (holds, label) = if itself {
            (text!("holds a resource here (`{shown}`)"), text!("this holds a resource"))
        } else {
            (text!("may hold a resource here (`{shown}`, from an `own` parameter's type)"), text!("this may hold a resource"))
        };
        let names: Vec<Name> =
            self.g.tys[tid.0 as usize].params.iter().map(|p| p.0.clone()).chain(fields[..k].iter().map(|f| f.0.clone())).collect();
        let declared = show_marked(&self.g, &names, &fields[k].3);
        let hidden = self.hidden_in(u.con, k).into_iter().map(|j| text!("`{}`", local_named(&fields[j].0))).collect::<Vec<Text>>();
        let which = super::and_list(&hidden);
        let mut d = Diagnostic::error(
            "E0401",
            text!("`{cname}`'s field `{field}` {holds}, but the type `{tname}` doesn't say so, so the value could be copied or dropped"),
            at,
        )
        .with_label(label)
        .with_help(text!("declare the field `{field}~own {declared}`; then every `{tname}` holds a resource, used exactly once"));
        if let Some(Some(sp)) = self.field_types_at.get(&u.con).and_then(|v| v.get(k)).copied() {
            let module = self.g.tys[tid.0 as usize].module.to_string();
            let is = if hidden.len() == 1 { text!("isn't a parameter") } else { text!("aren't parameters") };
            let label = text!("hidden here: {which} {is} of `{tname}`");
            d = if module == self.cur { d.with_secondary(sp, label) } else { d.with_secondary_in(module, sp, label) };
        }
        let before = self.cur_fn.replace(u.owner);
        self.err(d);
        self.cur_fn = before;
    }
}
