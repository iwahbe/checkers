//! What a value of a type can hold: the types of its parts, fields and
//! elements, however deep. A walk (`Holds`) says what it looks for; this
//! finds it, with a worklist rather than recursion, and never stops early
//! because the types went deep.
//!
//! A type can hold infinitely many types: `Nest a` with a field of type
//! `Nest (Option a)` holds `Nest (Option (Option a))` and so on. Where a
//! type constructor comes back inside itself at other arguments, what it
//! holds is read from its summary instead: what it holds at any arguments
//! (a hit, or which of its parameters it holds), found once, with its
//! parameters as variables. A summary that depends on more than its
//! parameters (a field's type computed from one, `pick n`, or a hit that
//! depends on a parameter) is unsure: the walk says so rather than guess.
//!
//! A type computed from a value isn't known either: a parameter's type
//! computed from another parameter (`x~ty b`), or a field's type computed
//! from an earlier field (`v~ty b`, `v~t`). A walk that needs to know what
//! such a type is says so (`Look::Unknown`), and the walk reports it with
//! the field it came from.

use super::*;
use std::collections::BTreeSet;

/// What a walk does at one type.
pub(super) enum Look {
    /// What the walk looks for.
    Hit,
    /// Nothing here, and nothing below.
    Leaf,
    /// A type headed by the variable at this level (`a`, `f a`): the walk
    /// records it, with the type.
    Var(usize),
    /// A type the walk doesn't look inside, for the caller to decide (an
    /// abstract type of another module, whose fields aren't seen): the walk
    /// records it, as `Var` at level `NEED`.
    Need,
    /// Look at these types.
    Parts(Vec<Val>),
    /// Look at the fields of this type constructor at these arguments.
    Fields(TyId, Vec<Val>),
    /// A type that isn't known: computed from a value (or, as
    /// `Val::Error`, from an earlier field's value, which a walk of a
    /// type's fields doesn't have).
    Unknown,
}

/// A walk over the types a value of a type holds.
pub(super) trait Holds {
    /// What to do at `t`, forced.
    fn look(&self, e: &Elab, t: &Val) -> Look;
    /// Whether field `k` of constructor `c` is held.
    fn field(&self, e: &Elab, c: ConId, k: usize) -> bool;
    /// Whether `look`'s `Hit` and `Leaf` depend only on a type's head, not
    /// on its arguments: then a summary can tell them with the type's
    /// parameters as variables.
    fn by_head(&self) -> bool;
}

/// The level `walk_holds` records a `Look::Need` type at.
pub(super) const NEED: usize = usize::MAX;

/// What a walk found.
pub(super) enum Found {
    /// Nothing it looks for.
    Nothing,
    /// A type it looks for.
    Hit(Val),
    /// A type holding types that can't all be known (see the module's
    /// comment): this one.
    Unsure(Val),
    /// A type that isn't known (`Look::Unknown`): this one, and the field
    /// of a declared type it is in whose type is computed from earlier
    /// fields, if it is in one.
    Unknown(Val, Option<Rc<Origin>>),
}

/// A field whose type is computed from earlier fields: the type whose
/// field it is (as the walk met it), its constructor and the field.
#[derive(Clone)]
pub(crate) struct Origin {
    pub ty: Val,
    pub con: ConId,
    pub field: usize,
}

/// What a type constructor holds at any arguments.
#[derive(Clone, Default, PartialEq)]
struct Summary {
    hit: bool,
    unsure: bool,
    /// It holds a type that isn't known (`Look::Unknown`).
    unknown: bool,
    /// The parameters whose arguments it holds.
    params: BTreeSet<usize>,
}

/// The type constructors a type is inside, innermost first.
struct Path {
    id: TyId,
    up: Option<Rc<Path>>,
}

fn on_path(p: &Option<Rc<Path>>, id: TyId) -> bool {
    let mut p = p.as_deref();
    while let Some(q) = p {
        if q.id == id {
            return true;
        }
        p = q.up.as_deref();
    }
    false
}

/// A type left to look at: the type constructors it is inside, and the
/// field it is in whose type is computed from earlier fields.
type Work = (Val, Option<Rc<Path>>, Option<Rc<Origin>>);

/// The summaries found so far, and those being found.
#[derive(Default)]
struct Summaries {
    found: HashMap<TyId, Summary>,
    done: HashSet<TyId>,
    finding: Vec<TyId>,
}

/// What one walk found: as `Found`, and the type variables and (finding a
/// summary) the parameters it met.
struct Walked {
    found: Found,
    vars: Vec<(usize, Val)>,
    params: BTreeSet<usize>,
}

impl Elab {
    /// What a value of type `ty` (at level `lvl`) holds, as walk `w` sees
    /// it: what it found, and the types headed by variables it met.
    pub(super) fn reach(&self, w: &dyn Holds, lvl: usize, ty: &Val) -> (Found, Vec<(usize, Val)>) {
        let mut sums = Summaries::default();
        let r = self.walk_holds(w, lvl, ty, None, &mut sums);
        (r.found, r.vars)
    }

    /// The walk: depth first, in the order of the parts and fields, so the
    /// first hit is the one a recursive walk would meet first. With
    /// `generic` (the number of a type constructor's parameters, which are
    /// the variables below it), finding a summary.
    fn walk_holds(&self, w: &dyn Holds, lvl: usize, ty: &Val, generic: Option<usize>, sums: &mut Summaries) -> Walked {
        let mut out = Walked { found: Found::Nothing, vars: Vec::new(), params: BTreeSet::new() };
        let mut seen: Vec<(TyId, Vec<Tm>)> = Vec::new();
        let mut work: Vec<Work> = vec![(ty.clone(), None, None)];
        let mentions = |t: &Val| {
            let mut free = BTreeSet::new();
            crate::core::free_vars(&quote(&self.g, lvl, t), 0, &mut free);
            !free.is_empty()
        };
        while let Some((written, path, origin)) = work.pop() {
            let t = self.force(&written);
            if let Some(n) = generic {
                match &t {
                    Val::Neutral(Head::Var(l), sp) if sp.is_empty() && *l < n => {
                        out.params.insert(*l);
                        continue;
                    }
                    // Computed from a parameter: what it is depends on the arguments.
                    Val::Neutral(..) if mentions(&t) => {
                        out.found = Found::Unsure(t);
                        return out;
                    }
                    _ => {}
                }
            }
            let look = w.look(self, &t);
            if generic.is_some() && !w.by_head() && matches!(look, Look::Hit | Look::Leaf) && mentions(&t) {
                out.found = Found::Unsure(t);
                return out;
            }
            match look {
                Look::Hit => {
                    out.found = Found::Hit(t);
                    return out;
                }
                Look::Leaf => {}
                // As written (`ty b`, `C.Name a`), not unfolded.
                Look::Unknown => {
                    out.found = Found::Unknown(written, origin.clone());
                    return out;
                }
                Look::Var(l) => {
                    out.vars.push((l, written));
                }
                // Finding a summary: what it would hold at other arguments
                // isn't known.
                Look::Need if generic.is_some() => {
                    out.found = Found::Unsure(t);
                    return out;
                }
                Look::Need => out.vars.push((NEED, written)),
                Look::Parts(ps) => work.extend(ps.into_iter().rev().map(|p| (p, path.clone(), origin.clone()))),
                Look::Fields(id, args) => {
                    let key: Vec<Tm> = args.iter().map(|a| quote(&self.g, lvl, a)).collect();
                    if seen.iter().any(|(i, k)| *i == id && k.len() == key.len() && k.iter().zip(&key).all(|(a, b)| tm_eq(a, b))) {
                        continue;
                    }
                    seen.push((id, key));
                    if on_path(&path, id) {
                        // Inside itself at other arguments: what it holds
                        // at any arguments.
                        let s = self.holds_summary(w, id, sums);
                        if s.hit || s.unknown {
                            out.found = match self.first_hit(w, lvl, &t, &origin) {
                                Some(f) => f,
                                None if s.hit => Found::Hit(t),
                                None => Found::Unsure(t),
                            };
                            return out;
                        }
                        if s.unsure {
                            out.found = Found::Unsure(t);
                            return out;
                        }
                        work.extend(s.params.iter().rev().filter_map(|k| args.get(*k)).map(|a| (a.clone(), path.clone(), origin.clone())));
                        continue;
                    }
                    let inner = Some(Rc::new(Path { id, up: path }));
                    let fields = self.field_types(w, &t, id, &args, &origin);
                    work.extend(fields.into_iter().rev().map(|(f, o)| (f, inner.clone(), o)));
                }
            }
        }
        out
    }

    /// What type constructor `id` holds at any arguments: its fields
    /// walked with its parameters as variables. Type constructors that
    /// hold each other are found together, by repeating until nothing
    /// changes (each summary only grows, so this ends).
    fn holds_summary(&self, w: &dyn Holds, id: TyId, sums: &mut Summaries) -> Summary {
        if sums.done.contains(&id) || sums.finding.contains(&id) {
            return sums.found.get(&id).cloned().unwrap_or_default();
        }
        let n = self.g.tys[id.0 as usize].params.len();
        let generic = Val::TyCon(id, (0..n).map(Val::var).collect::<Vec<_>>().into());
        sums.finding.push(id);
        loop {
            let r = self.walk_holds(w, n, &generic, Some(n), sums);
            let s = Summary {
                hit: matches!(r.found, Found::Hit(_)),
                unsure: matches!(r.found, Found::Unsure(_)),
                unknown: matches!(r.found, Found::Unknown(..)),
                params: r.params,
            };
            let before = sums.found.insert(id, s.clone());
            if before.as_ref() == Some(&s) {
                break;
            }
        }
        sums.finding.pop();
        if sums.finding.is_empty() {
            // Found from the others' summaries as they were: only the
            // outermost is final, the others are found again if needed.
            let s = sums.found.remove(&id).unwrap_or_default();
            sums.found.clear();
            sums.found.insert(id, s);
            sums.done.insert(id);
        }
        sums.found.get(&id).cloned().unwrap_or_default()
    }

    /// The types of the fields of `t` (type constructor `id` at `args`)
    /// that walk `w` looks at, in order, each with the field it is in whose
    /// type is computed from earlier fields: this one, if its type is,
    /// else `origin`. An earlier field's value isn't known here: it is
    /// `Val::Error`.
    fn field_types(&self, w: &dyn Holds, t: &Val, id: TyId, args: &[Val], origin: &Option<Rc<Origin>>) -> Vec<(Val, Option<Rc<Origin>>)> {
        let mut out = Vec::new();
        for c in self.g.tys[id.0 as usize].ctors.clone() {
            for (i, f) in self.g.cons[c.0 as usize].fields.iter().enumerate() {
                if !w.field(self, c, i) {
                    continue;
                }
                let mut env = args.to_vec();
                env.extend(std::iter::repeat_n(Val::Error, i));
                let mut free = BTreeSet::new();
                crate::core::free_vars(&f.3, 0, &mut free);
                // Its environment is the arguments, then the earlier fields.
                let from_fields = free.iter().any(|j| *j < i);
                let o = if from_fields { Some(Rc::new(Origin { ty: t.clone(), con: c, field: i })) } else { origin.clone() };
                out.push((eval(&self.g, &crate::core::Env::from(env), &f.3), o));
            }
        }
        out
    }

    /// The first hit or unknown type in `ty`, breadth first: a summary
    /// says there is one, at some finite depth, so this finds it even
    /// where the types held never end.
    fn first_hit(&self, w: &dyn Holds, lvl: usize, ty: &Val, origin: &Option<Rc<Origin>>) -> Option<Found> {
        let mut seen: Vec<(TyId, Vec<Tm>)> = Vec::new();
        let mut work = std::collections::VecDeque::from([(ty.clone(), origin.clone())]);
        while let Some((written, origin)) = work.pop_front() {
            let t = self.force(&written);
            match w.look(self, &t) {
                Look::Hit => return Some(Found::Hit(t)),
                Look::Unknown => return Some(Found::Unknown(written, origin.clone())),
                Look::Leaf | Look::Var(_) | Look::Need => {}
                Look::Parts(ps) => work.extend(ps.into_iter().map(|p| (p, origin.clone()))),
                Look::Fields(id, args) => {
                    let key: Vec<Tm> = args.iter().map(|a| quote(&self.g, lvl, a)).collect();
                    if seen.iter().any(|(i, k)| *i == id && k.len() == key.len() && k.iter().zip(&key).all(|(a, b)| tm_eq(a, b))) {
                        continue;
                    }
                    seen.push((id, key));
                    work.extend(self.field_types(w, &t, id, &args, &origin));
                }
            }
        }
        None
    }
}
