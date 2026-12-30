//! Classes and instances (#615). A class is desugared, before its module is
//! checked, into declarations the rest of the checker already knows:
//!
//! - a record of its functions (the *dictionary*), which only instances may
//!   build;
//! - for each function `f`, `fn f … : C a, …` reading it from the dictionary
//!   (its postconditions aren't checked there: each instance proves them);
//! - for each lemma, `lemma l … : C a, …`, assumed for every dictionary
//!   (each instance proves it).
//!
//! An instance `instance C (T a) : C2 a` becomes a function and a lemma per
//! member, with the class's signature at `T a`, and a function building the
//! dictionary from them. A clause `C t` in a signature is an implicit
//! parameter, the dictionary, which each use of the function gets by finding
//! the instance for `t`'s type (or a dictionary in scope).

use super::*;
use crate::syntax::token::Op;
use crate::syntax::ast::{Block, ClassMember, Constraint, Decl, DeclKind, Export, Expr, ExprKind, Ident, InstMember, PatKind, Pattern, Stmt};

/// Where a declaration of a desugared module came from.
#[derive(Clone, Debug, Default)]
pub enum Origin {
    #[default]
    Written,
    ClassRecord,
    /// A class's function, reading field `field` of the dictionary.
    ClassMethod,
    ClassLemma,
    /// A class's function's default (#338), checked once as generic code.
    ClassDefault,
    /// The check of the type an instance gives for its class's type, where
    /// it is written (`type_check`).
    InstType,
    /// The function building instance `inst`'s dictionary.
    InstDict(usize),
    /// A function or lemma of instance `inst`.
    InstMember(usize),
    /// A function or lemma the class leaves out (E0362, E0369, E0376): a
    /// value with an error's type, so its uses report nothing more.
    ClassLeftOut,
}

/// A copied default's reference to a class's function (#338): the index
/// into `Elab::default_refs` follows.
pub const DEFAULT_REF: &str = "$default_ref#";

/// The name of a class's default as checked in its class (#338), from the
/// class's and the function's: one no program can write.
pub fn default_fn_name(class: &str, f: &str) -> String {
    format!("{DEFAULT_FN}{class}.{f}")
}

const DEFAULT_FN: &str = "default ";

/// A function as a message names it: `f`, or a class's default as "the
/// default of `C.f`" (#338).
pub fn shown_fn(name: &Text) -> Text {
    // A default's name, marked or not, is no program's (`default_fn_name`).
    match crate::core::plain(name).strip_prefix(DEFAULT_FN) {
        Some(f) => text!("the default of `{}`", verbatim(f)),
        None => text!("`{name}`"),
    }
}

/// What names a class's default (#338): its module, class and function.
pub fn default_key(module: &str, class: &str, f: &str) -> String {
    format!("{module}.{class}.{f}")
}

/// A default an instance takes (#338): compiled as the instance's own
/// function, from the class's body.
#[derive(Clone, Debug)]
pub struct DefaultCopy {
    /// The default's `default_key`.
    pub key: String,
    /// The instance, as written after `instance` (`Shape Square`).
    pub inst: String,
    /// The class's name and module, and the instance's types as written
    /// (`Square`).
    pub class: String,
    pub module: String,
    pub at: String,
    /// The instance's header, where what the default does there is reported.
    pub header: Span,
    /// The function's name in the class.
    pub name: String,
    /// The class is another module's, and the default isn't `transparent`:
    /// the prover knows it by its signature, also in the instance's module.
    pub hidden: bool,
}

/// A default's copy's parts, as a diagnostic names them
/// (`Elab::default_named`).
pub struct DefaultNamed {
    pub name: Text,
    pub class: Text,
    pub inst: Text,
    pub at: Text,
}

/// A class, as declared: what its instances must supply.
#[derive(Clone)]
pub struct ClassDef {
    pub module: String,
    pub name: String,
    /// Its type parameters (several, #145).
    pub params: Vec<String>,
    pub members: Vec<ClassMember>,
    /// Its parameters' kinds, where its header gives them.
    pub kinds: Vec<Constraint>,
    pub tid: TyId,
    pub span: Span,
    /// Its types' clauses (#176): the type's field, the clause's class, and
    /// the field holding its dictionary.
    pub clauses: Vec<(usize, TyId, usize)>,
    /// The clauses on its parameters (#1272): the clause's class, the
    /// class's parameters it is applied to (their positions), and the field
    /// holding its dictionary.
    pub supers: Vec<(TyId, Vec<usize>, usize)>,
}

/// A class's function gives a type for each parameter and its result
/// (else E0362), no parameter of a function or lemma has the name of one
/// of the class's (else E0369), and none takes one of the class's
/// parameters at another kind than its own (else E0376, a type
/// constructor as `ghost Type`); instances leave out a member that doesn't.
fn member_ok(m: &ClassMember, cparams: &[String], ctors: &[CtorParam]) -> bool {
    if shadowed_param(m, cparams).is_some() || misheld_param(m, cparams, ctors).is_some() {
        return false;
    }
    match m {
        ClassMember::Fn { params, result, constraints, .. } => {
            let typed = |n: &str| constraints.iter().any(|c| matches!(c, Constraint::Typed { name, .. } if name.name == n));
            params.iter().all(|p| typed(&p.name)) && result.as_ref().is_some_and(|r| typed(&r.name))
        }
        ClassMember::Lemma { .. } | ClassMember::Type { .. } => true,
    }
}

/// A parameter (or the result) of a class's function or lemma with the name
/// of one of the class's parameters (E0369): in the member's signature the
/// name would mean both.
fn shadowed_param<'m>(m: &'m ClassMember, cparams: &[String]) -> Option<&'m Ident> {
    let pinned = pinned_params(m, cparams);
    let names: Vec<&Ident> = match m {
        ClassMember::Fn { params, result, .. } => params.iter().filter(|p| !pinned.contains(&p.name)).chain(result).collect(),
        ClassMember::Lemma { params, .. } => params.iter().filter(|p| !pinned.contains(&p.name)).collect(),
        ClassMember::Type { .. } => return None,
    };
    names.into_iter().find(|p| cparams.contains(&p.name))
}

/// A class's parameter that is a type constructor (M25): its name, how
/// many types it takes, and its widest application in the class's members,
/// if they apply it (its header may give its kind instead).
type CtorParam<'m> = (String, usize, Option<&'m Expr>);

/// The class's parameters that are type constructors: those its header
/// gives such a kind (`kinds`), and those its members apply to types (`f`
/// in `f a`).
fn constructor_params<'m>(kinds: &[Constraint], members: &'m [ClassMember], cparams: &[String]) -> Vec<CtorParam<'m>> {
    let mut out = Vec::new();
    for param in cparams {
        let mut best: Option<(usize, &Expr)> = None;
        for mem in members {
            let cs = match mem {
                ClassMember::Fn { constraints, .. } | ClassMember::Lemma { constraints, .. } => constraints,
                ClassMember::Type { .. } => continue,
            };
            for c in cs {
                let Constraint::Typed { ty, .. } = c else { continue };
                if let Some((n, e)) = widest_application(ty, param) {
                    if best.is_none_or(|(m, _)| n > m) {
                        best = Some((n, e));
                    }
                }
            }
        }
        let arity = header_kind(kinds, param).and_then(super::decls::kind_arity).unwrap_or_else(|| best.map_or(0, |(n, _)| n));
        if arity > 0 {
            out.push((param.clone(), arity, best.map(|(_, e)| e)));
        }
    }
    out
}

/// The kind a class's header gives its parameter `param`.
fn header_kind<'c>(kinds: &'c [Constraint], param: &str) -> Option<&'c Expr> {
    kinds.iter().find_map(|c| match c {
        Constraint::Typed { name, ty, .. } if name.name == param => Some(ty),
        _ => None,
    })
}

/// How many types the class's parameter `param` takes: 0 for a type.
fn param_arity(kinds: &[Constraint], members: &[ClassMember], param: &str) -> usize {
    constructor_params(kinds, members, &[param.to_string()]).first().map_or(0, |c| c.1)
}

/// A class's parameter a function or lemma takes explicitly at a kind
/// other than its own (E0376): a type constructor (`ctors`, with its
/// widest application) as `f~ghost Type`, or a `Type` as `t~ghost (Type
/// -> Type)`. The parameter, the kind written, and how many types the
/// class's parameter takes.
fn misheld_param<'m>(m: &'m ClassMember, cparams: &[String], ctors: &[CtorParam]) -> Option<(&'m Ident, &'m Expr, usize)> {
    let cs = match m {
        ClassMember::Fn { constraints, .. } | ClassMember::Lemma { constraints, .. } => constraints,
        ClassMember::Type { .. } => return None,
    };
    let pinned = pinned_params(m, cparams);
    cs.iter().find_map(|c| match c {
        Constraint::Typed { name, mult: ast::Mult::Ghost, ty, .. } if pinned.contains(&name.name) => {
            let arity = ctors.iter().find(|c| c.0 == name.name).map_or(0, |c| c.1);
            (super::decls::kind_arity(ty) != Some(arity)).then_some((name, ty, arity))
        }
        _ => None,
    })
}

/// The class's parameters a function or lemma takes explicitly: a
/// parameter with the name of one, `ghost` at a kind (`ghost Type`, `ghost
/// (Type -> Type)`), is that type or type constructor (#161). The
/// dictionary doesn't hold it: its field, and an instance's member, take
/// it as a `ghost` parameter, the instance's type there.
fn pinned_params(m: &ClassMember, cparams: &[String]) -> Vec<String> {
    let (params, cs) = match m {
        ClassMember::Fn { params, constraints, .. } | ClassMember::Lemma { params, constraints, .. } => (params, constraints),
        ClassMember::Type { .. } => return Vec::new(),
    };
    params.iter().filter(|p| cparams.contains(&p.name) && super::decls::ghost_kind(cs, &p.name).is_some()).map(|p| p.name.clone()).collect()
}

impl ClassDef {
    pub fn methods(&self) -> Vec<String> {
        self.members.iter().filter_map(|m| if let ClassMember::Fn { name, .. } = m { Some(name.name.clone()) } else { None }).collect()
    }

    /// Its types' names (#133).
    pub fn types(&self) -> Vec<String> {
        type_names(&self.members)
    }

    /// Where its functions start in the dictionary: after its types and
    /// their clauses' dictionaries (#133, #176).
    pub fn method_offset(&self) -> usize {
        self.types().len() + type_clauses(&self.members).len() + self.supers.len()
    }
}

/// The names of a class's types (#133).
fn type_names(members: &[ClassMember]) -> Vec<String> {
    members.iter().filter_map(|m| if let ClassMember::Type { name, .. } = m { Some(name.name.clone()) } else { None }).collect()
}

/// The class clauses on a class's types (`type Item : Ord Item`, #176),
/// in order: the type's name and the clause. A constraint is a clause when
/// it is a type constructor applied to arguments; anything else is a
/// predicate on the type's values.
fn type_clauses(members: &[ClassMember]) -> Vec<(String, &Expr)> {
    let mut out = Vec::new();
    for m in members {
        if let ClassMember::Type { name, constraints, .. } = m {
            for c in constraints {
                if let Constraint::Pred(e) = c {
                    if clause_on(e, &name.name) {
                        out.push((name.name.clone(), e));
                    }
                }
            }
        }
    }
    out
}

/// `D m …`: a clause on a class's parameters (#1272), a class applied to
/// them.
fn super_shape(c: &Expr, params: &[String]) -> bool {
    let mut args = 0;
    let mut f = c;
    while let ExprKind::App(g, a) = &f.kind {
        if !matches!(&a.kind, ExprKind::Var(v) if params.contains(v)) {
            return false;
        }
        args += 1;
        f = g;
    }
    args > 0 && module_name(f)
}

/// `C Name`: a clause on the class's type `Name` itself.
fn clause_on(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::App(f, a) if module_name(f) && matches!(&a.kind, ExprKind::Con(n) if n == name))
}

/// `C t …`: a type constructor applied to arguments.
fn is_clause_shape(e: &Expr) -> bool {
    let mut f = e;
    let mut n = 0;
    while let ExprKind::App(g, _) = &f.kind {
        f = g;
        n += 1;
    }
    n > 0 && module_name(f)
}

/// `T`, or `m.T` through a module's qualifier: a type's, a class's or a
/// constructor's name, by how it is written.
fn module_name(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Con(_) => true,
        ExprKind::Field(q, n) => matches!(q.kind, ExprKind::Var(_)) && n.name.starts_with(char::is_uppercase),
        _ => false,
    }
}

/// A class's type's predicates (#176): the name of its value (`u` of
/// `u~Unit`), if given, and the predicates.
fn type_preds(constraints: &[Constraint]) -> (Option<&Ident>, Vec<&Expr>) {
    let binder = constraints.iter().find_map(|c| if let Constraint::Typed { name, .. } = c { Some(name) } else { None });
    let preds = constraints
        .iter()
        .filter_map(|c| match c {
            Constraint::Pred(e) if !is_clause_shape(e) && !is_type_eq(e) => Some(e),
            Constraint::Named(_, e) => Some(e),
            _ => None,
        })
        .collect();
    (binder, preds)
}

/// A type equation between a class's types (§9.8): `A == B` with a side
/// that is a class's type, by how it is written (`Item`, `C.Item Part`).
fn is_type_eq(e: &Expr) -> bool {
    let ExprKind::Binary(crate::syntax::token::Op::EqEq, a, b) = &e.kind else { return false };
    let typeish = |x: &Expr| match &x.kind {
        ExprKind::Con(_) => true,
        ExprKind::App(f, _) => matches!(&f.kind, ExprKind::Field(q, _) if matches!(q.kind, ExprKind::Con(_))),
        _ => false,
    };
    typeish(a) || typeish(b)
}

/// The base types of a class's type (#360): the types of its predicates'
/// value other than the type itself (`u~Int`, `u~Nat`), which combine as a
/// parameter's typings do.
fn type_bases<'a>(name: &str, constraints: &'a [Constraint]) -> Vec<&'a Expr> {
    constraints
        .iter()
        .filter_map(|c| match c {
            Constraint::Typed { ty, .. } if !matches!(&ty.kind, ExprKind::Con(n) if n == name) => Some(ty),
            _ => None,
        })
        .collect()
}

/// The names `e` mentions.
fn vars_in(e: &Expr) -> Vec<String> {
    let out = std::cell::RefCell::new(Vec::new());
    let see = |n: &str, _: Span| {
        out.borrow_mut().push(n.to_string());
        None
    };
    let none = |_: &str, _: Span| None;
    let nq = |_: &str, _: &str, _: Span| None;
    Rewrite { var: &see, con: &none, qualified: &nq, bound: None }.expr(e, &[]);
    out.into_inner()
}

/// The calls in `e` of the functions named `fns` (`point x`, or
/// `Pointed.point x` through the class `class`), each after the calls in
/// its arguments: the function's name, the arguments and the call's span.
/// Names bound inside `e` aren't the class's functions.
fn calls_of<'e>(e: &'e Expr, fns: &[String], class: &str, bound: &mut Vec<String>, out: &mut Vec<(String, Vec<&'e Expr>, Span)>) {
    if let ExprKind::App(..) = &e.kind {
        let mut args = Vec::new();
        let mut h = e;
        while let ExprKind::App(f, a) = &h.kind {
            args.push(&**a);
            h = f;
        }
        args.reverse();
        let named = match &h.kind {
            ExprKind::Var(n) if !bound.contains(n) => Some(n),
            ExprKind::Field(q, f) if matches!(&q.kind, ExprKind::Con(c) if c == class) => Some(&f.name),
            _ => None,
        };
        let named = named.filter(|n| fns.contains(n));
        if named.is_none() {
            calls_of(h, fns, class, bound, out);
        }
        for a in &args {
            calls_of(a, fns, class, bound, out);
        }
        // After the calls in its arguments: the innermost first.
        if let Some(n) = named {
            out.push((n.clone(), args, e.span));
        }
        return;
    }
    let n = bound.len();
    match &e.kind {
        ExprKind::Tuple(xs) | ExprKind::List(xs) | ExprKind::Par(xs) => xs.iter().for_each(|x| calls_of(x, fns, class, bound, out)),
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            calls_of(a, fns, class, bound, out);
            calls_of(b, fns, class, bound, out);
        }
        ExprKind::Neg(a) | ExprKind::Field(a, _) | ExprKind::SectionL(_, a) | ExprKind::SectionR(_, a) => calls_of(a, fns, class, bound, out),
        ExprKind::If(a, b, c) => [a, b, c].iter().for_each(|x| calls_of(x, fns, class, bound, out)),
        ExprKind::Match(x, arms) => {
            calls_of(x, fns, class, bound, out);
            for arm in arms {
                pat_binds(&arm.pat, bound);
                arm.guard.iter().for_each(|g| calls_of(g, fns, class, bound, out));
                calls_of(&arm.body, fns, class, bound, out);
                bound.truncate(n);
            }
        }
        ExprKind::Lambda(ps, body) => {
            ps.iter().for_each(|p| pat_binds(p, bound));
            calls_of(body, fns, class, bound, out);
        }
        ExprKind::Block(blk) | ExprKind::Do(blk) => {
            for st in &blk.stmts {
                match st {
                    Stmt::Let(p, x) | Stmt::Bind(p, x) => {
                        calls_of(x, fns, class, bound, out);
                        pat_binds(p, bound);
                    }
                    Stmt::Have(x) | Stmt::Expr(x) | Stmt::Then(x) => calls_of(x, fns, class, bound, out),
                    _ => {}
                }
            }
            calls_of(&blk.result, fns, class, bound, out);
        }
        _ => {}
    }
    bound.truncate(n);
}

/// `text` without parentheses around all of it: `point x` for `(point x)`.
fn unparen(text: &str) -> String {
    let t = text.trim();
    if let Some(inner) = t.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        // `(a) (b)` isn't in one pair.
        let mut depth = 0i32;
        if inner.chars().all(|c| {
            depth += match c {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            depth >= 0
        }) {
            return unparen(inner);
        }
    }
    t.to_string()
}

/// Matches a class function's parameter's type `pat` against the type `ty`
/// of what is passed to it, binding `pat`'s type variables (not in
/// `fixed`) to the text of what they match: `a` in `x~a` to `b` for a
/// `y~b`. False where they don't match.
fn match_ty(pat: &Expr, ty: &Expr, fixed: &[String], text: &dyn Fn(&Expr) -> String, sub: &mut HashMap<String, String>) -> bool {
    match (&pat.kind, &ty.kind) {
        (ExprKind::Var(v), _) if !fixed.contains(v) => {
            let t = text(ty);
            let t = if t.contains(' ') && !t.starts_with('(') { format!("({t})") } else { t };
            sub.entry(v.clone()).or_insert_with(|| t.clone()) == &t
        }
        (ExprKind::Var(a), ExprKind::Var(b)) | (ExprKind::Con(a), ExprKind::Con(b)) => a == b,
        (ExprKind::App(f, a), ExprKind::App(g, b)) | (ExprKind::Arrow(_, f, a), ExprKind::Arrow(_, g, b)) => {
            match_ty(f, g, fixed, text, sub) && match_ty(a, b, fixed, text, sub)
        }
        (ExprKind::Tuple(xs), ExprKind::Tuple(ys)) => xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| match_ty(x, y, fixed, text, sub)),
        _ => false,
    }
}

/// The capitalized names `e` mentions: types, constructors.
fn cons_in(e: &Expr) -> Vec<String> {
    let out = std::cell::RefCell::new(Vec::new());
    let see = |n: &str, _: Span| {
        out.borrow_mut().push(n.to_string());
        None
    };
    let none = |_: &str, _: Span| None;
    let nq = |_: &str, _: &str, _: Span| None;
    Rewrite { var: &none, con: &see, qualified: &nq, bound: None }.expr(e, &[]);
    out.into_inner()
}

/// A class's type whose base types reach it again, through the class's
/// other types' base types (E0370): the type, and the path.
fn base_cycle(members: &[ClassMember], cparams: &[String]) -> Option<(String, Vec<String>, Span)> {
    let tnames = type_names(members);
    let edges: Vec<(String, Vec<String>, Span)> = members
        .iter()
        .filter_map(|m| match m {
            ClassMember::Type { name, constraints, .. } => {
                let bs = type_bases(&name.name, constraints);
                let span = bs.first().map(|b| b.span)?;
                let mut to: Vec<String> = Vec::new();
                for b in bs {
                    for n in vars_and_cons_in(b) {
                        if tnames.contains(&n) && !cparams.contains(&n) && !to.contains(&n) {
                            to.push(n);
                        }
                    }
                }
                Some((name.name.clone(), to, span))
            }
            _ => None,
        })
        .collect();
    for (start, _, span) in &edges {
        // Depth-first from `start`, back to it.
        let mut stack = vec![(start.clone(), vec![start.clone()])];
        let mut seen: Vec<String> = Vec::new();
        while let Some((n, path)) = stack.pop() {
            let Some((_, to, _)) = edges.iter().find(|(m, _, _)| *m == n) else { continue };
            for t in to {
                if t == start {
                    return Some((start.clone(), path.clone(), *span));
                }
                if !seen.contains(t) {
                    seen.push(t.clone());
                    let mut p = path.clone();
                    p.push(t.clone());
                    stack.push((t.clone(), p));
                }
            }
        }
    }
    None
}

/// The names (variables and constructors) `e` mentions.
fn vars_and_cons_in(e: &Expr) -> Vec<String> {
    let out = std::cell::RefCell::new(Vec::new());
    let see = |n: &str, _: Span| {
        out.borrow_mut().push(n.to_string());
        None
    };
    let nq = |_: &str, _: &str, _: Span| None;
    Rewrite { var: &see, con: &see, qualified: &nq, bound: None }.expr(e, &[]);
    out.into_inner()
}


/// An instance's dictionary's field holding a dictionary for one of its
/// class's types (#176): found as an implicit argument is.
pub const FIND_DICT: &str = "$find_dict";

/// As `FIND_DICT`, for a clause on a default the instance takes, which the
/// class's own check asks (`InstReq::taken`).
pub const FIND_TAKEN_DICT: &str = "$find_taken_dict";

/// What `Elab::default_decls` adds to a type default's key for the
/// declaration checking that it meets what the class asks of the type.
const MEETS: &str = " meets";

/// What a class asks of a type of its own that has a default (§9.8), as
/// asked of the default, in the class (`Elab::check_type_default`).
#[derive(Clone)]
pub struct TypeDefault {
    /// Its module, class and name (`default_key`).
    pub key: String,
    pub class: String,
    pub name: String,
    pub span: Span,
    /// The name of the value the base types and predicates are about.
    pub value: Option<String>,
    pub bases: Vec<Expr>,
    pub preds: Vec<Expr>,
    /// The class's other types these name that have defaults, each at its
    /// default (`relied_types`).
    pub relied: Vec<(String, Expr)>,
}

/// The dictionary's field holding the dictionary of a class's type's
/// `k`th clause (#176).
fn clause_field_name(name: &str, k: usize) -> String {
    format!("${name}#{k}")
}

/// Inside a class, its type `Name` is `C.Name a` (#133), `C.Name s h` for
/// a class of several parameters (#145).
fn assoc_use(class: &str, params: &[String], name: &str, s: Span) -> Expr {
    let mut e = Expr { kind: ExprKind::Field(Box::new(con(class, s)), ident(name, s)), span: s };
    for p in params {
        e = app(e, var(p, s));
    }
    e
}

/// Whether the class gives its type `name` a default.
fn has_default(members: &[ClassMember], name: &str) -> bool {
    members.iter().any(|m| matches!(m, ClassMember::Type { name: n, default: Some(_), .. } if n.name == name))
}

/// The class's types `e` names, and where.
fn class_types_in(members: &[ClassMember], e: &Expr) -> Vec<(String, Span)> {
    let names = type_names(members);
    let out = std::cell::RefCell::new(Vec::<(String, Span)>::new());
    let see = |n: &str, s: Span| {
        if names.iter().any(|t| t == n) {
            out.borrow_mut().push((n.to_string(), s));
        }
        None
    };
    let none = |_: &str, _: Span| None;
    let nq = |_: &str, _: &str, _: Span| None;
    Rewrite { var: &none, con: &see, qualified: &nq, bound: None }.expr(e, &[]);
    out.into_inner()
}

/// The class's types, each after those its default names, unless `given`:
/// one an instance gives has no default there. No default names itself,
/// through others or not (`circular_defaults`).
fn types_in_order<'a>(members: &'a [ClassMember], given: &dyn Fn(&str) -> bool) -> Vec<(&'a Ident, Option<&'a Expr>)> {
    let types: Vec<(&Ident, Option<&Expr>)> = members
        .iter()
        .filter_map(|m| match m {
            ClassMember::Type { name, default, .. } => Some((name, default.as_ref().filter(|_| !given(&name.name)))),
            _ => None,
        })
        .collect();
    let mut out: Vec<(&Ident, Option<&Expr>)> = Vec::new();
    // Those still to put out, the next last; again once what it names is out.
    let mut todo: Vec<(usize, bool)> = (0..types.len()).rev().map(|k| (k, false)).collect();
    let mut seen = vec![false; types.len()];
    while let Some((k, ready)) = todo.pop() {
        if ready {
            out.push(types[k]);
        } else if !std::mem::replace(&mut seen[k], true) {
            todo.push((k, true));
            let named = types[k].1.map(|d| class_types_in(members, d)).unwrap_or_default();
            todo.extend(named.iter().rev().filter_map(|(n, _)| types.iter().position(|(t, _)| t.name == *n)).map(|j| (j, false)));
        }
    }
    out
}

/// The defaults of the class's types that name themselves, through others or
/// not: each circle once, as the types on it in the order they are named,
/// from the first declared.
fn circular_defaults(members: &[ClassMember]) -> Vec<Vec<(String, Span)>> {
    let named: Vec<(&str, Vec<(String, Span)>)> = members
        .iter()
        .filter_map(|m| match m {
            ClassMember::Type { name, default: Some(d), .. } => Some((name.name.as_str(), class_types_in(members, d))),
            _ => None,
        })
        .collect();
    let mut on: HashSet<String> = HashSet::new();
    let mut out = Vec::new();
    for (start, _) in &named {
        if on.contains(*start) {
            continue;
        }
        // The shortest way from it back to it: how each was reached.
        let mut from: HashMap<&str, (&str, Span)> = HashMap::new();
        let mut todo = std::collections::VecDeque::from([*start]);
        while let Some(t) = todo.pop_front() {
            for (n, at) in named.iter().find(|(x, _)| *x == t).into_iter().flat_map(|(_, ns)| ns) {
                if !from.contains_key(n.as_str()) {
                    from.insert(n, (t, *at));
                    todo.push_back(n);
                }
            }
        }
        if !from.contains_key(start) {
            continue;
        }
        let mut circle = Vec::new();
        let mut t = *start;
        loop {
            let (by, at) = from[t];
            circle.push((by.to_string(), at));
            t = by;
            if t == *start {
                break;
            }
        }
        circle.reverse();
        on.extend(circle.iter().map(|(t, _)| t.clone()));
        out.push(circle);
    }
    out
}

/// The defaults of the class's types, each with the others' it names filled
/// in (`List Item` with `type Item = Int` is `List Int`). A type without one
/// is still named: in the class, any instance's.
fn filled_defaults(members: &[ClassMember]) -> Vec<(String, Expr)> {
    let mut out: Vec<(String, Expr)> = Vec::new();
    for (name, default) in types_in_order(members, &|_| false) {
        let Some(d) = default else { continue };
        let fill = |n: &str, _: Span| out.iter().find(|(t, _)| t == n).map(|(_, e)| e.clone());
        let none = |_: &str, _: Span| None;
        let nq = |_: &str, _: &str, _: Span| None;
        let filled = Rewrite { var: &none, con: &fill, qualified: &nq, bound: None }.expr(d, &[]);
        out.push((name.name.clone(), Expr { span: d.span, ..filled }));
    }
    out
}

/// The class's types with a default of their own that a function's
/// signature names (§9.8): its default is checked at those defaults, and
/// only an instance taking them takes it.
fn relied_defaults(members: &[ClassMember], constraints: &[Constraint]) -> Vec<(String, Expr)> {
    let named: Vec<String> = constraints
        .iter()
        .filter_map(|c| match c {
            Constraint::Typed { ty, .. } => Some(vars_and_cons_in(ty)),
            _ => None,
        })
        .flatten()
        .collect();
    filled_defaults(members).into_iter().filter(|(n, _)| named.contains(n)).collect()
}

/// The class's other types with a default of their own that what it asks of
/// its type `own` names (§9.8): `own`'s default is checked at those
/// defaults, and again at an instance taking it that gives one of them.
fn relied_types(members: &[ClassMember], own: &str, constraints: &[Constraint]) -> Vec<(String, Expr)> {
    let named: Vec<String> = constraints
        .iter()
        .flat_map(|c| match c {
            Constraint::Typed { ty: e, .. } | Constraint::Pred(e) | Constraint::Named(_, e) => vars_and_cons_in(e),
        })
        .collect();
    filled_defaults(members).into_iter().filter(|(n, _)| n != own && named.contains(n)).collect()
}

/// What a class asks of its type `own` that names it by value or by type
/// equation, each as `Elab::refills` keys it.
fn asked_parts<'a>(own: &str, constraints: &'a [Constraint]) -> Vec<(String, &'a Expr)> {
    let bases = type_bases(own, constraints).into_iter().enumerate().map(|(k, e)| (format!("base{k}"), e));
    let preds = type_preds(constraints).1.into_iter().enumerate().map(|(k, e)| (k.to_string(), e));
    let equations = constraints.iter().filter_map(|c| match c {
        Constraint::Pred(e) if is_type_eq(e) => Some((equation_part(e.span), e)),
        _ => None,
    });
    bases.chain(preds).chain(equations).collect()
}

/// The class's types other than `own` with a default of their own that `e`
/// names.
fn relied_in(members: &[ClassMember], own: &str, e: &Expr) -> Vec<String> {
    relied_types(members, own, std::slice::from_ref(&Constraint::Pred(e.clone()))).into_iter().map(|(n, _)| n).collect()
}

/// What a class asks of a default an instance takes, asked again with the
/// types it gives (§9.8): the class checked it at its other types' defaults.
#[derive(Clone, Debug, PartialEq)]
pub struct Refill {
    /// The type taking the class's default, and the types given that what
    /// is asked names (`` `Item` and `Unit` ``).
    pub own: Text,
    pub given: Text,
    /// Where the default is: its module and place.
    pub default: (String, Span),
}

impl Refill {
    /// `d`, an error in what is asked again, as one about the default.
    pub fn told(&self, d: &mut Diagnostic) {
        let own = &self.own;
        d.label = Some(text!("the class's default for `{own}` doesn't fit {} as given here", self.given));
        d.help = Some(text!("give `{own}` too: add `type {own} = …` with a type that fits"));
        d.secondary.push(crate::diag::Label { module: Some(self.default.0.clone()), span: self.default.1, text: text!("the class's default for `{own}`"), file: None });
    }
}

/// The key in `Elab::refills` of a type equation of the class's.
pub fn equation_part(at: Span) -> String {
    format!("=={}", at.start)
}

/// The dictionary's field holding the class's type `Name` (#133).
fn assoc_field_name(name: &str) -> String {
    format!("${name}")
}

/// A class of the module being checked, waiting for its record to be
/// registered: its name, parameters, members, name's span, and the clauses
/// on its parameters (#1272), and their kinds its header gives.
pub type PendingClass = (String, Vec<String>, Vec<ClassMember>, Span, Vec<Expr>, Vec<Constraint>);

/// A class of the module being checked, by name: its parameters, members,
/// name's span, and its parameters' kinds its header gives.
type LocalClass = (Vec<String>, Vec<ClassMember>, Span, Vec<Constraint>);

/// The head of an instance's type: its type constructor (`()` is `Unit`,
/// a tuple `Pair`, §9.5).
pub type HeadKey = TyId;

/// An instance's function with a signature of its own (#225): the class's
/// signature at the instance, which it must refine.
pub struct InstRefine {
    pub class: String,
    pub member: String,
    /// The class's name for the result, and its constraints at the
    /// instance (the instance's context first).
    pub result: Option<Ident>,
    pub constraints: Vec<Constraint>,
    /// Where the class declares the function: its module and place.
    pub declared: (String, Span),
}

/// An instance, once registered.
#[derive(Clone)]
pub struct InstInfo {
    pub class: TyId,
    /// The function building its dictionary.
    pub def: DefId,
    pub module: String,
    pub span: Span,
    /// How many type variables its head has (`List a`: 1).
    pub n_vars: usize,
    /// Its types, one for each of the class's parameters (#145).
    pub pats: Vec<InstPat>,
    /// Its context: a class and which of its variables (`Ord a`).
    pub context: Vec<(TyId, Vec<usize>)>,
    /// Its members by name (functions and lemmas).
    pub members: HashMap<String, DefId>,
    /// As written: `Ord (List a)`.
    pub text: String,
}

/// One of an instance's types: a type constructor applied to some of the
/// instance's variables (their positions), or one variable (#145).
#[derive(Clone, Debug)]
pub enum InstPat {
    Head(HeadKey, Vec<usize>),
    Var(usize),
}

/// What is known of a type an instance is asked for.
pub(super) enum Shape {
    /// A type constructor and its arguments.
    Known(HeadKey, Vec<Val>),
    /// Not known yet.
    Unknown,
    /// A type parameter, a function type: no instance's type constructor.
    Other,
}

/// An instance being desugared in this module (registered with its
/// dictionary function).
#[derive(Clone)]
pub struct PendingInst {
    pub class: Option<TyId>,
    pub class_name: String,
    /// Its types, one for each of the class's parameters (#145).
    pub heads: Vec<Expr>,
    /// Each type's type constructor, or `None` for a variable.
    pub head_names: Vec<Option<String>>,
    pub vars: Vec<String>,
    /// Its context: classes of its variables (`Display a`).
    pub context: Vec<(String, Vec<String>)>,
    pub span: Span,
    pub text: String,
    pub members: Vec<(String, usize)>,
}

/// Why a dictionary isn't found: there is none, or which one isn't decided
/// yet.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum NoDict {
    None,
    Unknown,
}

/// The dictionary whose fields' types are being elaborated: a class's. It
/// isn't in scope there, but the fields before are, and they are what it
/// holds: the class's types, and the clauses on them and on the class's
/// parameters.
#[derive(Clone, Copy)]
pub struct Holder {
    pub class: TyId,
    /// The level of its first field; the class's parameters are the locals
    /// from 0.
    pub fields: usize,
}

impl Holder {
    /// Its field `k`, at level `lvl`, if the field is in scope there.
    fn field(self, lvl: usize, k: usize) -> Option<Tm> {
        lvl.checked_sub(self.fields + k + 1).map(Tm::Var)
    }
}

/// A dictionary to find once the types are known: the meta standing for it.
#[derive(Clone)]
pub struct InstReq {
    pub meta: Val,
    pub class: TyId,
    /// The types it is for, one for each of the class's parameters.
    pub tys: Vec<Val>,
    pub lvl: usize,
    pub names: Names,
    /// As for `Inst`.
    pub described: Vec<usize>,
    pub span: Span,
    pub owner: Option<DefId>,
    pub in_spec: bool,
    /// In ghost code (a type, a specification, a proof), never compiled:
    /// there `Eq` holds of every type, as `==` there compares any values.
    pub ghost: bool,
    /// Dictionaries in scope: level, class, types.
    pub given: Vec<(usize, TyId, Vec<Val>)>,
    /// In the types of a class's dictionary's fields: that dictionary.
    pub holder: Option<Holder>,
    /// For a class's type, `C.Name` (#133): the dictionary is read for it.
    pub assoc: Option<String>,
    /// In an instance's signature: that instance, used if the type is
    /// never known (#146).
    pub fallback: Option<SigInst>,
    /// Where it is asked for, for a check of the instance found through a
    /// refinement alias (#226), in a specification as in a body.
    pub cx: Option<Cx>,
    /// For a type's header's clause (#385): the type.
    pub of_type: Option<TyId>,
    /// Asked in the signature of an instance's function or dictionary.
    pub instance_sig: Option<DefId>,
    /// An instance's dictionary's clause on its class's type (#176), made
    /// when asked for: it may be the instance's own, which is no call.
    pub delayed: bool,
    /// In an instance's dictionary, for a clause on the class's default for
    /// a type: found missing in the class, where it is reported.
    pub taken: bool,
    /// The definition whose use asks for it (`f` in `f x`), if any.
    pub used_by: Option<DefId>,
    /// In a proof or a type, or another use never compiled: such a use
    /// builds no dictionary; it uses the instance's functions `used_by`
    /// does, and relies on its lemmas only where that does (§9.8).
    pub logic: bool,
}

/// A dictionary found through a refinement alias (#226): the instance of
/// the type the alias stands for, checked at the end of the module to
/// give the alias's values wherever it returns the class's type.
#[derive(Clone)]
pub struct AliasDict {
    /// The unknown it was found for, if asked for by a use (not by an
    /// instance's context).
    pub meta: Option<MetaId>,
    pub cx: Cx,
    pub span: Span,
    pub owner: Option<DefId>,
    pub in_spec: bool,
    pub class: TyId,
    /// The types it is for, aliases kept, and which one is the alias.
    pub tys: Vec<Val>,
    pub pos: usize,
    /// The dictionary, at the context's level.
    pub dict: Tm,
    /// The instance's functions, by name.
    pub members: HashMap<String, DefId>,
}

/// The instance whose member's signature is being elaborated (#146): its
/// class, and for each of its types (#145) the type constructor (`None`
/// for a bare variable) and the variables.
#[derive(Clone)]
pub struct SigInst {
    pub class: TyId,
    pub heads: Vec<(Option<HeadKey>, Vec<String>)>,
}

/// `t` elaborated as a type (`()` is the unit type).
fn as_type(t: &Expr) -> Expr {
    let ty = ast::RefineTy { param: None, own: false, dom: t.clone(), arrow: None, preds: Vec::new() };
    Expr { kind: ExprKind::Refine(Box::new(ty)), span: t.span }
}

/// `e` with every span `s`: code from another module, shown at `s`.
fn respan(e: &Expr, s: Span) -> Expr {
    let go = |x: &Expr| Box::new(respan(x, s));
    let id = |i: &Ident| Ident { name: i.name.clone(), span: s };
    let kind = match &e.kind {
        ExprKind::Tuple(xs) => ExprKind::Tuple(xs.iter().map(|x| respan(x, s)).collect()),
        ExprKind::List(xs) => ExprKind::List(xs.iter().map(|x| respan(x, s)).collect()),
        ExprKind::Par(xs) => ExprKind::Par(xs.iter().map(|x| respan(x, s)).collect()),
        ExprKind::App(a, b) => ExprKind::App(go(a), go(b)),
        ExprKind::Binary(op, a, b) => ExprKind::Binary(*op, go(a), go(b)),
        ExprKind::Arrow(m, a, b) => ExprKind::Arrow(*m, go(a), go(b)),
        ExprKind::Index(a, b) => ExprKind::Index(go(a), go(b)),
        ExprKind::Neg(a) => ExprKind::Neg(go(a)),
        ExprKind::Own(a) => ExprKind::Own(go(a)),
        ExprKind::SectionL(op, a) => ExprKind::SectionL(*op, go(a)),
        ExprKind::SectionR(op, a) => ExprKind::SectionR(*op, go(a)),
        ExprKind::Field(a, f) => ExprKind::Field(go(a), id(f)),
        ExprKind::If(a, b, c) => ExprKind::If(go(a), go(b), go(c)),
        ExprKind::Lambda(ps, b) => ExprKind::Lambda(ps.clone(), go(b)),
        ExprKind::Match(x, arms) => ExprKind::Match(
            go(x),
            arms.iter()
                .map(|a| ast::Arm { pat: a.pat.clone(), guard: a.guard.as_ref().map(|g| respan(g, s)), body: respan(&a.body, s), span: s })
                .collect(),
        ),
        ExprKind::Refine(r) => ExprKind::Refine(Box::new(ast::RefineTy {
            param: r.param.as_ref().map(id),
            own: r.own,
            dom: respan(&r.dom, s),
            arrow: r.arrow.as_ref().map(|(n, t)| (n.as_ref().map(id), respan(t, s))),
            preds: r.preds.iter().map(|p| respan(p, s)).collect(),
        })),
        ExprKind::Forall(vs, cs) => ExprKind::Forall(vs.iter().map(id).collect(), respan_constraints(cs, s)),
        ExprKind::Template(t, ps) => ExprKind::Template(go(t), map_pieces(ps, |x| respan(x, s), Some(s))),
        k => k.clone(),
    };
    Expr { kind, span: s }
}

/// `e` with each span replaced by `at`'s (#338: a default's body, copied
/// into an instance).
fn map_expr_spans(e: &Expr, at: &mut dyn FnMut(Span) -> Span) -> Expr {
    let id = |i: &Ident, at: &mut dyn FnMut(Span) -> Span| Ident { name: i.name.clone(), span: at(i.span) };
    let span = at(e.span);
    let kind = match &e.kind {
        ExprKind::Tuple(xs) => ExprKind::Tuple(xs.iter().map(|x| map_expr_spans(x, at)).collect()),
        ExprKind::List(xs) => ExprKind::List(xs.iter().map(|x| map_expr_spans(x, at)).collect()),
        ExprKind::Par(xs) => ExprKind::Par(xs.iter().map(|x| map_expr_spans(x, at)).collect()),
        ExprKind::App(a, b) => ExprKind::App(Box::new(map_expr_spans(a, at)), Box::new(map_expr_spans(b, at))),
        ExprKind::Binary(op, a, b) => ExprKind::Binary(*op, Box::new(map_expr_spans(a, at)), Box::new(map_expr_spans(b, at))),
        ExprKind::Arrow(m, a, b) => ExprKind::Arrow(*m, Box::new(map_expr_spans(a, at)), Box::new(map_expr_spans(b, at))),
        ExprKind::Index(a, b) => ExprKind::Index(Box::new(map_expr_spans(a, at)), Box::new(map_expr_spans(b, at))),
        ExprKind::Neg(a) => ExprKind::Neg(Box::new(map_expr_spans(a, at))),
        ExprKind::Own(a) => ExprKind::Own(Box::new(map_expr_spans(a, at))),
        ExprKind::SectionL(op, a) => ExprKind::SectionL(*op, Box::new(map_expr_spans(a, at))),
        ExprKind::SectionR(op, a) => ExprKind::SectionR(*op, Box::new(map_expr_spans(a, at))),
        ExprKind::Field(a, f) => ExprKind::Field(Box::new(map_expr_spans(a, at)), id(f, at)),
        ExprKind::If(a, b, c) => ExprKind::If(Box::new(map_expr_spans(a, at)), Box::new(map_expr_spans(b, at)), Box::new(map_expr_spans(c, at))),
        ExprKind::Lambda(ps, b) => ExprKind::Lambda(ps.iter().map(|p| map_pat_spans(p, at)).collect(), Box::new(map_expr_spans(b, at))),
        ExprKind::Match(x, arms) => ExprKind::Match(
            Box::new(map_expr_spans(x, at)),
            arms.iter()
                .map(|a| ast::Arm {
                    pat: map_pat_spans(&a.pat, at),
                    guard: a.guard.as_ref().map(|g| map_expr_spans(g, at)),
                    body: map_expr_spans(&a.body, at),
                    span: at(a.span),
                })
                .collect(),
        ),
        ExprKind::Refine(r) => ExprKind::Refine(Box::new(ast::RefineTy {
            param: r.param.as_ref().map(|i| id(i, at)),
            own: r.own,
            dom: map_expr_spans(&r.dom, at),
            arrow: r.arrow.as_ref().map(|(n, t)| (n.as_ref().map(|i| id(i, at)), map_expr_spans(t, at))),
            preds: r.preds.iter().map(|p| map_expr_spans(p, at)).collect(),
        })),
        ExprKind::Forall(vs, cs) => ExprKind::Forall(
            vs.iter().map(|v| id(v, at)).collect(),
            cs.iter()
                .map(|c| match c {
                    Constraint::Typed { name, mult, kw, ty } => Constraint::Typed { name: id(name, at), mult: *mult, kw: *kw, ty: map_expr_spans(ty, at) },
                    Constraint::Pred(e) => Constraint::Pred(map_expr_spans(e, at)),
                    Constraint::Named(n, e) => Constraint::Named(id(n, at), map_expr_spans(e, at)),
                })
                .collect(),
        ),
        ExprKind::When(w) => ExprKind::When(ast::When {
            binds: w.binds.iter().map(|(n, e)| (id(n, at), map_expr_spans(e, at))).collect(),
            sched: id(&w.sched, at),
            body: map_block_spans(&w.body, at),
            span: at(w.span),
        }),
        ExprKind::Block(b) => ExprKind::Block(map_block_spans(b, at)),
        ExprKind::Do(b) => ExprKind::Do(map_block_spans(b, at)),
        ExprKind::Template(t, ps) => ExprKind::Template(
            Box::new(map_expr_spans(t, at)),
            ps.iter()
                .map(|p| match p {
                    ast::TemplatePiece::Text(t, sp) => ast::TemplatePiece::Text(t.clone(), at(*sp)),
                    ast::TemplatePiece::Hole { value, options, span } => ast::TemplatePiece::Hole {
                        value: value.as_ref().map(|v| map_expr_spans(v, at)),
                        options: options.iter().map(|o| map_expr_spans(o, at)).collect(),
                        span: at(*span),
                    },
                })
                .collect(),
        ),
        k => k.clone(),
    };
    Expr { kind, span }
}

fn map_pat_spans(p: &Pattern, at: &mut dyn FnMut(Span) -> Span) -> Pattern {
    let span = at(p.span);
    let kind = match &p.kind {
        PatKind::Con(c, ps) => PatKind::Con(Ident { name: c.name.clone(), span: at(c.span) }, ps.iter().map(|q| map_pat_spans(q, at)).collect()),
        PatKind::Tuple(ps) => PatKind::Tuple(ps.iter().map(|q| map_pat_spans(q, at)).collect()),
        PatKind::List(ps) => PatKind::List(ps.iter().map(|q| map_pat_spans(q, at)).collect()),
        PatKind::Or(ps) => PatKind::Or(ps.iter().map(|q| map_pat_spans(q, at)).collect()),
        PatKind::Cons(a, b) => PatKind::Cons(Box::new(map_pat_spans(a, at)), Box::new(map_pat_spans(b, at))),
        PatKind::Record(c, fs) => PatKind::Record(
            Ident { name: c.name.clone(), span: at(c.span) },
            fs.iter().map(|(f, q)| (Ident { name: f.name.clone(), span: at(f.span) }, map_pat_spans(q, at))).collect(),
        ),
        k => k.clone(),
    };
    Pattern { kind, span }
}

fn map_block_spans(b: &Block, at: &mut dyn FnMut(Span) -> Span) -> Block {
    let stmts = b
        .stmts
        .iter()
        .map(|s| match s {
            Stmt::Let(p, e) => Stmt::Let(map_pat_spans(p, at), map_expr_spans(e, at)),
            Stmt::Have(e) => Stmt::Have(map_expr_spans(e, at)),
            Stmt::HaveType(x, t) => Stmt::HaveType(Ident { name: x.name.clone(), span: at(x.span) }, map_expr_spans(t, at)),
            Stmt::Expr(e) => Stmt::Expr(map_expr_spans(e, at)),
            Stmt::Then(e) => Stmt::Then(map_expr_spans(e, at)),
            Stmt::Bind(p, e) => Stmt::Bind(map_pat_spans(p, at), map_expr_spans(e, at)),
            Stmt::GhostLet(x, e) => Stmt::GhostLet(Ident { name: x.name.clone(), span: at(x.span) }, map_expr_spans(e, at)),
        })
        .collect();
    Block { stmts, result: Box::new(map_expr_spans(&b.result, at)), span: at(b.span) }
}

/// A template's pieces with `f` applied to each expression in them, and
/// with every span `s` if given.
fn map_pieces(ps: &[ast::TemplatePiece], mut f: impl FnMut(&Expr) -> Expr, s: Option<Span>) -> Vec<ast::TemplatePiece> {
    ps.iter()
        .map(|p| match p {
            ast::TemplatePiece::Text(t, sp) => ast::TemplatePiece::Text(t.clone(), s.unwrap_or(*sp)),
            ast::TemplatePiece::Hole { value, options, span } => ast::TemplatePiece::Hole {
                value: value.as_ref().map(&mut f),
                options: options.iter().map(&mut f).collect(),
                span: s.unwrap_or(*span),
            },
        })
        .collect()
}

fn respan_constraints(cs: &[Constraint], s: Span) -> Vec<Constraint> {
    cs.iter()
        .map(|c| match c {
            Constraint::Typed { name, mult, ty, .. } => Constraint::Typed { name: Ident { name: name.name.clone(), span: s }, mult: *mult, kw: Span::empty_at(s.start), ty: respan(ty, s) },
            Constraint::Pred(e) => Constraint::Pred(respan(e, s)),
            Constraint::Named(n, e) => Constraint::Named(Ident { name: n.name.clone(), span: s }, respan(e, s)),
        })
        .collect()
}

/// A type as an argument: in parentheses if it is of several words.
fn parens(s: &Text) -> Text {
    if s.contains(' ') { text!("({s})") } else { s.clone() }
}

/// "`a` and `b`", "`a`, `b` and `c`" (or "or").
fn joined(xs: &[Text], conj: &'static str) -> Text {
    match xs.split_last() {
        Some((last, rest)) if !rest.is_empty() => text!("`{}` {} `{last}`", rest.joined("`, `"), wording(conj)),
        Some((last, _)) => text!("`{last}`"),
        None => Text::new(),
    }
}

pub(super) fn count(n: usize, what: &'static str) -> Text {
    let what = wording(what);
    if n == 1 {
        text!("1 {what}")
    } else {
        text!("{n} {what}s")
    }
}

/// The most arguments `param` is applied to in `e` (its kind's arity, M25).
pub(crate) fn applied_arity(e: &Expr, param: &str) -> usize {
    widest_application(e, param).map_or(0, |(n, _)| n)
}

/// The application of `param` in `e` to the most arguments, the first of
/// those, and how many it is applied to.
fn widest_application<'e>(e: &'e Expr, param: &str) -> Option<(usize, &'e Expr)> {
    let mut best = None;
    fn go<'e>(e: &'e Expr, param: &str, best: &mut Option<(usize, &'e Expr)>) {
        if let ExprKind::App(..) = &e.kind {
            let mut n = 0;
            let mut h = e;
            while let ExprKind::App(f, a) = &h.kind {
                go(a, param, best);
                n += 1;
                h = f;
            }
            if matches!(&h.kind, ExprKind::Var(v) if v == param) && best.is_none_or(|(m, _)| n > m) {
                *best = Some((n, e));
            }
            return;
        }
        match &e.kind {
            ExprKind::Arrow(_, a, b) | ExprKind::Binary(_, a, b) => {
                go(a, param, best);
                go(b, param, best);
            }
            ExprKind::Tuple(xs) | ExprKind::List(xs) => xs.iter().for_each(|x| go(x, param, best)),
            ExprKind::Refine(r) => r.types().into_iter().for_each(|t| go(t, param, best)),
            _ => {}
        }
    }
    go(e, param, &mut best);
    best
}

/// The type variables of a class function's types, in order: `a` and `b`
/// of `fn map g xs : g~(a -> b), xs~f a`. Not `params`, the names bound
/// there (the class's parameters, the function's own: `n` of `r~Box n`),
/// nor a value in scope (`twice` of `r~Box (twice n)`), as for any
/// signature. A refined function type's parameter is bound in its result's
/// type.
fn method_vars(tys: &[&Expr], params: &[String], is_value: &dyn Fn(&str) -> bool, out: &mut Vec<String>) {
    fn go(e: &Expr, param: &[String], is_value: &dyn Fn(&str) -> bool, out: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Var(v) if !param.contains(v) && !out.contains(v) && !is_value(v) => out.push(v.clone()),
            ExprKind::App(a, b) | ExprKind::Arrow(_, a, b) | ExprKind::Binary(_, a, b) => {
                go(a, param, is_value, out);
                go(b, param, is_value, out);
            }
            ExprKind::Tuple(xs) | ExprKind::List(xs) => xs.iter().for_each(|x| go(x, param, is_value, out)),
            ExprKind::Refine(r) => {
                go(&r.dom, param, is_value, out);
                if let Some((_, t)) = &r.arrow {
                    let mut inner = param.to_vec();
                    inner.extend(r.param.iter().map(|p| p.name.clone()));
                    go(t, &inner, is_value, out);
                }
            }
            _ => {}
        }
    }
    for t in tys {
        go(t, params, is_value, out);
    }
}

/// The class function's own type variables that would be captured by the
/// instance's names (its parameters, or its type's variables), each given a
/// fresh name: `b` in `g~(a -> b)` when the instance names a parameter `b`.
fn hygiene(cs: &[Constraint], params: &[String], is_value: &dyn Fn(&str) -> bool, taken: &[String]) -> HashMap<String, String> {
    let tys: Vec<&Expr> = cs
        .iter()
        .filter_map(|c| match c {
            Constraint::Typed { ty, .. } => Some(ty),
            _ => None,
        })
        .collect();
    // The names it types are its parameters and result, not variables.
    let mut bound = params.to_vec();
    bound.extend(cs.iter().filter_map(|c| match c {
        Constraint::Typed { name, .. } => Some(name.name.clone()),
        _ => None,
    }));
    let mut own = Vec::new();
    method_vars(&tys, &bound, is_value, &mut own);
    let mut map = HashMap::new();
    for v in own.iter().filter(|v| taken.contains(v)) {
        let mut k = 1;
        let fresh = loop {
            let n = format!("{v}{k}");
            if !taken.contains(&n) && !own.contains(&n) {
                break n;
            }
            k += 1;
        };
        map.insert(v.clone(), fresh);
    }
    map
}

fn ident(name: &str, span: Span) -> Ident {
    Ident { name: name.to_string(), span }
}

fn var(name: &str, span: Span) -> Expr {
    Expr { kind: ExprKind::Var(name.to_string()), span }
}

fn con(name: &str, span: Span) -> Expr {
    Expr { kind: ExprKind::Con(name.to_string()), span }
}

fn app(f: Expr, a: Expr) -> Expr {
    let span = f.span;
    Expr { kind: ExprKind::App(Box::new(f), Box::new(a)), span }
}

/// An instance's member's parameters, each one that is the class's
/// (#161) with the instance's type for it: one written `_` is named, by the
/// class's name for it unless another parameter has that name, so that its
/// type can be given.
fn pinned_named(iparams: &[Ident], params: &[Ident], skip: &[usize], subst_ty: &dyn Fn(&str) -> Expr) -> (Vec<Ident>, Vec<(Ident, Expr)>) {
    let mut all = iparams.to_vec();
    let mut pinned = Vec::new();
    for &k in skip {
        if all[k].name == "_" {
            let base = params[k].name.clone();
            let mut name = base.clone();
            let mut n = 1;
            while all.iter().any(|p| p.name == name) {
                name = format!("{base}{n}");
                n += 1;
            }
            all[k].name = name;
        }
        pinned.push((all[k].clone(), subst_ty(&params[k].name)));
    }
    (all, pinned)
}

impl Elab {
    /// Whether `n`, in a type written in this module, is a value (a
    /// function, a constant) rather than a type variable: declared in it,
    /// imported, or a name generated for one.
    fn names_value(&self, n: &str) -> bool {
        n.starts_with('$') || self.local_names.contains_key(n) || self.resolve(n, false).is_some() || self.qualifier(n).is_some()
    }

    /// An instance's member's parameters that are the class's (#161):
    /// each `name~ghost K` and `name == T`, `K` its kind in the class
    /// (`kinds`) and `T` the instance's type for it. A use passes the
    /// instance's type there, as its own body does.
    fn pinned_constraints(&mut self, pinned: &[(Ident, Expr)], kinds: &[Expr]) -> Vec<Constraint> {
        let mut out = Vec::new();
        for ((p, ty), kind) in pinned.iter().zip(kinds) {
            let n = &p.name;
            let s = self.synthetic_span(p.span);
            out.push(Constraint::Typed { name: ident(n, s), mult: ast::Mult::Ghost, kw: Span::empty_at(s.start), ty: respan(kind, s) });
            let text = format!("{n} == {}", self.src_text(ty.span));
            self.text_override.insert((self.cur.clone(), s.start, s.end), text);
            let eq = Expr { kind: ExprKind::Binary(Op::EqEq, Box::new(var(n, s)), Box::new(respan(ty, s))), span: s };
            out.push(Constraint::Pred(eq));
        }
        out
    }
}

/// The kinds the class's member takes its class's parameters at (#161),
/// those at `skip` among its `params`.
fn pinned_kinds(cs: &[Constraint], params: &[Ident], skip: &[usize]) -> Vec<Expr> {
    skip.iter().map(|k| super::decls::ghost_kind(cs, &params[*k].name).cloned().unwrap_or_else(|| con("Type", params[*k].span))).collect()
}

/// `blk` with `let name = ty` first, for each of a class's parameters an
/// instance's member names (#161) that is a `Type` (`kinds`): there, it is
/// the instance's type.
fn with_types(blk: &Block, types: &[(String, Expr)], kinds: &[Expr]) -> Block {
    let mut stmts: Vec<Stmt> = types
        .iter()
        .zip(kinds)
        // A type constructor (`f~ghost (Type -> Type)`) is the parameter
        // itself, which its equation `f == Option` makes the instance's.
        .filter(|((n, _), kind)| n != "_" && super::decls::kind_arity(kind) == Some(0))
        // Elaborated as a type: `Ascii` is the type, not its record's constructor.
        // `ghost`, as the class's parameter is.
        .map(|((n, ty), _)| {
            let as_type = ast::RefineTy { param: None, own: false, dom: ty.clone(), arrow: None, preds: Vec::new() };
            Stmt::GhostLet(ident(n, ty.span), Expr { kind: ExprKind::Refine(Box::new(as_type)), span: ty.span })
        })
        .collect();
    if stmts.is_empty() {
        return blk.clone();
    }
    stmts.extend(blk.stmts.iter().cloned());
    Block { stmts, result: blk.result.clone(), span: blk.span }
}

/// Drop the parameters at `skip` from a member's, and the class's
/// constraints giving them types (#161).
fn without<T: Clone>(xs: &[T], skip: &[usize]) -> Vec<T> {
    xs.iter().enumerate().filter(|(k, _)| !skip.contains(k)).map(|(_, x)| x.clone()).collect()
}

fn untyped(cs: &[Constraint], names: &[String]) -> Vec<Constraint> {
    cs.iter().filter(|c| !matches!(c, Constraint::Typed { name, .. } if names.contains(&name.name))).cloned().collect()
}

fn block(e: Expr) -> Block {
    let span = e.span;
    Block { stmts: Vec::new(), result: Box::new(e), span }
}

/// The names a pattern binds.
pub(super) fn pat_binds(p: &Pattern, out: &mut Vec<String>) {
    match &p.kind {
        PatKind::Var(n) => out.push(n.clone()),
        PatKind::Con(_, ps) | PatKind::Tuple(ps) | PatKind::List(ps) | PatKind::Or(ps) => ps.iter().for_each(|q| pat_binds(q, out)),
        PatKind::Cons(a, b) => {
            pat_binds(a, out);
            pat_binds(b, out);
        }
        PatKind::Record(_, fs) => fs.iter().for_each(|(_, q)| pat_binds(q, out)),
        _ => {}
    }
}

/// A rewrite of the free names of an expression: `Var`s, `Con`s and
/// qualified names (`m.x`), respecting what lambdas, `match`, `let` and
/// `forall` bind.
/// A default's text (`text`, from `start`) at an instance: each of the
/// class's parameters replaced by the instance's type (`heads`),
/// parenthesized where it is applied or an argument (`List (Box b)`).
fn default_text(text: &str, start: u32, e: &Expr, heads: &HashMap<String, String>) -> String {
    fn walk(e: &Expr, arg: bool, heads: &HashMap<String, String>, out: &mut Vec<(Span, String)>) {
        match &e.kind {
            ExprKind::Var(n) | ExprKind::Con(n) => {
                if let Some(h) = heads.get(n) {
                    let simple = !h.contains(char::is_whitespace) || h.starts_with('(') && h.ends_with(')');
                    out.push((e.span, if arg && !simple { format!("({h})") } else { h.clone() }));
                }
            }
            ExprKind::App(f, x) => {
                walk(f, true, heads, out);
                walk(x, true, heads, out);
            }
            ExprKind::Arrow(_, a, b) => {
                walk(a, true, heads, out);
                walk(b, false, heads, out);
            }
            ExprKind::Tuple(xs) | ExprKind::List(xs) | ExprKind::Par(xs) => xs.iter().for_each(|x| walk(x, false, heads, out)),
            _ => {}
        }
    }
    let mut subs = Vec::new();
    walk(e, false, heads, &mut subs);
    subs.sort_by_key(|(s, _)| s.start);
    let mut out = String::new();
    let mut at = 0;
    for (s, h) in subs {
        let (a, b) = ((s.start - start) as usize, (s.end - start) as usize);
        if a < at || b > text.len() {
            continue;
        }
        out.push_str(&text[at..a]);
        out.push_str(&h);
        at = b;
    }
    out.push_str(&text[at..]);
    out
}

/// `text`, an expression or a type as written, with each free use of a
/// name that `names` gives a value replaced by that value (the last entry
/// for a name winning), and each name `text` binds named as `rebind` names
/// it, else as it is written, unless that is a name a value or `avoid` has
/// (or, renamed, another of `text`'s): then numbered (`x1`), as no name
/// there is. What `text` binds never takes a name a value means (`(x~a,
/// contains xs x)`, with `x` for `xs`, is `(x1~a, contains x x1)`), nor
/// one of `avoid` (the locals a message refers to). A name `text` binds is
/// never replaced by a value, even if `names` gives one of its name. Word
/// by word (`rename_each_word`) where `text` doesn't parse.
pub(crate) fn subst_text(text: &str, names: &[(String, String)], rebind: &[(String, String)], avoid: &[&str]) -> String {
    // A name marked in it (a declaration, `Elab::text_kept`) is one word,
    // never replaced: a name of the same case while parsed, then put back.
    // A local marked in it (`Marked::Local`) is a word of the text, replaced
    // and renamed as one; each local the result names is marked again.
    if text.contains('\u{1}') {
        let taken = |w: &str| text.contains(w) || names.iter().chain(rebind).any(|(k, v)| k.contains(w) || v.contains(w)) || avoid.iter().any(|a| a.contains(w));
        let stem = (0..).map(|k| format!("arked{k}_")).find(|s| !taken(s)).expect("a free name");
        let mut marks: Vec<(String, String)> = Vec::new();
        let words = crate::core::unmark(text, &mut |m, n| {
            if m == crate::core::Marked::Local {
                return n.to_string();
            }
            let case = if n.starts_with(char::is_uppercase) { 'M' } else { 'm' };
            let word = format!("{case}{stem}{}_", marks.len());
            marks.push((word.clone(), crate::core::mark(m, n).to_string()));
            word
        });
        let mut out = subst_words(&words, names, rebind, avoid, Some(&stem));
        for (word, mark) in marks.iter().rev() {
            out = out.replace(word, mark);
        }
        return out;
    }
    subst_words(text, names, rebind, avoid, None)
}

/// `subst_text` on a text without marks. With `marked`, the text stood for
/// a marked one, whose marked names are words with `marked` in them: each
/// other name it binds or uses free and isn't given a value is a local,
/// marked as one (`Marked::Local`).
fn subst_words(text: &str, names: &[(String, String)], rebind: &[(String, String)], avoid: &[&str], marked: Option<&str>) -> String {
    let local = |n: &str| match marked {
        Some(stem) if !n.contains(stem) => crate::core::mark(crate::core::Marked::Local, n).to_string(),
        _ => n.to_string(),
    };
    let Some((e, off)) = parse_text(text) else {
        let all: Vec<(String, String)> = names.iter().chain(rebind).cloned().collect();
        return crate::core::rename_each_word(text, &all);
    };
    let free = std::cell::RefCell::new(Vec::new());
    let bound = std::cell::RefCell::new(Vec::new());
    // A use or a binding, where its name is written as it is.
    let at = |n: &str, sp: Span| {
        let (a, b) = ((sp.start as usize).checked_sub(off)?, (sp.end as usize).checked_sub(off)?);
        (text.get(a..b) == Some(n)).then_some((a, b, n.to_string()))
    };
    let see = |n: &str, sp: Span| {
        free.borrow_mut().extend(at(n, sp));
        None
    };
    let binds = |n: &str, sp: Span| bound.borrow_mut().extend(at(n, sp));
    let none = |_: &str, _: Span| None;
    let nq = |_: &str, _: &str, _: Span| None;
    Rewrite { var: &see, con: &none, qualified: &nq, bound: Some(&binds) }.expr(&e, &[]);
    let words = |t: &str| -> Vec<String> {
        crate::core::unmark(t, &mut |_, n| n.to_string()).split(|c: char| !c.is_alphanumeric() && c != '_' && c != '\'').filter(|w| !w.is_empty()).map(str::to_string).collect()
    };
    let used: std::collections::BTreeSet<String> = names.iter().flat_map(|(_, v)| words(v)).chain(avoid.iter().map(|a| a.to_string())).collect();
    let own = words(text);
    let mut taken: std::collections::BTreeSet<String> = used.iter().cloned().chain(own.iter().cloned()).collect();
    let mut renamed: HashMap<String, String> = HashMap::new();
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    for (a, b, n) in bound.into_inner() {
        if !renamed.contains_key(&n) {
            let want = rebind.iter().rev().find(|(k, _)| *k == n).map_or(n.clone(), |(_, x)| x.clone());
            let chosen = renamed.values().any(|r| *r == want);
            let r = if !used.contains(&want) && (want == n || !own.contains(&want)) && !chosen {
                want
            } else {
                (1..).map(|k| format!("{want}{k}")).find(|r| !taken.contains(r)).expect("a free name")
            };
            taken.insert(r.clone());
            renamed.insert(n.clone(), r);
        }
        if renamed[&n] != n || marked.is_some() {
            edits.push((a, b, local(&renamed[&n])));
        }
    }
    for (a, b, n) in free.into_inner() {
        match names.iter().rev().find(|(k, _)| *k == n) {
            Some((_, v)) => edits.push((a, b, v.clone())),
            None if marked.is_some() => edits.push((a, b, local(&n))),
            None => {}
        }
    }
    edits.sort_by_key(|e| e.0);
    edits.dedup_by_key(|e| e.0);
    let mut out = String::with_capacity(text.len());
    let mut done = 0;
    for (a, b, r) in edits {
        if a < done {
            continue;
        }
        out.push_str(&text[done..a]);
        out.push_str(&r);
        done = b;
    }
    out.push_str(&text[done..]);
    out
}

/// `text` parsed, as an expression or else as a type, and the offset of
/// its first byte in the spans of what is parsed.
fn parse_text(text: &str) -> Option<(Expr, usize)> {
    let parsed = |pre: &str, post: &str| {
        let (m, diags) = crate::syntax::parse_module(&format!("{pre}{text}{post}"));
        if !diags.is_empty() {
            return None;
        }
        match m.decls.into_iter().next().map(|d| d.kind) {
            Some(DeclKind::Lemma { ensures, .. }) => Some(ensures),
            Some(DeclKind::Fn { mut constraints, .. }) => match constraints.pop() {
                Some(Constraint::Typed { ty, .. }) if constraints.is_empty() => Some(ty),
                _ => None,
            },
            _ => None,
        }
    };
    const EXPR: &str = "module m\nlemma l\n    ensures ";
    const TYPE: &str = "module m\nfn f x : x~";
    parsed(EXPR, "\n").map(|e| (e, EXPR.len())).or_else(|| parsed(TYPE, "\n    x\n").map(|e| (e, TYPE.len())))
}

/// Told of a name an expression binds, or a use of one, and where it is.
type SeeBound<'a> = &'a dyn Fn(&str, Span);

struct Rewrite<'a> {
    var: &'a dyn Fn(&str, Span) -> Option<Expr>,
    con: &'a dyn Fn(&str, Span) -> Option<Expr>,
    qualified: &'a dyn Fn(&str, &str, Span) -> Option<Expr>,
    /// Told of each name the expression binds and each use of one: the
    /// name, and where it is written.
    bound: Option<SeeBound<'a>>,
}

impl Rewrite<'_> {
    fn expr(&self, e: &Expr, bound: &[String]) -> Expr {
        let go = |x: &Expr| Box::new(self.expr(x, bound));
        let kind = match &e.kind {
            ExprKind::Var(n) if !bound.contains(n) => match (self.var)(n, e.span) {
                Some(r) => return r,
                None => e.kind.clone(),
            },
            ExprKind::Var(n) => {
                self.binds(n, e.span);
                e.kind.clone()
            }
            ExprKind::Con(n) => match (self.con)(n, e.span) {
                Some(r) => return r,
                None => e.kind.clone(),
            },
            ExprKind::Field(x, f) => {
                // A module's qualifier, or a class's name (`C.f`).
                if let ExprKind::Var(q) | ExprKind::Con(q) = &x.kind {
                    if !bound.contains(q) {
                        if let Some(r) = (self.qualified)(q, &f.name, e.span) {
                            return r;
                        }
                    }
                }
                ExprKind::Field(go(x), f.clone())
            }
            ExprKind::Tuple(xs) => ExprKind::Tuple(xs.iter().map(|x| self.expr(x, bound)).collect()),
            ExprKind::List(xs) => ExprKind::List(xs.iter().map(|x| self.expr(x, bound)).collect()),
            ExprKind::Par(xs) => ExprKind::Par(xs.iter().map(|x| self.expr(x, bound)).collect()),
            ExprKind::App(a, b) => ExprKind::App(go(a), go(b)),
            ExprKind::Binary(op, a, b) => ExprKind::Binary(*op, go(a), go(b)),
            ExprKind::Arrow(m, a, b) => ExprKind::Arrow(*m, go(a), go(b)),
            ExprKind::Index(a, b) => ExprKind::Index(go(a), go(b)),
            ExprKind::Neg(a) => ExprKind::Neg(go(a)),
            ExprKind::Own(a) => ExprKind::Own(go(a)),
            ExprKind::SectionL(op, a) => ExprKind::SectionL(*op, go(a)),
            ExprKind::SectionR(op, a) => ExprKind::SectionR(*op, go(a)),
            ExprKind::If(a, b, c) => ExprKind::If(go(a), go(b), go(c)),
            ExprKind::Match(s, arms) => {
                let arms = arms
                    .iter()
                    .map(|arm| {
                        let mut b = bound.to_vec();
                        pat_binds(&arm.pat, &mut b);
                        ast::Arm {
                            pat: self.pat(&arm.pat),
                            guard: arm.guard.as_ref().map(|g| self.expr(g, &b)),
                            body: self.expr(&arm.body, &b),
                            span: arm.span,
                        }
                    })
                    .collect();
                ExprKind::Match(go(s), arms)
            }
            ExprKind::Lambda(ps, body) => {
                let mut b = bound.to_vec();
                ps.iter().for_each(|p| pat_binds(p, &mut b));
                ExprKind::Lambda(ps.iter().map(|p| self.pat(p)).collect(), Box::new(self.expr(body, &b)))
            }
            ExprKind::Refine(r) => {
                let mut b = bound.to_vec();
                b.extend(r.binders());
                r.param.iter().chain(r.arrow.as_ref().and_then(|a| a.0.as_ref())).for_each(|x| self.binds(&x.name, x.span));
                ExprKind::Refine(Box::new(ast::RefineTy {
                    param: r.param.clone(),
                    own: r.own,
                    dom: self.expr(&r.dom, bound),
                    arrow: r.arrow.as_ref().map(|(n, t)| (n.clone(), self.expr(t, &b))),
                    preds: r.preds.iter().map(|p| self.expr(p, &b)).collect(),
                }))
            }
            ExprKind::Forall(vs, cs) => {
                let mut b = bound.to_vec();
                b.extend(vs.iter().map(|v| v.name.clone()));
                vs.iter().for_each(|v| self.binds(&v.name, v.span));
                ExprKind::Forall(vs.clone(), self.constraints(cs, &b))
            }
            ExprKind::When(w) => {
                let binds = w.binds.iter().map(|(n, e)| (n.clone(), self.expr(e, bound))).collect();
                let mut b = bound.to_vec();
                b.extend(w.binds.iter().map(|(n, _)| n.name.clone()));
                w.binds.iter().for_each(|(n, _)| self.binds(&n.name, n.span));
                ExprKind::When(ast::When { binds, sched: w.sched.clone(), body: self.block(&w.body, &b), span: w.span })
            }
            ExprKind::Block(blk) => ExprKind::Block(self.block(blk, bound)),
            ExprKind::Do(blk) => ExprKind::Do(self.block(blk, bound)),
            ExprKind::Template(t, ps) => ExprKind::Template(go(t), map_pieces(ps, |x| self.expr(x, bound), None)),
            _ => e.kind.clone(),
        };
        Expr { kind, span: e.span }
    }

    /// `bound`, if it is given.
    fn binds(&self, name: &str, at: Span) {
        if let Some(f) = self.bound {
            f(name, at);
        }
    }

    fn pat(&self, p: &Pattern) -> Pattern {
        let kind = match &p.kind {
            PatKind::Var(n) => {
                self.binds(n, p.span);
                p.kind.clone()
            }
            PatKind::Con(c, ps) => {
                let c = match (self.con)(&c.name, c.span) {
                    Some(Expr { kind: ExprKind::Con(n), .. }) => Ident { name: n, span: c.span },
                    _ => c.clone(),
                };
                PatKind::Con(c, ps.iter().map(|q| self.pat(q)).collect())
            }
            PatKind::Tuple(ps) => PatKind::Tuple(ps.iter().map(|q| self.pat(q)).collect()),
            PatKind::List(ps) => PatKind::List(ps.iter().map(|q| self.pat(q)).collect()),
            PatKind::Or(ps) => PatKind::Or(ps.iter().map(|q| self.pat(q)).collect()),
            PatKind::Cons(a, b) => PatKind::Cons(Box::new(self.pat(a)), Box::new(self.pat(b))),
            PatKind::Record(c, fs) => PatKind::Record(c.clone(), fs.iter().map(|(f, q)| (f.clone(), self.pat(q))).collect()),
            k => k.clone(),
        };
        Pattern { kind, span: p.span }
    }

    fn block(&self, blk: &Block, bound: &[String]) -> Block {
        let mut b = bound.to_vec();
        let mut stmts = Vec::new();
        for s in &blk.stmts {
            stmts.push(match s {
                Stmt::Let(p, e) => {
                    let e = self.expr(e, &b);
                    pat_binds(p, &mut b);
                    Stmt::Let(self.pat(p), e)
                }
                Stmt::Bind(p, e) => {
                    let e = self.expr(e, &b);
                    pat_binds(p, &mut b);
                    Stmt::Bind(self.pat(p), e)
                }
                Stmt::Then(e) => Stmt::Then(self.expr(e, &b)),
                Stmt::Have(e) => Stmt::Have(self.expr(e, &b)),
                Stmt::HaveType(x, t) => Stmt::HaveType(x.clone(), self.expr(t, &b)),
                Stmt::Expr(e) => Stmt::Expr(self.expr(e, &b)),
                Stmt::GhostLet(x, e) => {
                    let e = self.expr(e, &b);
                    b.push(x.name.clone());
                    self.binds(&x.name, x.span);
                    Stmt::GhostLet(x.clone(), e)
                }
            });
        }
        Block { stmts, result: Box::new(self.expr(&blk.result, &b)), span: blk.span }
    }

    fn constraints(&self, cs: &[Constraint], bound: &[String]) -> Vec<Constraint> {
        cs.iter()
            .map(|c| match c {
                Constraint::Typed { name, mult, kw, ty } => {
                    if bound.contains(&name.name) {
                        self.binds(&name.name, name.span);
                    }
                    Constraint::Typed { name: name.clone(), mult: *mult, kw: *kw, ty: self.expr(ty, bound) }
                }
                Constraint::Pred(e) => Constraint::Pred(self.expr(e, bound)),
                Constraint::Named(n, e) => Constraint::Named(n.clone(), self.expr(e, bound)),
            })
            .collect()
    }
}

/// Whether `name` occurs free in `e`, respecting what lambdas, `match`,
/// `let` and `forall` bind.
pub(super) fn mentions_var(e: &Expr, name: &str) -> bool {
    let found = std::cell::Cell::new(false);
    let f = |n: &str, _: Span| {
        if n == name {
            found.set(true);
        }
        None
    };
    let none = |_: &str, _: Span| None;
    let nq = |_: &str, _: &str, _: Span| None;
    Rewrite { var: &f, con: &none, qualified: &nq, bound: None }.expr(e, &[]);
    found.get()
}

/// Rename the names a signature binds (its parameters) in its constraints.
/// Free variables renamed (binders kept).
fn rename_vars(cs: &[Constraint], map: &HashMap<String, String>) -> Vec<Constraint> {
    if map.is_empty() {
        return cs.to_vec();
    }
    let f = |n: &str, s: Span| map.get(n).map(|m| var(m, s));
    let none = |_: &str, _: Span| None;
    let nq = |_: &str, _: &str, _: Span| None;
    let rw = Rewrite { var: &f, con: &none, qualified: &nq, bound: None };
    rw.constraints(cs, &[])
}

fn rename_binders(cs: &[Constraint], map: &HashMap<String, String>) -> Vec<Constraint> {
    let f = |n: &str, s: Span| map.get(n).map(|m| var(m, s));
    let none = |_: &str, _: Span| None;
    let nq = |_: &str, _: &str, _: Span| None;
    let rw = Rewrite { var: &f, con: &none, qualified: &nq, bound: None };
    rw.constraints(cs, &[])
        .into_iter()
        .map(|c| match c {
            Constraint::Typed { name, mult, kw, ty } => {
                let name = map.get(&name.name).map(|m| ident(m, name.span)).unwrap_or(name);
                Constraint::Typed { name, mult, kw, ty }
            }
            c => c,
        })
        .collect()
}

/// A class member's constraints at an instance: its parameters renamed by
/// `map` to the instance's names, and the class's parameters and types
/// replaced by `subst` (the instance's types). The renaming goes through
/// names no program can write, so an instance's parameter named as the
/// class's parameter (`fn size s` in `Seq s`) isn't taken for it.
fn at_instance(cs: &[Constraint], map: &HashMap<String, String>, subst: &mut dyn FnMut(&[Constraint]) -> Vec<Constraint>) -> Vec<Constraint> {
    let (fresh, back) = fresh_names(map);
    rename_binders(&subst(&rename_binders(cs, &fresh)), &back)
}

/// `map` through fresh names: to them, and from them to `map`'s values.
fn fresh_names(map: &HashMap<String, String>) -> (HashMap<String, String>, HashMap<String, String>) {
    let mut fresh = HashMap::new();
    let mut back = HashMap::new();
    for (k, (from, to)) in map.iter().enumerate() {
        let f = format!("$inst{k}");
        fresh.insert(from.clone(), f.clone());
        back.insert(f, to.clone());
    }
    (fresh, back)
}

impl Elab {
    /// Is `e` a class clause (`Ord a`)? The class, if so.
    pub fn class_clause(&self, e: &Expr) -> Option<TyId> {
        let ExprKind::App(f, _) = &e.kind else { return None };
        let mut f: &Expr = f;
        // `Hole s h`: a class of several parameters (#145).
        while let ExprKind::App(g, _) = &f.kind {
            f = g;
        }
        self.class_named(f, None)
    }

    /// The class `e` names: `C`, or `m.C` through an import's qualifier
    /// `m`, as `m.T` names a type. In an expression (`cx`), a local named
    /// `m` hides the qualifier.
    pub fn class_named(&self, e: &Expr, cx: Option<&Cx>) -> Option<TyId> {
        match self.type_named(e, cx) {
            Some(Sym::Ty(t)) if self.class_defs.contains_key(&t) => Some(t),
            _ => None,
        }
    }

    /// What `e`, `T` or `m.T`, names where a type is wanted, as
    /// `class_named` names a class.
    pub fn type_named(&self, e: &Expr, cx: Option<&Cx>) -> Option<Sym> {
        if matches!(e.kind, ExprKind::Var(_)) { None } else { self.named(e, cx, true) }
    }

    /// Index a use of the class or type `tid` written as `e` (`C` or `m.C`).
    pub fn index_class(&mut self, e: &Expr, tid: TyId) {
        match &e.kind {
            ExprKind::Field(x, n) => {
                if let ExprKind::Var(q) = &x.kind {
                    if let Some(m) = self.qualifier(q) {
                        self.index_module(x.span, &m);
                    }
                }
                self.index_sym(n.span, Sym::Ty(tid));
            }
            _ => self.index_sym(e.span, Sym::Ty(tid)),
        }
    }

    /// The symbol a generated name stands for: `$sym#D506` (a definition),
    /// `$sym#T3` (a type), `$sym#C4` (a constructor), `$sym#T3|C4` (a name
    /// meaning one in a type and the other elsewhere, `sym_name_at`), or
    /// `$mk#mod.Name` (a class's dictionary constructor). In a type when
    /// `type_pos`.
    pub fn generated_sym(&self, name: &str, type_pos: bool) -> Option<Sym> {
        if let Some(rest) = name.strip_prefix("$sym#") {
            let code = match rest.split_once('|') {
                Some((in_type, elsewhere)) => if type_pos { in_type } else { elsewhere },
                None => rest,
            };
            let (k, n) = code.split_at(1);
            let n: u32 = n.parse().ok()?;
            return Some(match k {
                "D" => Sym::Def(DefId(n)),
                "T" => Sym::Ty(TyId(n)),
                "C" => Sym::Con(ConId(n)),
                "U" => Sym::Univ,
                "L" => Sym::Len,
                _ => return None,
            });
        }
        if let Some(rest) = name.strip_prefix("$mk#") {
            let tid = self.class_defs.values().find(|c| format!("{}.{}", c.module, c.name) == rest)?.tid;
            return Some(Sym::Con(self.g.tys[tid.0 as usize].ctors[0]));
        }
        None
    }

    pub(super) fn sym_name(s: Sym) -> String {
        match s {
            Sym::Len => super::BUILTIN_LEN.into(),
            s => format!("$sym#{}", Self::sym_code(s)),
        }
    }

    fn sym_code(s: Sym) -> String {
        match s {
            Sym::Def(d) => format!("D{}", d.0),
            Sym::Ty(t) => format!("T{}", t.0),
            Sym::Con(c) => format!("C{}", c.0),
            Sym::Univ => "U0".into(),
            Sym::Len => "L0".into(),
        }
    }

    /// A generated name for a name that means `in_type` in a type and
    /// `elsewhere` in any other place (a record's type and its
    /// constructor): resolved by where it is used, as the name itself is.
    fn sym_name_at(in_type: Sym, elsewhere: Sym) -> String {
        if in_type == elsewhere {
            return Self::sym_name(in_type);
        }
        format!("$sym#{}|{}", Self::sym_code(in_type), Self::sym_code(elsewhere))
    }

    /// The members of a class declared in another module, with every name
    /// they use from that module resolved there (so they mean the same in
    /// the instance's module).
    fn members_for_instance(&self, c: &ClassDef) -> Vec<ClassMember> {
        if c.module == self.cur {
            return c.members.clone();
        }
        let Some(mi) = self.modules.get(&c.module) else { return c.members.clone() };
        let lookup = |n: &str, type_pos: bool| -> Option<Sym> {
            let firsts = if type_pos { [&mi.types, &mi.import_types] } else { [&mi.values, &mi.import_values] };
            let seconds = if type_pos { [&mi.values, &mi.import_values] } else { [&mi.types, &mi.import_types] };
            firsts.into_iter().chain(seconds).find_map(|m| m.get(n).copied())
        };
        // A name keeps both its meanings, a type's and a value's (a
        // record's type and its constructor), each used where the name
        // would mean it.
        let at = |n: &str| -> Option<String> { Some(Self::sym_name_at(lookup(n, true)?, lookup(n, false)?)) };
        let v = |n: &str, s: Span| -> Option<Expr> { Some(var(&at(n)?, s)) };
        // The class's own types stay by name: each instance gives them.
        let tnames = c.types();
        let k = |n: &str, s: Span| -> Option<Expr> {
            if tnames.iter().any(|t| t == n) {
                return None;
            }
            Some(con(&at(n)?, s))
        };
        let q = |q: &str, n: &str, s: Span| -> Option<Expr> {
            let m = mi.qualifiers.get(q)?;
            let name = Self::sym_name_at(
                self.resolve_qualified_from(&c.module, m, n, true)?,
                self.resolve_qualified_from(&c.module, m, n, false)?,
            );
            Some(var(&name, s))
        };
        let rw = Rewrite { var: &v, con: &k, qualified: &q, bound: None };
        // A default's body (#338) keeps the class's functions by name: at
        // an instance they are its own.
        let methods = c.methods();
        let bv = |n: &str, s: Span| -> Option<Expr> { if methods.iter().any(|m| m == n) { None } else { v(n, s) } };
        let brw = Rewrite { var: &bv, con: &k, qualified: &q, bound: None };
        c.members
            .iter()
            .map(|m| match m {
                ClassMember::Type { name, default, constraints, span } => {
                    let bound: Vec<String> = constraints
                        .iter()
                        .filter_map(|c| if let Constraint::Typed { name, .. } = c { Some(name.name.clone()) } else { None })
                        .collect();
                    ClassMember::Type {
                        name: name.clone(),
                        default: default.as_ref().map(|e| rw.expr(e, &[])),
                        constraints: rw.constraints(constraints, &bound),
                        span: *span,
                    }
                }
                ClassMember::Fn { name, params, result, constraints, default, span } => {
                    let mut bound: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                    let in_body = bound.clone();
                    bound.extend(result.iter().map(|r| r.name.clone()));
                    ClassMember::Fn {
                        name: name.clone(),
                        params: params.clone(),
                        result: result.clone(),
                        constraints: rw.constraints(constraints, &bound),
                        default: default.as_ref().map(|d| ast::ClassDefault {
                            transparent: d.transparent,
                            decreasing: d.decreasing.as_ref().map(|e| brw.expr(e, &in_body)),
                            body: brw.block(&d.body, &in_body),
                        }),
                        span: *span,
                    }
                }
                ClassMember::Lemma { name, params, constraints, lets, ensures, span } => {
                    let mut bound: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                    let constraints = rw.constraints(constraints, &bound);
                    let mut ls = Vec::new();
                    for (p, e) in lets {
                        ls.push((p.clone(), rw.expr(e, &bound)));
                        pat_binds(p, &mut bound);
                    }
                    ClassMember::Lemma { name: name.clone(), params: params.clone(), constraints, lets: ls, ensures: rw.expr(ensures, &bound), span: *span }
                }
            })
            .collect()
    }

    /// A span of its own, for a text override, shown at `at` (#615): past
    /// the end of the file, so it never collides with real code.
    fn synthetic_span(&mut self, at: Span) -> Span {
        let start = SYNTHETIC + self.synthetic.len() as u32;
        self.synthetic.insert((self.cur.clone(), start), at);
        Span { start, end: start + 1 }
    }

    /// A span of a class's default (#338), in module `module`, copied into
    /// an instance: one of its own (each copy's are distinct, as the
    /// checker keys facts by span), shown at the instance's `header` with
    /// the default's text. `memo`: the copy's spans so far.
    fn copied_span(&mut self, module: &str, sp: Span, header: Span, memo: &mut HashMap<Span, Span>) -> Span {
        if let Some(s) = memo.get(&sp) {
            return *s;
        }
        let s = self.synthetic_span(header);
        let text = self.text_in(module, self.real_span(module, sp));
        self.text_override.insert((self.cur.clone(), s.start, s.end), text);
        memo.insert(sp, s);
        s
    }

    /// The real span of `span` in module `m`: a synthetic one's anchor.
    pub fn real_span(&self, m: &str, span: Span) -> Span {
        if span.start < SYNTHETIC {
            return span;
        }
        self.synthetic.get(&(m.to_string(), span.start)).copied().unwrap_or(Span { start: 0, end: 0 })
    }

    /// Source text of `span` in module `m`.
    fn text_in(&self, m: &str, span: Span) -> String {
        self.sources.get(m).map(|f| crate::elab::source_text(&f.text, span, false)).unwrap_or_default()
    }

    /// The text of a predicate in another module, a block keeping its lines.
    fn expr_text_in(&self, m: &str, e: &Expr) -> String {
        self.sources.get(m).map(|f| crate::elab::source_text(&f.text, e.span, crate::elab::has_block(e))).unwrap_or_default()
    }

    /// A class's constraints for an instance member in another module:
    /// each shown at the member (`at`), with its own text.
    fn shown_here(&mut self, foreign: Option<&str>, original: &[Constraint], cs: Vec<Constraint>, at: Span) -> Vec<Constraint> {
        let Some(m) = foreign else {
            // The class's types keep its spans: an `own` in them is the
            // class's, judged where the class declares it.
            let mut at = Vec::new();
            for c in &cs {
                if let Constraint::Typed { ty, .. } = c {
                    map_expr_spans(ty, &mut |s| {
                        at.push(s.start);
                        s
                    });
                }
            }
            self.class_types_at_inst.extend(at.into_iter().map(|s| (self.cur.clone(), s)));
            return cs;
        };
        cs.iter()
            .zip(original)
            .enumerate()
            .map(|(k, (c, o))| {
                // A distinct span for each, within the member's.
                let _ = k;
                let s = self.synthetic_span(at);
                let text = match o {
                    Constraint::Typed { ty, .. } => self.text_in(m, ty.span),
                    Constraint::Pred(e) | Constraint::Named(_, e) => self.expr_text_in(m, e),
                };
                self.text_override.insert((self.cur.clone(), s.start, s.end), text);
                respan_constraints(std::slice::from_ref(c), s).remove(0)
            })
            .collect()
    }

    /// Desugar the module's classes and instances (#615). Returns the new
    /// module and where each of its declarations came from.
    pub fn desugar_classes(&mut self, mut m: ast::Module) -> (ast::Module, Vec<Origin>) {
        // What another module's instances left is about its declarations.
        self.member_heads.clear();
        self.unmentioned.clear();
        self.inst_refines.clear();
        self.transparent_members.clear();
        self.default_decls.clear();
        self.default_copies.clear();
        self.type_checks.clear();
        self.type_uses.clear();
        self.after_type_checks.clear();
        self.wrong_types.clear();
        self.taken_defaults.clear();
        self.default_names.clear();
        self.type_defaults.clear();
        self.taken_checks.clear();
        self.refills.clear();
        let has = m.decls.iter().any(|d| matches!(d.kind, DeclKind::Class { .. } | DeclKind::Instance { .. }));
        if !has {
            let origins = vec![Origin::Written; m.decls.len()];
            return (m, origins);
        }
        // The module's own types, which aren't registered yet.
        let own: HashMap<String, Span> = m
            .decls
            .iter()
            .filter_map(|d| match &d.kind {
                DeclKind::Enum { name, .. } | DeclKind::Record { name, .. } | DeclKind::Alias { name, .. } | DeclKind::Const { name, .. } => Some((name.name.clone(), name.span)),
                _ => None,
            })
            .collect();
        for d in &mut m.decls {
            if let DeclKind::Class { name, members, .. } = &mut d.kind {
                self.break_circles(name, members, &own);
            }
        }
        let mut decls = Vec::new();
        let mut origins = Vec::new();
        let local: HashMap<String, LocalClass> = m
            .decls
            .iter()
            .filter_map(|d| match &d.kind {
                DeclKind::Class { name, params, kinds, members, .. } => {
                    Some((name.name.clone(), (params.iter().map(|p| p.name.clone()).collect(), members.clone(), name.span, kinds.clone())))
                }
                _ => None,
            })
            .collect();
        self.local_ty_params = m
            .decls
            .iter()
            .filter_map(|d| match &d.kind {
                DeclKind::Enum { name, params, .. } | DeclKind::Record { name, params, .. } => Some((name.name.clone(), params.len())),
                _ => None,
            })
            .collect();
        self.local_ty_headers = m
            .decls
            .iter()
            .filter_map(|d| match &d.kind {
                DeclKind::Enum { name, params, constraints, .. } | DeclKind::Record { name, params, constraints, .. } => {
                    let preds = constraints.iter().filter_map(|c| if let Constraint::Pred(e) = c { Some(e.clone()) } else { None }).collect();
                    Some((name.name.clone(), (params.iter().map(|p| p.name.name.clone()).collect(), preds)))
                }
                _ => None,
            })
            .collect();
        // How many clauses on its parameters each class here has (#1272),
        // for its instances, wherever they are in the module.
        self.local_class_supers = m
            .decls
            .iter()
            .filter_map(|d| match &d.kind {
                DeclKind::Class { name, params, context, .. } => {
                    let pnames: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                    Some((name.name.clone(), context.iter().filter(|c| super_shape(c, &pnames) && self.is_class_clause(c, &local)).count()))
                }
                _ => None,
            })
            .collect();
        self.local_names = m
            .decls
            .iter()
            .flat_map(|d| match &d.kind {
                DeclKind::Enum { name, ctors, .. } => std::iter::once(name).chain(ctors.iter().map(|c| &c.name)).map(|n| (n.name.clone(), false)).collect(),
                DeclKind::Alias { name, .. } => vec![(name.name.clone(), true)],
                DeclKind::Fn { name, .. }
                | DeclKind::Record { name, .. }
                | DeclKind::Lemma { name, .. }
                | DeclKind::Const { name, .. }
                | DeclKind::Class { name, .. } => vec![(name.name.clone(), false)],
                DeclKind::Instance { .. } => vec![],
            })
            .collect();
        for d in &m.decls {
            match &d.kind {
                DeclKind::Class { name, params, kinds, context, members } => {
                    self.desugar_class(d, name, params, kinds, context, members, &local, &mut decls, &mut origins)
                }
                DeclKind::Instance { class, tys, context, members } => {
                    self.desugar_instance(d, class, tys, context, members, &local, &mut decls, &mut origins)
                }
                _ => {
                    decls.push(d.clone());
                    origins.push(Origin::Written);
                }
            }
        }
        (ast::Module { decls, ..m }, origins)
    }

    /// `ts`, types of a class, listed.
    fn types_listed(&self, ts: &[String]) -> Text {
        let mut ts = ts.to_vec();
        ts.dedup();
        ts.iter().map(|t| text!("`{}`", self.mark_written(&self.cur, t, true, &[]))).collect::<Vec<_>>().joined(" and ")
    }

    /// A place for errors in what is asked again of the default at `default`
    /// for a class's type `own`, taken by an instance giving the types `by`,
    /// some of `given`: the first of those (`Refill`). None if it gives none.
    fn refill_for(&mut self, own: &str, by: &[String], given: &[(String, Span)], default: (&str, Span)) -> Option<Span> {
        let (_, at) = given.iter().find(|(n, _)| by.contains(n))?;
        let refill = Refill {
            own: self.mark_written(&self.cur, own, true, &[]),
            given: self.types_listed(by),
            default: (default.0.to_string(), default.1),
        };
        let at = self.synthetic_span(*at);
        self.refill_at.insert((self.cur.clone(), at.start), refill);
        Some(at)
    }

    /// Where a class has a type `name` and `name` is a type outside it too,
    /// one of the module's `own` or an imported one: the place of that one
    /// in this module, labelled, and a `help:` saying how to name it.
    fn outside_class(&self, name: &str, own: &HashMap<String, Span>) -> Option<(Option<(Span, Text)>, Text)> {
        let shown = field_named(name);
        let inside = text!("in a class that has a type `{shown}`, `{shown}` is always that one");
        if let Some(at) = own.get(name) {
            return Some((Some((*at, text!("the module's `{shown}`"))), text!("{inside}: to use the module's, rename one of them")));
        }
        let m = self.module();
        let sym = *m.import_types.get(name)?;
        if matches!(sym, Sym::Ty(t) if self.class_defs.contains_key(&t)) {
            return None;
        }
        // The module it is imported from, and its name there; one no import
        // lists is the prelude's, from the module declaring it.
        let listed = m.listed.iter().find_map(|l| Some((l.module.clone(), l.path.clone(), l.names.iter().find(|n| n.local == name)?.name.clone())));
        let (module, path, theirs) = listed.or_else(|| {
            let home = match sym {
                Sym::Ty(t) => self.g.tys[t.0 as usize].module.to_string(),
                Sym::Def(d) => self.g.defs[d.0 as usize].module.to_string(),
                _ => return None,
            };
            Some((home.clone(), home, name.to_string()))
        })?;
        let mut quals: Vec<&String> = m.qualifiers.iter().filter(|(_, p)| **p == module).map(|(q, _)| q).collect();
        quals.sort_by_key(|q| (q.len(), *q));
        let (q, add) = match quals.first() {
            Some(q) => (q.as_str(), Text::new()),
            None => (path.rsplit('.').next().unwrap_or(&path), text!(", with `import {}`", module_named(&path))),
        };
        let place = m.imported_at.get(&(name.to_string(), true)).map(|at| (*at, text!("the imported `{shown}`")));
        Some((place, text!("{inside}: for the other one, write `{}.{}`{add}", module_named(q), local_named(&theirs))))
    }

    /// The defaults of a class's types that name themselves, through others
    /// or not, stand for no type (E0225): each is an error's from here on.
    /// `own`: the module's own types. A name that means a type outside the
    /// class too may have been meant as that one.
    fn break_circles(&mut self, class: &Ident, members: &mut [ClassMember], own: &HashMap<String, Span>) {
        let cur = self.cur.clone();
        for circle in circular_defaults(members) {
            let shown: Vec<Text> = circle.iter().map(|(t, _)| self.mark_written(&cur, &format!("{}.{t}", class.name), true, &[])).collect();
            let names = |k: usize| field_named(&circle[(k + 1) % circle.len()].0);
            // The first name that is a type's outside the class too.
            let outside = (0..circle.len()).find_map(|k| Some((k, self.outside_class(&circle[(k + 1) % circle.len()].0, own)?)));
            let says = |k: usize| match &outside {
                Some((o, _)) if *o == k => text!(", the class's own type"),
                _ => Text::new(),
            };
            let mut d = Diagnostic::error("E0225", text!("the default of `{}` depends on itself", shown[0]), circle[0].1)
                .with_label(text!("this names `{}`{}", names(0), says(0)));
            for (k, (_, at)) in circle.iter().enumerate().skip(1) {
                d = d.with_secondary(*at, text!("`{}`'s default names `{}`{}", field_named(&circle[k].0), names(k), says(k)));
            }
            self.err(match outside {
                None => d.with_help(text!("a default stands for the type it is given, so this would never end; write the type itself, or leave the default out")),
                Some((_, (place, help))) => match place {
                    Some((at, label)) => d.with_secondary(at, label),
                    None => d,
                }
                .with_help(help),
            });
            for m in members.iter_mut() {
                if let ClassMember::Type { name, default: Some(e), .. } = m {
                    if circle.iter().any(|(t, _)| *t == name.name) {
                        e.kind = ExprKind::Error;
                    }
                }
            }
        }
    }

    /// The declaration checking type `t`, given for a class's type or as the
    /// class's default for it, once, where it is written (§9.8): a function
    /// named `name`, one no program can write, giving the type, with clauses
    /// `clauses`; `of`, what mentions the type variables no clause may.
    #[allow(clippy::too_many_arguments)]
    fn type_check(&mut self, name: String, t: &Expr, clauses: Vec<Constraint>, of: Option<Expr>, origin: Origin, decls: &mut Vec<Decl>, origins: &mut Vec<Origin>) {
        let at = Span { start: t.span.start, end: t.span.start };
        let typed = |n: &str, mult, ty| Constraint::Typed { name: ident(n, at), mult, kw: Span::empty_at(at.start), ty };
        let mut constraints = clauses;
        let params: Vec<Ident> = of.iter().map(|_| ident("$of", at)).collect();
        constraints.extend(of.map(|of| typed("$of", ast::Mult::Ghost, of)));
        constraints.push(typed("$type", ast::Mult::Many, con("Type", at)));
        self.type_checks.insert(decls.len(), t.span);
        decls.push(Decl {
            export: Export::No,
            internal: false,
            kind: DeclKind::Fn {
                partial: false,
                test: false,
                name: ident(&name, at),
                params,
                result: Some(ident("$type", at)),
                constraints,
                decreasing: None,
                body: block(as_type(t)),
            },
            span: t.span,
        });
        origins.push(origin);
    }

    #[allow(clippy::too_many_arguments)]
    fn desugar_class(
        &mut self,
        d: &Decl,
        name: &Ident,
        params: &[Ident],
        kinds: &[Constraint],
        context: &[Expr],
        members: &[ClassMember],
        local: &HashMap<String, LocalClass>,
        decls: &mut Vec<Decl>,
        origins: &mut Vec<Origin>,
    ) {
        let sp = name.span;
        let pnames: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
        let ctors = constructor_params(kinds, members, &pnames);
        let mut clause = con(&name.name, sp);
        for p in params {
            clause = app(clause, var(&p.name, sp));
        }
        let mut fields = Vec::new();
        // The checks of its types' defaults that name others', and where
        // those are: they come after.
        let mut named_checks: Vec<(usize, Span)> = Vec::new();
        // Each default is shown with those it names filled in (`List Int`).
        for (_, default) in types_in_order(members, &|_| false) {
            let Some(d) = default else { continue };
            let heads: HashMap<String, String> = class_types_in(members, d)
                .into_iter()
                .filter_map(|(n, _)| members.iter().find_map(|m| match m {
                    ClassMember::Type { name, default: Some(d), .. } if name.name == n => Some((n.clone(), self.src_text(d.span))),
                    _ => None,
                }))
                .collect();
            if !heads.is_empty() {
                let text = default_text(&self.text_in(&self.cur, d.span), d.span.start, d, &heads);
                self.text_override.insert((self.cur.clone(), d.span.start, d.span.end), text);
            }
        }
        let mut type_fields = Vec::new();
        let mut clause_fields = Vec::new();
        // Its types (#133): in the dictionary, a field of its own; in its
        // functions' and lemmas' signatures, `C.Name a`.
        let tnames = type_names(members);
        let to_field = |n: &str, s: Span| if tnames.iter().any(|t| t == n) { Some(var(&assoc_field_name(n), s)) } else { None };
        let cname = name.name.clone();
        let to_assoc = |n: &str, s: Span| if tnames.iter().any(|t| t == n) { Some(assoc_use(&cname, &pnames, n, s)) } else { None };
        let none = |_: &str, _: Span| None;
        let nq = |_: &str, _: &str, _: Span| None;
        let frw = Rewrite { var: &none, con: &to_field, qualified: &nq, bound: None };
        let arw = Rewrite { var: &none, con: &to_assoc, qualified: &nq, bound: None };
        // Clauses on its parameters (#1272): each a class applied to the
        // class's parameters, held in a field made when asked (`() -> D m`),
        // after its types' clauses'.
        let mut super_fields = Vec::new();
        let mut supers = Vec::new();
        for c in context {
            let mut f = c;
            while let ExprKind::App(g, _) = &f.kind {
                f = g;
            }
            if !super_shape(c, &pnames) {
                let shown = self.mark_written(&self.cur.clone(), &name.name, true, &[]);
                self.err(
                    Diagnostic::error("E0281", text!("a clause on class `{shown}`'s parameters is a class of its parameters"), c.span)
                        .with_label(text!("not a class applied to the class's parameters"))
                        .with_help(text!("write e.g. `{}`", {
                            let ps: Vec<Text> = pnames.iter().map(|p| crate::core::mark(Marked::Local, p)).collect();
                            self.prelude_example(&text!("class {shown} {} : Functor {}", ps.joined(" "), ps[0]), true)
                        })),
                );
                continue;
            }
            if !self.is_class_clause(c, local) {
                if self.unread_class(f) {
                    continue;
                }
                let shown = self.mark_written(&self.cur.clone(), self.src_text(f.span).trim(), true, &[]);
                self.err(Diagnostic::error("E0280", text!("`{shown}` is not a class"), f.span).with_help(text!("a clause on a class's parameters names a class declared with `class`")));
                continue;
            }
            let unit = Expr { kind: ExprKind::Unit, span: c.span };
            let ty = Expr { kind: ExprKind::Arrow(None, Box::new(unit), Box::new(c.clone())), span: c.span };
            // `Eq`'s dictionary holds nothing: erased, as its clauses are.
            let is_eq = self.class_clause(c).is_some_and(|t| Some(t) == self.eq_tid)
                || (self.cur == "std.core" && matches!(&f.kind, ExprKind::Con(n) if n == "Eq"));
            let mult = if is_eq { ast::Mult::Ghost } else { ast::Mult::Many };
            super_fields.push(ast::Field { name: ident(&format!("$super#{}", supers.len()), c.span), mult, ty, preds: Vec::new(), span: c.span });
            supers.push(c.clone());
        }
        for mem in members {
            let (mname, mspan) = (mem.name(), mem.span());
            // A member left out of the class (its error is reported below)
            // is still declared, as a value with an error's type: its uses
            // follow from that error, and report nothing more.
            if !member_ok(mem, &pnames, &ctors) {
                decls.push(Decl {
                    export: if d.export == Export::No { Export::No } else { Export::Yes },
                    internal: d.internal,
                    kind: DeclKind::Const { name: mname.clone(), value: Expr { kind: ExprKind::Error, span: mname.span } },
                    span: mspan,
                });
                origins.push(Origin::ClassLeftOut);
            }
            if let Some(p) = shadowed_param(mem, &pnames) {
                let member = self.mark_written(&self.cur.clone(), &mname.name, false, &[]);
                self.err(
                    Diagnostic::error("E0369", text!("parameter `{}` of `{member}` has the name of the class's parameter `{}`", local_named(&p.name), local_named(&p.name)), p.span)
                        .with_label(text!("the class's parameter is `{}`", local_named(&p.name)))
                        .with_help(text!("give the parameter another name")),
                );
                continue;
            }
            if let Some((p, ty, arity)) = misheld_param(mem, &pnames, &ctors) {
                let cur = self.cur.clone();
                let member = self.mark_written(&cur, &mname.name, false, &[]);
                let what = if matches!(mem, ClassMember::Fn { .. }) { text!("function") } else { text!("lemma") };
                let (mparams, mcs) = match mem {
                    ClassMember::Fn { params, constraints, .. } | ClassMember::Lemma { params, constraints, .. } => (params, constraints),
                    ClassMember::Type { .. } => unreachable!(),
                };
                // The kind as written, without its parentheses in the label.
                let text = self.src_text(ty.span);
                let written = text.strip_prefix('(').and_then(|t| t.strip_suffix(')')).unwrap_or(&text);
                let written = self.mark_written(&cur, written, true, &[]);
                let x = local_named(&p.name);
                let shown = if matches!(ty.kind, ExprKind::Arrow(..)) { text!("({written})") } else { written.clone() };
                let is = match arity {
                    0 => text!("is a `Type`"),
                    1 => text!("takes a type"),
                    n => text!("takes {n} types"),
                };
                let kind = super::decls::kind_text(arity);
                let kind = if arity == 0 { kind } else { text!("({kind})") };
                let mut diag = Diagnostic::error(
                    "E0376",
                    text!("{what} `{member}` can't take the class's parameter `{x}` as a `ghost {shown}`: `{x}` {is}"),
                    p.span.to(ty.span),
                )
                .with_label(text!("`{x}` isn't a `{written}`"));
                // An application in the member's own types, else the class's.
                let own = constructor_params(&[], std::slice::from_ref(mem), std::slice::from_ref(&p.name));
                let applied = own.first().and_then(|c| c.2).or_else(|| ctors.iter().find(|c| c.0 == p.name).and_then(|c| c.2));
                if let Some(e) = applied {
                    let types = if arity == 1 { text!("a type") } else { text!("types") };
                    diag = diag.with_secondary(e.span, text!("`{x}` is applied to {types} here"));
                }
                // A parameter whose type mentions it already tells a use the
                // instance: the explicit one isn't needed.
                let mentioning = mparams.iter().find(|q| {
                    q.name != p.name
                        && mcs.iter().any(|c| matches!(c, Constraint::Typed { name, ty, .. } if name.name == q.name && super::decls::mentions_free(ty, &p.name)))
                });
                let fix = text!("take `{x}` at its kind, `{x}~ghost {kind}`");
                diag = match mentioning {
                    Some(q) => diag.with_help(text!("{fix}, or leave it out: `{}`'s type mentions `{x}`, which tells a use the instance", local_named(&q.name))),
                    None => diag.with_help(fix),
                };
                self.err(diag);
                continue;
            }
            match mem {
                ClassMember::Type { name: t, constraints: tcs, default, .. } => {
                    // Its default, for every type the class allows.
                    if let Some(written) = default {
                        // Those of the class's types it names at their own
                        // defaults; one without is any instance's.
                        let filled = filled_defaults(members).into_iter().find(|(n, _)| *n == t.name);
                        let dflt = &filled.map_or_else(|| written.clone(), |(_, e)| Expr { span: e.span, ..arw.expr(&e, &[]) });
                        for (n, at) in class_types_in(members, written) {
                            self.default_names.insert(at);
                            let of = members.iter().find_map(|m| match m {
                                ClassMember::Type { name, default: Some(d), .. } if name.name == n => Some(d.span),
                                _ => None,
                            });
                            if let Some(of) = of {
                                self.type_uses.entry(of).or_default().push(dflt.span);
                                named_checks.push((decls.len(), of));
                            }
                        }
                        self.default_decls.insert(decls.len(), default_key(&self.cur, &name.name, &t.name));
                        let clause = Constraint::Pred(clause.clone());
                        self.type_check(default_fn_name(&name.name, &t.name), dflt, vec![clause.clone()], None, Origin::ClassDefault, decls, origins);
                        // Then what the class asks of it, once the instances
                        // that takes may need are known.
                        if tcs.iter().any(|c| !matches!(c, Constraint::Typed { .. })) || !type_bases(&t.name, tcs).is_empty() {
                            let check = decls.len() - 1;
                            let key = default_key(&self.cur, &name.name, &t.name);
                            // Its type is the default, as are the class's
                            // others with one; the rest are any instance's.
                            let relied = relied_types(members, &t.name, tcs);
                            let own = |n: &str, s: Span| {
                                if n == t.name {
                                    return Some(dflt.clone());
                                }
                                let at = relied.iter().find(|(r, _)| r == n).map(|(_, d)| arw.expr(&respan(d, s), &[]));
                                at.or_else(|| tnames.iter().any(|t| t == n).then(|| assoc_use(&cname, &pnames, n, s)))
                            };
                            let own = Rewrite { var: &none, con: &own, qualified: &nq, bound: None };
                            let mut put = |e: &Expr| {
                                let at = self.synthetic_span(dflt.span);
                                self.text_override.insert((self.cur.clone(), at.start, at.end), self.src_text(e.span));
                                own.expr(&respan(e, at), &[])
                            };
                            let (value, preds) = type_preds(tcs);
                            let asked = TypeDefault {
                                key: key.clone(),
                                class: name.name.clone(),
                                name: t.name.clone(),
                                span: dflt.span,
                                value: value.map(|v| v.name.clone()),
                                bases: type_bases(&t.name, tcs).into_iter().map(&mut put).collect(),
                                preds: preds.into_iter().map(&mut put).collect(),
                                relied: relied.iter().map(|(n, d)| (n.clone(), put(d))).collect(),
                            };
                            self.default_decls.insert(decls.len(), format!("{key}{MEETS}"));
                            self.type_defaults.insert(decls.len(), asked);
                            // Its obligations are its own check's.
                            map_expr_spans(dflt, &mut |s| {
                                self.taken_defaults.insert(s);
                                s
                            });
                            self.type_check(format!("{}{MEETS}", default_fn_name(&name.name, &t.name)), dflt, vec![clause], None, Origin::ClassDefault, decls, origins);
                            self.type_checks.remove(&(decls.len() - 1));
                            self.after_type_checks.push((decls.len() - 1, check));
                        }
                    }
                    self.class_type_constraints(t, tcs, local, &frw, &mut clause_fields);
                    type_fields.push(ast::Field {
                        name: ident(&assoc_field_name(&t.name), t.span),
                        mult: ast::Mult::Ghost,
                        ty: con("Type", t.span),
                        preds: Vec::new(),
                        span: mspan,
                    });
                }
                ClassMember::Fn { name: f, params, result, constraints, default, .. } => {
                    // The dictionary's field: the function's type, without refinements' predicates.
                    let typed = |n: &str| {
                        constraints.iter().find_map(|c| match c {
                            Constraint::Typed { name, ty, .. } if name.name == n => Some(ty.clone()),
                            _ => None,
                        })
                    };
                    // A class's parameter it takes explicitly (#161) is a
                    // `ghost` parameter of the field too (`None` here): the
                    // instance's function takes it, as the class's does.
                    let pinned = pinned_params(mem, &pnames);
                    let mut missing = Vec::new();
                    let mut tys: Vec<Option<Expr>> = Vec::new();
                    for p in params {
                        if pinned.contains(&p.name) {
                            tys.push(None);
                            continue;
                        }
                        match typed(&p.name) {
                            Some(t) => tys.push(Some(t)),
                            None => missing.push(p.name.clone()),
                        }
                    }
                    let rty = match result.as_ref().and_then(|r| typed(&r.name)) {
                        Some(t) => Some(t),
                        None => {
                            missing.push(result.as_ref().map(|r| r.name.clone()).unwrap_or_else(|| "its result".into()));
                            None
                        }
                    };
                    if !missing.is_empty() || rty.is_none() {
                        let member = self.mark_written(&self.cur.clone(), &f.name, false, &[]);
                        self.err(
                            Diagnostic::error("E0362", text!("class function `{member}` must give the type of each parameter and of its result"), f.span)
                                .with_label(text!("no type for `{}`", missing.iter().map(|m| crate::core::mark(Marked::Local, m)).collect::<Vec<_>>().joined("`, `")))
                                .with_help(text!(
                                    "write `-> {}` and a type for each name, e.g. `{}`",
                                    crate::core::mark(Marked::Local, "r"),
                                    self.prelude_example(&text!("fn {} x y -> r : x~a, y~a, r~Bool", crate::core::mark(Marked::Local, "le")), true)
                                )),
                        );
                        continue;
                    }
                    let rty = rty.unwrap();
                    // Each parameter's `own` or `ghost` (#643 i): the field's type takes it the same way.
                    let mults: Vec<Mult> = params
                        .iter()
                        .map(|p| {
                            let m = constraints.iter().find_map(|c| match c {
                                Constraint::Typed { name, mult, .. } if name.name == p.name => Some(*mult),
                                _ => None,
                            });
                            Self::mult_of(m.unwrap_or(ast::Mult::Many))
                        })
                        .collect();
                    if mults.iter().any(|m| *m != Mult::Many) {
                        self.class_mults.insert(format!("{}.{}.{}", self.cur, name.name, f.name), mults);
                    }
                    // Its own type variables make the field polymorphic: an
                    // implicit, erased parameter of type `Type` each (M25).
                    let mut own = Vec::new();
                    let refs: Vec<&Expr> = tys.iter().flatten().chain(std::iter::once(&rty)).collect();
                    let bound: Vec<String> = pnames.iter().cloned().chain(params.iter().map(|p| p.name.clone())).collect();
                    method_vars(&refs, &bound, &|n| self.names_value(n), &mut own);
                    let ren: HashMap<String, String> = own.iter().map(|v| (v.clone(), format!("'{v}"))).collect();
                    let to_q = |n: &str, s: Span| ren.get(n).map(|m| var(m, s));
                    let none = |_: &str, _: Span| None;
                    let nq = |_: &str, _: &str, _: Span| None;
                    let qrw = Rewrite { var: &to_q, con: &none, qualified: &nq, bound: None };
                    let mut fty = qrw.expr(&frw.expr(&rty, &[]), &[]);
                    for (t, p) in tys.into_iter().zip(params).rev() {
                        fty = match t {
                            // A parameter a later type mentions (`n` of
                            // `r~Box n`) is named there, as in the
                            // function's own type: the field's type depends
                            // on it.
                            Some(t) if super::decls::mentions_free(&fty, &p.name) => {
                                let span = t.span;
                                Expr {
                                    kind: ExprKind::Refine(Box::new(ast::RefineTy {
                                        param: Some(p.clone()),
                                        own: false,
                                        dom: qrw.expr(&frw.expr(&t, &[]), &[]),
                                        arrow: Some((None, fty)),
                                        preds: Vec::new(),
                                    })),
                                    span,
                                }
                            }
                            Some(t) => {
                                let span = t.span;
                                Expr { kind: ExprKind::Arrow(None, Box::new(qrw.expr(&frw.expr(&t, &[]), &[])), Box::new(fty)), span }
                            }
                            // Named apart from the class's parameter, which
                            // the rest of the type means by its name.
                            None => {
                                let span = p.span;
                                Expr {
                                    kind: ExprKind::Refine(Box::new(ast::RefineTy {
                                        param: Some(ident(&format!("${}", p.name), span)),
                                        own: false,
                                        // Its kind: `Type`, or `Type -> Type` for a type constructor.
                                        dom: super::decls::ghost_kind(constraints, &p.name).cloned().unwrap_or_else(|| con("Type", span)),
                                        arrow: Some((None, fty)),
                                        preds: Vec::new(),
                                    })),
                                    span,
                                }
                            }
                        };
                    }
                    // Its own class clauses (`Seq s`): implicit parameters
                    // of the field, the dictionaries each call passes, so
                    // an instance's function gets them as any function
                    // with a clause does.
                    let clauses: Vec<&Expr> = constraints
                        .iter()
                        .filter_map(|c| match c {
                            Constraint::Pred(e) if self.is_class_clause(e, local) => Some(e),
                            _ => None,
                        })
                        .collect();
                    for (k, c) in clauses.iter().enumerate().rev() {
                        let span = c.span;
                        fty = Expr {
                            kind: ExprKind::Refine(Box::new(ast::RefineTy {
                                param: Some(ident(&format!("'$c{k}"), span)),
                                own: false,
                                dom: qrw.expr(&frw.expr(c, &[]), &[]),
                                arrow: Some((None, fty)),
                                preds: Vec::new(),
                            })),
                            span,
                        };
                    }
                    for v in own.iter().rev() {
                        let span = fty.span;
                        fty = Expr {
                            kind: ExprKind::Refine(Box::new(ast::RefineTy {
                                param: Some(ident(&format!("'{v}"), span)),
                                own: false,
                                dom: con("Type", span),
                                arrow: Some((None, fty)),
                                preds: Vec::new(),
                            })),
                            span,
                        };
                    }
                    fields.push(ast::Field { name: f.clone(), mult: ast::Mult::Many, ty: fty, preds: Vec::new(), span: mspan });
                    // The function reading it (its body placed after its
                    // header, which is then its whole text, for hover).
                    let at_end = Span { start: mspan.end, end: mspan.end };
                    let mut call = Expr { kind: ExprKind::Field(Box::new(var("$d0", at_end)), Ident { name: f.name.clone(), span: at_end }), span: at_end };
                    for p in params {
                        call = app(call, var(&p.name, at_end));
                    }
                    // `std.string`'s `Debug` (#126): every type has an
                    // instance, so `debug` needs no clause; it is the
                    // runtime's printer, which finds a hand-written
                    // instance through the value's constructor.
                    let derived = self.is_debug_class(&name.name);
                    let mut cs = if derived { Vec::new() } else { vec![Constraint::Pred(clause.clone())] };
                    cs.extend(arw.constraints(constraints, &[]));
                    if derived {
                        call = var("__builtin", at_end);
                    }
                    decls.push(Decl {
                        export: if d.export == Export::No { Export::No } else { Export::Transparent },
                        internal: d.internal,
                        kind: DeclKind::Fn {
                            partial: false,
                            test: false,
                            name: f.clone(),
                            params: params.clone(),
                            result: result.clone(),
                            constraints: cs.clone(),
                            decreasing: None,
                            body: block(call),
                        },
                        span: mspan,
                    });
                    origins.push(Origin::ClassMethod);
                    // Its default (#338), checked once here as generic code
                    // with the class's clause: the class's functions it calls
                    // go through the dictionary. Its name can't be written,
                    // so nothing calls it; each instance that takes it
                    // compiles it as its own (`desugar_instance`).
                    if let Some(dflt) = default {
                        let bound: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                        // Where it names the class's functions or lemmas, `f`
                        // or `C.f`: at an instance, those at the class's
                        // parameter are the instance's own.
                        let methods: Vec<String> = members.iter().filter_map(|m| match m {
                            ClassMember::Fn { name, .. } | ClassMember::Lemma { name, .. } => Some(name.name.clone()),
                            _ => None,
                        }).collect();
                        let refs = std::cell::RefCell::new(Vec::new());
                        let by_name = |n: &str, s: Span| {
                            if methods.iter().any(|m| m == n) {
                                refs.borrow_mut().push((s, n.to_string()));
                            }
                            None
                        };
                        let by_class = |c: &str, n: &str, s: Span| {
                            if c == name.name && methods.iter().any(|m| m == n) {
                                refs.borrow_mut().push((s, n.to_string()));
                            }
                            None
                        };
                        let nocon = |_: &str, _: Span| None;
                        Rewrite { var: &by_name, con: &nocon, qualified: &by_class, bound: None }.block(&dflt.body, &bound);
                        if let Some(e) = &dflt.decreasing {
                            Rewrite { var: &by_name, con: &nocon, qualified: &by_class, bound: None }.expr(e, &bound);
                        }
                        self.default_ref_spans.insert(default_key(&self.cur, &name.name, &f.name), refs.into_inner());
                        let at = self.synthetic_span(f.span);
                        // Checked at the defaults of the class's types its
                        // signature names: given, as a type equation is.
                        let mut cs = cs;
                        for (tn, dty) in relied_defaults(members, constraints) {
                            let s = dty.span;
                            // The default first: it is how the body sees
                            // the type (§9.3's representative).
                            let eq = Expr { kind: ExprKind::Binary(Op::EqEq, Box::new(arw.expr(&dty, &[])), Box::new(assoc_use(&name.name, &pnames, &tn, s))), span: s };
                            cs.push(Constraint::Pred(eq));
                        }
                        self.default_decls.insert(decls.len(), default_key(&self.cur, &name.name, &f.name));
                        let relied: Vec<Span> = relied_defaults(members, constraints).iter().map(|(_, t)| t.span).collect();
                        self.after_type_checks.extend(self.type_checks.iter().filter(|(_, at)| relied.contains(at)).map(|(j, _)| (decls.len(), *j)));
                        decls.push(Decl {
                            export: Export::No,
                            internal: false,
                            kind: DeclKind::Fn {
                                partial: false,
                                test: false,
                                name: ident(&default_fn_name(&name.name, &f.name), at),
                                params: params.clone(),
                                result: result.clone(),
                                constraints: cs,
                                decreasing: dflt.decreasing.as_ref().map(|e| arw.expr(e, &bound)),
                                body: arw.block(&dflt.body, &bound),
                            },
                            span: mspan.to(dflt.body.span),
                        });
                        origins.push(Origin::ClassDefault);
                    }
                }
                ClassMember::Lemma { name: l, params, constraints, lets, ensures, .. } => {
                    let mut cs = vec![Constraint::Pred(clause.clone())];
                    cs.extend(arw.constraints(constraints, &[]));
                    decls.push(Decl {
                        export: if d.export == Export::No { Export::No } else { Export::Yes },
                        internal: d.internal,
                        kind: DeclKind::Lemma {
                            name: l.clone(),
                            params: params.clone(),
                            constraints: cs,
                            decreasing: None,
                            lets: lets.iter().map(|(p, e)| (p.clone(), arw.expr(e, &[]))).collect(),
                            ensures: arw.expr(ensures, &[]),
                            proof: Some(block(var("__class_lemma", l.span))),
                        },
                        span: mspan,
                    });
                    origins.push(Origin::ClassLemma);
                }
            }
        }
        // Each function and lemma mentions each of the class's parameters
        // in its parameters' types (one or several, #145): otherwise a use
        // couldn't tell which instance it means.
        {
            let tnames = type_names(members);
            for mem in members {
                let (mname, mparams, result, cs, what) = match mem {
                    ClassMember::Fn { name, params, result, constraints, .. } => (name, params, result.as_ref(), constraints, text!("function")),
                    ClassMember::Lemma { name, params, constraints, .. } => (name, params, None, constraints, text!("lemma")),
                    ClassMember::Type { .. } => continue,
                };
                if shadowed_param(mem, &pnames).is_some() || misheld_param(mem, &pnames, &ctors).is_some() {
                    continue;
                }
                // A function's result's type tells them too, from the type
                // a use expects (`Monoid`'s `zero`).
                let told = |n: &str| mparams.iter().any(|p| p.name == n) || result.is_some_and(|r| r.name == n);
                let tys: Vec<&Expr> = cs
                    .iter()
                    .filter_map(|c| match c {
                        Constraint::Typed { name, ty, .. } if told(&name.name) => Some(ty),
                        _ => None,
                    })
                    .collect();
                let pinned = pinned_params(mem, &pnames);
                // A parameter a type equation fixes from the others counts
                // as mentioned (#209): `Seq.Elem s == t` finds `t` from `s`.
                let mut known: Vec<String> = tys.iter().flat_map(|t| vars_in(t)).chain(pinned.iter().cloned()).collect();
                // A class's type is at the class's parameters, which a use
                // compared with it at known types takes (`os~List Options`).
                if tys.iter().any(|t| cons_in(t).iter().any(|c| tnames.contains(c))) {
                    known.extend(pnames.iter().cloned());
                }
                let teqs: Vec<(&Expr, &Expr)> = cs.iter().filter_map(|c| match c {
                    Constraint::Pred(e) => self.teq_sides(cs, e),
                    _ => None,
                }).collect();
                for _ in 0..teqs.len() {
                    for (a, b) in &teqs {
                        for (x, y) in [(a, b), (b, a)] {
                            if vars_in(y).iter().all(|v| known.contains(v)) {
                                known.extend(vars_in(x));
                            }
                        }
                    }
                }
                for p in params {
                    if !pinned.contains(&p.name) && !known.contains(&p.name) && !tys.iter().any(|t| super::decls::mentions_free(t, &p.name)) {
                        let ps: Vec<&str> = params.iter().map(|q| q.name.as_str()).collect();
                        let cur = self.cur.clone();
                        let (member, class) = (self.mark_written(&cur, &mname.name, false, &[]), self.mark_written(&cur, &name.name, true, &[]));
                        let with_result = result.is_some();
                        let fix = self.mention_help(mem, members, &name.name, &pnames, (&p.name, param_arity(kinds, members, &p.name)), with_result);
                        let pn = crate::core::mark(Marked::Local, &p.name);
                        let label = if with_result {
                            text!("neither its parameters' types nor its result's mention `{pn}`")
                        } else {
                            text!("no parameter's type mentions `{pn}`")
                        };
                        let ps: Vec<Text> = ps.iter().map(|q| crate::core::mark(Marked::Local, q)).collect();
                        self.err(
                            Diagnostic::error("E0368", text!("{what} `{member}` doesn't mention the class's parameter `{pn}`"), mname.span)
                                .with_label(label)
                                .with_help(text!("a use of `{member}` must tell which instance of `{class} {}` it means: {fix}", ps.joined(" "))),
                        );
                        // Its uses of the class can't tell the instance
                        // either: that follows from this error.
                        let body = match mem {
                            ClassMember::Fn { default: Some(d), .. } => d.body.span,
                            _ => mem.span(),
                        };
                        self.unmentioned.push(mem.span().to(body));
                        break;
                    }
                }
            }
        }
        // Each parameter's kind: the header's, else `Type`, or `Type ->
        // Type` if the members apply it to one argument, and so on (M25).
        let mut rcs = kinds.to_vec();
        for param in params {
            let arity = ctors.iter().find(|c| c.0 == param.name).map_or(0, |c| c.1);
            if arity > 0 && header_kind(kinds, &param.name).is_none() {
                let mut kind = con("Type", sp);
                for _ in 0..arity {
                    kind = Expr { kind: ExprKind::Arrow(None, Box::new(con("Type", sp)), Box::new(kind)), span: sp };
                }
                rcs.push(Constraint::Typed { name: param.clone(), mult: ast::Mult::Many, kw: Span::empty_at(sp.start), ty: kind });
            }
        }
        decls.push(Decl {
            export: if d.export == Export::No { Export::No } else { Export::Abstract },
            internal: d.internal,
            kind: DeclKind::Record {
                name: name.clone(),
                params: params.iter().map(|p| ast::Param { polarity: None, name: p.clone() }).collect(),
                constraints: rcs,
                fields: type_fields.into_iter().chain(clause_fields).chain(super_fields).chain(fields).collect(),
            },
            span: d.span,
        });
        origins.push(Origin::ClassRecord);
        for (k, of) in named_checks {
            self.after_type_checks.extend(self.type_checks.iter().filter(|(_, at)| **at == of).map(|(j, _)| (k, *j)));
        }
        self.pending_classes.push((name.name.clone(), pnames, members.to_vec(), name.span, supers, kinds.to_vec()));
    }

    /// A class's type's constraints (#176): each class clause (`Ord Item`)
    /// is a field of the dictionary, after the types; its predicates name a
    /// value of it (`u~Unit`), and are checked at each instance.
    fn class_type_constraints(
        &mut self,
        t: &Ident,
        cs: &[Constraint],
        local: &HashMap<String, LocalClass>,
        frw: &Rewrite,
        clause_fields: &mut Vec<ast::Field>,
    ) {
        let mut first: Option<&Ident> = None;
        // The class's type: a member of the class being declared.
        let on = field_named(&t.name);
        for c in cs {
            match c {
                Constraint::Typed { name, .. } => {
                    if first.is_some_and(|f| f.name != name.name) {
                        self.err(
                            Diagnostic::error("E0370", text!("the predicates on `{}` name one value of it", on), name.span)
                                .with_label(text!("a second name"))
                                .with_help(text!("each predicate is about any one value of `{}`: use the first name", on)),
                        );
                        continue;
                    }
                    // `u~Unit` names a value; any other type is a base type
                    // (#360), and several combine (checked once elaborated).
                    first = Some(name);
                }
                Constraint::Pred(e) if is_clause_shape(e) => {
                    let ExprKind::App(f, _) = &e.kind else { continue };
                    if !clause_on(e, &t.name) {
                        let shown = match &f.kind {
                            _ if module_name(f) => self.mark_written(&self.cur.clone(), self.src_text(f.span).trim(), true, &[]),
                            _ => crate::core::mark(Marked::Local, "C"),
                        };
                        self.err(
                            Diagnostic::error("E0370", text!("a clause on `{}` is a class of `{}` itself", on, on), e.span)
                                .with_label(text!("this is not a class of `{}` alone", on))
                                .with_help(text!("write e.g. `{shown} {}`; a clause about the class's parameter goes on its functions", on)),
                        );
                        continue;
                    }
                    let k = clause_fields.len();
                    let ty = if self.is_class_clause(e, local) {
                        frw.expr(e, &[])
                    } else {
                        match &f.kind {
                            ExprKind::Field(x, n) if self.type_named(f, None).is_none() => {
                                let ExprKind::Var(q) = &x.kind else { continue };
                                self.unknown_qualified(q, x.span, n, true);
                            }
                            _ if self.unread_class(f) => {}
                            _ => {
                                let shown = self.mark_written(&self.cur.clone(), self.src_text(f.span).trim(), true, &[]);
                                self.err(
                                    Diagnostic::error("E0280", text!("`{shown}` is not a class"), f.span)
                                        .with_help(text!("a clause on `{}` names a class declared with `class`", on)),
                                );
                            }
                        }
                        Expr { kind: ExprKind::Unit, span: e.span }
                    };
                    // Made when generic code asks for it (`() -> D Name`):
                    // an instance's dictionary may hold its own, where the
                    // clause is of the class itself (`Seq Piece` in `Seq`).
                    let unit = Expr { kind: ExprKind::Unit, span: e.span };
                    let ty = Expr { kind: ExprKind::Arrow(None, Box::new(unit), Box::new(ty)), span: e.span };
                    clause_fields.push(ast::Field { name: ident(&clause_field_name(&t.name, k), e.span), mult: ast::Mult::Many, ty, preds: Vec::new(), span: e.span });
                }
                _ => {}
            }
        }
        let (binder, preds) = type_preds(cs);
        let Some(first) = preds.first() else { return };
        if binder.is_none() {
            self.err(
                Diagnostic::error("E0370", text!("a predicate on `{}` needs a name for its value", on), first.span)
                    .with_help(text!("name it first: `type {} : {}~{}, …`", on, crate::core::mark(Marked::Local, "x"), on)),
            );
        }
    }

    /// Is `e` a class clause (`Seq s`), of a class declared elsewhere or in
    /// this module (`local`, not registered yet)?
    /// E0368's fix: how the class's function or lemma `mem` can mention
    /// the class's parameter `p`, applied to `arity` types: a parameter's
    /// type that mentions it, or
    /// `p` taken itself at its kind (`p~ghost Type`, `p~ghost (Type ->
    /// Type)` for a type constructor, `f` in `f a`). Taken itself, a type
    /// constructor still doesn't give the member's own calls of the class's
    /// functions their types (`pure x` is at any `f`): each value of a type
    /// it makes passed to them is given its type with `the` (`the (f a)
    /// (pure x)`), shown from the member's own such calls when their types
    /// can be told from the member's parameters' types.
    fn mention_help(&self, mem: &ClassMember, members: &[ClassMember], class: &str, cparams: &[String], (p, arity): (&str, usize), with_result: bool) -> Text {
        let whose = if with_result { text!("one of its parameters, or its result,") } else { text!("one of its parameters") };
        let typed = |cs: &[Constraint], n: &str| {
            cs.iter().find_map(|c| match c {
                Constraint::Typed { name, ty, .. } if name.name == n => Some(ty.clone()),
                _ => None,
            })
        };
        // As a message names it: a local, the class's parameter.
        let pl = crate::core::mark(Marked::Local, p);
        if arity == 0 {
            return text!("give {whose} a type that mentions `{pl}`, or take `{pl}` itself as a parameter `{pl}~ghost Type`");
        }
        let take = text!("take `{pl}` itself as a parameter `{pl}~ghost ({})`", super::decls::kind_text(arity));
        let (mparams, cs): (&[Ident], &[Constraint]) = match mem {
            ClassMember::Fn { params, constraints, .. } | ClassMember::Lemma { params, constraints, .. } => (params, constraints),
            ClassMember::Type { .. } => (&[], &[]),
        };
        let mut exprs: Vec<&Expr> = cs
            .iter()
            .filter_map(|c| match c {
                Constraint::Pred(e) => Some(e),
                _ => None,
            })
            .collect();
        match mem {
            ClassMember::Fn { default: Some(d), .. } => exprs.extend(d.body.stmts.iter().filter_map(|st| match st {
                Stmt::Let(_, e) | Stmt::Have(e) | Stmt::Expr(e) => Some(e),
                _ => None,
            }).chain(std::iter::once(&*d.body.result))),
            ClassMember::Lemma { lets, ensures, .. } => exprs.extend(lets.iter().map(|(_, e)| e).chain(std::iter::once(ensures))),
            _ => {}
        }
        // The class's functions giving a value of a type `p` makes.
        let fns: Vec<(String, &[Ident], &[Constraint], Expr)> = members
            .iter()
            .filter_map(|m| match m {
                ClassMember::Fn { name, params, result: Some(r), constraints, .. } => {
                    let rty = typed(constraints, &r.name)?;
                    (applied_arity(&rty, p) > 0).then(|| (name.name.clone(), params.as_slice(), constraints.as_slice(), rty))
                }
                _ => None,
            })
            .collect();
        let names: Vec<String> = fns.iter().map(|f| f.0.clone()).collect();
        let mut calls = Vec::new();
        for e in exprs {
            calls_of(e, &names, class, &mut mparams.iter().map(|q| q.name.clone()).collect(), &mut calls);
        }
        let text = |e: &Expr| self.src_text(e.span);
        // Each call's value's type, from the types of the member's
        // parameters passed to it.
        let mut shown: Vec<(Text, Text, Span)> = Vec::new();
        for (f, args, span) in &calls {
            let Some((_, fparams, fcs, rty)) = fns.iter().find(|x| &x.0 == f) else { continue };
            if args.len() != fparams.len() {
                continue;
            }
            // The function's type variables, from what is passed to it.
            let mut sub = HashMap::new();
            let mut ok = true;
            for (a, fp) in args.iter().zip(fparams.iter()) {
                let (Some(pt), ExprKind::Var(v)) = (typed(fcs, &fp.name), &a.kind) else { continue };
                if let Some(t) = mparams.iter().any(|q| &q.name == v).then(|| typed(cs, v)).flatten() {
                    ok &= match_ty(&pt, &t, cparams, &text, &mut sub);
                }
            }
            if !ok {
                continue;
            }
            // The result's type with them put in, as written.
            let src = self.src_text(rty.span);
            let mut spans = Vec::new();
            let see = std::cell::RefCell::new(&mut spans);
            let at = |n: &str, s: Span| {
                see.borrow_mut().push((n.to_string(), s));
                None
            };
            let none = |_: &str, _: Span| None;
            let nq = |_: &str, _: &str, _: Span| None;
            Rewrite { var: &at, con: &none, qualified: &nq, bound: None }.expr(rty, &[]);
            if spans.iter().any(|(n, _)| !cparams.contains(n) && !sub.contains_key(n)) {
                continue;
            }
            let mut ty = String::new();
            let mut from = rty.span.start as usize;
            for (n, s) in spans.iter().filter(|(n, _)| !cparams.contains(n)) {
                ty.push_str(&src[from - rty.span.start as usize..s.start as usize - rty.span.start as usize]);
                ty.push_str(&sub[n]);
                from = s.end as usize;
            }
            ty.push_str(&src[from - rty.span.start as usize..]);
            // The member's and the class's parameters are locals there.
            let cur = self.cur.clone();
            let locals: Vec<&str> = mparams.iter().map(|q| q.name.as_str()).chain(cparams.iter().map(|c| c.as_str())).collect();
            shown.push((self.mark_written(&cur, &ty, true, &locals), self.mark_written(&cur, &unparen(&self.src_text(*span)), false, &locals), *span));
        }
        // The values passed to the class's functions (`pure x` and `pure y`
        // in `map2 g (pure x) (pure y)`): with their types, they tell the
        // instance to the calls they are passed to. Else the first.
        let passed: Vec<&(Text, Text, Span)> = shown.iter().filter(|(_, _, s)| calls.iter().any(|(_, args, _)| args.iter().any(|a| a.span == *s))).collect();
        let chosen: Vec<&(Text, Text, Span)> = if passed.is_empty() { shown.iter().take(1).collect() } else { passed };
        if !chosen.is_empty() {
            let the = self.prelude_named("the");
            let calls: Vec<Text> = chosen.iter().map(|(_, c, _)| c.clone()).collect();
            let typed: Vec<Text> = chosen.iter().map(|(t, c, _)| text!("{the} ({t}) ({c})")).collect();
            let (values, types) = if chosen.len() == 1 { (text!("the value of"), text!("its type")) } else { (text!("the values of"), text!("their types")) };
            return text!("{take}, and give {values} {} {types} with `{the}`: {}", joined(&calls, "and"), joined(&typed, "and"));
        }
        let vars: Vec<Text> = ["a", "b", "c", "d", "e"].iter().copied().cycle().take(arity).map(|v| crate::core::mark(Marked::Local, v)).collect();
        text!("give {whose} a type that mentions `{pl}`, e.g. `{}~{pl} {}`, or {take}", crate::core::mark(Marked::Local, "v"), vars.joined(" "))
    }

    fn is_class_clause(&self, e: &Expr, local: &HashMap<String, LocalClass>) -> bool {
        let mut f = e;
        let mut args = 0;
        while let ExprKind::App(g, _) = &f.kind {
            f = g;
            args += 1;
        }
        match &f.kind {
            ExprKind::Con(n) if args > 0 => local.contains_key(n) || self.class_clause(e).is_some(),
            _ => args > 0 && self.class_clause(e).is_some(),
        }
    }

    /// The header of the instance of this module that `def` is a member of
    /// or builds the dictionary of, as written (`instance Ord (List a) :
    /// Ord a`).
    pub(super) fn instance_header(&self, def: DefId) -> Option<Text> {
        // The check of a type it gives (`type_check`) is written in it.
        let at = self.fn_meta.get(&def).map(|f| f.span);
        let within = |s: Span| at.is_some_and(|at| s.start <= at.start && at.end <= s.end);
        let inst = self.instances.values().flatten().find(|i| i.module == self.cur && (i.def == def || within(i.span) || i.members.values().any(|m| *m == def)))?;
        let head = self.first_line_at(inst.span)?.strip_prefix("instance ")?;
        Some(text!("instance {}", self.head_shown(&self.cur, head)))
    }

    /// The first line of `span`'s text, without a comment after it.
    fn first_line_at(&self, span: Span) -> Option<&str> {
        let text = self.sources.get(&self.cur)?.text.get(span.start as usize..span.end as usize)?;
        Some(text.lines().next()?.split(" #").next()?.trim_end())
    }

    /// The class, and its type, whose default `def` checks (`type_check`),
    /// `itself` alone or also what the class asks of it.
    pub(super) fn type_default(&self, def: DefId, itself: bool) -> Option<(&ClassDef, &str)> {
        let key = self.default_defs.get(&def)?;
        let key = if itself { key } else { key.strip_suffix(MEETS).unwrap_or(key) };
        self.class_defs.values().find_map(|c| {
            let name = key.strip_prefix(&default_key(&c.module, &c.name, ""))?;
            c.types().iter().any(|t| t == name).then_some((c, name))
        })
    }

    /// The help for a default for a class's type that needs `clause`, of
    /// types `tys`: the class may ask it of its parameters.
    fn default_needs(&self, c: &ClassDef, lvl: usize, tys: &[Val], clause: &Text) -> Text {
        // One of the class's types without a default, which may have it.
        if let [t] = tys {
            // Its dictionary's field, as here it isn't known.
            let own = match self.force(t) {
                Val::Neutral(Head::Var(_), sp) => match &sp[..] {
                    [Elim::Field(con, k)] if self.g.tys[c.tid.0 as usize].ctors.first() == Some(con) => c.types().get(*k).cloned(),
                    _ => None,
                },
                _ => None,
            };
            if let Some(n) = own {
                let n = field_named(&n);
                let class = clause.part(..clause.find(' ').unwrap_or(clause.len()));
                return text!("a default is for every type the class allows: add the clause `{class} {n}` to `type {n}`, or give the type in each instance");
            }
        }
        let params = tys.iter().all(|t| matches!(self.force(t), Val::Neutral(Head::Var(l), sp) if l < lvl && sp.is_empty()));
        let line = self.sources.get(&self.cur).and_then(|f| {
            let from = f.text.get(..c.span.start as usize)?.rfind("class ")?;
            self.first_line_at(Span { start: from as u32, end: f.text.len() as u32 })
        });
        match line.and_then(|l| l.strip_prefix("class ")).filter(|_| params) {
            Some(h) => {
                let shown = text!("class {}", self.head_shown(&self.cur, h));
                let sep = if h.contains(" : ") { text!(", ") } else { text!(" : ") };
                text!("a default is for every type the class allows: add `{clause}` to the class, `{shown}{sep}{clause}`, or give the type in each instance")
            }
            None => text!("a default is for every type the class allows; without `{clause}` for each, give the type in each instance"),
        }
    }

    /// Whether the class `name` declared here is `std.string`'s `Debug`
    /// (#126).
    pub fn is_debug_class(&self, name: &str) -> bool {
        self.cur == "std.string" && name == "Debug"
    }

    /// Whether an instance's head is the unit type: `()`, or an alias of it
    /// declared elsewhere (the prelude's `Unit`).
    fn is_unit_head(&self, ty: &Expr) -> bool {
        match &ty.kind {
            ExprKind::Unit => true,
            ExprKind::Tuple(xs) => xs.is_empty(),
            ExprKind::Con(n) if self.local_ty_params.contains_key(n) || self.local_names.contains_key(n) => false,
            _ => matches!(self.type_named(ty, None), Some(Sym::Ty(t)) if Some(t) == self.g.well_known.unit),
        }
    }

    /// A clause of the header of the type `h` names that mentions one of its parameters
    /// after the first `given` (§9.8): the clause, shown, that parameter,
    /// and where the clause is written, if in this module.
    fn open_clause(&self, h: &Expr, given: usize, local: &HashMap<String, LocalClass>) -> Option<(Text, Text, Option<Span>)> {
        let own = if let ExprKind::Con(n) = &h.kind { self.local_ty_headers.get(n) } else { None };
        if let Some((params, preds)) = own {
            let open = params.get(given..)?;
            for e in preds {
                let mut f: &Expr = e;
                while let ExprKind::App(g, _) = &f.kind {
                    f = g;
                }
                let is_clause = !std::ptr::eq(f, e) && (matches!(&f.kind, ExprKind::Con(c) if local.contains_key(c)) || self.class_clause(e).is_some());
                if !is_clause {
                    continue;
                }
                if let Some(p) = open.iter().find(|p| mentions_var(e, p)) {
                    let shown = self.mark_written(&self.cur, self.src_text(e.span).trim(), true, &params.iter().map(|p| p.as_str()).collect::<Vec<_>>());
                    return Some((shown, local_named(p), Some(e.span)));
                }
            }
            return None;
        }
        let Some(Sym::Ty(t)) = self.type_named(h, None) else { return None };
        let ti = &self.g.tys[t.0 as usize];
        let explicit = ti.params.len() - ti.dicts;
        if ti.dicts == 0 || given >= explicit {
            return None;
        }
        // The type takes a dictionary after the parameters its clause
        // mentions: one taken after an open parameter is about it.
        let order = self.g.ty_order(t);
        let mut last = None;
        for k in order {
            if k < explicit {
                last = Some(k);
            } else if let Some(p) = last.filter(|p| *p >= given) {
                let mut cx = Cx::default();
                for (x, ty) in &ti.params[..k] {
                    let v = eval(&self.g, &cx.env(), ty);
                    cx.bind(x, v, crate::core::Mult::Zero);
                }
                let shown = crate::core::show_marked(&self.g, &cx, &ti.params[k].1);
                return Some((shown, local_named(&ti.params[p].0), None));
            }
        }
        None
    }

    /// One of an instance's types, checked: a type constructor applied to
    /// distinct type variables (pushed onto `vars`), or, except for the
    /// first type of a class of several parameters, a bare type variable
    /// (#145). The type (`()` for the prelude's `Unit`) and its type
    /// constructor's name (`None` for a variable), or `None` if reported.
    #[allow(clippy::too_many_arguments)]
    fn instance_arg(
        &mut self,
        text: &Text,
        class: &Ident,
        ty: &Expr,
        param: (usize, &str, usize),
        want: usize,
        vars: &mut Vec<String>,
        local: &HashMap<String, LocalClass>,
    ) -> Option<(Expr, Option<String>)> {
        let (index, pname, nparams) = param;
        // A bare variable (#145): any type at this parameter.
        if let ExprKind::Var(v) = &ty.kind {
            if nparams > 1 && index == 0 {
                self.err(
                    Diagnostic::error("E0281", text!("the first type of `instance {text}` can't be a type variable"), ty.span)
                        .with_label(text!("a type variable"))
                        .with_help(text!(
                            "an instance is found by its first type: write it for a type constructor, e.g. `instance {} {} …`",
                            self.mark_written(&self.cur.clone(), &class.name, true, &[]),
                            self.prelude_example("(List a)", true)
                        )),
                );
                return None;
            }
            if nparams > 1 {
                if vars.contains(v) {
                    let v = crate::core::mark(crate::core::Marked::Local, v);
                    self.err(
                        Diagnostic::error("E0281", text!("`instance {text}` uses the type variable `{v}` twice"), ty.span)
                            .with_label(text!("`{v}` again"))
                            .with_help(text!("an instance's types have distinct type variables; give this one its own name")),
                    );
                    return None;
                }
                vars.push(v.clone());
                return Some((ty.clone(), None));
            }
        }
        // `()`, written so or as the prelude's `Unit`: the tuple type of no
        // elements, a type constructor with no parameters.
        let unit_head = Expr { kind: ExprKind::Tuple(Vec::new()), span: ty.span };
        let head_ty = if self.is_unit_head(ty) { unit_head } else { ty.clone() };
        // The head: a type constructor applied to distinct type variables.
        let mut args = Vec::new();
        let mut h = &head_ty;
        while let ExprKind::App(f, a) = &h.kind {
            args.push((**a).clone());
            h = f;
        }
        args.reverse();
        let ok = match &h.kind {
            // `T`, or `m.T` through its module's qualifier.
            _ if module_name(h) => args.iter().all(|a| matches!(&a.kind, ExprKind::Var(v) if !vars.contains(v) && { vars.push(v.clone()); true })),
            ExprKind::Tuple(xs) if args.is_empty() && matches!(xs.len(), 0 | 2) => xs.iter().all(|a| matches!(&a.kind, ExprKind::Var(v) if !vars.contains(v) && { vars.push(v.clone()); true })),
            _ => false,
        };
        let shown_ty = self.head_shown(&self.cur.clone(), self.src_text(ty.span).trim());
        match &h.kind {
            ExprKind::Tuple(xs) if args.is_empty() && xs.len() > 2 => {
                let part = |x: &Expr| self.head_shown(&self.cur, self.src_text(x.span).trim());
                let rest: Vec<Text> = xs[1..].iter().map(part).collect();
                self.err(
                    Diagnostic::error("E0281", text!("`instance {text}` must be for a pair"), ty.span)
                        .with_label(text!("this is `({}, ({}))`", part(&xs[0]), rest.joined(", ")))
                        .with_help(text!(
                            "write `instance {} {}`: it covers every tuple of two or more parts, `{}` being the rest",
                            self.mark_written(&self.cur.clone(), &class.name, true, &[]),
                            self.prelude_example("(a, b)", true),
                            crate::core::mark(crate::core::Marked::Local, "b")
                        )),
                );
                return None;
            }
            _ => {}
        }
        if !ok {
            self.err(
                Diagnostic::error("E0281", text!("`instance {text}` must be for a type applied to distinct type variables"), ty.span)
                    .with_label(text!("not a type constructor applied to variables"))
                    .with_help(text!("write it for every element type, e.g. `{}`", self.prelude_example("instance Ord (List a) : Ord a", true))),
            );
            return None;
        }
        // This module's names aren't registered yet: its types are in
        // `local_ty_params`, its other names in `local_names`.
        let own = if let ExprKind::Con(n) = &h.kind { Some(n) } else { None };
        let own_ty = own.and_then(|n| self.local_ty_params.get(n)).copied();
        let own_name = own.and_then(|n| self.local_names.get(n)).copied();
        let sym = self.type_named(h, None);
        let have = match &h.kind {
            ExprKind::Con(_) | ExprKind::Field(..) if own_ty.is_none() && own_name.unwrap_or(matches!(sym, Some(Sym::Def(_)))) => {
                self.err(
                    Diagnostic::error("E0281", text!("`instance {text}` is for a type alias"), ty.span)
                        .with_help(text!("write the instance for the type the alias stands for: the class at the alias uses it, where its signature shows that the values it gives are of the alias")),
                );
                return None;
            }
            ExprKind::Con(_) | ExprKind::Field(..) => match own_ty {
                Some(k) => Some(k),
                None => match sym {
                    // Its header's dictionaries (§9.8) aren't written.
                    Some(Sym::Ty(t)) => Some(self.g.tys[t.0 as usize].params.len() - self.g.tys[t.0 as usize].dicts),
                    // An unknown type: nothing of the instance can be checked.
                    None if own_name.is_none() => {
                        match &h.kind {
                            ExprKind::Con(n) => self.unknown_con(n, h.span),
                            ExprKind::Field(x, n) => {
                                if let ExprKind::Var(q) = &x.kind {
                                    self.unknown_qualified(q, x.span, n, true);
                                }
                            }
                            _ => {}
                        }
                        return None;
                    }
                    // A class declared here: its kind is checked later.
                    _ if own.is_some_and(|n| local.contains_key(n)) => None,
                    // `Type`, a constructor, a value: not a type, so nothing
                    // of the instance can be checked.
                    s => {
                        let label = if matches!(s, Some(Sym::Univ)) { text!("the type of types, not a type") } else { text!("not a type") };
                        self.err(
                            Diagnostic::error("E0281", text!("`instance {text}` must be for a type"), h.span)
                                .with_label(label)
                                .with_help(text!(
                                    "an instance is for a type constructor applied to distinct type variables, e.g. `{}`",
                                    self.prelude_example("instance Ord (List a) : Ord a", true)
                                )),
                        );
                        return None;
                    }
                },
            },
            _ => Some(args.len()),
        };
        // Its kind: a class over types of `n` parameters (M25) takes a type
        // constructor short of `n` arguments.
        if let Some(k) = have.filter(|k| k.checked_sub(args.len()) != Some(want)) {
            let cname = self.mark_written(&self.cur, &class.name, true, &[]);
            let std = |n: &str| self.prelude_named(n);
            let shown = |n: usize| match n {
                0 => text!("a type, like `{}`", std("Int")),
                1 => text!("a type constructor of one parameter, like `{}`", std("List")),
                n => text!("a type constructor of {n} parameters"),
            };
            let plain = |n: usize| match n {
                0 => text!("a type"),
                1 => text!("a type constructor of one parameter"),
                n => text!("a type constructor of {n} parameters"),
            };
            let given = k.saturating_sub(args.len());
            let fix = if want == 0 {
                let vs: Vec<Text> = (0..given).map(|i| local_named(&((b'a' + (i % 26) as u8) as char).to_string())).collect();
                if nparams > 1 {
                    text!("give it its parameters, as in `({shown_ty} {})`", vs.joined(" "))
                } else {
                    text!("give it its parameters, as in `instance {cname} ({shown_ty} {})`", vs.joined(" "))
                }
            } else if want < given {
                text!("leave the last parameters off; the class's functions supply them")
            } else {
                text!("`{cname}` is for a type that takes its element type as its last parameter, like `{}` or `{}`", std("List"), std("Option"))
            };
            let whose = if nparams > 1 { text!("`{cname}`'s parameter `{}`", local_named(pname)) } else { text!("`{cname}`") };
            self.err(Diagnostic::error("E0286", text!("{whose} is for {}, but `{shown_ty}` is {}", shown(want), plain(given)), ty.span).with_help(fix));
            return None;
        }
        // A header clause about a parameter the head leaves open (§9.8):
        // the class's functions choose that parameter, so the clause can't
        // be found where the type is applied.
        if want > 0 {
            if let Some((clause, param, at)) = self.open_clause(h, args.len(), local) {
                let written = self.src_text(head_ty.span);
                let written = written.trim();
                let written = written.strip_prefix('(').and_then(|w| w.strip_suffix(')')).unwrap_or(written);
                let shown_ty = self.mark_written(&self.cur.clone(), written.trim(), true, &[]);
                let cname = self.mark_written(&self.cur, &class.name, true, &[]);
                let whose = if nparams > 1 { text!("`{cname}`'s parameter `{}`", local_named(pname)) } else { text!("`{cname}`") };
                let kind = match want {
                    1 => text!("a type constructor of one parameter"),
                    n => text!("a type constructor of {n} parameters"),
                };
                let mut d = Diagnostic::error(
                    "E0286",
                    text!("{whose} is for {kind}, but `{shown_ty}` isn't one: its header's clause `{clause}` is about `{param}`, which `{shown_ty}` leaves open"),
                    ty.span,
                )
                .with_help(text!("an instance can leave open only parameters that its type's header clauses don't mention; `{shown_ty}` needs `{clause}` for every `{param}` the class's functions choose"));
                if let Some(at) = at {
                    d = d.with_secondary(at, text!("this clause is about `{param}`"));
                }
                self.err(d);
                return None;
            }
        }
        let name = match &h.kind {
            ExprKind::Tuple(xs) => format!("tuple{}", xs.len()),
            ExprKind::Con(n) => n.clone(),
            // `m.T` is what it names, as `context_class` names a class.
            _ => sym.map(Self::sym_name).unwrap_or_default(),
        };
        Some((head_ty, Some(name)))
    }

    /// An instance's class as written (`C`, or `m.C` through its module's
    /// qualifier): the name it is resolved by, and its name as declared,
    /// for messages. `m.C` is resolved once, as in any other use.
    fn instance_class(&mut self, e: &Expr) -> (String, Ident) {
        match &e.kind {
            ExprKind::Field(x, n) => {
                if let ExprKind::Var(q) = &x.kind {
                    if let Some(m) = self.qualifier(q) {
                        self.index_module(x.span, &m);
                    }
                }
                (self.context_class(e).unwrap_or_default(), n.clone())
            }
            ExprKind::Con(n) => (n.clone(), Ident { name: n.clone(), span: e.span }),
            _ => unreachable!("the parser gives an instance's class as `C` or `m.C`"),
        }
    }

    /// Whether an import with an error may have brought the class written
    /// `e` (`C`, `m.C`), which names nothing here.
    fn unread_class(&mut self, e: &Expr) -> bool {
        match &e.kind {
            // This module's names aren't registered yet.
            ExprKind::Con(n) => !self.local_ty_params.contains_key(n) && !self.local_names.contains_key(n) && self.resolve(n, true).is_none() && self.unread_name(n),
            ExprKind::Field(q, _) => match &q.kind {
                ExprKind::Var(q) if self.qualifier(q).is_none() && self.may_be_qualifier(&self.cur, q) => {
                    self.note_error();
                    true
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// An instance's class that isn't one: `C`, or `m.C`, reported as any
    /// qualified name is when `m` or its export `C` isn't found.
    fn not_a_class(&mut self, written: &Expr, class: &Ident) {
        if self.unread_class(written) {
            return;
        }
        if let ExprKind::Field(x, n) = &written.kind {
            if let ExprKind::Var(q) = &x.kind {
                if self.type_named(written, None).is_none() {
                    self.unknown_qualified(q, x.span, n, true);
                    return;
                }
            }
        }
        let shown = self.src_text(written.span).trim().to_string();
        self.err(
            Diagnostic::error("E0280", text!("`{}` is not a class", self.mark_written(&self.cur.clone(), &shown, true, &[])), class.span)
                .with_help(text!("an instance is of a class declared with `class`")),
        );
    }

    /// A class named in an instance's header or context: the name it is
    /// resolved by, `C` as written (of this module, or imported), or the
    /// class `m.C` names.
    fn context_class(&self, e: &Expr) -> Option<String> {
        match &e.kind {
            ExprKind::Con(n) => Some(n.clone()),
            ExprKind::Field(x, _) if matches!(x.kind, ExprKind::Var(_)) => {
                Some(self.class_named(e, None).map_or_else(|| self.src_text(e.span).trim().to_string(), |t| Self::sym_name(Sym::Ty(t))))
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn desugar_instance(
        &mut self,
        d: &Decl,
        written: &Expr,
        tys: &[Expr],
        context: &[Expr],
        members: &[InstMember],
        local: &HashMap<String, LocalClass>,
        decls: &mut Vec<Decl>,
        origins: &mut Vec<Origin>,
    ) {
        let (key, class) = self.instance_class(written);
        let (key, class) = (key.as_str(), &class);
        let (first, last) = (tys[0].span, tys[tys.len() - 1].span);
        let tys_span = Span { start: first.start, end: last.end };
        let tys_text = self.src_text(tys_span).trim().to_string();
        let text = format!("{} {tys_text}", class.name);
        let shown = self.head_shown(&self.cur.clone(), &text);
        // The class: declared here, or imported.
        let (cparams, cmembers, ckinds, class_tid) = match local.get(key) {
            Some((p, ms, _, kinds)) => (p.clone(), ms.clone(), kinds.clone(), None),
            None => match self.resolve(key, true) {
                Some(Sym::Ty(t)) if self.class_defs.contains_key(&t) => {
                    let c = self.class_defs[&t].clone();
                    (c.params.clone(), self.members_for_instance(&c), c.kinds.clone(), Some(t))
                }
                _ => {
                    self.not_a_class(written, class);
                    return;
                }
            },
        };
        // One of them given twice (E0350): how many it was to have isn't known.
        if cparams.iter().enumerate().any(|(k, p)| cparams[..k].contains(p)) {
            return;
        }
        // A type for each of the class's parameters (#145).
        if tys.len() != cparams.len() {
            let want = count(cparams.len(), "type");
            let help = if cparams.len() == 1 {
                text!("put the type in parentheses: `instance {} ({})`", self.mark_written(&self.cur, &class.name, true, &[]), self.head_shown(&self.cur, &tys_text))
            } else {
                text!("give a type for each of {}", joined(&cparams.iter().map(|p| local_named(p)).collect::<Vec<_>>(), "and"))
            };
            self.err(
                Diagnostic::error("E0292", text!("`{}` takes {want}, but `instance {shown}` gives {}", self.mark_written(&self.cur.clone(), &class.name, true, &[]), tys.len()), tys_span)
                    .with_label(text!("{} here", count(tys.len(), "type")))
                    .with_help(help),
            );
            return;
        }
        // Each type's kind: a class over types of `n` parameters (M25)
        // takes a type constructor short of `n` arguments.
        let mut vars: Vec<String> = Vec::new();
        let mut heads: Vec<Expr> = Vec::new();
        let mut head_names: Vec<Option<String>> = Vec::new();
        for (k, ty) in tys.iter().enumerate() {
            let want = param_arity(&ckinds, &cmembers, &cparams[k]);
            let Some((h, n)) = self.instance_arg(&shown, class, ty, (k, &cparams[k], cparams.len()), want, &mut vars, local) else { return };
            heads.push(h);
            head_names.push(n);
        }
        // Its context: classes of its variables.
        let mut ctx = Vec::new();
        for c in context {
            let mut cargs = Vec::new();
            let mut f = c;
            while let ExprKind::App(g, a) = &f.kind {
                cargs.push(a);
                f = g;
            }
            cargs.reverse();
            let good = match self.context_class(f) {
                Some(cn) if !cargs.is_empty() => {
                    let vs: Option<Vec<String>> = cargs
                        .iter()
                        .map(|a| match &a.kind {
                            ExprKind::Var(v) if vars.contains(v) => Some(v.clone()),
                            _ => None,
                        })
                        .collect();
                    match vs {
                        Some(vs) => {
                            ctx.push((cn, vs));
                            true
                        }
                        None => false,
                    }
                }
                _ => false,
            };
            if !good {
                self.err(
                    Diagnostic::error("E0281", text!("an instance's context is classes of its type's variables"), c.span)
                        .with_help(text!("write e.g. `{}`", self.prelude_example("instance Ord (List a) : Ord a", true))),
                );
                return;
            }
        }
        let ctx_preds: Vec<Constraint> = context.iter().map(|c| Constraint::Pred(c.clone())).collect();
        // A class from another module: its code is shown at the instance.
        let foreign: Option<String> = class_tid.map(|t| self.class_defs[&t].module.clone()).filter(|m| *m != self.cur);
        let all_members = cmembers.clone();
        let ctors = constructor_params(&ckinds, &all_members, &cparams);
        let cmembers: Vec<ClassMember> = cmembers.into_iter().filter(|m| member_ok(m, &cparams, &ctors)).collect();
        // Two instances here for the same class whose types can be the same
        // (one elsewhere is found when it is registered): at each position,
        // the same type constructor, or a variable in either (#145).
        let overlaps = |p: &PendingInst| {
            p.class_name == key
                && p.head_names.len() == head_names.len()
                && p.head_names.iter().zip(&head_names).all(|(a, b)| a.is_none() || b.is_none() || a == b)
        };
        if let Some(prev) = self.pending_insts.iter().find(|p| overlaps(p)) {
            let (prev_span, prev_text) = (prev.span, self.head_shown(&self.cur.clone(), &prev.text));
            let help = if cparams.len() == 1 {
                text!(
                    "a type has one instance of each class; give the other order through a wrapper type, or `{}`/`{}`",
                    self.std_named("std.collection.list", "sort_as"),
                    self.std_named("std.collection.list", "sort_by")
                )
            } else {
                text!("no two instances of a class may match the same types; make one of them for other types")
            };
            self.err(
                Diagnostic::error("E0283", text!("`instance {shown}` overlaps another instance"), d.span)
                    .with_label(text!("overlaps `{prev_text}`"))
                    .with_secondary(prev_span, text!("`{prev_text}` is declared here"))
                    .with_help(help),
            );
            return;
        }
        let inst_ix = self.pending_insts.len();
        let mut head_vars = Vec::new();
        method_vars(&tys.iter().collect::<Vec<_>>(), &[], &|n| self.names_value(n), &mut head_vars);
        let gen = |n: &str| format!("{text}.{n}");
        // Each member's name in this instance.
        let mut rename: HashMap<String, String> = HashMap::new();
        for m in members {
            if let InstMember::Fn { name, .. } | InstMember::Lemma { name, .. } = m {
                rename.insert(name.name.clone(), gen(&name.name));
            }
        }
        // A default it takes (#338) is its own function too.
        for cm in &cmembers {
            if let ClassMember::Fn { name, default: Some(_), .. } = cm {
                rename.entry(name.name.clone()).or_insert_with(|| gen(&name.name));
            }
        }
        let cur = self.cur.clone();
        let cnames: Vec<Text> = cmembers.iter().map(|m| self.mark_written(&cur, &m.name().name, matches!(m, ClassMember::Type { .. }), &[])).collect();
        let kind_of = |m: &ClassMember| match m {
            ClassMember::Type { .. } => "type",
            ClassMember::Fn { .. } => "function",
            ClassMember::Lemma { .. } => "lemma",
        };
        let mut bad = false;
        for m in members {
            let n = m.name();
            let span = n.span;
            let what = match m {
                InstMember::Type { .. } => text!("type"),
                InstMember::Fn { .. } => text!("function"),
                InstMember::Lemma { .. } => text!("lemma"),
            };
            let class_kind = all_members.iter().find(|cm| cm.name().name == n.name).map(kind_of);
            if class_kind.map(wording).as_ref() != Some(&what) {
                self.err(
                    Diagnostic::error("E0363", text!("class `{}` has no {what} `{}`", self.mark_written(&self.cur.clone(), &class.name, true, &[]), self.mark_written(&self.cur.clone(), &n.name, false, &[])), span)
                        .with_help(text!("its members are `{}`", cnames.joined("`, `"))),
                );
                bad = true;
            }
        }
        // The class's types at this instance (#133): given, or the class's
        // default (written in the class, so shown at the instance's header).
        let header = Span { start: d.span.start, end: tys_span.end };
        let mut types: Vec<(String, Expr)> = Vec::new();
        // Those given here, with where: their predicates are checked (#176).
        let mut given_types: Vec<(String, Expr, Span)> = Vec::new();
        let gives = |t: &str| members.iter().any(|m| matches!(m, InstMember::Type { name, .. } if name.name == t));
        let given_at: Vec<(String, Span)> = members.iter().filter_map(|m| if let InstMember::Type { name, span, .. } = m { Some((name.name.clone(), *span)) } else { None }).collect();
        // Those a default taken fills in that this instance gives in place of
        // a default of the class's, through others or not (§9.8).
        let mut filled_by: HashMap<String, Vec<String>> = HashMap::new();
        // The defaults taken as they are checked again here, for those.
        let mut again: Vec<(String, Expr, Span)> = Vec::new();
        for (tn, default) in types_in_order(&all_members, &gives) {
            let given = members.iter().find_map(|m| match m {
                InstMember::Type { name, ty, span } if name.name == tn.name => Some((ty.clone(), *span)),
                _ => None,
            });
            if let Some((t, span)) = &given {
                given_types.push((tn.name.clone(), t.clone(), *span));
            }
            let given = given.map(|(t, _)| t);
            let t = match (given, default) {
                (Some(t), _) => t,
                (None, Some(dflt)) => {
                    let module = foreign.clone().unwrap_or_else(|| self.cur.clone());
                    // Its conditions are proved in the class, for every type.
                    let mut places = Vec::new();
                    let mut t = match foreign.as_deref() {
                        Some(m) => {
                            let at = self.synthetic_span(header);
                            let text = self.text_in(m, dflt.span);
                            self.text_override.insert((self.cur.clone(), at.start, at.end), text);
                            respan(dflt, at)
                        }
                        None => dflt.clone(),
                    };
                    map_expr_spans(&t, &mut |s| {
                        places.push(s);
                        s
                    });
                    // Its error is the class's, reported there (§12).
                    let key = match class_tid {
                        Some(t) => default_key(&self.class_defs[&t].module, &self.class_defs[&t].name, &tn.name),
                        None => default_key(&self.cur, key, &tn.name),
                    };
                    // The class's parameters are this instance's types,
                    // and the default is shown with them (`List Int`).
                    // So are the class's types it names.
                    let mut named: Vec<String> = class_types_in(&all_members, dflt).into_iter().map(|(n, _)| n).collect();
                    named.sort();
                    named.dedup();
                    if !named.is_empty() || cparams.iter().any(|p| super::decls::mentions_free(dflt, p)) {
                        let mut heads: HashMap<String, String> = cparams.iter().cloned().zip(tys.iter().map(|t| self.src_text(t.span))).collect();
                        let put: HashMap<&str, &Expr> = types.iter().filter(|(n, _)| named.contains(n)).map(|(n, t)| (n.as_str(), t)).collect();
                        heads.extend(put.iter().map(|(n, t)| (n.to_string(), self.src_text(t.span))));
                        let text = default_text(&self.text_in(&module, dflt.span), dflt.span.start, dflt, &heads);
                        let sub = |n: &str, _s: Span| cparams.iter().position(|p| p == n).map(|k| tys[k].clone());
                        let fill = |n: &str, _s: Span| put.get(n).map(|t| (*t).clone());
                        let fill = Rewrite { var: &sub, con: &fill, qualified: &|_, _, _| None, bound: None };
                        // Those given in place of a default: what the class
                        // checked at that default is checked again.
                        let mut by: Vec<String> = named.iter().flat_map(|n| if gives(n) { vec![n.clone()] } else { filled_by.get(n).cloned().unwrap_or_default() }).collect();
                        by.retain(|n| has_default(&all_members, n));
                        by.sort_by_key(|n| all_members.iter().position(|m| m.name().name == *n));
                        by.dedup();
                        let at = self.synthetic_span(if foreign.is_some() { header } else { dflt.span });
                        if let Some(refill) = self.refill_for(&tn.name, &by, &given_at, (&module, dflt.span)) {
                            self.text_override.insert((self.cur.clone(), refill.start, refill.end), text.clone());
                            let once = fill.expr(&respan(dflt, refill), &[]);
                            again.push((tn.name.clone(), Expr { span: refill, ..once }, at));
                            filled_by.insert(tn.name.clone(), by);
                        }
                        t = fill.expr(&t, &[]);
                        self.text_override.insert((self.cur.clone(), at.start, at.end), text);
                        // One with an error leaves this one with it.
                        for t in put.values() {
                            self.type_uses.entry(t.span).or_default().push(at);
                            if self.wrong_types.contains(&t.span) {
                                self.wrong_types.insert(at);
                            }
                        }
                        t.span = at;
                        places.push(at);
                    }
                    self.taken_defaults.extend(places);
                    if self.failed_defaults.contains(&key) {
                        self.wrong_types.insert(t.span);
                    } else if foreign.is_none() {
                        self.type_uses.entry(dflt.span).or_default().push(t.span);
                    }
                    t
                }
                (None, None) => {
                    self.err(
                        Diagnostic::error("E0364", text!("`instance {}` doesn't give `{}`", self.mark_written(&self.cur.clone(), &text, true, &[]), self.mark_written(&self.cur.clone(), &tn.name, true, &[])), d.span)
                            .with_label(text!("`{}` missing", self.mark_written(&self.cur.clone(), &tn.name, true, &[])))
                            .with_help(text!("add `type {} = …` with the type for `{}`", self.mark_written(&self.cur.clone(), &tn.name, true, &[]), self.mark_written(&self.cur.clone(), &tys_text, true, &[]))),
                    );
                    bad = true;
                    // What names it follows from that error (§12).
                    let at = self.synthetic_span(header);
                    self.wrong_types.insert(at);
                    con(&tn.name, at)
                }
            };
            types.push((tn.name.clone(), t));
        }
        // In the order the class declares them, as its dictionary has them.
        types.sort_by_key(|(n, _)| all_members.iter().position(|m| m.name().name == *n));
        // Those it gives, each checked once, where it is written; what names
        // them comes after (§9.8).
        let checks = decls.len();
        for (tn, t, _) in &given_types {
            let of = tys.iter().fold(con(key, class.span), |f, t| app(f, t.clone()));
            self.type_check(format!("{text}.{tn}"), t, ctx_preds.clone(), Some(of), Origin::InstType, decls, origins);
        }
        // Then the class's defaults with those filled in.
        for (tn, t, at) in &again {
            let k = decls.len();
            let of = tys.iter().fold(con(key, class.span), |f, t| app(f, t.clone()));
            self.type_check(format!("{text}.{tn}"), t, ctx_preds.clone(), Some(of), Origin::InstType, decls, origins);
            // What uses it is at the place it has elsewhere.
            self.type_checks.insert(k, *at);
            self.after_type_checks.extend((checks..k).map(|j| (k, j)));
        }
        let tsub = |n: &str, _s: Span| types.iter().find(|(t, _)| t == n).map(|(_, e)| e.clone());
        let renamer = |n: &str, s: Span| rename.get(n).map(|g| var(g, s));
        let none = |_: &str, _: Span| None;
        let nq = |_: &str, _: &str, _: Span| None;
        let rw = Rewrite { var: &renamer, con: &none, qualified: &nq, bound: None };
        let trw = Rewrite { var: &none, con: &tsub, qualified: &nq, bound: None };
        for ty in tys {
            self.inst_heads.insert((self.cur.clone(), ty.span.start));
        }
        let subst: HashMap<String, Expr> = cparams.iter().cloned().zip(tys.iter().cloned()).collect();
        let subst_ty = |n: &str| subst[n].clone();
        let sub = |n: &str, _s: Span| subst.get(n).cloned();
        let srw = Rewrite { var: &sub, con: &none, qualified: &nq, bound: None };
        let mut member_list = Vec::new();
        // Functions first: an instance missing one gets no lemmas, which
        // need its dictionary.
        let mut ordered: Vec<&ClassMember> = cmembers.iter().filter(|m| matches!(m, ClassMember::Fn { .. })).collect();
        ordered.extend(cmembers.iter().filter(|m| matches!(m, ClassMember::Lemma { .. })));
        for cm in ordered {
            if bad && matches!(cm, ClassMember::Lemma { .. }) {
                continue;
            }
            match cm {
                ClassMember::Type { .. } => continue,
                ClassMember::Fn { name, params, result, constraints, default, .. } => {
                    let given = members.iter().find_map(|m| match m {
                        InstMember::Fn { transparent, name: n, params, sig, decreasing, body, span } if n.name == name.name => {
                            Some((params.clone(), sig.clone(), decreasing.clone(), body.clone(), *span, n.span, *transparent))
                        }
                        _ => None,
                    });
                    // Not given: the class's default (#338), compiled here
                    // as if written in the instance, with the class's names
                    // for the parameters and the class's signature; what it
                    // does here is reported at the instance's header.
                    // A default checked at the defaults of the class's types
                    // it names, at an instance giving one of them: not taken.
                    // So is one that such a type fills in.
                    let relied: Vec<String> = relied_defaults(&all_members, constraints).into_iter().map(|(t, _)| t).filter(|t| gives(t) || filled_by.contains_key(t)).collect();
                    let copy = given.is_none() && default.is_some() && relied.is_empty();
                    let given = given.or_else(|| {
                        let dflt = default.as_ref().filter(|_| relied.is_empty())?;
                        let module = foreign.clone().unwrap_or_else(|| self.cur.clone());
                        // The class's functions it names (`f`, `C.f`): each
                        // the instance's own where the class's check found it
                        // at the class's parameter, else the class's.
                        let dkey = match class_tid {
                            Some(t) => default_key(&self.class_defs[&t].module, &self.class_defs[&t].name, &name.name),
                            None => default_key(&self.cur, key, &name.name),
                        };
                        let refs = self.default_ref_spans.get(&dkey).cloned().unwrap_or_default();
                        // Through the dictionary, the class's function by
                        // its symbol (another module's needn't be imported).
                        let through = |f: &str, e: &Expr| -> Expr {
                            let sym = class_tid.and_then(|t| self.class_fn_sym(&self.class_defs[&t].module, f));
                            match sym {
                                Some(s) => var(&Self::sym_name(s), e.span),
                                None => e.clone(),
                            }
                        };
                        let base = self.default_refs.len();
                        let marked = std::cell::RefCell::new(Vec::new());
                        let mark = |e: &Expr| -> Option<Expr> {
                            let (_, f) = refs.iter().find(|(s, _)| *s == e.span)?;
                            let mut m = marked.borrow_mut();
                            m.push((through(f, e), gen(f), e.span));
                            Some(var(&format!("{DEFAULT_REF}{}", base + m.len() - 1), e.span))
                        };
                        let by_name = |n: &str, s: Span| mark(&var(n, s));
                        let by_field = |c: &str, n: &str, s: Span| {
                            let x = if c.starts_with(|ch: char| ch.is_uppercase()) || c.starts_with('$') { con(c, s) } else { var(c, s) };
                            let field = Expr { kind: ExprKind::Field(Box::new(x), ident(n, s)), span: s };
                            mark(&field)
                        };
                        let nocon = |_: &str, _: Span| None;
                        let mrw = Rewrite { var: &by_name, con: &nocon, qualified: &by_field, bound: None };
                        let in_body: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                        let body = mrw.block(&dflt.body, &in_body);
                        let decreasing = dflt.decreasing.as_ref().map(|e| mrw.expr(e, &in_body));
                        let marked = marked.into_inner();
                        let mut spans = HashMap::new();
                        let mut at = |sp: Span| self.copied_span(&module, sp, header, &mut spans);
                        let ps: Vec<Ident> = params.iter().map(|p| Ident { name: p.name.clone(), span: at(p.span) }).collect();
                        let body = map_block_spans(&body, &mut at);
                        let decreasing = decreasing.as_ref().map(|e| map_expr_spans(e, &mut at));
                        let entries: Vec<(String, Span, Expr, Expr)> = marked
                            .into_iter()
                            .map(|(orig, own, sp)| {
                                let s = at(sp);
                                (dkey.clone(), sp, var(&own, s), map_expr_spans(&orig, &mut at))
                            })
                            .collect();
                        self.default_refs.extend(entries);
                        for (orig, copy) in &spans {
                            self.copied_from.insert((self.cur.clone(), copy.start), (dkey.clone(), *orig, text.clone()));
                        }
                        let own_name = self.synthetic_span(header);
                        Some((ps, None, decreasing, body, header, own_name, dflt.transparent))
                    });
                    let Some((iparams, isig, decreasing, body, span, own_name, transparent)) = given else {
                        let fname = self.mark_written(&self.cur.clone(), &name.name, false, &[]);
                        let mut diag = Diagnostic::error("E0364", text!("`instance {}` doesn't give `{fname}`", self.mark_written(&self.cur.clone(), &text, true, &[])), d.span)
                            .with_label(text!("`{fname}` missing"))
                            .with_help(text!("add `fn {fname} {}` and its body", params.iter().map(|p| local_named(&p.name)).collect::<Vec<_>>().joined(" ")));
                        if default.is_some() && !relied.is_empty() {
                            let ts = relied.iter().map(|t| text!("`{}`", self.mark_written(&self.cur, t, true, &[]))).collect::<Vec<_>>().joined(" and ");
                            let them = if relied.len() == 1 { text!("its default") } else { text!("their defaults") };
                            let by: Vec<String> = relied.iter().flat_map(|t| filled_by.get(t).cloned().unwrap_or_else(|| vec![t.clone()])).collect();
                            let fills = if relied.iter().any(|t| gives(t)) { text!("") } else { text!(", which that default is filled in with") };
                            diag = diag.with_note(text!("the class's `{fname}` is for {them} {ts}, and this instance gives {}{fills}", self.types_listed(&by)));
                        }
                        self.err(diag);
                        bad = true;
                        continue;
                    };
                    if iparams.len() != params.len() {
                        self.err(Diagnostic::error(
                            "E0365",
                            text!("`{}` takes {} in class `{}`, but {} here", self.mark_written(&self.cur.clone(), &name.name, false, &[]), count(params.len(), "parameter"), self.mark_written(&self.cur.clone(), &class.name, true, &[]), iparams.len()),
                            span,
                        ));
                        bad = true;
                        continue;
                    }
                    // The class's parameters it takes explicitly (#161): the
                    // instance's function takes them too, each the instance's
                    // type, which its body has by that name. Its own
                    // signature is over the rest.
                    let pinned = pinned_params(cm, &cparams);
                    let skip: Vec<usize> = (0..params.len()).filter(|k| pinned.contains(&params[*k].name)).collect();
                    let pinned_types: Vec<(String, Expr)> = skip.iter().map(|k| (iparams[*k].name.clone(), subst_ty(&params[*k].name))).collect();
                    let kinds = pinned_kinds(constraints, params, &skip);
                    let (all_iparams, named) = pinned_named(&iparams, params, &skip, &subst_ty);
                    let all_iparams = &all_iparams;
                    let pinned_cs = self.pinned_constraints(&named, &kinds);
                    let (params, iparams) = (&without(params, &skip), &without(&iparams, &skip));
                    let constraints = &untyped(constraints, &pinned);
                    let mut map: HashMap<String, String> = params.iter().zip(iparams.iter()).map(|(a, b)| (a.name.clone(), b.name.clone())).collect();
                    let mut taken: Vec<String> = all_iparams.iter().map(|p| p.name.clone()).chain(result.iter().map(|r| r.name.clone())).collect();
                    taken.extend(head_vars.iter().cloned());
                    // The class's name for the result, if the instance names
                    // a parameter so (`fn debug s` for `-> s`), is another.
                    let result = match result {
                        Some(r) if all_iparams.iter().any(|p| p.name == r.name) => {
                            let mut k = 1;
                            let fresh = loop {
                                let n = format!("{}{k}", r.name);
                                if !taken.contains(&n) && !params.iter().any(|p| p.name == n) {
                                    break n;
                                }
                                k += 1;
                            };
                            map.insert(r.name.clone(), fresh.clone());
                            taken.push(fresh.clone());
                            Some(ident(&fresh, r.span))
                        }
                        r => r.clone(),
                    };
                    let constraints = &rename_vars(constraints, &hygiene(constraints, &cparams, &|n| self.names_value(n), &taken));
                    let mut cs = ctx_preds.clone();
                    // The class's code is shown here, the instance's types
                    // put in it where they are written.
                    cs.extend(at_instance(constraints, &map, &mut |c| {
                        let theirs = self.shown_here(foreign.as_deref(), constraints, srw.constraints(c, &[]), span);
                        trw.constraints(&theirs, &[])
                    }));
                    cs.extend(pinned_cs.iter().cloned());
                    let mut bound: Vec<String> = all_iparams.iter().map(|p| p.name.clone()).collect();
                    bound.extend(result.iter().map(|r| r.name.clone()));
                    let gname = gen(&name.name);
                    member_list.push((name.name.clone(), decls.len()));
                    // The class's name for the result isn't written here.
                    let result = result.as_ref().map(|r| ident(&r.name, self.synthetic_span(span)));
                    // A signature of its own (#225): the function has it, and
                    // the class's, at this instance, is kept to check that it
                    // refines it. A parameter that is the class's (#161) is
                    // the instance's type in it, as in the body.
                    let (result, cs) = match &isig {
                        None => (result, cs),
                        Some((iresult, icons)) => {
                            let pinned_names: Vec<String> = pinned_types.iter().map(|(n, _)| n.clone()).collect();
                            for c in icons {
                                if let Constraint::Typed { name: pn, mult, ty, .. } = c {
                                    let Some(k) = pinned_names.iter().position(|n| *n == pn.name) else { continue };
                                    // The class's kind for it: `Type`, `Type -> Type`, ….
                                    let want = super::decls::kind_arity(&kinds[k]).unwrap_or(0);
                                    if *mult != ast::Mult::Ghost || super::decls::kind_arity(ty) != Some(want) {
                                        let kind = super::decls::kind_text(want);
                                        let kind = if want == 0 { kind } else { text!("({kind})") };
                                        self.err(
                                            Diagnostic::error("E0365", text!("`{}` takes the class's parameter: its type is `ghost {kind}`", local_named(&pn.name)), ty.span)
                                                .with_help(text!("write `{}~ghost {kind}`", local_named(&pn.name))),
                                        );
                                        bad = true;
                                    }
                                }
                            }
                            let to_type = |n: &str, _s: Span| pinned_types.iter().find(|(p, _)| p == n).map(|(_, t)| t.clone());
                            let prw = Rewrite { var: &to_type, con: &none, qualified: &nq, bound: None };
                            // The context is the instance's; a clause of it
                            // written here too is the same one.
                            let ctx_texts: Vec<String> = context.iter().map(|c| self.src_text(c.span)).collect();
                            let own: Vec<Constraint> = untyped(icons, &pinned_names)
                                .into_iter()
                                .filter(|c| !matches!(c, Constraint::Pred(e) if ctx_texts.contains(&self.src_text(e.span))))
                                .collect();
                            let mut ics = ctx_preds.clone();
                            // The class's types are the instance's (#133).
                            ics.extend(trw.constraints(&prw.constraints(&own, &[]), &[]));
                            ics.extend(pinned_cs.iter().cloned());
                            let declared = (foreign.clone().unwrap_or_else(|| self.cur.clone()), cm.span());
                            self.inst_refines.insert(
                                decls.len(),
                                InstRefine { class: class.name.clone(), member: name.name.clone(), result, constraints: cs, declared },
                            );
                            (iresult.clone(), ics)
                        }
                    };
                    // A default's body names the class's types and
                    // parameters: here they are the instance's.
                    let (decreasing, body) = if copy {
                        let at = |e: &Expr| srw.expr(&trw.expr(e, &bound), &bound);
                        (decreasing.as_ref().map(at), srw.block(&trw.block(&body, &bound), &bound))
                    } else {
                        (decreasing, body)
                    };
                    if copy {
                        let dkey = match class_tid {
                            Some(t) => default_key(&self.class_defs[&t].module, &self.class_defs[&t].name, &name.name),
                            None => default_key(&self.cur, key, &name.name),
                        };
                        let hidden = foreign.is_some() && !transparent;
                        let module = foreign.clone().unwrap_or_else(|| self.cur.clone());
                        self.default_copies.insert(
                            decls.len(),
                            DefaultCopy {
                                key: dkey,
                                inst: text.clone(),
                                class: class.name.clone(),
                                module,
                                at: tys_text.clone(),
                                header,
                                name: name.name.clone(),
                                hidden,
                            },
                        );
                    }
                    decls.push(Decl {
                        export: Export::No,
                        internal: false,
                        kind: DeclKind::Fn {
                            partial: false,
                            test: false,
                            name: ident(&gname, own_name),
                            params: all_iparams.clone(),
                            result,
                            constraints: cs,
                            decreasing: decreasing.as_ref().map(|e| rw.expr(e, &bound)),
                            body: with_types(&rw.block(&body, &bound), &pinned_types, &kinds),
                        },
                        span,
                    });
                    origins.push(Origin::InstMember(inst_ix));
                    self.member_heads.insert(decls.len() - 1, (key.to_string(), heads.clone()));
                    if transparent {
                        self.transparent_members.insert(decls.len() - 1);
                    }
                }
                ClassMember::Lemma { name, params, constraints, lets, ensures, .. } => {
                    let given = members.iter().find_map(|m| match m {
                        InstMember::Lemma { name: n, params, decreasing, proof, span } if n.name == name.name => {
                            Some((params.clone(), decreasing.clone(), proof.clone(), *span, n.span))
                        }
                        _ => None,
                    });
                    // Not given: proved by Z3, reported at the instance's header,
                    // with the class's names for the parameters.
                    let (iparams, decreasing, proof, span, name_span) = match given {
                        Some(g) => g,
                        None => {
                            let header = Span { start: d.span.start, end: tys_span.end };
                            let ps: Vec<Ident> = params.iter().map(|p| ident(&p.name, self.synthetic_span(header))).collect();
                            (ps, None, None, header, Span { start: d.span.start, end: d.span.start })
                        }
                    };
                    if iparams.len() != params.len() {
                        self.err(Diagnostic::error(
                            "E0365",
                            text!("`{}` takes {} in class `{}`, but {} here", self.mark_written(&self.cur.clone(), &name.name, false, &[]), count(params.len(), "parameter"), self.mark_written(&self.cur.clone(), &class.name, true, &[]), iparams.len()),
                            span,
                        ));
                        bad = true;
                        continue;
                    }
                    // The class's parameters it takes explicitly (#161), as
                    // for a function: taken, each the instance's type.
                    let pinned = pinned_params(cm, &cparams);
                    let skip: Vec<usize> = (0..params.len()).filter(|k| pinned.contains(&params[*k].name)).collect();
                    let pinned_types: Vec<(String, Expr)> = skip.iter().map(|k| (iparams[*k].name.clone(), subst_ty(&params[*k].name))).collect();
                    let kinds = pinned_kinds(constraints, params, &skip);
                    let (all_iparams, named) = pinned_named(&iparams, params, &skip, &subst_ty);
                    let pinned_cs = self.pinned_constraints(&named, &kinds);
                    let (params, iparams) = (&without(params, &skip), without(&iparams, &skip));
                    let constraints = &untyped(constraints, &pinned);
                    let mut taken: Vec<String> = all_iparams.iter().map(|p| p.name.clone()).collect();
                    taken.extend(head_vars.iter().cloned());
                    let hyg = hygiene(constraints, &cparams, &|n| self.names_value(n), &taken);
                    let constraints = &rename_vars(constraints, &hyg);
                    let mut map: HashMap<String, String> = params.iter().zip(iparams.iter()).map(|(a, b)| (a.name.clone(), b.name.clone())).collect();
                    map.extend(hyg);
                    // Through fresh names, as `at_instance` does.
                    let (fresh, back) = fresh_names(&map);
                    let to_fresh = |n: &str, s: Span| fresh.get(n).map(|m| var(m, s));
                    let from_fresh = |n: &str, s: Span| back.get(n).map(|m| var(m, s));
                    let prw = Rewrite { var: &to_fresh, con: &none, qualified: &nq, bound: None };
                    let brw = Rewrite { var: &from_fresh, con: &none, qualified: &nq, bound: None };
                    let mut cs = ctx_preds.clone();
                    // The class's code is shown here, the instance's types
                    // put in it where they are written.
                    cs.extend(at_instance(constraints, &map, &mut |c| {
                        let theirs = self.shown_here(foreign.as_deref(), constraints, srw.constraints(c, &[]), span);
                        trw.constraints(&theirs, &[])
                    }));
                    cs.extend(pinned_cs);
                    let mut bound: Vec<String> = all_iparams.iter().map(|p| p.name.clone()).collect();
                    let mut ls = Vec::new();
                    for (p, e) in lets {
                        ls.push((p.clone(), brw.expr(&trw.expr(&srw.expr(&prw.expr(e, &[]), &[]), &[]), &[])));
                        pat_binds(p, &mut bound);
                    }
                    let mut ens = srw.expr(&prw.expr(ensures, &[]), &[]);
                    if let Some(m) = foreign.as_deref() {
                        let at = self.synthetic_span(span);
                        let text = self.expr_text_in(m, ensures);
                        self.text_override.insert((self.cur.clone(), at.start, at.end), text);
                        ens = respan(&ens, at);
                    }
                    let ens = brw.expr(&trw.expr(&ens, &[]), &[]);
                    let gname = gen(&name.name);
                    member_list.push((name.name.clone(), decls.len()));
                    decls.push(Decl {
                        export: Export::No,
                        internal: false,
                        kind: DeclKind::Lemma {
                            name: ident(&gname, name_span),
                            params: all_iparams,
                            constraints: cs,
                            decreasing: decreasing.as_ref().map(|e| rw.expr(e, &bound)),
                            lets: ls,
                            ensures: ens,
                            proof: proof.as_ref().map(|b| with_types(&rw.block(b, &bound), &pinned_types, &kinds)),
                        },
                        span,
                    });
                    origins.push(Origin::InstMember(inst_ix));
                    self.member_heads.insert(decls.len() - 1, (key.to_string(), heads.clone()));
                }
            }
        }
        // Each predicate on a class's type holds of every value of the type
        // this instance gives it, or takes as the default (#176): a lemma,
        // proved by Z3, reported at the instance's `type Name = T` (or its
        // header). A predicate is about the class's functions, which are the
        // instance's, so a default's are checked at each instance too,
        // those that depend on them (`check_type_default`).
        for cm in &all_members {
            let ClassMember::Type { name: tn, default, constraints: tcs, .. } = cm else { continue };
            let Some((_, ty)) = types.iter().find(|(n, _)| *n == tn.name) else { continue };
            let own_at = given_types.iter().find(|(n, _, _)| *n == tn.name).map(|(_, _, s)| *s);
            let module = foreign.clone().unwrap_or_else(|| self.cur.clone());
            // What the class asks of a default taken that names a type given
            // in place of its own default: asked again here.
            if let (None, Some(dflt)) = (own_at, default) {
                for (part, e) in asked_parts(&tn.name, tcs) {
                    // Named by it, or filled in by what it names.
                    let named = relied_in(&all_members, &tn.name, e);
                    let mut by: Vec<String> = given_at.iter().map(|(n, _)| n.clone()).filter(|n| named.contains(n)).collect();
                    by.extend(named.iter().chain([&tn.name]).flat_map(|n| filled_by.get(n).into_iter().flatten().cloned()));
                    by.sort_by_key(|n| all_members.iter().position(|m| m.name().name == *n));
                    by.dedup();
                    if let Some(at) = self.refill_for(&tn.name, &by, &given_at, (&module, dflt.span)) {
                        self.refills.insert(format!("{text}.{}#{part}", tn.name), at);
                    }
                }
            }
            let (Some(binder), preds) = type_preds(tcs) else { continue };
            // Its base type (#360): the instance's type must be it, up to
            // refinement, with its refinement; a lemma of no statement of
            // its own, checked first. Where it fails, the predicates aren't.
            // At this instance: its types for the class's parameters, its
            // types for the class's types.
            let at = &own_at.unwrap_or(header);
            let bases: Vec<Expr> = type_bases(&tn.name, tcs).into_iter().map(|b| trw.expr(&respan(&srw.expr(b, &[]), *at), &[])).collect();
            let mut checks: Vec<(String, Expr)> = Vec::new();
            if !bases.is_empty() {
                checks.push((format!("{text}.{}#base", tn.name), con("True", *at)));
            }
            for (k, p) in preds.iter().enumerate() {
                checks.push((format!("{text}.{}#{k}", tn.name), (*p).clone()));
            }
            for (lname, p) in checks {
                let p = &p;
                let at = &self.refills.get(&lname).copied().unwrap_or(*at);
                self.class_type_checks.insert(lname.clone(), (format!("{}.{}", class.name, tn.name), self.src_text(ty.span)));
                if own_at.is_none() && !self.refills.contains_key(&lname) {
                    let key = match class_tid {
                        Some(t) => default_key(&self.class_defs[&t].module, &self.class_defs[&t].name, &tn.name),
                        None => default_key(&self.cur, key, &tn.name),
                    };
                    let part = lname.rsplit_once('#').map(|(_, p)| p.to_string()).unwrap_or_default();
                    self.taken_checks.insert(lname.clone(), (key, part));
                }
                if !bases.is_empty() {
                    self.class_type_bases_at.insert(lname.clone(), (bases.clone(), binder.name.clone(), lname.ends_with("#base")));
                }
                // The class's predicate, shown at the instance's type.
                let s = if at.start >= SYNTHETIC { *at } else { self.synthetic_span(*at) };
                let ptext = if lname.ends_with("#base") { self.src_text(ty.span) } else { self.expr_text_in(&module, p) };
                self.text_override.insert((self.cur.clone(), s.start, s.end), ptext);
                let ens = trw.expr(&respan(&srw.expr(p, std::slice::from_ref(&binder.name)), s), std::slice::from_ref(&binder.name));
                let mut cs = ctx_preds.clone();
                cs.push(Constraint::Typed { name: ident(&binder.name, s), mult: ast::Mult::Many, kw: Span::empty_at(s.start), ty: ty.clone() });
                decls.push(Decl {
                    export: Export::No,
                    internal: false,
                    kind: DeclKind::Lemma {
                        name: ident(&lname, Span { start: at.start, end: at.start }),
                        params: vec![ident(&binder.name, s)],
                        constraints: cs,
                        decreasing: None,
                        lets: Vec::new(),
                        ensures: ens,
                        proof: None,
                    },
                    span: *at,
                });
                origins.push(Origin::InstMember(inst_ix));
                self.member_heads.insert(decls.len() - 1, (key.to_string(), heads.clone()));
            }
        }
        // A type's check is the first of its declarations.
        let after = checks + given_types.len() + again.len();
        let last = decls.len() + usize::from(!bad);
        self.after_type_checks.extend((after..last).flat_map(|k| (checks..after).map(move |j| (k, j))));
        if bad {
            // Keep what was generated (its errors are useful), but no dictionary.
            return;
        }
        // The dictionary.
        let sp = class.span;
        let mk = match class_tid {
            Some(t) => {
                let c = &self.class_defs[&t];
                format!("$mk#{}.{}", c.module, c.name)
            }
            None => format!("$mk#{}.{}", self.cur, key),
        };
        let mut body = con(&mk, sp);
        // Its types, each elaborated as a type (`()` is the unit type).
        for (_, t) in &types {
            body = app(body, as_type(t));
        }
        // Its types' clauses (#176): each dictionary found for the type
        // given, reported at `type Name = T`; a default's is asked in the class.
        for (tn, _) in type_clauses(&all_members) {
            let given = given_types.iter().find(|(n, _, _)| *n == tn).map(|(_, _, s)| *s);
            // One it takes with types it gives filled in is asked again.
            let again = filled_by.get(&tn).and_then(|by| {
                let ClassMember::Type { default: Some(d), .. } = all_members.iter().find(|m| m.name().name == tn)? else { return None };
                let module = foreign.clone().unwrap_or_else(|| self.cur.clone());
                self.refill_for(&tn, by, &given_at, (&module, d.span))
            });
            let given = given.or(again);
            let at = given.unwrap_or(header);
            let found = var(if given.is_some() { FIND_DICT } else { FIND_TAKEN_DICT }, at);
            let delayed = Expr { kind: ExprKind::Lambda(vec![ast::Pattern { kind: ast::PatKind::Wild, span: at }], Box::new(found)), span: at };
            body = app(body, delayed);
        }
        // The clauses on its class's parameters (#1272): each found at the
        // instance's types, reported at its header.
        let nsupers = match class_tid {
            Some(t) => self.class_defs[&t].supers.len(),
            None => self.local_class_supers.get(key).copied().unwrap_or(0),
        };
        for _ in 0..nsupers {
            let found = var(FIND_DICT, header);
            let delayed = Expr { kind: ExprKind::Lambda(vec![ast::Pattern { kind: ast::PatKind::Wild, span: header }], Box::new(found)), span: header };
            body = app(body, delayed);
        }
        for cm in &cmembers {
            if let ClassMember::Fn { name, .. } = cm {
                body = app(body, var(&gen(&name.name), sp));
            }
        }
        self.inst_type_spans.insert(text.clone(), (header, given_types.iter().map(|(n, _, s)| (n.clone(), *s)).collect()));
        let mut cs = ctx_preds.clone();
        let dict_ty = tys.iter().fold(con(key, sp), |f, t| app(f, t.clone()));
        cs.push(Constraint::Typed { name: ident("$dict", sp), mult: ast::Mult::Many, kw: Span::empty_at(sp.start), ty: dict_ty });
        decls.push(Decl {
            export: Export::No,
            internal: false,
            kind: DeclKind::Fn {
                partial: false,
                test: false,
                name: ident(&text, Span { start: sp.start, end: sp.start }),
                params: Vec::new(),
                result: Some(ident("$dict", sp)),
                constraints: cs,
                decreasing: None,
                body: block(body),
            },
            span: d.span,
        });
        origins.push(Origin::InstDict(inst_ix));
        self.pending_insts.push(PendingInst {
            class: class_tid,
            class_name: key.to_string(),
            heads,
            head_names,
            vars,
            context: ctx,
            span: d.span,
            text,
            members: member_list,
        });
    }

    /// A path from class `tid` back to itself through the clauses on its
    /// parameters (#1272), `tid` first and last; `None` without one.
    fn super_cycle(&self, tid: TyId) -> Option<Vec<TyId>> {
        let mut stack: Vec<(TyId, Vec<TyId>)> = vec![(tid, vec![tid])];
        let mut seen = HashSet::new();
        while let Some((c, path)) = stack.pop() {
            for (s, _, _) in self.class_defs.get(&c).map(|d| d.supers.as_slice()).unwrap_or_default() {
                let mut p = path.clone();
                p.push(*s);
                if *s == tid {
                    return Some(p);
                }
                if seen.insert(*s) {
                    stack.push((*s, p));
                }
            }
        }
        None
    }

    /// After registration: the module's classes and instances into the tables.
    pub fn register_classes(&mut self, m: &ast::Module, ids: &[Option<Sym>]) {
        let pending = std::mem::take(&mut self.pending_classes);
        let tid_of = |name: &str| match m.decls.iter().zip(ids).find_map(|(d, id)| match &d.kind {
            DeclKind::Record { name: n, .. } if n.name == name => Some(*id),
            _ => None,
        }) {
            Some(Some(Sym::Ty(tid))) => Some(tid),
            _ => None,
        };
        // Each first, so that a clause names any class of the module.
        for (name, params, members, span, _, kinds) in &pending {
            if let Some(tid) = tid_of(name) {
                let def = ClassDef { module: self.cur.clone(), name: name.clone(), params: params.clone(), members: members.clone(), kinds: kinds.clone(), tid, span: *span, clauses: Vec::new(), supers: Vec::new() };
                self.class_defs.insert(tid, def);
            }
        }
        // The clauses on its parameters (#1272): fields after its types'
        // clauses'.
        for (name, params, members, _, supers, _) in &pending {
            let Some(tid) = tid_of(name) else { continue };
            let base = type_names(members).len() + type_clauses(members).len();
            let list: Vec<(TyId, Vec<usize>, usize)> = supers
                .iter()
                .enumerate()
                .filter_map(|(k, e)| {
                    let mut args = Vec::new();
                    let mut f = e;
                    while let ExprKind::App(g, a) = &f.kind {
                        args.push(a);
                        f = g;
                    }
                    args.reverse();
                    let ps: Option<Vec<usize>> = args.iter().map(|a| match &a.kind {
                        ExprKind::Var(v) => params.iter().position(|p| p == v),
                        _ => None,
                    }).collect();
                    Some((self.class_clause(e)?, ps?, base + k))
                })
                .collect();
            if let Some(d) = self.class_defs.get_mut(&tid) {
                d.supers = list;
            }
        }
        // No class holds itself through its clauses: its dictionary would.
        for (name, _, _, span, supers, _) in &pending {
            let Some(tid) = tid_of(name) else { continue };
            if let Some(path) = self.super_cycle(tid) {
                let cur = self.cur.clone();
                let shown: Vec<Text> = path.iter().map(|t| text!("`{}`", self.named_ty(*t))).collect();
                let at = supers.first().map(|e| e.span).unwrap_or(*span);
                let me = self.mark_written(&cur, name, true, &[]);
                let how = if path.len() == 2 { text!("`{me}` has a clause of itself") } else { text!("the clauses go round: {}", shown.joined(" holds ")) };
                self.err(
                    Diagnostic::error("E0375", text!("class `{me}` holds itself through the clauses on its parameters"), at)
                        .with_label(how)
                        .with_help(text!("a class brings the classes its clauses name, so they can't lead back to it; remove one of the clauses")),
                );
                if let Some(d) = self.class_defs.get_mut(&tid) {
                    d.supers.clear();
                }
            }
        }
        for (name, params, members, span, _, kinds) in pending {
            let Some(tid) = tid_of(&name) else { continue };
            // Its types' clauses' dictionaries: fields after its types (#176).
            // Registered first, so a clause of the class itself is found.
            if self.cur == "std.core" && name == "Eq" {
                self.eq_tid = Some(tid);
            }
            let supers = self.class_defs.get(&tid).map(|d| d.supers.clone()).unwrap_or_default();
            let def = ClassDef { module: self.cur.clone(), name, params, members: members.clone(), kinds, tid, span, clauses: Vec::new(), supers };
            self.class_defs.insert(tid, def);
            let tnames = type_names(&members);
            let clauses = type_clauses(&members)
                .iter()
                .enumerate()
                .filter_map(|(j, (t, e))| {
                    let ty = tnames.iter().position(|n| n == t)?;
                    Some((ty, self.class_clause(e)?, tnames.len() + j))
                })
                .collect();
            let mut def = self.class_defs.remove(&tid).unwrap();
            def.clauses = clauses;
            self.register_assoc(&def);
            self.class_defs.insert(tid, def);
            // Its dictionary's fields, before its constructor is elaborated.
            let nfields = m.decls.iter().find_map(|d| match &d.kind {
                DeclKind::Record { name: n, fields, .. } if self.class_defs[&tid].name == n.name => Some(fields.len()),
                _ => None,
            });
            self.register_class_type_eqs(tid, nfields.unwrap_or(0));
        }
        // What its instances give an importer (§6 rule 11).
        let instances = self
            .decl_origin
            .iter()
            .filter_map(|o| match o {
                Origin::InstDict(ix) => Some(self.instance_vis(&self.pending_insts[*ix])),
                _ => None,
            })
            .max();
        let cur = self.cur.clone();
        self.modules.get_mut(&cur).unwrap().instances = instances;
        for (k, (o, id)) in self.decl_origin.clone().iter().zip(ids).enumerate() {
            match (o, id) {
                (Origin::ClassMethod, Some(Sym::Def(d))) => {
                    self.class_methods.insert(*d);
                    self.g.well_known.class_fns.insert(*d);
                }
                (Origin::ClassLemma, Some(Sym::Def(d))) => {
                    self.class_lemmas.insert(*d);
                }
                (Origin::ClassDefault, Some(Sym::Def(d))) => {
                    if let Some(key) = self.default_decls.get(&k) {
                        self.default_defs.insert(*d, key.clone());
                    }
                }
                (Origin::InstMember(_), Some(Sym::Def(d))) => {
                    if let Some(c) = self.default_copies.get(&k) {
                        self.copy_defs.insert(*d, c.clone());
                    }
                    let lemma = matches!(m.decls[k].kind, DeclKind::Lemma { .. });
                    self.def_class.insert(*d, if lemma { "lemma" } else { "function" });
                    if !lemma {
                        self.inst_fns.insert(*d);
                    }
                    // An instance's function is sealed outside its module, as
                    // any function is, unless marked `transparent` (#249).
                    if lemma || self.transparent_members.contains(&k) {
                        self.transparent.insert(*d);
                    }
                }
                (Origin::InstDict(ix), Some(Sym::Def(d))) => {
                    self.transparent.insert(*d);
                    self.register_instance(*ix, *d, ids)
                }
                _ => {}
            }
        }
    }

    /// The type equations between class `tid`'s types (§9.8): each a
    /// rewrite of the side reached through more clauses into the other,
    /// for generic code (`Globals::class_type_eqs`), and an equation of the
    /// dictionary's constructor, wanted at each instance (E0294).
    fn register_class_type_eqs(&mut self, tid: TyId, nfields: usize) {
        let cd = self.class_defs[&tid].clone();
        let Some(&c0) = self.g.tys[tid.0 as usize].ctors.first() else { return };
        let np = self.g.arity_ty(tid);
        let arity = np + nfields;
        let tnames = cd.types();
        for m in &cd.members {
            let ClassMember::Type { name: tn, constraints, .. } = m else { continue };
            for c in constraints {
                let Constraint::Pred(e) = c else { continue };
                if !is_type_eq(e) {
                    continue;
                }
                let ExprKind::Binary(_, a, b) = &e.kind else { continue };
                let sides = [a, b].map(|x| self.class_type_path(&cd, x));
                let [Some(l), Some(r)] = sides else {
                    let bad = if sides[0].is_none() { a } else { b };
                    let help = match tnames.first() {
                        Some(t) => text!("each side is one of the class's types (`{}`), or a class's type of one of them through a clause on it", field_named(t)),
                        None => text!("each side is one of the class's types, or a class's type of one of them through a clause on it"),
                    };
                    self.err(
                        Diagnostic::error("E0370", text!("a type equation on `{}` relates the class's types", field_named(&tn.name)), bad.span)
                            .with_label(text!("not one of the class's types"))
                            .with_help(help),
                    );
                    continue;
                };
                // Wanted at each instance: over the dictionary's type's
                // parameters and its fields.
                let tm = |path: &[(TyId, usize)]| {
                    let (_, t0) = path[0];
                    let mut at = Tm::Var(arity - 1 - (np + t0));
                    let mut class = tid;
                    let mut ty = t0;
                    let mut con = c0;
                    for (k, &(next, t)) in path.iter().enumerate().skip(1) {
                        let field = self.class_defs[&class].clauses.iter().find(|(u, ck, _)| *u == ty && *ck == next).map(|x| x.2).unwrap();
                        let dict = if k == 1 { Tm::Var(arity - 1 - (np + field)) } else { Tm::Field(Rc::new(at.clone()), con, field, crate::core::Pos::NONE) };
                        let dict = Tm::App(Rc::new(dict), Rc::new(crate::core::unit_tm(&self.g)), crate::core::Icit::Expl, Mult::Many, crate::core::Pos::NONE);
                        con = self.g.tys[next.0 as usize].ctors[0];
                        at = Tm::Field(Rc::new(dict), con, t, crate::core::Pos::NONE);
                        class = next;
                        ty = t;
                    }
                    at
                };
                // The path from the class's own dictionary.
                let steps = |path: &[(TyId, usize)]| {
                    let mut out = Vec::new();
                    let mut class = tid;
                    let mut con = c0;
                    let mut ty = path[0].1;
                    for &(next, t) in &path[1..] {
                        let field = self.class_defs[&class].clauses.iter().find(|(u, ck, _)| *u == ty && *ck == next).map(|x| x.2).unwrap();
                        out.push(crate::core::PathStep::Field(con, field));
                        out.push(crate::core::PathStep::Make);
                        class = next;
                        con = self.g.tys[next.0 as usize].ctors[0];
                        ty = t;
                    }
                    out.push(crate::core::PathStep::Field(con, ty));
                    out
                };
                let text = self.mark_written(&self.cur, &self.src_text(e.span), true, &cd.params.iter().map(|p| p.as_str()).collect::<Vec<_>>());
                self.con_teqs.entry(c0).or_default().push(super::tyeq::TyEq { lhs: tm(&l), rhs: tm(&r), text, span: e.span });
                let side = |p: &[(TyId, usize)], x: &Expr| (tnames[p[0].1].clone(), p[0].1, (p.len() > 1).then(|| self.src_text(x.span)));
                let sides = [side(&l, a), side(&r, b)];
                self.class_teqs.entry(c0).or_default().push(super::tyeq::ClassTeq { on: tn.name.clone(), sides });
                // The side reached through more clauses is the other; through
                // as many, the one with later types.
                let order = |p: &[(TyId, usize)]| (p.len(), p.iter().map(|x| x.1).collect::<Vec<_>>());
                let (long, short) = match order(&l).cmp(&order(&r)) {
                    std::cmp::Ordering::Greater => (l, r),
                    std::cmp::Ordering::Less => (r, l),
                    std::cmp::Ordering::Equal => continue,
                };
                let mut long = steps(&long);
                let Some(crate::core::PathStep::Field(lc, li)) = long.pop() else { continue };
                self.g.class_type_eqs.entry((lc, li)).or_default().push((long, steps(&short)));
            }
        }
    }

    /// A side of a type equation between class `cd`'s types: the class's
    /// type `Name` (its index), then each class's type of it, through a
    /// clause on it (`C.Item Part`: `C` and its type's index).
    fn class_type_path(&self, cd: &ClassDef, e: &Expr) -> Option<Vec<(TyId, usize)>> {
        match &e.kind {
            ExprKind::Con(n) => Some(vec![(cd.tid, cd.types().iter().position(|t| t == n)?)]),
            ExprKind::App(f, x) => {
                let ExprKind::Field(q, n) = &f.kind else { return None };
                let class = self.class_named(q, None)?;
                let mut path = self.class_type_path(cd, x)?;
                // The clause on the type before it, in its class.
                let &(prev, ty) = path.last()?;
                if !self.class_defs.get(&prev)?.clauses.iter().any(|(u, ck, _)| *u == ty && *ck == class) {
                    return None;
                }
                path.push((class, self.class_defs.get(&class)?.types().iter().position(|t| *t == n.name)?));
                Some(path)
            }
            _ => None,
        }
    }

    /// The predicates on this module's classes' types (#176), elaborated
    /// once their functions' signatures are (a predicate may use them):
    /// over the class's parameters, its dictionary, and a value of the type.
    pub fn elab_class_type_preds(&mut self) {
        let mut defs: Vec<ClassDef> = self.class_defs.values().filter(|c| c.module == self.cur).cloned().collect();
        defs.sort_by_key(|c| c.span.start);
        for c in defs {
            let Some(&con) = self.g.tys[c.tid.0 as usize].ctors.first() else { continue };
            let tnames = c.types();
            let (cname, pnames) = (c.name.clone(), c.params.clone());
            let to_assoc = |n: &str, s: Span| if tnames.iter().any(|t| t == n) { Some(assoc_use(&cname, &pnames, n, s)) } else { None };
            let none = |_: &str, _: Span| None;
            let nq = |_: &str, _: &str, _: Span| None;
            let arw = Rewrite { var: &none, con: &to_assoc, qualified: &nq, bound: None };
            for (k, m) in c.members.iter().filter(|m| matches!(m, ClassMember::Type { .. })).enumerate() {
                let ClassMember::Type { name: member, constraints, default, .. } = m else { continue };
                // Its default, which an instance leaving it out takes.
                if let Some(dflt) = default {
                    let iface = self.class_type_iface(c.tid, &member.name, super::exposed::Part::Default);
                    let dflt = arw.expr(dflt, &[]);
                    self.in_iface(iface, |el| el.check_exposed_expr(&dflt));
                }
                let (Some(binder), preds) = type_preds(constraints) else { continue };
                if preds.is_empty() {
                    continue;
                }
                self.g.fuel.set(DEFAULT_FUEL);
                let mut cx = Cx::default();
                let params = self.g.tys[c.tid.0 as usize].params.clone();
                let mut pvals = Vec::new();
                for (n, kind) in &params {
                    let kv = self.eval(&cx, kind);
                    let l = cx.bind(n, kv, Mult::Zero);
                    pvals.push(Val::var(l));
                }
                let d = cx.bind("$d", Val::TyCon(c.tid, pvals.into()), Mult::Many);
                // `C.Name a`, as written (its field of the dictionary in scope).
                let tname = &tnames[k];
                let ty = match self.assoc_defs.get(&(c.tid, tname.clone())) {
                    Some(acc) => {
                        let mut v = Val::Neutral(Head::Def(*acc), Rc::new(Vec::new()));
                        for l in 0..params.len() {
                            v = crate::core::app(&self.g, v, Val::var(l), Icit::Expl);
                        }
                        crate::core::app(&self.g, v, Val::var(d), Icit::Impl)
                    }
                    None => crate::core::elim(&self.g, Val::var(d), Elim::Field(con, k)),
                };
                cx.bind(&binder.name, ty, Mult::Many);
                let mut out = Vec::new();
                for p in preds {
                    // Without a base type, an operator on its values is
                    // E0210: both ways to say it (#360).
                    // Its value a local; `code`, the class's function the
                    // help supposes, one too.
                    let l = |x: &str| crate::core::mark(Marked::Local, x);
                    let text = self.mark_written(&self.cur.clone(), &self.src_text(p.span), false, &[binder.name.as_str()]);
                    let code = text!("{} {} {}", l("code"), c.params.iter().map(|p| l(p)).collect::<Vec<_>>().joined(" "), l(&binder.name));
                    let via_fn = super::rename_words(&text, &[(binder.name.clone(), code)]);
                    let shown = self.assoc_defs.get(&(c.tid, member.name.to_string())).map_or_else(|| field_named(&member.name), |d| crate::core::mark(Marked::Def(*d), &member.name));
                    self.in_class_type_pred = Some(text!(
                        "`{shown}` has no operations of its own: give it a base type, as in `type {shown} : {u}~{int}, {text}`, or reach its values through one of the class's functions, as in `{via_fn}`",
                        u = l(&binder.name),
                        int = self.prelude_named("Int"),
                    ));
                    let e = arw.expr(p, std::slice::from_ref(&binder.name));
                    let iface = self.class_type_iface(c.tid, &member.name, super::exposed::Part::Condition);
                    out.push(self.in_iface(iface, |el| el.elab_pred(&mut cx, &e, false)));
                    self.solve_deferred();
                }
                self.in_class_type_pred = None;
                for p in &mut out {
                    p.tm = crate::core::zonk_metas(&self.g, cx.lvl(), &p.tm);
                }
                // Whether they can all hold (E0457).
                let mut all = cx.clone();
                for p in &out {
                    let v = self.fact(&all, &p.tm);
                    all.assume(v);
                }
                let conds = out.iter().map(|p| Some(p.text.clone())).collect();
                let kind = VacuityKind::ClassType { subject: local_named(&binder.name) };
                self.ask_vacuity(&all, kind, &format!("{cname}.{}", member.name), member.span, conds, None);
                self.class_type_preds.insert((con, k), out);
            }
        }
    }

    /// Its types' base types (#360), elaborated over the class's parameters
    /// and a dictionary (its other types are read from it). Typings of the
    /// one value combine, as a parameter's do: they must agree (E0372). A
    /// base type that reaches its own type is E0370.
    /// This module's classes' types' base types, once the classes'
    /// parameters are bound.
    pub fn register_module_type_bases(&mut self) {
        let mut defs: Vec<ClassDef> = self.class_defs.values().filter(|c| c.module == self.cur).cloned().collect();
        defs.sort_by_key(|c| c.span.start);
        for c in defs {
            self.register_type_bases(&c);
        }
    }

    fn register_type_bases(&mut self, c: &ClassDef) {
        // A class's type's typing names its values in its predicates, as an
        // alias's binder does: `ghost` and `own` do nothing there.
        for m in &c.members {
            if let ClassMember::Type { constraints, .. } = m {
                for t in constraints {
                    if let Constraint::Typed { mult, kw, .. } = t {
                        self.no_effect(*mult, *kw, "a class's type's binder", text!("its binder names the type's values in its predicates"), None);
                    }
                }
            }
        }
        let Some(&con) = self.g.tys[c.tid.0 as usize].ctors.first() else { return };
        if let Some((t, path, span)) = base_cycle(&c.members, &c.params) {
            let through = if path.len() > 1 { text!(", through `{}`", path[1..].iter().map(|x| field_named(x)).collect::<Vec<_>>().joined("`, `")) } else { Text::new() };
            let t = field_named(&t);
            self.err(
                Diagnostic::error("E0370", text!("the base type of `{t}` mentions `{t}` itself{through}"), span)
                    .with_label(text!("no type can be a refinement of a type built from itself"))
                    .with_help(text!("give `{t}` a base type that doesn't mention it")),
            );
            return;
        }
        let tnames = c.types();
        let params = self.g.tys[c.tid.0 as usize].params.clone();
        let none = |_: &str, _: Span| None;
        let nq = |_: &str, _: &str, _: Span| None;
        let to_field = |n: &str, s: Span| if tnames.iter().any(|t| t == n) { Some(var(&assoc_field_name(n), s)) } else { None };
        let rw = Rewrite { var: &none, con: &to_field, qualified: &nq, bound: None };
        for (k, m) in c.members.iter().filter(|m| matches!(m, ClassMember::Type { .. })).enumerate() {
            let ClassMember::Type { name, constraints, .. } = m else { continue };
            let bs = type_bases(&name.name, constraints);
            if bs.is_empty() {
                continue;
            }
            // The class's parameters, a dictionary, and its types read from it.
            let mut cx = Cx::default();
            let mut pvals = Vec::new();
            for (n, kind) in &params {
                let kv = self.eval(&cx, kind);
                let l = cx.bind(n, kv, Mult::Zero);
                pvals.push(Val::var(l));
            }
            let d = cx.bind("$d", Val::TyCon(c.tid, pvals.clone().into()), Mult::Zero);
            for tn in &tnames {
                let Some(&acc) = self.assoc_defs.get(&(c.tid, tn.clone())) else { continue };
                let mut v = Val::Neutral(Head::Def(acc), Rc::new(Vec::new()));
                for p in &pvals {
                    v = crate::core::app(&self.g, v, p.clone(), Icit::Expl);
                }
                v = crate::core::app(&self.g, v, Val::var(d), Icit::Impl);
                cx.define(&assoc_field_name(tn), Val::Univ(0), v, Mult::Zero);
            }
            let n = params.len() + 1;
            let mut first: Option<(Val, &Expr)> = None;
            let mut tms = Vec::new();
            for b in bs {
                let iface = self.class_type_iface(c.tid, &name.name, super::exposed::Part::Base);
                let t = self.in_iface(iface, |el| el.elab_type(&mut cx, &rw.expr(b, &[])));
                if matches!(t, Tm::Error) {
                    continue;
                }
                let v = self.eval(&cx, &t);
                match &first {
                    Some((f, fe)) if unify(&self.g, cx.lvl(), f, &v).is_err() => {
                        let u = self.mark_written(&self.cur.clone(), &name.name, true, &[]);
                        let (a, bt) = (self.src_marked(&cx, fe.span, true), self.src_marked(&cx, b.span, true));
                        self.err(
                            Diagnostic::error("E0372", text!("the value of `{u}` is given two types that don't agree: `{a}` and `{bt}`"), b.span)
                                .with_label(text!("it already has the type `{a}`"))
                                .with_help(text!(
                                    "each typing may refine the base type, as `{}` does, but they must have one base type",
                                    self.prelude_example("u~Int, u~Nat", true)
                                )),
                        );
                        continue;
                    }
                    Some(_) => {}
                    None => first = Some((v.clone(), b)),
                }
                tms.push(quote(&self.g, n, &v));
            }
            if !tms.is_empty() {
                self.g.type_bases.insert((con, k), tms);
            }
        }
    }

    /// Whether `goal`, `part` of what a class asks of its type's values, is
    /// proved at this check, `lemma`. A default's is proved in the class
    /// (`lemma` its key), unless it depends on the class's functions: that
    /// is left to each instance taking the default, which proves only that.
    fn asked_here(&mut self, lvl: usize, lemma: &str, part: &str, goal: &Val) -> bool {
        if let Some((key, _)) = self.taken_checks.get(lemma) {
            // A base type's own refinement, by its place among them.
            let base = part.split(' ').next().unwrap_or_default();
            if self.refill_of(lemma, base).is_some() {
                return true;
            }
            return self.left_to_instances.contains(&(key.clone(), part.to_string()));
        }
        let Some(dict) = self.default_dict.filter(|_| lemma.ends_with(MEETS)) else { return true };
        let goal = zonk_metas(&self.g, lvl, &quote(&self.g, lvl, goal));
        // One about the class's functions doesn't fit the default's values:
        // those take any instance's type.
        fn unfit(t: &Tm) -> bool {
            matches!(t, Tm::Error) || t.any_sub(|x, _| unfit(x))
        }
        if unfit(&goal) || has_meta(&goal) || self.reads_function(&goal, lvl, dict) {
            self.left_to_instances.insert((lemma.trim_end_matches(MEETS).to_string(), part.to_string()));
            return false;
        }
        true
    }

    /// What the check `lemma` of an instance's type asks again with the
    /// types the instance gives: the whole of it, or its base type `base`
    /// (`base0`); the place of errors in it.
    pub(super) fn refill_of(&self, lemma: &str, base: &str) -> Option<Span> {
        self.refills.get(lemma).or_else(|| self.refills.get(&format!("{}{base}", lemma.strip_suffix("base")?))).copied()
    }

    /// Whether `t`, over `lvl` locals, depends on the functions of the
    /// dictionary at level `dict`, or of one it brings: it has the
    /// dictionary other than to read a class's type from it.
    fn reads_function(&self, t: &Tm, lvl: usize, dict: usize) -> bool {
        match t {
            Tm::Var(i) => lvl.checked_sub(i + 1) == Some(dict),
            Tm::Field(_, c, i, _) if self.g.is_type_field(*c, *i) => false,
            Tm::App(..) if matches!(t.head(), Tm::Def(d) if self.g.assoc_def(*d).is_some_and(|(_, _, n)| t.spine().1.len() == n + 1)) => false,
            _ => t.any_sub(|x, k| self.reads_function(x, lvl + k, dict)),
        }
    }

    /// What the class asks of its type is asked of the default `t`, for
    /// every type the class allows (§9.8): its clauses, its equations, its
    /// base types and its predicates.
    pub(super) fn check_type_default(&mut self, cx: &mut Cx, asked: &TypeDefault, t: Val) {
        if self.type_in_error(cx.lvl(), &t) {
            return;
        }
        let Some(Sym::Ty(tid)) = self.resolve(&asked.class, true) else { return };
        let Some(class) = self.class_defs.get(&tid).cloned() else { return };
        let Some(&con) = self.g.tys[tid.0 as usize].ctors.first() else { return };
        // The clause on the class's parameters: their types, its dictionary.
        let clause = cx.locals.iter().enumerate().find_map(|(l, x)| match self.force(&x.ty) {
            Val::TyCon(c, args) if c == tid => Some((l, args.to_vec())),
            _ => None,
        });
        let Some((dict, params)) = clause else { return };
        let field = assoc_field_name(&asked.name);
        let Some(at) = self.g.cons[con.0 as usize].fields.iter().position(|f| *f.0 == *field) else { return };
        // The class's types, read from its dictionary.
        let reads: HashMap<usize, DefId> =
            (0..self.g.defs.len() as u32).map(DefId).filter_map(|d| self.g.assoc_def(d).filter(|(c, _, _)| *c == con).map(|(_, k, _)| (k, d))).collect();
        // The defaults it is checked at. One with an error is reported by
        // its own check, and what follows from it isn't.
        let mut at_defaults = HashMap::new();
        for (name, e) in &asked.relied {
            let known = self.trial(|e2| {
                let n = e2.diags.len();
                let t = e2.check(&mut cx.clone(), e, &Val::Univ(0), false);
                e2.solve_deferred();
                let t = zonk_metas(&e2.g, cx.lvl(), &t);
                (!has_meta(&t) && !e2.diags[n..].iter().any(|(_, d)| d.is_error())).then_some(t)
            });
            let Some(t) = known else { return };
            at_defaults.insert(assoc_field_name(name), self.eval(cx, &t));
        }
        // The dictionary of an instance taking these defaults and no others.
        let mut env = params.clone();
        for k in 0..self.g.cons[con.0 as usize].fields.len() {
            let name = &self.g.cons[con.0 as usize].fields[k].0;
            let v = if k == at {
                t.clone()
            } else if let Some(t) = at_defaults.get(&**name) {
                t.clone()
            } else if let Some((_, c, _)) = class.clauses.iter().find(|(ty, _, f)| *ty == at && *f == k) {
                let dom = Val::TyCon(*c, vec![t.clone()].into());
                let meta = self.fresh_meta(cx);
                let v = self.eval(cx, &meta);
                let before = self.inst_reqs.len();
                self.note_dict(cx, &v, &dom, asked.span);
                if let Some(r) = self.inst_reqs.get_mut(before) {
                    r.delayed = true;
                }
                // Made when asked for, `() -> D Name`.
                let made = rename_free(&meta, 0, &|i| i + 1);
                self.eval(cx, &Tm::Lam(Rc::from("_"), Mult::Many, Icit::Expl, Rc::new(made)))
            } else if let Some(d) = reads.get(&k) {
                // As a message shows it, `C.Name a`.
                let args = params.iter().map(|p| (quote(&self.g, cx.lvl(), p), Icit::Expl)).chain([(cx.var(dict), Icit::Impl)]);
                let t = args.fold(Tm::Def(*d), |f, (a, i)| Tm::App(Rc::new(f), Rc::new(a), i, Mult::Zero, crate::core::Pos::NONE));
                self.eval(cx, &t)
            } else {
                crate::core::field(&self.g, Val::var(dict), con, k)
            };
            env.push(v);
        }
        let args: Vec<Rc<Tm>> = env.iter().map(|v| Rc::new(quote(&self.g, cx.lvl(), v))).collect();
        self.want_con_teqs(cx, con, &args, asked.span);
        let Some(x) = &asked.value else { return };
        let lemma = format!("{}{MEETS}", asked.key);
        let given = self.src_text(asked.span);
        let full = format!("{}.{}", asked.class, asked.name);
        self.class_type_checks.insert(lemma.clone(), (full.clone(), given.clone()));
        self.default_dict = Some(dict);
        cx.bind(x, t, Mult::Many);
        if asked.bases.is_empty() || self.class_type_base_holds(cx, &lemma, &asked.bases, x, true, asked.span) {
            for (k, p) in asked.preds.iter().enumerate() {
                let stated = self.trial(|e| {
                    let mut cx = cx.clone();
                    let n = e.diags.len();
                    let p = e.elab_pred(&mut cx, p, false);
                    e.solve_deferred();
                    (e.inst_reqs.is_empty() && e.waiting.is_empty() && !e.diags[n..].iter().any(|(_, d)| d.is_error())).then_some(p)
                });
                let part = k.to_string();
                let Some(p) = stated else {
                    self.left_to_instances.insert((asked.key.clone(), part));
                    continue;
                };
                let goal = self.eval(cx, &p.tm);
                if self.asked_here(cx.lvl(), &lemma, &part, &goal) {
                    let cur = self.cur.clone();
                    let kind = ObKind::ClassType { name: self.class_type_named(&cur, &full).0, given: self.mark_written(&cur, &given, true, &[]), base: None };
                    let text = self.text_marked(cx, cx.lvl(), &p.text, false, &[]);
                    self.oblige(cx, asked.span, kind, text, goal, None);
                }
            }
        }
        self.default_dict = None;
    }

    /// At an instance, whether its type for a class's type with a base type
    /// (#360) is the base, up to refinement (E0201 if not, reported by the
    /// base's own check, `own`); there, each of the base's predicates must
    /// hold of every value of it, `x`, a local of `cx` (E0450).
    #[allow(clippy::too_many_arguments)]
    pub fn class_type_base_holds(&mut self, cx: &Cx, lemma: &str, bases: &[Expr], x: &str, own: bool, span: Span) -> bool {
        let Some(l) = cx.locals.iter().rposition(|loc| *loc.name == *x) else { return false };
        // The base types at this instance: its types for the class's
        // parameters and for its types.
        let mut bcx = cx.clone();
        let n = self.diags.len();
        let tys: Vec<Val> = bases.iter().map(|b| {
            let t = self.elab_type(&mut bcx, b);
            self.eval(&bcx, &t)
        }).collect();
        // Its errors are the class's, reported there.
        self.forget_diags(n);
        let Some(base) = tys.first().cloned() else { return false };
        let t = cx.locals[l].ty.clone();
        let (full, _) = self.class_type_checks.get(lemma).cloned().unwrap_or_default();
        let (name, short) = self.class_type_named(&self.cur.clone(), &full);
        let given = self.show_val(cx, &cx.locals[l].ty);
        // Its values must be the base's: a refinement inside it (`List U8`)
        // must hold of every value there.
        let shown = self.show_written(cx, &base);
        let kind = ObKind::ClassType { name: name.clone(), given: given.clone(), base: Some(shown) };
        let refill = self.refill_of(lemma, "base0");
        let before = self.obligations.len();
        let fits = unify(&self.g, cx.lvl(), &base, &t).is_ok() && (!own || self.refined_implies_inside(cx, &base, &t, refill.unwrap_or(span), kind).is_none());
        for o in self.obligations.split_off(before) {
            if self.asked_here(o.cx.lvl(), lemma, "base0 inside", &o.goal) {
                self.obligations.push(o);
            }
        }
        if !fits {
            // A default's is the class's error, reported there.
            if own && (refill.is_some() || !self.taken_checks.contains_key(lemma)) {
                let b = self.show_written(cx, &base);
                let d = Diagnostic::error("E0201", text!("`{name}` must be `{b}`, or a refinement of it, but `{given}` is not"), refill.unwrap_or(span))
                    .with_label(text!("`{short}` is `{given}` here"))
                    .with_help(text!("give `{short}` the type `{b}`, or a refinement of it"));
                self.err(d);
            }
            return false;
        }
        if !own {
            return true;
        }
        // Each base type's own refinement (`Nat`'s `n >= 0`), at the value.
        for (n, base) in tys.iter().enumerate() {
        let peeled = self.peel(base);
        if let Some((alias, args)) = self.refined_alias(&peeled) {
            for c in self.alias_chain(Some(cx), alias, args) {
                let text = super::rename_words(&c.pred.text, &self.alias_names(cx, c.alias, &c.args, &local_named(x)));
                let notes = c.notes(&text, &self.g);
                let mut env = c.args;
                env.push(Val::var(l));
                let goal = self.inst_pred(&c.pred, env);
                let part = format!("base{n} {}", crate::core::plain(&c.pred.text));
                if self.asked_here(cx.lvl(), lemma, &part, &goal) {
                    let at = self.refill_of(lemma, &format!("base{n}")).unwrap_or(span);
                    self.oblige_noted(cx, at, ObKind::ClassType { name: name.clone(), given: given.clone(), base: None }, text, goal, notes);
                }
            }
        }
        }
        true
    }

    /// A class's types (#133): for each, `C.Name`, the definition
    /// `\t {d~C t} -> d.$Name` of type `t~K -> {C t} -> Type`, `K` the
    /// kind of the class's parameter; with several parameters (#145),
    /// `\s h {d~C s h} -> d.$Name`.
    fn register_assoc(&mut self, c: &ClassDef) {
        let Some(&con) = self.g.tys[c.tid.0 as usize].ctors.first() else { return };
        let kind_of = |param: &str| {
            let arity = param_arity(&c.kinds, &c.members, param);
            let mut kind = Tm::Univ(0);
            for _ in 0..arity {
                kind = Tm::Pi(Rc::from("_"), Mult::Many, Icit::Expl, Rc::new(Tm::Univ(0)), Rc::new(kind), Arrow::Fn);
            }
            kind
        };
        let kinds: Vec<Tm> = c.params.iter().map(|p| kind_of(p)).collect();
        let n = c.params.len();
        // Its types are the dictionary's first fields.
        for (k, t) in c.types().iter().enumerate() {
            let d = self.new_def(&format!("{}.{t}", c.name));
            // Under the parameters, parameter `i` is `Var(n - 1 - i)`.
            let dict = Tm::TyConApp(c.tid, (0..n).map(|i| Tm::Var(n - 1 - i)).collect());
            let mut ty = Tm::Pi(Rc::from("$d"), Mult::Many, Icit::Impl, Rc::new(dict), Rc::new(Tm::Univ(0)), Arrow::Fn);
            let mut body = Tm::Lam(Rc::from("$d"), Mult::Many, Icit::Impl, Rc::new(Tm::Field(Rc::new(Tm::Var(0)), con, k, crate::core::Pos::NONE)));
            for (p, kind) in c.params.iter().zip(&kinds).rev() {
                ty = Tm::Pi(Rc::from(p.as_str()), Mult::Zero, Icit::Expl, Rc::new(kind.clone()), Rc::new(ty), Arrow::Fn);
                body = Tm::Lam(Rc::from(p.as_str()), Mult::Zero, Icit::Expl, Rc::new(body));
            }
            let info = &mut self.g.defs[d.0 as usize];
            info.ty = ty;
            info.body = Some(body);
            info.free = true;
            self.transparent.insert(d);
            self.assoc_defs.insert((c.tid, t.clone()), d);
        }
        // Those a default names: elaborated with their own filled in, where
        // they have one.
        for m in &c.members {
            let ClassMember::Type { default: Some(e), .. } = m else { continue };
            for (n, at) in class_types_in(&c.members, e) {
                self.index_class_type(None, c.tid, self.assoc_defs[&(c.tid, n)], at);
            }
        }
    }

    /// Who can name an instance's class and all its types (§6 rule 11): the
    /// narrowest of their visibilities. What doesn't resolve counts as
    /// seen by all, its error being reported where it is written.
    fn instance_vis(&self, p: &PendingInst) -> Vis {
        let ty_vis = |sym: Option<Sym>| match sym {
            Some(Sym::Ty(t)) => {
                let ti = &self.g.tys[t.0 as usize];
                self.modules.get(&*ti.module).map_or(Vis::Public, |mi| {
                    if mi.exported_types.contains(&*ti.name) {
                        Vis::Public
                    } else if mi.internal_types.contains(&*ti.name) {
                        Vis::Package
                    } else {
                        Vis::Private
                    }
                })
            }
            _ => Vis::Public,
        };
        let class = ty_vis(p.class.map(Sym::Ty).or_else(|| self.resolve(&p.class_name, true)));
        let tys = p.heads.iter().map(|head| {
            let mut h = head;
            while let ExprKind::App(f, _) = &h.kind {
                h = f;
            }
            ty_vis(self.type_named(h, None))
        });
        tys.fold(class, Vis::min)
    }

    fn register_instance(&mut self, ix: usize, def: DefId, ids: &[Option<Sym>]) {
        let p = self.pending_insts[ix].clone();
        self.dict_defs.insert(def);
        self.g.well_known.dict_fns.insert(def);
        let class = match p.class {
            Some(t) => t,
            None => match self.resolve(&p.class_name, true) {
                Some(Sym::Ty(t)) if self.class_defs.contains_key(&t) => t,
                _ => return,
            },
        };
        // Each type: its type constructor and variables, or a variable.
        let mut pats = Vec::new();
        for head in &p.heads {
            let mut args = Vec::new();
            let mut h = head;
            while let ExprKind::App(f, a) = &h.kind {
                args.push(a);
                h = f;
            }
            args.reverse();
            let pos = |e: &Expr| match &e.kind {
                ExprKind::Var(v) => p.vars.iter().position(|x| x == v),
                _ => None,
            };
            let key = match &h.kind {
                ExprKind::Var(v) if args.is_empty() => {
                    let Some(k) = p.vars.iter().position(|x| x == v) else { return };
                    pats.push(InstPat::Var(k));
                    continue;
                }
                // `()` is `Unit` (§9.5).
                ExprKind::Tuple(xs) if xs.is_empty() => match self.g.well_known.unit {
                    Some(u) => u,
                    None => return,
                },
                ExprKind::Tuple(xs) => {
                    let vs: Option<Vec<usize>> = xs.iter().map(pos).collect();
                    let Some(vs) = vs else { return };
                    let Some(pair) = self.g.well_known.pair else { return };
                    pats.push(InstPat::Head(pair, vs));
                    continue;
                }
                ExprKind::Con(_) | ExprKind::Field(..) => match self.type_named(h, None) {
                    Some(Sym::Ty(t)) => t,
                    Some(Sym::Def(_)) => {
                        self.err(
                            Diagnostic::error("E0281", text!("`instance {}` is for a type alias", self.head_shown(&self.cur.clone(), &p.text)), head.span)
                                .with_help(text!("write the instance for the type the alias stands for: the class at the alias uses it, where its signature shows that the values it gives are of the alias")),
                        );
                        return;
                    }
                    _ => return,
                },
                _ => return,
            };
            let vs: Option<Vec<usize>> = args.iter().map(|a| pos(a)).collect();
            let Some(vs) = vs else { return };
            pats.push(InstPat::Head(key, vs));
        }
        let Some(InstPat::Head(key, _)) = pats.first().cloned() else { return };
        // Rust's orphan rule (#615 b, RFC 2451), by package: the class is
        // this package's, or one of the types is, with no bare variable
        // before it (#145).
        let pkg = self.package_of(&self.cur);
        let class_pkg = self.package_of(&self.class_defs[&class].module);
        let pkg_of = |e: &Self, t: &HeadKey| e.package_of(&e.g.tys[t.0 as usize].module);
        if pkg != class_pkg {
            let cname = self.named_ty(class);
            let cur = self.cur.clone();
            let inst = self.head_shown(&cur, &p.text);
            let local = pats.iter().position(|q| matches!(q, InstPat::Head(k, _) if pkg_of(self, k) == pkg));
            let var_before = pats.iter().take(local.unwrap_or(0)).position(|q| matches!(q, InstPat::Var(_)));
            match (local, var_before) {
                (Some(_), None) => {}
                (Some(l), Some(v)) => {
                    let shown = |e: &Expr| self.head_shown(&cur, self.src_text(e.span).trim());
                    let (vt, lt) = (shown(&p.heads[v]), shown(&p.heads[l]));
                    self.err(
                        Diagnostic::error("E0282", text!("`instance {inst}` must be in the package of `{cname}` or of one of its types"), p.heads[v].span)
                            .with_label(text!("`{vt}` comes before `{lt}`, this package's type"))
                            .with_help(text!("an instance whose types begin with a type variable could overlap another package's; put this package's type before any variable")),
                    );
                    return;
                }
                (None, _) => {
                    let (msg, label, help) = if p.heads.len() == 1 {
                        (
                            text!("`instance {inst}` must be in the package of `{cname}` or of the type"),
                            text!("neither is declared in this package"),
                            text!("an instance goes with its class or its type, so there is only ever one (Rust's orphan rule); wrap the type in a record of your own to give it this instance"),
                        )
                    } else {
                        (
                            text!("`instance {inst}` must be in the package of `{cname}` or of one of its types"),
                            text!("none of them is declared in this package"),
                            text!("an instance goes with its class or one of its types (Rust's orphan rule); wrap a type in a record of your own to give it this instance"),
                        )
                    };
                    self.err(Diagnostic::error("E0282", msg, p.span).with_label(label).with_help(help));
                    return;
                }
            }
        }
        // `Debug` (#126): every type has the derived instance, which only
        // the type's own module, or the class's (`std.string`'s instance
        // for the prelude's `String`), may replace, with no context.
        let cdef = &self.class_defs[&class];
        let is_debug = cdef.module == "std.string" && cdef.name == "Debug";
        if is_debug {
            let ty_module = self.g.tys[key.0 as usize].module.to_string();
            let cur = self.cur.clone();
            let shown = self.head_shown(&cur, self.src_text(p.heads[0].span).trim());
            let inst = self.head_shown(&cur, &p.text);
            let debug = self.named_ty(class);
            if ty_module != self.cur && cdef.module != self.cur {
                self.err(
                    Diagnostic::error("E0283", text!("`instance {inst}` overlaps the derived instance of `{shown}`"), p.span)
                        .with_label(text!("`{shown}` is declared in `{}`", module_named(&ty_module)))
                        .with_help(text!("every type has a derived `{debug}`; only `{shown}`'s own module, `{}`, may replace it", module_named(&ty_module))),
                );
                return;
            }
            if !p.context.is_empty() {
                self.err(
                    Diagnostic::error("E0281", text!("`instance {inst}` can't have a context"), p.span)
                        .with_help(text!("`{}` works at every type without a clause; remove the context", self.std_named("std.string", "debug"))),
                );
                return;
            }
        }
        // No two instances whose types can be the same (#145): at each
        // position the same type constructor, or a variable in either.
        let same = |a: &InstPat, b: &InstPat| match (a, b) {
            (InstPat::Head(x, _), InstPat::Head(y, _)) => x == y,
            _ => true,
        };
        if let Some(other) = self.instances.get(&(class, key)).and_then(|v| v.iter().find(|o| o.pats.iter().zip(&pats).all(|(a, b)| same(a, b)))) {
            let (om, os) = (other.module.clone(), other.span);
            let help = if p.heads.len() == 1 {
                text!(
                    "a type has one instance of each class; give the other order through a wrapper type, or `{}`/`{}`",
                    self.std_named("std.collection.list", "sort_as"),
                    self.std_named("std.collection.list", "sort_by")
                )
            } else {
                text!("no two instances of a class may match the same types; make one of them for other types")
            };
            let (inst, other) = (self.head_shown(&self.cur.clone(), &p.text), self.head_shown(&om, &other.text));
            self.err(
                Diagnostic::error("E0283", text!("`instance {inst}` overlaps another instance"), p.span)
                    .with_label(text!("overlaps `{other}`"))
                    .with_secondary_in(om, os, text!("`{other}` is declared here"))
                    .with_help(help),
            );
            return;
        }
        let context: Vec<(TyId, Vec<usize>)> = p
            .context
            .iter()
            .filter_map(|(c, vs)| match self.resolve(c, true) {
                Some(Sym::Ty(t)) if self.class_defs.contains_key(&t) => {
                    Some((t, vs.iter().map(|v| p.vars.iter().position(|x| x == v)).collect::<Option<Vec<_>>>()?))
                }
                _ => None,
            })
            .collect();
        let members: HashMap<String, DefId> = p
            .members
            .iter()
            .filter_map(|(n, k)| match ids.get(*k) {
                Some(Some(Sym::Def(d))) => Some((n.clone(), *d)),
                _ => None,
            })
            .collect();
        for d in members.values() {
            self.inst_member_of.insert(*d, def);
            // Using the dictionary may rely on the lemmas (termination, #615).
            if self.def_class.get(d) == Some(&"lemma") {
                self.calls.push(CallRec { caller: def, callee: *d, args: Vec::new(), same: Vec::new(), span: p.span, conds: Vec::new(), through: None, used: Vec::new(), code: true, compared: None });
            }
        }
        if let (true, t, Some(f)) = (is_debug, key, members.get("debug")) {
            self.g.well_known.debug_insts.push((t, *f));
        }
        self.dicts_to_describe.push(def);
        if self.is_build(class) {
            self.g.builds.insert(key);
        }
        self.instances.entry((class, key)).or_default().push(InstInfo {
            class,
            def,
            module: self.cur.clone(),
            span: p.span,
            n_vars: p.vars.len(),
            pats,
            context,
            members,
            text: p.text.clone(),
        });
    }

    /// What is known of `ty`: its type constructor and arguments.
    pub(super) fn shape(&self, lvl: usize, ty: &Val) -> Shape {
        match self.force(ty) {
            // Without its header's dictionaries (#385): an instance's head
            // names its parameters only.
            Val::TyCon(t, _) if Some(t) == self.g.well_known.undecided => Shape::Unknown,
            Val::TyCon(t, args) => {
                let ti = &self.g.tys[t.0 as usize];
                Shape::Known(t, args[..args.len().min(ti.params.len() - ti.dicts)].to_vec())
            }
            // A type constructor not applied to its last argument (`List`
            // for `Functor`, M25): `\y -> T … y`.
            Val::Lam(_, _, _, c) => {
                // The argument, the next local: `ty` mentions only those
                // before it, and the shape must too.
                let is_last = |a: &Val| matches!(a, Val::Neutral(Head::Var(v), sp) if *v == lvl && sp.is_empty());
                match self.force(&apply_closure(&self.g, &c, Val::var(lvl))) {
                    Val::TyCon(t, _) if Some(t) == self.g.well_known.undecided => Shape::Unknown,
                    // The parameter it takes last (§9.8: its header's
                    // dictionaries come right after what their clauses
                    // mention), without the dictionaries.
                    Val::TyCon(t, args)
                        if self.g.ty_order(t).last().is_some_and(|s| {
                            !self.g.is_ty_dict(t, *s)
                                && args.get(*s).is_some_and(is_last)
                        }) =>
                    {
                        let s = *self.g.ty_order(t).last().unwrap();
                        let kept: Vec<Val> = args.iter().enumerate().filter(|(k, _)| *k != s && !self.g.is_ty_dict(t, *k)).map(|(_, a)| a.clone()).collect();
                        // One that varies with the last (`\y -> T y y`): no
                        // `T a`. One that may, by what an unknown turns out
                        // to be (`\y -> T (?m y) y`): not known yet.
                        let varies = kept.iter().map(|a| depends_on_last(&zonk_metas(&self.g, lvl + 1, &quote(&self.g, lvl + 1, a)), 0)).max();
                        match varies {
                            Some(Depends::Yes) => Shape::Other,
                            Some(Depends::Maybe) => Shape::Unknown,
                            Some(Depends::No) | None => Shape::Known(t, kept),
                        }
                    }
                    // `\y -> ?m y`: not known yet (an unknown pruned of a
                    // `match` arm's locals).
                    Val::Neutral(Head::Meta(_), _) => Shape::Unknown,
                    _ => Shape::Other,
                }
            }
            Val::Neutral(Head::Meta(_), _) => Shape::Unknown,
            _ => Shape::Other,
        }
    }

    /// A dictionary for `class` at `tys`, as a term at level `lvl`: one in
    /// scope, or an instance's, with its context found the same way. An
    /// instance is chosen once the types are known wherever it names a type
    /// constructor (#145); until then the request waits.
    ///
    /// However deeply the types nest: an instance's context is at parts of
    /// the types asked, so finding it ends. A type's header clause can ask
    /// for more (`record T a : C (T (List a))`): a request that needs one
    /// of the requests being found (`outer`) again, or one that grows from
    /// it (the earlier one's types embed in its), never ends, and has no
    /// dictionary.
    pub(super) fn find_dict(&mut self, req: &InstReq, class: TyId, tys: &[Val], outer: &mut Vec<(TyId, Vec<Tm>)>) -> Result<Tm, NoDict> {
        // Ghost code compares any values: `Eq` holds of every type there.
        if req.ghost && Some(class) == self.eq_class() && tys.len() == 1 {
            return Ok(self.eq_dict(req.lvl, &tys[0]));
        }
        let key: Vec<Tm> = tys.iter().map(|t| quote(&self.g, req.lvl, &self.force(t))).collect();
        // `Eq` asked again for a type it is being found for: it holds there
        // if it holds of everything else the type holds (#1274).
        if Some(class) == self.eq_class() && outer.iter().any(|(c, k)| *c == class && k.len() == key.len() && k.iter().zip(&key).all(|(a, b)| tm_eq(a, b))) {
            return Ok(self.eq_dict(req.lvl, &tys[0]));
        }
        if outer.iter().any(|(c, k)| *c == class && k.len() == key.len() && k.iter().zip(&key).all(|(a, b)| embeds(a, b))) {
            return Err(NoDict::None);
        }
        outer.push((class, key));
        let r = self.find_dict_in(req, class, tys, outer);
        outer.pop();
        r
    }

    fn find_dict_in(&mut self, req: &InstReq, class: TyId, tys: &[Val], outer: &mut Vec<(TyId, Vec<Tm>)>) -> Result<Tm, NoDict> {
        let asked: Vec<Val> = tys.iter().map(|t| force_meta(&self.g, t.clone())).collect();
        let tys: Vec<Val> = tys.iter().map(|t| self.force(t)).collect();
        let shown: Vec<String> = tys.iter().map(|t| format!("{:?}", quote(&self.g, req.lvl, t))).collect();
        let shapes: Vec<Shape> = tys.iter().map(|t| self.shape(req.lvl, t)).collect();
        // A known type's dictionary is its instance's (coherence); one in
        // scope is used for types that aren't all known.
        let concrete = shapes.iter().all(|s| matches!(s, Shape::Known(..)));
        // One a dictionary in scope holds, through the clauses on its
        // class's parameters (#1272): `Applicative m` of `Monad m`. Used
        // even where the clause is written too: it is the same clause, one
        // dictionary to the prover.
        let held = if concrete { Vec::new() } else { self.held_dicts(req) };
        for (c, ts, t) in &held {
            if *c == class && ts.len() == tys.len() && ts.iter().zip(&shown).all(|(t, s)| format!("{:?}", quote(&self.g, req.lvl, &self.force(t))) == *s) {
                return Ok(t.clone());
            }
        }
        // `Eq`'s dictionaries hold nothing, so one in scope is as good as
        // one made from the type's parts, at a known type too: a class's
        // function's clause `Eq Elem`, at an instance whose `Elem` is
        // `(k, v)`, compares pairs.
        let eq = Some(class) == self.eq_class();
        for (k, (l, c, ts)) in req.given.iter().enumerate().filter(|_| !concrete || eq) {
            if *c == class && ts.len() == tys.len() && ts.iter().zip(&shown).all(|(t, s)| format!("{:?}", quote(&self.g, req.lvl, &self.force(t))) == *s) {
                // The use's own dictionary, not one its instance's context needs.
                if outer.len() == 1 && req.class == class {
                    self.note_own_ref(req, class, k);
                }
                return Ok(Tm::Var(req.lvl - l - 1));
            }
        }
        // A class's type read from a dictionary not known (`Seq.Elem s`):
        // a clause declared on it is a field of that dictionary (#176).
        if let Some(t) = self.clause_of_class_type(req.lvl, req.holder, class, &tys) {
            return Ok(t);
        }
        // `Eq` at a type without an instance of its own: from its parts.
        if Some(class) == self.eq_class() {
            if let Some(r) = self.eq_structural(req, &tys[0], outer) {
                return r;
            }
        }
        // One in scope that may still be meant, once the unknown types are known.
        let unknown = shapes.iter().any(|s| matches!(s, Shape::Unknown));
        if unknown && !concrete {
            let given = req.given.iter().map(|(_, c, ts)| (*c, ts));
            let maybe = given.chain(held.iter().map(|(c, ts, _)| (*c, ts))).any(|(c, ts)| {
                c == class
                    && ts.len() == tys.len()
                    && ts.iter().zip(&shown).zip(&shapes).all(|((t, s), sh)| matches!(sh, Shape::Unknown) || format!("{:?}", quote(&self.g, req.lvl, &self.force(t))) == *s)
            });
            if maybe {
                return Err(NoDict::Unknown);
            }
        }
        let key = match shapes.first() {
            Some(Shape::Known(k, _)) => *k,
            Some(Shape::Unknown) => return Err(NoDict::Unknown),
            _ => return Err(NoDict::None),
        };
        // An instance is chosen once the use's types are known wherever it
        // names a type constructor; never because the others are ruled out,
        // as which instances are visible depends on the modules loaded (#145).
        let cands = self.instances.get(&(class, key)).cloned().unwrap_or_default();
        let mut undecided = false;
        let mut chosen = None;
        for inst in cands {
            let mut fits = Some(true);
            for (p, s) in inst.pats.iter().zip(&shapes) {
                match (p, s) {
                    (InstPat::Var(_), _) => {}
                    (InstPat::Head(k, vs), Shape::Known(k2, args)) if k == k2 && args.len() >= vs.len() => {}
                    (InstPat::Head(..), Shape::Unknown) => fits = fits.map(|_| false),
                    _ => fits = None,
                }
            }
            match fits {
                Some(true) => chosen = Some(inst),
                Some(false) => undecided = true,
                None => {}
            }
        }
        let inst = match chosen {
            Some(i) => i,
            None if undecided => return Err(NoDict::Unknown),
            None => return Err(NoDict::None),
        };
        // What this module's proofs may now depend on (#272).
        if inst.module != self.cur {
            let cur = self.cur.clone();
            self.add_instance_dep(&cur, &inst.module);
        }
        // The instance's variables, from the types.
        let mut bound: Vec<Option<Val>> = vec![None; inst.n_vars];
        for ((p, s), ty) in inst.pats.iter().zip(&shapes).zip(&tys) {
            match (p, s) {
                (InstPat::Var(v), _) => bound[*v] = Some(ty.clone()),
                (InstPat::Head(_, vs), Shape::Known(_, args)) => {
                    let args = &args[args.len() - vs.len()..];
                    for (v, a) in vs.iter().zip(args) {
                        bound[*v] = Some(a.clone());
                    }
                }
                _ => return Err(NoDict::Unknown),
            }
        }
        let Some(args) = bound.into_iter().collect::<Option<Vec<Val>>>() else { return Err(NoDict::None) };
        let mut t = Tm::Def(inst.def);
        for a in &args {
            t = Tm::App(Rc::new(t), Rc::new(quote(&self.g, req.lvl, a)), Icit::Impl, Mult::Zero, crate::core::Pos::NONE);
        }
        // The dictionary's parameters so far, as values: the variables,
        // then the context's dictionaries.
        let lvl_env = self.g.id_env(req.lvl);
        let mut env = args.clone();
        for (c, vs) in &inst.context {
            let ctys: Vec<Val> = vs.iter().map(|v| args[*v].clone()).collect();
            self.dict_for.push(inst.def);
            let found = self.find_dict(req, *c, &ctys, outer);
            self.dict_for.pop();
            let d = match found {
                Ok(d) => d,
                Err(e) => {
                    // The innermost missing one is what to report.
                    if e == NoDict::None && self.ctx_missing.is_none() {
                        let text = self.head_shown(&inst.module, &inst.text);
                        self.ctx_missing = Some((*c, ctys, text));
                    }
                    return Err(e);
                }
            };
            env.push(eval(&self.g, &lvl_env, &d));
            t = Tm::App(Rc::new(t), Rc::new(d), Icit::Impl, Mult::Many, crate::core::Pos::NONE);
        }
        // Its head's types' clauses (#385), implied in its context: found
        // the same way, at the types asked for.
        for ty in self.inst_implied.get(&inst.def).cloned().unwrap_or_default() {
            let Val::TyCon(c, ctys) = self.force(&eval(&self.g, &crate::core::Env::from(env.clone()), &ty)) else { return Err(NoDict::None) };
            self.dict_for.push(inst.def);
            let found = self.find_dict(req, c, &ctys, outer);
            self.dict_for.pop();
            let d = found?;
            env.push(eval(&self.g, &lvl_env, &d));
            t = Tm::App(Rc::new(t), Rc::new(d), Icit::Impl, Mult::Many, crate::core::Pos::NONE);
        }
        // Its class's types are kept in the dictionary as descriptors, built
        // from the instance's types (#170): a use of the function building it.
        if !req.in_spec && !args.is_empty() {
            // The request itself, not one in an instance's context: a call
            // of a class's function reading it may not build it.
            let meta = match (outer.len(), force_meta(&self.g, req.meta.clone())) {
                (1, Val::Neutral(Head::Meta(m), _)) => Some(m),
                _ => None,
            };
            let use_ = Inst { caller: req.owner, callee: inst.def, args: args.clone(), lvl: req.lvl, names: req.names.clone(), described: req.described.clone(), span: req.span };
            self.dict_insts.push((use_, meta));
        }
        // Through a refinement alias, where the instance names the type
        // constructor (`Make Nat` is `Make Int`'s), or a type that computes
        // to one (`Make (Seq.Elem (List Nat))`): checked once the module's
        // bodies are (#226).
        if let Some(cx) = &req.cx {
            for (k, (p, a)) in inst.pats.iter().zip(&asked).enumerate() {
                let alias = self.computed_at(cx, a);
                if matches!(p, InstPat::Head(..)) && self.refined_alias(&alias).is_some() {
                    let meta = match (outer.len(), force_meta(&self.g, req.meta.clone())) {
                        // The request itself, not one in an instance's context.
                        (1, Val::Neutral(Head::Meta(m), _)) => Some(m),
                        _ => None,
                    };
                    self.alias_dicts.push(AliasDict {
                        meta,
                        cx: cx.clone(),
                        span: req.span,
                        owner: req.owner,
                        in_spec: req.in_spec,
                        class,
                        tys: asked.iter().enumerate().map(|(i, t)| if i == k { alias.clone() } else { t.clone() }).collect(),
                        pos: k,
                        dict: t.clone(),
                        members: inst.members.clone(),
                    });
                }
            }
        }
        // Using an instance of this module: a call, for termination (#615).
        // A signature's uses have no caller, and those in the types an
        // instance gives aren't its functions': they are checked where it is
        // used (`spec_calls`), and for needing itself (`check_needs`).
        if inst.module == self.cur && !req.delayed {
            if let Some(caller) = req.owner.filter(|c| !(req.logic && self.dict_defs.contains(c))) {
                let used = req.used_by.into_iter().chain(self.dict_for.iter().copied()).collect();
                self.calls.push(CallRec { caller, callee: inst.def, args: Vec::new(), same: Vec::new(), span: req.span, conds: Vec::new(), through: None, used, code: !req.logic || req.used_by.is_none(), compared: None });
            }
        }
        Ok(t)
    }

    /// The dictionaries the ones in scope hold through the clauses on their
    /// classes' parameters (#1272), at any depth: each one's class, types
    /// and term at the request's level (a field of the holder, made when
    /// asked).
    fn held_dicts(&self, req: &InstReq) -> Vec<(TyId, Vec<Val>, Tm)> {
        let mut out: Vec<(TyId, Vec<Val>, Tm)> = Vec::new();
        let given = req.given.iter().map(|(l, c, ts)| (*c, ts.clone(), Tm::Var(req.lvl - l - 1))).collect();
        self.close_over_supers(req.lvl, given, &mut out);
        // Last, as the first in scope is: it is the first clause of the
        // functions reading the fields, whose signatures must find each
        // clause through the same ones.
        if let Some(h) = req.holder {
            let params: Vec<Val> = (0..h.fields).map(Val::var).collect();
            let mut holds = self.supers_of(h.class, &params, &|k| h.field(req.lvl, k));
            holds.retain(|d| !self.has_dict(req.lvl, &out, d));
            out.extend(holds.iter().cloned());
            self.close_over_supers(req.lvl, holds, &mut out);
        }
        out
    }

    /// The dictionaries those of `todo` hold through the clauses on their
    /// classes' parameters, at any depth, added to `out`: each class once,
    /// since clauses can't go round (E0375), but two may lead to one.
    fn close_over_supers(&self, lvl: usize, mut todo: Vec<(TyId, Vec<Val>, Tm)>, out: &mut Vec<(TyId, Vec<Val>, Tm)>) {
        while let Some((c, ts, t)) = todo.pop() {
            let Some(&con) = self.g.tys[c.0 as usize].ctors.first() else { continue };
            for d in self.supers_of(c, &ts, &|k| Some(Tm::Field(Rc::new(t.clone()), con, k, crate::core::Pos::NONE))) {
                if !self.has_dict(lvl, out, &d) {
                    out.push(d.clone());
                    todo.push(d);
                }
            }
        }
    }

    /// The types (each one's last) that a dictionary of `class` at `tys`
    /// is, or holds through the clauses on its class's parameters (#1272),
    /// one of class `of` for.
    pub(super) fn held_for(&self, class: TyId, tys: &[Val], of: TyId) -> std::vec::IntoIter<Val> {
        let mut found = Vec::new();
        let mut todo = vec![(class, tys.to_vec())];
        while let Some((c, ts)) = todo.pop() {
            if c == of {
                found.extend(ts.last().cloned());
                continue;
            }
            let Some(cd) = self.class_defs.get(&c) else { continue };
            todo.extend(cd.supers.iter().filter_map(|(s, ps, _)| Some((*s, ps.iter().map(|p| ts.get(*p).cloned()).collect::<Option<Vec<Val>>>()?))));
        }
        found.into_iter()
    }

    /// Whether `ds` has a dictionary of `d`'s class at its types.
    fn has_dict(&self, lvl: usize, ds: &[(TyId, Vec<Val>, Tm)], d: &(TyId, Vec<Val>, Tm)) -> bool {
        let same = |a: &Val, b: &Val| format!("{:?}", quote(&self.g, lvl, a)) == format!("{:?}", quote(&self.g, lvl, b));
        ds.iter().any(|(c, ts, _)| *c == d.0 && ts.len() == d.1.len() && ts.iter().zip(&d.1).all(|(a, b)| same(a, b)))
    }

    /// The dictionaries a `class`'s at `tys` holds for the clauses on the
    /// class's parameters (#1272), its field `k` being `field(k)`.
    fn supers_of(&self, class: TyId, tys: &[Val], field: &dyn Fn(usize) -> Option<Tm>) -> Vec<(TyId, Vec<Val>, Tm)> {
        let Some(cd) = self.class_defs.get(&class) else { return Vec::new() };
        cd.supers
            .iter()
            .filter_map(|(s, ps, k)| Some((*s, ps.iter().map(|p| tys.get(*p).cloned()).collect::<Option<Vec<Val>>>()?, self.made(field(*k)?))))
            .collect()
    }

    /// A clause's dictionary, from the field that makes it when asked (`()
    /// -> D Name`).
    fn made(&self, field: Tm) -> Tm {
        Tm::App(Rc::new(field), Rc::new(crate::core::unit_tm(&self.g)), crate::core::Icit::Expl, Mult::Many, crate::core::Pos::NONE)
    }

    /// The dictionary for `class` at `tys`, if that is one type read from a
    /// dictionary (`d.$Elem`), or a field of the one whose fields these are
    /// (`holder`), whose class declares the clause on it (#176), or one
    /// that holds it (#1272): from the field of `d` holding it.
    fn clause_of_class_type(&self, lvl: usize, holder: Option<Holder>, class: TyId, tys: &[Val]) -> Option<Tm> {
        let [ty @ Val::Neutral(h, sp)] = tys else { return None };
        type Read<'a> = Box<dyn Fn(usize) -> Option<Tm> + 'a>;
        let (of, i, field): (TyId, usize, Read) = match (h, sp.last()) {
            (Head::Meta(_), _) => return None,
            (_, Some(Elim::Field(c, i))) if self.g.is_type_field(*c, *i) => {
                let base = quote(&self.g, lvl, &Val::Neutral(h.clone(), Rc::new(sp[..sp.len() - 1].to_vec())));
                let c = *c;
                (self.g.cons[c.0 as usize].ty, *i, Box::new(move |k| Some(Tm::Field(Rc::new(base.clone()), c, k, crate::core::Pos::NONE))))
            }
            (Head::Var(l), None) => {
                let h = holder?;
                (h.class, l.checked_sub(h.fields)?, Box::new(move |k| h.field(lvl, k)))
            }
            _ => return None,
        };
        let on: Vec<(TyId, Vec<Val>, Tm)> = self
            .class_defs
            .get(&of)?
            .clauses
            .iter()
            .filter(|(t, _, _)| *t == i)
            .filter_map(|(_, c, k)| Some((*c, vec![ty.clone()], self.made(field(*k)?))))
            .collect();
        let mut all = on.clone();
        self.close_over_supers(lvl, on, &mut all);
        all.into_iter().find(|(c, _, _)| *c == class).map(|(_, _, t)| t)
    }

    /// The instances a request still waiting could mean, as written
    /// (`Hole Plain Int`): those whose types it may match once known.
    fn undecided(&self, r: &InstReq) -> Vec<Text> {
        let shapes: Vec<Shape> = r.tys.iter().map(|t| self.shape(r.lvl, t)).collect();
        let Some(Shape::Known(key, _)) = shapes.first() else { return Vec::new() };
        let fits = |inst: &InstInfo| {
            inst.pats.iter().zip(&shapes).all(|(p, s)| match (p, s) {
                (InstPat::Var(_), _) | (InstPat::Head(..), Shape::Unknown) => true,
                (InstPat::Head(k, vs), Shape::Known(k2, args)) => k == k2 && args.len() >= vs.len(),
                _ => false,
            })
        };
        self.instances.get(&(r.class, *key)).map(|v| v.iter().filter(|i| fits(i)).map(|i| self.head_shown(&i.module, &i.text)).collect()).unwrap_or_default()
    }

    /// An instance's type defined through its own (#133): a dictionary
    /// that reads a type from the instance that is building it, through
    /// any chain of instances. Reported (E0225), and the type left unknown.
    fn assoc_cycle(&mut self, r: &InstReq, t: &Tm) -> bool {
        let (Some(name), Some(owner)) = (&r.assoc, r.owner) else { return false };
        // A class's default for its type, reading one from the class at its
        // own parameters: each instance taking it would read its own.
        // One it names by itself (`Item`) is filled in there instead.
        let own = matches!(t, Tm::Var(_)) && !self.default_names.contains(&r.span) && self.type_default(owner, true).is_some_and(|(c, _)| c.tid == r.class);
        let target = match t.head() {
            Tm::Def(d) => d,
            _ if own => &owner,
            _ => return false,
        };
        if !own && (!self.dict_defs.contains(&owner) || !self.dict_defs.contains(target)) {
            return false;
        }
        // Does `target` reach `owner`?
        let mut seen = vec![*target];
        let mut todo = vec![*target];
        let mut cycle = *target == owner;
        while let Some(d) = todo.pop() {
            for (a, b) in &self.assoc_edges {
                if *a == d && !seen.contains(b) {
                    cycle |= *b == owner;
                    seen.push(*b);
                    todo.push(*b);
                }
            }
        }
        if !cycle {
            self.assoc_edges.push((owner, *target));
            return false;
        }
        let shown: Vec<Text> = r.tys.iter().map(|t| parens(&crate::core::show_marked(&self.g, &r.names.scope(), &quote(&self.g, r.lvl, t)))).collect();
        // Another of the class's types: by its name, it is filled in.
        let other = self.type_default(owner, true).filter(|_| own).and_then(|(c, of)| {
            let n = name.strip_prefix(&format!("{}.", c.name))?;
            (n != of).then(|| n.to_string())
        });
        let help = match other {
            Some(n) => text!("write `{}`, the class's type by its own name: each instance's is filled in", self.mark_written(&self.cur, &n, true, &[])),
            None => text!("an instance's type stands for the type it is given, so this would never end; give the type itself"),
        };
        self.err(Diagnostic::error("E0225", text!("`{} {}` depends on itself", field_named(name), shown.joined(" ")), r.span).with_help(help));
        true
    }

    /// The instance whose member's signature is `decl` (an index into the
    /// desugared module), if it is one (#146).
    pub fn sig_inst_of(&self, decl: usize) -> Option<SigInst> {
        let (cname, heads) = self.member_heads.get(&decl)?;
        let class = match self.resolve(cname, true) {
            Some(Sym::Ty(t)) if self.class_defs.contains_key(&t) => t,
            _ => return None,
        };
        let mut out = Vec::new();
        for head in heads {
            let mut vars = Vec::new();
            let mut h = head;
            while let ExprKind::App(f, a) = &h.kind {
                if let ExprKind::Var(v) = &a.kind {
                    vars.push(v.clone());
                }
                h = f;
            }
            vars.reverse();
            let key = match &h.kind {
                ExprKind::Var(v) => {
                    out.push((None, vec![v.clone()]));
                    continue;
                }
                ExprKind::Tuple(xs) if xs.is_empty() => self.g.well_known.unit?,
                ExprKind::Tuple(xs) => {
                    vars = xs.iter().filter_map(|x| if let ExprKind::Var(v) = &x.kind { Some(v.clone()) } else { None }).collect();
                    self.g.well_known.pair?
                }
                ExprKind::Con(_) | ExprKind::Field(..) => match self.type_named(h, None) {
                    Some(Sym::Ty(t)) => t,
                    _ => return None,
                },
                _ => return None,
            };
            out.push((Some(key), vars));
        }
        Some(SigInst { class, heads: out })
    }

    /// Solve `r`, whose types aren't known, with the instance whose
    /// member's signature it is in: its types' variables are locals there.
    fn use_fallback(&mut self, r: &InstReq) -> bool {
        let Some(f) = &r.fallback else { return false };
        if f.heads.len() != r.tys.len() {
            return false;
        }
        for ((key, vars), ty) in f.heads.iter().zip(&r.tys) {
            let mut args = Vec::new();
            for v in vars {
                let Some(l) = r.names.level_of(v) else { return false };
                args.push(Val::var(l));
            }
            let head = match key {
                None => args.remove(0),
                Some(t) if self.g.arity_ty(*t) == args.len() => Val::TyCon(*t, args.into()),
                _ => return false,
            };
            if unify(&self.g, r.lvl, ty, &head).is_err() {
                return false;
            }
        }
        match self.find_dict(r, r.class, &r.tys, &mut Vec::new()) {
            Ok(t) => {
                let v = eval(&self.g, &self.g.id_env(r.lvl), &t);
                unify(&self.g, r.lvl, &r.meta, &v).is_ok()
            }
            Err(_) => false,
        }
    }

    /// Whether the type `e` writes may have a type with class clauses in
    /// its header (#385): one named, or one in an alias named.
    pub fn names_type_with_clauses(&self, e: &Expr) -> bool {
        let names = std::cell::RefCell::new(Vec::new());
        let none = |_: &str, _: Span| None;
        let con = |n: &str, _: Span| {
            names.borrow_mut().push(self.resolve(n, true));
            None
        };
        let qualified = |m: &str, n: &str, _: Span| {
            names.borrow_mut().push(self.resolve_qualified(m, n, true));
            None
        };
        Rewrite { var: &none, con: &con, qualified: &qualified, bound: None }.expr(e, &[]);
        let mut seen = HashSet::new();
        names.into_inner().into_iter().flatten().any(|s| self.sym_has_clauses(s, &mut seen))
    }

    fn sym_has_clauses(&self, s: Sym, seen: &mut HashSet<DefId>) -> bool {
        match s {
            Sym::Ty(t) => self.g.tys[t.0 as usize].dicts > 0,
            Sym::Def(d) if self.g.alias_subject.contains_key(&d) && seen.insert(d) => {
                self.g.defs[d.0 as usize].body.as_ref().is_some_and(|b| self.tm_has_clauses(b, seen))
            }
            _ => false,
        }
    }

    fn tm_has_clauses(&self, t: &Tm, seen: &mut HashSet<DefId>) -> bool {
        match t {
            Tm::TyCon(id) | Tm::TyConApp(id, _) if self.g.tys[id.0 as usize].dicts > 0 => true,
            Tm::Def(d) => self.sym_has_clauses(Sym::Def(*d), seen),
            _ => t.any_sub(|x, _| self.tm_has_clauses(x, seen)),
        }
    }

    /// A type's header's dictionary asked for in a signature (#385), at level
    /// `lvl`: its type, if it is an implied clause there, one that mentions
    /// the signature's names (and no unknowns, nor names bound inside the
    /// type) and that nothing finds: neither a dictionary in scope nor an
    /// instance. Else the dictionary is wanted as anywhere.
    pub fn implied_clause(&mut self, r: &InstReq, lvl: usize) -> Option<Tm> {
        if !matches!(self.force(&r.meta), Val::Neutral(Head::Meta(_), _)) {
            return None;
        }
        let tys: Vec<Val> = r.tys.iter().map(|t| self.force(t)).collect();
        let ty = zonk_metas(&self.g, r.lvl, &quote(&self.g, r.lvl, &Val::TyCon(r.class, tys.into())));
        if has_meta(&ty) {
            return None;
        }
        let mut free = std::collections::BTreeSet::new();
        free_vars(&ty, 0, &mut free);
        let inside = r.lvl.checked_sub(lvl)?;
        if free.is_empty() || free.iter().any(|i| *i < inside) {
            return None;
        }
        match self.find_dict(r, r.class, &r.tys, &mut Vec::new()) {
            Err(why) if why != NoDict::Unknown => Some(rename_free(&ty, 0, &|i| i - inside)),
            _ => None,
        }
    }

    /// Find the dictionaries asked for so far. With `last`, report those
    /// whose type still isn't known.
    pub fn solve_instances(&mut self, last: bool) {
        // Before reporting, settle what can be: one request's dictionary can
        // make another's type known (`show (made 1)`: `Make Int` reduces
        // `Made`, then `Show Int` is known), whatever order they came in.
        if last {
            loop {
                let before = self.inst_reqs.len();
                self.solve_instances(false);
                if self.inst_reqs.len() == before {
                    break;
                }
            }
        }
        let reqs = std::mem::take(&mut self.inst_reqs);
        for r in reqs {
            if !matches!(self.force(&r.meta), Val::Neutral(Head::Meta(_), _)) {
                // Found already, by comparing types: a class's type may still
                // be defined through itself.
                let t = quote(&self.g, r.lvl, &force_meta(&self.g, r.meta.clone()));
                // The use's own dictionary, one in scope: as if found there
                // (`find_dict`). In a class's default, a call whose types
                // tell its dictionary only through a class's type
                // (`p~(Elem -> Bool)`) is still at the class's parameter.
                if let Tm::Var(i) = t {
                    if let Some(k) = req_given_at(&r, i) {
                        self.note_own_ref(&r, r.class, k);
                    }
                }
                if r.assoc.is_some() {
                    self.assoc_cycle(&r, &t);
                }
                continue;
            }
            self.ctx_missing = None;
            self.eq_missing = None;
            match self.find_dict(&r, r.class, &r.tys, &mut Vec::new()) {
                Ok(t) => {
                    if self.assoc_cycle(&r, &t) {
                        continue;
                    }
                    let v = eval(&self.g, &self.g.id_env(r.lvl), &t);
                    let _ = unify(&self.g, r.lvl, &r.meta, &v);
                }
                Err(why) if why == NoDict::Unknown && !last => self.inst_reqs.push(r),
                // Not found for a type with unknowns in it: reported at the
                // end, when the module's other errors are, which those
                // unknowns may follow from (a type constructor solved as
                // `\x -> ?a` by a comparison that is about to fail).
                Err(_) if !last && r.tys.iter().any(|t| !self.unknowns(r.lvl, t).is_empty()) => self.inst_reqs.push(r),
                // In an instance's signature, a class's function whose type
                // its arguments don't tell is the instance's own (#146).
                Err(why) if why == NoDict::Unknown && self.use_fallback(&r) => {}
                Err(why) => {
                    // A type with an unknown in a reported mismatch, or
                    // compared with an error, or a type with an error in it:
                    // that error's (#627 c), whatever the search found. What
                    // the unknown would have been decides the instance; what
                    // the failed comparison left in its place (`\x -> ?a`
                    // for a type constructor) is no type the program wrote.
                    let follows = r.tys.iter().any(|t| {
                        self.unknowns(r.lvl, t).iter().any(|m| self.follows_error(m)) || self.type_in_error(r.lvl, t)
                    }) || matches!((&why, &self.ctx_missing), (NoDict::None, Some((_, ts, _))) if ts.iter().any(|t| self.type_in_error(r.lvl, t)));
                    // Inside a class's member that doesn't mention the
                    // class's parameter: that error's (E0368).
                    let unmentioned = why == NoDict::Unknown && self.unmentioned.iter().any(|s| s.start <= r.span.start && r.span.end <= s.end);
                    if follows || unmentioned || r.taken {
                        if let Val::Neutral(Head::Meta(m), _) = force_meta(&self.g, r.meta.clone()) {
                            self.blamed.insert(m);
                        }
                        continue;
                    }
                    // An instance chosen whose context isn't there: that is
                    // what is missing (`Display Point` for `Hole Format a`).
                    let (class, tys, via) = match self.ctx_missing.take().filter(|_| why == NoDict::None) {
                        Some((c, ts, text)) => (c, ts, Some(text)),
                        None => (r.class, r.tys.clone(), None),
                    };
                    let cname = self.named_ty(class);
                    // A class's type at a known instance as the type it is
                    // (`Seq.Elem (List a)` is `a`), as a message shows one.
                    let tys: Vec<Val> = tys.iter().map(|t| self.reduce_type_to(t, true)).collect();
                    let shown: Vec<Text> = tys
                        .iter()
                        .map(|t| match self.force(t) {
                            // `\y -> List y` is `List`.
                            Val::Lam(_, _, _, c) => match self.force(&apply_closure(&self.g, &c, Val::var(r.lvl))) {
                                Val::TyCon(t, args) if args.len() == 1 => self.named_ty(t),
                                _ => crate::core::show_marked(&self.g, &r.names.scope(), &quote(&self.g, r.lvl, t)),
                            },
                            _ => crate::core::show_marked(&self.g, &r.names.scope(), &quote(&self.g, r.lvl, t)),
                        })
                        .collect();
                    let args: Vec<Text> = shown.iter().map(parens).collect();
                    let clause = text!("{cname} {}", args.joined(" "));
                    let several = tys.len() > 1;
                    let param = tys.iter().zip(&shown).find(|(t, _)| matches!(self.force(t), Val::Neutral(Head::Var(_), _)));
                    let needs = match (&via, r.of_type) {
                        (Some(text), _) => text!("needs `{clause}`, for `instance {text}`"),
                        // A type's header's (#385).
                        (None, Some(t)) => text!("`{}` needs `{clause}`", self.named_ty(t)),
                        (None, None) => text!("needs `{clause}`"),
                    };
                    let could = if why == NoDict::Unknown { self.undecided(&r) } else { Vec::new() };
                    // `Eq` (#1274): why the type doesn't compare, and the
                    // instance an abstract type's module can declare.
                    let is_eq = Some(class) == self.eq_class() && tys.len() == 1;
                    let (eq_why, eq_help) = if is_eq && why == NoDict::None {
                        let help = match &self.eq_missing {
                            Some((_, super::eq::Bad::NoEq(t))) => match self.force(t) {
                                Val::TyCon(id, _) if self.fields_hidden(id) => self.eq_instance_help(id),
                                _ => None,
                            },
                            _ => None,
                        };
                        (self.eq_missing_why(&r.names.scope(), r.lvl, &tys[0]), help)
                    } else {
                        (Text::new(), None)
                    };
                    let d = if why == NoDict::Unknown {
                        let d = Diagnostic::error("E0285", text!("can't tell which instance of `{cname}` to use: the type isn't known here"), r.span);
                        // Several instances could match: the label names them (#145).
                        let d = if could.len() > 1 { d.with_label(text!("`{clause}` could be {}", joined(&could, "or"))) } else { d };
                        d.with_help(text!("give the type, e.g. with a constraint `{}` in the signature", self.prelude_example("x~List Int", true)))
                    } else if let Some((_, p)) = param {
                        // In an instance, its members have the class's
                        // signatures: the clause goes in its context.
                        // A class's function's own type variable: the clause
                        // goes in the class's signature of it.
                        let own = match (r.owner, self.force(param.map(|(t, _)| t).unwrap_or(&Val::Error))) {
                            (Some(o), Val::Neutral(Head::Var(l), sp)) if sp.is_empty() => self.class_own_var(o, l),
                            _ => None,
                        };
                        let dflt = r.owner.or(r.instance_sig).and_then(|o| self.type_default(o, false)).map(|(c, _)| self.default_needs(c, r.lvl, &tys, &clause));
                        let help = match (own, r.owner.or(r.instance_sig).and_then(|o| self.instance_header(o))) {
                            (Some((c, f)), _) => text!("add `{clause}` to `{f}`'s signature in class `{}`", self.named_ty(c)),
                            (None, Some(h)) if h.contains(" : ") => text!("add `{clause}` to the instance's context: `{h}, {clause}`"),
                            (None, Some(h)) => text!("add `{clause}` to the instance's context: `{h} : {clause}`"),
                            (None, None) if dflt.is_some() => dflt.unwrap(),
                            (None, None) => text!("add `{clause}` to the function's signature"),
                        };
                        Diagnostic::error("E0284", text!("no instance of `{cname}` for {}", joined(&shown, "and")), r.span)
                            .with_label(text!("`{p}` is a type parameter"))
                            .with_help(help)
                    } else if several {
                        Diagnostic::error("E0284", text!("no instance of `{cname}` for {}", joined(&shown, "and")), r.span)
                            .with_label(needs)
                            .with_help(text!("declare `instance {cname} …` for these types, beside the class or the first type"))
                    } else {
                        let shown = &shown[0];
                        // A class of another package: only beside the type.
                        let theirs = self.class_defs.get(&class).is_some_and(|c| self.package_of(&c.module) != self.package_of(&self.cur));
                        let where_ = if theirs { text!("beside the type") } else { text!("beside the class or the type") };
                        let d = Diagnostic::error("E0284", text!("no instance of `{cname}` for `{shown}`{eq_why}"), r.span).with_label(needs);
                        match eq_help {
                            Some(h) => d.with_help(h),
                            // `Eq` is never declared but for an abstract type.
                            None if is_eq => d,
                            None => d.with_help(text!("declare `instance {cname} …` for this type, {where_}")),
                        }
                    };
                    self.err(d);
                    // What follows from the dictionary not being found
                    // follows from this error (#627 c).
                    if let Val::Neutral(Head::Meta(m), _) = force_meta(&self.g, r.meta.clone()) {
                        self.blamed.insert(m);
                    }
                }
            }
        }
    }

    /// A comparison just made waits for a dictionary (#133): remember it,
    /// to make again once the dictionary is found.
    pub fn note_postponed(&mut self, lvl: usize, expected: &Val, actual: &Val, span: Span, names: Names, what: &'static str) {
        let any = !self.g.postponed.borrow().is_empty();
        if any {
            self.g.postponed.borrow_mut().clear();
            self.waiting.push((lvl, expected.clone(), actual.clone(), span, names, Some(wording(what))));
        }
    }

    /// Does `t` read a class's type from an instance's dictionary whose
    /// body isn't elaborated yet?
    fn on_pending_dict(&self, t: &Tm) -> bool {
        if let (Tm::Def(d), args) = t.spine() {
            if let Some(n) = self.g.assoc_def(*d).map(|(_, _, n)| n).filter(|n| args.len() == n + 1) {
                if let Tm::Def(dd) = args[n].head() {
                    if self.dict_defs.contains(dd) && self.g.defs[dd.0 as usize].body.is_none() {
                        return true;
                    }
                }
            }
        }
        t.any_sub(|x, _| self.on_pending_dict(x))
    }

    /// At the end of a module: the comparisons that waited for its
    /// instances' dictionaries.
    pub fn retry_late(&mut self) {
        self.waiting.append(&mut self.waiting_late);
        self.retry_waiting(true);
        // Still waiting: a dictionary never elaborated (its instance has
        // errors, reported there).
        self.waiting_late.clear();
        // A type never known was reported where it was compared (E0201), or
        // as a class's instance not found (E0285).
        debug_assert!(self.late_refinements.is_empty() || self.reported_error(), "a type never known is an error");
        self.late_refinements.clear();
    }

    /// `t` with each class's type at a known instance replaced by the
    /// instance's (#133): `NoOptions` for `Display.Options Int`, in messages.
    pub fn reduce_assoc(&self, lvl: usize, t: &Tm) -> Tm {
        if let (Tm::Def(d), args) = t.spine() {
            if self.g.assoc_def(*d).is_some_and(|(_, _, n)| args.len() == n + 1) {
                // The instance's type as it gives it: an alias kept (`Char`,
                // not its base), so its name and refinement are.
                let env = (0..lvl).map(Val::var).collect::<crate::core::Env>();
                return match crate::core::class_type_at(&self.g, &eval(&self.g, &env, t)) {
                    Some(v) => quote(&self.g, lvl, &v),
                    None => t.clone(),
                };
            }
        }
        t.map_sub(|x, n| self.reduce_assoc(lvl + n, x))
    }

    /// The comparisons still waiting for a dictionary, once nothing else
    /// can tell its type: a class's type at an unknown type compared with it
    /// at another, `C.Name ?u` with `C.Name s`, is taken at that type, `?u`
    /// is `s` (§9.8). Then the instances it tells are found, and what
    /// waited for them is compared.
    pub fn default_class_types(&mut self) {
        if self.waiting.is_empty() && self.g.postponed.borrow().is_empty() {
            return;
        }
        self.g.class_types_by_args.set(true);
        self.retry_waiting(false);
        self.g.class_types_by_args.set(false);
        self.solve_instances(false);
        self.retry_waiting(false);
        self.solve_wanted(false);
    }

    /// Make again the comparisons that waited for a dictionary. One that
    /// still waits at the `last` try is dropped: its dictionary's type was
    /// never known, which its use reports (E0285).
    pub fn retry_waiting(&mut self, last: bool) {
        // A comparison made other than through `unify_at`: reported, if it
        // fails, at the last name checked.
        let strays: Vec<(usize, Val, Val)> = self.g.postponed.borrow_mut().drain(..).collect();
        for (l, a, b) in strays {
            let names = (0..l).map(|k| Name::from(format!("#{k}"))).collect();
            self.waiting.push((l, a, b, self.name_span, names, None));
        }
        for (l, a, b, span, names, directed) in std::mem::take(&mut self.waiting) {
            let mut r = unify(&self.g, l, &a, &b);
            // Modulo the type equations in scope (#209).
            if r.is_err() && !self.givens.is_empty() {
                r = unify(&self.g, l, &self.rep_deep(l, &a), &self.rep_deep(l, &b));
            }
            let again = {
                let mut p = self.g.postponed.borrow_mut();
                let again = !p.is_empty();
                p.clear();
                again
            };
            match r {
                Ok(()) if again => {
                    if !last {
                        self.waiting.push((l, a, b, span, names, directed));
                    }
                }
                Ok(()) => {}
                // A dictionary whose body isn't elaborated yet (an instance's
                // own, in its members' signatures): compared again at the
                // end of the module.
                Err(_) if self.on_pending_dict(&quote(&self.g, l, &a)) || self.on_pending_dict(&quote(&self.g, l, &b)) => {
                    self.waiting_late.push((l, a, b, span, names, directed));
                }
                Err(_) => {
                    let e = crate::core::show_marked(&self.g, &names.scope(), &self.reduce_assoc(l, &quote(&self.g, l, &a)));
                    let f = crate::core::show_marked(&self.g, &names.scope(), &self.reduce_assoc(l, &quote(&self.g, l, &b)));
                    let mut d = Diagnostic::error("E0201", text!("type mismatch: expected `{e}`, found `{f}`"), span);
                    // Expected and found, at what was checked.
                    if let Some(what) = &directed {
                        d = d.with_label(text!("{what} has type `{f}`"));
                    }
                    self.err(d);
                }
            }
        }
        // The refinements in types that are known now (§7.5).
        self.retry_refinements();
    }

    /// A class's dictionary is built only by its instances (#615).
    pub fn check_dict_con(&mut self, c: ConId, span: Span) {
        let tid = self.g.cons[c.0 as usize].ty;
        if self.class_defs.contains_key(&tid) && !self.cur_fn.is_some_and(|d| self.dict_defs.contains(&d)) {
            self.dict_built_error(tid, span);
        }
    }

    /// A name used as a value, `C` or `m.C`: a class there is its
    /// dictionary, which only its instances build (E0287). Whether it was
    /// a class, reported.
    pub fn class_as_value(&mut self, s: Sym, type_pos: bool, span: Span) -> bool {
        match s {
            Sym::Con(c) => {
                self.check_dict_con(c, span);
                false
            }
            Sym::Ty(t) if !type_pos && self.class_defs.contains_key(&t) => {
                self.dict_built_error(t, span);
                true
            }
            _ => false,
        }
    }

    fn dict_built_error(&mut self, tid: TyId, span: Span) {
        let name = self.named_ty(tid);
        self.err(
            Diagnostic::error("E0287", text!("class `{name}` isn't a value: only an instance gives its functions"), span)
                .with_help(text!("declare `instance {name} …`; its functions' bodies and lemmas' proofs are checked there")),
        );
    }

    /// An implicit parameter being given a meta: if it is a dictionary,
    /// remember to find it.
    /// The dictionaries in scope in `cx`: each one's level, class and
    /// types. A dictionary is a clause's parameter, λ-bound: only instances
    /// build dictionaries, so no `let` or pattern defines one.
    pub fn given_clauses(&self, cx: &Cx) -> Vec<(usize, TyId, Vec<Val>)> {
        let mut given = Vec::new();
        for l in cx.bound() {
            if let Val::TyCon(c, a) = self.force(&cx.locals[l].ty) {
                if self.class_defs.contains_key(&c) && !a.is_empty() {
                    given.push((l, c, a.to_vec()));
                }
            }
        }
        given
    }

    pub fn note_dict(&mut self, cx: &Cx, meta: &Val, dom: &Val, span: Span) {
        let Val::TyCon(tid, tys) = self.force(dom) else { return };
        if !self.class_defs.contains_key(&tid) || tys.is_empty() {
            return;
        }
        let given = self.given_clauses(cx);
        self.inst_reqs.push(InstReq {
            meta: meta.clone(),
            class: tid,
            tys: tys.to_vec(),
            lvl: cx.lvl(),
            names: cx.names(),
            described: cx.described.to_vec(),
            span,
            owner: self.cur_fn,
            in_spec: self.in_spec > 0,
            ghost: self.in_spec > 0 || self.in_proof > 0,
            given,
            holder: self.holder,
            assoc: None,
            fallback: self.sig_inst.clone().filter(|f| f.class == tid),
            cx: Some(cx.clone()),
            of_type: None,
            instance_sig: self.instance_sig,
            delayed: false,
            taken: false,
            used_by: None,
            logic: self.in_spec > 0 || self.in_proof > 0 || self.in_erased > 0 || self.in_have > 0,
        });
    }
}

impl Elab {
    /// Equations between dictionaries that the type equations given in a
    /// body (`givens`) make (#209): where a class's type read from a
    /// dictionary (`Seq.Piece s`) is a known type (`View s`), a clause the
    /// class declares on it (`Seq Piece`) is that type's instance
    /// (coherence), so reading the clause's dictionary is that instance's.
    /// The instance first: it is the representative the prover sees.
    pub fn clause_dict_teqs(&mut self, cx: &Cx, eqs: &[(Val, Val, Text)]) -> Vec<(Val, Val, Text)> {
        // The signature's dictionaries, found: a class's type is read from one.
        self.solve_instances(false);
        let mut out = Vec::new();
        // Over the locals and the result's slot, as the body's givens are.
        let lvl = cx.lvl() + 1;
        let env = crate::core::push(&cx.env, Val::var(cx.lvl()));
        let given = self.given_clauses(cx);
        for (a, b, text) in eqs {
            for (read_ty, known) in [(a, b), (b, a)] {
                if !matches!(self.shape(lvl, known), Shape::Known(..)) {
                    continue;
                }
                // As the dictionary reads it, not as the equations show it.
                let read_ty = &crate::core::force(&self.g, force_meta(&self.g, read_ty.clone()));
                let Val::Neutral(_, sp) = read_ty else { continue };
                let Some(Elim::Field(c, i)) = sp.last().cloned() else { continue };
                if !self.g.is_type_field(c, i) {
                    continue;
                }
                let Some(cd) = self.class_defs.get(&self.g.cons[c.0 as usize].ty) else { continue };
                let classes: Vec<TyId> = cd.clauses.iter().filter(|(t, _, _)| *t == i).map(|(_, k, _)| *k).collect();
                for class in classes {
                    let Some(read) = self.clause_of_class_type(lvl, None, class, std::slice::from_ref(read_ty)) else { continue };
                    let req = InstReq {
                        meta: known.clone(),
                        class,
                        tys: vec![known.clone()],
                        lvl,
                        names: cx.names(),
                        described: cx.described.to_vec(),
                        span: Span::default(),
                        owner: self.cur_fn,
                        in_spec: true,
                        ghost: true,
                        given: given.clone(),
                        holder: None,
                        assoc: None,
                        fallback: None,
                        cx: None,
                        of_type: None,
                        instance_sig: self.instance_sig,
                        delayed: true,
                        taken: false,
                        used_by: None,
                        logic: true,
                    };
                    if let Ok(dict) = self.find_dict(&req, class, std::slice::from_ref(known), &mut Vec::new()) {
                        out.push((eval(&self.g, &env, &dict), eval(&self.g, &env, &read), text.clone()));
                    }
                }
            }
        }
        out
    }
}

/// Which of `r`'s clauses in scope (`r.given`) is the variable `i` (a de
/// Bruijn index at `r.lvl`), if one of `r`'s class is.
fn req_given_at(r: &InstReq, i: usize) -> Option<usize> {
    let l = r.lvl.checked_sub(i + 1)?;
    r.given.iter().position(|(gl, c, _)| *gl == l && *c == r.class)
}

impl Elab {
    /// In a class's default, checked in the class (#338): a use of the
    /// class's function whose dictionary is the default's own clause (the
    /// first of `class` in scope, `C a`) is at the class's parameter, so at
    /// an instance it is the instance's own function.
    fn note_own_ref(&mut self, req: &InstReq, class: TyId, k: usize) {
        let Some(key) = req.owner.and_then(|d| self.default_defs.get(&d)) else { return };
        let Some(c) = self.class_defs.get(&class) else { return };
        if !key.starts_with(&format!("{}.{}.", c.module, c.name)) || req.given.iter().position(|(_, g, _)| *g == class) != Some(k) {
            return;
        }
        self.own_refs.insert((key.clone(), req.span));
    }

    /// A copied default's reference to a class's function (#338), by its
    /// name: the instance's own function where the class's check found it
    /// at the class's parameter, else the class's through the dictionary.
    pub fn default_ref(&self, n: &str) -> Option<Expr> {
        let k: usize = n.strip_prefix(DEFAULT_REF)?.parse().ok()?;
        let (key, span, own, through) = self.default_refs.get(k)?;
        Some(if self.own_refs.contains(&(key.clone(), *span)) { own.clone() } else { through.clone() })
    }

    /// A default an instance takes from another module's class, sealed
    /// there (#338), that `t` calls: directly, or as a class's function at
    /// a known instance.
    /// The default copied as `d`, as a diagnostic names its parts (§6 rule
    /// 8): its function and class, as their module has them, and the
    /// instance (`Shape Square`) and its types (`Square`), as the instance's
    /// module has them.
    pub fn default_named(&self, d: DefId, c: &DefaultCopy) -> DefaultNamed {
        let home = self.g.defs[d.0 as usize].module.to_string();
        DefaultNamed {
            name: self.mark_written(&c.module, &c.name, false, &[]),
            class: self.mark_written(&c.module, &c.class, true, &[]),
            inst: self.mark_written(&home, &c.inst, true, &[]),
            at: self.mark_written(&home, &c.at, true, &[]),
        }
    }

    pub fn hidden_default_in(&self, t: &Tm) -> Option<(DefId, Option<DefId>, &DefaultCopy)> {
        type Found<'a> = Option<(DefId, Option<DefId>, &'a DefaultCopy)>;
        fn go<'a>(e: &'a Elab, t: &Tm, found: &mut Found<'a>) {
            if found.is_some() {
                return;
            }
            // The default's copy, and the class's function called to reach it.
            let direct = match t {
                Tm::Def(d) => Some((*d, None)),
                Tm::App(..) => crate::native::ir::known_instance(&e.g, t).and_then(|x| match (x.spine().0, t.head()) {
                    (Tm::Def(f), Tm::Def(c)) => Some((*f, Some(*c))),
                    (Tm::Def(f), _) => Some((*f, None)),
                    _ => None,
                }),
                _ => None,
            };
            if let Some((d, via, c)) = direct.and_then(|(d, via)| e.copy_defs.get(&d).map(|c| (d, via, c))).filter(|(_, _, c)| c.hidden) {
                *found = Some((d, via, c));
                return;
            }
            t.each_sub(|x, _| go(e, x, found));
        }
        let mut found = None;
        go(self, t, &mut found);
        found
    }

    /// The defaults the module's instances take (#338), once its bodies
    /// and termination are checked. Each was checked once in its class,
    /// from the class's signatures, so at an instance only its termination
    /// is proved; what else its copy reports there repeats the class's
    /// check, unless that check passed (then it is reported, at the
    /// instance's header). Its warnings are the class's.
    pub fn settle_default_copies(&mut self) {
        for (key, ds) in std::mem::take(&mut self.copy_diags) {
            if self.failed_defaults.contains(&key) {
                continue;
            }
            // Filed already (`err` keeps each once), so pushed as they are.
            self.diags.extend(ds.into_iter().filter(|(_, d)| d.is_error()));
        }
        if self.copy_defs.is_empty() {
            return;
        }
        let copy = |o: Option<DefId>| o.is_some_and(|d| self.copy_defs.contains_key(&d));
        let obligations = std::mem::take(&mut self.obligations);
        self.obligations = obligations.into_iter().filter(|o| !copy(o.owner) || matches!(o.kind, ObKind::Measure { .. })).collect();
        let probes = std::mem::take(&mut self.probes);
        self.probes = probes.into_iter().filter(|p| !copy(p.ob.owner)).collect();
        let vacuities = std::mem::take(&mut self.vacuities);
        self.vacuities = vacuities.into_iter().filter(|v| !copy(v.ob.owner)).collect();
    }
}

impl Elab {
    /// An instance's function with a signature of its own (#225): the same
    /// parameters and types as the class's signature at the instance, up
    /// to refinement (else E0365), and a refinement of it (E0371, by the
    /// prover): the class's preconditions imply the instance's, and the
    /// instance's postconditions, where the class's preconditions hold,
    /// imply the class's. When the shapes differ, the class's type, for
    /// the function as the dictionary has it: one error, not two.
    /// When its signature has errors already, it is only given the class's
    /// type.
    pub fn check_inst_refines(&mut self, k: usize, did: DefId, d: &Decl, sig: &super::decls::Sig, failed: bool) -> Option<Tm> {
        let r = self.inst_refines.get(&k)?;
        let DeclKind::Fn { name, params, result, constraints, .. } = &d.kind else { return None };
        let (class, member, declared) = (r.class.clone(), r.member.clone(), r.declared.clone());
        // Named as the instance's module refers to them: the member as the
        // instance's own (§9.8).
        let cur = self.cur.clone();
        let class = self.mark_written(&cur, &class, true, &[]);
        let member = crate::core::mark(crate::core::Marked::Def(did), &member);
        let (cresult, ccs) = (r.result.clone(), r.constraints.clone());
        let diags_before = self.diags.len();
        let csig = self.signature(params, cresult.as_ref(), &ccs);
        // The class's signature was checked where it was declared.
        self.forget_diags(diags_before);
        // Where the class declares it, shown with each error.
        let in_class = |d: Diagnostic| d.with_secondary_in(declared.0.clone(), declared.1, text!("declared in class `{class}`"));
        // Its signature, without the instance's context (in its header).
        let header = constraints.iter().fold(name.span, |s, c| {
            let end = match c {
                Constraint::Typed { ty, .. } => ty.span,
                Constraint::Pred(e) | Constraint::Named(_, e) => e.span,
            };
            if end.start > s.start {
                s.to(end)
            } else {
                s
            }
        });
        // Where a parameter's (or the result's) type is written.
        let type_span = |n: &str| {
            constraints
                .iter()
                .find_map(|c| match c {
                    Constraint::Typed { name, ty, .. } if name.name == n => Some(ty.span),
                    _ => None,
                })
                .unwrap_or(header)
        };
        // The same shape: binder by binder, then the result.
        let shape = |e: &Self, sig: &super::decls::Sig| e.eval(&Cx::default(), &Self::pi_of(&sig.binders, sig.result.clone()));
        let (mut mine, mut theirs) = (shape(self, sig), shape(self, &csig));
        let class_ty = Self::pi_of(&csig.binders, csig.result.clone());
        if failed {
            return Some(class_ty);
        }
        let rname = result.as_ref().map_or("the result".to_string(), |r| r.name.clone());
        let rshown = local_named(&rname);
        let same_help = text!("an instance's signature has the class's types at the instance's type; it may only refine them");
        // The type variables and class clauses (the binders before the
        // parameters): the instance's are the class's, under names of its
        // own, in any order. The class's are bound as themselves; each of
        // the instance's is an unknown, found by comparing the types, that
        // must be one of the class's no other of the instance's is.
        let mut cx = Cx::default();
        let mut lvl = 0;
        let n_class = csig.n_implicit;
        let mut class_dicts: Vec<(usize, Val)> = Vec::new();
        for _ in 0..n_class {
            let Val::Pi(x, m, _, d, c, _) = force_meta(&self.g, theirs.clone()) else { break };
            if m != Mult::Zero {
                class_dicts.push((lvl, (*d).clone()));
            }
            cx.bind(&x, (*d).clone(), m);
            theirs = apply_closure(&self.g, &c, Val::var(lvl));
            lvl += 1;
        }
        // The instance's signature as written, by its own names: what a
        // message shows of it.
        let mut written = mine.clone();
        let mut wcx = Cx::default();
        let mut unknowns: Vec<Val> = Vec::new();
        let mut inst_dicts: Vec<(usize, Val)> = Vec::new();
        for _ in 0..sig.n_implicit {
            let (Val::Pi(_, m, _, d, c, _), Val::Pi(x, wm, _, wd, wc, _)) = (force_meta(&self.g, mine.clone()), force_meta(&self.g, written.clone())) else { break };
            let t = if m == Mult::Zero { self.fresh_meta_over_types(&cx) } else { self.fresh_meta(&cx) };
            let v = self.eval(&cx, &t);
            if m != Mult::Zero {
                inst_dicts.push((unknowns.len(), (*d).clone()));
            }
            unknowns.push(v.clone());
            mine = apply_closure(&self.g, &c, v);
            written = apply_closure(&self.g, &wc, Val::var(wcx.lvl()));
            wcx.bind(&x, (*wd).clone(), wm);
        }
        // Whether the unknowns found so far are each a different one of the
        // class's type variables and clauses.
        let renaming = |e: &Self| {
            let mut seen = HashSet::new();
            unknowns.iter().all(|v| match force_meta(&e.g, v.clone()) {
                Val::Neutral(Head::Meta(_), _) => true,
                Val::Neutral(Head::Var(l), sp) => sp.is_empty() && l < n_class && seen.insert(l),
                _ => false,
            })
        };
        // Where the class's type is one of its type variables, the
        // instance's is the type variable it has for it, or one of its own
        // if it has none yet.
        let var_help = |e: &Self, cx: &Cx, wcx: &Cx, unknowns: &[Val], v: &Val, x: &str| {
            let Val::Neutral(Head::Var(l), sp) = force_meta(&e.g, v.clone()) else { return None };
            if !sp.is_empty() || l >= n_class || cx.locals[l].mult != Mult::Zero {
                return None;
            }
            let (c, x) = (local_named(&cx.locals[l].name), local_named(x));
            let named = unknowns.iter().position(|u| matches!(force_meta(&e.g, u.clone()), Val::Neutral(Head::Var(m), _) if m == l));
            Some(match named {
                Some(k) => text!("the class's `{c}` is `{}` here: write `{x}~{}`", local_named(&wcx.locals[k].name), local_named(&wcx.locals[k].name)),
                None => text!("the class's `{c}` may be any type: give `{x}` a type variable of its own, as the class does"),
            })
        };
        loop {
            let (a, b) = (force_meta(&self.g, mine.clone()), force_meta(&self.g, theirs.clone()));
            let w = force_meta(&self.g, written.clone());
            match (&a, &b) {
                (Val::Pi(x, m1, i1, d1, c1, o1), Val::Pi(_, m2, i2, d2, c2, o2)) => {
                    let Val::Pi(_, _, _, wd, wc, _) = &w else { unreachable!("an instance's signature is one shape") };
                    // A result that is a function: `own` as the class has it.
                    if o1.once() != o2.once() {
                        let (mine_s, theirs_s) = (self.show_val(&wcx, &w), self.show_val(&cx, &b));
                        let span = result.as_ref().map_or(header, |r| type_span(&r.name));
                        self.err(
                            in_class(Diagnostic::error("E0365", text!("`{member}`'s result doesn't match class `{class}`"), span))
                                .with_label(text!("`{rshown}` is `{mine_s}` here, `{theirs_s}` in the class"))
                                .with_help(same_help),
                        );
                        return Some(class_ty);
                    }
                    let explicit = *i1 == Icit::Expl;
                    // A parameter of a function type may be `own` here
                    // where the class's isn't (§9.8): it asks less of
                    // callers.
                    let (compared, m1c) = match (explicit, m1, m2, force_meta(&self.g, (**d1).clone()), force_meta(&self.g, (**d2).clone())) {
                        (true, Mult::One, Mult::Many, Val::Pi(y, m, i, dom, c, Arrow::Once), Val::Pi(.., Arrow::Fn)) => {
                            (Rc::new(Val::Pi(y, m, i, dom, c, Arrow::Fn)), Mult::Many)
                        }
                        // So may an action: `own (Io a)` (§8.4).
                        (true, Mult::One, Mult::Many, Val::TyCon(a, xs), Val::TyCon(b, _)) if Some(a) == self.g.well_known.io_once && Some(b) == self.g.well_known.io => {
                            (Rc::new(Val::TyCon(b, xs)), Mult::Many)
                        }
                        // So may any other parameter: used exactly once, it
                        // may be given a resource (`pure x` at `Io`).
                        (true, Mult::One, Mult::Many, _, _) => (d1.clone(), Mult::Many),
                        _ => (d1.clone(), *m1),
                    };
                    let own_differs = self.once_lost(lvl, &compared, d2) || self.once_lost(lvl, d2, &compared);
                    if m1c != *m2 || i1 != i2 || own_differs || unify(&self.g, lvl, &compared, d2).is_err() || !renaming(self) {
                        let (span, what) = if explicit {
                            (type_span(x), text!("parameter `{}` doesn't", local_named(x)))
                        } else {
                            (header, text!("type parameters and class clauses don't"))
                        };
                        let (mine_s, theirs_s) = (self.show_val(&wcx, wd), self.show_val(&cx, d2));
                        let shown = |m: &Mult, s: &Text| match m {
                            Mult::Zero => text!("ghost {s}"),
                            Mult::One if s.starts_with("own ") => s.clone(),
                            Mult::One => text!("own {s}"),
                            _ => s.clone(),
                        };
                        let mut diag = Diagnostic::error("E0365", text!("`{member}`'s {what} match class `{class}`"), span);
                        if explicit {
                            let help = match var_help(self, &cx, &wcx, &unknowns, d2, x) {
                                Some(h) if m1 == m2 => h,
                                _ => same_help.clone(),
                            };
                            diag = diag.with_label(text!("`{}` here, `{}` in the class", shown(m1, &mine_s), shown(m2, &theirs_s))).with_help(help);
                        }
                        self.err(in_class(diag));
                        return Some(class_ty);
                    }
                    cx.bind(x, (**d1).clone(), *m1);
                    mine = apply_closure(&self.g, c1, Val::var(lvl));
                    theirs = apply_closure(&self.g, c2, Val::var(lvl));
                    written = apply_closure(&self.g, wc, Val::var(wcx.lvl()));
                    wcx.bind(x, (**wd).clone(), *m1);
                    lvl += 1;
                }
                (Val::Pi(..), _) | (_, Val::Pi(..)) => {
                    let diag = Diagnostic::error("E0365", text!("`{member}` doesn't take the class's parameters and class clauses"), header)
                        .with_help(text!("an instance's signature has the class's parameters, types and class clauses, at the instance's type"));
                    self.err(in_class(diag));
                    return Some(class_ty);
                }
                _ => {
                    let own_differs = self.once_lost(lvl, &a, &b) || self.once_lost(lvl, &b, &a);
                    if own_differs || unify(&self.g, lvl, &a, &b).is_err() || !renaming(self) {
                        let (mine_s, theirs_s) = (self.show_val(&wcx, &w), self.show_val(&cx, &b));
                        let span = result.as_ref().map_or(header, |r| type_span(&r.name));
                        let help = var_help(self, &cx, &wcx, &unknowns, &b, &rname).unwrap_or_else(|| same_help.clone());
                        self.err(
                            in_class(Diagnostic::error("E0365", text!("`{member}`'s result doesn't match class `{class}`"), span))
                                .with_label(text!("`{rshown}` is `{mine_s}` here, `{theirs_s}` in the class"))
                                .with_help(help),
                        );
                        return Some(class_ty);
                    }
                    break;
                }
            }
        }
        // Each of the instance's class clauses is one of the class's (the
        // types may have found it already).
        let mut used: HashSet<usize> = unknowns
            .iter()
            .filter_map(|v| match force_meta(&self.g, v.clone()) {
                Val::Neutral(Head::Var(l), _) => Some(l),
                _ => None,
            })
            .collect();
        for (k, d) in &inst_dicts {
            if !matches!(force_meta(&self.g, unknowns[*k].clone()), Val::Neutral(Head::Meta(_), _)) {
                continue;
            }
            let found = class_dicts.iter().find(|(l, cd)| !used.contains(l) && unify(&self.g, n_class, d, cd).is_ok()).map(|(l, _)| *l);
            if let Some(l) = found {
                used.insert(l);
                let _ = unify(&self.g, n_class, &unknowns[*k], &Val::var(l));
            }
        }
        // The instance's type variables and class clauses, at the class's.
        let to_class: Option<Vec<usize>> = unknowns
            .iter()
            .map(|v| match force_meta(&self.g, v.clone()) {
                Val::Neutral(Head::Var(l), sp) if sp.is_empty() && l < n_class => Some(l),
                _ => None,
            })
            .collect();
        let to_class = match to_class {
            Some(to) if to.len() == n_class && renaming(self) => to,
            _ => {
                let diag = Diagnostic::error("E0365", text!("`{member}`'s type parameters and class clauses don't match class `{class}`"), header)
                    .with_help(text!("an instance's signature has the class's type parameters and class clauses, at the instance's type"));
                self.err(in_class(diag));
                return Some(class_ty);
            }
        };
        // The class's parameters, as a caller through the class has them.
        let mut cx = csig.cx.clone();
        let mut env = cx.env.to_vec();
        let rlvl = cx.lvl();
        env.push(Val::var(rlvl));
        // The instance's binders as the class's: its type variables and
        // class clauses where they are among the class's.
        let ienv: Vec<Val> = (0..env.len()).map(|k| env[to_class.get(k).copied().unwrap_or(k)].clone()).collect();
        let pres = |s: &super::decls::Sig| s.preds.iter().filter(|p| !p.is_post).cloned().collect::<Vec<_>>();
        let posts = |s: &super::decls::Sig| s.preds.iter().filter(|p| p.is_post).cloned().collect::<Vec<_>>();
        let kind_at = |pre: bool, at: Option<(Text, Text, Text)>| ObKind::Refines { class: class.clone(), member: member.clone(), pre, declared: declared.clone(), at };
        let kind = |pre: bool| kind_at(pre, None);
        let saved = self.cur_fn.take();
        for p in pres(&csig) {
            let v = self.fact_pred(&p, env.clone());
            cx.assume(v);
        }
        // Each of the instance's type equations follows from the class's
        // (§9.3: a precondition), modulo them.
        self.inst_teqs_implied(&cx, sig, &csig, &env, &ienv, rlvl, &class, &member, &declared);
        // Each of the instance's preconditions follows from the class's.
        for p in pres(sig) {
            let goal = self.inst_pred(&p, ienv.clone());
            let span = if p.span.start < p.span.end { p.span } else { header };
            self.oblige_noted(&cx, span, kind(true), p.text.clone(), goal, super::refine::inherited(&p.text, &p.via, &self.g));
        }
        // Refinements inside its parameters' types (a refinement at the
        // top is a precondition, above): every value of the class's type
        // is one of the instance's (§7.5).
        for (i, ((x, _, icit, ity), (_, _, _, cty))) in sig.binders.iter().zip(&csig.binders).enumerate() {
            if *icit != Icit::Expl || i > rlvl {
                continue;
            }
            let (ibenv, benv) = (crate::core::Env::from(ienv[..i].to_vec()), crate::core::Env::from(env[..i].to_vec()));
            let (iv, cv) = (eval(&self.g, &ibenv, ity), eval(&self.g, &benv, cty));
            let at = (local_named(x), self.show_val(&cx, &iv), self.show_val(&cx, &cv));
            let k = kind_at(true, Some(at.clone()));
            let span = type_span(x);
            if let Some(g) = self.refined_implies_inside(&cx, &iv, &cv, span, k) {
                self.inside_gained(&g, &at, true, &class, &member, span, &declared);
            }
        }
        // Its result, of the instance's type: with the instance's
        // preconditions (which hold) and postconditions, the class's
        // postconditions hold.
        let rty = eval(&self.g, &crate::core::Env::from(ienv[..rlvl].to_vec()), &sig.result);
        let crty = self.eval(&cx, &csig.result);
        cx.bind(&rname, rty.clone(), Mult::Zero);
        for p in pres(sig).iter().chain(posts(sig).iter()) {
            let v = self.fact_pred(p, ienv.clone());
            cx.assume(v);
        }
        for p in posts(&csig) {
            let goal = self.inst_pred(&p, env.clone());
            self.oblige_noted(&cx, header, kind(false), p.text.clone(), goal, super::refine::inherited(&p.text, &p.via, &self.g));
        }
        // And the refinements inside its type: every value of the
        // instance's result type is one of the class's.
        let at = (rshown.clone(), self.show_val(&cx, &rty), self.show_val(&cx, &crty));
        let k = kind_at(false, Some(at.clone()));
        let span = result.as_ref().map_or(header, |r| type_span(&r.name));
        if let Some(g) = self.refined_implies_inside(&cx, &crty, &rty, span, k) {
            self.inside_gained(&g, &at, false, &class, &member, span, &declared);
        }
        self.cur_fn = saved;
        None
    }

    /// E0371 for a type equation of an instance's signature that the
    /// class's signature at the instance doesn't imply: the class's own
    /// equations and its parameters' types' equations hold, and the
    /// instance's must follow from them, modulo them (as a call's wanted
    /// equation is solved, `solve_wanted`). `env`: the class's binders,
    /// then the result; `ienv`, the instance's binders as the class's;
    /// `lvl`, their number.
    #[allow(clippy::too_many_arguments)]
    fn inst_teqs_implied(&mut self, cx: &Cx, sig: &super::decls::Sig, csig: &super::decls::Sig, env: &[Val], ienv: &[Val], lvl: usize, class: &Text, member: &Text, declared: &(String, Span)) {
        if sig.teqs.is_empty() {
            return;
        }
        let norm = |e: &Self, v: &Val| {
            let r = e.reduce_assoc(lvl + 1, &quote(&e.g, lvl + 1, v));
            eval(&e.g, &(0..lvl + 1).map(Val::var).collect::<crate::core::Env>(), &r)
        };
        let at = |e: &Self, t: &Tm| norm(e, &e.inst_tm(t, env));
        let iat = |e: &Self, t: &Tm| norm(e, &e.inst_tm(t, ienv));
        let mut givens: Vec<super::tyeq::Given> = csig.teqs.iter().map(|q| super::tyeq::Given { a: at(self, &q.lhs), b: at(self, &q.rhs), text: q.text.clone(), dict: false }).collect();
        // Its parameters' types' equations, at their types' arguments there.
        for t in &csig.ty_teqs {
            let args = crate::core::Env::from(t.args.iter().map(|a| self.inst_tm(a, env)).collect::<Vec<_>>());
            let (a, b) = (eval(&self.g, &args, &t.q.lhs), eval(&self.g, &args, &t.q.rhs));
            givens.push(super::tyeq::Given { a: norm(self, &a), b: norm(self, &b), text: t.q.text.clone(), dict: false });
        }
        for q in &sig.teqs {
            let (l, r) = (iat(self, &q.lhs), iat(self, &q.rhs));
            let (a, b) = if unify(&self.g, lvl + 1, &l, &r).is_ok() { (l, r) } else { (self.rep_deep_in(&givens, lvl + 1, &l), self.rep_deep_in(&givens, lvl + 1, &r)) };
            let why = text!("`{member}` requires `{}`, which class `{class}` doesn't", q.text);
            if unify(&self.g, lvl + 1, &a, &b).is_ok() && self.equal_given(cx, &givens, &a, &b, q.span, why) {
                continue;
            }
            self.err(
                Diagnostic::error("E0371", text!("`{member}` requires `{}`, which class `{class}` doesn't", q.text), q.span)
                    .with_label(text!("not implied by the class's signature"))
                    .with_secondary_in(declared.0.clone(), declared.1, text!("declared in class `{class}`"))
                    .with_help(text!("a call through class `{class}` needn't establish it: remove it")),
            );
        }
    }
}

impl Elab {
    /// E0371 for a place inside an instance's signature's type that would
    /// have to be a class's type of its own (#360), which no proof could
    /// give. `at`: the parameter (`pre`) or result, its
    /// type in the instance and in the class.
    #[allow(clippy::too_many_arguments)]
    fn inside_gained(&mut self, g: &super::refine::Gained, at: &(Text, Text, Text), pre: bool, class: &Text, member: &Text, span: Span, declared: &(String, Span)) {
        let (x, mine, theirs) = at;
        let (e, f) = (self.show_val(&g.cx, &g.expected), self.show_val(&g.cx, &g.found));
        let (msg, why, help) = if pre {
            (
                text!("`{member}` requires more of `{x}` than class `{class}` does"),
                text!("a call through class `{class}` may pass any `{theirs}`, whose `{f}` values aren't known to be `{e}`"),
                text!("give `{x}` the class's type `{theirs}`, or a type it implies, and check its values in the body"),
            )
        } else {
            (
                text!("`{member}`'s result `{x}` doesn't promise what class `{class}`'s does"),
                text!("its `{f}` values aren't known to be `{e}`, as class `{class}` promises"),
                text!("give `{x}` the class's type `{theirs}`, or a type implying it"),
            )
        };
        self.err(
            Diagnostic::error("E0371", msg, span)
                .with_label(text!("`{mine}` here, `{theirs}` in the class"))
                .with_secondary_in(declared.0.clone(), declared.1, text!("declared in class `{class}`"))
                .with_note(why)
                .with_help(help),
        );
    }
}

/// A class's function's binders, for a check at a refinement alias (#226):
/// its class, which binder is its dictionary, which of the class's types
/// each binder is (if one), and their number.
pub(super) struct MethodLayout {
    pub class: TyId,
    pub dict: usize,
    pos: Vec<Option<usize>>,
    pub arity: usize,
}

impl MethodLayout {
    /// The binder that is the class's `k`th type.
    pub fn pos_of(&self, k: usize) -> Option<usize> {
        self.pos.iter().position(|p| *p == Some(k))
    }

    /// Which of the class's types binder `b` is, if one.
    pub fn class_type(&self, b: usize) -> Option<usize> {
        self.pos.get(b).copied().flatten()
    }
}

impl Elab {
    pub(super) fn method_layout(&self, f: DefId) -> Option<MethodLayout> {
        self.method_layout_of(f)
    }

    fn method_layout_of(&self, f: DefId) -> Option<MethodLayout> {
        // Its dictionary is the binder its body reads the function from
        // (`$d.make …`): a clause of the function's own (`Seq s`) may be
        // bound before it, as when the class's type is a parameter.
        let own = self.method_dict(f)?;
        let mut ty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[f.0 as usize].ty);
        let mut pos = Vec::new();
        let mut dict = None;
        let mut i = 0;
        while let Val::Pi(_, _, _, d, c, _) = self.force(&ty) {
            pos.push(None);
            if dict.is_none() && i == own {
                if let Val::TyCon(class, tys) = self.force(&d) {
                    if self.class_defs.contains_key(&class) {
                        dict = Some((i, class));
                        for (k, t) in tys.iter().enumerate() {
                            if let Val::Neutral(Head::Var(l), sp) = force_meta(&self.g, t.clone()) {
                                if sp.is_empty() && l < i {
                                    pos[l] = Some(k);
                                }
                            }
                        }
                    }
                }
            }
            ty = apply_closure(&self.g, &c, Val::var(i));
            i += 1;
        }
        let (dict, class) = dict?;
        Some(MethodLayout { class, dict, pos, arity: i })
    }

    /// Which binder of class function `f` is its class's dictionary: the
    /// one its body (`$d.f x …`, under a lambda per binder) reads.
    fn method_dict(&self, f: DefId) -> Option<usize> {
        let mut b = self.g.defs[f.0 as usize].body.as_ref()?;
        let mut n = 0;
        while let Tm::Lam(_, _, _, body) = b {
            b = body;
            n += 1;
        }
        match b.head() {
            Tm::Field(d, _, _, _) => match **d {
                Tm::Var(k) if k < n => Some(n - 1 - k),
                _ => None,
            },
            _ => None,
        }
    }

    /// `t` without the refinement aliases at its head: the type the alias
    /// stands for (`Int` for `Small`, through `Nat`).
    fn alias_base(&self, t: &Val) -> Val {
        // However many aliases: unfolding them ends (see `peel`).
        let mut v = force_meta(&self.g, t.clone());
        while self.refined_alias(&v).is_some() {
            match unfold(&self.g, &v) {
                Some(u) => v = force_meta(&self.g, u),
                None => break,
            }
        }
        v
    }

    /// Whether `t` has a refinement alias where `b`, the same type at the
    /// alias's base, doesn't, at a place a value is produced (`co`) or
    /// consumed: a type of a value given to the caller is produced where
    /// it is covariant. However deep: a worklist.
    fn alias_differs(&self, lvl: usize, t: &Val, b: &Val, co: bool) -> bool {
        let mut work = vec![(lvl, t.clone(), b.clone(), co)];
        while let Some((lvl, t, b, co)) = work.pop() {
            let (pt, pb) = (self.peel(&t), self.peel(&b));
            if co && self.refined_alias(&pt).is_some() && !self.same_refinement(lvl, &pt, &pb) {
                return true;
            }
            match (self.force(&pt), self.force(&pb)) {
                (Val::TyCon(t1, a1), Val::TyCon(t2, a2)) if t1 == t2 && a1.len() == a2.len() => {
                    let vs = self.variance(t1);
                    for (k, (x, y)) in a1.iter().zip(a2.iter()).enumerate() {
                        match vs.get(k) {
                            Some(super::refine::Variance::Co) => work.push((lvl, x.clone(), y.clone(), co)),
                            Some(super::refine::Variance::Contra) => work.push((lvl, x.clone(), y.clone(), !co)),
                            _ => {
                                work.push((lvl, x.clone(), y.clone(), co));
                                work.push((lvl, x.clone(), y.clone(), !co));
                            }
                        }
                    }
                }
                (Val::Pi(_, _, _, a1, c1, _), Val::Pi(_, _, _, a2, c2, _)) => {
                    work.push((lvl + 1, apply_closure(&self.g, &c1, Val::var(lvl)), apply_closure(&self.g, &c2, Val::var(lvl)), co));
                    work.push((lvl, (*a1).clone(), (*a2).clone(), !co));
                }
                (x, y) => {
                    work.extend(self.applied_to_any(&x, &y, Val::var(lvl)).map(|(x, y)| (lvl + 1, x, y, co)));
                    // A head of unknown variance (`m` in `m T`): invariant.
                    for (x, y) in self.applied_pairs(&x, &y).map(|(_, ps)| ps).unwrap_or_default() {
                        work.push((lvl, x.clone(), y.clone(), co));
                        work.push((lvl, x, y, !co));
                    }
                }
            }
        }
        false
    }

    /// The conditions for value `v` (a term at `env`'s level) of type `t`
    /// to be of it where `b`, the same type at the alias's base, isn't. A
    /// part a finite walk reaches gives goals about the value (under
    /// `match`es reaching it, other cases trivially true); one under a
    /// recursive type, or a function, is an `AliasGoal::Part`, checked by
    /// the instance's own type for it (`ti`, the instance's type for `v`
    /// where known) or, for a list, by `list.all`. `Err(t)` where the walk
    /// came back to the type `t` it is inside, which makes that a part.
    #[allow(clippy::too_many_arguments)]
    fn alias_goals(&self, env: &[Val], outer: usize, v: &Tm, t: &Val, b: &Val, ti: Option<&Val>, seen: &mut Vec<TyId>) -> Result<Vec<AliasGoal>, TyId> {
        let lvl = env.len();
        if !self.alias_differs(lvl, t, b, true) {
            return Ok(Vec::new());
        }
        let (pt, pb) = (self.peel(t), self.peel(b));
        if let Some((d, args)) = self.refined_alias(&pt) {
            if !self.same_refinement(lvl, &pt, &pb) {
                let vv = eval(&self.g, &crate::core::Env::from(env.to_vec()), v);
                // The predicates at this use's arguments where they are
                // closed values: `n < 7` for `Below 7`, not `n < k`; a base
                // alias's about this alias's subject.
                let closed = args.iter().all(|a| !mentions_from(&quote(&self.g, lvl, a), lvl));
                let subject = self.g.alias_subject.get(&d).map_or_else(|| local_named("x"), |x| local_named(x));
                let shown = Cx::default();
                return Ok(self
                    .alias_chain(closed.then_some(&shown), d, args)
                    .into_iter()
                    .map(|c| {
                        let names = self.alias_names(&shown, c.alias, if closed { &c.args } else { &[] }, &subject);
                        let mut e = c.args;
                        e.push(vv.clone());
                        AliasGoal::Value(quote(&self.g, lvl, &self.inst_pred(&c.pred, e)), rename_words(&c.pred.text, &names), d, c.path)
                    })
                    .collect());
            }
        }
        let part = |seen: &mut Vec<TyId>| self.alias_part(env, outer, v, t, b, ti, seen);
        let ti = ti.map(|x| self.force(&self.peel(x)));
        let tru = quote(&self.g, lvl, &self.g.bool_val(true));
        match (self.force(&pt), self.force(&pb)) {
            // A plain product's fields (§14), however deeply they nest: it
            // says nothing of its own, so walking into it isn't counted (a
            // tuple's parts, §9.5).
            (Val::TyCon(t1, a1), Val::TyCon(t2, a2)) if t1 == t2 && self.g.plain_con(t1).is_some() && a1.len() == a2.len() => {
                let c = self.g.plain_con(t1).expect("a plain product");
                let z = match &ti {
                    Some(Val::TyCon(t3, z)) if *t3 == t1 && z.len() == a1.len() => Some(z.clone()),
                    _ => None,
                };
                let mut out = Vec::new();
                for (i, p) in self.g.plain_params(c).into_iter().enumerate() {
                    let at = Tm::Field(Rc::new(v.clone()), c, i, crate::core::Pos::NONE);
                    out.extend(self.alias_goals(env, outer, &at, &a1[p], &a2[p], z.as_ref().map(|z| &z[p]), seen)?);
                }
                Ok(out)
            }
            (Val::TyCon(t1, a1), Val::TyCon(t2, a2)) if t1 == t2 && a1.len() == a2.len() => {
                if Some(t1) == self.g.well_known.list {
                    return Ok(vec![part(seen)]);
                }
                if seen.contains(&t1) {
                    return Err(t1);
                }
                if seen.len() > 4 {
                    return Ok(vec![part(seen)]);
                }
                let ai = match &ti {
                    Some(Val::TyCon(t3, a3)) if *t3 == t1 && a3.len() == a1.len() => Some(a3.clone()),
                    _ => None,
                };
                seen.push(t1);
                let mut out = Vec::new();
                let mut recursive = false;
                'ctors: for c in self.g.tys[t1.0 as usize].ctors.clone() {
                    let fields = self.g.cons[c.0 as usize].fields.clone();
                    let n = fields.len();
                    let mut et = a1.to_vec();
                    let mut eb = a2.to_vec();
                    let mut ei = ai.as_deref().map(<[Val]>::to_vec);
                    let mut inner = env.to_vec();
                    let mut parts = Vec::new();
                    for (i, (_, _, _, fty)) in fields.iter().enumerate() {
                        let ft = eval(&self.g, &crate::core::Env::from(et.clone()), fty);
                        let fb = eval(&self.g, &crate::core::Env::from(eb.clone()), fty);
                        let fi = ei.as_ref().map(|e| eval(&self.g, &crate::core::Env::from(e.clone()), fty));
                        let x = Val::var(lvl + i);
                        et.push(x.clone());
                        eb.push(x.clone());
                        if let Some(e) = &mut ei {
                            e.push(x.clone());
                        }
                        parts.push((ft, fb, fi));
                        inner.push(x);
                    }
                    for (i, (ft, fb, fi)) in parts.iter().enumerate() {
                        let fv = Tm::Var(n - 1 - i);
                        let goals = match self.alias_goals(&inner, outer, &fv, ft, fb, fi.as_ref(), seen) {
                            Ok(goals) => goals,
                            Err(r) if r == t1 => {
                                recursive = true;
                                break 'ctors;
                            }
                            Err(r) => {
                                seen.pop();
                                return Err(r);
                            }
                        };
                        let case = |g: Tm| {
                            Tm::Case(Rc::new(v.clone()), Rc::new(CaseTm { branches: vec![(c, n, g)], lits: Vec::new(), default: Some(tru.clone()), moot: Vec::new(), arms: Vec::new(), names: Default::default() }))
                        };
                        for g in goals {
                            out.push(match g {
                                AliasGoal::Value(g, text, d, path) => AliasGoal::Value(case(g), text, d, path),
                                AliasGoal::Part { t, b, inst, each, .. } => {
                                    let each = each.map(|(gs, text)| (gs.into_iter().map(case).collect(), text));
                                    AliasGoal::Part { t, b, inst, each, inside: true }
                                }
                            });
                        }
                    }
                }
                seen.pop();
                if recursive {
                    return Ok(vec![part(seen)]);
                }
                Ok(out)
            }
            _ => Ok(vec![part(seen)]),
        }
    }

    /// `alias_goals` for a call's result (`known_result_obligations`): its
    /// goals about values a finite walk reaches, each with whether it is
    /// about a value inside the result. `None` where a part isn't reached
    /// so (under a recursive type, or a function).
    #[allow(clippy::type_complexity)]
    pub(super) fn alias_goals_pub(&self, env: &[Val], v: &Tm, t: &Val, b: &Val) -> Option<Vec<(Tm, Text, DefId, bool, super::refine::Chain)>> {
        let goals = self.alias_goals(env, env.len(), v, t, b, None, &mut Vec::new()).ok()?;
        let inside = !self.alias_at_top(env.len(), t, b);
        goals
            .into_iter()
            .map(|g| match g {
                AliasGoal::Value(g, text, d, path) => Some((g, text, d, inside, path)),
                AliasGoal::Part { .. } => None,
            })
            .collect()
    }

    /// Whether `t`, unlike `b`, has a refinement alias at its top: the
    /// goals `alias_goals` gives are then about the value itself, else
    /// about values inside it.
    fn alias_at_top(&self, lvl: usize, t: &Val, b: &Val) -> bool {
        let (pt, pb) = (self.peel(t), self.peel(b));
        self.refined_alias(&pt).is_some() && !self.same_refinement(lvl, &pt, &pb)
    }

    /// Whether `t` reads a field of a plain product (§14), a tuple's part.
    fn is_tuple_part(&self, t: &Tm) -> bool {
        matches!(t, Tm::Field(_, c, ..) if self.g.is_plain_con(*c))
    }

    /// `v` of type `t` (`b` at the alias's base) as a part `alias_goals`
    /// doesn't walk into: the instance's own type `ti` for it, if it and
    /// `t` say nothing of the values the walk bound; for a list, the goal
    /// that `list.all` elements satisfy what an element needs.
    #[allow(clippy::too_many_arguments)]
    fn alias_part(&self, env: &[Val], outer: usize, v: &Tm, t: &Val, b: &Val, ti: Option<&Val>, seen: &mut Vec<TyId>) -> AliasGoal {
        let lvl = env.len();
        let (t_full, b_full) = (t, b);
        let closed = |x: &Val| !mentions_from(&quote(&self.g, lvl, x), lvl - outer);
        let (t, b) = if closed(t) && closed(b) { (Some(t.clone()), Some(b.clone())) } else { (None, None) };
        let inst = ti.filter(|x| t.is_some() && closed(x)).cloned();
        AliasGoal::Part { each: self.list_all_goal(env, outer, v, t_full, b_full, seen), t, b, inst, inside: lvl > outer || self.is_tuple_part(v) }
    }

    /// For `v`, a list of type `t`: the goal `list.all (\x -> g) v`, with
    /// `g` what each element needs, and how it is written. None where
    /// `t` isn't a list, `std.collection.list` isn't loaded, or an element's goals
    /// can't be written so.
    fn list_all_goal(&self, env: &[Val], outer: usize, v: &Tm, t: &Val, b: &Val, seen: &mut Vec<TyId>) -> Option<(Vec<Tm>, Text)> {
        let list = self.g.well_known.list?;
        let (Val::TyCon(l1, a1), Val::TyCon(l2, a2)) = (self.force(&self.peel(t)), self.force(&self.peel(b))) else { return None };
        if l1 != list || l2 != list || a1.len() != 1 || a2.len() != 1 {
            return None;
        }
        let all = self.g.defs.iter().position(|d| &*d.module == "std.collection.list" && &*d.name == "all").map(|i| DefId(i as u32))?;
        let lvl = env.len();
        let mut inner = env.to_vec();
        inner.push(Val::var(lvl));
        // What each element needs, as one predicate of it.
        let mut body: Option<Tm> = None;
        let mut texts: Vec<Text> = Vec::new();
        let mut subject: Option<Name> = None;
        let mut direct = true;
        for g in self.alias_goals(&inner, outer, &Tm::Var(0), &a1[0], &a2[0], None, seen).ok()? {
            let (gs, text) = match g {
                AliasGoal::Value(g, text, d, _) => {
                    let s = self.g.alias_subject.get(&d).cloned();
                    direct &= !matches!(g, Tm::Case(..)) && !self.is_tuple_part(&g) && s.is_some() && (subject.is_none() || subject == s);
                    subject = subject.or(s);
                    (vec![g], text)
                }
                AliasGoal::Part { each: Some((gs, text)), .. } if !text.is_empty() => {
                    direct &= subject.is_none();
                    texts.push(text!("{text} {}", local_named("x")));
                    subject = Some(Rc::from("x"));
                    (gs, Text::new())
                }
                _ => return None,
            };
            if !text.is_empty() {
                texts.push(text);
            }
            for g in gs {
                body = Some(match body {
                    None => g,
                    Some(a) => self.if_tm(a, g, self.bool_lit(false)),
                });
            }
        }
        let body = body?;
        let x: Name = subject.clone().unwrap_or_else(|| Rc::from("x"));
        let text = if direct { text!("list.all (\\{} -> {})", local_named(&x), texts.joined(" and ")) } else { Text::new() };
        // `list.all` at the element type at the base, the predicate, `v`.
        let mut ty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[all.0 as usize].ty);
        let mut call = Tm::Def(all);
        let mut expl = vec![Tm::Lam(x, Mult::Many, Icit::Expl, Rc::new(body)), v.clone()].into_iter();
        while let Val::Pi(_, m, icit, _, c, _) = self.force(&ty) {
            let (a, va) = match icit {
                Icit::Impl => (quote(&self.g, lvl, &a2[0]), a2[0].clone()),
                Icit::Expl => (expl.next()?, Val::var(usize::MAX / 2)),
            };
            call = Tm::App(Rc::new(call), Rc::new(a), icit, m, crate::core::Pos::NONE);
            ty = apply_closure(&self.g, &c, va);
        }
        if expl.next().is_some() {
            return None;
        }
        Some((vec![call], text))
    }

    /// The obligations of one class's function `f` used at a refinement
    /// alias through dictionary `ad` (#226): at the call `call` (its
    /// facts known), or, without one, at any arguments its signature
    /// allows at the alias (where generic code may call it). The values of
    /// the class's type it gives are of the alias; a function it is given
    /// is called only with values of the alias.
    fn alias_method_obligations(&mut self, ad: &AliasDict, f: DefId, call: Option<(&Cx, &Tm, Span)>) {
        let Some(lay) = self.method_layout(f) else { return };
        let short = self.g.defs[f.0 as usize].name.rsplit('.').next().unwrap_or_default().to_string();
        let member = crate::core::mark(crate::core::Marked::Def(f), &short);
        let cname = self.named_ty(ad.class);
        let alias_ty = &ad.tys[ad.pos];
        let base_ty = self.alias_base(alias_ty);
        let mut cx = match call {
            Some((cx, _, _)) => cx.clone(),
            None => ad.cx.clone(),
        };
        let alias_s = self.show_val(&cx, alias_ty);
        let base_s = self.show_val(&cx, &base_ty);
        let span = call.map_or(ad.span, |c| c.2);
        let fty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[f.0 as usize].ty);
        // The arguments: the call's, or the class's types, the dictionary
        // and a local for each other binder.
        let call_args: Option<Vec<(Val, Icit, Mult)>> = call.map(|(cx, t, _)| {
            let mut rev = Vec::new();
            let mut h: &Tm = t;
            while let Tm::App(g, a, i, m, _) = h {
                rev.push((self.eval(cx, a), *i, *m));
                h = g;
            }
            rev.reverse();
            rev
        });
        let dict_v = self.eval(&cx, &ad.dict);
        let mut ty_t = fty.clone();
        let mut ty_b = fty;
        let mut args_t: Vec<(Val, Icit, Mult)> = Vec::new();
        // The arguments of the call the goals are about: each of the class's
        // types an alias is used at is its base there, where its instance is.
        // The prover takes a call's result to be of the type the call has:
        // at the alias, that is what is to be shown of it.
        let mut args_v: Vec<(Val, Icit, Mult)> = Vec::new();
        let mut params: Vec<(usize, String, Val, Val)> = Vec::new();
        for i in 0..lay.arity {
            let (Val::Pi(x, m, icit, dt, ct, _), Val::Pi(_, _, _, db, cb, _)) = (self.force(&ty_t), self.force(&ty_b)) else { return };
            let (vt, vb) = match (&call_args, lay.pos[i]) {
                (Some(a), _) => {
                    let Some((v, _, _)) = a.get(i) else { return };
                    match lay.pos[i] {
                        Some(k) if k == ad.pos => (v.clone(), base_ty.clone()),
                        _ => (v.clone(), v.clone()),
                    }
                }
                (None, Some(k)) => {
                    let v = ad.tys[k].clone();
                    if k == ad.pos { (v, base_ty.clone()) } else { (v.clone(), v) }
                }
                (None, None) if i == lay.dict => (dict_v.clone(), dict_v.clone()),
                (None, None) => {
                    let l = cx.bind(&x, (*dt).clone(), m);
                    (Val::var(l), Val::var(l))
                }
            };
            if icit == Icit::Expl && lay.pos[i].is_none() {
                params.push((i, x.to_string(), (*dt).clone(), (*db).clone()));
            }
            let at = if lay.pos[i].is_some() { self.alias_base(&vt) } else { vt.clone() };
            args_v.push((at, icit, m));
            args_t.push((vt.clone(), icit, m));
            ty_t = apply_closure(&self.g, &ct, vt);
            ty_b = apply_closure(&self.g, &cb, vb);
        }
        let lvl = cx.lvl();
        let mut value = Tm::Def(f);
        for (a, i, m) in &args_v {
            value = Tm::App(Rc::new(value), Rc::new(quote(&self.g, lvl, a)), *i, *m, crate::core::Pos::NONE);
        }
        // Without a call: the class's preconditions hold of the arguments.
        if call.is_none() {
            if let Some(spec) = self.specs.get(&f).cloned() {
                let mut env: Vec<Val> = args_t.iter().map(|a| a.0.clone()).collect();
                env.truncate(spec.n_binders);
                env.push(self.eval(&cx, &value));
                for p in spec.preds.iter().filter(|p| !p.is_post) {
                    let v = self.fact_pred(p, env.clone());
                    cx.assume(v);
                }
            }
        }
        let call_text = call.map(|(_, _, s)| self.src_marked(&cx, s, false));
        // The instance that runs: the class at its types, each alias's base
        // in the alias's place (`Conv Bool Int`).
        let inst_s = std::iter::once(cname.clone())
            .chain(ad.tys.iter().map(|t| {
                let s = self.show_val(&cx, &self.alias_base(t));
                if s.contains(' ') && !(s.starts_with('(') && s.ends_with(')')) { text!("({s})") } else { s }
            }))
            .collect::<Vec<_>>()
            .joined(" ");
        let kind = |param: Option<super::AliasParam>, inside: bool, whole: Option<(Text, Text)>| ObKind::AtAlias {
            inst: inst_s.clone(),
            class: cname.clone(),
            alias: alias_s.clone(),
            base: base_s.clone(),
            member: member.clone(),
            call: call_text.clone(),
            param,
            inside,
            whole,
        };
        let falsity = quote(&self.g, lvl, &self.g.bool_val(false));
        let saved = self.cur_fn;
        self.cur_fn = ad.owner;
        // The instance's own types for its parameters and result, from its
        // signature, at these arguments.
        let (inst_params, inst_result) = self.inst_param_types(ad.members.get(&short).copied(), &args_t);
        // Its result.
        let env = cx.env.to_vec();
        let top = self.alias_at_top(lvl, &ty_t, &ty_b);
        let goals = match self.alias_goals(&env, lvl, &value, &ty_t, &ty_b, inst_result.as_ref(), &mut Vec::new()) {
            Ok(goals) => goals,
            Err(_) => vec![AliasGoal::Part { t: None, b: None, inst: None, each: None, inside: false }],
        };
        for goal in goals {
            match goal {
                AliasGoal::Value(g, text, d, path) => {
                    // The result itself is shown as the call; a value inside
                    // it (a tuple's part, `Some`'s) by the alias's own name.
                    let inside = !top;
                    let text = match (&call_text, inside) {
                        (Some(c), false) => {
                            let subject = self.g.alias_subject.get(&d).map(|s| s.to_string()).unwrap_or_default();
                            rename_words(&text, &[(subject, parens(c))])
                        }
                        _ => text,
                    };
                    let goal = self.eval(&cx, &g);
                    let notes = super::refine::inherited(&text, &path, &self.g);
                    self.oblige_noted(&cx, span, kind(None, inside, None), text, goal, notes);
                }
                AliasGoal::Part { t, b, inst, each, inside } => {
                    let whole = t.as_ref().zip(b.as_ref()).map(|(t, b)| (self.show_val(&cx, t), self.show_val(&cx, b)));
                    // The instance's signature gives it a type that implies
                    // the class's at the alias (#579): `List Nat`, `Tree Small`,
                    // `(x~Int -> y~Int, y >= 0)` for `Int -> Nat`.
                    // Without one, the class's type at the alias's base.
                    let n = self.obligations.len();
                    let implied = match (&t, inst.as_ref().or(b.as_ref())) {
                        (Some(t), Some(i)) => self.refined_implies(&cx, t, i, span, kind(None, inside, whole.clone())),
                        _ => false,
                    };
                    if implied && each.is_none() {
                        continue;
                    }
                    let asked = self.obligations.split_off(n);
                    // A list: that, or `list.all` of its elements, from what
                    // the prover knows of it (the instance's postconditions).
                    if let Some((gs, text)) = each {
                        let every = if implied { self.every_value(cx.lvl(), &asked) } else { None };
                        for g in gs {
                            let g = match &every {
                                Some(e) => self.if_tm(e.clone(), self.bool_lit(true), g),
                                None => g,
                            };
                            let goal = self.eval(&cx, &g);
                            self.oblige(&cx, span, kind(None, inside, whole.clone()), text.clone(), goal, None);
                        }
                        continue;
                    }
                    let goal = self.eval(&cx, &falsity);
                    self.oblige(&cx, span, kind(None, inside, whole), Text::new(), goal, None);
                }
            }
        }
        // Its function parameters: the instance calls them with values it
        // gives, and hands them functions giving such values. The class's
        // type for each at the alias must imply the instance's own (its
        // signature's, #225, else the class's at the base), as a refined
        // function type does (#579): at any depth, refinements written as
        // aliases or inline.
        for (i, x, dt, db) in params {
            if !self.alias_differs(lvl, &dt, &db, false) {
                continue;
            }
            let param = Some(self.alias_param(&cx, &x, &dt, &db, &alias_s));
            let idom = inst_params.get(&i).cloned().unwrap_or(db);
            if !self.refined_implies(&cx, &idom, &dt, span, kind(param.clone(), false, None)) {
                let goal = self.eval(&cx, &falsity);
                self.oblige(&cx, span, kind(param, false, None), text!("every value it gives `{}` is a `{alias_s}`", local_named(&x)), goal, None);
            }
        }
        self.cur_fn = saved;
    }

    /// What the obligations `obs` say together, over the first `lvl` of their
    /// locals: each for every value of its other locals' types. What the
    /// facts among those say is left out, so it may ask more than they do.
    fn every_value(&self, lvl: usize, obs: &[KeptOb]) -> Option<Tm> {
        let mut all: Option<Tm> = None;
        for o in obs {
            let mut body = quote(&self.g, o.cx.lvl(), &o.goal);
            for l in (lvl..o.cx.lvl()).rev() {
                let x = &o.cx.locals[l];
                body = Tm::Pi(x.name.clone(), Mult::Many, Icit::Expl, Rc::new(quote(&self.g, l, &x.ty)), Rc::new(body), Arrow::Fn);
            }
            let one = Tm::PrimApp(Prim::Forall(crate::core::Bound::new(&self.cur, Vec::new())), vec![body], crate::core::Pos::NONE);
            all = Some(match all {
                None => one,
                Some(a) => self.if_tm(a, one, self.bool_lit(false)),
            });
        }
        all
    }

    /// The places in `t` where it has a refinement alias that `b`, the same
    /// type at the alias's base, doesn't, at which a value is produced
    /// (`co`), as `alias_differs` finds them: each as the steps reaching it.
    /// However deep (a worklist), in order; a message names at most five.
    fn alias_paths(&self, lvl: usize, t: &Val, b: &Val, co: bool) -> Vec<Vec<Step>> {
        let mut out = Vec::new();
        let mut work = vec![(lvl, t.clone(), b.clone(), co, Vec::new())];
        while let Some((lvl, t, b, co, path)) = work.pop() {
            if out.len() > 4 {
                break;
            }
            let (pt, pb) = (self.peel(&t), self.peel(&b));
            if co {
                if let Some((d, _)) = self.refined_alias(&pt) {
                    if self.refined_alias(&pb).is_none_or(|(e, _)| e != d) {
                        out.push(path);
                        continue;
                    }
                }
            }
            let at = |step: Step, x: &Val, y: &Val, co: bool, lvl: usize| {
                let mut p = path.clone();
                p.push(step);
                (lvl, x.clone(), y.clone(), co, p)
            };
            let mut next = Vec::new();
            match (self.force(&pt), self.force(&pb)) {
                (Val::TyCon(t1, a1), Val::TyCon(t2, a2)) if t1 == t2 && a1.len() == a2.len() => {
                    let vs = self.variance(t1);
                    for (k, (x, y)) in a1.iter().zip(a2.iter()).enumerate() {
                        match vs.get(k) {
                            Some(super::refine::Variance::Co) => next.push(at(Step::Part, x, y, co, lvl)),
                            Some(super::refine::Variance::Contra) => next.push(at(Step::Other, x, y, !co, lvl)),
                            _ => {
                                next.push(at(Step::Other, x, y, co, lvl));
                                next.push(at(Step::Other, x, y, !co, lvl));
                            }
                        }
                    }
                }
                (Val::Pi(_, _, _, a1, c1, _), Val::Pi(_, _, _, a2, c2, _)) => {
                    next.push(at(Step::Arg, &a1, &a2, !co, lvl));
                    let (r1, r2) = (apply_closure(&self.g, &c1, Val::var(lvl)), apply_closure(&self.g, &c2, Val::var(lvl)));
                    next.push(at(Step::Res, &r1, &r2, co, lvl + 1));
                }
                (x, y) => {
                    if let Some((x, y)) = self.applied_to_any(&x, &y, Val::var(lvl)) {
                        next.push(at(Step::Other, &x, &y, co, lvl + 1));
                    }
                    // A head of unknown variance (`m` in `m T`): invariant.
                    for (x, y) in self.applied_pairs(&x, &y).map(|(_, ps)| ps).unwrap_or_default() {
                        next.push(at(Step::Other, &x, &y, co, lvl));
                        next.push(at(Step::Other, &x, &y, !co, lvl));
                    }
                }
            }
            work.extend(next.into_iter().rev());
        }
        out
    }

    /// Function parameter `x` of type `t` at the alias (`b` at its base),
    /// as a message about the values of the alias the instance gives it
    /// says it (#254): where it gives them (its argument, a function's
    /// results, …), from the places `t` has the alias.
    fn alias_param(&self, cx: &Cx, x: &str, t: &Val, b: &Val, alias: &Text) -> super::AliasParam {
        let lvl = cx.lvl();
        let paths = self.alias_paths(lvl, t, b, false);
        let a = text!("`{alias}`");
        let mut gives: Vec<Text> = Vec::new();
        let mut only: Vec<Text> = Vec::new();
        for p in &paths {
            // A function of several arguments gives its results after the
            // last: `Int -> Int -> t` is a function whose results are `t`s.
            let mut p = p.clone();
            p.dedup_by(|x, y| *x == Step::Res && *y == Step::Res);
            let (g, o) = match p.split_first() {
                Some((Step::Arg, rest)) => (given_one(rest, &a), given_all(rest, &a, false)),
                _ => (None, None),
            };
            let g = g.unwrap_or_else(|| text!("a value that isn't a {a}"));
            let o = o.unwrap_or_else(|| text!("{a}s"));
            if !gives.contains(&g) {
                gives.push(g);
            }
            if !only.contains(&o) {
                only.push(o);
            }
        }
        if gives.is_empty() {
            gives.push(text!("a value that isn't a {a}"));
            only.push(text!("{a}s"));
        }
        let direct = paths.iter().all(|p| p.as_slice() == [Step::Arg]);
        let (bt, tt) = (self.peel(b), self.peel(t));
        let accepts = match self.force(&bt) {
            Val::Pi(_, _, _, d, _, _) => self.show_val(cx, &d),
            _ => self.show_val(cx, &bt),
        };
        let example = (!direct).then(|| {
            parens(&self.show_val(cx, &tt))
        });
        super::AliasParam { name: local_named(x), gives: gives.joined(" or "), only: only.joined(" and "), accepts, example }
    }

    /// The types an instance's function `g` gives its explicit parameters,
    /// by the class's binder each is (its explicit ones, in order), and its
    /// result, at the class's arguments `args`: where `g`'s signature says
    /// them in terms of `args` alone. None where the two don't line up.
    fn inst_param_types(&self, g: Option<DefId>, args: &[(Val, Icit, Mult)]) -> (HashMap<usize, Val>, Option<Val>) {
        let mut out = HashMap::new();
        let Some(g) = g else { return (out, None) };
        let class_expl: Vec<usize> = (0..args.len()).filter(|i| args[*i].1 == Icit::Expl).collect();
        let mut ty = eval(&self.g, &crate::core::Env::new(), &self.g.defs[g.0 as usize].ty);
        let (mut j, mut k) = (0, 0);
        let mut found = Vec::new();
        while let Val::Pi(_, _, icit, d, c, _) = self.force(&ty) {
            // Its own implicit binders (an instance's type variables) are
            // placeholders no context binds.
            let v = match icit {
                Icit::Expl => {
                    let Some(i) = class_expl.get(j) else { return (out, None) };
                    found.push((*i, (*d).clone()));
                    j += 1;
                    args[*i].0.clone()
                }
                _ => Val::var(PLACEHOLDER + k),
            };
            ty = apply_closure(&self.g, &c, v);
            k += 1;
        }
        if j != class_expl.len() {
            return (out, None);
        }
        for (i, d) in found {
            if !mentions_placeholder(&self.g, &d) {
                out.insert(i, d);
            }
        }
        (out, Some(ty).filter(|t| !mentions_placeholder(&self.g, t)))
    }

    /// The dictionaries found through a refinement alias in this module
    /// (#226): at a call of a class's function, that call's obligations;
    /// otherwise (passed to generic code, or an instance's context) every
    /// function of the class's, at any arguments.
    pub(super) fn alias_dict_obligations(&mut self) {
        let dicts = std::mem::take(&mut self.alias_dicts);
        let calls = std::mem::take(&mut self.class_calls);
        let uses = std::mem::take(&mut self.class_value_uses);
        let local_calls = std::mem::take(&mut self.class_local_calls);
        if dicts.is_empty() {
            return;
        }
        // The calls whose dictionary is a request's: one, or each call of
        // a local defined as the class's function (#252).
        let mut direct: HashMap<MetaId, Vec<(DefId, PendingPre)>> = HashMap::new();
        let calls = calls.into_iter().filter_map(|c| match c.call.spine() {
            (Tm::Def(f), spine) => {
                let lay = self.method_layout(*f)?;
                match spine.get(lay.dict).map(|d| d.head()) {
                    Some(Tm::Meta(m)) if spine.len() >= lay.arity => Some((*m, c)),
                    _ => None,
                }
            }
            _ => None,
        });
        for (m, c) in calls.collect::<Vec<_>>().into_iter().chain(local_calls) {
            if let Tm::Def(f) = c.call.head() {
                direct.entry(m).or_default().push((*f, c));
            }
        }
        // Its uses as a value: those not compared with an expected type
        // are checked at any arguments, where they are.
        let mut values: HashMap<MetaId, Vec<(DefId, Span)>> = HashMap::new();
        for (m, f, span, _) in &uses {
            let at = values.entry(*m).or_default();
            if !uses.iter().any(|(n, _, s, checked)| n == m && s == span && *checked) && !at.contains(&(*f, *span)) {
                at.push((*f, *span));
            }
        }
        let mut done = HashSet::new();
        let saved_spec = self.in_spec;
        for ad in dicts {
            // A specification elaborated twice obliges once (`oblige`).
            self.in_spec = ad.in_spec as usize;
            let key = (ad.span, ad.class, ad.pos, format!("{:?}", ad.dict), ad.meta);
            if !done.insert(key) {
                continue;
            }
            // Each call, and each use as a value (#252).
            let cs = ad.meta.and_then(|m| direct.get(&m));
            let used = ad.meta.is_some_and(|m| uses.iter().any(|u| u.0 == m));
            if cs.is_some() || used {
                for (f, c) in cs.into_iter().flatten() {
                    let (f, cx) = (*f, c.cx.clone());
                    let call = crate::core::zonk_metas(&self.g, cx.lvl(), &c.call);
                    self.alias_method_obligations(&ad, f, Some((&cx, &call, c.span)));
                }
                for (f, span) in ad.meta.and_then(|m| values.get(&m)).into_iter().flatten() {
                    let at = AliasDict { span: *span, ..ad.clone() };
                    self.alias_method_obligations(&at, *f, None);
                }
                continue;
            }
            let mut fs: Vec<DefId> =
                self.class_methods.iter().copied().filter(|f| self.method_layout(*f).is_some_and(|l| l.class == ad.class)).collect();
            fs.sort();
            for f in fs {
                self.alias_method_obligations(&ad, f, None);
            }
        }
        self.in_spec = saved_spec;
    }
}

/// One condition for a value of a type with a refinement alias inside to be
/// of it, where the same type at the alias's base isn't (`alias_goals`).
enum AliasGoal {
    /// A goal about the value (under `match`es reaching the part), the
    /// predicate as written, the alias, and the aliases from the one the
    /// predicate is written in to it (`ChainPred::path`).
    Value(Tm, Text, DefId, super::refine::Chain),
    /// A part a finite walk doesn't reach (a recursive type, a function),
    /// inside the value or the value itself: its type at the alias and at
    /// the base (if they say nothing of values the walk bound), the
    /// instance's own type for it (likewise), and for a list, the goals
    /// that `list.all` its elements are of the alias, and how written.
    Part { t: Option<Val>, b: Option<Val>, inst: Option<Val>, each: Option<(Vec<Tm>, Text)>, inside: bool },
}

/// Whether `t` mentions one of the `n` innermost variables it is under.
fn mentions_from(t: &Tm, n: usize) -> bool {
    fn go(t: &Tm, depth: usize, n: usize) -> bool {
        match t {
            Tm::Var(i) => *i >= depth && *i < depth + n,
            _ => t.any_sub(|x, k| go(x, depth + k, n)),
        }
    }
    go(t, 0, n)
}

/// Whether a term depends on a local.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Depends {
    No,
    /// As its unknowns turn out.
    Maybe,
    Yes,
}

/// Whether `t` depends on the last local, which is `Var(i)` in it. Where a
/// call or a `match` still waits for an unknown, what it mentions may go
/// once that is known.
fn depends_on_last(t: &Tm, i: usize) -> Depends {
    let mut out = if matches!(t, Tm::Var(j) if *j == i) { Depends::Yes } else { Depends::No };
    t.any_sub(|x, n| {
        out = out.max(depends_on_last(x, i + n));
        out == Depends::Yes
    });
    let waits = match t.head() {
        Tm::Meta(_) => true,
        Tm::Def(_) | Tm::Case(..) | Tm::PrimApp(..) | Tm::Field(..) => has_unknown(t),
        _ => false,
    };
    if waits { out.min(Depends::Maybe) } else { out }
}

/// Whether `t`, its solved unknowns put in, has any unknown.
fn has_unknown(t: &Tm) -> bool {
    matches!(t, Tm::Meta(_)) || t.any_sub(|x, _| has_unknown(x))
}

/// The first level of the placeholders standing for an instance function's
/// own binders, which no context binds.
const PLACEHOLDER: usize = usize::MAX / 4;

/// Whether `v` mentions a placeholder (`PLACEHOLDER` and above). Quoted
/// above every level, so that none underflows.
fn mentions_placeholder(g: &Globals, v: &Val) -> bool {
    const TOP: usize = usize::MAX / 2;
    fn go(t: &Tm, depth: usize) -> bool {
        match t {
            Tm::Var(i) if *i >= depth => TOP - 1 - (i - depth) >= PLACEHOLDER,
            _ => t.any_sub(|x, n| go(x, depth + n)),
        }
    }
    go(&quote(g, TOP, v), 0)
}

/// A step into a type, to a place a refinement alias is (#254): a
/// function's argument or result, a part of a value (a covariant type
/// argument, a tuple's component), or anything else.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    Arg,
    Res,
    Part,
    Other,
}

/// What a value given at `path` is, one of them, where it isn't of alias
/// `a` (`a function whose results aren't `Nat`s`). None for a place this
/// can't say.
fn given_one(path: &[Step], a: &Text) -> Option<Text> {
    match path {
        [] => Some(text!("a value that isn't a {a}")),
        [Step::Res, rest @ ..] => Some(text!("a function whose results {}", given_pred(rest, a, true)?)),
        [Step::Part, rest @ ..] => Some(text!("a value with parts that {}", given_pred(rest, a, true)?)),
        [Step::Arg, Step::Arg, rest @ ..] => Some(text!("a function that calls its function argument with {}", given_all(rest, a, true)?)),
        _ => None,
    }
}

/// The values given at `path`, all of them: those that aren't of alias `a`
/// (`neg`), or those that are.
fn given_all(path: &[Step], a: &Text, neg: bool) -> Option<Text> {
    match path {
        [] if neg => Some(text!("values that aren't {a}s")),
        [] => Some(text!("{a}s")),
        [Step::Res, rest @ ..] => Some(text!("functions whose results {}", given_pred(rest, a, neg)?)),
        [Step::Part, rest @ ..] => Some(text!("values with parts that {}", given_pred(rest, a, neg)?)),
        [Step::Arg, Step::Arg, rest @ ..] => Some(text!("functions that call their function arguments with {}", given_all(rest, a, neg)?)),
        _ => None,
    }
}

/// What the values at `path` are, said of several: `aren't `Nat`s`, `are
/// functions whose results …`.
fn given_pred(path: &[Step], a: &Text, neg: bool) -> Option<Text> {
    match path {
        [] if neg => Some(text!("aren't {a}s")),
        [] => Some(text!("are {a}s")),
        [Step::Part, rest @ ..] => Some(text!("have parts that {}", given_pred(rest, a, neg)?)),
        _ => Some(text!("are {}", given_all(path, a, neg)?)),
    }
}

/// Whether `s` embeds in `t` (homeomorphic embedding): `t` is `s` with
/// more around or inside it (`T Int` embeds in `T (List Int)`). Every
/// endless sequence of types has one that embeds in a later one. Each pair
/// of parts is decided once.
fn embeds(s: &Tm, t: &Tm) -> bool {
    fn go(s: &Tm, t: &Tm, memo: &mut HashMap<(usize, usize), bool>) -> bool {
        let key = (s as *const Tm as usize, t as *const Tm as usize);
        if let Some(b) = memo.get(&key) {
            return *b;
        }
        let r = tm_eq(s, t)
            || match (s, t) {
                (Tm::TyConApp(a, xs), Tm::TyConApp(b, ys)) => a == b && xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| go(x, y, memo)),
                _ => false,
            }
            || t.any_sub(|c, k| k == 0 && go(s, c, memo));
        memo.insert(key, r);
        r
    }
    go(s, t, &mut HashMap::new())
}

impl Elab {
    /// The value `name` names in module `module`: a class's function there.
    pub fn class_fn_sym(&self, module: &str, name: &str) -> Option<Sym> {
        self.modules.get(module)?.values.get(name).copied()
    }

    /// The function or lemma `name` of the class `c`, if it has one.
    pub fn class_member(&self, c: &ClassDef, name: &str) -> Option<Sym> {
        let has = c.members.iter().any(|m| !matches!(m, ClassMember::Type { .. }) && m.name().name == name);
        self.class_fn_sym(&c.module, name).filter(|s| has && matches!(s, Sym::Def(_)))
    }
}
