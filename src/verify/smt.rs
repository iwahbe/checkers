//! Translation of an obligation to SMT-LIB 2 (SPEC §7.3).
//!
//! Every term is translated together with its sort. Sorts only depend on type
//! arguments, never on values, so a dependent family such as `Parsed a src k`
//! becomes the parametric datatype `Parsed a`. Functions defined in the module
//! (and imported `transparent` ones) are reflected as `define-fun-rec`,
//! instantiated per type; others are uninterpreted. Every application of a
//! function with a postcondition contributes that postcondition (#538).

use crate::core::{eval, force, max_var, quote, CaseTm, ConId, DefId, Lit, Mult, Prim, Tm, TyId, Val};
use super::grow::{self, Node, Way};
use crate::elab::{has_meta, Elab, ObFacts, ObLocals, Obligation};
use super::Sx;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use crate::core::{module_named, verbatim, wording};
use std::fmt;
use std::rc::Rc;

/// Why an obligation can't be sent to the solver (E0451).
#[derive(Debug, Clone, PartialEq)]
pub enum Outside {
    Phrase(&'static str),
    /// One that names something of the program's.
    Of(crate::core::Text),
}

/// What a term with a type error is outside the fragment for (§7.3).
const TYPE_ERROR: &str = "code with a type error";

impl Outside {
    /// Code with a type error: an elaborated error, or a term whose parts
    /// don't have the sorts its place needs. Never given to Z3 (§7.3).
    pub fn type_error() -> Outside {
        Outside::Phrase(TYPE_ERROR)
    }

    pub fn is_type_error(&self) -> bool {
        matches!(self, Outside::Phrase(TYPE_ERROR))
    }

    /// What the obligation involves, as a diagnostic says it.
    pub fn text(&self) -> crate::core::Text {
        match self {
            Outside::Phrase(why) => wording(why),
            Outside::Of(why) => why.clone(),
        }
    }
}

type Tx<T> = Result<T, Outside>;

/// A call that shows values of a type (§9.11) at a type the prover can't
/// tell from others of its sort.
const NO_DESC: &str = "showing values of a type the prover can't name";
const VALUE_TYPE: &str = "a type computed from a value the prover can't see";

/// The sort of a datatype's field whose type its declaration doesn't say
/// (computed from the type's parameters): a value of any type, written by
/// a function from each type's sort and read by one to it (`Builder::held`).
const HELD: &str = "held value";

fn held_sort() -> Sort {
    Sort::Unin(HELD.into(), Vec::new())
}

pub fn is_held(s: &Sort) -> bool {
    matches!(s, Sort::Unin(n, _) if n == HELD)
}

/// A model's value as a term, where a query can name all it is made of.
fn written(x: &super::Sx) -> Option<String> {
    let t = super::print_sx(x);
    (!t.contains('!')).then_some(t)
}

/// What a sequence in a query is built of (`index_parts`).
#[derive(Clone)]
enum SeqPart {
    /// `(seq.++ a b)`.
    Concat(String, String),
    /// `(seq.extract src from n)`.
    Extract(String, String, String),
    /// `(seq.unit x)`.
    Unit(String),
}

/// A builtin with a meaning of its own in the solver, translated exactly.
#[derive(Clone, Copy)]
enum Exact {
    /// `std.collection.bag.of` of a list: its counts, as a recursive
    /// definition over the list datatype, which is what its body
    /// (`uncons` at `Seq (List a)`) says. Of another sequence, its body.
    BagOf,
    /// `std.collection.bag.count`: a count read from the bag.
    BagCount,
    /// `std.collection.bag.sum`: counts added.
    BagSum,
    /// `std.collection.bag.empty`: no counts.
    BagEmpty,
    /// `std.collection.bag.add`: one value counted once more.
    BagAdd,
    /// `std.utf8.encode`, `std.string.bytes`: a string's UTF-8 bytes
    /// (`Builder::bytes_of`).
    Bytes,
    /// `std.core.array_rest`: the slice after the first element.
    ArrayRest,
    /// `std.core.array_slice`: the elements from `i` to `j`, a slice.
    ArraySlice,
    /// `std.collection.array.array_empty`: no elements.
    ArrayEmpty,
    /// `std.collection.array.array_one`: one element.
    ArrayOne,
    /// `std.bytes.matches_at`: the Rust primitive, exactly.
    MatchesAt,
    /// `std.core.size`: its definition, by its argument's sort (§5.3).
    Size,
}

fn exact(e: &Elab, d: DefId) -> Option<Exact> {
    let info = &e.g.defs[d.0 as usize];
    // `bag.of` has a body, which says what the list's definition does.
    if (&*info.module, &*info.name) == ("std.collection.bag", "of") {
        return Some(Exact::BagOf);
    }
    if info.body.is_some() {
        return None;
    }
    Some(match (&*info.module, &*info.name) {
        ("std.collection.bag", "count") => Exact::BagCount,
        ("std.collection.bag", "sum") => Exact::BagSum,
        ("std.collection.bag", "empty") => Exact::BagEmpty,
        ("std.collection.bag", "add") => Exact::BagAdd,
        ("std.utf8", "encode") | ("std.string", "bytes") => Exact::Bytes,
        ("std.collection.array", "array_rest") => Exact::ArrayRest,
        ("std.collection.array", "array_slice") => Exact::ArraySlice,
        ("std.collection.array", "array_empty") => Exact::ArrayEmpty,
        ("std.collection.array", "array_one") => Exact::ArrayOne,
        ("std.bytes", "matches_at") => Exact::MatchesAt,
        ("std.core", "size") => Exact::Size,
        _ => return None,
    })
}

/// Whether a call of `d` is an application in what the prover is given,
/// which a fact can be used at (`reads`): not one it has as arithmetic or a
/// sequence built of others.
pub fn applied(e: &Elab, d: DefId) -> bool {
    matches!(exact(e, d), None | Some(Exact::BagCount))
}

/// What the prover is given of a function at its calls, by how they are
/// translated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Known {
    /// A builtin with a meaning of its own in the solver, or whose
    /// postconditions say all there is of its result.
    Exactly,
    /// Its definition (`define-fun-rec`, or a constant's value).
    Reflected,
    /// Uninterpreted, with its postconditions at each call.
    Postconditions,
    /// Uninterpreted, with nothing but its type.
    Opaque,
}

impl Known {
    /// Whether the prover sees what the function computes.
    pub fn sees_into(self) -> bool {
        matches!(self, Known::Exactly | Known::Reflected)
    }
}

/// Whether `d`'s definition is visible to the solver in a query of module
/// `user` (#506).
fn visible(e: &Elab, user: &str, d: DefId) -> bool {
    let info = &e.g.defs[d.0 as usize];
    // `opaque` covers `partial` functions and builtins.
    info.body.is_some() && !info.opaque && ((*info.module == *user && !e.hidden_copy(d)) || e.transparent.contains(&d))
}

/// What a query of module `user` is given of `d` at its calls; `class_fn`
/// is the class's function where `d` is its instance's, called through it
/// (`member_app` gives that function's postconditions too).
pub fn known(e: &Elab, user: &str, d: DefId, class_fn: Option<DefId>) -> Known {
    let posts = |d: DefId| e.specs.get(&d).is_some_and(|s| s.preds.iter().any(|p| p.is_post));
    let info = &e.g.defs[d.0 as usize];
    // `array.set`: the result's length, and each element.
    let whole = (&*info.module, &*info.name) == ("std.collection.array", "set");
    if whole || exact(e, d).is_some() {
        Known::Exactly
    } else if visible(e, user, d) {
        Known::Reflected
    } else if posts(d) || class_fn.is_some_and(posts) {
        Known::Postconditions
    } else {
        Known::Opaque
    }
}

fn out<T>(why: &'static str) -> Tx<T> {
    Err(Outside::Phrase(why))
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Sort {
    Int,
    Bool,
    Str,
    /// A size (§5.3): a value's parts, and its numbers.
    Size,
    /// An array (#624): a sequence of its elements' sort.
    Seq(Box<Sort>),
    /// A multiset of elements of a sort: counts (#553, #625).
    Bag(Box<Sort>),
    /// A datatype with its type arguments.
    Data(TyId, Vec<Sort>),
    /// An uninterpreted sort: an abstract type or a type variable.
    Unin(String, Vec<Sort>),
    /// A function value (#630): Z3's array from its parameter's sort to its
    /// result's, curried (`Int -> Int -> Int` is an array of arrays), so a
    /// partial application is a value too; applying it is `select`, a
    /// lambda is a `lambda`.
    Fun(Box<Sort>, Box<Sort>),
}

/// The SMT name of a program symbol (a function, constant, local, datatype,
/// constructor, field or sort): its name, quoted, after a `#`. Z3's names
/// are simple symbols (SMT-LIB §3.1), which never have a `#`, so a
/// program's `seq.unit` is never Z3's.
fn sym(s: &str) -> String {
    format!("|#{}|", s.replace('|', "_"))
}

/// A datatype's sort's arguments; none of any other sort's.
fn sargs_of(s: &Sort) -> &[Sort] {
    match s {
        Sort::Data(_, xs) => xs,
        _ => &[],
    }
}

/// The recognizer Z3 makes for the constructor or stand-in named `con` (a
/// `sym`): `is-` before its name.
fn is_sym(con: &str) -> String {
    format!("|is-{}|", con.trim_matches('|'))
}

impl Sort {
    /// Whether the uninterpreted sort named `n` occurs in this one.
    fn mentions(&self, n: &str) -> bool {
        match self {
            Sort::Int | Sort::Bool | Sort::Str | Sort::Size => false,
            Sort::Seq(x) | Sort::Bag(x) => x.mentions(n),
            Sort::Data(_, args) => args.iter().any(|a| a.mentions(n)),
            Sort::Unin(m, args) => m == n || args.iter().any(|a| a.mentions(n)),
            Sort::Fun(p, r) => p.mentions(n) || r.mentions(n),
        }
    }

    pub(crate) fn render(&self, e: &Elab) -> String {
        match self {
            Sort::Int => "Int".into(),
            Sort::Bool => "Bool".into(),
            Sort::Size => sym(SIZE),
            // A string is its characters' scalar values (§7.3): `++`, `len`
            // and `==` are then native. A name for `(Seq Int)`, so that the
            // names made of sorts tell it from an array of integers.
            Sort::Str => STR.into(),
            Sort::Seq(x) => format!("(Seq {})", x.render(e)),
            Sort::Bag(x) => format!("(Array {} Int)", x.render(e)),
            Sort::Data(t, args) if grow::growth(e).nested(e, *t) => sym(&nested_name(e, *t, args)),
            Sort::Data(t, args) => apply_sort(ty_sym(e, *t), args, e),
            Sort::Unin(n, args) => apply_sort(sym(n), args, e),
            Sort::Fun(p, r) => format!("(Array {} {})", p.render(e), r.render(e)),
        }
    }
}

/// A size's sort (§5.3), its constructor, and its parts and numbers.
const SIZE: &str = "std.core.Size";
const SIZE_MK: &str = "size.of";
const SIZE_SEL: [&str; 2] = ["size.parts", "size.numbers"];
/// The functions giving a value's parts and its numbers, by its sort, and
/// those giving what a sequence's elements hold of each: how their names
/// begin (declared after the others, which their definitions may use), and
/// how those definitions do.
const SIZE_FNS: [&str; 2] = ["parts<", "numbers<"];
/// A string's sort: a name for `(Seq Int)`, which every query defines.
pub const STR: &str = "|#std.string.String|";
/// How many characters a string has: `seq.len`, which it is replaced by in
/// every query (`counted`) but the one without the quantified axioms, asked
/// for a counterexample, which knows only that it isn't negative. Z3 finds a
/// model where a recursive function adds up strings' lengths
/// (`total xs > 3`) only so; the strings are then chosen (`mod::realized`).
pub const CHARS: &str = "|#chars|";
/// The UTF-8 bytes of a character, of a string (`Builder::bytes_fun`), and
/// the string whose bytes are given.
const ENC: &str = "|#bytes.enc|";
pub const BYTES: &str = "|#bytes|";
const TEXT: &str = "|#bytes.text|";
/// How the keys of the axioms about `std.string`'s builtins end
/// (`Builder::string_builtin`).
const STRING_AXIOM: &str = ".chars";
const SUM: &str = "sum.";
const SUM_BODY: &str = " (ite (= (seq.len s) 0) 0 ";
/// `<` and `<=` of sizes, over their parts and numbers: what a query is
/// built with, each written out in the texts Z3 is given (`ordered`).
const SIZE_LT: [&str; 2] = ["size.lt", "size.le"];

/// `t` with each `SIZE_LT` written out: by the parts, then by the numbers.
/// The two ways to say it mean the same, and Z3 searches differently with
/// each. `eager` has first what holds either way, that the parts are no
/// more: known at once, where the numbers are only declared
/// (`Builder::without_numbers`). Where they are defined, it would have Z3
/// unfold them wherever the parts may tie, so the other is used.
fn ordered(t: &str, eager: bool) -> Option<String> {
    let heads = SIZE_LT.map(|f| format!("({} ", sym(f)));
    let at = heads.iter().filter_map(|h| t.find(h.as_str())).min()?;
    let mut out = String::with_capacity(t.len() * 2);
    order_into(&t[at..], &heads, eager, &mut out);
    Some(format!("{}{out}", &t[..at]))
}

fn order_into(mut t: &str, heads: &[String; 2], eager: bool, out: &mut String) {
    while let Some((at, k)) = heads.iter().enumerate().filter_map(|(k, h)| Some((t.find(h.as_str())?, k))).min() {
        *out += &t[..at];
        t = &t[at + heads[k].len()..];
        let [p, m, q, n] = [(); 4].map(|()| {
            let x = &t[..sexp_len(t)];
            t = t[x.len()..].trim_start_matches(' ');
            let mut y = String::new();
            order_into(x, heads, eager, &mut y);
            y
        });
        t = t.strip_prefix(')').unwrap_or(t);
        let last = ["<", "<="][k];
        *out += &if eager { format!("(and (<= {p} {q}) (or (< {p} {q}) ({last} {m} {n})))") } else { format!("(or (< {p} {q}) (and (= {p} {q}) ({last} {m} {n})))") };
    }
    *out += t;
}

/// The length of the expression `t` starts with.
fn sexp_len(t: &str) -> usize {
    let (b, mut i, mut depth) = (t.as_bytes(), 0, 0);
    while i < b.len() {
        match b[i] {
            b'(' => depth += 1,
            b')' if depth == 0 => return i,
            b')' => depth -= 1,
            // A quoted name, or a string (one with a quote in it is two).
            q @ (b'|' | b'"') => i += 1 + t[i + 1..].find(q as char).unwrap_or(0),
            b' ' | b'\n' if depth == 0 => return i,
            _ => {}
        }
        i += 1;
        if depth == 0 && b[i - 1] == b')' {
            return i;
        }
    }
    i
}

/// The parts and numbers of the size `t`: as written, where it is made
/// where it is used.
fn size_split(t: &str) -> (String, String) {
    if let Some(x) = t.strip_prefix(&format!("({} ", sym(SIZE_MK))).and_then(|x| x.strip_suffix(')')) {
        let (parts, numbers) = x.split_at(sexp_len(x));
        return (parts.to_string(), numbers.trim_start().to_string());
    }
    (format!("({} {t})", sym(SIZE_SEL[0])), format!("({} {t})", sym(SIZE_SEL[1])))
}

/// A sum of terms, for Z3: `0` for none.
fn sum(parts: Vec<String>) -> String {
    match parts.len() {
        0 => "0".into(),
        1 => parts.into_iter().next().unwrap_or_default(),
        _ => format!("(+ {})", parts.join(" ")),
    }
}

fn apply_sort(head: String, args: &[Sort], e: &Elab) -> String {
    if args.is_empty() {
        head
    } else {
        format!("({head} {})", args.iter().map(|a| a.render(e)).collect::<Vec<_>>().join(" "))
    }
}

fn ty_sym(e: &Elab, t: TyId) -> String {
    let ti = &e.g.tys[t.0 as usize];
    sym(&format!("{}.{}", ti.module, ti.name))
}

/// The name of a nested type's sort at `args` (`Growth::nested`): a datatype
/// of its own, not an instance of a parametric one.
fn nested_name(e: &Elab, t: TyId, args: &[Sort]) -> String {
    let ti = &e.g.tys[t.0 as usize];
    format!("{}.{}{}", ti.module, ti.name, at_sorts(e, args))
}

/// The sorts an instance's names end in, `<Int,(Seq Int)>`.
fn at_sorts(e: &Elab, args: &[Sort]) -> String {
    if args.is_empty() {
        return String::new();
    }
    format!("<{}>", args.iter().map(|s| s.render(e)).collect::<Vec<_>>().join(","))
}

pub(crate) fn con_sym(e: &Elab, c: ConId) -> String {
    let ci = &e.g.cons[c.0 as usize];
    let ti = &e.g.tys[ci.ty.0 as usize];
    sym(&format!("{}.{}", ti.module, ci.name))
}

/// The recognizer of constructor `c`. Z3 names it `is-C` and resolves it by
/// its argument's sort; `(_ is C)` is ambiguous once a parametric datatype is
/// used at two sorts.
fn tester(e: &Elab, c: ConId) -> String {
    is_sym(&con_sym(e, c))
}

/// The symbol `s` with `at` at its end.
fn with_suffix(s: &str, at: &str) -> String {
    if at.is_empty() { s.to_string() } else { format!("{}{}|", s.trim_end_matches('|'), at.replace('|', "_")) }
}

fn sel_sym(e: &Elab, c: ConId, k: usize) -> String {
    let ci = &e.g.cons[c.0 as usize];
    let ti = &e.g.tys[ci.ty.0 as usize];
    sym(&format!("{}.{}.{}", ti.module, ci.name, k))
}

/// A stand-in constructor without fields, added to a datatype Z3 would
/// otherwise reject as not well-founded: one whose values all reach the type
/// again through an array or a function (`Cells cells : cells~Array Grid`,
/// `FromEmpty f : f~(Empty -> Absurd)`). Z3 doesn't count an empty array as a
/// base. The program can't build it, so it only adds values the solver must
/// consider; no value the program names is one (`real_values`).
fn base_sym(e: &Elab, id: TyId) -> String {
    let ti = &e.g.tys[id.0 as usize];
    sym(&format!("{}.{}#base", ti.module, ti.name))
}

/// A datatype a query declares: a type, over its parameters, or a nested
/// type at one instance.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Head {
    Data(TyId),
    At(TyId, Vec<Sort>),
}

impl Head {
    /// Its stand-in constructor (`base_sym`).
    fn base(&self, e: &Elab) -> String {
        match self {
            Head::Data(id) => base_sym(e, *id),
            // Before the sorts, which end the name: `is_base` looks for it.
            Head::At(id, args) => with_suffix(&base_sym(e, *id), &at_sorts(e, args)),
        }
    }
}


/// How many datatypes deep `value_terms` looks into a value's fields:
/// `Result (Error src) (Parsed a src i)` gives what `Parsed`'s fields say,
/// not what `Error`'s kind's do. Deeper facts made `std.json`'s proofs too
/// slow for Z3.
const DATA_DEPTH: usize = 2;

/// A slot of a known dictionary's key (`dict_args`): a dictionary in scope
/// it is built from, a value of the obligation or of a definition's
/// parameters, given to each function specialized at it (`slots`).
const SLOT: &str = "@slot";


/// What a de Bruijn variable stands for during translation.
#[derive(Clone)]
enum Ent {
    /// A term of the given sort.
    Term(String, Sort),
    /// A type: the sort it denotes, and the key of its descriptor
    /// (`desc_key`) where it is known: two types of one sort (`String`
    /// and `Bytes`) are shown differently (§9.11), so a function that shows
    /// values of a type parameter is a function of each descriptor.
    /// And which of the sort's types it is, as far as is known.
    Ty(Sort, Option<String>, Bound),
    /// Something the solver can't see (a value only used in types).
    Opaque(String),
    /// A known function value: a closed term (a top-level function or a
    /// lambda without free variables), keyed for instance names.
    Known(String),
    /// A type constructor not applied to its last argument (`List` for a
    /// `Functor`, M25): `\y -> T … y`, closed.
    /// The descriptor keys of its arguments, where known.
    TyFun(TyId, Vec<Sort>, Vec<Option<String>>),
    /// A type constructor variable (`f` of kind `Type -> Type`): an
    /// uninterpreted sort of that name, applied to its arguments' sorts.
    TyVar(String),
}

impl fmt::Debug for Ent {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Ent::Term(t, _) => write!(f, "{t}"),
            Ent::Ty(..) => write!(f, "<type>"),
            Ent::Known(k) => write!(f, "{k}"),
            Ent::Opaque(w) => write!(f, "<{w}>"),
            Ent::TyFun(..) | Ent::TyVar(_) => write!(f, "<type constructor>"),
        }
    }
}

/// A type, and the scope it is over: what each of its levels stands for. A
/// value is met in other scopes than the one its type is known in (a
/// parameter of a callee whose condition is translated), where those levels
/// are other values.
#[derive(Clone)]
struct Typed {
    env: Rc<Vec<Ent>>,
    ty: Val,
}

/// A type's membership predicate (`Builder::dom_pred`).
#[derive(Clone)]
struct Member {
    /// Its declaration.
    decl: String,
    /// What it says of its values, as facts Z3 uses at the terms it has.
    axioms: Vec<String>,
    /// What it is of a value, `|dom.x|`, where that is all it says: given as
    /// a definition where the type isn't recursive (`defined_doms`).
    is: Option<String>,
}

/// Which type of its sort a type parameter is (`Ent::Ty`), for what is
/// said of its values.
#[derive(Clone)]
enum Bound {
    /// Not known: what the widest type of the sort says (`Builder::widest`).
    Widest,
    /// The type itself: a type parameter of the obligation, of a sort of its
    /// own.
    Exact,
    /// Every value of the sort. An instance's parameter may be: its body was
    /// checked with nothing known of the type, so it holds with any set of
    /// values as the type.
    Every,
    /// A type, over an environment: the one a known dictionary the instance
    /// is given is for.
    Type(Rc<(Tm, Vec<Ent>)>),
}

/// What a known dictionary is (`Builder::known_dict_type`): its term, the
/// environment that is over, and the types its class is at.
struct DictType {
    tm: Tm,
    env: Vec<Ent>,
    of: Vec<Tm>,
}

/// The arguments of a class's type.
fn class_args(ty: &Tm) -> Vec<Tm> {
    let (h, args) = ty.spine_cloned();
    let first = if let Tm::TyConApp(_, v) = h { v.clone() } else { Vec::new() };
    first.into_iter().chain(args).collect()
}

/// The free variables of `t`, under `depth` binders, in the order it mentions
/// them and not the one they were bound in: a type is one type, with one
/// predicate, wherever it is written.
fn mentioned(t: &Tm, depth: usize) -> Vec<usize> {
    fn go(t: &Tm, depth: usize, out: &mut Vec<usize>) {
        if let Tm::Var(i) = t {
            if let Some(i) = i.checked_sub(depth).filter(|i| !out.contains(i)) {
                out.push(i);
            }
        }
        t.each_sub(|x, k| go(x, depth + k, out));
    }
    let mut out = Vec::new();
    go(t, depth, &mut out);
    out
}

/// `t` with `by` for its free variable `i`, under `depth` binders.
fn instead(t: &Tm, i: usize, by: &Tm, depth: usize) -> Tm {
    match t {
        Tm::Var(j) if *j == i + depth => crate::core::shift(by, depth, 0),
        _ => t.map_sub(|x, k| instead(x, i, by, depth + k)),
    }
}

/// A use of a function at a sort instance.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Inst {
    def: DefId,
    tys: Vec<Sort>,
    /// Keys of known function arguments (higher-order specialization).
    funs: Vec<String>,
    /// The descriptor keys (`desc_key`) of the type arguments whose
    /// descriptors the function is given (`desc_params`, §9.11): the
    /// instance is a function of each.
    descs: Vec<String>,
    /// The tables (`Indexed`) given as value arguments, by parameter: the
    /// instance is the function at each, so a query has the table only
    /// where the body uses it, through its length and elements, not as a
    /// value Z3 would build a model of (`Builder::table_arg`).
    tables: Vec<(usize, DefId)>,
}

/// An application whose postcondition should be assumed.
/// A reflected instance's definition: name, `define-funs-rec` head, body.
type Defn = (String, String, String);
/// An instance's environment, parameters and result sort.
type InstSig = (Vec<Ent>, Vec<(String, Sort)>, Sort);

#[derive(Clone)]
struct PostUse {
    def: DefId,
    env: Vec<Ent>,
    /// The result is a `Nat`: assumed where the precondition holds.
    nat: bool,
    /// What the result's type says of it (`value_terms`: `(Nat, (j~Nat, i
    /// <= j))`, `Pair Nat (j~Nat, i <= j)`), assumed too where the
    /// precondition holds.
    parts: Vec<String>,
    /// Where the call is reached (`Builder::path`): the conditions of the
    /// arms around it. There its arguments are of their types and the
    /// callee's preconditions hold: the call was checked there. Elsewhere
    /// neither need be (`Some`'s field, of a `None`).
    path: Vec<String>,
    /// The types of the callee's parameters at the call, its type arguments
    /// put in, over `Builder`'s environment at the call and then the
    /// callee's parameters; and that environment.
    types: Vec<Tm>,
    caller: Vec<Ent>,
    /// `types` with the type arguments put in without refinements, `Array
    /// Int` for `Array U32` (`wide_types`).
    wide: Option<Vec<Tm>>,
    /// Where the callee has a `forall` precondition and a body the solver
    /// sees: what the calls in its body give where this call is reached,
    /// its `reached_fn` (the name, and applied to the arguments).
    reached: Option<(String, String)>,
    /// The call's type arguments that are closed types, by parameter: a
    /// lambda in the postcondition that mentions one is the lambda at that
    /// type (`known_fun`), as written where the call is.
    tys: Vec<(usize, Tm)>,
    /// The types put in for the unknowns of its postconditions (§7.2, *Free
    /// types*): each closed, or one of `extra`.
    free: Vec<(crate::core::MetaId, FreeTy)>,
    extra: Vec<Ent>,
    /// The call is made by a known function an instance is given: checked
    /// where that is written, at arguments of the types it has there, which
    /// the instance's type parameters don't say (`Bound`).
    given: bool,
}

/// A type put in for an unknown (`PostUse::free`).
#[derive(Clone)]
enum FreeTy {
    Closed(Tm),
    /// Element `k` of `PostUse::extra`.
    Extra(usize),
}

/// What it takes to reflect only some definitions: the declarations that
/// aren't reflected anyway, and each reflected one (name, head, body, its
/// uninterpreted declaration).
pub struct Focus {
    others: Vec<String>,
    /// The copies of functions the group's conditions apply (`definitions`).
    copies: String,
    group: Vec<Reflected>,
}

/// A reflected definition: its name, head and body, and the declaration
/// that leaves it uninterpreted.
type Reflected = (String, String, String, Option<String>);

impl Focus {
    /// Reflect the definitions `terms` mention, and with `reach` the ones
    /// their bodies reach that can't recurse (a function given a closed
    /// lambda, copied for it), which Z3 unfolds only finitely; leave the rest
    /// uninterpreted. `None` if that is all or none of them.
    fn mentioned_in(&self, terms: &str, reach: bool) -> Option<String> {
        let index: HashMap<&str, usize> = self.group.iter().enumerate().map(|(k, g)| (g.0.trim_matches('|'), k)).collect();
        let calls: Vec<BTreeSet<usize>> =
            self.group.iter().map(|g| symbols(&g.2).filter_map(|n| index.get(n).copied()).collect()).collect();
        // A definition recurses when it reaches itself.
        let recurses = |k: usize| {
            let mut seen = vec![false; calls.len()];
            let mut stack: Vec<usize> = calls[k].iter().copied().collect();
            while let Some(j) = stack.pop() {
                if j == k {
                    return true;
                }
                if !std::mem::replace(&mut seen[j], true) {
                    stack.extend(calls[j].iter().copied());
                }
            }
            false
        };
        let mut on_set: BTreeSet<usize> = symbols(terms).filter_map(|n| index.get(n).copied()).collect();
        let mut stack: Vec<usize> = if reach { on_set.iter().copied().collect() } else { Vec::new() };
        while let Some(k) = stack.pop() {
            for &j in &calls[k] {
                if !on_set.contains(&j) && !recurses(j) {
                    on_set.insert(j);
                    stack.push(j);
                }
            }
        }
        let (on, off): (Vec<_>, Vec<_>) = self.group.iter().enumerate().partition(|(k, _)| on_set.contains(k));
        let (on, off): (Vec<_>, Vec<_>) = (on.into_iter().map(|(_, g)| g).collect(), off.into_iter().map(|(_, g)| g).collect());
        if on.is_empty() || off.is_empty() {
            return None;
        }
        self.reflecting(&on, &off)
    }

    /// The definitions with the ones named `off` declared only, as the line
    /// that defines them all together and what takes its place. `None` if
    /// none is.
    fn declaring(&self, off: &BTreeSet<String>) -> Option<(String, String)> {
        let (off, on): (Vec<_>, Vec<_>) = self.group.iter().partition(|g| off.contains(&g.0));
        if off.is_empty() {
            return None;
        }
        Some((self.defining(&self.group.iter().collect::<Vec<_>>()), format!("{}{}", self.declared(&off)?, if on.is_empty() { self.copies.clone() } else { self.defining(&on) })))
    }

    /// The declarations of the definitions `off`.
    fn declared(&self, off: &[&Reflected]) -> Option<String> {
        off.iter().map(|g| Some(format!("{}\n", g.3.as_deref()?))).collect()
    }

    /// The definitions `on`, together.
    fn defining(&self, on: &[&Reflected]) -> String {
        let heads: Vec<&str> = on.iter().map(|g| g.1.as_str()).collect();
        let bodies: Vec<&str> = on.iter().map(|g| g.2.as_str()).collect();
        format!("{}(define-funs-rec ({}) ({}))\n", self.copies, heads.join(" "), bodies.join(" "))
    }

    /// The declarations, with the definitions `on` reflected and `off` not.
    fn reflecting(&self, on: &[&Reflected], off: &[&Reflected]) -> Option<String> {
        let mut out = String::new();
        for d in &self.others {
            out += d;
            out += "\n";
        }
        out += &self.declared(off)?;
        out += &self.defining(on);
        Some(out)
    }
}

/// Reflected definitions, each its name, `define-funs-rec` head and body, as
/// Z3 is to be given them: the bodies, and the `define-fun`s to put before
/// them.
///
/// Z3 splits a recursive definition into cases only at an `ite` whose
/// condition applies no function of a `define-funs-rec` (`splits`), and
/// unfolds each case at an application only as the search reaches it. A
/// definition without such an `ite` is one case, which Z3 unfolds wherever the
/// function is applied, and so at the applications each unfolding makes,
/// without end: a function recursing over a sequence pattern (a `match` on
/// `uncons xs`, with `uncons` reflected), or over an `if` on `is_digit c`.
/// Whether a goal near one was proved then depended on whether Z3 met a
/// contradiction before its work limit, so on the order of the facts and how
/// they were written. So in such a definition, a condition that applies only
/// functions that don't recurse, through any number of calls, applies copies
/// of them made with `define-fun` instead, which Z3 substitutes where they
/// are used (`|uncons#cond|`); elsewhere the functions are kept, so that equal
/// arguments give equal applications at once. A condition applying a
/// recursive function is left as it is: Z3 can't split there.
///
/// Z3 asserts a case's body as soon as its conditions hold only where the
/// body applies no function of a `define-funs-rec` (the case is immediate,
/// `immediate`); it holds back every other case, assuming it doesn't hold,
/// until an unsat core names that assumption, and then lets one held-back
/// case go at a time. Where no case of a recursive definition is immediate
/// (`walk g xs`, whose empty case is an instance's `start []`), "one of its
/// cases holds" contradicts those assumptions at every application, so each
/// unsat core names the cases of some application and Z3 lets them go, one
/// at a time, at the applications each unfolding makes, without end: a goal
/// one unfolding away was `unknown` at every work limit. Which group a
/// function is in doesn't matter: Z3 looks for every `define-funs-rec`'s
/// functions. So in a definition with no immediate case, the applications
/// of functions Z3 expands at once and completely anyway (`eager`: one case,
/// no recursion, and applying only such functions) apply their copies
/// instead, where that makes a case immediate. Elsewhere they are kept:
/// holding back a case that applies one, Z3 unfolds less, and std's proofs
/// took more work where every such case was immediate.
///
/// A recursive call under a condition Z3 can't split (one applying a
/// recursive function, through any number of calls) is in the case of the
/// conditions above it, and Z3 unfolds the call whenever that case's guard
/// holds of the call's own arguments, by propagation alone, which its limit on
/// unfolding depth doesn't bound. A `decreasing` definition is such a case:
/// its only split is `D` (its `Nat` parameters non-negative), true again
/// of each recursive call. So such a condition is passed to a definition of
/// its own, as a parameter that Z3 splits on (`lifted`): unfolding the call
/// then waits for the search to decide the condition.
///
/// Each definition comes back as its head and body, followed by the heads
/// and bodies of the definitions lifted from it, which go wherever it does.
///
/// `cache` keeps each body as rewritten, for the other queries of the module:
/// a body is rewritten the same way in every group holding it (a group holds
/// every definition its members apply).
fn definitions(group: &[(&str, &str, &str)], cache: Option<&RefCell<Rewritten>>, lam_sorts: &HashMap<String, String>) -> (String, Vec<(String, String)>) {
    let index: HashMap<&str, usize> = group.iter().enumerate().map(|(k, g)| (g.0.trim_matches('|'), k)).collect();
    let calls: Vec<Vec<usize>> = group
        .iter()
        .map(|(name, _, body)| {
            let named = |s: &[String]| -> Vec<usize> {
                let mut c: Vec<usize> = s.iter().filter_map(|n| index.get(n.as_str()).copied()).collect();
                c.sort();
                c.dedup();
                c
            };
            if let Some(s) = cache.and_then(|c| c.borrow().symbols.get(*name).cloned()) {
                return named(&s);
            }
            let mut s: Vec<String> = symbols(body).map(str::to_string).collect();
            s.sort();
            s.dedup();
            let c = named(&s);
            if let Some(cache) = cache {
                cache.borrow_mut().symbols.insert(name.to_string(), Rc::new(s));
            }
            c
        })
        .collect();
    let sccs = crate::elab::order::sccs(&calls);
    let mut component = vec![0; group.len()];
    for (c, scc) in sccs.iter().enumerate() {
        for &k in scc {
            component[k] = c;
        }
    }
    let mut recursive = vec![false; group.len()];
    // Applies no recursive function, through any number of calls.
    let mut clean = vec![false; group.len()];
    // Z3 makes it one case, which it expands wherever it is applied, and
    // applies only such functions: it expands its applications at once and
    // completely.
    let mut eager = vec![false; group.len()];
    // Dependencies first.
    for scc in &sccs {
        for &k in scc {
            recursive[k] = scc.len() > 1 || calls[k].contains(&k);
            clean[k] = !recursive[k] && calls[k].iter().all(|&j| clean[j]);
            eager[k] = clean[k] && calls[k].iter().all(|&j| eager[j]) && {
                let (name, _, body) = group[k];
                match cache.and_then(|c| c.borrow().one_case.get(name).copied()) {
                    Some(one) => one,
                    None => {
                        let one = super::parse_sx(body).pop().is_some_and(|x| !splits(&x, &index));
                        if let Some(c) = cache {
                            c.borrow_mut().one_case.insert(name.to_string(), one);
                        }
                        one
                    }
                }
            };
        }
    }
    let mut used = vec![false; group.len()];
    let bodies = group
        .iter()
        .enumerate()
        .map(|(k, (name, head, body))| {
            if !recursive[k] {
                return (head.to_string(), body.to_string());
            }
            if let Some(b) = cache.and_then(|c| c.borrow().bodies.get(*name).cloned()) {
                for n in &b.2 {
                    if let Some(&j) = index.get(n.as_str()) {
                        used[j] = true;
                    }
                }
                return (b.0, b.1);
            }
            let Some(mut x) = super::parse_sx(body).pop() else { return (head.to_string(), body.to_string()) };
            let mut names = BTreeSet::new();
            // Where its recursion ends (`define`), it is the body in there:
            // the value elsewhere is no case of it.
            let mut around = None;
            if let Sx::List(items) = &x {
                if let [Sx::Atom(ite), _, body, outside] = &items[..] {
                    let out = |a: &Sx| matches!(a, Sx::Atom(a) if a.ends_with("#outside|"));
                    if ite == "ite" && (out(outside) || matches!(outside, Sx::List(o) if o.first().is_some_and(out))) {
                        let body = body.clone();
                        around = Some(std::mem::replace(&mut x, body));
                    }
                }
            }
            // Only a definition Z3 would make one case.
            if calls[k].iter().any(|&j| clean[j]) && !splits(&x, &index) {
                x = cond_copies(&x, &index, &clean, &mut names);
            }
            if calls[k].iter().any(|&j| eager[j]) && !immediate(&x, &index) {
                let mut more = BTreeSet::new();
                let y = eager_copies(&x, &index, &eager, &mut more);
                if immediate(&y, &index) {
                    x = y;
                    names.extend(more);
                }
            }
            let own: HashSet<usize> = (0..group.len()).filter(|&j| component[j] == component[k]).collect();
            let mut extra = Vec::new();
            let (h, b) = match super::parse_sx(head).pop() {
                Some(Sx::List(h)) if h.len() == 3 => {
                    let mut lift = Lift { index: &index, own: &own, name: name.trim_matches('|'), head: &h, extra: &mut extra };
                    let x = lift.lambdas(&x, lam_sorts);
                    // What `D` says holds of each recursive call too.
                    let mut x = lift.tail(&x, &mut Vec::new());
                    if let Some(Sx::List(mut items)) = around {
                        items[2] = x;
                        x = Sx::List(items);
                    }
                    let mut heads = head.to_string();
                    let mut bodies = super::print_sx(&x);
                    for (hd, bd) in &extra {
                        heads += " ";
                        heads += &super::print_sx(hd);
                        bodies += " ";
                        bodies += &super::print_sx(bd);
                    }
                    (heads, bodies)
                }
                _ => (head.to_string(), body.to_string()),
            };
            // Unchanged, the text as it was.
            let b = if names.is_empty() && h == *head { body.to_string() } else { b };
            let names = names.into_iter().collect::<Vec<String>>();
            if let Some(c) = cache {
                c.borrow_mut().bodies.insert(name.to_string(), (h.clone(), b.clone(), names.clone()));
            }
            for n in &names {
                if let Some(&j) = index.get(n.as_str()) {
                    used[j] = true;
                }
            }
            (h, b)
        })
        .collect();
    // The copies the conditions apply, and those they apply.
    let mut need = vec![false; group.len()];
    let mut stack: Vec<usize> = (0..group.len()).filter(|&k| used[k]).collect();
    while let Some(k) = stack.pop() {
        if !need[k] {
            need[k] = true;
            stack.extend(calls[k].iter().copied());
        }
    }
    let mut copies = String::new();
    for &k in sccs.iter().flatten().filter(|&&k| need[k]) {
        let (name, head, body) = group[k];
        let text = match cache.and_then(|c| c.borrow().copies.get(name).cloned()) {
            Some(t) => t,
            None => {
                // `(name (params) sort)` → `(define-fun name#cond (params) sort body)`, its
                // applications of the group's functions made the copies'.
                let rename = |t: &str| {
                    let mut out = String::with_capacity(t.len());
                    for (i, part) in t.split('|').enumerate() {
                        if i > 0 {
                            out.push('|');
                        }
                        out.push_str(part);
                        if i % 2 == 1 && index.contains_key(part) {
                            out.push_str("#cond");
                        }
                    }
                    out
                };
                let t = format!("(define-fun {} {})\n", rename(&head[1..head.len() - 1]), rename(body));
                if let Some(c) = cache {
                    c.borrow_mut().copies.insert(name.to_string(), t.clone());
                }
                t
            }
        };
        copies += &text;
    }
    (copies, bodies)
}

/// Z3 splits a definition `x` into cases (as `compute_cases` in Z3's
/// `recfun_decl_plugin.cpp` does): looking from the top, through
/// applications, it finds an `ite` whose condition applies no function of the
/// group, and one of whose branches does. An `ite` whose condition applies
/// one is kept whole, and not looked into.
fn splits(x: &Sx, index: &HashMap<&str, usize>) -> bool {
    let Sx::List(items) = x else { return false };
    if is_binder(items) {
        return false;
    }
    if items.len() == 4 && matches!(&items[0], Sx::Atom(a) if a == "ite") {
        let mut applied = Vec::new();
        applies(&items[1], index, &mut applied);
        if !applied.is_empty() {
            return false;
        }
        let (mut t, mut e) = (Vec::new(), Vec::new());
        applies(&items[2], index, &mut t);
        applies(&items[3], index, &mut e);
        return !t.is_empty() || !e.is_empty();
    }
    items.iter().any(|y| splits(y, index))
}

/// Bodies rewritten by `definitions`, and the copies of functions it made:
/// the same in each query of a module.
#[derive(Default)]
pub struct Rewritten {
    /// A function's head and body, rewritten, each followed by those of the
    /// definitions lifted from it, and the functions whose copies it
    /// applies, by its name.
    bodies: HashMap<String, (String, String, Vec<String>)>,
    /// A function's copy, by its name.
    copies: HashMap<String, String>,
    /// Whether Z3 makes a function that doesn't recurse one case, by its
    /// name (`eager`).
    one_case: HashMap<String, bool>,
    /// The symbols a body names, by its function's name.
    symbols: HashMap<String, Rc<Vec<String>>>,
}

/// The `|quoted|` symbols of SMT-LIB text: every definition's name is one.
fn symbols(text: &str) -> impl Iterator<Item = &str> {
    text.split('|').skip(1).step_by(2)
}

/// `x` with each condition of its `ite`s that applies functions of the
/// group (outside `lambda`s and quantifiers, which Z3 doesn't look into), all
/// `clean`, applying their copies instead. `names` gathers those functions.
fn cond_copies(x: &Sx, index: &HashMap<&str, usize>, clean: &[bool], names: &mut BTreeSet<String>) -> Sx {
    match x {
        Sx::List(items) if is_binder(items) => x.clone(),
        Sx::List(items) if items.len() == 4 && matches!(&items[0], Sx::Atom(a) if a == "ite") => {
            let mut applied = Vec::new();
            applies(&items[1], index, &mut applied);
            let cond = if !applied.is_empty() && applied.iter().all(|&k| clean[k]) {
                renamed(&items[1], index, names)
            } else {
                items[1].clone()
            };
            Sx::List(vec![
                items[0].clone(),
                cond,
                cond_copies(&items[2], index, clean, names),
                cond_copies(&items[3], index, clean, names),
            ])
        }
        Sx::List(items) => Sx::List(items.iter().map(|y| cond_copies(y, index, clean, names)).collect()),
        Sx::Atom(_) => x.clone(),
    }
}

/// Does Z3 make some case of the definition `x` immediate: one whose body,
/// with the `ite`s it splits on decided (`splits`), applies no function of
/// the group? It asserts such a case's body as soon as its conditions hold,
/// and holds back each other case until an unsat core names it.
fn immediate(x: &Sx, index: &HashMap<&str, usize>) -> bool {
    match x {
        Sx::Atom(a) => !index.contains_key(a.trim_matches('|')),
        Sx::List(items) if is_binder(items) => !names_any(x, index),
        Sx::List(items) if items.len() == 4 && matches!(&items[0], Sx::Atom(a) if a == "ite") => {
            if names_any(&items[1], index) || !(names_any(&items[2], index) || names_any(&items[3], index)) {
                !names_any(x, index)
            } else {
                immediate(&items[2], index) || immediate(&items[3], index)
            }
        }
        Sx::List(items) => items.iter().all(|y| immediate(y, index)),
    }
}

/// Does `x` name a function of the group, binders' insides too?
fn names_any(x: &Sx, index: &HashMap<&str, usize>) -> bool {
    match x {
        Sx::Atom(a) => index.contains_key(a.trim_matches('|')),
        Sx::List(items) => items.iter().any(|y| names_any(y, index)),
    }
}

/// `x` with each application of an `eager` function of the group, outside
/// `lambda`s and quantifiers, applying its copy instead. `names` gathers
/// those functions.
fn eager_copies(x: &Sx, index: &HashMap<&str, usize>, eager: &[bool], names: &mut BTreeSet<String>) -> Sx {
    match x {
        Sx::Atom(a) => match index.get(a.trim_matches('|')) {
            Some(&k) if eager[k] => renamed(x, index, names),
            _ => x.clone(),
        },
        Sx::List(items) if is_binder(items) => x.clone(),
        Sx::List(items) => Sx::List(items.iter().map(|y| eager_copies(y, index, eager, names)).collect()),
    }
}

/// The binder `text` opens (`lam` or `all` followed by `mark`) named by
/// height: one more than the greatest of the binders inside it that one of
/// its own variables occurs under, and 0 if there are none. Its name depends
/// only on where its variables are, so a term is spelled the same wherever it
/// occurs in a query, whatever it is inside (#412), and whatever terms Z3
/// puts for the variables of a definition or an axiom it is in (#713): Z3
/// tells lambdas apart by their binders' names, and a term put for a variable
/// never mentions the binder's own. None is captured: a variable's binder is
/// higher than every binder it occurs under. The binders of the lambdas and
/// `forall`s around it are still marks.
fn name_binders(text: &str, mark: &str) -> String {
    let own = [format!("|lam{mark}."), format!("|all{mark}.")];
    // The height of the binder a binding list's first variable names.
    let height_of = |sym: &str| -> Option<usize> {
        let rest = sym.strip_prefix("|lam").or_else(|| sym.strip_prefix("|all"))?;
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        (digits > 0 && rest[digits..].starts_with('.')).then(|| rest[..digits].parse().ok())?
    };
    let b = text.as_bytes();
    // One entry per open parenthesis: the height of the binder it opens.
    let mut open: Vec<Option<usize>> = Vec::new();
    // The parenthesis that opens a binder whose variables aren't read yet.
    let mut pending: Option<usize> = None;
    let mut after_open = false;
    let mut height = 0;
    let mut i = 0;
    while i < b.len() {
        let start = i;
        match b[i] {
            b'(' => {
                open.push(None);
                after_open = true;
                i += 1;
                continue;
            }
            b')' => {
                open.pop();
                i += 1;
            }
            c if c.is_ascii_whitespace() => {
                i += 1;
                continue;
            }
            b'|' => {
                i += 1 + b[i + 1..].iter().position(|&c| c == b'|').map_or(b.len() - i - 1, |k| k + 1);
                let sym = &text[start..i];
                if let Some(p) = pending.take() {
                    open[p] = height_of(sym);
                } else if own.iter().any(|o| sym.starts_with(o.as_str())) {
                    if let Some(h) = open.iter().flatten().max() {
                        height = height.max(h + 1);
                    }
                }
            }
            b'"' => {
                // A string literal (`""` inside is two of these).
                i += 1 + b[i + 1..].iter().position(|&c| c == b'"').map_or(b.len() - i - 1, |k| k + 1);
            }
            _ => {
                while i < b.len() && !b[i].is_ascii_whitespace() && !matches!(b[i], b'(' | b')' | b'|' | b'"') {
                    i += 1;
                }
                if after_open && matches!(&text[start..i], "lambda" | "forall" | "exists") {
                    pending = Some(open.len() - 1);
                }
            }
        }
        after_open = false;
    }
    text.replace(&own[0], &format!("|lam{height}.")).replace(&own[1], &format!("|all{height}."))
}

/// A `lambda`, `forall` or `exists`.
fn is_binder(items: &[Sx]) -> bool {
    matches!(items.first(), Some(Sx::Atom(a)) if a == "lambda" || a == "forall" || a == "exists")
}

/// The functions of the group `x` applies, outside `lambda`s and quantifiers.
fn applies(x: &Sx, index: &HashMap<&str, usize>, out: &mut Vec<usize>) {
    match x {
        Sx::Atom(a) => out.extend(index.get(a.trim_matches('|'))),
        Sx::List(items) if is_binder(items) => {}
        Sx::List(items) => items.iter().for_each(|y| applies(y, index, out)),
    }
}

/// `x` applying the copies of the group's functions, outside `lambda`s and
/// quantifiers.
fn renamed(x: &Sx, index: &HashMap<&str, usize>, names: &mut BTreeSet<String>) -> Sx {
    match x {
        Sx::Atom(a) if index.contains_key(a.trim_matches('|')) => {
            let n = a.trim_matches('|');
            names.insert(n.to_string());
            Sx::Atom(format!("|{n}#cond|"))
        }
        Sx::Atom(_) => x.clone(),
        Sx::List(items) if is_binder(items) => x.clone(),
        Sx::List(items) => Sx::List(items.iter().map(|y| renamed(y, index, names)).collect()),
    }
}

/// Lifting a recursive definition's conditions that Z3 can't split
/// (`definitions`): the group's names, the definition's component's, the
/// definition's name and head, and the lifted definitions made so far (head,
/// body).
struct Lift<'a> {
    index: &'a HashMap<&'a str, usize>,
    own: &'a HashSet<usize>,
    name: &'a str,
    head: &'a [Sx],
    extra: &'a mut Vec<(Sx, Sx)>,
}

impl Lift<'_> {
    fn params(&self) -> Vec<&Sx> {
        match &self.head[1] {
            Sx::List(ps) => ps.iter().filter_map(|p| if let Sx::List(p) = p { p.first() } else { None }).collect(),
            Sx::Atom(_) => Vec::new(),
        }
    }

    /// Would Z3 unfold, by propagation alone, a recursive call under `x` (an
    /// `ite` whose condition it can't split) whenever it unfolds this case,
    /// whose split conditions are `path`? It does where the case's guard holds
    /// of the call's arguments as soon as of the parameters: the definition
    /// has no split, or the call is to the definition itself and each of
    /// `path` names only parameters the call passes unchanged.
    fn stuck(&self, x: &[Sx], path: &[Sx]) -> bool {
        if !(x.len() == 4 && matches!(&x[0], Sx::Atom(a) if a == "ite")) {
            return false;
        }
        let mut c = Vec::new();
        applies(&x[1], self.index, &mut c);
        if c.is_empty() {
            return false;
        }
        if path.is_empty() {
            let mut b = Vec::new();
            applies(&x[2], self.index, &mut b);
            applies(&x[3], self.index, &mut b);
            return b.iter().any(|k| self.own.contains(k));
        }
        let params = self.params();
        let mut calls = Vec::new();
        self.calls(&x[2], &mut calls);
        self.calls(&x[3], &mut calls);
        calls.iter().any(|args| {
            args.len() == params.len() && path.iter().all(|c| params.iter().zip(args.iter()).all(|(p, a)| a == *p || !mentions(c, p)))
        })
    }

    /// The arguments of each application of the definition itself in `x`,
    /// outside binders.
    fn calls<'x>(&self, x: &'x Sx, out: &mut Vec<&'x [Sx]>) {
        let Sx::List(items) = x else { return };
        if is_binder(items) {
            return;
        }
        if matches!(items.first(), Some(Sx::Atom(a)) if a.trim_matches('|') == self.name) {
            out.push(&items[1..]);
        }
        for y in items {
            self.calls(y, out);
        }
    }

    /// A new definition: the parameters and result sort of this one, then
    /// `conds.len()` `Bool`s; its application to the parameters and `conds`.
    fn define(&mut self, body: Sx, conds: Vec<Sx>) -> Sx {
        let sort = self.head[2].clone();
        self.define_of("if", body, conds, sort)
    }

    /// `define`, of result sort `sort`, named with `tag`.
    fn define_of(&mut self, tag: &str, body: Sx, conds: Vec<Sx>, sort: Sx) -> Sx {
        let n = self.extra.len() + 1;
        let name = Sx::Atom(format!("|{}#{tag}{n}|", self.name));
        let mut args = vec![name.clone()];
        args.extend(self.params().into_iter().cloned());
        let Sx::List(mut all) = self.head[1].clone() else { unreachable!("a head's parameters are a list") };
        for (k, c) in conds.into_iter().enumerate() {
            all.push(Sx::List(vec![Sx::Atom(format!("|if#{k}|")), Sx::Atom("Bool".into())]));
            args.push(c);
        }
        self.extra.push((Sx::List(vec![name, Sx::List(all), sort]), body));
        Sx::List(args)
    }

    /// `x` with each `lambda` outside binders that applies a function of
    /// the definition's own component (the definition recurses through the
    /// function value it builds, `level`'s `\t -> value (level (n - 1)) t`)
    /// made a definition of the parameters, its body the lambda. Z3 looks
    /// for calls of the group's functions outside binders only, both where
    /// it splits a definition into cases and where it decides whether a case
    /// recurses (`compute_cases` in Z3's `recfun_decl_plugin.cpp`). It would
    /// see no call in the arm holding the lambda, nor a split above it, so it
    /// would unfold the definition wherever it is applied, and again wherever
    /// the lambda is applied, without end. An application of the new
    /// definition is a call it sees: it splits on the conditions above it,
    /// and unfolds the arm only once the search decides them. The free
    /// variables of a lambda outside binders are the parameters: a reflected
    /// body has no `let`. Its sort is `lam_sorts`'s, the lambda as written.
    fn lambdas(&mut self, x: &Sx, lam_sorts: &HashMap<String, String>) -> Sx {
        let Sx::List(items) = x else { return x.clone() };
        if is_binder(items) {
            let own = |a: &str| self.index.get(a.trim_matches('|')).is_some_and(|k| self.own.contains(k));
            let recurses = matches!(items.first(), Some(Sx::Atom(a)) if a == "lambda") && atoms(x).any(own);
            let sort = if recurses { lam_sorts.get(&super::print_sx(x)).and_then(|s| super::parse_sx(s).pop()) } else { None };
            return match sort {
                Some(sort) => self.define_of("fn", x.clone(), Vec::new(), sort),
                None => x.clone(),
            };
        }
        Sx::List(items.iter().map(|y| self.lambdas(y, lam_sorts)).collect())
    }

    /// `x`, of the definition's result sort, under the split conditions
    /// `path`: an `ite` whose recursive calls Z3 would unfold by propagation
    /// (`stuck`) becomes a definition of its own, split on its condition, and
    /// anything else holding such `ite`s (an application, whose sort may
    /// differ) a definition with a parameter for each of their conditions.
    fn tail(&mut self, x: &Sx, path: &mut Vec<Sx>) -> Sx {
        let Sx::List(items) = x else { return x.clone() };
        if is_binder(items) || matches!(items.first(), Some(Sx::Atom(a)) if a == "let") {
            return x.clone();
        }
        if items.len() == 4 && matches!(&items[0], Sx::Atom(a) if a == "ite") {
            let mut c = Vec::new();
            applies(&items[1], self.index, &mut c);
            let split = c.is_empty();
            let stuck = self.stuck(items, path);
            if split {
                path.push(items[1].clone());
            }
            let (t, e) = (self.tail(&items[2], path), self.tail(&items[3], path));
            if split {
                path.pop();
            }
            if stuck {
                let body = Sx::List(vec![items[0].clone(), Sx::Atom("|if#0|".into()), t, e]);
                return self.define(body, vec![items[1].clone()]);
            }
            return Sx::List(vec![items[0].clone(), items[1].clone(), t, e]);
        }
        let mut conds = Vec::new();
        let body = self.inner(x, path, &mut conds);
        if conds.is_empty() {
            return x.clone();
        }
        self.define(body, conds)
    }

    /// `x` with the condition of each `ite` `stuck` under `path`, outside
    /// binders and conditions, replaced by a parameter, gathered in `conds`.
    fn inner(&mut self, x: &Sx, path: &mut Vec<Sx>, conds: &mut Vec<Sx>) -> Sx {
        let Sx::List(items) = x else { return x.clone() };
        if is_binder(items) || matches!(items.first(), Some(Sx::Atom(a)) if a == "let") {
            return x.clone();
        }
        if items.len() == 4 && matches!(&items[0], Sx::Atom(a) if a == "ite") {
            let mut c = Vec::new();
            applies(&items[1], self.index, &mut c);
            let split = c.is_empty();
            let cond = if self.stuck(items, path) {
                conds.push(items[1].clone());
                Sx::Atom(format!("|if#{}|", conds.len() - 1))
            } else {
                items[1].clone()
            };
            if split {
                path.push(items[1].clone());
            }
            let (t, e) = (self.inner(&items[2], path, conds), self.inner(&items[3], path, conds));
            if split {
                path.pop();
            }
            return Sx::List(vec![items[0].clone(), cond, t, e]);
        }
        Sx::List(items.iter().map(|y| self.inner(y, path, conds)).collect())
    }
}

/// The atoms of `x`, binders' insides too.
fn atoms(x: &Sx) -> Box<dyn Iterator<Item = &str> + '_> {
    match x {
        Sx::Atom(a) => Box::new(std::iter::once(a.as_str())),
        Sx::List(items) => Box::new(items.iter().flat_map(atoms)),
    }
}

/// Does `x` mention the atom `a`?
fn mentions(x: &Sx, a: &Sx) -> bool {
    match x {
        Sx::Atom(_) => x == a,
        Sx::List(items) => items.iter().any(|y| mentions(y, a)),
    }
}

/// Each datatype constructor by its SMT name (without the quotes): which
/// constructor, and its fields the solver has, as (index among its
/// fields, sort at its datatype's parameters `T0`, `T1`, …).
pub type ConSorts = BTreeMap<String, (ConId, Vec<(usize, Sort)>)>;

/// How a counterexample to a query is shown. Every constructor its
/// datatypes have is in it, so a query kept for a later step goes without:
/// where there is a model to show, the query is made again.
pub struct Shown {
    /// (SMT name, display name, sort) of the locals; a local's display name
    /// is marked (`core::show_marked`).
    pub vars: Vec<(String, crate::core::Text, Sort)>,
    /// The SMT names of `String` locals (shown as text, not bytes).
    pub strings: Vec<String>,
    /// Shown variables that are arrays of anything but `U8` (#624).
    pub arrays: Vec<String>,
    pub cons: ConSorts,
    /// The values of computed fields read back (`Builder::open`).
    pub opened: Opened,
    /// Whether there can be any.
    pub opens: bool,
}

/// A counterexample's computed fields (`HELD`) read back, each at the type
/// it has there.
#[derive(Default)]
pub struct Opened {
    /// Each field's name in `values`: the variable that is its value, with
    /// its sort.
    pub fields: BTreeMap<String, (String, Sort)>,
    /// The value of each variable holding such a field, a shown one or a
    /// field's own, written with those names and those in `parts`.
    pub values: Vec<(String, String)>,
    /// The other parts of those values.
    parts: Vec<String>,
    /// Each field that is a function or a bag, or holds one: what makes two
    /// of a sort one value.
    wholes: Vec<(String, (String, Sort))>,
    /// How many fields the model opened had no value for yet.
    pub new: usize,
    /// What makes a model one of the same shape: the constructors and
    /// lengths around the fields, and the values their types are computed
    /// from. Said of the shown variables alone.
    pub shape: Vec<String>,
}

/// A model whose computed fields are to be read back (`Builder::opening`).
struct Opening {
    values: HashMap<String, super::Sx>,
    /// Whether what is read hold no such field in turn, wherever its type
    /// has a value without.
    plain: bool,
}

/// Where in a model `Builder::open_in` is: the names of what it makes begin
/// with `at`, and `n` were made. Where `fixed`, a type is computed from the
/// value, so it is the model's. `path` is the part of a shown variable it
/// is, where a term says that.
struct Place<'a> {
    at: &'a str,
    n: usize,
    fixed: bool,
    path: Option<String>,
}

/// The lines of a module's open queries (`Text`), each distinct line kept
/// once and numbered in the order first kept. The queries of a module
/// repeat most of their lines (the definitions and axioms they reach), and
/// each has several variants: in `smt/model.ck`, the open queries' texts in
/// full were ten times their distinct lines.
#[derive(Default)]
pub struct Lines(RefCell<LineTable>);

/// Each line's number, and the lines by number.
#[derive(Default)]
struct LineTable {
    numbers: HashMap<Rc<str>, u32>,
    lines: Vec<Rc<str>>,
}

/// One of a query's texts: whole as it is made, and as the numbers of its
/// lines in a table of `Lines` while it waits for a later step
/// (`Query::keep_lines`), each run of consecutive numbers as its first and
/// its length: a text's new lines are numbered in its order, and the texts
/// of a module's queries repeat long stretches of each other's lines in
/// order, so a text is mostly a few runs. Joined again, it is the same
/// text, byte for byte.
pub enum Text {
    Whole(String),
    Lines(Rc<Lines>, Box<[(u32, u32)]>),
}

impl Text {
    /// The text itself.
    pub fn get(&self) -> std::borrow::Cow<'_, str> {
        match self {
            Text::Whole(t) => std::borrow::Cow::Borrowed(t),
            Text::Lines(table, runs) => {
                let table = table.0.borrow();
                let lines = runs.iter().flat_map(|&(first, len)| &table.lines[first as usize..(first + len) as usize]);
                let mut out = String::with_capacity(lines.clone().map(|l| l.len()).sum());
                lines.for_each(|l| out += l);
                std::borrow::Cow::Owned(out)
            }
        }
    }

    /// The text, owned.
    pub fn into_string(self) -> String {
        match self {
            Text::Whole(t) => t,
            t => t.get().into_owned(),
        }
    }

    /// The same text as the numbers of its lines in `table`.
    fn kept(&mut self, table: &Rc<Lines>) {
        let Text::Whole(t) = self else { return };
        let mut tb = table.0.borrow_mut();
        let mut runs: Vec<(u32, u32)> = Vec::new();
        for l in t.split_inclusive('\n') {
            let n = match tb.numbers.get(l) {
                Some(&n) => n,
                None => {
                    let n = tb.lines.len() as u32;
                    let l: Rc<str> = l.into();
                    tb.numbers.insert(l.clone(), n);
                    tb.lines.push(l);
                    n
                }
            };
            match runs.last_mut() {
                Some((first, len)) if *first + *len == n => *len += 1,
                _ => runs.push((n, 1)),
            }
        }
        drop(tb);
        *self = Text::Lines(table.clone(), runs.into());
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Text) -> bool {
        match (self, other) {
            // In one table, two texts are the same exactly when their
            // lines' numbers are, and so their runs (each as long as it
            // goes).
            (Text::Lines(a, x), Text::Lines(b, y)) if Rc::ptr_eq(a, b) => x == y,
            _ => self.get() == other.get(),
        }
    }
}

pub struct Query {
    pub text: Text,
    /// The full query without tables' elements (#638), when it has some.
    pub no_tables: Option<Text>,
    /// Without tables' elements, without the postconditions of calls in
    /// reflected bodies (`without_bodies`) and without some of what
    /// sizes are (`without_numbers`), when it has tables or such
    /// sizes: the query asked first. Weaker, so `unsat` proves the goal,
    /// and most goals need none of them; a model of it may break them, so `sat` is no
    /// counterexample.
    pub lean: Option<Text>,
    /// The same query without the quantified `Nat` axioms: Z3 is complete on
    /// it, so it can find a counterexample where the full query is `unknown`.
    pub without_axioms: Option<Text>,
    /// The query's lemmas (`lemmas`), each a line of its texts: facts that
    /// follow from the definitions it gives, or from those the query for a
    /// model gives in place of declarations (`model_defs`, each a line and
    /// its replacement), so a model of that query is a model of this one
    /// (`without_lemmas`).
    pub lemmas: Vec<String>,
    pub model_defs: Vec<(String, String)>,
    /// The same query without the postconditions of calls in reflected
    /// bodies (`body_axioms`), when it has some: weaker, so `unsat` still
    /// proves the goal, and most goals need none of them. A model of it may
    /// break them, so `sat` is no counterexample.
    pub without_bodies: Option<Text>,
    /// The same query with every reflected definition uninterpreted: what
    /// the conditions and types say, without what the bodies do. Whether a
    /// declaration's conditions can hold, and whether a branch is reached.
    pub facts_only: Option<Text>,
    /// `facts_only` without the quantified axioms and the memberships of
    /// functions, as `focused` and `premised`: weaker, so `unsat` still
    /// proves the goal, and often far faster when the facts in scope
    /// (`have`) already suffice. The first of the weaker queries. With
    /// those axioms in, Z3 can't build a model of it where the goal needs
    /// a definition's body, and searches until its limit; without them it
    /// mostly answers either way.
    pub facts_lean: Option<Text>,
    /// Only the definitions the goal mentions reflected, without the
    /// quantified axioms: weaker again, and Z3 doesn't unfold functions
    /// whose results the facts in scope already give (M12).
    pub focused: Option<Text>,
    /// Only the definitions the facts in scope mention reflected, without
    /// the quantified axioms: the premises unfolded, the goal's functions
    /// not. Z3 unfolds a recursive function without end when the negated
    /// goal rules out its base case's result: each unfolding is forced by
    /// propagation alone, which Z3's limit on unfolding depth doesn't bound,
    /// so it never gets to the case split a premise's body needs.
    pub premised: Option<Text>,
    /// Why facts in scope could not be given to the solver.
    pub dropped: Vec<Outside>,
    /// The obligation's facts left out for a type error (§7.3), by index.
    pub ill_typed: Vec<usize>,
    /// Some facts in scope are `forall`s, not given to the solver (#632):
    /// a model may break them.
    pub foralls: bool,
    /// Some array's elements are refined at every index, not given to the
    /// solver (`with_elements`): a model's elements may not be values of
    /// their type.
    pub elements: bool,
    /// The arrays, as terms, whose elements' facts are given quantified
    /// (`with_elements`): locals, and what calls and parts of values are.
    pub element_arrays: BTreeSet<String>,
    /// Where every text's datatypes end, and the instances of parametric
    /// datatypes and tuples it may use: each instance's number, sort and
    /// symbols (`with_inst_sorts`).
    sorts_end: usize,
    inst_syms: Vec<(usize, String, Vec<String>)>,
}

impl Query {
    /// The text asked first: without tables' elements, the postconditions of
    /// calls in reflected bodies, and some of what sizes are
    /// (the full text where it has none of them). `unsat` proves the goal; where it leaves something out
    /// (`leaves_out`), `sat` is no counterexample.
    pub fn lean_text(&self) -> &Text {
        self.lean.as_ref().or(self.without_bodies.as_ref()).unwrap_or(&self.text)
    }

    /// Whether `lean_text` leaves out facts the full query has.
    pub fn leaves_out(&self) -> bool {
        self.lean.is_some() || self.without_bodies.is_some()
    }

    /// Text `t` of this query for a model, where it has lemmas: without
    /// them, and with the functions they describe defined. Its answer is
    /// the same, `sat` too, since every model of the definitions is a model
    /// of the lemmas. Z3 often finds a model only this way: to check a
    /// candidate against a quantified fact about a function it has no
    /// definition of, it enumerates the function's arguments, and against
    /// one about a function it has the definition of, it would need
    /// induction, which it doesn't do.
    pub fn without_lemmas(&self, t: &str) -> Option<String> {
        if self.lemmas.is_empty() && self.model_defs.is_empty() {
            return None;
        }
        let mut changed = false;
        let mut out = String::with_capacity(t.len());
        let sums = self.sums(t)?;
        for (k, l) in t.split_inclusive('\n').enumerate() {
            if self.lemmas.iter().any(|m| m == l) {
                changed = true;
            } else if let Some(new) = sums.get(&k) {
                changed = true;
                out += new;
            } else if let Some((_, d)) = self.model_defs.iter().find(|(m, _)| m == l) {
                changed = true;
                out += d;
            } else {
                out += l;
            }
        }
        changed.then_some(with_inst_sorts(&out, self.sorts_end, &self.inst_syms))
    }

    /// The definitions, for a model, of what sequences' elements hold
    /// (`Builder::size_seq`): the lines of `t` they change, by number, each
    /// with what takes its place. They are defined together, as one may use
    /// another, and where they use a datatype's size functions, with those.
    /// `None` if they can't be: `t` leaves those functions' definitions out.
    fn sums(&self, t: &str) -> Option<BTreeMap<usize, String>> {
        let mut out = BTreeMap::new();
        let defs: Vec<(&str, &str, &str)> = self
            .model_defs
            .iter()
            .filter(|(l, _)| l.starts_with(&format!("(declare-fun |#{SUM}")))
            .filter_map(|(l, d)| {
                let d = d.trim_end().strip_prefix("(define-fun-rec ")?.strip_suffix(')')?;
                let at = d.find(SUM_BODY)?;
                Some((l.as_str(), &d[..at], &d[at + 1..]))
            })
            .collect();
        let lines: Vec<&str> = t.split_inclusive('\n').collect();
        let find = |p: &dyn Fn(&str) -> bool| lines.iter().position(|l| p(l));
        let here: Vec<(usize, &str, &str)> = defs.iter().filter_map(|(l, h, b)| Some((find(&|x| x == *l)?, *h, *b))).collect();
        let Some(last) = here.iter().map(|d| d.0).max() else { return Some(out) };
        // Where the datatypes' size functions they use are defined.
        let mut with = None;
        for f in here.iter().flat_map(|d| symbols(d.2)).filter(|n| SIZE_FNS.iter().any(|p| n.strip_prefix('#').is_some_and(|n| n.starts_with(p)))) {
            if let Some(k) = find(&|l| l.starts_with("(define-funs-rec (") && l.contains(&format!("(|{f}| ((p0 "))) {
                if with.is_some_and(|w| w != k) {
                    return None;
                }
                with = Some(k);
            } else if find(&|l| l.starts_with(&format!("(declare-fun |{f}| "))).is_none_or(|k| k > last) {
                return None;
            }
        }
        for (k, _, _) in &here {
            out.insert(*k, String::new());
        }
        let heads = here.iter().map(|d| format!("({})", d.1)).collect::<Vec<_>>().join(" ");
        let bodies = here.iter().map(|d| d.2).collect::<Vec<_>>().join(" ");
        match with {
            Some(k) => {
                let rest = lines[k].strip_prefix("(define-funs-rec (")?.trim_end().strip_suffix("))")?;
                out.insert(k, format!("(define-funs-rec ({heads} {rest} {bodies}))\n"));
            }
            None => {
                out.insert(last, format!("(define-funs-rec ({heads}) ({bodies}))\n"));
            }
        }
        Some(out)
    }

    /// Let go of the texts once the query's answer is final: nothing asks
    /// Z3 about it again, and a diagnostic needs only the rest.
    pub fn forget_texts(&mut self) {
        self.text = Text::Whole(String::new());
        self.no_tables = None;
        self.lean = None;
        self.without_axioms = None;
        self.without_bodies = None;
        self.facts_only = None;
        self.facts_lean = None;
        self.focused = None;
        self.premised = None;
    }

    /// Keep the texts as the numbers of their lines in `table` (`Text`),
    /// while the query waits for a later step: the queries waiting share
    /// most of their lines.
    pub fn keep_lines(&mut self, table: &Rc<Lines>) {
        self.text.kept(table);
        for t in [&mut self.no_tables, &mut self.lean, &mut self.without_axioms, &mut self.without_bodies, &mut self.facts_only, &mut self.facts_lean, &mut self.focused, &mut self.premised].into_iter().flatten() {
            t.kept(table);
        }
    }
}

/// The type a membership predicate is of (`dom_pred`): a datatype at its
/// arguments' sorts, or an array of an element type and sort.
#[derive(Clone, Copy)]
enum DomOf<'t> {
    Data(TyId, &'t [Sort]),
    Array(&'t Sort),
    Bag(&'t Sort),
}

/// The widest type of a sort (`Builder::widest`).
enum Widest {
    /// Every value of the sort is a value of each.
    Every,
    /// A type, over the sorts of its arguments.
    Type(Tm, Vec<Ent>),
    Unknown,
}

/// A datatype's size function (§5.3): its head and body in a
/// `define-funs-rec`, and its declaration where definitions are left out.
type SizeDef = (String, String, String);

/// A known dictionary's key over slots (`SLOT`) and the values in them.
type Slots = (String, Vec<(String, Sort)>);

/// What defining an instance added to a builder, so another builder for the
/// same module can reuse the translation (M12: the definitions are the same
/// for every obligation; translating them was most of a cached check).
#[derive(Clone, Default)]
struct Delta {
    datatypes: Vec<(TyId, usize)>,
    sorts: Vec<(String, usize)>,
    funs: Vec<(String, String)>,
    /// Size functions' definitions (`size_fun`), as `size_defs` has them.
    size_defs: Vec<(String, SizeDef)>,
    insts: Vec<Inst>,
    known: Vec<(String, Tm)>,
    dict_args: Vec<(String, Vec<Ent>)>,
    slots: Vec<(String, Slots)>,
    axioms: Vec<(String, String)>,
    lemmas: Vec<String>,
    model_defs: Vec<(String, String)>,
    body_axioms: Vec<(String, String)>,
    reached_defs: Vec<(String, (String, Vec<String>))>,
    asserts: Vec<String>,
    consts: Vec<String>,
    /// The datatype instances it uses or reaches (see `inst_sorts` of the
    /// translator): each query that uses the translation may need them
    /// written (see `query`).
    inst_sorts: Vec<Sort>,
    /// Membership predicates' definitions (`dom_pred`).
    doms: Vec<(String, Member)>,
    dom_guards: Vec<String>,
    lam_sorts: Vec<(String, String)>,
    /// What it refers to grown (`Builder::grown`).
    grown: Grown,
}

/// What a query's translation reached grown (`grow`): declared, and
/// defined only if the obligation has values of its sort, once the whole
/// obligation is translated (`define_grown`).
#[derive(Clone, Default)]
struct Grown {
    /// Membership predicates (`dom_pred`), by name.
    doms: BTreeMap<String, GrownType>,
    /// Restrictions of datatypes holding functions (`restrict_data`), by
    /// name.
    restricts: BTreeMap<String, GrownType>,
    /// Sizes (`size_fun`).
    sizes: BTreeMap<Sort, Way>,
}

/// A type, over the values it mentions (`Skeleton`), its sort, and the way
/// to it.
#[derive(Clone)]
struct GrownType {
    ty: Skeleton,
    sort: Sort,
    way: Way,
}

impl Grown {
    fn extend(&mut self, other: Grown) {
        self.doms.extend(other.doms);
        self.restricts.extend(other.restricts);
        self.sizes.extend(other.sizes);
    }
}

/// A type with the values it mentions as variables: `Count v0` for `Count
/// (n + 1)`, with `n + 1`. What is said of a type's values is said once for
/// every value it may mention, so `Count 0`'s holding a `Count 1`, and so
/// on, are one family.
#[derive(Clone)]
struct Skeleton {
    env: Vec<Ent>,
    ty: Tm,
    /// The variables, with their sorts, and the values they stand for.
    vars: Vec<(String, Sort)>,
    values: Vec<String>,
}

impl Skeleton {
    /// ` v…`, after a value in an application over the variables.
    fn tail(&self) -> String {
        self.vars.iter().map(|(v, _)| format!(" {v}")).collect()
    }

    /// The same at the values.
    fn at(&self) -> String {
        self.values.iter().map(|v| format!(" {v}")).collect()
    }

    /// The variables' sorts, after another in a declaration.
    fn sorts(&self, e: &Elab) -> String {
        self.vars.iter().map(|(_, s)| format!(" {}", s.render(e))).collect()
    }

    /// The variables bound, after others in a quantifier.
    fn binds(&self, e: &Elab) -> String {
        self.vars.iter().map(|(v, s)| format!(" ({v} {})", s.render(e))).collect()
    }

    /// The pattern `(p x v…)`, which binds the variables, and `at`, which
    /// is enough where there are none.
    fn pattern(&self, p: &str, x: &str, at: &str) -> String {
        if self.vars.is_empty() { at.to_string() } else { format!("({p} {x}{}) {at}", self.tail()) }
    }
}

/// The first of the terms `s` starts with.
fn first_term(s: &str) -> &str {
    let (mut depth, mut quote) = (0, None);
    for (i, c) in s.char_indices() {
        match (quote, c) {
            (Some(q), _) if c == q => quote = None,
            (Some(_), _) => {}
            (None, '|' | '"') => quote = Some(c),
            (None, '(') => depth += 1,
            (None, ')') => depth -= 1,
            (None, ' ') if depth == 0 => return &s[..i],
            _ => {}
        }
    }
    s
}

/// Where the variables of a type over its values start (`over_values`).
const OVER: usize = 1 << 40;

/// How the variables of a `Skeleton` are written.
const VALUE: &str = "|dom.v";

/// Translated definitions, shared by the builders of one module.
#[derive(Default)]
pub struct Defs(RefCell<BTreeMap<Inst, (Tx<Defn>, Delta)>>, RefCell<Rewritten>, RefCell<Names>);

/// What the queries of a module would each compute the same way.
#[derive(Default)]
pub struct Names {
    /// Each instance's SMT name.
    names: HashMap<Inst, String>,
    /// Each instance's declaration, uninterpreted.
    uninterp: HashMap<Inst, Option<String>>,
}

/// A table's translation: what it adds to a builder, its elements' facts,
/// and, for an array of literals, how a query indexes it without the
/// sequence (`Indexed`).
type Table = (Delta, Vec<String>, Option<Indexed>);

/// An array of literals, as a query that uses it only through its length
/// and its elements is given it: the length a numeral, the elements a
/// function of the index. Z3 builds a model of a sequence of fixed length
/// element by element, so a model of a query that has a table of 3,000 as
/// a sequence takes 3,000 steps, even where the query asks about none of
/// its elements; one of a function takes none.
#[derive(Clone)]
struct Indexed {
    /// The table's name.
    name: String,
    /// Its declaration as a sequence.
    decl: String,
    /// Its length.
    len: usize,
    /// The function of the index that gives its elements, and its declaration.
    at: String,
    at_decl: String,
}

impl Indexed {
    /// Text `t` with the table indexed: its length the numeral, its
    /// elements `at`, its declaration `at`'s. `None` where `t` has it as a
    /// sequence otherwise (an argument, a value compared, a slice).
    fn rewrite(&self, t: &str) -> Option<String> {
        let (name, n) = (&self.name, self.len);
        let r = t
            .replace(&self.decl, &self.at_decl)
            .replace(&format!("(= (seq.len {name}) {n})"), "true")
            .replace(&format!("(seq.len {name})"), &n.to_string())
            .replace(&format!("(seq.nth {name} "), &format!("({} ", self.at));
        (!r.contains(name.as_str())).then_some(r)
    }
}

thread_local! {
    /// Tables' translations (#638), for the elaborator they were made with:
    /// the same in every query of every module it checks.
    static TABLES: std::cell::RefCell<(u64, BTreeMap<String, Table>)> = const { std::cell::RefCell::new((0, BTreeMap::new())) };
}

thread_local! {
    /// Whether each definition can recurse (`can_recurse`), for the
    /// elaborator it was found with.
    static RECURSES: std::cell::RefCell<(u64, HashMap<DefId, bool>)> = std::cell::RefCell::new((0, HashMap::new()));
}

/// Each 32-bit hash's different function texts, in the order first named.
type FunBuckets = HashMap<u32, Vec<Box<str>>>;

thread_local! {
    /// The functions `known_fun` has named, for the elaborator they were
    /// made with: by a hash of a function's text, each different text with
    /// it, in the order first named. The hash only picks the bucket; the
    /// text decides, so two different functions never share a name.
    static FUN_NAMES: std::cell::RefCell<(u64, FunBuckets)> = std::cell::RefCell::new((0, HashMap::new()));
}

/// The SMT name of the closed function whose text (binder names dropped)
/// is `text`, for the elaborator numbered `uid`: `fn#` and the text's hash,
/// and `.i` when it is the `i`-th different text with that hash (rare).
/// Names are the same for every builder of one elaborator on a thread,
/// as the definitions they share (`Defs`, `TABLES`) need.
fn fun_name(uid: u64, text: String) -> String {
    use std::hash::{Hash, Hasher};
    let mut hs = std::collections::hash_map::DefaultHasher::new();
    text.hash(&mut hs);
    let h = hs.finish() as u32;
    let i = FUN_NAMES.with(|t| {
        let mut t = t.borrow_mut();
        if t.0 != uid {
            *t = (uid, HashMap::new());
        }
        let bucket = t.1.entry(h).or_default();
        match bucket.iter().position(|x| **x == *text) {
            Some(i) => i,
            None => {
                bucket.push(text.into_boxed_str());
                bucket.len() - 1
            }
        }
    });
    if i == 0 { format!("fn#{h:08x}") } else { format!("fn#{h:08x}.{i}") }
}

pub struct Builder<'a> {
    e: &'a Elab,
    defs: Option<&'a Defs>,
    user: String,
    datatypes: BTreeMap<TyId, usize>,
    /// The restrictions being written inline (`restrict_data`): one met
    /// again inside itself is a function of its own.
    restricting: Vec<String>,
    sorts: BTreeMap<String, usize>,
    /// Types with a field whose type can't be a sort (opaque to Z3).
    computed: HashMap<TyId, bool>,
    /// Functions whose signatures' types need their value arguments known
    /// (`sorts_need_values`).
    need_values: HashMap<DefId, bool>,
    /// The keys of `known` that are values a call's instance was picked by,
    /// not functions.
    known_values: HashSet<String>,
    /// Uninterpreted functions: name → declaration.
    funs: BTreeMap<String, String>,
    /// The structural size functions defined in `funs` (`size_fun`).
    size_defs: BTreeMap<String, SizeDef>,
    /// A local function's type, over the locals before it (#580).
    fun_tys: BTreeMap<String, (usize, Tm)>,
    /// Reflected instances waiting for / with a definition.
    insts: BTreeMap<Inst, Option<Defn>>,
    /// Known function values by key.
    known: BTreeMap<String, Tm>,
    /// Type constructors given to instances, by key (M25).
    ty_funs: BTreeMap<String, Ent>,
    /// A known dictionary over types of the obligation (`Functor (Pair k)`,
    /// M25): its instance's arguments, by its key.
    dict_args: BTreeMap<String, Vec<Ent>>,
    /// A known dictionary built from dictionaries in scope (an implied
    /// clause's, §9.8): its key over slots for them (`SLOT`), and the
    /// values in the slots, by its key. A function specialized at it is
    /// specialized at the key over slots and given the values, so its
    /// definition names no value outside it.
    slots: BTreeMap<String, Slots>,
    inst_queue: Vec<Inst>,
    consts: Vec<String>,
    asserts: Vec<String>,
    /// Constant tables' elements (#638): only in the full query.
    table_facts: Vec<String>,
    /// The tables whose elements are in `table_facts`: each once, though a
    /// definition translated apart (`define_shared`) declares it again.
    tables_given: HashSet<String>,
    /// `Nat` results of functions, as pattern-guarded axioms (emitted after the definitions).
    axioms: BTreeMap<String, String>,
    /// String literals' terms, each with its UTF-8 bytes.
    literals: HashMap<String, Vec<u8>>,
    /// The keys of the `axioms` that are lemmas: they follow from the
    /// definitions the full query gives (a defined function's `Nat`
    /// result, the length of a string's characters over `++`), so the
    /// query's answer is the same without them (`Query::without_lemmas`).
    /// They help proofs, which would otherwise need induction.
    lemmas: BTreeSet<String>,
    /// Functions declared in the query whose facts are lemmas, each with
    /// a definition Z3 can evaluate, given in their place in the query for
    /// a model (`Query::without_lemmas`).
    model_defs: BTreeMap<String, String>,
    /// The postconditions of calls in reflected bodies, as pattern-guarded
    /// axioms (`body_post_axioms`): emitted after `axioms`, and only where
    /// the definitions are reflected.
    body_axioms: BTreeMap<String, String>,
    posts: Vec<PostUse>,
    post_seen: HashSet<String>,
    /// Terms whose type's facts were asserted (once each).
    fact_seen: HashSet<String>,
    /// The types of the values the query's `match`es name (`case`) and
    /// its `let`s bind, by their terms (`type_of`).
    term_tys: HashMap<String, Typed>,
    /// Each sequence in the query built of others (`++`, a slice, one
    /// element), by its term: what it is built of (`index_parts`).
    parts: HashMap<String, SeqPart>,
    /// Translating a reflected body: don't collect postconditions or facts
    /// for the query.
    in_def: bool,
    /// Translating the reflected body of `define`: its calls'
    /// postconditions, and the calls they are of (`body_post_axioms`).
    body_posts: Option<(Vec<PostUse>, HashSet<String>)>,
    /// Translating the body of a lambda in the query (not inside a reflected
    /// body, a lambda or a `forall`): its calls' postconditions, and the
    /// calls they are of, stated over the lambda's parameters (`lam_axioms`).
    lam_posts: Option<(Vec<PostUse>, HashSet<String>)>,
    /// Give the postconditions of calls in reflected bodies (#343): for an
    /// obligation's queries, not for the questions the prover asks itself
    /// (which functions end everywhere, a measure's guess).
    bodies: bool,
    /// The definitions each definition's body names (`reaches`).
    def_refs: HashMap<DefId, Vec<DefId>>,
    /// The types the calls' postconditions are given at (`at_types`).
    #[allow(clippy::type_complexity)]
    post_types: HashMap<DefId, Vec<(Vec<(crate::core::MetaId, FreeTy)>, Vec<Ent>)>>,
    /// How many lambdas and `forall`s are being translated.
    lam_depth: usize,
    /// The sort of each lambda written, by its text: a reflected
    /// definition's lambda that applies the definition again becomes a
    /// definition of its own (`definitions`).
    lam_sorts: HashMap<String, String>,
    /// The conditions of the `match` arms (and `if` branches) around the
    /// term being translated, inside the fact, goal or reflected body.
    path: Vec<String>,
    /// Each `reached_fn` defined: its definition, and the others it uses.
    reached_defs: BTreeMap<String, (String, Vec<String>)>,
    /// Placeholders for binders whose bodies are being translated (`binders`).
    binder_marks: usize,
    /// Function values given to a local function as fresh constants (`select`).
    fun_args: usize,
    ctx: Vec<Option<Ent>>,
    ctx_src: ObLocals,
    /// The names a counterexample shows the obligation's locals and its
    /// goal's `forall` variables by (`Obligation::scope`).
    names: Option<crate::elab::ObScope>,
    /// How many of the goal's `forall` variables `goal_at_fresh` has made.
    goal_vars: usize,
    /// The values the obligation's `let`s hold (`quote_ctx`).
    lets: crate::core::LetHolds,
    /// The `let`s held whose values are outside the fragment, each with why.
    lets_outside: HashMap<usize, Outside>,
    /// Each `let` named (`define_let`): its value's text, by its name.
    let_values: HashMap<String, String>,
    /// The type equations' representatives in scope (#209).
    reps: Vec<(Val, Val)>,
    in_assoc_rep: bool,
    /// Classes' types whose base types' sorts are being worked out (#360).
    in_base: Vec<(ConId, usize)>,
    pub shown: Vec<(String, crate::core::Text, Sort)>,
    /// The type of each of `shown`, over the scope it is written in.
    shown_tys: HashMap<String, Typed>,
    opening: Option<Opening>,
    /// Shapes (`Opened::shape`) no counterexample has.
    apart_from: Vec<String>,
    /// Whether a shown variable may hold a computed field.
    opens: bool,
    opened: Opened,
    /// Each constructor and its fields' sorts (`query_shown`).
    con_sorts: ConSorts,
    string_vars: Vec<String>,
    array_vars: Vec<String>,
    /// Values the program names, by their datatype: none is a type's
    /// stand-in base constructor (`base_sym`).
    /// Each with the conditions it is reached under (`path`).
    real_values: Vec<(String, Sort, Vec<String>)>,
    /// Datatypes given a stand-in base constructor, so Z3 accepts them.
    based: BTreeSet<Head>,
    /// The sorts of parametric datatypes and tuples whose recognizers are
    /// applied at them, or that a datatype's fields have at the sorts it is
    /// used at (`con_fields`): Z3 may need them written (see `query`).
    inst_sorts: BTreeSet<Sort>,
    /// Give `forall` facts to Z3, quantified: only to check a counterexample
    /// against them, never to prove (#632).
    foralls: bool,
    /// Where the call is among the variables of a postcondition with a
    /// `forall`, translated to be assumed (`promised`).
    promise: Option<usize>,
    /// What `index_parts` says of a read at a `forall`'s variable, which
    /// goes in its body.
    bound_parts: Option<Vec<String>>,
    /// Give each array's elements their type's refinement at every index,
    /// quantified: only to make a counterexample's elements values of their
    /// type, never to prove (#692): quantifiers make Z3 search more.
    elements: bool,
    /// Some array's elements had such a fact, left out.
    elements_left: bool,
    /// The arrays, as terms, whose elements' facts are given quantified.
    element_arrays: BTreeSet<String>,
    /// Arrays (terms) given a length, whose elements' facts are then given
    /// at each index, without a quantifier (`with_lengths`).
    lengths: HashMap<String, usize>,
    /// Name each fact of the obligation, `|fact.k|` for its `k`th, and ask
    /// for the unsat core: which of them contradict each other.
    named: bool,
    /// Each datatype type's membership predicate (`dom_pred`), by its key:
    /// `None` where it says nothing (`List Int`).
    dom_memo: HashMap<String, Option<String>>,
    /// The keys of the types whose membership is being probed: assumed to
    /// say nothing, so a type says something only through a finite path.
    dom_probe: Vec<String>,
    /// The types whose membership is being defined or probed, each held by
    /// the one before, and the same for restrictions (`restrict_data`).
    dom_way: Way,
    restrict_way: Way,
    /// The same for a size (`size_fun`).
    size_way: Way,
    grown: Grown,
    /// The functions with an instance left undefined (`grown_call`).
    cut: BTreeSet<DefId>,
    /// Each queued instance's caller.
    callers: HashMap<Inst, Inst>,
    /// The sorts of the obligation's terms, its definitions' apart: a grown
    /// instance is given only at these.
    uses: HashSet<Sort>,
    /// Following declarations to find the nested types (`Growth::nested`).
    declarations: bool,
    /// Which types and functions have instances without end.
    growth: std::rc::Rc<grow::Growth>,
    /// The type each class's type at a known instance is, where it holds a
    /// type whose sort is over it (`Growth::by_class`): the sort there is a
    /// name for it, and the type is read where a value of it is
    /// (`dict_field_sort`).
    by_class: BTreeMap<Sort, (Vec<Ent>, Tm)>,
    /// The name to give the next class's type read, if it is at a known
    /// instance.
    name_class: Option<Sort>,
    /// The types the outermost probe found to say nothing so far: each
    /// probed once, and found to say nothing if the outermost does.
    dom_quiet: HashSet<String>,
    /// The types found to say something.
    dom_said: HashSet<String>,
    /// The membership predicates' definitions, by name, defined together.
    doms: BTreeMap<String, Member>,
    /// The membership predicates used as guards: only these, and those
    /// their definitions use, are kept in the query. Of a value, the fact
    /// that it is a member is of use only to meet a guard, and Z3 unfolds
    /// a recursive predicate wherever it is.
    dom_guards: BTreeSet<String>,
    /// Translating a membership predicate's body.
    in_dom_body: bool,
    /// The terms being made leave out something the type says of its values
    /// (`type_terms`): it is outside the fragment. As facts, they say less;
    /// as a guard, they would let through values not of the type
    /// (`guard_terms`).
    gap: bool,
    /// The function types (`fun_pred`'s keys) whose membership says nothing.
    fun_quiet: HashSet<String>,
    /// Translating a guard written in a `lambda` (`restrict_fun`).
    in_lambda_guard: bool,
    /// Translating a known function an instance is given (`PostUse::given`).
    in_given: bool,
}

impl<'a> Builder<'a> {
    pub fn new(e: &'a Elab, user: &str) -> Builder<'a> {
        Builder {
            e,
            defs: None,
            user: user.to_string(),
            datatypes: BTreeMap::new(),
            restricting: Vec::new(),
            sorts: BTreeMap::new(),
            computed: HashMap::new(),
            need_values: HashMap::new(),
            known_values: HashSet::new(),
            funs: BTreeMap::new(),
            size_defs: BTreeMap::new(),
            fun_tys: BTreeMap::new(),
            insts: BTreeMap::new(),
            known: BTreeMap::new(),
            ty_funs: BTreeMap::new(),
            dict_args: BTreeMap::new(),
            slots: BTreeMap::new(),
            inst_queue: Vec::new(),
            table_facts: Vec::new(),
            tables_given: HashSet::new(),
            consts: Vec::new(),
            asserts: Vec::new(),
            axioms: BTreeMap::new(),
            literals: HashMap::new(),
            lemmas: BTreeSet::new(),
            model_defs: BTreeMap::new(),
            body_axioms: BTreeMap::new(),
            posts: Vec::new(),
            post_seen: HashSet::new(),
            fun_args: 0,
            fact_seen: HashSet::new(),
            term_tys: HashMap::new(),
            parts: HashMap::new(),
            in_def: false,
            body_posts: None,
            lam_posts: None,
            bodies: false,
            def_refs: HashMap::new(),
            post_types: HashMap::new(),
            lam_depth: 0,
            lam_sorts: HashMap::new(),
            path: Vec::new(),
            reached_defs: BTreeMap::new(),
            binder_marks: 0,
            ctx: Vec::new(),
            ctx_src: ObLocals::default(),
            names: None,
            goal_vars: 0,
            lets: Default::default(),
            lets_outside: HashMap::new(),
            let_values: HashMap::new(),
            reps: Vec::new(),
            in_assoc_rep: false,
            in_base: Vec::new(),
            shown: Vec::new(),
            con_sorts: BTreeMap::new(),
            inst_sorts: BTreeSet::new(),
            string_vars: Vec::new(),
            array_vars: Vec::new(),
            real_values: Vec::new(),
            based: BTreeSet::new(),
            foralls: false,
            promise: None,
            bound_parts: None,
            elements: false,
            elements_left: false,
            element_arrays: BTreeSet::new(),
            lengths: HashMap::new(),
            shown_tys: HashMap::new(),
            opening: None,
            apart_from: Vec::new(),
            opens: false,
            opened: Opened::default(),
            named: false,
            dom_memo: HashMap::new(),
            dom_probe: Vec::new(),
            dom_way: Vec::new(),
            restrict_way: Vec::new(),
            size_way: Vec::new(),
            grown: Grown::default(),
            cut: BTreeSet::new(),
            callers: HashMap::new(),
            uses: HashSet::new(),
            declarations: false,
            growth: grow::growth(e),
            by_class: BTreeMap::new(),
            name_class: None,
            dom_quiet: HashSet::new(),
            dom_said: HashSet::new(),
            doms: BTreeMap::new(),
            dom_guards: BTreeSet::new(),
            in_dom_body: false,
            gap: false,
            fun_quiet: HashSet::new(),
            in_lambda_guard: false,
            in_given: false,
        }
    }

    /// For following the declarations of types (`Growth::nested`).
    pub fn for_declarations(e: &'a Elab) -> Builder<'a> {
        Builder { declarations: true, ..Builder::new(e, "") }
    }

    /// How many sort parameters type `id` has (`decl_env`), and its
    /// constructors' fields' sorts over them. None of a type opaque to Z3.
    pub fn declared_fields(&mut self, id: TyId) -> (usize, Vec<Sort>) {
        let env = self.decl_env(id);
        let types = self.e.g.tys[id.0 as usize].ctors.first().map_or(0, |c| self.dict_types(*c));
        let params = self.sort_params(id) + types;
        if self.opaque(id) {
            return (params, Vec::new());
        }
        let ctors = self.e.g.tys[id.0 as usize].ctors.clone();
        let fields = ctors.into_iter().filter_map(|c| self.decl_fields(c, &env).ok()).flatten().map(|(_, s)| s).collect();
        (params, fields)
    }

    /// Name the obligation's facts and ask Z3 which of them an `unsat`
    /// answer needed (`(get-unsat-core)`, after `(check-sat)`).
    pub fn named_facts(mut self) -> Builder<'a> {
        self.named = true;
        self
    }

    /// Give the `forall` facts in scope to Z3 as quantified formulas, so a
    /// model of the query satisfies them: a counterexample to check one
    /// against (#632 keeps them out of proofs).
    pub fn with_foralls(mut self) -> Builder<'a> {
        self.foralls = true;
        self
    }

    /// Give each array's elements their type's refinement at every index
    /// (`type_terms`), so a model's elements are values of their type: a
    /// counterexample (#692).
    pub fn with_elements(mut self) -> Builder<'a> {
        self.elements = true;
        self
    }

    /// `with_elements`, but the arrays in `lengths` have those lengths and
    /// their elements' facts are given at each index: no quantifier, so Z3
    /// finds a counterexample of that shape where the quantified facts are
    /// too much for it.
    pub fn with_lengths(mut self, lengths: HashMap<String, usize>) -> Builder<'a> {
        self.elements = true;
        self.lengths = lengths;
        self
    }

    /// Read back the computed fields in `model`'s values (`open`).
    pub fn opening(mut self, model: &str, plain: bool) -> Builder<'a> {
        let values = super::model_values(model).map(|(k, v)| (k, super::unlet(&v, &[]))).collect();
        self.opening = Some(Opening { values, plain });
        self
    }

    /// Only for models of none of `shapes` (`Opened::shape`).
    pub fn apart_from(mut self, shapes: &[String]) -> Builder<'a> {
        self.apart_from = shapes.to_vec();
        self
    }

    /// Give the postconditions of calls in reflected bodies, where Z3
    /// unfolds the bodies (`body_post_axioms`).
    pub fn with_body_posts(mut self) -> Builder<'a> {
        self.bodies = true;
        self
    }

    /// Share translated definitions with the other builders of the module.
    pub fn sharing(mut self, defs: &'a Defs) -> Builder<'a> {
        self.defs = Some(defs);
        self
    }

    /// `define`, reusing another builder's translation. A translation is
    /// recorded with everything it refers to (sorts, declarations,
    /// instances), translating it in an empty builder, so replaying it is
    /// enough wherever it is used.
    fn define_shared(&mut self, inst: &Inst) -> Tx<Defn> {
        // Under type equations (`reps`, #209) a class's type is written as
        // its representative, so a dictionary's sort, and every definition
        // over it, differs from the module's other queries': not shared.
        let Some(defs) = self.defs.filter(|_| self.reps.is_empty()) else { return self.define(inst) };
        let found = defs.0.borrow().get(inst).cloned();
        let (r, d) = match found {
            Some(x) => x,
            None => {
                let mut saved_sizes = std::mem::take(&mut self.size_defs);
                let saved = (
                    std::mem::take(&mut self.datatypes),
                    std::mem::take(&mut self.sorts),
                    std::mem::take(&mut self.funs),
                    std::mem::take(&mut self.insts),
                    std::mem::take(&mut self.inst_queue),
                    std::mem::take(&mut self.axioms),
                    std::mem::take(&mut self.asserts),
                    std::mem::take(&mut self.consts),
                    std::mem::take(&mut self.inst_sorts),
                    std::mem::take(&mut self.body_axioms),
                    std::mem::take(&mut self.reached_defs),
                    std::mem::take(&mut self.doms),
                    std::mem::take(&mut self.dom_memo),
                    std::mem::take(&mut self.dom_guards),
                    std::mem::take(&mut self.dom_probe),
                    std::mem::take(&mut self.dom_quiet),
                    std::mem::take(&mut self.lam_sorts),
                    std::mem::take(&mut self.fun_quiet),
                    std::mem::take(&mut self.lemmas),
                    std::mem::take(&mut self.model_defs),
                );
                let saved_grown = std::mem::take(&mut self.grown);
                let saved_ways = (std::mem::take(&mut self.dom_way), std::mem::take(&mut self.restrict_way), std::mem::take(&mut self.size_way));
                let known_before: HashSet<String> = self.known.keys().cloned().collect();
                let dict_before: HashSet<String> = self.dict_args.keys().cloned().collect();
                let slots_before: HashSet<String> = self.slots.keys().cloned().collect();
                let r = self.define(inst);
                let d = Delta {
                    datatypes: std::mem::replace(&mut self.datatypes, saved.0).into_iter().collect(),
                    sorts: std::mem::replace(&mut self.sorts, saved.1).into_iter().collect(),
                    funs: std::mem::replace(&mut self.funs, saved.2).into_iter().collect(),
                    size_defs: std::mem::replace(&mut self.size_defs, std::mem::take(&mut saved_sizes)).into_iter().collect(),
                    insts: std::mem::replace(&mut self.insts, saved.3).into_keys().collect(),
                    known: self.known.iter().filter(|(k, _)| !known_before.contains(*k)).map(|(k, v)| (k.clone(), v.clone())).collect(),
                    dict_args: self.dict_args.iter().filter(|(k, _)| !dict_before.contains(*k)).map(|(k, v)| (k.clone(), v.clone())).collect(),
                    slots: self.slots.iter().filter(|(k, _)| !slots_before.contains(*k)).map(|(k, v)| (k.clone(), v.clone())).collect(),
                    axioms: std::mem::replace(&mut self.axioms, saved.5).into_iter().collect(),
                    asserts: std::mem::replace(&mut self.asserts, saved.6),
                    consts: std::mem::replace(&mut self.consts, saved.7),
                    inst_sorts: std::mem::replace(&mut self.inst_sorts, saved.8).into_iter().collect(),
                    body_axioms: std::mem::replace(&mut self.body_axioms, saved.9).into_iter().collect(),
                    reached_defs: std::mem::replace(&mut self.reached_defs, saved.10).into_iter().collect(),
                    doms: std::mem::replace(&mut self.doms, saved.11).into_iter().collect(),
                    dom_guards: std::mem::replace(&mut self.dom_guards, saved.13).into_iter().collect(),
                    lam_sorts: std::mem::replace(&mut self.lam_sorts, saved.16).into_iter().collect(),
                    lemmas: std::mem::replace(&mut self.lemmas, saved.18).into_iter().collect(),
                    model_defs: std::mem::replace(&mut self.model_defs, saved.19).into_iter().collect(),
                    grown: std::mem::replace(&mut self.grown, saved_grown),
                };
                (self.dom_way, self.restrict_way, self.size_way) = saved_ways;
                self.dom_memo = saved.12;
                self.dom_probe = saved.14;
                self.dom_quiet = saved.15;
                self.fun_quiet = saved.17;
                self.inst_queue = saved.4;
                defs.0.borrow_mut().insert(inst.clone(), (r.clone(), d.clone()));
                (r, d)
            }
        };
        self.datatypes.extend(d.datatypes);
        self.sorts.extend(d.sorts);
        self.doms.extend(d.doms);
        self.dom_guards.extend(d.dom_guards);
        self.lam_sorts.extend(d.lam_sorts);
        self.grown.extend(d.grown);
        for (k, v) in d.funs {
            self.funs.entry(k).or_insert(v);
        }
        for (k, v) in d.size_defs {
            self.size_defs.entry(k).or_insert(v);
        }
        for i in d.insts {
            if &i != inst && !self.insts.contains_key(&i) {
                self.insts.insert(i.clone(), None);
                self.inst_queue.push(i);
            }
        }
        for (k, v) in d.known {
            self.known.entry(k).or_insert(v);
        }
        for (k, v) in d.dict_args {
            self.dict_args.entry(k).or_insert(v);
        }
        for (k, v) in d.slots {
            self.slots.entry(k).or_insert(v);
        }
        for (k, v) in d.axioms {
            self.axioms.entry(k).or_insert(v);
        }
        self.lemmas.extend(d.lemmas);
        for (k, v) in d.model_defs {
            self.model_defs.entry(k).or_insert(v);
        }
        for (k, v) in d.body_axioms {
            self.body_axioms.entry(k).or_insert(v);
        }
        for (k, v) in d.reached_defs {
            self.reached_defs.entry(k).or_insert(v);
        }
        for a in d.asserts {
            if !self.asserts.contains(&a) {
                self.asserts.push(a);
            }
        }
        for c in d.consts {
            if !self.consts.contains(&c) {
                self.consts.push(c);
            }
        }
        self.inst_sorts.extend(d.inst_sorts);
        r
    }

    fn wk(&self) -> &crate::core::WellKnown {
        &self.e.g.well_known
    }

    // ── sorts ───────────────────────────────────────────────────────────────

    /// Replace solved unknowns (`?m a xs`, as elaboration leaves them) by
    /// their solutions, by evaluating over neutral variables.
    fn zonk(&self, n: usize, t: &Tm) -> Tm {
        if !has_meta(t) {
            return t.clone();
        }
        let env = (0..n).map(Val::var).collect::<crate::core::Env>();
        quote(&self.e.g, n, &eval(&self.e.g, &env, t))
    }

    /// Is this binder's type `Type` (possibly through a solved unknown)?
    fn is_type(&self, t: &Tm) -> bool {
        match t {
            Tm::Univ(_) => true,
            _ if has_meta(t) => {
                let n = max_var(t).map_or(0, |m| m + 1);
                matches!(self.zonk(n, t), Tm::Univ(_))
            }
            _ => false,
        }
    }

    /// Whether the function type `t` (over `inner`) takes only values, none
    /// of them erased or a class's dictionary: a function the prover can
    /// apply (a function of types is outside the fragment, §7.3).
    fn values_only(&self, inner: &[Ent], t: &Tm) -> bool {
        let mut n = inner.len();
        let mut t = self.zonk(n, t);
        let mut any = false;
        while let Tm::Pi(_, m, _, a, b, _) = t {
            if m == Mult::Zero || self.is_type(&a) || self.is_kind(&a) || self.is_dict_ty(&a) {
                return false;
            }
            any = true;
            n += 1;
            t = self.zonk(n, &b);
        }
        any
    }

    /// Is this binder's type a kind like `Type -> Type` (a type
    /// constructor's, M25)?
    fn is_kind(&self, t: &Tm) -> bool {
        let n = max_var(t).map_or(0, |m| m + 1);
        let mut t = if has_meta(t) { self.zonk(n, t) } else { t.clone() };
        let mut any = false;
        while let Tm::Pi(_, _, _, a, b, _) = t {
            if !matches!(*a, Tm::Univ(_)) {
                return false;
            }
            any = true;
            t = (*b).clone();
        }
        any && matches!(t, Tm::Univ(_))
    }

    /// The key of the descriptor `t` (under `env`) has at run time (§9.11,
    /// `crate::core::desc_of`): equal for two types exactly when they are
    /// shown alike. A type variable's is its entry's; `None` where it
    /// depends on something the prover doesn't name by a key (a value
    /// parameter, a dictionary passed as a value).
    fn desc_key(&mut self, env: &[Ent], t: &Tm) -> Option<String> {
        let z = self.zonk(env.len(), t);
        // Known dictionaries as they are, so a class's type kept in one is
        // the type it is.
        let empty = crate::core::Env::new();
        let venv: Vec<Val> = env
            .iter()
            .enumerate()
            .map(|(k, e)| match e {
                Ent::Known(key) => match self.known.get(key) {
                    Some(tm) if crate::core::max_var(tm).is_none() => eval(&self.e.g, &empty, tm),
                    _ => Val::var(k),
                },
                _ => Val::var(k),
            })
            .collect();
        let v = eval(&self.e.g, &crate::core::Env::from(venv), &z);
        let d = crate::core::desc_of(&self.e.g, &v);
        self.desc_key_of(env, &d)
    }

    fn desc_key_of(&mut self, env: &[Ent], d: &crate::core::Desc) -> Option<String> {
        use crate::core::Desc;
        let n = env.len();
        let at = |l: usize| n.checked_sub(1 + l);
        Some(match d {
            Desc::Known(tag, args) => {
                let head = match checkers_rt::desc::tag_id(*tag) {
                    Some(checkers_rt::desc::TUPLE) => "Tuple".to_string(),
                    Some(id) => {
                        let ti = self.e.g.tys.get(id as usize)?;
                        format!("{}.{}", ti.module, ti.name)
                    }
                    None => format!("?{}", tag & 0xf),
                };
                if args.is_empty() {
                    head
                } else {
                    let mut parts = Vec::with_capacity(args.len());
                    // A header's dictionary is fixed by the other
                    // arguments (coherence, §9.8).
                    for a in args.iter().filter(|a| !matches!(a, Desc::Clause(_))) {
                        parts.push(self.desc_key_of(env, a)?);
                    }
                    format!("{head}({})", parts.join(" "))
                }
            }
            Desc::Clause(_) => return None,
            Desc::Var(l) => match self.peek(env, at(*l)?)? {
                Ent::Ty(_, key, _) => key?,
                _ => return None,
            },
            Desc::Dict(l, c, i) => match self.peek(env, at(*l)?)? {
                Ent::Known(key) => format!("{key}.{}.{i}", self.tm_text(&Tm::Con(*c))?),
                // A dictionary the solver can't see into (a clause's, in
                // generic code): one instance per type (§9.8), so the type
                // it holds is decided by the dictionary's type, which is
                // the same in every query and axiom.
                Ent::Term(_, sort) => format!("{}.{}.{i}", sort.render(self.e).replace('|', ""), self.tm_text(&Tm::Con(*c))?),
                _ => return None,
            },
            // A type constructor applied: as the type it makes is
            // (`T p… a…`), or a variable's, applied.
            Desc::Apply(l, args) => {
                let (head, mut parts) = match self.peek(env, at(*l)?)? {
                    Ent::TyVar(name) => (name, Vec::new()),
                    Ent::TyFun(id, _, pre) => {
                        let ti = &self.e.g.tys[id.0 as usize];
                        (format!("{}.{}", ti.module, ti.name), pre.into_iter().collect::<Option<Vec<_>>>()?)
                    }
                    _ => return None,
                };
                for a in args {
                    parts.push(self.desc_key_of(env, a)?);
                }
                format!("{head}({})", parts.join(" "))
            }
            // By what it is written as, each definition by its module: a
            // sealed function's type is told by its call alone (§6).
            Desc::Value(v) | Desc::Computed(v) | Desc::Fun(v) => {
                let tm = quote(&self.e.g, n, v);
                if crate::core::max_var(&tm).is_some() {
                    return None;
                }
                format!("={}", self.tm_text(&tm)?)
            }
        })
    }

    /// `resolve`, without declaring a local not met yet: a type local is
    /// its sort, whose key is its name; any other, nothing.
    fn peek(&self, env: &[Ent], i: usize) -> Option<Ent> {
        match env.get(env.len().wrapping_sub(1 + i))? {
            Ent::Opaque(m) if m.starts_with('@') => {
                let lvl: usize = m[1..].parse().ok()?;
                if let Some(Some(e)) = self.ctx.get(lvl) {
                    return Some(e.clone());
                }
                let l = self.ctx_src.get(lvl)?;
                match force(&self.e.g, l.ty.clone()) {
                    Val::Univ(_) => {
                        let s = format!("{}#{lvl}", l.name);
                        Some(Ent::Ty(Sort::Unin(s.clone(), vec![]), Some(s), Bound::Exact))
                    }
                    _ => None,
                }
            }
            e => Some(e.clone()),
        }
    }

    /// A type constructor value, `\y -> T p… y`, as `T` and the sorts of
    /// `p…` (M25).
    fn ty_fun(&mut self, env: &[Ent], t: &Tm) -> Option<Ent> {
        let z = self.zonk(env.len(), t);
        if let Tm::Var(i) = &z {
            return match self.resolve(env, *i).ok()? {
                e @ (Ent::TyFun(..) | Ent::TyVar(_)) => Some(e),
                _ => None,
            };
        }
        // `T p…` unapplied, or eta-expanded.
        let (h, ps) = z.spine_cloned();
        match h {
            // Its arguments in the order the type takes them; its header's
            // dictionaries are no sorts' arguments (`ty_sort`).
            Tm::TyCon(id) => {
                let order = self.e.g.ty_order(*id);
                let mut pre = Vec::new();
                let mut descs = Vec::new();
                for (j, p) in ps.iter().enumerate() {
                    if order.get(j).is_some_and(|k| self.e.g.is_ty_dict(*id, *k)) {
                        continue;
                    }
                    pre.push(self.sort_of(env, p).ok()?);
                    descs.push(self.desc_key(env, p));
                }
                Some(Ent::TyFun(*id, pre, descs))
            }
            // The argument left open is the one the type takes last, which
            // its header's dictionaries may be kept after.
            Tm::Lam(_, _, _, body) if ps.is_empty() => match &**body {
                Tm::TyConApp(id, ps)
                    if self.e.g.ty_order(*id).last().is_some_and(|s| !self.e.g.is_ty_dict(*id, *s) && matches!(ps.get(*s), Some(Tm::Var(0)))) =>
                {
                    let open = *self.e.g.ty_order(*id).last().unwrap();
                    let mut inner = env.to_vec();
                    inner.push(Ent::Opaque("a type constructor's own argument".into()));
                    let mut pre = Vec::new();
                    let mut descs = Vec::new();
                    for (k, p) in ps.iter().enumerate() {
                        if k == open || self.e.g.is_ty_dict(*id, k) {
                            continue;
                        }
                        pre.push(self.sort_of(&inner, p).ok()?);
                        descs.push(self.desc_key(&inner, p));
                    }
                    Some(Ent::TyFun(*id, pre, descs))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// The sort of a type constructor applied to the sorts of all its
    /// parameters, each of kind `Type` (M25).
    fn ty_sort_sorts(&mut self, id: TyId, sorts: Vec<Sort>) -> Tx<Sort> {
        let e = self.e;
        let wk = &e.g.well_known;
        if (0..e.g.tys[id.0 as usize].params.len()).any(|k| self.header_dict(id, k).is_some()) {
            return out("a type constructor whose header's clause has a class with types");
        }
        if Some(id) == wk.array {
            return Ok(Sort::Seq(Box::new(sorts.into_iter().next().ok_or(Outside::Phrase("an array without its element type"))?)));
        }
        if self.is_bag(id) {
            return Ok(Sort::Bag(Box::new(sorts.into_iter().next().ok_or(Outside::Phrase("a bag without its element type"))?)));
        }
        // Its header's dictionaries are no sorts' arguments (`ty_sort`).
        let params: Vec<_> = self.e.g.tys[id.0 as usize].params.iter().enumerate().filter(|(k, _)| !self.e.g.is_ty_dict(id, *k)).map(|(_, p)| p.clone()).collect();
        if params.len() != sorts.len() || !params.iter().all(|(_, t)| self.is_type(t)) {
            return out("a type constructor with parameters that aren't types");
        }
        let ti = &self.e.g.tys[id.0 as usize];
        if self.opaque(id) {
            let name = format!("{}.{}", ti.module, ti.name);
            self.sorts.insert(name.clone(), sorts.len());
            return Ok(Sort::Unin(name, sorts));
        }
        let sorts = self.with_dict_types(id, sorts);
        if let std::collections::btree_map::Entry::Vacant(e) = self.datatypes.entry(id) {
            e.insert(sorts.len());
            self.datatype_decl(id)?;
        }
        Ok(self.data(id, sorts))
    }

    /// Whether type `id` is nested (`Growth::nested`).
    fn nested(&self, id: TyId) -> bool {
        !self.declarations && self.growth.nested(self.e, id)
    }

    /// Type `id`'s sort at `sargs`. A nested type's is a sort of its own,
    /// declared as one Z3 knows nothing of unless the query looks into it
    /// (`sort_decls`).
    fn data(&mut self, id: TyId, sargs: Vec<Sort>) -> Sort {
        if self.nested(id) && !sargs.iter().any(grow::mentions_param) {
            self.sorts.entry(nested_name(self.e, id, &sargs)).or_insert(0);
        }
        Sort::Data(id, sargs)
    }

    /// The query looks into a value of type `id` at `sargs`: a nested
    /// type's sort there is a datatype.
    fn look_into(&mut self, id: TyId, sargs: &[Sort]) -> String {
        if !self.nested(id) {
            return String::new();
        }
        self.inst_sorts.insert(Sort::Data(id, sargs.to_vec()));
        at_sorts(self.e, sargs)
    }

    /// Constructor `c`'s name in its type's sort at `sargs`, and its
    /// recognizer's and its `k`th field's.
    fn con_at(&mut self, c: ConId, sargs: &[Sort]) -> String {
        let at = self.look_into(self.e.g.cons[c.0 as usize].ty, sargs);
        with_suffix(&con_sym(self.e, c), &at)
    }

    fn tester_at(&mut self, c: ConId, sargs: &[Sort]) -> String {
        is_sym(&self.con_at(c, sargs))
    }

    fn sel_at(&mut self, c: ConId, k: usize, sargs: &[Sort]) -> String {
        let at = self.look_into(self.e.g.cons[c.0 as usize].ty, sargs);
        with_suffix(&sel_sym(self.e, c, k), &at)
    }

    /// The sort of an unknown type: one nothing in the program fixes, once
    /// the module it is in has had its bodies checked, is a type of its
    /// own, like a type parameter, whatever it is applied to. One that may
    /// still be solved isn't known. It is named by the declaration that
    /// made it (`Globals::meta_name`), not by its number, which unknowns
    /// made anywhere before it change.
    fn unknown_sort(&mut self, m: crate::core::MetaId) -> Tx<Sort> {
        if (m.0 as usize) >= self.e.settled_metas {
            return out("a type the checker could not work out");
        }
        let name = format!("?{}", self.e.g.meta_name(m));
        self.sorts.insert(name.clone(), 0);
        Ok(Sort::Unin(name, vec![]))
    }

    fn is_bag(&self, t: TyId) -> bool {
        let ti = &self.e.g.tys[t.0 as usize];
        &*ti.module == "std.collection.bag" && &*ti.name == "Bag"
    }

    /// The sort a type term denotes, in `env`.
    fn sort_of(&mut self, env: &[Ent], t: &Tm) -> Tx<Sort> {
        let e = self.e;
        let wk = &e.g.well_known;
        let z = self.zonk(env.len(), t);
        // The known values a call's instance was picked by, put in: the
        // types computed from them are the types they compute (§7.3).
        let n = env.len();
        let z = if env.iter().enumerate().any(|(k, e)| matches!(e, Ent::Known(key) if self.known_values.contains(key)) && occurs(&z, n - 1 - k)) {
            let empty = crate::core::Env::new();
            let venv: Vec<Val> = env
                .iter()
                .enumerate()
                .map(|(k, e)| match e {
                    Ent::Known(key) if self.known_values.contains(key) => match self.known.get(key) {
                        Some(tm) => eval(&self.e.g, &empty, tm),
                        None => Val::var(k),
                    },
                    _ => Val::var(k),
                })
                .collect();
            quote(&self.e.g, n, &eval(&self.e.g, &crate::core::Env::from(venv), &z))
        } else {
            z
        };
        let t = &z;
        // A type equal to another by a type equation in scope (#209): its
        // representative's sort, so both sides have one sort. The equations
        // are about the obligation's locals: an entry of `env` that is one
        // (`@k`) is its level, any other (a callee's parameter, a body's
        // binder) a level past them, which no equation mentions.
        if !self.reps.is_empty() && matches!(t.head(), Tm::Var(_) | Tm::Def(_) | Tm::Field(..)) {
            let n = self.ctx_src.len();
            let vars: Vec<Val> = env
                .iter()
                .enumerate()
                .map(|(k, e)| match e {
                    Ent::Opaque(m) => m.strip_prefix('@').and_then(|l| l.parse().ok()).filter(|l| *l < n).map_or(Val::var(n + k), Val::var),
                    _ => Val::var(n + k),
                })
                .collect();
            let v = eval(&self.e.g, &crate::core::Env::from(vars), t);
            if let Some((_, r)) = self.reps.iter().find(|(m, _)| self.e.same_type_forced(m, &v)).cloned() {
                // The representative is about the obligation's locals too.
                let tm = quote(&self.e.g, n, &r);
                let locals: Vec<Ent> = (0..n).map(|k| Ent::Opaque(format!("@{k}"))).collect();
                let saved = std::mem::take(&mut self.reps);
                let s = self.sort_of(&locals, &tm);
                self.reps = saved;
                return s;
            }
        }
        match t {
            Tm::Var(i) => match self.resolve(env, *i)? {
                Ent::Ty(s, _, _) => Ok(s),
                _ => out("a type that depends on a value"),
            },
            Tm::Meta(m) => match self.e.g.meta(*m) {
                Some(v) => {
                    let tm = quote(&self.e.g, env.len(), &v);
                    self.sort_of(env, &tm)
                }
                None => self.unknown_sort(*m),
            },
            Tm::TyCon(_) | Tm::TyConApp(..) | Tm::App(..) | Tm::Def(_) => {
                let (h, args) = t.spine_cloned();
                match h {
                    Tm::TyConApp(id, v) => {
                        let mut all = v.clone();
                        all.extend(args);
                        self.ty_sort(env, *id, &all)
                    }
                    Tm::TyCon(id) => self.ty_sort(env, *id, &args),
                    Tm::Var(i) => match self.resolve(env, *i)? {
                        Ent::TyFun(id, pre, _) => {
                            // `T p…` applied to `a…`: `T p… a…`.
                            let mut all = pre;
                            for a in &args {
                                all.push(self.sort_of(env, a)?);
                            }
                            self.ty_sort_sorts(id, all)
                        }
                        Ent::TyVar(n) => {
                            let mut ss = Vec::new();
                            for a in &args {
                                ss.push(self.sort_of(env, a)?);
                            }
                            self.sorts.insert(n.clone(), ss.len());
                            Ok(Sort::Unin(n, ss))
                        }
                        _ => out("a type that depends on a value"),
                    },
                    // A class's type (#133): at a known instance, its type;
                    // at a dictionary in scope, for a type `t`, a sort of its
                    // own applied to `t`'s (one instance per type).
                    Tm::Def(d) if self.e.g.assoc_def(*d).is_some_and(|(_, _, n)| args.len() == n + 1) => {
                        let name = self.name_class.take();
                        // Known values (an instance's dictionary) as they are.
                        // A dictionary an instance builds from arguments
                        // (`C (List a)`, #168): the instance's function
                        // applied to variables past `env`, standing for the
                        // arguments kept by its key.
                        let n = env.len();
                        let empty = crate::core::Env::new();
                        let mut extra: Vec<Ent> = Vec::new();
                        let mut venv: Vec<Val> = Vec::with_capacity(n);
                        for (k, e) in env.iter().enumerate() {
                            let v = match e {
                                Ent::Known(key) => match self.known.get(key) {
                                    Some(tm) if crate::core::max_var(tm).is_none() => crate::core::eval(&self.e.g, &empty, tm),
                                    Some(tm) => match (dict_over_vars(tm), self.dict_args.get(key)) {
                                        (Some((f, m)), Some(ents)) if ents.len() == m => {
                                            let base = n + extra.len();
                                            extra.extend(ents.iter().cloned());
                                            let args: Vec<Val> = (0..m).map(|j| Val::var(base + j)).collect();
                                            crate::core::eval(&self.e.g, &crate::core::Env::from(args), &f)
                                        }
                                        _ => Val::var(k),
                                    },
                                    None => Val::var(k),
                                },
                                _ => Val::var(k),
                            };
                            venv.push(v);
                        }
                        let venv = crate::core::Env::from(venv);
                        let v = self.force_type(crate::core::eval(&self.e.g, &venv, t));
                        match &v {
                            // Read from a dictionary in scope, or from one of
                            // a known dictionary's arguments that is one
                            // (`Seq s` of `Seq (Wrap s)`).
                            Val::Neutral(crate::core::Head::Var(l), sp) if !sp.is_empty() && *l < n + extra.len() => {
                                let ent = if *l < n { self.resolve(env, n - 1 - l)? } else { extra[*l - n].clone() };
                                let Ent::Term(_, dict) = ent else { return out("a class's type at an instance it can't name") };
                                // The sort of the type the dictionary is for.
                                if let Some(s) = self.class_type_sort(&dict, sp) {
                                    return Ok(s);
                                }
                                // A class over a type constructor: named by
                                // the class's arguments, a type constructor by
                                // a sort of its own; as written, if the type
                                // equations of a class don't make it another's.
                                let (Sort::Unin(..), Some((c, i, cn))) = (&dict, self.e.g.assoc_def(*d)) else {
                                    return out("a class's type at an instance it can't name");
                                };
                                let from = self.force_type(crate::core::eval(&self.e.g, &venv, &args[cn]));
                                let last = matches!(sp.last(), Some(crate::core::Elim::Field(c2, i2)) if (*c2, *i2) == (c, i));
                                let whole = Val::Neutral(crate::core::Head::Var(*l), Rc::new(sp[..sp.len() - 1].to_vec()));
                                let depth = n + extra.len();
                                if !last || self.e.g.class_type_read(sp).is_none() || !crate::core::tm_eq(&quote(&self.e.g, depth, &from), &quote(&self.e.g, depth, &whole)) {
                                    return out("a class's type at an instance it can't name");
                                }
                                let mut ss = Vec::with_capacity(cn);
                                for a in &args[..cn] {
                                    ss.push(self.class_arg_sort(env, a)?);
                                }
                                Ok(self.assoc_sort(c, i, ss))
                            }
                            // Reduced to a variable: a type parameter, or a
                            // dictionary's argument (`type E = a`).
                            Val::Neutral(crate::core::Head::Var(_), sp) if sp.is_empty() => self.sort_under(env, extra, &v),
                            Val::Neutral(..) => out("a class's type at an instance it can't name"),
                            _ => match name {
                                Some(name) => {
                                    let mut env2 = env.to_vec();
                                    env2.extend(extra);
                                    let tm = quote(&self.e.g, env2.len(), &v);
                                    self.by_class.entry(name.clone()).or_insert((env2, tm));
                                    Ok(name)
                                }
                                None => self.sort_under(env, extra, &v),
                            },
                        }
                    }
                    Tm::Def(d) => {
                        // A type function applied to closed arguments
                        // (`values (Last Nat)`, #662): the type it gives.
                        let mut fv = std::collections::BTreeSet::new();
                        crate::core::free_vars(t, 0, &mut fv);
                        if fv.is_empty() && !self.e.alias_preds.contains_key(d) {
                            let g = &self.e.g;
                            let u = self.force_type(crate::core::eval(g, &crate::core::Env::new(), t));
                            let stuck = matches!(&u, Val::Neutral(crate::core::Head::Def(d2), _) if d2 == d)
                                || matches!(&u, Val::Neutral(_, sp) if sp.iter().any(|e| matches!(e, crate::core::Elim::Case(..))));
                            if !stuck {
                                let tm = quote(g, env.len(), &u);
                                return self.sort_of(env, &tm);
                            }
                        }
                        // A type alias: unfold it.
                        let Some(body) = self.e.g.defs[d.0 as usize].body.clone() else {
                            return out("an abstract type definition");
                        };
                        let mut b = &body;
                        let mut inner: Vec<Ent> = Vec::new();
                        let mut k = 0;
                        while let Tm::Lam(_, _, _, x) = b {
                            let s = match args.get(k) {
                                Some(a) => self.sort_of(env, a).map(|s| Ent::Ty(s, None, Bound::Widest)).unwrap_or(Ent::Opaque("arg".into())),
                                None => return out("a partially applied type"),
                            };
                            inner.push(s);
                            b = x;
                            k += 1;
                        }
                        let b = b.clone();
                        self.sort_of(&inner, &b)
                    }
                    // An unknown applied to the locals it may depend on.
                    Tm::Meta(m) => self.unknown_sort(*m),
                    Tm::Case(..) => out(VALUE_TYPE),
                    _ => out("an unsupported type"),
                }
            }
            _ if wk.nat.is_none() => out("no prelude"),
            Tm::Pi(..) => {
                // A function value (#630): its parameters that aren't erased.
                let mut ps = Vec::new();
                let mut inner = env.to_vec();
                let mut t = t.clone();
                while let Tm::Pi(_, m, _, a, b, _) = t {
                    if self.is_type(&a) {
                        // An erased type the rest doesn't mention (a class's
                        // parameter passed explicitly to a dictionary's
                        // field, #161) is no parameter of the value.
                        let mut fv = std::collections::BTreeSet::new();
                        crate::core::free_vars(&b, 0, &mut fv);
                        if m != Mult::Zero || fv.contains(&0) {
                            return out("a function of a type (a polymorphic function value)");
                        }
                    }
                    // A parameter's sort names the types read from it (a
                    // class's type at a dictionary parameter).
                    if m != Mult::Zero {
                        let s = self.sort_of(&inner, &a)?;
                        ps.push(s.clone());
                        inner.push(Ent::Term(String::new(), s));
                    } else {
                        inner.push(Ent::Opaque("parameter".into()));
                    }
                    t = (*b).clone();
                }
                if ps.is_empty() {
                    return out("a function without arguments");
                }
                let r = self.sort_of(&inner, &t)?;
                Ok(ps.into_iter().rev().fold(r, |r, p| Sort::Fun(Box::new(p), Box::new(r))))
            }
            Tm::Univ(_) => out("a universe"),
            // A class's type read from a dictionary in scope (`$d.$Unit`, as
            // its functions' fields have it): the sort of `C.Name t`.
            Tm::Field(_, c, i, _) if self.e.g.is_type_field(*c, *i) => {
                let vars = (0..env.len()).map(Val::var).collect::<crate::core::Env>();
                let sort = match eval(&self.e.g, &vars, t) {
                    Val::Neutral(crate::core::Head::Var(l), sp) if l < env.len() => match self.resolve(env, env.len() - 1 - l)? {
                        Ent::Term(_, dict) => self.class_type_sort(&dict, &sp),
                        _ => None,
                    },
                    _ => None,
                };
                sort.ok_or(Outside::Phrase("a class's type at an instance it can't name"))
            }
            Tm::Case(..) => out(VALUE_TYPE),
            _ => out("an unsupported type"),
        }
    }

    /// The sort of a class's type read, by `sp`, from a dictionary of sort
    /// `dict`: its own, or another class's through the clauses it holds
    /// (`Globals::class_type_read`). Not where a class on the way is over a
    /// type constructor, which its dictionary's sort doesn't say.
    fn class_type_sort(&mut self, dict: &Sort, sp: &[crate::core::Elim]) -> Option<Sort> {
        let (path, (c, i)) = self.e.g.class_type_read(sp)?;
        let mut sargs = match dict {
            Sort::Data(_, sargs) | Sort::Unin(_, sargs) => sargs.clone(),
            _ => return None,
        };
        // In a datatype's declaration, no sort variable stands for another
        // class's type, as one does for a dictionary's own.
        if !path.is_empty() && sargs.iter().any(grow::mentions_param) {
            return None;
        }
        for (con, k) in path {
            let class = self.e.g.cons[con.0 as usize].ty;
            if !self.over_types(class) {
                return None;
            }
            sargs = self.clause_sorts(class, k, &sargs)?.1;
        }
        let class = self.e.g.cons[c.0 as usize].ty;
        (self.over_types(class) && sargs.len() >= self.class_params(c)).then(|| self.dict_field_sort(c, i, &sargs))
    }

    /// Whether each of class `class`'s parameters is a `Type`.
    fn over_types(&self, class: TyId) -> bool {
        self.e.g.tys[class.0 as usize].params.iter().all(|(_, t)| self.is_type(t))
    }

    /// The sort standing for a class's argument in its types' sorts: a
    /// type's sort, or for a type constructor, a sort of its own.
    fn class_arg_sort(&mut self, env: &[Ent], a: &Tm) -> Tx<Sort> {
        if let Ok(s) = self.sort_of(env, a) {
            return Ok(s);
        }
        let key = match self.ty_fun(env, a) {
            Some(Ent::TyFun(t, ps, _)) => format!("tyfun#{}", self.tyfun_text(t, &ps)),
            Some(Ent::TyVar(n)) => format!("tyvar#{n}"),
            _ => return out("a class's type at an instance it can't name"),
        };
        self.sorts.insert(key.clone(), 0);
        Ok(Sort::Unin(key, Vec::new()))
    }

    /// The sort of a type value under `env` and then `extra` (a
    /// dictionary's arguments, bound past `env`).
    fn sort_under(&mut self, env: &[Ent], extra: Vec<Ent>, v: &Val) -> Tx<Sort> {
        let mut env2 = env.to_vec();
        env2.extend(extra);
        let tm = quote(&self.e.g, env2.len(), v);
        self.sort_of(&env2, &tm)
    }

    /// The sort of a class's type (field `i` of its dictionary's
    /// constructor `c`, #133) at types of sorts `args` (one for each of the
    /// class's parameters, #145): a sort constructor of its own,
    /// `Display.Options a`.
    fn assoc_sort(&mut self, c: ConId, i: usize, args: Vec<Sort>) -> Sort {
        // In its dictionary's datatype declaration, at the sort variables
        // `T0 …`: the datatype's parameter for it (#209).
        let decl = !args.is_empty() && args.iter().enumerate().all(|(k, a)| *a == Sort::Unin(format!("T{k}"), vec![]));
        if decl && i < self.dict_types(c) {
            return Sort::Unin(format!("T{}", args.len() + i), vec![]);
        }
        // A type equation in scope makes it another type (#209).
        if let Some(s) = self.assoc_rep(c, i, &args) {
            return s;
        }
        // A class's type with a base type (#360): its values are the base's.
        if let Some(b) = self.e.g.type_bases.get(&(c, i)).and_then(|bs| bs.first()).cloned().filter(|_| !self.in_base.contains(&(c, i))) {
            self.in_base.push((c, i));
            // Over the class's parameters (of sorts `args`) and a
            // dictionary, whose types are their own sorts.
            let ty = self.e.g.cons[c.0 as usize].ty;
            let mut env: Vec<Ent> = args.iter().map(|a| Ent::Ty(a.clone(), None, Bound::Widest)).collect();
            let dict = self.with_dict_types(ty, args.clone());
            let dict = self.data(ty, dict);
            env.push(Ent::Term(String::new(), dict));
            let s = if env.len() == self.e.g.arity_ty(ty) + 1 { self.sort_of(&env, &b).ok() } else { None };
            self.in_base.retain(|k| *k != (c, i));
            if let Some(s) = s {
                return s;
            }
        }
        let name = self.class_type_name(c, i);
        self.sorts.insert(name.clone(), args.len());
        Sort::Unin(name, args)
    }

    /// The name of a class's type's sort: `Display.Options`.
    fn class_type_name(&self, c: ConId, i: usize) -> String {
        let ci = &self.e.g.cons[c.0 as usize];
        let ti = &self.e.g.tys[ci.ty.0 as usize];
        format!("{}.{}.{}", ti.module, ti.name, ci.fields[i].0.trim_start_matches('$'))
    }

    /// The sort of the representative of a class's type `c`.`i` at
    /// arguments of sorts `args`, if a type equation in scope gives it one.
    fn assoc_rep(&mut self, c: ConId, i: usize, args: &[Sort]) -> Option<Sort> {
        if self.reps.is_empty() || self.in_assoc_rep {
            return None;
        }
        self.in_assoc_rep = true;
        let mut found = None;
        for (m, r) in self.reps.clone() {
            let Val::Neutral(crate::core::Head::Var(l), sp) = force(&self.e.g, m.clone()) else { continue };
            let Some((path, read)) = self.e.g.class_type_read(&sp) else { continue };
            if read != (c, i) || l >= self.ctx_src.len() {
                continue;
            }
            // The dictionary's class's arguments' sorts, as written for it.
            let Val::TyCon(_, targs) = force(&self.e.g, self.ctx_src.ty(l).clone()) else { continue };
            let env: Vec<Ent> = (0..l).map(|k| Ent::Opaque(format!("@{k}"))).collect();
            let mut ps = Vec::new();
            for a in targs.iter() {
                let tm = quote(&self.e.g, l, a);
                if self.is_type(&tm) || matches!(force(&self.e.g, a.clone()), Val::Neutral(..) | Val::TyCon(..)) {
                    if let Ok(s) = self.sort_of(&env, &tm) {
                        ps.push(s);
                    }
                }
            }
            // Then those of the class it is read from, through its clauses.
            let mut through = Some(ps);
            for (con, k) in path {
                let class = self.e.g.cons[con.0 as usize].ty;
                through = through.filter(|_| self.over_types(class)).and_then(|ps| self.clause_sorts(class, k, &ps)).map(|(_, ps)| ps);
            }
            if through.as_deref() == Some(args) {
                let n = self.ctx_src.len();
                let tm = quote(&self.e.g, n, &r);
                let env: Vec<Ent> = (0..n).map(|k| Ent::Opaque(format!("@{k}"))).collect();
                found = self.sort_of(&env, &tm).ok();
                break;
            }
        }
        self.in_assoc_rep = false;
        found
    }

    /// A type-valued field's sort, in a datatype's declaration: a class's
    /// type at the class's parameter (#133), or a sort of its own.
    fn type_field_sort(&mut self, c: ConId, i: usize, env: &[Ent]) -> Sort {
        let f = &self.e.g.cons[c.0 as usize].fields[i];
        if f.0.starts_with('$') {
            let n = self.e.g.arity_ty(self.e.g.cons[c.0 as usize].ty);
            let ps: Vec<Sort> = env.iter().take(n).filter_map(|e| if let Ent::Ty(p, _, _) = e { Some(p.clone()) } else { None }).collect();
            if n > 0 && ps.len() == n {
                return self.assoc_sort(c, i, ps);
            }
        }
        self.sorts.insert("field".into(), 0);
        Sort::Unin("field".into(), vec![])
    }

    fn ty_sort(&mut self, env: &[Ent], id: TyId, args: &[Tm]) -> Tx<Sort> {
        let e = self.e;
        let wk = &e.g.well_known;
        // An action run exactly once is an action (§8.4).
        let id = if Some(id) == wk.io_once { wk.io.unwrap_or(id) } else { id };
        // A size is a count (§5.3): code can only compare it.
        if Some(id) == wk.size {
            self.sorts.insert(SIZE.into(), 0);
            return Ok(Sort::Size);
        }
        if Some(id) == wk.int {
            return Ok(Sort::Int);
        }
        if Some(id) == wk.bool_ty {
            return Ok(Sort::Bool);
        }
        if Some(id) == wk.string {
            return Ok(Sort::Str);
        }
        if Some(id) == wk.array {
            let a = args.first().ok_or(Outside::Phrase("an array without its element type"))?;
            return Ok(Sort::Seq(Box::new(self.sort_of(env, a)?)));
        }
        if self.is_bag(id) {
            let a = args.first().ok_or(Outside::Phrase("a bag without its element type"))?;
            return Ok(Sort::Bag(Box::new(self.sort_of(env, a)?)));
        }
        // Only type parameters (of kind `Type`) become sort parameters,
        // and the types of the classes of its header's clauses, at the
        // dictionaries given (`header_dict`).
        let params = self.e.g.tys[id.0 as usize].params.clone();
        let mut sargs = Vec::new();
        for (k, (_, pty)) in params.iter().enumerate() {
            if self.is_type(pty) {
                let a = args.get(k).ok_or(Outside::Phrase("a partially applied type"))?;
                sargs.push(self.sort_of(env, a)?);
            }
        }
        for (k, (_, pty)) in params.iter().enumerate() {
            let Some((dty, ords, m)) = self.header_dict(id, k) else { continue };
            let dict = args.get(k).ok_or(Outside::Phrase("a type without its clause's dictionary"))?;
            let (_, class_args) = pty.spine_cloned();
            let Some(&c) = self.e.g.tys[dty.0 as usize].ctors.first() else { continue };
            for i in 0..m {
                let d = self.assoc_def_of(c, i).ok_or(Outside::Phrase("a class's type without its definition"))?;
                // `C.T a… dict`, its arguments the type's at the class's.
                let mut t = Tm::Def(d);
                for a in &class_args {
                    let Tm::Var(v) = a else { return out("a clause on a type that isn't a parameter") };
                    let arg = args.get(k - 1 - v).cloned().ok_or(Outside::Phrase("a partially applied type"))?;
                    t = Tm::App(std::rc::Rc::new(t), std::rc::Rc::new(arg), crate::core::Icit::Expl, crate::core::Mult::Zero, crate::core::Pos::NONE);
                }
                t = Tm::App(std::rc::Rc::new(t), std::rc::Rc::new(dict.clone()), crate::core::Icit::Impl, crate::core::Mult::Zero, crate::core::Pos::NONE);
                // One that holds this type again is named: its sort would be
                // over this one, and so without end.
                if self.growth.by_class(id) {
                    let at = ords.iter().map(|o| sargs[*o].clone()).collect::<Vec<_>>();
                    let name = format!("{}'", self.class_type_name(c, i));
                    self.sorts.insert(name.clone(), at.len());
                    self.name_class = Some(Sort::Unin(name, at));
                }
                let s = self.sort_of(env, &t);
                self.name_class = None;
                sargs.push(s?);
            }
        }
        self.sort_at(id, sargs)
    }

    /// Type `id`'s sort, given its type parameters' sorts (those of kind
    /// `Type`, in order).
    fn sort_at(&mut self, id: TyId, sargs: Vec<Sort>) -> Tx<Sort> {
        let ti = &self.e.g.tys[id.0 as usize];
        // Z3 knows nothing about an opaque type's values, which can only
        // prove less.
        if self.opaque(id) {
            let name = format!("{}.{}", ti.module, ti.name);
            self.sorts.insert(name.clone(), sargs.len());
            return Ok(Sort::Unin(name, sargs));
        }
        let sargs = self.with_dict_types(id, sargs);
        let n = sargs.len();
        if let std::collections::btree_map::Entry::Vacant(e) = self.datatypes.entry(id) {
            e.insert(n);
            // Register the field types' datatypes too.
            self.datatype_decl(id)?;
        }
        Ok(self.data(id, sargs))
    }

    /// A class's dictionary's datatype takes its class's types' sorts as
    /// parameters after its type parameters' (#209): `(Seq s E)`, where `E`
    /// is `Seq.Elem s`'s sort, so where a type equation makes `Seq.Elem s`
    /// a `U8` its functions' fields have `Int` elements.
    fn with_dict_types(&mut self, id: TyId, mut sargs: Vec<Sort>) -> Vec<Sort> {
        let Some(&c) = self.e.g.tys[id.0 as usize].ctors.first() else { return sargs };
        let m = self.dict_types(c);
        let ps = sargs.clone();
        for i in 0..m {
            let s = self.assoc_sort(c, i, ps.clone());
            sargs.push(s);
        }
        sargs
    }

    /// How many of a class's types its dictionary's constructor `c` keeps
    /// (its first fields); 0 for any other constructor.
    fn dict_types(&self, c: ConId) -> usize {
        let n = self.e.g.cons[c.0 as usize].fields.len();
        (0..n).take_while(|&k| self.e.g.is_dict_type_field(c, k)).count()
    }

    /// How many type parameters the class of dictionary constructor `c`
    /// has: its dictionary's sort's first arguments (its types' follow).
    fn class_params(&self, c: ConId) -> usize {
        let ty = self.e.g.cons[c.0 as usize].ty;
        self.e.g.tys[ty.0 as usize].params.iter().filter(|(_, t)| self.is_type(t)).count()
    }

    /// The sort of a class's type, field `i` of a dictionary of sort
    /// `Data(_, sargs)`: its parameter there.
    /// The definition of a class's type: field `i` of its dictionary's
    /// constructor `c` (`Seq.Elem` for `Seq`'s first).
    fn assoc_def_of(&self, c: ConId, i: usize) -> Option<crate::core::DefId> {
        (0..self.e.g.defs.len()).map(|d| crate::core::DefId(d as u32)).find(|d| self.e.g.assoc_def(*d).is_some_and(|(c2, i2, _)| c2 == c && i2 == i))
    }

    fn dict_field_sort(&mut self, c: ConId, i: usize, sargs: &[Sort]) -> Sort {
        let ty = self.e.g.cons[c.0 as usize].ty;
        let n = self.e.g.tys[ty.0 as usize].params.iter().filter(|(_, t)| self.is_type(t)).count();
        match sargs.get(n + i) {
            Some(s) if self.dict_types(c) > i => match self.by_class.get(s).cloned() {
                Some((env, t)) => self.sort_of(&env, &t).unwrap_or_else(|_| s.clone()),
                None => s.clone(),
            },
            _ => self.assoc_sort(c, i, sargs[..n.min(sargs.len())].to_vec()),
        }
    }

    /// Whether type `id` is no datatype to Z3: one without constructors, or
    /// a class's dictionary with a function that has no sort (one of types).
    fn opaque(&mut self, id: TyId) -> bool {
        self.e.g.tys[id.0 as usize].ctors.is_empty() || (self.e.class_defs.contains_key(&id) && self.computed_fields(id))
    }

    /// Does a constructor of `id` have a field whose type, as declared, has
    /// no sort (`HELD`)?
    fn computed_fields(&mut self, id: TyId) -> bool {
        if let Some(r) = self.computed.get(&id) {
            return *r;
        }
        // Assume not while looking, for recursive types.
        self.computed.insert(id, false);
        let env = self.decl_env(id);
        let saved = (self.sorts.clone(), self.datatypes.clone());
        let mut r = false;
        for c in self.e.g.tys[id.0 as usize].ctors.clone() {
            let fields = self.e.g.cons[c.0 as usize].fields.clone();
            let mut env = env.clone();
            for (k, f) in fields.iter().enumerate() {
                if self.is_type(&f.3) {
                    let s = self.type_field_sort(c, k, &env);
                    env.push(Ent::Ty(s, None, Bound::Widest));
                    continue;
                }
                match self.sort_of(&env, &f.3) {
                    Ok(s) => env.push(Ent::Term(String::new(), s)),
                    Err(_) => {
                        r = true;
                        break;
                    }
                }
            }
        }
        // Looking may have registered sorts; keep only what the query needs.
        (self.sorts, self.datatypes) = saved;
        self.computed.insert(id, r);
        r
    }

    /// The parameter environment of a datatype declaration: type parameters
    /// are the sort variables `T0, T1, …`; value parameters are opaque.
    fn decl_env(&mut self, id: TyId) -> Vec<Ent> {
        let n = self.sort_params(id);
        let sargs: Vec<Sort> = (0..n).map(|k| Sort::Unin(format!("T{k}"), vec![])).collect();
        self.sort_env(id, &sargs)
    }

    /// How many sorts type `id`'s declaration is over: its type parameters'
    /// and its header's dictionaries' types' (`header_dict`), and for a
    /// class's dictionary, its class's types'.
    fn sort_params(&self, id: TyId) -> usize {
        let params = &self.e.g.tys[id.0 as usize].params;
        let n = params.iter().filter(|(_, t)| self.is_type(t)).count();
        n + (0..params.len()).filter_map(|k| self.header_dict(id, k)).map(|(_, _, m)| m).sum::<usize>()
    }

    /// Parameter `k` of type `id`, when it is the dictionary of a class
    /// clause in its header (`record Split s : Seq s`) whose class has
    /// types (`Seq.Elem`): the dictionary's type, the sort index of each
    /// of the class's arguments (each one of the type's parameters), and
    /// how many types the class has. The type's sort takes their sorts as
    /// parameters after its type parameters', so a field of the class's
    /// type (`sep~(Seq.Elem s -> Bool)`) has a sort.
    fn header_dict(&self, id: TyId, k: usize) -> Option<(TyId, Vec<usize>, usize)> {
        if !self.e.g.is_ty_dict(id, k) {
            return None;
        }
        let params = &self.e.g.tys[id.0 as usize].params;
        let (h, args) = params[k].1.spine_cloned();
        let dty = match h {
            Tm::TyCon(d) => *d,
            _ => return None,
        };
        let m = self.e.g.tys[dty.0 as usize].ctors.first().map_or(0, |c| self.dict_types(*c));
        if m == 0 {
            return None;
        }
        let mut ords = Vec::new();
        for a in &args {
            let Tm::Var(i) = a else { return None };
            let j = k.checked_sub(1 + i)?;
            if !self.is_type(&params[j].1) {
                return None;
            }
            ords.push(params[..j].iter().filter(|(_, t)| self.is_type(t)).count());
        }
        Some((dty, ords, m))
    }

    /// The SMT fields of a constructor at the sorts its datatype is used at
    /// (`sort_env`): (field index, sort), skipping type-valued fields. The
    /// parametric datatypes and tuples inside them are kept (`inst_sorts`):
    /// a field's sort is the datatype's, with the arguments put in, which Z3
    /// doesn't write for itself (a dictionary's `s -> (s, s)`). A class's
    /// dictionary's field making a clause's dictionary (§9.8) is a stand-in
    /// (`made_clause`).
    fn con_fields(&mut self, c: ConId, env: &[Ent]) -> Tx<Vec<(usize, Sort)>> {
        self.con_fields_as(c, env, false)
    }

    /// `con_fields`, with a field making a clause's dictionary at its own
    /// sort where `made` (what reading it gives).
    fn con_fields_as(&mut self, c: ConId, env: &[Ent], made: bool) -> Tx<Vec<(usize, Sort)>> {
        let fs = self.decl_fields_as(c, env, made)?;
        fn instances(e: &Elab, s: &Sort, out_: &mut BTreeSet<Sort>) {
            match s {
                Sort::Data(t, xs) => {
                    // A nested type's is looked into where the query does.
                    if !xs.is_empty() && !grow::growth(e).nested(e, *t) {
                        out_.insert(s.clone());
                    }
                    xs.iter().for_each(|x| instances(e, x, out_));
                }
                Sort::Unin(_, xs) => xs.iter().for_each(|x| instances(e, x, out_)),
                Sort::Seq(x) | Sort::Bag(x) => instances(e, x, out_),
                Sort::Fun(p, r) => {
                    instances(e, p, out_);
                    instances(e, r, out_);
                }
                Sort::Int | Sort::Bool | Sort::Str | Sort::Size => {}
            }
        }
        for (_, s) in &fs {
            instances(self.e, s, &mut self.inst_sorts);
        }
        Ok(fs)
    }

    /// The SMT fields of a constructor: (field index, sort), skipping
    /// type-valued fields. In a datatype's declaration (`decl_env`), or
    /// through `con_fields`.
    fn decl_fields(&mut self, c: ConId, env: &[Ent]) -> Tx<Vec<(usize, Sort)>> {
        self.decl_fields_as(c, env, false)
    }

    /// `decl_fields`, with a field making a clause's dictionary at its own
    /// sort where `made`.
    fn decl_fields_as(&mut self, c: ConId, env: &[Ent], made: bool) -> Tx<Vec<(usize, Sort)>> {
        let fields = self.e.g.cons[c.0 as usize].fields.clone();
        let mut env = env.to_vec();
        let mut out_ = Vec::new();
        for (k, f) in fields.iter().enumerate() {
            match &f.3 {
                ty if self.is_type(ty) => {
                    let s = self.type_field_sort(c, k, &env);
                    env.push(Ent::Ty(s, None, Bound::Widest));
                }
                _ if !made && self.made_clause(c, k) => {
                    let unit = self.sort_of(&[], &crate::core::unit_ty_tm(&self.e.g))?;
                    out_.push((k, unit.clone()));
                    env.push(Ent::Term(String::new(), unit));
                }
                ty => {
                    let s = match self.sort_of(&env, ty) {
                        Ok(s) => s,
                        Err(_) if !self.e.class_defs.contains_key(&self.e.g.cons[c.0 as usize].ty) => {
                            self.sorts.insert(HELD.into(), 0);
                            held_sort()
                        }
                        Err(why) => return Err(why),
                    };
                    out_.push((k, s.clone()));
                    env.push(Ent::Term(String::new(), s));
                }
            }
        }
        Ok(out_)
    }

    /// Field `k` of constructor `c`, read as `sel` of sort `fs`, where the
    /// constructor's type's arguments and the fields before it are `at`
    /// (values over a scope): its term, sort and type. A `HELD` one is read
    /// at the sort of its type there; outside the fragment where that has
    /// none, or `at` isn't known.
    fn field_read(&mut self, at: Option<(&[Ent], &[Val])>, c: ConId, k: usize, sel: String, fs: &Sort) -> Tx<(String, Sort)> {
        if !is_held(fs) {
            return Ok((sel, fs.clone()));
        }
        let (env, vals) = at.ok_or(Outside::Phrase(VALUE_TYPE))?;
        let g = &self.e.g;
        let ty = quote(g, env.len(), &eval(g, &crate::core::Env::from(vals.to_vec()), &g.cons[c.0 as usize].fields[k].3));
        let s = self.sort_of(env, &ty)?;
        let read = self.held(&s).0;
        Ok((format!("({read} {sel})"), s))
    }

    /// The function reading a `HELD` value at sort `s`, and the one writing
    /// a value of `s` as one.
    fn held(&mut self, s: &Sort) -> (String, String) {
        let r = s.render(self.e);
        let (read, write) = (sym(&format!("held as {r}")), sym(&format!("hold {r}")));
        let h = sym(HELD);
        self.sorts.insert(HELD.into(), 0);
        self.funs.entry(read.clone()).or_insert_with(|| format!("(declare-fun {read} ({h}) {r})"));
        self.funs.entry(write.clone()).or_insert_with(|| format!("(declare-fun {write} ({r}) {h})"));
        (read, write)
    }

    /// The value `t` of sort `s` as a `HELD` one: read back, it is `t`. A
    /// function isn't written: two that agree where they are used are
    /// equal, and Z3's needn't be (§7.3 *Function equality*); nor are there
    /// as many values of any sort as functions of it.
    fn hold(&mut self, t: &str, s: &Sort) -> Tx<String> {
        if self.holds_fun(s) || self.holds_bag(s) {
            return out("a function or a bag in a field whose type is computed");
        }
        let (read, write) = self.held(s);
        if let Some(sel) = t.strip_prefix(&format!("({read} ")).and_then(|r| r.strip_suffix(')')) {
            if first_term(sel) == sel {
                return Ok(sel.to_string());
            }
        }
        let h = format!("({write} {t})");
        if self.in_def {
            let v = "|held.x|";
            self.axioms.insert(
                write.clone(),
                format!("(forall (({v} {})) (! (= ({read} ({write} {v})) {v}) :pattern (({write} {v}))))", s.render(self.e)),
            );
        } else if self.first_met(&h) {
            self.asserts.push(format!("(= ({read} {h}) {t})"));
        }
        Ok(h)
    }

    fn holds_bag(&mut self, s: &Sort) -> bool {
        match s {
            Sort::Bag(_) => true,
            Sort::Seq(x) => self.holds_bag(x),
            Sort::Data(_, xs) | Sort::Unin(_, xs) => xs.iter().any(|x| self.holds_bag(x)),
            Sort::Fun(..) | Sort::Int | Sort::Bool | Sort::Str | Sort::Size => false,
        }
    }

    /// Whether values of sort `s` have a field that is `HELD`.
    fn has_held(&mut self, s: &Sort) -> bool {
        matches!(s, Sort::Data(id, _) if self.computed_fields(*id))
    }

    /// Keep the type of `t`, whose term is `x` of sort `s`, where a field
    /// of it can be read only at its type (`HELD`).
    fn keep_type(&mut self, env: &[Ent], t: &Tm, x: &str, s: &Sort) {
        if self.has_held(s) && !self.term_tys.contains_key(x) {
            if let Some(ty) = self.type_of(env, t) {
                self.term_tys.insert(x.to_string(), ty);
            }
        }
    }

    /// Is field `k` of constructor `c` a class's dictionary's field making
    /// the dictionary of a clause on one of its class's types (§9.8)? Its
    /// sort may be the class's own at other types (`Seq Piece` in `Seq`),
    /// which no datatype can hold: Z3 would make ever larger instances of
    /// it. So the datatype holds a stand-in, and reading it is a function
    /// of the dictionary, uninterpreted.
    fn made_clause(&self, c: ConId, k: usize) -> bool {
        let ty = self.e.g.cons[c.0 as usize].ty;
        self.e.class_defs.get(&ty).is_some_and(|cd| cd.clauses.iter().any(|(_, _, f)| *f == k) || cd.supers.iter().any(|(_, _, f)| *f == k))
    }

    /// The class of the clause whose dictionary class `class`'s makes in
    /// field `k`, and the sorts of the types it is at, given the holder's
    /// sort's arguments (its parameters of kind `Type`, then its types'
    /// where it has them): those of its parameters a clause on them names
    /// (#1272), or its type's that the clause is on.
    fn clause_sorts(&mut self, class: TyId, k: usize, sargs: &[Sort]) -> Option<(TyId, Vec<Sort>)> {
        let cd = self.e.class_defs.get(&class)?;
        if let Some((t, d, _)) = cd.clauses.iter().find(|(_, _, f)| *f == k).copied() {
            let con = *self.e.g.tys[class.0 as usize].ctors.first()?;
            if !self.over_types(class) || sargs.len() < self.class_params(con) {
                return None;
            }
            return Some((d, vec![self.dict_field_sort(con, t, sargs)]));
        }
        let (d, ps, _) = cd.supers.iter().find(|(_, _, f)| *f == k)?.clone();
        let cparams = &self.e.g.tys[class.0 as usize].params;
        let typed: Vec<usize> = (0..cparams.len()).filter(|j| self.is_type(&cparams[*j].1)).collect();
        let mut dargs = Vec::new();
        for (j, (_, pty)) in self.e.g.tys[d.0 as usize].params.iter().enumerate() {
            if self.is_type(pty) {
                let at = ps.get(j).and_then(|p| typed.iter().position(|t| t == p))?;
                dargs.push(sargs.get(at)?.clone());
            }
        }
        Some((d, dargs))
    }

    /// The sort of the dictionary a clause of class `class` holds, in field
    /// `k` (`clause_sorts`).
    fn clause_sort(&mut self, class: TyId, k: usize, sargs: &[Sort]) -> Tx<Option<Sort>> {
        let Some((d, dargs)) = self.clause_sorts(class, k, sargs) else { return Ok(None) };
        Ok(Some(self.sort_at(d, dargs)?))
    }

    fn datatype_decl(&mut self, id: TyId) -> Tx<()> {
        let env = self.decl_env(id);
        for c in self.e.g.tys[id.0 as usize].ctors.clone() {
            self.decl_fields(c, &env)?;
        }
        Ok(())
    }

    /// The declaration of the datatype of sort `s`: a nested type's where
    /// the query looks into it, and none otherwise.
    fn head_of(&self, s: &Sort) -> Option<Head> {
        match s {
            Sort::Data(id, _) if !self.nested(*id) => Some(Head::Data(*id)),
            Sort::Data(id, args) if self.inst_sorts.contains(s) => Some(Head::At(*id, args.clone())),
            _ => None,
        }
    }

    /// The declarations `s` needs.
    fn heads_in(&self, s: &Sort, out_: &mut BTreeSet<Head>) {
        match s {
            Sort::Data(id, args) => {
                out_.extend(self.head_of(s));
                // A nested type's instance is a sort without arguments.
                if !self.nested(*id) {
                    args.iter().for_each(|a| self.heads_in(a, out_));
                }
            }
            Sort::Unin(_, xs) => xs.iter().for_each(|a| self.heads_in(a, out_)),
            Sort::Fun(p, r) => {
                self.heads_in(p, out_);
                self.heads_in(r, out_);
            }
            Sort::Seq(x) | Sort::Bag(x) => self.heads_in(x, out_),
            Sort::Int | Sort::Bool | Sort::Str | Sort::Size => {}
        }
    }

    fn sort_decls(&mut self) -> Tx<Vec<String>> {
        // Each datatype's constructors' field sorts, to find those Z3 would
        // reject as not well-founded (`base_sym`).
        let mut fields_of: BTreeMap<Head, Vec<Vec<Sort>>> = BTreeMap::new();
        // Each declaration: (head, body, the heads its fields mention).
        let mut decls: BTreeMap<Head, (String, String, BTreeSet<Head>)> = BTreeMap::new();
        let mut heads: Vec<(Head, usize)> = self.datatypes.iter().filter(|(id, _)| !self.nested(**id)).map(|(id, n)| (Head::Data(*id), *n)).collect();
        // A nested type is a datatype at each instance the query looks into,
        // whose fields' sorts may be instances it doesn't: Z3 knows nothing
        // of those but which values are equal.
        heads.extend(self.inst_sorts.iter().filter_map(|s| self.head_of(s)).filter(|h| matches!(h, Head::At(..))).map(|h| (h, 0)));
        for (h, n) in heads {
            let (id, env) = match &h {
                Head::Data(id) => (*id, self.decl_env(*id)),
                Head::At(id, args) => (*id, self.sort_env(*id, args)),
            };
            let at = match &h {
                Head::Data(_) => String::new(),
                Head::At(_, args) => at_sorts(self.e, args),
            };
            let mut ctors = Vec::new();
            let mut deps = BTreeSet::new();
            let mut sorts = Vec::new();
            for c in self.e.g.tys[id.0 as usize].ctors.clone() {
                let fs = self.decl_fields(c, &env)?;
                fs.iter().for_each(|(_, s)| self.heads_in(s, &mut deps));
                sorts.push(fs.iter().map(|(_, s)| s.clone()).collect());
                let con = with_suffix(&con_sym(self.e, c), &at);
                self.con_sorts.insert(con.trim_matches('|').to_string(), (c, fs.clone()));
                let fields: Vec<String> =
                    fs.iter().map(|(k, s)| format!("({} {})", with_suffix(&sel_sym(self.e, c, *k), &at), s.render(self.e))).collect();
                ctors.push(if fields.is_empty() { format!("({con})") } else { format!("({con} {})", fields.join(" ")) });
            }
            fields_of.insert(h.clone(), sorts);
            // The body without its closing parentheses: a stand-in
            // constructor may be added. Its fields name its parameters as
            // sorts (`Sort::Unin`), so they are spelled as `sym` does.
            let ps: Vec<String> = (0..n).map(|k| sym(&format!("T{k}"))).collect();
            let body = if n == 0 {
                format!("({}", ctors.join(" "))
            } else {
                format!("(par ({}) ({}", ps.join(" "), ctors.join(" "))
            };
            let name = match &h {
                Head::Data(id) => ty_sym(self.e, *id),
                Head::At(id, args) => sym(&nested_name(self.e, *id, args)),
            };
            decls.insert(h, (format!("({name} {n})"), body, deps));
        }
        let looked_into: HashSet<String> = decls.keys().filter_map(|h| if let Head::At(id, args) = h { Some(nested_name(self.e, *id, args)) } else { None }).collect();
        let mut out_: Vec<String> =
            self
                .sorts
                .iter()
                .filter(|(name, _)| !looked_into.contains(*name))
                .map(|(name, n)| match name.as_str() {
                    SIZE => format!("(declare-datatypes (({} 0)) ((({} ({} Int) ({} Int)))))", sym(SIZE), sym(SIZE_MK), sym(SIZE_SEL[0]), sym(SIZE_SEL[1])),
                    _ => format!("(declare-sort {} {n})", sym(name)),
                })
                .collect();
        // Does a sort have a value Z3 can see without the group's datatypes
        // whose bases aren't known yet? Z3 takes a datatype declared earlier
        // as having values, and doesn't look through an array (`Seq`, `Bag`,
        // a function) for one.
        let based = |b: &Self, s: &Sort, group: &[Head], known: &BTreeSet<Head>| -> bool {
            match s {
                Sort::Data(..) => b.head_of(s).is_none_or(|h| !group.contains(&h) || known.contains(&h)),
                Sort::Seq(_) | Sort::Bag(_) | Sort::Fun(..) => {
                    let mut m = BTreeSet::new();
                    b.heads_in(s, &mut m);
                    !m.iter().any(|h| group.contains(h))
                }
                _ => true,
            }
        };
        // Z3 rejects a group whose members use a sibling at other parameters
        // (`List (Tuple2 String Json)` beside `Json`), so declare each strongly
        // connected group on its own, dependencies first.
        let keys: Vec<Head> = decls.keys().cloned().collect();
        let reach = |from: Head| -> BTreeSet<Head> {
            let mut seen = BTreeSet::new();
            let mut stack = vec![from];
            while let Some(h) = stack.pop() {
                for d in decls.get(&h).map(|x| x.2.clone()).unwrap_or_default() {
                    if decls.contains_key(&d) && seen.insert(d.clone()) {
                        stack.push(d);
                    }
                }
            }
            seen
        };
        let reaches: BTreeMap<Head, BTreeSet<Head>> = keys.iter().map(|k| (k.clone(), reach(k.clone()))).collect();
        let mut done: BTreeSet<Head> = BTreeSet::new();
        while done.len() < keys.len() {
            // A group whose dependencies outside itself are all declared.
            let mut progressed = false;
            for k in &keys {
                if done.contains(k) {
                    continue;
                }
                let group: Vec<Head> = keys
                    .iter()
                    .filter(|&j| j == k || (reaches[k].contains(j) && reaches[j].contains(k)))
                    .cloned()
                    .collect();
                let ready = reaches[k].iter().all(|d| done.contains(d) || group.contains(d));
                if !ready {
                    continue;
                }
                let mut known: BTreeSet<Head> = BTreeSet::new();
                loop {
                    let more: Vec<Head> = group
                        .iter()
                        .filter(|h| !known.contains(*h))
                        .filter(|h| fields_of[*h].iter().any(|fs| fs.iter().all(|s| based(self, s, &group, &known))))
                        .cloned()
                        .collect();
                    if more.is_empty() {
                        break;
                    }
                    known.extend(more);
                }
                let heads: Vec<&str> = group.iter().map(|h| decls[h].0.as_str()).collect();
                let mut bodies = Vec::new();
                for h in &group {
                    let body = &decls[h].1;
                    let close = if body.starts_with("(par ") { "))" } else { ")" };
                    bodies.push(if known.contains(h) {
                        format!("{body}{close}")
                    } else {
                        self.based.insert(h.clone());
                        format!("{body} ({}){close}", h.base(self.e))
                    });
                }
                out_.push(format!("(declare-datatypes ({}) ({}))", heads.join(" "), bodies.join(" ")));
                done.extend(group);
                progressed = true;
            }
            if !progressed {
                return out("cyclic datatype declarations");
            }
        }
        Ok(out_)
    }

    // ── terms ───────────────────────────────────────────────────────────────

    fn local(&mut self, lvl: usize) -> Tx<Ent> {
        if let Some(Some(e)) = self.ctx.get(lvl) {
            return Ok(e.clone());
        }
        // A program local's facts hold everywhere, wherever it is first met
        // (a reflected body, a quantified axiom's guard).
        let saved = std::mem::replace(&mut self.in_def, false);
        let saved_path = std::mem::take(&mut self.path);
        let r = self.apart(|b| b.declare_local(lvl));
        self.path = saved_path;
        self.in_def = saved;
        r
    }

    /// `v`, a value over the obligation's first `l` locals, quoted with
    /// each value one of them holds as that local (`lets`).
    fn quote_ctx(&self, l: usize, v: &Val) -> Tm {
        crate::core::quote_by(&self.e.g, l, v, &self.lets)
    }

    /// `f`, a translation of its own (a local's facts, a definition, a
    /// constructor's invariants, a membership predicate's facts, over their
    /// own variables), run where a lambda's or a definition's calls are
    /// being gathered (`lam_posts`, `body_posts`): its calls are not theirs.
    fn apart<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.lam_posts.take();
        let saved_body = self.body_posts.take();
        let r = f(self);
        self.lam_posts = saved;
        self.body_posts = saved_body;
        r
    }

    /// The local `lvl` (or past the context, the goal's `forall`
    /// variable) as a counterexample names it: as the rest of the
    /// diagnostic does (the facts in scope), so two locals of one name are
    /// told apart when it is filed (§6 rule 8).
    fn shown_name(&self, lvl: usize) -> crate::core::Text {
        match &self.names {
            Some(names) if lvl < names.names.len() => crate::core::show_marked(&self.e.g, names, &Tm::Var(names.names.len() - 1 - lvl)),
            _ => self.ctx_src.get(lvl).map_or_else(crate::core::Text::new, |l| crate::core::local_named(l.name)),
        }
    }

    /// `local`'s work: declare the local `lvl`, with its facts.
    fn declare_local(&mut self, lvl: usize) -> Tx<Ent> {
        if self.lets.holds(lvl) {
            return self.define_let(lvl);
        }
        let src = self.ctx_src.clone();
        let l = src.get(lvl).expect("a local in scope");
        let env: Vec<Ent> = (0..lvl).map(|k| Ent::Opaque(format!("@{k}"))).collect();
        let ty = force(&self.e.g, l.ty.clone());
        let name = sym(&format!("{}#{lvl}", l.name));
        let ent = match &ty {
            Val::Univ(_) => {
                let s = format!("{}#{lvl}", l.name);
                self.sorts.insert(s.clone(), 0);
                Ent::Ty(Sort::Unin(s.clone(), vec![]), Some(s), Bound::Exact)
            }
            Val::Pi(..) if self.is_kind(&quote(&self.e.g, lvl, &ty)) => {
                // A type constructor variable (M25).
                Ent::TyVar(format!("{}#{lvl}", l.name))
            }
            Val::Pi(..) => {
                // A local function: a function value (#630), so it can be
                // passed on as it is.
                let tyt = self.quote_ctx(lvl, &ty);
                let s = self.sort_of(&env, &tyt)?;
                self.consts.push(format!("(declare-const {name} {})", s.render(self.e)));
                // Declared, so known from here on: its specification is over
                // all the locals, and may mention it (a precondition's
                // dictionary is applied to every local in scope, #210).
                self.ctx[lvl] = Some(Ent::Term(name.clone(), s.clone()));
                // Its refinements may mention later locals (#102): its
                // specification is over all of them.
                let (at, spec) = match &l.refined {
                    Some(r) => (self.ctx_src.len(), self.quote_ctx(self.ctx_src.len(), r)),
                    None => (lvl, tyt),
                };
                self.fun_tys.insert(name.clone(), (at, spec));
                self.fun_axiom(&name, at);
                if !l.name.starts_with('$') && !l.name.starts_with('_') {
                    self.shown.push((name.clone(), self.shown_name(lvl), s.clone()));
                    self.shown_tys.insert(name.clone(), Typed { env: Rc::new(env.clone()), ty: l.ty.clone() });
                }
                Ent::Term(name.clone(), s)
            }
            _ => {
                let tyt = self.quote_ctx(lvl, &ty);
                let s = self.sort_of(&env, &tyt)?;
                self.consts.push(format!("(declare-const {name} {})", s.render(self.e)));
                let nat = self.is_nat_val(l.ty).then(|| format!("(>= {name} 0)"));
                self.asserts.extend(nat.clone());
                // What its type says beyond the sort: a refinement alias's
                // predicates (`U8`), its parts' and fields' (`(Char,
                // (stop~Nat, k < stop))`, `Parsed Members …`), its
                // constructor's invariants (#505).
                let raw = self.quote_ctx(lvl, l.ty);
                let facts = self.value_terms(&env, &raw, &name, &s);
                self.asserts.extend(facts.into_iter().filter(|t| Some(t) != nat.as_ref()));
                if let Sort::Data(..) = &s {
                    self.real_values.push((name.clone(), s.clone(), Vec::new()));
                }
                if self.has_held(&s) {
                    self.term_tys.insert(name.clone(), Typed { env: Rc::new(env.clone()), ty: l.ty.clone() });
                }
                if !l.name.starts_with('$') && !l.name.starts_with('_') {
                    self.shown.push((name.clone(), self.shown_name(lvl), s.clone()));
                    self.shown_tys.insert(name.clone(), Typed { env: Rc::new(env.clone()), ty: l.ty.clone() });
                    if s == Sort::Str {
                        self.string_vars.push(name.clone());
                    }
                    if let Val::TyCon(id, args) = self.force_type(l.ty.clone()) {
                        let byte = checkers_rt::array::Layout::U8 as u8;
                        if Some(id) == self.e.g.well_known.array
                            && args.first().is_none_or(|a| crate::core::layout_of(&self.e.g, a) != Ok(byte))
                        {
                            self.array_vars.push(name.clone());
                        }
                    }
                }
                Ent::Term(name.clone(), s)
            }
        };
        self.ctx[lvl] = Some(ent.clone());
        // A `let`-bound local equals its value.
        if let (Some(def), Ent::Term(n, s)) = (&l.def, &ent) {
            let tm = self.quote_ctx(lvl, def);
            if let Ok((v, vs)) = self.term_ctx(lvl, &tm) {
                // Not a value with a type error (§7.3).
                if self.expect(&vs, s).is_ok() {
                    self.asserts.push(format!("(= {n} {v})"));
                }
            }
        }
        Ok(ent)
    }

    /// A `let`-bound local holding a value (`lets`): its value, named once
    /// (`define-fun` with no parameters, which Z3 expands where the name is
    /// used, so the query means what it would with the value written at
    /// each use, and is as long as the program's chain of `let`s). A value
    /// outside the fragment makes each use of the local outside it too,
    /// as the value written there would.
    fn define_let(&mut self, lvl: usize) -> Tx<Ent> {
        if let Some(why) = self.lets_outside.get(&lvl) {
            return Err(why.clone());
        }
        let src = self.ctx_src.clone();
        let l = src.get(lvl).expect("a local in scope");
        let def = l.def.as_ref().expect("a held local is defined");
        let tm = self.quote_ctx(lvl, def);
        match self.term_ctx(lvl, &tm) {
            Ok((v, vs)) => {
                let name = sym(&format!("{}#{lvl}", l.name));
                self.consts.push(format!("(define-fun {name} () {} {v})", vs.render(self.e)));
                self.let_values.insert(name.trim_matches('|').to_string(), v);
                let ent = Ent::Term(name, vs);
                self.ctx[lvl] = Some(ent.clone());
                Ok(ent)
            }
            Err(why) => {
                self.lets_outside.insert(lvl, why.clone());
                Err(why)
            }
        }
    }

    /// `text` and the values of the `let`s it names (`define_let`), and of
    /// those they name: what it says with each name read as its value, for
    /// looking at what it mentions.
    fn with_let_values(&self, text: &str) -> String {
        let mut out = text.to_string();
        let mut seen: HashSet<&str> = HashSet::new();
        let mut todo: Vec<&str> = symbols(text).collect();
        while let Some(n) = todo.pop() {
            if let Some((name, v)) = self.let_values.get_key_value(n) {
                if seen.insert(name) {
                    out.push('\n');
                    out.push_str(v);
                    todo.extend(symbols(v));
                }
            }
        }
        out
    }

    /// The prelude's `valid_utf8`, applied to `t` (bytes): its term.
    fn valid_utf8(&mut self, t: &str) -> Option<String> {
        let g = &self.e.g;
        let d = g.defs.iter().position(|d| &*d.module == "std.string" && &*d.name == "valid_utf8")?;
        let env = vec![Ent::Term(t.to_string(), Sort::Seq(Box::new(Sort::Int)))];
        let tm = Tm::App(Rc::new(Tm::Def(DefId(d as u32))), Rc::new(Tm::Var(0)), crate::core::Icit::Expl, Mult::Many, crate::core::Pos::NONE);
        let of = match self.term(&env, &tm) {
            Ok((ft, Sort::Bool)) => ft,
            _ => return None,
        };
        Some(of)
    }

    /// Whether the bytes of a literal are UTF-8, which `valid_utf8` says of
    /// it: the prover knows nothing else of that builtin (#170).
    fn literal_utf8(&mut self, b: &[u8]) {
        let lit = smt_bytes(b);
        if !self.in_def && !self.fact_seen.insert(format!("utf8 {lit}")) {
            return;
        }
        if let Some(f) = self.valid_utf8(&lit) {
            let fact = if std::str::from_utf8(b).is_ok() { f } else { format!("(not {f})") };
            // In a definition, a fact of its own beside it.
            if self.in_def {
                self.axioms.insert(format!("utf8 {lit}"), fact);
            } else {
                self.asserts.push(fact);
            }
        }
    }

    /// A call `f a…` of a local function whose type is refined (#580): where
    /// its preconditions hold at the arguments, its postconditions hold at
    /// the result.
    /// `ats` are the explicit arguments' terms and sorts, as the call has them.
    fn fun_post_facts(&mut self, args: &[(Tm, Mult)], ats: &[(String, Sort)], name: &str, app: &str, rs: &Sort) {
        let Some((lvl, ty)) = self.fun_tys.get(name).cloned() else { return };
        let mut inner: Vec<Ent> = (0..lvl).map(|k| Ent::Opaque(format!("@{k}"))).collect();
        let mut pres = Vec::new();
        let mut t = ty;
        let mut ats = ats.iter();
        for (_, m) in args {
            let Tm::Pi(_, _, _, dom, cod, _) = t else { return };
            if *m == Mult::Zero {
                inner.push(Ent::Opaque("type argument".into()));
            } else {
                let Some((at, s)) = ats.next().cloned() else { return };
                pres.extend(self.domain_terms(&inner, &dom, &at, &s));
                inner.push(Ent::Term(at, s));
            }
            t = (*cod).clone();
        }
        let posts = self.value_terms(&inner, &t, app, rs);
        if posts.is_empty() {
            return;
        }
        let post = if posts.len() == 1 { posts[0].clone() } else { format!("(and {})", posts.join(" ")) };
        self.reached_facts(vec![implies(&pres, post)]);
    }

    /// A local function of a refined type (#580) is so at every argument, not
    /// only at the calls written: where its preconditions hold, its
    /// postconditions hold, for each application Z3 makes (unfolding `map f`,
    /// #630): its membership (`fun_terms`). A pattern-guarded axiom, like
    /// `nat_axiom`'s.
    fn fun_axiom(&mut self, name: &str, lvl: usize) {
        let Some((_, ty)) = self.fun_tys.get(name).cloned() else { return };
        let inner: Vec<Ent> = (0..lvl).map(|k| Ent::Opaque(format!("@{k}"))).collect();
        let fact = self.fun_terms(&inner, &ty, name, Some(&mut Vec::new()));
        // After the function's own declaration, so among the facts.
        self.asserts.extend(fact);
    }

    /// What a function `x` of type `ty` is as a member of its type (§7.3):
    /// applied to values of its parameters' types where its preconditions
    /// hold, it gives a value of its result type where its postconditions
    /// hold (`Int -> Nat`, `x~Int -> r~Int, r > x`). One fact, quantified
    /// over the arguments and guarded by the application, so Z3 has it at
    /// each application it makes: of a parameter, of a function held in a
    /// field, an option or a list. `None` where it says nothing. `inside` as
    /// for `type_terms`, of the result.
    fn fun_terms(&mut self, env: &[Ent], ty: &Tm, x: &str, inside: Option<&mut Vec<String>>) -> Option<String> {
        // Its terms are over the fact's bound variables: facts about them
        // (`Seq.size x0` is a `Nat`) can't be stated outside it (#210).
        let saved = std::mem::replace(&mut self.in_def, true);
        let r = self.fun_terms_in(env, ty, x, inside);
        self.in_def = saved;
        r
    }

    fn fun_terms_in(&mut self, env: &[Ent], ty: &Tm, x: &str, inside: Option<&mut Vec<String>>) -> Option<String> {
        let d = self.binder_mark();
        let mut inner = env.to_vec();
        let mut pres = Vec::new();
        let mut vars = Vec::new();
        let mut t = ty.clone();
        loop {
            let Tm::Pi(_, m, _, dom, cod, _) = self.type_shape(&inner, &t) else { break };
            if m == Mult::Zero {
                inner.push(Ent::Opaque("type argument".into()));
            } else {
                let v = format!("|all{d}.{}|", vars.len());
                let at = self.sort_of(&inner, &dom).ok().and_then(|s| Some((self.guard_terms(&inner, &dom, &v, &s)?, s)));
                let Some((at, s)) = at else {
                    self.gap = true;
                    return None;
                };
                pres.extend(at);
                vars.push((v.clone(), s.clone()));
                inner.push(Ent::Term(v, s));
            }
            t = (*cod).clone();
        }
        let rs = match self.sort_of(&inner, &t) {
            Ok(rs) if !vars.is_empty() => rs,
            _ => {
                self.gap = true;
                return None;
            }
        };
        let mut app = x.to_string();
        for (v, _) in &vars {
            app = format!("(select {app} {v})");
        }
        let posts = self.type_terms(&inner, &t, &app, &rs, inside, true);
        if posts.is_empty() {
            return None;
        }
        // The pattern is the application, with each part of `x` Z3 can't
        // have in a pattern a variable of the fact equal to it.
        let xs = vars.iter().rev().fold(rs.render(self.e), |r, (_, s)| format!("(Array {} {r})", s.render(self.e)));
        let (mut pat, parts) = self.pattern_of(env, x, &xs, |k| format!("|all{d}.{}|", vars.len() + k));
        for (v, _) in &vars {
            pat = format!("(select {pat} {v})");
        }
        let mut binds: Vec<String> = vars.iter().map(|(v, s)| format!("({v} {})", s.render(self.e))).collect();
        let pres: Vec<String> = parts.iter().map(|(z, _, u)| format!("(= {z} {u})")).chain(pres).collect();
        binds.extend(parts.into_iter().map(|(z, s, _)| format!("({z} {s})")));
        let conj = |xs: &[String]| if xs.len() == 1 { xs[0].clone() } else { format!("(and {})", xs.join(" ")) };
        let body = if pres.is_empty() { conj(&posts) } else { format!("(=> {} {})", conj(&pres), conj(&posts)) };
        Some(name_binders(&format!("(forall ({}) (! {body} :pattern ({pat})))", binds.join(" ")), &d))
    }

    /// `x` (of sort `xs`, rendered) as part of a quantifier's pattern: each
    /// part of it Z3 can't have in a pattern (`patternable`: an `ite`, a
    /// connective, as in a function value restricted to its domain,
    /// `restrict_fun`) a fresh variable `var(k)`, the fact's to bind,
    /// with its sort and the part it stands for, to be equal to it. Z3 drops
    /// a pattern holding one, and the fact would no longer be used where it
    /// is meant to be: a part with a sort of its own is made a variable, so
    /// the pattern still matches the application it is of, and its fact
    /// holds where the variable is that part.
    fn pattern_of(&mut self, env: &[Ent], x: &str, xs: &str, var: impl Fn(usize) -> String) -> (String, Vec<PatternPart>) {
        let Some(sx) = super::parse_sx(x).pop() else { return (x.to_string(), Vec::new()) };
        if patternable(&sx) {
            return (x.to_string(), Vec::new());
        }
        let mut parts = Vec::new();
        let pat = match self.pattern_parts(env, &sx, &var, &mut parts) {
            Some(p) => p,
            None => pattern_var(&sx, xs.to_string(), &var, &mut parts),
        };
        (super::print_sx(&pat), parts)
    }

    /// `pattern_of` below the top: `x` with its parts Z3 can't have in a
    /// pattern each a variable, or None where `x` is such a part whose sort
    /// isn't known here (its application, then, is the variable instead).
    fn pattern_parts(&mut self, env: &[Ent], x: &Sx, var: &dyn Fn(usize) -> String, parts: &mut Vec<PatternPart>) -> Option<Sx> {
        if patternable(x) {
            return Some(x.clone());
        }
        let Sx::List(items) = x else { return None };
        // An application of a symbol Z3 takes in a pattern: its arguments.
        let opens = match items.first() {
            Some(Sx::Atom(h)) => !PATTERN_REFUSED.contains(&h.as_str()) && !["lambda", "forall", "exists", "let", "!"].contains(&h.as_str()),
            Some(Sx::List(_)) => true,
            None => false,
        };
        if !opens {
            return None;
        }
        let mut out = vec![items[0].clone()];
        for a in &items[1..] {
            let p = match self.pattern_parts(env, a, var, parts) {
                Some(p) => p,
                None => {
                    let s = self.text_sort(env, a)?;
                    pattern_var(a, s, var, parts)
                }
            };
            out.push(p);
        }
        Some(Sx::List(out))
    }

    /// The sort of the term `x` (rendered), where it is known from the
    /// term alone, the values in scope `env`, the symbols declared and the
    /// lambdas written: the sort of a part of a pattern Z3 can't have
    /// (`pattern_of`).
    fn text_sort(&self, env: &[Ent], x: &Sx) -> Option<String> {
        let text = super::print_sx(x);
        for e in env.iter().rev() {
            if let Ent::Term(t, s) = e {
                if *t == text {
                    return Some(s.render(self.e));
                }
            }
        }
        if let Some(s) = self.lam_sorts.get(&text) {
            return Some(s.clone());
        }
        let declared = |f: &str| -> Option<String> {
            // `(declare-fun f (…) S)`, `(define-fun f (…) S …)`.
            let d = self.funs.get(f)?;
            match super::parse_sx(d).pop()? {
                Sx::List(items) if items.len() >= 4 => Some(super::print_sx(&items[3])),
                _ => None,
            }
        };
        let items = match x {
            Sx::Atom(a) if a.bytes().all(|b| b.is_ascii_digit()) => return Some("Int".into()),
            Sx::Atom(a) if a == "true" || a == "false" => return Some("Bool".into()),
            Sx::Atom(a) => return declared(a),
            Sx::List(items) => items,
        };
        match items.first()? {
            Sx::Atom(h) => match h.as_str() {
                "ite" => items.get(2).and_then(|t| self.text_sort(env, t)).or_else(|| items.get(3).and_then(|e| self.text_sort(env, e))),
                "and" | "or" | "not" | "=>" | "xor" | "=" | "distinct" | "<" | "<=" | ">" | ">=" | "forall" | "exists" => Some("Bool".into()),
                "+" | "-" | "*" | "div" | "mod" | "abs" | "seq.len" => Some("Int".into()),
                "as" => items.get(2).map(super::print_sx),
                "select" => match super::parse_sx(&self.text_sort(env, items.get(1)?)?).pop()? {
                    Sx::List(a) if a.len() == 3 && matches!(&a[0], Sx::Atom(h) if h == "Array") => Some(super::print_sx(&a[2])),
                    _ => None,
                },
                f => declared(f),
            },
            // `((as const S) v)`.
            Sx::List(h) => match &h[..] {
                [Sx::Atom(a), _, s] if a == "as" => Some(super::print_sx(s)),
                _ => None,
            },
        }
    }

    /// The membership predicate of a function type `ty` (sort `xs`, §7.3)
    /// applied to `x`: `(p x a…)`, where `a…` are the values the type
    /// mentions (`n` in `Int -> r~Int, r > n`). Defined by an axiom at its
    /// applications as what `fun_terms` says, so a guard on it is a term
    /// with no quantifier, which can be written in a `lambda`. `Some(None)`
    /// where its type says nothing of it (`Int -> Int`); `None` where the
    /// type mentions what a definition can't name.
    fn fun_pred(&mut self, env: &[Ent], ty: &Tm, x: &str, xs: &Sort) -> Option<Option<String>> {
        let (env, ty) = &self.named_once(env, ty);
        let order = mentioned(ty, 0);
        // The type with its free variables numbered in order, each with
        // what it is: a type's sort, a value's sort (a parameter), or a
        // known function.
        let mut parts = Vec::new();
        let mut params: Vec<(usize, String, Sort)> = Vec::new();
        for &i in &order {
            match self.resolve(env, i).ok()? {
                e @ Ent::Ty(..) => parts.push(format!("type {}", self.ent_key(&e)?)),
                Ent::Term(t, s) => {
                    parts.push(format!("value {}", s.render(self.e)));
                    params.push((i, t, s));
                }
                Ent::Known(k) => parts.push(format!("known {k}")),
                _ => return None,
            }
        }
        let at = crate::core::rename_free(ty, 0, &|i| order.iter().position(|&j| j == i).unwrap_or(i));
        let key = format!("{}{parts:?}{}", self.tm_text(&at)?, xs.render(self.e));
        let name = {
            use std::hash::{Hash, Hasher};
            let mut h = std::collections::hash_map::DefaultHasher::new();
            key.hash(&mut h);
            format!("|fun-in#{:016x}|", h.finish())
        };
        let app = |name: &str| {
            let mut a = format!("({name} {x}");
            for (_, t, _) in &params {
                a.push(' ');
                a.push_str(t);
            }
            a + ")"
        };
        if self.funs.contains_key(&name) {
            return Some(Some(app(&name)));
        }
        if self.fun_quiet.contains(&key) {
            return Some(None);
        }
        // Its definition: over a function and the values, bound.
        let f = "|fun-in.f|";
        let mut inner = env.to_vec();
        let mut binds = vec![format!("({f} {})", xs.render(self.e))];
        let mut head = format!("({name} {f}");
        for (k, (i, _, s)) in params.iter().enumerate() {
            let v = format!("|fun-in.a{k}|");
            let at = inner.len() - 1 - i;
            inner[at] = Ent::Term(v.clone(), s.clone());
            binds.push(format!("({v} {})", s.render(self.e)));
            head.push(' ');
            head.push_str(&v);
        }
        head.push(')');
        let decl = {
            let sorts: Vec<String> = std::iter::once(xs).chain(params.iter().map(|p| &p.2)).map(|s| s.render(self.e)).collect();
            format!("(declare-fun {name} ({}) Bool)", sorts.join(" "))
        };
        self.funs.insert(name.clone(), decl);
        // A translation of its own: its calls are not those of a lambda
        // it is used in.
        let in_guard = std::mem::replace(&mut self.in_lambda_guard, false);
        let gap = std::mem::replace(&mut self.gap, false);
        let body = self.apart(|b| b.fun_terms(&inner, ty, f, None));
        let left = std::mem::replace(&mut self.gap, gap);
        self.in_lambda_guard = in_guard;
        // Where something its type says is left out, what is said follows
        // from membership, and not the other way.
        match body {
            Some(body) => {
                let is = if left { "=>" } else { "=" };
                self.axioms.insert(name.clone(), format!("(forall ({}) (! ({is} {head} {body}) :pattern ({head})))", binds.join(" ")));
            }
            None if left => {}
            None => {
                self.funs.remove(&name);
                self.fun_quiet.insert(key);
                return Some(None);
            }
        }
        Some(Some(app(&name)))
    }

    /// What a value `x` of type `ty` (sort `xs`) satisfies beyond its sort
    /// (#554, #576): a `Nat` is non-negative, a refinement alias's predicates
    /// hold, and so do those of its parts and fields, nested: a tuple's
    /// parts, and a datatype's fields at their declared types, with the
    /// type's arguments put in (`Pair Nat (j~Nat, i <= j)`, `Parsed Members
    /// …`), each constructor's under its tester, with its invariants (#505).
    /// As facts to assume of a value the program has.
    fn value_terms(&mut self, env: &[Ent], ty: &Tm, x: &str, xs: &Sort) -> Vec<String> {
        self.type_terms(env, ty, x, xs, Some(&mut Vec::new()), true)
    }

    /// `value_terms` of `x`'s parts and fields only, not of `x` itself: a
    /// call's result, whose own refinement its postconditions give.
    fn part_terms(&mut self, env: &[Ent], ty: &Tm, x: &str, xs: &Sort) -> Vec<String> {
        self.type_terms(env, ty, x, xs, Some(&mut Vec::new()), false)
    }

    /// `value_terms` without looking inside datatypes: what a value must
    /// satisfy to be in the type, as a guard (a `forall`'s variables, a
    /// function value's arguments), where Z3 must show it of the values it
    /// picks.
    fn domain_terms(&mut self, env: &[Ent], ty: &Tm, x: &str, xs: &Sort) -> Vec<String> {
        self.type_terms(env, ty, x, xs, None, true)
    }

    /// `domain_terms` as the guard of a fact assumed of every value of a
    /// sort: all that being of the type `ty` says of `x`. `None` where some
    /// of it is outside the fragment: the fact would then be assumed of
    /// values that aren't of the type, of which it may be false.
    fn guard_terms(&mut self, env: &[Ent], ty: &Tm, x: &str, xs: &Sort) -> Option<Vec<String>> {
        let gap = std::mem::replace(&mut self.gap, false);
        let terms = self.domain_terms(env, ty, x, xs);
        let left = std::mem::replace(&mut self.gap, gap);
        (!left).then_some(terms)
    }

    /// `value_terms`, and `domain_terms` without `inside`. `inside` holds the
    /// datatypes being looked into: a field of one of them again (a list's
    /// tail, of the same type as the list) is not, so the facts stay finite,
    /// and nor is one `DATA_DEPTH` datatypes deep (a value deeper has its
    /// facts where the program names it, by a pattern or a field). Without
    /// `top`, only what is said of the parts.
    fn type_terms(&mut self, env: &[Ent], ty: &Tm, x: &str, xs: &Sort, inside: Option<&mut Vec<String>>, top: bool) -> Vec<String> {
        let mut out = Vec::new();
        let ty = if has_meta(ty) { self.zonk(env.len(), ty) } else { ty.clone() };
        // A type parameter at an instance: the type a known dictionary says
        // it is; else which type of its sort it is isn't known, so what
        // every type of that sort says.
        if let Some((env, ty)) = self.at_bounds(env, &ty) {
            return self.type_terms(&env, &ty, x, xs, inside, top);
        }
        if let Tm::Var(i) = &ty {
            match self.resolve(env, *i) {
                Ok(Ent::Ty(_, _, Bound::Every)) => return out,
                Ok(Ent::Ty(s, _, _)) => match self.widest(&s) {
                    Widest::Every => {}
                    Widest::Type(ty, env) => return self.type_terms(&env, &ty, x, xs, inside, top),
                    Widest::Unknown => self.gap = true,
                },
                _ => {}
            }
        }
        // A function is a member of its type where its applications are:
        // the same fact of a parameter (`fun_axiom`) and of a function held
        // in a value.
        // As a guard in a `lambda` (`restrict_fun`), where Z3 can't have a
        // quantifier, that fact is its type's membership predicate
        // (`fun_pred`).
        if matches!(xs, Sort::Fun(..)) {
            if top {
                if inside.is_none() && self.in_lambda_guard && !self.in_dom_body {
                    if let Some(p) = self.fun_pred(env, &ty, x, xs) {
                        out.extend(p);
                        return out;
                    }
                }
                out.extend(self.fun_terms(env, &ty, x, inside));
            }
            return out;
        }
        // A class's type at a known instance is the instance's, refinements
        // and all (#190), and so is the type a function computes.
        let ty = match ty.head() {
            Tm::Def(d) if !self.e.alias_preds.contains_key(d) => {
                let n = env.len();
                let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
                let v = eval(&self.e.g, &vars, &ty);
                match crate::core::class_type_at(&self.e.g, &v) {
                    Some(v) => quote(&self.e.g, n, &v),
                    None => quote(&self.e.g, n, &self.reduced(&v)),
                }
            }
            _ => ty,
        };
        // `Nat` is also the alias `n~Int, n >= 0`: each term once.
        let add = |out: &mut Vec<String>, ts: Vec<String>| {
            for t in ts {
                if !out.contains(&t) {
                    out.push(t);
                }
            }
        };
        // A class's type at a dictionary in scope: its declared predicates
        // hold of every value of it (#176), a call's result too.
        let ts = self.class_type_terms(env, &ty, x, xs);
        add(&mut out, ts);
        if top {
            if self.is_nat_tm(&ty) {
                out.push(format!("(>= {x} 0)"));
            }
            if *xs == Sort::Size {
                let (p, n) = size_split(x);
                out.push(format!("(>= {p} 0)"));
                out.push(format!("(>= {n} 0)"));
            }
            if matches!(xs, Sort::Unin(..)) && !self.is_widest(env, &ty, xs) {
                self.gap = true;
            }
            if let Some(p) = self.member_pred(xs) {
                if inside.is_none() && !self.in_dom_body {
                    self.dom_guards.insert(p.clone());
                }
                out.push(format!("({p} {x})"));
            }
            let ts = self.alias_terms(env, &ty, x, xs);
            add(&mut out, ts);
            // A bag counts finitely many values, none a negative number of
            // times: it is some list's (§7.3). Of a value the program has,
            // not as a guard, where it would be an existential.
            if let (Sort::Bag(es), Some(_), false) = (xs, inside.as_ref(), self.in_def) {
                if let Ok(t) = self.bag_list(es, x) {
                    out.push(t);
                }
            }
        }
        // Its shape: through the aliases it is written with.
        let shape = match ty.head() {
            Tm::Def(_) => {
                let n = env.len();
                let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
                quote(&self.e.g, n, &force(&self.e.g, eval(&self.e.g, &vars, &ty)))
            }
            _ => ty,
        };
        // A string is an array of characters (§7.3).
        if let (Tm::TyCon(id) | Tm::TyConApp(id, _), Sort::Str) = (shape.head(), xs) {
            if let (true, Some(chars)) = (Some(*id) == self.e.g.well_known.string, self.chars_ty()) {
                // That each is one is not left out of a counterexample's
                // query, to be asked again (`elements`): a counterexample's
                // strings are chosen of characters (`mod::realized`).
                let saved = (std::mem::take(&mut self.elements), self.elements_left);
                let ts = self.type_terms(env, &chars, x, &Sort::Seq(Box::new(Sort::Int)), inside, true);
                (self.elements, self.elements_left) = saved;
                add(&mut out, ts);
                return out;
            }
        }
        // An array's elements are members of their type, however many.
        if let (Some(_), Sort::Seq(es)) = (self.array_elem(&shape), xs) {
            if inside.as_ref().is_none_or(|i| i.is_empty()) {
                if let Some((p, vs)) = self.dom_pred(env, &shape, DomOf::Array(es), xs) {
                    if inside.is_none() && !self.in_dom_body {
                        self.dom_guards.insert(p.clone());
                    }
                    out.push(format!("({p} {x}{vs})"));
                }
            }
        }
        // A bag's values are members of their type, those it counts at
        // least once (§7.3). Unlike an array's element, which has its
        // type's facts where it is read, a value counted has them only
        // through the predicate, so it is kept where no guard uses it.
        if let (Some(_), Sort::Bag(es)) = (self.bag_elem(&shape), xs) {
            if inside.as_ref().is_none_or(|i| i.is_empty()) {
                if let Some((p, vs)) = self.dom_pred(env, &shape, DomOf::Bag(es), xs) {
                    if !self.in_dom_body {
                        self.dom_guards.insert(p.clone());
                    }
                    out.push(format!("({p} {x}{vs})"));
                }
            }
        }
        match (&shape, xs) {
            // A plain product's fields (§14), however deeply they nest: it
            // says nothing of its own, so it is no datatype `DATA_DEPTH`
            // counts (a tuple's parts, §9.5).
            (Tm::TyConApp(id, ts), Sort::Data(sid, ss)) if sid == id && self.e.g.plain_con(*id).is_some() && ts.len() == ss.len() => {
                let mut inside = inside;
                let c = self.e.g.plain_con(*id).expect("a plain product");
                for (k, p) in self.e.g.plain_params(c).into_iter().enumerate() {
                    let part = format!("({} {x})", self.sel_at(c, k, sargs_of(xs)));
                    let terms = self.type_terms(env, &ts[p], &part, &ss[p], inside.as_deref_mut(), true);
                    add(&mut out, terms);
                }
            }
            (_, Sort::Data(id, sargs)) => {
                // Its parts are members of their types, however deep (a
                // list's every element): what a guard asks, and what a
                // value the program names has.
                if inside.as_ref().is_none_or(|i| i.is_empty()) {
                    if let Some((p, vs)) = self.dom_pred(env, &shape, DomOf::Data(*id, sargs), xs) {
                        if inside.is_none() && !self.in_dom_body {
                            self.dom_guards.insert(p.clone());
                        }
                        out.push(format!("({p} {x}{vs})"));
                    }
                }
                if let Some(inside) = inside {
                    // The type, the same at any depth of locals.
                    let n = env.len();
                    let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
                    let key = format!("{:?}", quote(&self.e.g, 1 << 20, &eval(&self.e.g, &vars, &shape)));
                    if !inside.contains(&key) && inside.len() < DATA_DEPTH {
                        inside.push(key);
                        let ts = self.field_terms(env, &shape, x, *id, sargs, Some(inside));
                        inside.pop();
                        add(&mut out, ts);
                    }
                }
            }
            // An array's elements have the element type's refinement at
            // every index (§7.3), not only where the goal indexes it: an
            // element a reflected body reaches (`xs[i]` in generic code at
            // `U8`) is one too. A quantified fact, instantiated where Z3 has
            // an element, given only for a counterexample (`with_elements`).
            // Not as a guard (`domain_terms`), where it would be an
            // existential, nor in a definition's axiom, whose terms are its
            // bound variables.
            (_, Sort::Seq(es)) if self.array_elem(&shape).is_some() && inside.is_some() && !self.in_def && pattern_term(x) => {
                let ety = self.array_elem(&shape);
                if let (Some(ety), Some(&n)) = (ety.as_ref(), self.lengths.get(x)) {
                    out.push(format!("(= (seq.len {x}) {n})"));
                    let mut inside = inside;
                    for k in 0..n {
                        let ts = self.type_terms(env, ety, &format!("(seq.nth {x} {k})"), es, inside.as_deref_mut(), true);
                        add(&mut out, ts);
                    }
                } else if let Some(ety) = ety.as_ref() {
                    // Its own index, for an array of arrays.
                    let k = format!("|@k{}|", x.matches("|@k").count());
                    let at = format!("(seq.nth {x} {k})");
                    let ts = self.type_terms(env, ety, &at, es, inside, true);
                    if !ts.is_empty() {
                        if self.elements {
                            // One of an array of arrays, at an index that
                            // is the outer fact's, isn't a term of its own.
                            if !x.contains("|@k") {
                                self.element_arrays.insert(x.to_string());
                            }
                            let body = if ts.len() == 1 { ts[0].clone() } else { format!("(and {})", ts.join(" ")) };
                            out.push(format!("(forall (({k} Int)) (! (=> (and (<= 0 {k}) (< {k} (seq.len {x}))) {body}) :pattern ({at})))"));
                        } else {
                            self.elements_left = true;
                        }
                    }
                }
            }
            _ => {}
        }
        out
    }

    /// The fields of `x`, of datatype `ty` (`id` at sorts `sargs`): for each
    /// constructor, what its fields' types say of them and its invariants,
    /// under its tester unless it is the only one. A field's type is the
    /// declared one with `ty`'s arguments (types and values) and the fields
    /// before it put in, by evaluation, so nothing is captured.
    fn field_terms(&mut self, env: &[Ent], ty: &Tm, x: &str, id: TyId, sargs: &[Sort], mut inside: Option<&mut Vec<String>>) -> Vec<String> {
        let (h, mut args) = ty.spine_cloned();
        match h {
            Tm::TyConApp(i, v) if *i == id => {
                let mut all = v.clone();
                all.extend(args);
                args = all;
            }
            Tm::TyCon(i) if *i == id => {}
            _ => {
                self.gap = true;
                return Vec::new();
            }
        }
        if args.len() != self.e.g.tys[id.0 as usize].params.len() {
            self.gap = true;
            return Vec::new();
        }
        let ctors = self.e.g.tys[id.0 as usize].ctors.clone();
        let mut out = Vec::new();
        for &c in &ctors {
            // Its fields are there where the value is built by it. The query
            // looks into the value only if something is said of them.
            let of = Sort::Data(id, sargs.to_vec());
            let looked = self.inst_sorts.contains(&of);
            let at: Vec<String> = if ctors.len() == 1 { Vec::new() } else { vec![format!("({} {x})", self.tester_at(c, sargs))] };
            if !looked {
                self.inst_sorts.remove(&of);
            }
            let said = self.asserts.len() + self.posts.len();
            let facts = self.reached_under(&at, |b| b.con_terms(env, &args, x, None, id, sargs, c, inside.as_deref_mut()));
            self.gap |= facts.is_none();
            let mut facts = facts.unwrap_or_default();
            if !at.is_empty() && !(facts.is_empty() && said == self.asserts.len() + self.posts.len()) {
                self.inst_sorts.insert(of);
            }
            if facts.is_empty() {
                continue;
            }
            let all = if facts.len() == 1 { facts.pop().unwrap() } else { format!("(and {})", facts.join(" ")) };
            if ctors.len() != 1 {
                self.inst_sorts.insert(Sort::Data(id, sargs.to_vec()));
            }
            out.push(if ctors.len() == 1 { all } else { format!("(=> ({} {x}) {all})", self.tester_at(c, sargs)) });
        }
        out
    }

    /// What the constructor `c`'s fields' types and its invariants say of a
    /// value `x` built by it, the type's arguments `args` put in: of its
    /// fields read by selectors, or, given `fields`, of those terms (a
    /// constructor application's arguments). `None` where its fields have
    /// no sorts.
    #[allow(clippy::too_many_arguments)]
    fn con_terms(
        &mut self,
        env: &[Ent],
        args: &[Tm],
        x: &str,
        fields_at: Option<Vec<String>>,
        id: TyId,
        sargs: &[Sort],
        c: ConId,
        mut inside: Option<&mut Vec<String>>,
    ) -> Option<Vec<String>> {
        let n = env.len();
        let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
        let params: Vec<Val> = args.iter().map(|a| eval(&self.e.g, &vars, a)).collect();
        let senv = self.sort_env(id, sargs);
        let fs = self.con_fields(c, &senv).ok()?;
        let fields = self.e.g.cons[c.0 as usize].fields.clone();
        let mut ext = env.to_vec();
        let mut vals = params;
        let mut facts: Vec<String> = Vec::new();
        let mut at = fields_at.into_iter().flatten();
        for (k, f) in fields.iter().enumerate() {
            match fs.iter().find(|(i, _)| *i == k) {
                Some((_, fsort)) => {
                    let sel = match at.next() {
                        Some(t) => t,
                        None => format!("({} {x})", self.sel_at(c, k, sargs)),
                    };
                    let fty = quote(&self.e.g, n + k, &eval(&self.e.g, &crate::core::Env::from(vals.clone()), &f.3));
                    match self.field_read(Some((&ext, &vals)), c, k, sel.clone(), fsort) {
                        Ok((x, xs)) => {
                            // Read at its type's sort, it is what was written.
                            if is_held(fsort) && !self.holds_fun(&xs) && !self.holds_bag(&xs) {
                                let write = self.held(&xs).1;
                                facts.push(format!("(= ({write} {x}) {sel})"));
                            }
                            for t in self.type_terms(&ext, &fty, &x, &xs, inside.as_deref_mut(), true) {
                                if !facts.contains(&t) {
                                    facts.push(t);
                                }
                            }
                            ext.push(Ent::Term(x, xs));
                        }
                        Err(_) => {
                            self.gap = true;
                            ext.push(Ent::Opaque(VALUE_TYPE.into()));
                        }
                    }
                }
                None => {
                    let s = self.type_field_sort(c, k, &senv);
                    ext.push(Ent::Ty(s, None, Bound::Widest));
                }
            }
            vals.push(Val::var(n + k));
        }
        // Invariants may mention the type's value parameters
        // (`stop <= len src`).
        let vals = crate::core::Env::from(vals);
        for inv in self.e.con_invs.get(&c).cloned().unwrap_or_default() {
            let tm = quote(&self.e.g, n + fields.len(), &eval(&self.e.g, &vals, &inv.tm));
            let saved = self.in_def;
            self.in_def = true;
            match self.apart(|b| b.term(&ext, &tm)) {
                Ok((t, Sort::Bool)) if !facts.contains(&t) => facts.push(t),
                Ok((_, Sort::Bool)) => {}
                _ => self.gap = true,
            }
            self.in_def = saved;
        }
        Some(facts)
    }

    /// The type `ty`'s result at the arguments `args` (over `env`), when its
    /// parameter types aren't computed from them (#662): its parameters,
    /// types and values, put in by evaluation.
    fn result_type_at(&self, n: usize, ty: &Tm, args: &[(Tm, Mult)]) -> Option<Tm> {
        let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
        let mut v = eval(&self.e.g, &crate::core::Env::new(), ty);
        for (a, _) in args {
            match force(&self.e.g, v) {
                Val::Pi(_, _, _, _, c, _) => v = crate::core::apply_closure(&self.e.g, &c, eval(&self.e.g, &vars, a)),
                _ => return None,
            }
        }
        Some(quote(&self.e.g, n, &v))
    }

    /// The base of the type `ty`'s result at the arguments `args` (over
    /// `env`): the result type as declared, its aliases unfolded, with the
    /// arguments put in. The predicates of the declared aliases are the
    /// callee's postconditions; what the base's own type says is not, where
    /// it is a type parameter (`r~a` at a `Digit`): the call's type gives it
    /// too (#916). `None` where its parameter types are computed.
    fn result_base_at(&self, n: usize, ty: &Tm, args: &[(Tm, Mult)]) -> Option<Tm> {
        let g = &self.e.g;
        let mut v = eval(g, &crate::core::Env::new(), ty);
        for k in 0..args.len() {
            match force(g, v) {
                Val::Pi(_, _, _, _, c, _) => v = crate::core::apply_closure(g, &c, Val::var(k)),
                _ => return None,
            }
        }
        let base = quote(g, args.len(), &force(g, v));
        let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
        let at = args.iter().map(|(a, _)| eval(g, &vars, a)).collect::<crate::core::Env>();
        Some(quote(g, n, &eval(g, &at, &base)))
    }

    /// What a value `x` of type `ty` satisfies at the top, beyond its sort
    /// and not of its parts: a `Nat` is non-negative, a refinement alias's
    /// predicates hold.
    fn top_terms(&mut self, env: &[Ent], ty: &Tm, x: &str, xs: &Sort) -> Vec<String> {
        let mut out = Vec::new();
        if matches!(xs, Sort::Fun(..)) {
            return out;
        }
        let ty = if has_meta(ty) { self.zonk(env.len(), ty) } else { ty.clone() };
        if self.is_nat_tm(&ty) {
            out.push(format!("(>= {x} 0)"));
        }
        out.extend(self.alias_terms(env, &ty, x, xs));
        out
    }

    /// Whether values of sort `s` hold a function anywhere `==` looks: a
    /// function, a tuple's part, a datatype's field.
    fn holds_fun(&mut self, s: &Sort) -> bool {
        let mut seen = Vec::new();
        self.holds_fun_in(s, &mut seen)
    }

    fn holds_fun_in(&mut self, s: &Sort, seen: &mut Vec<Sort>) -> bool {
        match s {
            Sort::Fun(..) => true,
            Sort::Seq(x) | Sort::Bag(x) => self.holds_fun_in(x, seen),
            Sort::Data(id, sargs) => {
                if seen.contains(s) {
                    return false;
                }
                seen.push(s.clone());
                if sargs.iter().any(|x| self.holds_fun_in(x, seen)) {
                    return true;
                }
                // What a nested type's fields hold, at every instance they
                // reach, is what its declaration's do, or its arguments.
                if self.nested(*id) {
                    return self.declares_fun(*id, &mut HashSet::new());
                }
                let senv = self.sort_env(*id, sargs);
                let ctors = self.e.g.tys[id.0 as usize].ctors.clone();
                for c in ctors {
                    let Ok(fs) = self.con_fields(c, &senv) else { return true };
                    if fs.iter().any(|(_, f)| self.holds_fun_in(f, seen)) {
                        return true;
                    }
                }
                false
            }
            Sort::Int | Sort::Bool | Sort::Str | Sort::Size | Sort::Unin(..) => false,
        }
    }

    /// Whether a field of type `id`'s, or of a type's they hold, is
    /// declared to hold a function.
    fn declares_fun(&mut self, id: TyId, seen: &mut HashSet<TyId>) -> bool {
        fn held(s: &Sort, out: &mut Vec<TyId>) -> bool {
            match s {
                Sort::Fun(..) => true,
                Sort::Seq(x) | Sort::Bag(x) => held(x, out),
                Sort::Data(id, xs) => {
                    out.push(*id);
                    xs.iter().any(|x| held(x, out))
                }
                Sort::Int | Sort::Bool | Sort::Str | Sort::Size | Sort::Unin(..) => false,
            }
        }
        if !seen.insert(id) {
            return false;
        }
        let env = self.decl_env(id);
        for c in self.e.g.tys[id.0 as usize].ctors.clone() {
            let Ok(fs) = self.decl_fields(c, &env) else { return true };
            let mut ids = Vec::new();
            if fs.iter().any(|(_, s)| held(s, &mut ids)) || ids.into_iter().any(|id| self.declares_fun(id, seen)) {
                return true;
            }
        }
        false
    }

    /// A value of sort `s`, the same in every query: what a function value
    /// gives outside its domain (`restrict`).
    fn dflt(&mut self, s: &Sort) -> String {
        match s {
            Sort::Int => "0".into(),
            Sort::Size => format!("({} 0 0)", sym(SIZE_MK)),
            Sort::Bool => "false".into(),
            Sort::Str | Sort::Seq(_) => format!("(as seq.empty {})", s.render(self.e)),
            Sort::Bag(_) => format!("((as const {}) 0)", s.render(self.e)),
            Sort::Fun(_, r) => {
                let d = self.dflt(r);
                format!("((as const {}) {d})", s.render(self.e))
            }
            Sort::Data(..) | Sort::Unin(..) => {
                let r = s.render(self.e);
                let n = sym(&format!("dflt#{r}"));
                self.funs.entry(n.clone()).or_insert_with(|| format!("(declare-fun {n} () {r})"));
                n
            }
        }
    }

    /// The value `x` (sort `s`) of type `ty` (over `env`) as a value of
    /// that type (§7.3): a function is equal to another where they agree
    /// at every value of its parameter's type, so it is written as giving
    /// `dflt` outside them, and `==` on values holding functions compares
    /// them so. Its parts too: a tuple's, a datatype's fields. `x` itself
    /// where it holds no function, or none with a domain smaller than its
    /// sort.
    fn restrict(&mut self, env: &[Ent], ty: &Tm, x: &str, s: &Sort) -> Tx<String> {
        if !self.holds_fun(s) {
            return Ok(x.to_string());
        }
        let ty = if has_meta(ty) { self.zonk(env.len(), ty) } else { ty.clone() };
        let shape = self.type_shape(env, &ty);
        match (&shape, s) {
            (Tm::Pi(..), Sort::Fun(..)) => self.restrict_fun(env, &shape, x, s),
            (_, Sort::Data(id, sargs)) => self.restrict_data(env, &shape, x, *id, sargs, s),
            // An array's elements, each restricted.
            (Tm::TyConApp(id, targs), Sort::Seq(es)) if Some(*id) == self.e.g.well_known.array && targs.len() == 1 => {
                let d = self.binder_mark();
                let v = format!("|lam{d}.0|");
                let saved = std::mem::replace(&mut self.in_def, true);
                let r = self.restrict(env, &targs[0], &v, es);
                self.in_def = saved;
                let r = r?;
                if r == v {
                    return Ok(x.to_string());
                }
                let e = es.render(self.e);
                let lam = self.lambda_written(name_binders(&format!("(lambda (({v} {e})) {r})"), &d), format!("(Array {e} {e})"));
                Ok(format!("(seq.map {lam} {x})"))
            }
            _ => out("a comparison of values holding functions of a type the prover can't take apart"),
        }
    }

    /// `ty` through the aliases it is written with.
    fn type_shape(&mut self, env: &[Ent], ty: &Tm) -> Tm {
        match ty.head() {
            Tm::Def(_) => {
                let n = env.len();
                let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
                let v = eval(&self.e.g, &vars, ty);
                let v = match crate::core::class_type_at(&self.e.g, &v) {
                    Some(v) => v,
                    None => v,
                };
                quote(&self.e.g, n, &force(&self.e.g, v))
            }
            _ => ty.clone(),
        }
    }

    /// `restrict` of a function `x` of type `ty` (a Π): applied to values
    /// of its parameters' types, its result restricted; `dflt` elsewhere.
    fn restrict_fun(&mut self, env: &[Ent], ty: &Tm, x: &str, s: &Sort) -> Tx<String> {
        let d = self.binder_mark();
        let mut inner = env.to_vec();
        let mut guards = Vec::new();
        let mut vars: Vec<(String, Sort)> = Vec::new();
        let mut t = ty.clone();
        let mut sort = s.clone();
        let saved = std::mem::replace(&mut self.in_def, true);
        let r = (|| -> Tx<String> {
            while let Sort::Fun(ps, rs) = sort.clone() {
                let t2 = self.type_shape(&inner, &t);
                let Tm::Pi(_, m, _, dom, cod, _) = t2 else { return out("a function value of a type that is not a function type") };
                if m == Mult::Zero {
                    return out("a comparison of polymorphic functions");
                }
                let v = format!("|lam{d}.{}|", vars.len());
                // A parameter of function type, or a part of one, is a
                // member of its type by its predicate (`fun_pred`): Z3
                // can't have a quantifier inside a `lambda`.
                let in_guard = std::mem::replace(&mut self.in_lambda_guard, true);
                let ds = self.guard_terms(&inner, &dom, &v, &ps);
                self.in_lambda_guard = in_guard;
                let Some(ds) = ds else { return out("a comparison of functions of values the prover can't tell from others") };
                if ds.iter().any(|t| t.contains("(forall ")) {
                    return out("a comparison of functions whose parameter's type is computed from a value");
                }
                guards.extend(ds);
                vars.push((v.clone(), (*ps).clone()));
                inner.push(Ent::Term(v, (*ps).clone()));
                t = (*cod).clone();
                sort = *rs;
            }
            let mut app = x.to_string();
            for (v, _) in &vars {
                app = format!("(select {app} {v})");
            }
            let body = self.restrict(&inner, &t, &app, &sort)?;
            if guards.is_empty() && body == app {
                return Ok(x.to_string());
            }
            // Several guards are written `(or (not a) (not b))`, their
            // branches the other way round: Z3 writes a conjunction so in
            // some of its passes only, and the same function would then be
            // two terms to it, compared at each use.
            let body = match guards.as_slice() {
                [] => body,
                [g] => format!("(ite {g} {body} {})", self.dflt(&sort)),
                gs => {
                    let not: Vec<String> = gs.iter().map(|g| format!("(not {g})")).collect();
                    format!("(ite (or {}) {} {body})", not.join(" "), self.dflt(&sort))
                }
            };
            let mut v = body;
            for (n, ps) in vars.iter().rev() {
                v = format!("(lambda (({n} {})) {v})", ps.render(self.e));
            }
            Ok(self.lambda_written(name_binders(&v, &d), s.render(self.e)))
        })();
        self.in_def = saved;
        r
    }

    /// `restrict` of a datatype's value: each constructor's fields
    /// restricted, by a function of the type (it may recur, a list's tail),
    /// defined by an axiom at its applications.
    fn restrict_data(&mut self, env: &[Ent], ty: &Tm, x: &str, id: TyId, sargs: &[Sort], s: &Sort) -> Tx<String> {
        let of = self.skeleton(env, ty);
        let Some((sk, key)) = of.and_then(|sk| self.type_key(&sk.env, &sk.ty, 0).map(|k| (sk, k))) else {
            return out("a comparison of values holding functions of a type computed from a value");
        };
        let key = format!("{key}{}", s.render(self.e));
        let name = self.type_name("restrict", &self.e.g.tys[id.0 as usize].name, &key);
        let app = format!("({name} {x}{})", sk.at());
        let node = self.skeleton_node(&key, &sk, s);
        let grown = self.grows(&sk, s) && grow::grown(&self.restrict_way, &node);
        // A type of one constructor is restricted where it is compared, its
        // fields each restricted: no function of it, no axiom for Z3 to
        // instantiate; met again inside itself, it is a function.
        let inline = !grown && self.e.g.tys[id.0 as usize].ctors.len() == 1 && !self.restricting.contains(&name);
        if !inline {
            let known = self.funs.contains_key(&name);
            if !known {
                let sr = s.render(self.e);
                self.funs.insert(name.clone(), format!("(declare-fun {name} ({sr}{}) {sr})", sk.sorts(self.e)));
            }
            if grown {
                if !known {
                    let way = self.restrict_way.clone();
                    self.grown.restricts.insert(name, GrownType { ty: sk, sort: s.clone(), way });
                }
                return Ok(app);
            }
            if known && self.grown.restricts.remove(&name).is_none() {
                return Ok(app);
            }
            return match self.define_restrict(&sk, id, sargs, s, &name, node) {
                Ok(()) => Ok(app),
                Err(e) => {
                    self.funs.remove(&name);
                    Err(e)
                }
            };
        }
        self.restricting.push(name);
        self.restrict_way.push((Rc::new(node), s.clone()));
        let r = self.restrict_fields(env, ty, x, id, sargs, s);
        self.restrict_way.pop();
        self.restricting.pop();
        r
    }

    /// Define the restriction `name` of the values of a type, of sort `s`.
    fn define_restrict(&mut self, sk: &Skeleton, id: TyId, sargs: &[Sort], s: &Sort, name: &str, node: Node) -> Tx<()> {
        let rx = "|rx|";
        let saved = std::mem::replace(&mut self.in_def, true);
        self.restrict_way.push((Rc::new(node), s.clone()));
        let body = self.restrict_fields(&sk.env, &sk.ty, rx, id, sargs, s);
        self.restrict_way.pop();
        self.in_def = saved;
        let (body, sr, vs) = (body?, s.render(self.e), sk.tail());
        self.axioms.insert(
            name.to_string(),
            format!("(forall (({rx} {sr}){}) (! (= ({name} {rx}{vs}) {body}) :pattern (({name} {rx}{vs}))))", sk.binds(self.e)),
        );
        Ok(())
    }

    /// The datatype's value `rx` with its fields restricted.
    fn restrict_fields(&mut self, env: &[Ent], ty: &Tm, rx: &str, id: TyId, sargs: &[Sort], s: &Sort) -> Tx<String> {
        let sr = s.render(self.e);
        let (h, mut args) = ty.spine_cloned();
        if let Tm::TyConApp(_, v) = h {
            let mut all = v.clone();
            all.extend(args);
            args = all;
        }
        let n = env.len();
        let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
        let params: Vec<Val> = args.iter().map(|a| eval(&self.e.g, &vars, a)).collect();
        let senv = self.sort_env(id, sargs);
        let ctors = self.e.g.tys[id.0 as usize].ctors.clone();
        let mut cases: Vec<(ConId, String)> = Vec::new();
        for &c in &ctors {
            let fs = self.con_fields(c, &senv)?;
            let fields = self.e.g.cons[c.0 as usize].fields.clone();
            let mut ext = env.to_vec();
            let mut vals = params.clone();
            let mut parts = Vec::new();
            let mut changed = false;
            for (k, f) in fields.iter().enumerate() {
                match fs.iter().find(|(i, _)| *i == k) {
                    Some((_, fsort)) => {
                        let sel = format!("({} {rx})", self.sel_at(c, k, sargs));
                        if is_held(fsort) {
                            // No function is written there (`hold`).
                            let x = self.field_read(Some((&ext, &vals)), c, k, sel.clone(), fsort);
                            ext.push(x.map_or(Ent::Opaque(VALUE_TYPE.into()), |(x, s)| Ent::Term(x, s)));
                            parts.push(sel);
                            vals.push(Val::var(n + k));
                            continue;
                        }
                        let fty = quote(&self.e.g, n + k, &eval(&self.e.g, &crate::core::Env::from(vals.clone()), &f.3));
                        let r = self.restrict(&ext, &fty, &sel, fsort)?;
                        changed |= r != sel;
                        parts.push(r);
                        ext.push(Ent::Term(sel, fsort.clone()));
                    }
                    None => {
                        let fs2 = self.type_field_sort(c, k, &senv);
                        ext.push(Ent::Ty(fs2, None, Bound::Widest));
                    }
                }
                vals.push(Val::var(n + k));
            }
            let built = if !changed {
                rx.to_string()
            } else {
                format!("((as {} {sr}) {})", self.con_at(c, sargs), parts.join(" "))
            };
            cases.push((c, built));
        }
        let mut body = cases.last().map(|c| c.1.clone()).unwrap_or_else(|| rx.to_string());
        if cases.len() > 1 {
            self.inst_sorts.insert(Sort::Data(id, sargs.to_vec()));
        }
        for (c, b) in cases.iter().rev().skip(1) {
            if *b != body {
                body = format!("(ite ({} {rx}) {b} {body})", self.tester_at(*c, sargs));
            }
        }
        Ok(body)
    }

    /// `==` or `!=` on values of type `args[2]` holding functions: both
    /// sides restricted to it (`restrict`). `None` where they hold none.
    fn eq_at(&mut self, env: &[Ent], p: &Prim, args: &[Tm]) -> Tx<Option<(String, Sort)>> {
        let ty = &args[2];
        let Ok(s) = self.sort_of(env, ty) else { return Ok(None) };
        if !self.holds_fun(&s) {
            return Ok(None);
        }
        let mut sides = Vec::new();
        for a in &args[..2] {
            let t = if matches!(s, Sort::Fun(..)) {
                self.fun_value(env, a, &s)?
            } else {
                let (t, ts) = self.term(env, a)?;
                self.expect(&ts, &s)?;
                t
            };
            sides.push(self.restrict(env, ty, &t, &s)?);
        }
        let eq = format!("(= {} {})", sides[0], sides[1]);
        Ok(Some((if *p == Prim::Ne { format!("(not {eq})") } else { eq }, Sort::Bool)))
    }

    /// The widest type of a sort, of which every value of any other type of
    /// that sort is a value too: what is known of a type parameter's values
    /// at an instance, whose type arguments are sorts. A class the parameter
    /// is of doesn't narrow it: an instance is for a type constructor at any
    /// arguments, never for a refined type (§9.8).
    fn widest(&mut self, s: &Sort) -> Widest {
        let vars = |ts: &[Sort]| -> (Vec<Tm>, Vec<Ent>) {
            ((0..ts.len()).rev().map(Tm::Var).collect(), ts.iter().map(|t| Ent::Ty(t.clone(), None, Bound::Widest)).collect())
        };
        let of = |id: Option<TyId>, ts: &[Sort]| match id {
            None => Widest::Unknown,
            Some(id) if ts.is_empty() => Widest::Type(Tm::TyCon(id), Vec::new()),
            Some(id) => {
                let (args, env) = vars(ts);
                Widest::Type(Tm::TyConApp(id, args), env)
            }
        };
        match s {
            Sort::Int | Sort::Bool | Sort::Size | Sort::Unin(..) => Widest::Every,
            Sort::Str => of(self.e.g.well_known.string, &[]),
            Sort::Seq(t) => of(self.e.g.well_known.array, std::slice::from_ref(&**t)),
            Sort::Bag(t) => {
                let id = (0..self.e.g.tys.len() as u32).map(TyId).find(|&t| self.is_bag(t));
                of(id, std::slice::from_ref(&**t))
            }
            Sort::Data(id, ts) => {
                let ps = &self.e.g.tys[id.0 as usize].params;
                if ps.len() == ts.len() && ps.iter().all(|(_, t)| self.is_type(t)) {
                    of(Some(*id), ts)
                } else {
                    Widest::Unknown
                }
            }
            // No function type is the widest: `f` may take values of a
            // refined type only. Where nothing is said of its results,
            // nothing is of it.
            Sort::Fun(_, r) => {
                let gap = std::mem::replace(&mut self.gap, false);
                let said = !self.element_terms(&[Ent::Ty((**r).clone(), None, Bound::Widest)], &Tm::Var(0), r, "|dom.x|").is_empty();
                if std::mem::replace(&mut self.gap, gap) || said {
                    Widest::Unknown
                } else {
                    Widest::Every
                }
            }
        }
    }

    /// `ty` with each parameter of an instance that a known dictionary fixes
    /// (`Bound::Type`), and each known dictionary, as what it is, over an
    /// environment that has what those are over too. `None` where it
    /// mentions none.
    fn at_bounds(&mut self, env: &[Ent], ty: &Tm) -> Option<(Vec<Ent>, Tm)> {
        let mut env = env.to_vec();
        let mut ty = ty.clone();
        let mut changed = false;
        loop {
            let mut fv = BTreeSet::new();
            crate::core::free_vars(&ty, 0, &mut fv);
            let next = fv.iter().find_map(|&i| match self.resolve(&env, i) {
                Ok(Ent::Ty(_, _, Bound::Type(t))) => Some((i, t.0.clone(), t.1.clone())),
                Ok(Ent::Known(k)) => self.known_dict_type(&k).map(|d| (i, d.tm, d.env)),
                _ => None,
            });
            let Some((i, t, at)) = next else { return changed.then_some((env, ty)) };
            // What it is over comes first, so the indices of the rest stand.
            let t = crate::core::shift(&t, env.len(), 0);
            ty = instead(&ty, i, &t, 0);
            env.splice(0..0, at);
            changed = true;
        }
    }

    /// What the known dictionary `key` is, where it is an instance's.
    fn known_dict_type(&mut self, key: &str) -> Option<DictType> {
        let arg = self.known.get(key)?.clone();
        let (h, dargs) = arg.spine();
        let Tm::Def(dd) = h else { return None };
        if !self.e.dict_defs.contains(dd) {
            return None;
        }
        let (dd, n) = (*dd, dargs.len());
        let mut env = if n == 0 { Vec::new() } else { self.dict_args.get(key)?.clone() };
        if env.len() != n {
            return None;
        }
        let mut ty = self.e.g.defs[dd.0 as usize].ty.clone();
        // Those it is given are the types its head names: as they are said to
        // be anywhere else.
        self.bind_types(&mut env, &ty, None);
        for _ in 0..n {
            let Tm::Pi(_, _, _, _, b, _) = ty else { return None };
            ty = (*b).clone();
        }
        fn over(t: &Tm, k: usize) -> Tm {
            match t {
                Tm::App(f, _, icit, m, pos) => Tm::App(Rc::new(over(f, k + 1)), Rc::new(Tm::Var(k)), *icit, *m, *pos),
                t => t.clone(),
            }
        }
        Some(DictType { tm: over(&arg, 0), env, of: class_args(&ty) })
    }

    /// Which types the type parameters among `env`, an instance's (of type
    /// `ty`), are (`Bound`): the ones its known dictionaries are for. One it
    /// is given no dictionary of, nor a descriptor (`described`), may be any
    /// values of its sort, since its body then holds of any: all of them,
    /// where nothing is then left to say of the parameters whose types
    /// mention it. Of another, or of a dictionary's (`described` is `None`),
    /// only what its sort says is known.
    fn bind_types(&mut self, env: &mut [Ent], ty: &Tm, described: Option<&[usize]>) {
        let mut told: HashSet<usize> = described.unwrap_or_default().iter().copied().collect();
        // The other parameters: their types, and the type parameters each
        // mentions.
        let mut others: Vec<(usize, Tm, Vec<usize>)> = Vec::new();
        let mut t = ty.clone();
        for k in 0..env.len() {
            let Tm::Pi(_, _, _, a, b, _) = t else { break };
            let a = self.zonk(k, &a);
            t = (*b).clone();
            let mut fv = BTreeSet::new();
            crate::core::free_vars(&a, 0, &mut fv);
            let levels = fv.into_iter().filter(|i| *i < k).map(|i| k - 1 - i).filter(|&l| matches!(env[l], Ent::Ty(_, _, Bound::Widest))).collect::<Vec<_>>();
            if self.is_dict_ty(&a) {
                let known = if let Ent::Known(key) = &env[k] { let key = key.clone(); self.known_dict_type(&key) } else { None };
                let Some(d) = known else {
                    told.extend(levels);
                    continue;
                };
                for (p, of) in class_args(&a).iter().zip(d.of) {
                    let Tm::Var(i) = p else { continue };
                    if let Some(Ent::Ty(_, _, bound @ Bound::Widest)) = k.checked_sub(1 + i).and_then(|j| env.get_mut(j)) {
                        *bound = Bound::Type(Rc::new((of, d.env.clone())));
                    }
                }
            } else if !levels.is_empty() && matches!(env[k], Ent::Term(..) | Ent::Known(_)) {
                others.push((k, a, levels));
            }
        }
        let mut kept = if described.is_some() { told.clone() } else { (0..env.len()).collect() };
        let mut at = env.to_vec();
        loop {
            for (k, e) in at.iter_mut().enumerate() {
                if let Ent::Ty(_, _, bound @ (Bound::Widest | Bound::Every)) = e {
                    *bound = if kept.contains(&k) { Bound::Widest } else { Bound::Every };
                }
            }
            others.retain(|(_, _, ls)| ls.iter().any(|l| !kept.contains(l)));
            let Some(j) = others.iter().position(|(k, a, _)| self.says(&at[..*k], a, &at[*k])) else { break };
            kept.extend(others.swap_remove(j).2);
        }
        for (k, e) in at.iter_mut().enumerate() {
            if let Ent::Ty(s, _, bound @ Bound::Widest) = e {
                if !told.contains(&k) && matches!(self.widest(s), Widest::Unknown) {
                    *bound = Bound::Every;
                }
            }
        }
        env.clone_from_slice(&at);
    }

    /// Whether something is said of a parameter of type `ty` given `arg`, or
    /// can't be, without declaring what says it.
    fn says(&mut self, env: &[Ent], ty: &Tm, arg: &Ent) -> bool {
        // As inside another type's probe (`dom_pred`).
        self.dom_probe.push(String::new());
        let quiet = self.dom_quiet.clone();
        let gap = std::mem::replace(&mut self.gap, false);
        let said = match arg {
            Ent::Term(_, s) => !self.element_terms(env, ty, s, "|dom.x|").is_empty(),
            _ => matches!(ty, Tm::Pi(..)) && self.narrower(env, ty),
        };
        self.dom_quiet = quiet;
        self.dom_probe.pop();
        std::mem::replace(&mut self.gap, gap) || said
    }

    /// Whether a known function given for a parameter of type `ty`, a
    /// function type, was checked at arguments of narrower types than the
    /// type parameters among `env` stand for, and its type says something
    /// of its results: they may then not be so.
    fn narrower(&mut self, env: &[Ent], ty: &Tm) -> bool {
        let at = self.at_bounds(env, ty);
        let (env, ty) = at.as_ref().map_or((env, ty), |(e, t)| (e, t));
        let mut inner = env.to_vec();
        let mut wide = false;
        let mut t = ty.clone();
        while let Tm::Pi(_, _, _, a, b, _) = t {
            let mut fv = BTreeSet::new();
            crate::core::free_vars(&a, 0, &mut fv);
            wide |= fv.iter().any(|&i| matches!(self.resolve(&inner, i), Ok(Ent::Ty(_, _, Bound::Widest | Bound::Every))));
            let Ok(s) = self.sort_of(&inner, &a) else { return true };
            inner.push(Ent::Term("|dom.a|".into(), s));
            t = (*b).clone();
        }
        if !wide {
            return false;
        }
        let Ok(s) = self.sort_of(&inner, &t) else { return true };
        let gap = std::mem::replace(&mut self.gap, false);
        let said = !self.element_terms(&inner, &t, &s, "|dom.x|").is_empty();
        std::mem::replace(&mut self.gap, gap) || said
    }

    /// Whether `ty`, of sort `s`, is the widest type of it (`widest`): its
    /// arguments are the widest of theirs, or say nothing of their values.
    fn is_widest(&mut self, env: &[Ent], ty: &Tm, s: &Sort) -> bool {
        if matches!(ty, Tm::Var(i) if matches!(self.resolve(env, *i), Ok(Ent::Ty(..)))) {
            return true;
        }
        let (h, args) = ty.spine_cloned();
        let (params, all): (Vec<Tm>, Vec<Tm>) = match h {
            Tm::TyCon(id) | Tm::TyConApp(id, _) => {
                let first = if let Tm::TyConApp(_, v) = h { v.clone() } else { Vec::new() };
                let ps = self.e.g.tys[id.0 as usize].params.iter().map(|p| p.1.clone()).collect();
                (ps, first.into_iter().chain(args).collect())
            }
            // A type constructor variable's arguments are types.
            Tm::Var(_) => (vec![Tm::Univ(0); args.len()], args),
            // A class's type: one for each type the class has an instance
            // for, and that is never a refined one (`widest`).
            Tm::Def(d) => return self.e.g.assoc_def(*d).is_some() && matches!(s, Sort::Unin(..)),
            _ => return false,
        };
        all.iter().zip(&params).all(|(a, p)| {
            if self.is_dict_ty(p) || self.is_eq_dict_ty(p) {
                return true;
            }
            if !self.is_type(p) {
                return self.is_kind(p);
            }
            let Ok(s) = self.sort_of(env, a) else { return false };
            let gap = std::mem::replace(&mut self.gap, false);
            let quiet = self.element_terms(env, a, &s, "|dom.x|").is_empty();
            !std::mem::replace(&mut self.gap, gap) && quiet || self.is_widest(env, a, &s)
        })
    }

    /// The membership predicate of a sort Z3 knows nothing of (§7.3, #1069):
    /// a type parameter's in a generic proof, a class's type, an opaque
    /// type. Its values are those the program names, not every value of the
    /// sort: there may be none. At an instance a parameter's is what its
    /// type says, which `widest` reads from the instance's sort.
    fn member_pred(&mut self, s: &Sort) -> Option<String> {
        if !matches!(s, Sort::Unin(..)) {
            return None;
        }
        let r = s.render(self.e);
        let p = format!("|in-#{}|", r.strip_prefix("|#").and_then(|r| r.strip_suffix('|')).filter(|r| !r.contains('|')).map_or_else(|| r.replace('|', "_"), String::from));
        self.funs.entry(p.clone()).or_insert_with(|| format!("(declare-fun {p} ({r}) Bool)"));
        Some(p)
    }

    /// `ty` as it is named (`type_key`), so that one type has one name
    /// however it is written: each class's type at a known instance the type
    /// that gives, and any other type that is all the prover knows of its
    /// sort (`Seq.Elem s`, `f b`) as a type parameter of that sort is, over
    /// an environment that has those too.
    fn named_once(&mut self, env: &[Ent], ty: &Tm) -> (Vec<Ent>, Tm) {
        let (env, ty) = self.at_bounds(env, ty).unwrap_or_else(|| (env.to_vec(), ty.clone()));
        let ty = self.class_types_at(&ty, env.len());
        let mut found = Vec::new();
        let ty = self.over_opaque(&env, &ty, 0, &mut found);
        if found.is_empty() {
            return (env, ty);
        }
        // Before the others, the last first: the one at `k` of `found` is
        // the variable `env.len() + k`.
        (found.into_iter().rev().map(|s| Ent::Ty(s, None, Bound::Exact)).chain(env).collect(), ty)
    }

    /// `named_once`'s work on `t`, under `depth` binders: the sorts of the
    /// types replaced are put in `found`.
    fn over_opaque(&mut self, env: &[Ent], t: &Tm, depth: usize, found: &mut Vec<Sort>) -> Tm {
        let (h, args) = t.spine();
        let opaque = match h {
            Tm::Def(d) => self.e.g.assoc_def(*d).is_some(),
            Tm::Var(i) => *i >= depth && !args.is_empty() && matches!(self.resolve(env, i - depth), Ok(Ent::TyVar(_))),
            _ => false,
        };
        if opaque && self.over_binders(t, depth) {
            // All said of it is that it is a member of its sort.
            let at = crate::core::rename_free(t, 0, &|i| i - depth);
            let gap = std::mem::replace(&mut self.gap, false);
            let sort = self.sort_of(env, &at).ok().filter(|s| matches!(s, Sort::Unin(..)));
            let sort = sort.filter(|s| self.is_widest(env, &at, s) && self.element_terms(env, &at, s, "|dom.x|").len() == 1);
            if let (Some(s), false) = (sort, std::mem::replace(&mut self.gap, gap)) {
                let k = found.iter().position(|f| *f == s).unwrap_or_else(|| {
                    found.push(s);
                    found.len() - 1
                });
                return Tm::Var(env.len() + k + depth);
            }
        }
        t.map_sub(|x, k| self.over_opaque(env, x, depth + k, found))
    }

    /// Whether `t`, under `depth` binders, mentions none of them.
    fn over_binders(&self, t: &Tm, depth: usize) -> bool {
        let mut fv = BTreeSet::new();
        crate::core::free_vars(t, 0, &mut fv);
        fv.first().is_none_or(|&i| i >= depth)
    }

    /// `ty` over the values it mentions (`Skeleton`), where it is made of a
    /// type that holds itself at others (`Growth::valued`): that type's
    /// value arguments, and the values of the program it names anywhere
    /// else. Any other type is itself, and `None` where it mentions what a
    /// definition can't name.
    fn skeleton(&mut self, env: &[Ent], ty: &Tm) -> Option<Skeleton> {
        let (env, ty) = &self.named_once(env, ty);
        let mut found = Vec::new();
        let ty = self.over_values(env, ty, &mut found);
        let fv = mentioned(&ty, 0);
        if found.is_empty() && !fv.iter().any(|&i| matches!(self.resolve(env, i), Ok(Ent::Term(..)))) {
            return Some(Skeleton { env: env.to_vec(), ty, vars: Vec::new(), values: Vec::new() });
        }
        let mut ents = Vec::new();
        let mut at: HashMap<usize, usize> = HashMap::new();
        for &i in fv.iter().filter(|i| **i < OVER) {
            match self.resolve(env, i).ok()? {
                Ent::Term(t, s) => {
                    at.insert(i, OVER + found.len());
                    found.push((t, s));
                }
                Ent::Opaque(_) => return None,
                e => {
                    at.insert(i, ents.len());
                    ents.push(e);
                }
            }
        }
        let vars: Vec<(String, Sort)> = found.iter().enumerate().map(|(k, (_, s))| (format!("{VALUE}{k}|"), s.clone())).collect();
        let types = ents.len();
        ents.extend(vars.iter().map(|(v, s)| Ent::Term(v.clone(), s.clone())));
        let n = ents.len();
        let place = |i: usize| {
            let i = *at.get(&i).unwrap_or(&i);
            n - 1 - if i >= OVER { types + i - OVER } else { i }
        };
        let ty = crate::core::rename_free(&ty, 0, &place);
        Some(Skeleton { env: ents, ty, vars, values: found.into_iter().map(|(t, _)| t).collect() })
    }

    /// `ty` with the value arguments of the types it is made of that hold
    /// themselves at others as variables, `OVER` and on, whose terms `found` gets. One the prover
    /// can't see stays as it is.
    fn over_values(&mut self, env: &[Ent], ty: &Tm, found: &mut Vec<(String, Sort)>) -> Tm {
        let (h, args) = ty.spine();
        let params: Vec<Tm> = match h {
            Tm::TyCon(id) | Tm::TyConApp(id, _) => self.e.g.tys[id.0 as usize].params.iter().map(|p| p.1.clone()).collect(),
            Tm::Def(d) => {
                let mut ps = Vec::new();
                let mut t = &self.e.g.defs[d.0 as usize].ty;
                while let Tm::Pi(_, _, _, a, b, _) = t {
                    ps.push((**a).clone());
                    t = b;
                }
                ps
            }
            _ => return ty.clone(),
        };
        let first = if let Tm::TyConApp(_, v) = h { v.clone() } else { Vec::new() };
        let all: Vec<Tm> = first.iter().chain(args.iter().map(|a| &***a)).cloned().collect();
        let mut over = Vec::new();
        for (k, a) in all.iter().enumerate() {
            over.push(match params.get(k) {
                Some(p) if self.is_type(p) => self.over_values(env, a, found),
                Some(p) if !self.is_kind(p) && !self.is_dict_ty(p) => match self.value_arg(env, p, &all[..k], a) {
                    Some(v) => {
                        found.push(v);
                        Tm::Var(OVER + found.len() - 1)
                    }
                    None => a.clone(),
                },
                _ => a.clone(),
            });
        }
        // As it was applied, with the arguments replaced.
        fn applied(t: &Tm, args: &mut Vec<Tm>) -> Tm {
            match t {
                Tm::App(f, _, icit, m, pos) => {
                    let a = args.pop().expect("an argument");
                    Tm::App(Rc::new(applied(f, args)), Rc::new(a), *icit, *m, *pos)
                }
                Tm::TyConApp(id, _) => Tm::TyConApp(*id, std::mem::take(args)),
                t => t.clone(),
            }
        }
        applied(ty, &mut over)
    }

    /// The value argument `a` of a type, for its parameter of type `p` (over
    /// the arguments before it): its term.
    fn value_arg(&mut self, env: &[Ent], p: &Tm, before: &[Tm], a: &Tm) -> Option<(String, Sort)> {
        let n = env.len();
        let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
        let vals: Vec<Val> = before.iter().map(|b| eval(&self.e.g, &vars, b)).collect();
        let p = quote(&self.e.g, n, &eval(&self.e.g, &crate::core::Env::from(vals), p));
        let saved = std::mem::replace(&mut self.in_def, true);
        let want = self.sort_of(env, &p).ok();
        let r = want.and_then(|want| {
            self.apart(|b| match want {
                Sort::Fun(..) => b.fun_value(env, a, &want).ok().map(|t| (t, want)),
                _ => b.term(env, a).ok().filter(|(_, s)| *s == want),
            })
        });
        self.in_def = saved;
        r
    }

    /// The type a skeleton is, as a tree: its sort, and what is left in it
    /// of the values the prover can't see, as a number, so that any
    /// endless sequence of them grows (`grow`).
    fn skeleton_node(&self, key: &str, sk: &Skeleton, xs: &Sort) -> Node {
        let mut node = self.sort_node(xs);
        if self.sees_all(&sk.ty) {
            return node;
        }
        let mut text = Node::new("text", Vec::new());
        text.size = num_bigint::BigUint::from_bytes_be(key.as_bytes());
        node.kids.push(text);
        node
    }

    /// Whether the types a skeleton's (sort `xs`) reaches may be without
    /// end: their sorts, or the refinements in them, which sorts don't have.
    fn grows(&self, sk: &Skeleton, xs: &Sort) -> bool {
        matches!(xs, Sort::Data(id, _) if self.nested(*id) || ((self.growth.remade(*id) || self.growth.valued(*id)) && !self.sees_all(&sk.ty)))
    }

    /// Whether every value argument in `ty`, a skeleton, is a variable.
    fn sees_all(&self, ty: &Tm) -> bool {
        let (h, args) = ty.spine();
        let (id, first) = match h {
            Tm::TyCon(id) => (*id, &[][..]),
            Tm::TyConApp(id, v) => (*id, &v[..]),
            Tm::Var(_) => return true,
            _ => return false,
        };
        let params = &self.e.g.tys[id.0 as usize].params;
        first.iter().chain(args.iter().map(|a| &***a)).zip(params).all(|(a, (_, p))| {
            if self.is_type(p) {
                self.sees_all(a)
            } else {
                matches!(a, Tm::Var(_)) || self.is_kind(p) || self.is_dict_ty(p)
            }
        })
    }

    /// The name of what is defined for the type whose key is `key`.
    fn type_name(&self, what: &str, of: &str, key: &str) -> String {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        key.hash(&mut h);
        format!("|{what}#{}.{:016x}|", of.replace('|', "_"), h.finish())
    }

    /// The membership predicate of a datatype type `ty` (sort `xs`, §7.3,
    /// #1069), and the values it is applied to after its member, those the
    /// type mentions: its fields of a type parameter are members of it,
    /// however deep, so a `List a`'s every element. A guard on it holds of
    /// the values the program has, and says nothing of a value Z3 makes up.
    /// `None` where it would say nothing (`List Int`), or where the type
    /// mentions what a definition can't name. Refinements of its parts
    /// (`List Nat`) and invariants are not part of it.
    fn dom_pred(&mut self, env: &[Ent], ty: &Tm, of: DomOf, xs: &Sort) -> Option<(String, String)> {
        let named = self.skeleton(env, ty).and_then(|sk| self.type_key(&sk.env, &sk.ty, 0).map(|k| (sk, k)));
        let Some((sk, key)) = named else {
            self.gap = true;
            return None;
        };
        // What a `HELD` field's value is of its type can't be said by its
        // sort: the values of such a type are those the program has, a
        // predicate with no definition.
        if let (DomOf::Data(id, _), true) = (&of, self.has_held(xs)) {
            let tname = self.e.g.tys[id.0 as usize].name.to_string();
            let name = self.type_name("in-", &tname, &format!("{key}{}", xs.render(self.e)));
            let sorts = sk.sorts(self.e);
            self.funs.entry(name.clone()).or_insert_with(|| format!("(declare-fun {name} ({}{sorts}) Bool)", xs.render(self.e)));
            return Some((name, sk.at()));
        }
        let at = sk.at();
        let key = format!("{key}{}", xs.render(self.e));
        if let Some(r) = self.dom_memo.get(&key) {
            return r.clone().map(|p| (p, at));
        }
        let name = {
            let tname = match of {
                DomOf::Data(id, _) => self.e.g.tys[id.0 as usize].name.to_string(),
                DomOf::Array(..) => "Array".into(),
                DomOf::Bag(..) => "Bag".into(),
            };
            self.type_name("in-", &tname, &key)
        };
        let node = self.skeleton_node(&key, &sk, xs);
        let grown = self.grows(&sk, xs) && grow::grown(&self.dom_way, &node);
        let outer = self.dom_probe.is_empty();
        if outer && grown {
            // One on the way to it says something, so this may.
            if !self.doms.contains_key(&name) {
                let way = self.dom_way.clone();
                self.grown.doms.entry(name.clone()).or_insert(GrownType { ty: sk, sort: xs.clone(), way });
            }
            return Some((name, at));
        }
        if !self.dom_said.contains(&key) {
            if self.dom_probe.contains(&key) || self.dom_quiet.contains(&key) {
                return None;
            }
            self.dom_probe.push(key.clone());
            let said = if grown {
                self.args_say(&sk)
            } else {
                self.dom_way.push((Rc::new(node.clone()), xs.clone()));
                let gap = std::mem::replace(&mut self.gap, false);
                let said = !self.dom_body(&sk.env, &sk.ty, of).is_empty();
                self.dom_way.pop();
                // What its values satisfy that can't be stated is said by
                // the predicate alone.
                std::mem::replace(&mut self.gap, gap) || said
            };
            self.dom_probe.pop();
            if !said {
                // Saying nothing where the types being probed say nothing;
                // when the outermost does, so does every type it reached.
                self.dom_quiet.insert(key.clone());
                if outer {
                    for k in std::mem::take(&mut self.dom_quiet) {
                        self.dom_memo.insert(k, None);
                    }
                }
                return None;
            }
            // Something said under that assumption is said.
            self.dom_said.insert(key.clone());
        }
        if !outer {
            // Inside another type's probe: what it says isn't kept.
            return Some((name, at));
        }
        self.dom_quiet.clear();
        self.dom_memo.insert(key, Some(name.clone()));
        self.define_dom(&sk, of, xs, &name, node);
        Some((name, at))
    }

    /// Whether the types a skeleton is applied to say something of their
    /// values: what is asked of one grown, whose declaration says what the
    /// one it is grown from does.
    fn args_say(&mut self, sk: &Skeleton) -> bool {
        let (h, args) = sk.ty.spine();
        let (id, first) = match h {
            Tm::TyCon(id) => (*id, &[][..]),
            Tm::TyConApp(id, v) => (*id, &v[..]),
            _ => return false,
        };
        let params: Vec<Tm> = self.e.g.tys[id.0 as usize].params.iter().map(|p| p.1.clone()).collect();
        let args: Vec<Tm> = first.iter().chain(args.iter().map(|a| &***a)).cloned().collect();
        args.iter().zip(&params).any(|(a, p)| {
            self.is_type(p) && self.sort_of(&sk.env, a).is_ok_and(|s| !self.element_terms(&sk.env, a, &s, "|dom.x|").is_empty())
        })
    }

    /// Define the membership predicate `name` of a type, of sort `xs`.
    fn define_dom(&mut self, sk: &Skeleton, of: DomOf, xs: &Sort, name: &str, node: Node) {
        self.grown.doms.remove(name);
        self.dom_way.push((Rc::new(node), xs.clone()));
        let gap = std::mem::replace(&mut self.gap, false);
        let (axioms, is) = match of {
            DomOf::Data(id, sargs) => self.dom_axioms(sk, id, sargs, xs, name),
            DomOf::Array(es) => (self.array_dom_axioms(sk, es, xs, name), None),
            DomOf::Bag(es) => (self.bag_dom_axioms(sk, es, xs, name), None),
        };
        self.gap = gap;
        self.dom_way.pop();
        let decl = format!("(declare-fun {name} ({}{}) Bool)", xs.render(self.e), sk.sorts(self.e));
        let is = is.map(|is| format!("(define-fun {name} ((|dom.x| {}){}) Bool {is})", xs.render(self.e), sk.binds(self.e)));
        self.doms.insert(name.to_string(), Member { decl, axioms, is });
    }

    /// The membership predicate `p` of `ty` (sort `xs`), as facts Z3 uses
    /// at the terms it has, never unfolding a definition: for each
    /// constructor, a member's fields have what their types say, given
    /// where its predicate is (a member of a field's datatype, where that
    /// field is read); and a value it builds of members, meeting its
    /// invariants, is a member.
    fn dom_axioms(&mut self, sk: &Skeleton, id: TyId, sargs: &[Sort], xs: &Sort, p: &str) -> (Vec<String>, Option<String>) {
        let env = &sk.env[..];
        let (vs, binds) = (sk.tail(), sk.binds(self.e));
        let (h, mut args) = sk.ty.spine_cloned();
        if let Tm::TyConApp(_, v) = h {
            let mut all = v.clone();
            all.extend(args);
            args = all;
        }
        // Not a type of its declaration's parameters: known only by name.
        if args.len() != self.e.g.tys[id.0 as usize].params.len() {
            return (Vec::new(), None);
        }
        let saved = std::mem::replace(&mut self.in_def, true);
        let saved_body = std::mem::replace(&mut self.in_dom_body, true);
        let s = xs.render(self.e);
        let x = "|dom.x|";
        let senv = self.sort_env(id, sargs);
        let ctors = self.e.g.tys[id.0 as usize].ctors.clone();
        let conj = |xs: &[String]| match xs.len() {
            0 => "true".to_string(),
            1 => xs[0].clone(),
            _ => format!("(and {})", xs.join(" ")),
        };
        let mut out = Vec::new();
        // What it is of `x`, one part for each constructor, while all it says
        // is stated.
        let mut is = Some(Vec::new());
        for &c in &ctors {
            let Ok(fs) = self.con_fields(c, &senv) else {
                is = None;
                continue;
            };
            let guard = if ctors.len() == 1 {
                format!("({p} {x}{vs})")
            } else {
                self.inst_sorts.insert(Sort::Data(id, sargs.to_vec()));
                format!("(and ({p} {x}{vs}) ({} {x}))", self.tester_at(c, sargs))
            };
            self.gap = false;
            let Some(facts) = self.apart(|b| b.con_terms(env, &args, x, None, id, sargs, c, None)) else {
                is = None;
                continue;
            };
            if self.gap {
                is = None;
            } else if let Some(is) = &mut is {
                is.extend((!facts.is_empty()).then(|| if ctors.len() == 1 { conj(&facts) } else { format!("(=> ({} {x}) {})", self.tester_at(c, sargs), conj(&facts)) }));
            }
            // A field's own membership where the field is read: stated at
            // the predicate's term, it would make another, without end.
            let (inner, flat): (Vec<String>, Vec<String>) = facts.into_iter().partition(|t| Self::doms_named(t).is_some());
            if !flat.is_empty() {
                out.push(format!("(forall (({x} {s}){binds}) (! (=> {guard} {}) :pattern (({p} {x}{vs}))))", conj(&flat)));
            }
            for t in inner {
                let Some(arg) = Self::doms_named(&t) else { continue };
                out.push(format!("(forall (({x} {s}){binds}) (! (=> {guard} {t}) :pattern ({})))", sk.pattern(p, x, arg)));
            }
            // Built of members: a member.
            let fields: Vec<(String, String)> = fs.iter().map(|(k, fsort)| (format!("|dom.f{k}|"), fsort.render(self.e))).collect();
            let con = if fields.is_empty() {
                format!("(as {} {s})", self.con_at(c, sargs))
            } else {
                format!("((as {} {s}) {})", self.con_at(c, sargs), fields.iter().map(|v| v.0.clone()).collect::<Vec<_>>().join(" "))
            };
            let names: Vec<String> = fields.iter().map(|v| v.0.clone()).collect();
            self.gap = false;
            let Some(facts) = self.apart(|b| b.con_terms(env, &args, &con, Some(names), id, sargs, c, None)) else {
                is = None;
                continue;
            };
            // Something its fields must satisfy is left out.
            if self.gap {
                is = None;
                continue;
            }
            let up = if facts.is_empty() { format!("({p} {con}{vs})") } else { format!("(=> {} ({p} {con}{vs}))", conj(&facts)) };
            if fields.is_empty() && vs.is_empty() {
                out.push(up);
            } else {
                let mut bound: Vec<String> = fields.iter().map(|(v, s)| format!("({v} {s})")).collect();
                bound.extend((!vs.is_empty()).then(|| binds.trim_start().to_string()));
                let pattern = if vs.is_empty() { con } else { format!("({p} {con}{vs})") };
                out.push(format!("(forall ({}) (! {up} :pattern ({pattern})))", bound.join(" ")));
            }
        }
        self.in_def = saved;
        self.in_dom_body = saved_body;
        (out, is.map(|is| conj(&is)))
    }

    /// The argument of `t` where `t` applies a membership predicate of a
    /// datatype, `(p arg)`.
    fn doms_named(t: &str) -> Option<&str> {
        let rest = t.strip_prefix("(|in-#")?;
        let end = rest.find('|')?;
        // `dom_pred`'s names end in a hash; a type parameter's, `in-#a#0`,
        // don't.
        let hash = rest[..end].rsplit('.').next().unwrap_or("");
        if hash.len() != 16 || !hash.bytes().all(|c| c.is_ascii_hexdigit()) {
            return None;
        }
        let arg = first_term(t[end + 8..t.len() - 1].trim());
        arg.starts_with('(').then_some(arg)
    }

    /// `ty` as text, the same wherever it is written: an application of a
    /// type constructor however it is applied, and each free variable its
    /// sort. `None` where a free variable is a value that isn't one of a
    /// `Skeleton`'s, which a definition can't name.
    fn type_key(&mut self, env: &[Ent], ty: &Tm, depth: usize) -> Option<String> {
        let (h, mut args) = ty.spine_cloned();
        let head = match h {
            Tm::TyConApp(id, v) => {
                let mut all = v.clone();
                all.append(&mut args);
                args = all;
                self.tm_text(&Tm::TyCon(*id))?
            }
            Tm::TyCon(_) | Tm::Def(_) => self.tm_text(h)?,
            Tm::Var(i) if *i >= depth => match self.resolve(env, i - depth) {
                Ok(e) => self.ent_key(&e)?,
                _ => return None,
            },
            _ => {
                let order = mentioned(ty, depth);
                let mut sorts = Vec::new();
                for &i in &order {
                    match self.resolve(env, i) {
                        Ok(e) => sorts.push(self.ent_key(&e)?),
                        _ => return None,
                    }
                }
                let at = crate::core::rename_free(ty, depth, &|i| order.iter().position(|&j| j == i).unwrap_or(i));
                return Some(format!("{}{sorts:?}", self.tm_text(&at)?));
            }
        };
        let mut out = head;
        for a in &args {
            out += &format!(" ({})", self.type_key(env, a, depth)?);
        }
        Some(out)
    }

    /// The text of a type parameter at an instance, of sort `s`: that of the
    /// sort's widest type (`widest`), as `type_key` writes it, so `List a`
    /// at `String` and `List String` are one type, with one membership
    /// predicate. `None` where which type it is can't be told.
    fn sort_key(&mut self, s: &Sort) -> Option<String> {
        let wk = &self.e.g.well_known;
        let named = match s {
            Sort::Int => wk.int,
            Sort::Bool => wk.bool_ty,
            Sort::Size => wk.size,
            _ => None,
        };
        if let Some(id) = named {
            return self.tm_text(&Tm::TyCon(id));
        }
        match self.widest(s) {
            Widest::Type(ty, env) => self.type_key(&env, &ty, 0),
            Widest::Every => Some(format!("sort {}", s.render(self.e))),
            Widest::Unknown => None,
        }
    }

    /// What a free variable of a type is, as text (`type_key`).
    fn ent_key(&mut self, e: &Ent) -> Option<String> {
        match e {
            Ent::Ty(s, _, Bound::Every) => Some(format!("every {}", s.render(self.e))),
            Ent::Ty(_, _, Bound::Type(_)) => None,
            Ent::Ty(s, _, _) => self.sort_key(s),
            Ent::Term(t, s) if t.starts_with(VALUE) => Some(format!("{t} {}", s.render(self.e))),
            Ent::Known(k) => Some(format!("known {k}")),
            Ent::TyFun(id, ps, _) => Some(self.tyfun_text(*id, ps)),
            Ent::TyVar(n) => Some(format!("constructor {n}")),
            Ent::Term(..) | Ent::Opaque(_) => None,
        }
    }

    /// The element type of `ty` where it is an array type, however it is
    /// applied.
    fn array_elem(&self, ty: &Tm) -> Option<Tm> {
        let (h, args) = ty.spine_cloned();
        let (id, first) = match h {
            Tm::TyConApp(id, v) => (*id, v.first().or(args.first())),
            Tm::TyCon(id) => (*id, args.first()),
            _ => return None,
        };
        (Some(id) == self.e.g.well_known.array).then(|| first.cloned()).flatten()
    }

    /// The element type of a bag type.
    fn bag_elem(&self, ty: &Tm) -> Option<Tm> {
        let (h, args) = ty.spine_cloned();
        let (id, first) = match h {
            Tm::TyConApp(id, v) => (*id, v.first().or(args.first())),
            Tm::TyCon(id) => (*id, args.first()),
            _ => return None,
        };
        self.is_bag(id).then(|| first.cloned()).flatten()
    }

    /// What `array_dom_axioms` says of an array's element `at`.
    fn element_terms(&mut self, env: &[Ent], ety: &Tm, es: &Sort, at: &str) -> Vec<String> {
        let saved = std::mem::replace(&mut self.in_def, true);
        let saved_body = std::mem::replace(&mut self.in_dom_body, true);
        let r = self.apart(|b| b.type_terms(env, ety, at, es, None, true));
        self.in_def = saved;
        self.in_dom_body = saved_body;
        r
    }

    /// The membership predicate `p` of an array type (sort `xs`) whose
    /// elements are of type `ety` (sort `es`), as facts at the terms Z3
    /// has: a member's elements are members of `ety`, where an element is
    /// read; and the arrays built of members (a unit, `++`, a slice, the
    /// empty one) are members.
    fn array_dom_axioms(&mut self, sk: &Skeleton, es: &Sort, xs: &Sort, p: &str) -> Vec<String> {
        let env = &sk.env[..];
        let (vs, binds) = (sk.tail(), sk.binds(self.e));
        let Some(ety) = self.array_elem(&sk.ty) else { return Vec::new() };
        let ety = &ety;
        let s = xs.render(self.e);
        let e = es.render(self.e);
        let conj = |xs: &[String]| match xs.len() {
            0 => "true".to_string(),
            1 => xs[0].clone(),
            _ => format!("(and {})", xs.join(" ")),
        };
        let at = "(seq.nth |dom.x| |dom.i|)";
        let down = self.element_terms(env, ety, es, at);
        self.gap = false;
        let unit = self.element_terms(env, ety, es, "|dom.e|");
        let left = self.gap;
        // A fact of the values alone.
        let all = |t: String| if vs.is_empty() { t } else { format!("(forall ({}) (! {t} :pattern ({t})))", binds.trim_start()) };
        let mut out = vec![
            format!(
                "(forall ((|dom.x| {s}) (|dom.i| Int){binds}) (! (=> (and ({p} |dom.x|{vs}) (<= 0 |dom.i|) (< |dom.i| (seq.len |dom.x|))) {}) :pattern (({p} |dom.x|{vs}) {at})))",
                conj(&down)
            ),
            format!("(forall ((|dom.x| {s}) (|dom.y| {s}){binds}) (! (=> (and ({p} |dom.x|{vs}) ({p} |dom.y|{vs})) ({p} (seq.++ |dom.x| |dom.y|){vs})) :pattern (({p} (seq.++ |dom.x| |dom.y|){vs}))))"),
            format!("(forall ((|dom.x| {s}) (|dom.i| Int) (|dom.n| Int){binds}) (! (=> ({p} |dom.x|{vs}) ({p} (seq.extract |dom.x| |dom.i| |dom.n|){vs})) :pattern (({p} (seq.extract |dom.x| |dom.i| |dom.n|){vs}))))"),
            all(format!("({p} (as seq.empty {s}){vs})")),
        ];
        // One element is a member where all its type says of it holds.
        if !left {
            out.push(format!("(forall ((|dom.e| {e}){binds}) (! (=> {} ({p} (seq.unit |dom.e|){vs})) :pattern (({p} (seq.unit |dom.e|){vs}))))", conj(&unit)));
        }
        out
    }

    /// The membership predicate `p` of a bag type (sort `xs`) whose values
    /// are of type `ety` (sort `es`), as facts at the terms Z3 has: a
    /// value a member counts at least once is a member of `ety`, where its
    /// count is read; and the bags built of members are members: the
    /// empty one, a sum, and a member with one value's count set, positive
    /// only for a member (as `bag.of` builds a list's).
    fn bag_dom_axioms(&mut self, sk: &Skeleton, es: &Sort, xs: &Sort, p: &str) -> Vec<String> {
        let env = &sk.env[..];
        let (vs, binds) = (sk.tail(), sk.binds(self.e));
        let Some(ety) = self.bag_elem(&sk.ty) else { return Vec::new() };
        let ety = &ety;
        let s = xs.render(self.e);
        let e = es.render(self.e);
        let conj = |xs: &[String]| match xs.len() {
            0 => "true".to_string(),
            1 => xs[0].clone(),
            _ => format!("(and {})", xs.join(" ")),
        };
        self.gap = false;
        let elem = conj(&self.element_terms(env, ety, es, "|dom.e|"));
        // What a value counted must satisfy.
        let counted = if self.gap { "false" } else { &elem };
        let at = "(select |dom.x| |dom.e|)";
        let stored = "(store |dom.x| |dom.e| |dom.n|)";
        let sum = "((_ map (+ (Int Int) Int)) |dom.x| |dom.y|)";
        // A fact of the values alone.
        let all = |t: String| if vs.is_empty() { t } else { format!("(forall ({}) (! {t} :pattern ({t})))", binds.trim_start()) };
        vec![
            format!("(forall ((|dom.x| {s}) (|dom.e| {e}){binds}) (! (=> (and ({p} |dom.x|{vs}) (> {at} 0)) {elem}) :pattern (({p} |dom.x|{vs}) {at})))"),
            all(format!("({p} ((as const {s}) 0){vs})")),
            format!("(forall ((|dom.x| {s}) (|dom.y| {s}){binds}) (! (=> (and ({p} |dom.x|{vs}) ({p} |dom.y|{vs})) ({p} {sum}{vs})) :pattern (({p} {sum}{vs}))))"),
            format!("(forall ((|dom.x| {s}) (|dom.e| {e}) (|dom.n| Int){binds}) (! (=> (and ({p} |dom.x|{vs}) (or (<= |dom.n| 0) {counted})) ({p} {stored}{vs})) :pattern (({p} {stored}{vs}))))"),
        ]
    }

    fn dom_body(&mut self, env: &[Ent], ty: &Tm, of: DomOf) -> Vec<String> {
        let (id, sargs) = match of {
            DomOf::Data(id, sargs) => (id, sargs),
            DomOf::Array(es) => return self.array_elem(ty).map_or(Vec::new(), |ety| self.element_terms(env, &ety, es, "(seq.nth |dom.x| |dom.i|)")),
            DomOf::Bag(es) => return self.bag_elem(ty).map_or(Vec::new(), |ety| self.element_terms(env, &ety, es, "|dom.e|")),
        };
        let saved = std::mem::replace(&mut self.in_def, true);
        let saved_body = std::mem::replace(&mut self.in_dom_body, true);
        let r = self.apart(|b| b.field_terms(env, ty, "|dom.x|", id, sargs, None));
        self.in_def = saved;
        self.in_dom_body = saved_body;
        r
    }

    /// The predicates declared on a class's type (#176), of `x` of type
    /// `ty`, when `ty` is that type read from a dictionary in scope.
    fn class_type_terms(&mut self, env: &[Ent], ty: &Tm, x: &str, xs: &Sort) -> Vec<String> {
        if self.e.class_type_preds.is_empty() && self.e.g.type_bases.is_empty() {
            return Vec::new();
        }
        let n = env.len();
        let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
        let v = force(&self.e.g, eval(&self.e.g, &vars, ty));
        let Val::Neutral(h, sp) = &v else { return Vec::new() };
        let Some(crate::core::Elim::Field(c, i)) = sp.last() else { return Vec::new() };
        // Its base type's refinement (#360): `Nat`'s, for `i~Nat`.
        let mut out = Vec::new();
        let bases = self.e.g.type_bases.get(&(*c, *i)).cloned().unwrap_or_default();
        if !bases.is_empty() {
            // At the class's arguments and the dictionary in scope.
            let base = Val::Neutral(h.clone(), Rc::new(sp[..sp.len() - 1].to_vec()));
            let dict = quote(&self.e.g, n, &base);
            if let Some(inner) = self.class_env(env, *c, &dict) {
                for b in &bases {
                    out.extend(self.alias_terms(&inner, b, x, xs));
                }
            } else {
                self.gap = true;
            }
        }
        let Some(preds) = self.e.class_type_preds.get(&(*c, *i)).cloned() else { return out };
        let base = Val::Neutral(h.clone(), Rc::new(sp[..sp.len() - 1].to_vec()));
        let dict = quote(&self.e.g, n, &base);
        // The class's parameters, its dictionary, the value.
        let Some(mut inner) = self.class_env(env, *c, &dict) else {
            self.gap = true;
            return out;
        };
        inner.push(Ent::Term(x.to_string(), xs.clone()));
        for p in preds {
            match self.term(&inner, &p.tm) {
                Ok((t, Sort::Bool)) => out.push(t),
                _ => self.gap = true,
            }
        }
        out
    }

    /// What a class's types' predicates and base types are over: the
    /// parameters of the class with constructor `c`, then its dictionary,
    /// `dict` over `env`, one Z3 can't see into too. `None` where the
    /// dictionary has no term, or its sort doesn't say what the class is at.
    fn class_env(&mut self, env: &[Ent], c: ConId, dict: &Tm) -> Option<Vec<Ent>> {
        let (dt, ds) = self.term(env, dict).ok()?;
        let n = self.class_params(c);
        let sargs = match &ds {
            Sort::Data(_, sargs) => sargs,
            Sort::Unin(_, sargs) if self.over_types(self.e.g.cons[c.0 as usize].ty) && sargs.len() >= n => sargs,
            _ => return None,
        };
        let mut inner: Vec<Ent> = sargs.iter().take(n).map(|s| Ent::Ty(s.clone(), None, Bound::Widest)).collect();
        inner.push(Ent::Term(dt, ds));
        Some(inner)
    }

    /// The predicates of the refinement alias `ty` at `x`, as terms.
    fn alias_terms(&mut self, env: &[Ent], ty: &Tm, x: &str, xs: &Sort) -> Vec<String> {
        let (h, args) = ty.spine_cloned();
        let Tm::Def(d) = h else { return Vec::new() };
        let Some(preds) = self.e.alias_preds.get(d).cloned() else {
            // A class's type at a known instance is the instance's, its
            // refinement too: `Seq.Elem String` is `Char`, wherever it is
            // (an alias's base, `(x~a, contains xs x)` at `a` = it).
            if self.e.g.assoc_def(*d).is_none() {
                return Vec::new();
            }
            let n = env.len();
            let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
            return match crate::core::class_type_at(&self.e.g, &eval(&self.e.g, &vars, ty)) {
                Some(v) => self.alias_terms(env, &quote(&self.e.g, n, &v), x, xs),
                None => Vec::new(),
            };
        };
        let mut inner = Vec::new();
        for a in &args {
            // A type the alias captured (`a` of `(x~a, contains xs x)`, at
            // `a` = `Nat` or a type variable) isn't a term: its sort, for the
            // predicates' type arguments.
            inner.push(match self.sort_of(env, a) {
                Ok(s) if self.is_type(a) => Ent::Ty(s, self.desc_key(env, a), Bound::Widest),
                sort => match self.term(env, a) {
                    Ok((t, s)) => Ent::Term(t, s),
                    // A known function or dictionary (an instance's, which a
                    // generic signature's refinement captured at a use,
                    // `Seq.size ys` at `s` = `Bytes`): known, as a call's
                    // argument is, so its predicates name the same function.
                    Err(_) => match sort {
                        Ok(s) => Ent::Ty(s, self.desc_key(env, a), Bound::Widest),
                        Err(_) => match self.known_fun(env, a) {
                            Some(k) => Ent::Known(k),
                            None => match self.known_dict(env, a) {
                                Ok(Some(k)) => Ent::Known(k),
                                _ => Ent::Opaque("alias argument".into()),
                            },
                        },
                    },
                },
            });
        }
        // The base may be refined too: `(x~a, contains xs x)` at `a` = `Char`.
        let mut out = Vec::new();
        let mut base = self.e.g.defs[d.0 as usize].body.clone();
        for _ in &args {
            base = match base {
                Some(Tm::Lam(_, _, _, b)) => Some((*b).clone()),
                _ => None,
            };
        }
        match base {
            Some(Tm::Var(i)) if i < args.len() => out.extend(self.alias_terms(env, &args[args.len() - 1 - i], x, xs)),
            Some(b) if matches!(b.head(), Tm::Def(_)) => out.extend(self.alias_terms(&inner, &b, x, xs)),
            _ => {}
        }
        inner.push(Ent::Term(x.to_string(), xs.clone()));
        for p in preds {
            match self.term(&inner, &p.tm) {
                Ok((t, Sort::Bool)) => out.push(t),
                _ => self.gap = true,
            }
        }
        out
    }

    /// Translate a term over the first `lvl` obligation locals.
    fn term_ctx(&mut self, lvl: usize, t: &Tm) -> Tx<(String, Sort)> {
        let mut env = Vec::with_capacity(lvl);
        for k in 0..lvl {
            env.push(Ent::Opaque(format!("@{k}")));
        }
        // Locals are resolved lazily through `@k` markers.
        self.term(&env, t)
    }

    fn resolve(&mut self, env: &[Ent], i: usize) -> Tx<Ent> {
        match env.get(env.len().wrapping_sub(1 + i)) {
            Some(Ent::Opaque(m)) if m.starts_with('@') => {
                let lvl: usize = m[1..].parse().unwrap_or(0);
                self.local(lvl)
            }
            Some(e) => Ok(e.clone()),
            None => out("an unbound variable"),
        }
    }

    fn is_nat_val(&self, ty: &Val) -> bool {
        crate::core::is_nat(&self.e.g, ty)
    }

    fn is_nat_tm(&self, ty: &Tm) -> bool {
        let h = ty.head();
        match h {
            Tm::Def(d) if Some(*d) == self.e.g.well_known.nat => true,
            Tm::Def(d) => match &self.e.g.defs[d.0 as usize].body {
                Some(b) => {
                    let mut b = b;
                    while let Tm::Lam(_, _, _, x) = b {
                        b = x;
                    }
                    self.is_nat_tm(b)
                }
                None => false,
            },
            Tm::Meta(m) => self.e.g.meta(*m).is_some_and(|v| self.is_nat_val(&v)),
            _ => false,
        }
    }

    /// Every result of `f` is a `Nat`: `∀ args. f args >= 0`, instantiated by
    /// Z3 for each `f` term, including those it makes by unfolding definitions.
    /// Of a function the full query defines (`defined`), a lemma: it
    /// follows from the definition, by induction on its unfolding.
    fn nat_axiom(&mut self, name: &str, args: &[String], defined: bool) {
        let ax = if args.is_empty() {
            format!("(>= {name} 0)")
        } else {
            let vars: Vec<String> = (0..args.len()).map(|k| format!("a{k}")).collect();
            let binds: Vec<String> = vars.iter().zip(args).map(|(v, s)| format!("({v} {s})")).collect();
            let app = format!("({name} {})", vars.join(" "));
            format!("(forall ({}) (! (>= {app} 0) :pattern ({app})))", binds.join(" "))
        };
        self.axioms.insert(name.to_string(), ax);
        if defined {
            self.lemmas.insert(name.to_string());
        }
    }

    /// Is `d`'s result `>= 0` for every solver value of its arguments? For
    /// a declared (uninterpreted) `Nat` function, assuming so is consistent.
    /// For a reflected one, its body must be built from non-negative parts
    /// (`0`, `1 + length rest`), with no precondition, and any recursion
    /// structural: the unfolding is then finite on every solver value, so
    /// the claim follows by induction. (`decreasing` recursion may run
    /// forever on values the program can't build, so it gets no axiom.)
    fn nonneg_fn(&self, d: DefId, stack: &mut Vec<DefId>) -> bool {
        let mut ty = self.e.g.defs[d.0 as usize].ty.clone();
        while let Tm::Pi(_, _, _, _, b, _) = ty {
            ty = (*b).clone();
        }
        if !self.is_nat_tm(&ty) {
            return false;
        }
        if !self.reflected(d) {
            return true;
        }
        let spec = self.e.specs.get(&d);
        if self.e.guessed.contains(&d) || spec.is_some_and(|s| s.measure.is_some() || s.preds.iter().any(|p| !p.is_post)) {
            return false;
        }
        if stack.contains(&d) {
            return true;
        }
        let Some(mut body) = self.e.g.defs[d.0 as usize].body.clone() else { return false };
        while let Tm::Lam(_, _, _, b) = body {
            body = (*b).clone();
        }
        stack.push(d);
        let r = self.nonneg(&body, stack);
        stack.pop();
        r
    }

    /// `t` is `>= 0` for every solver value of its free variables.
    fn nonneg(&self, t: &Tm, stack: &mut Vec<DefId>) -> bool {
        match t {
            Tm::Lit(l @ (Lit::Num(_) | Lit::Big(_))) => l.is_nonneg_int(),
            Tm::PrimApp(Prim::Add | Prim::Mul, xs, _) => xs.iter().all(|x| self.nonneg(x, stack)),
            Tm::PrimApp(Prim::Len, _, _) => true,
            Tm::PrimApp(Prim::Par, xs, _) => xs.iter().all(|x| self.nonneg(x, stack)),
            Tm::Let(_, _, _, _, b) => self.nonneg(b, stack),
            Tm::Case(_, c) => {
                c.branches.iter().all(|(_, _, b)| matches!(b, Tm::Error) || self.nonneg(b, stack))
                    && c.lits.iter().all(|(_, b)| matches!(b, Tm::Error) || self.nonneg(b, stack))
                    && c.default.as_ref().is_none_or(|b| matches!(b, Tm::Error) || self.nonneg(b, stack))
            }
            Tm::App(..) | Tm::Def(_) => {
                let h = t.head();
                let Tm::Def(d) = h else { return false };
                self.nonneg_fn(*d, stack)
            }
            _ => false,
        }
    }

    /// An element of a sequence built of others is an element of one of
    /// them, by where the index falls: of `a ++ b`, one of `a`'s or one of
    /// `b`'s; of a slice, the source's at the slice's offset; of a sequence
    /// of one element, that element. Valid facts about `(seq.nth s i)`, so
    /// Z3 needn't solve the word equation its sequence theory makes of that
    /// element, whose cost depends on the order of its case splits (and so on
    /// how symbols are spelled). Through nested parts too.
    fn index_parts(&mut self, s: &str, i: &str) {
        let Some(part) = self.parts.get(s).cloned() else { return };
        if !self.fact_seen.insert(format!("part-index {s} {i}")) {
            return;
        }
        let at = format!("(seq.nth {s} {i})");
        match part {
            SeqPart::Concat(a, b) => {
                let la = format!("(seq.len {a})");
                let lb = format!("(seq.len {b})");
                let j = format!("(- {i} {la})");
                self.part_fact(format!("(=> (and (<= 0 {i}) (< {i} {la})) (= {at} (seq.nth {a} {i})))"));
                self.part_fact(format!("(=> (and (<= {la} {i}) (< {i} (+ {la} {lb}))) (= {at} (seq.nth {b} {j})))"));
                self.index_parts(&a, i);
                self.index_parts(&b, &j);
            }
            SeqPart::Extract(src, from, n) => {
                let j = format!("(+ {from} {i})");
                self.part_fact(format!(
                    "(=> (and (<= 0 {from}) (<= 0 {i}) (< {i} {n}) (<= (+ {from} {n}) (seq.len {src}))) (= {at} (seq.nth {src} {j})))"
                ));
                self.index_parts(&src, &j);
            }
            SeqPart::Unit(x) => self.part_fact(format!("(=> (= {i} 0) (= {at} {x}))")),
        }
    }

    fn part_fact(&mut self, t: String) {
        self.bound_parts.as_mut().unwrap_or(&mut self.asserts).push(t);
    }

    /// `a ++ b` of sequences, its elements known by `index_parts`.
    fn seq_concat(&mut self, a: &str, b: &str) -> String {
        let t = format!("(seq.++ {a} {b})");
        if !self.in_def || self.bound_parts.is_some() {
            self.parts.insert(t.clone(), SeqPart::Concat(a.into(), b.into()));
        }
        t
    }

    /// The `n` elements of `src` from `from`, known by `index_parts`.
    fn seq_extract(&mut self, src: &str, from: &str, n: &str) -> String {
        let t = format!("(seq.extract {src} {from} {n})");
        if !self.in_def || self.bound_parts.is_some() {
            self.parts.insert(t.clone(), SeqPart::Extract(src.into(), from.into(), n.into()));
        }
        t
    }

    /// The sequence of the one element `x`, known by `index_parts`.
    fn seq_unit(&mut self, x: &str) -> String {
        let t = format!("(seq.unit {x})");
        if !self.in_def || self.bound_parts.is_some() {
            self.parts.insert(t.clone(), SeqPart::Unit(x.into()));
        }
        t
    }

    fn nat_fact(&mut self, t: &str) {
        if !self.in_def && self.first_met(t) {
            self.reached_facts(vec![format!("(>= {t} 0)")]);
        }
    }

    /// Give the query `facts`, what is known of a value because the program
    /// has it: they hold where it is reached (`path`). In another arm there
    /// is no such value, and what Z3 has for it (`Some`'s field, of a
    /// `None`) is of no type.
    fn reached_facts(&mut self, facts: Vec<String>) {
        for t in facts {
            self.asserts.push(implies(&self.path, t));
        }
    }

    /// `f`, translating what is reached only where `conds` hold.
    fn reached_under<R>(&mut self, conds: &[String], f: impl FnOnce(&mut Self) -> R) -> R {
        let n = self.path.len();
        self.path.extend_from_slice(conds);
        let r = f(self);
        self.path.truncate(n);
        r
    }

    /// Whether `what` is met for the first time where it is reached
    /// (`path`): its facts aren't given there yet, nor everywhere.
    fn first_met(&mut self, what: &str) -> bool {
        !self.fact_seen.contains(what) && self.fact_seen.insert(self.at_path(what))
    }

    /// `what`, told apart by the conditions it is reached under.
    fn at_path(&self, what: &str) -> String {
        if self.path.is_empty() {
            return what.to_string();
        }
        format!("{what} if {}", self.path.join(" "))
    }

    fn term(&mut self, env: &[Ent], t: &Tm) -> Tx<(String, Sort)> {
        let r = self.term_of(env, t);
        if let Ok((_, s)) = &r {
            if !self.in_def && !self.uses.contains(s) {
                self.uses.insert(s.clone());
            }
        }
        r
    }

    fn term_of(&mut self, env: &[Ent], t: &Tm) -> Tx<(String, Sort)> {
        match t {
            Tm::Var(i) => match self.resolve(env, *i)? {
                Ent::Term(n, s) => Ok((n, s)),
                Ent::Ty(..) | Ent::TyFun(..) | Ent::TyVar(_) => out("a type used as a value"),
                Ent::Known(k) if self.known_values.contains(&k) => {
                    let tm = self.known.get(&k).cloned().ok_or(Outside::Phrase(VALUE_TYPE))?;
                    self.term(&[], &tm)
                }
                Ent::Known(_) => out("a function used as a value"),
                Ent::Opaque(w) if w == VALUE_TYPE => out(VALUE_TYPE),
                Ent::Opaque(w) => Err(Outside::Of(text!("a value the prover can't see ({})", verbatim(w)))),
            },
            Tm::Meta(m) => match self.e.g.meta(*m) {
                Some(v) => {
                    let tm = quote(&self.e.g, env.len(), &v);
                    self.term(env, &tm)
                }
                None => out("an unsolved unknown"),
            },
            Tm::Lit(Lit::Num(n)) => Ok((smt_int(*n), Sort::Int)),
            Tm::Lit(Lit::Big(n)) => Ok((smt_int((**n).clone()), Sort::Int)),
            // A constructor or tuple known at compile time, of any size: left
            // out (an obligation that mentions one isn't given its value).
            Tm::Known(_) => out("a value known at compile time"),
            Tm::Lit(Lit::Str(s)) => {
                Ok((self.string_literal(s), Sort::Str))
            }
            Tm::Lit(Lit::Bytes(b)) => {
                self.literal_utf8(b);
                Ok((smt_bytes(b), Sort::Seq(Box::new(Sort::Int))))
            }
            Tm::Field(x, c, i, _) => {
                // A field of a value built here (a known instance's
                // dictionary): the value given for it.
                if !matches!(self.e.g.cons[c.0 as usize].fields[*i].3, Tm::Pi(..)) {
                    if let Some(a) = self.built_field(x, *c, *i) {
                        return self.term(env, &a);
                    }
                }
                let (xt, xs) = self.term(env, x)?;
                // A string's one field is its bytes (#170).
                if xs == Sort::Str {
                    return Ok((self.bytes_of(&xt), Sort::Seq(Box::new(Sort::Int))));
                }
                // A clause (`made_clause`) of a dictionary Z3 can't see
                // into: a function of it, the same for every call, giving
                // the clause's dictionary.
                if let (Sort::Unin(_, sargs), true) = (&xs, self.made_clause(*c, *i)) {
                    let class = self.e.g.cons[c.0 as usize].ty;
                    if let Some(r) = self.clause_sort(class, *i, sargs)? {
                        let unit = self.sort_of(&[], &crate::core::unit_ty_tm(&self.e.g))?;
                        let s = Sort::Fun(Box::new(unit), Box::new(r.clone()));
                        let name = sym(&format!("{}@{}", sel_sym(self.e, *c, *i).trim_matches('|'), xs.render(self.e)));
                        self.funs.insert(name.clone(), format!("(declare-fun {name} ({}) {})", xs.render(self.e), r.render(self.e)));
                        return Ok((format!("((as const {}) ({name} {xt}))", s.render(self.e)), s));
                    }
                }
                let Sort::Data(id, sargs) = &xs else { return out("a field of a non-record") };
                if *id != self.e.g.cons[c.0 as usize].ty {
                    return Err(self.ill_sorted());
                }
                // A clause's dictionary (`made_clause`): a function of the
                // dictionary, the same for every call.
                if self.made_clause(*c, *i) {
                    let fs = {
                        let senv = self.sort_env(self.e.g.cons[c.0 as usize].ty, sargs);
                        self.con_fields_as(*c, &senv, true)?
                    };
                    let Some((_, s)) = fs.iter().find(|(k, _)| k == i).cloned() else {
                        return out("a type-valued field");
                    };
                    let Sort::Fun(_, r) = &s else { return out("a class's clause whose instance it can't name") };
                    let name = sym(&format!("{}@{}", sel_sym(self.e, *c, *i).trim_matches('|'), xs.render(self.e)));
                    self.funs.insert(name.clone(), format!("(declare-fun {name} ({}) {})", xs.render(self.e), r.render(self.e)));
                    return Ok((format!("((as const {}) ({name} {xt}))", s.render(self.e)), s));
                }
                let fs = {
                    let senv = self.sort_env(self.e.g.cons[c.0 as usize].ty, sargs);
                    self.con_fields(*c, &senv)?
                };
                let Some((_, s)) = fs.iter().find(|(k, _)| k == i).cloned() else {
                    return out("a type-valued field");
                };
                let whole = t;
                let t = format!("({} {xt})", self.sel_at(*c, *i, sargs));
                // One read at its type, which its record's type says.
                if is_held(&s) {
                    let ty = self.type_of(env, whole).ok_or(Outside::Phrase(VALUE_TYPE))?;
                    let tm = quote(&self.e.g, ty.env.len(), &ty.ty);
                    let s = self.sort_of(&ty.env, &tm)?;
                    let t = format!("({} {t})", self.held(&s).0);
                    if !self.in_def && self.first_met(&t) {
                        let facts = self.apart(|b| b.value_terms(&ty.env, &tm, &t, &s));
                        self.reached_facts(facts);
                        if let Sort::Data(..) = &s {
                            self.real_values.push((t.clone(), s.clone(), self.path.clone()));
                        }
                    }
                    self.term_tys.entry(t.clone()).or_insert(ty);
                    return Ok((t, s));
                }
                // A field has what its declared type says (`value_terms`), at
                // the sorts of the type's parameters: a local of the record's
                // type has more, with its type's arguments.
                if !self.in_def && self.first_met(&t) {
                    let rec = self.e.g.cons[c.0 as usize].ty;
                    let mut fenv = self.sort_env(rec, sargs);
                    let senv = fenv.clone();
                    for j in 0..*i {
                        match fs.iter().find(|(k, _)| *k == j) {
                            Some((_, js)) if is_held(js) => fenv.push(Ent::Opaque(VALUE_TYPE.into())),
                            Some((_, js)) => fenv.push(Ent::Term(format!("({} {xt})", self.sel_at(*c, j, sargs)), js.clone())),
                            None => {
                                let js = self.type_field_sort(*c, j, &senv);
                                fenv.push(Ent::Ty(js, None, Bound::Widest));
                            }
                        }
                    }
                    let fty = self.e.g.cons[c.0 as usize].fields[*i].3.clone();
                    let facts = self.value_terms(&fenv, &fty, &t, &s);
                    self.reached_facts(facts);
                    if let Sort::Data(..) = &s {
                        self.real_values.push((t.clone(), s.clone(), self.path.clone()));
                    }
                }
                Ok((t, s))
            }
            Tm::Let(_, _, ty, v, b) => {
                // Substituted rather than `let`-bound, so terms collected inside
                // (postconditions of calls) stay closed.
                let mut env2 = env.to_vec();
                // A type (an instance's class parameter by its name, #161).
                if self.is_type(ty) {
                    env2.push(Ent::Ty(self.sort_of(env, v)?, self.desc_key(env, v), Bound::Widest));
                } else if let Ok(s @ Sort::Fun(..)) = self.sort_of(env, ty) {
                    // A function value (§7.3): known if it is closed, so a
                    // call of it is its body, as a lambda applied where it is
                    // written; else Z3's `lambda`, over the locals it uses.
                    match self.known_fun(env, v) {
                        Some(k) => env2.push(Ent::Known(k)),
                        None => {
                            let vt = self.fun_value(env, v, &s)?;
                            env2.push(Ent::Term(vt, s));
                        }
                    }
                } else {
                    let (vt, vs) = self.term(env, v)?;
                    if !self.in_def || (self.has_held(&vs) && self.type_of(env, v).is_some()) {
                        let vars = (0..env.len()).map(Val::var).collect::<crate::core::Env>();
                        self.term_tys.entry(vt.clone()).or_insert_with(|| Typed { env: Rc::new(env.to_vec()), ty: eval(&self.e.g, &vars, ty) });
                    }
                    env2.push(Ent::Term(vt, vs));
                }
                self.term(&env2, b)
            }
            // A known instance's clause's dictionary, made (`() -> d`):
            // the dictionary it gives (`known_dict_field`).
            Tm::App(..) | Tm::Def(_) | Tm::Con(_) => self.app(env, t),
            Tm::ConApp(c, args) => {
                let args: Vec<Tm> = args.clone();
                self.con_app(env, *c, &args)
            }
            Tm::PrimApp(Prim::Forall(_), args, _) if args.len() == 1 && self.promise.is_some() => self.promised(env, &args[0]),
            Tm::PrimApp(Prim::Forall(_) | Prim::SameValues, args, _) if args.len() == 1 => self.forall(env, &args[0]),
            Tm::PrimApp(Prim::Have, args, _) => self.term(env, &args[1]),
            Tm::PrimApp(p, args, _) => self.prim(env, p, args),
            Tm::Case(s, c) => self.case(env, s, c),
            Tm::Lam(..) => out("a lambda"),
            Tm::Error => Err(Outside::type_error()),
            _ => out("a type used as a value"),
        }
    }

    /// A term of sort `have` where one of sort `want` is needed: a type
    /// error the type checker reported, whose term it kept (§7.3). Sorts
    /// are the same for Z3 if they are written the same (a string is its
    /// bytes).
    fn expect(&self, have: &Sort, want: &Sort) -> Tx<()> {
        if have == want || have.render(self.e) == want.render(self.e) {
            Ok(())
        } else {
            Err(self.ill_sorted())
        }
    }

    /// A term whose parts' sorts don't fit its place: a type error (§7.3),
    /// counted, since a program without type errors has none.
    fn ill_sorted(&self) -> Outside {
        self.e.ill_sorted.set(self.e.ill_sorted.get() + 1);
        Outside::type_error()
    }

    /// A predicate: a term of sort `Bool`.
    fn prop(&mut self, env: &[Ent], t: &Tm) -> Tx<String> {
        let (t, s) = self.term(env, t)?;
        self.expect(&s, &Sort::Bool)?;
        Ok(t)
    }

    fn sort_env(&mut self, id: TyId, sargs: &[Sort]) -> Vec<Ent> {
        let params = &self.e.g.tys[id.0 as usize].params;
        let n = params.iter().filter(|(_, t)| self.is_type(t)).count();
        let mut k = 0;
        // The sorts of the header's dictionaries' class types follow.
        let mut next = n;
        (0..params.len())
            .map(|j| {
                if self.is_type(&params[j].1) {
                    k += 1;
                    Ent::Ty(sargs.get(k - 1).cloned().unwrap_or(Sort::Int), None, Bound::Widest)
                } else if let Some((dty, ords, m)) = self.header_dict(id, j) {
                    let mut ds: Vec<Sort> = ords.iter().map(|o| sargs.get(*o).cloned().unwrap_or(Sort::Int)).collect();
                    ds.extend((next..next + m).map(|i| sargs.get(i).cloned().unwrap_or(Sort::Int)));
                    next += m;
                    Ent::Term(String::new(), self.data(dty, ds))
                } else {
                    Ent::Opaque("value parameter".into())
                }
            })
            .collect()
    }

    /// The value given for field `i` of constructor `c` where `x` is that
    /// constructor applied (`C p… f…`).
    fn built_field(&self, x: &Tm, c: ConId, i: usize) -> Option<Tm> {
        let np = self.e.g.arity_ty(self.e.g.cons[c.0 as usize].ty);
        match x {
            Tm::ConApp(c2, args) if *c2 == c => args.get(np + i).cloned(),
            Tm::App(..) => {
                let mut args = Vec::new();
                let mut h = x;
                while let Tm::App(f, a, _, _, _) = h {
                    args.push(a);
                    h = f;
                }
                args.reverse();
                match h {
                    Tm::Con(c2) if *c2 == c => args.get(np + i).map(|a| Tm::clone(a)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn con_app(&mut self, env: &[Ent], c: ConId, args: &[Tm]) -> Tx<(String, Sort)> {
        let e = self.e;
        let wk = &e.g.well_known;
        if Some(c) == wk.true_con {
            return Ok(("true".into(), Sort::Bool));
        }
        if Some(c) == wk.false_con {
            return Ok(("false".into(), Sort::Bool));
        }
        let ci = self.e.g.cons[c.0 as usize].fields.clone();
        let id = self.e.g.cons[c.0 as usize].ty;
        let np = self.e.g.arity_ty(id);
        if args.len() < np + ci.len() {
            return out("a partially applied constructor");
        }
        // The string whose bytes are given (#170).
        if Some(id) == wk.string {
            let (t, s) = self.term(env, &args[np])?;
            self.expect(&s, &Sort::Seq(Box::new(Sort::Int)))?;
            return Ok((self.text_of(&t), Sort::Str));
        }
        let sort = {
            let ptys: Vec<Tm> = args[..np].to_vec();
            self.ty_sort(env, id, &ptys)?
        };
        let Sort::Data(_, sargs) = &sort else { return out("a constructor of an abstract type") };
        let senv = self.sort_env(id, sargs);
        let fs = self.con_fields(c, &senv)?;
        // A class's type is a sort of its own in its dictionary's fields
        // (`Seq.Elem s`), which a known type (`Int`) can't stand for: a
        // dictionary whose functions use its class's types can't be built.
        for k in 0..ci.len() {
            if self.e.g.is_type_field(c, k) {
                if let Sort::Unin(n, _) = self.type_field_sort(c, k, &senv) {
                    if fs.iter().any(|(_, s)| s.mentions(&n)) {
                        return out("an instance whose functions use its class's types");
                    }
                }
            }
        }
        let mut ts = Vec::new();
        for (k, s) in &fs {
            if is_held(s) {
                // At the sort its type has there, as it is read.
                let vars = (0..env.len()).map(Val::var).collect::<crate::core::Env>();
                let vals: Vec<Val> = args[..np + k].iter().map(|a| eval(&self.e.g, &vars, a)).collect();
                let fty = quote(&self.e.g, env.len(), &eval(&self.e.g, &crate::core::Env::from(vals), &ci[*k].3));
                let want = self.sort_of(env, &fty)?;
                let (t, ts1) = self.term(env, &args[np + k])?;
                self.expect(&ts1, &want)?;
                let t = self.hold(&t, &want)?;
                ts.push(t);
                continue;
            }
            let t = match s {
                // A clause's dictionary: not held (`made_clause`).
                _ if self.made_clause(c, *k) => self.term(env, &crate::core::unit_tm(&self.e.g))?.0,
                Sort::Fun(..) => self.fun_value(env, &args[np + k], s)?,
                _ => {
                    let (t, ts) = self.term(env, &args[np + k])?;
                    self.expect(&ts, s)?;
                    t
                }
            };
            ts.push(t);
        }
        let head = format!("(as {} {})", self.con_at(c, sargs), sort.render(self.e));
        let t = if ts.is_empty() { head } else { format!("({head} {})", ts.join(" ")) };
        // A value the program has is of its type.
        if self.has_held(&sort) {
            let vars = (0..env.len()).map(Val::var).collect::<crate::core::Env>();
            let ty = Tm::TyConApp(id, args[..np].to_vec());
            self.term_tys.entry(t.clone()).or_insert_with(|| Typed { env: Rc::new(env.to_vec()), ty: eval(&self.e.g, &vars, &ty) });
            if !self.in_def && self.first_met(&t) {
                if let Some((p, vs)) = self.dom_pred(env, &ty, DomOf::Data(id, sargs), &sort) {
                    self.reached_facts(vec![format!("({p} {t}{vs})")]);
                }
            }
        }
        Ok((t, sort))
    }

    fn app(&mut self, env: &[Ent], t: &Tm) -> Tx<(String, Sort)> {
        let mut args: Vec<(Tm, Mult)> = Vec::new();
        let mut h = t;
        while let Tm::App(f, a, _, m, _) = h {
            args.push(((**a).clone(), *m));
            h = f;
        }
        args.reverse();
        match h {
            Tm::Con(c) => {
                let a: Vec<Tm> = args.into_iter().map(|x| x.0).collect();
                self.con_app(env, *c, &a)
            }
            Tm::Def(d) => {
                // A call giving back a function, applied: that function
                // applied (`(the (Int -> Int) f) x`).
                if let Tm::App(f, a, i, m, p) = t {
                    if let Some((f, _)) = self.given_back(f) {
                        return self.term(env, &Tm::App(Rc::new(f), a.clone(), *i, *m, *p));
                    }
                }
                // A lambda given with its type written is the lambda.
                for (a, _) in args.iter_mut().filter(|(_, m)| *m != Mult::Zero) {
                    let mut x = a.clone();
                    while let Some((y, _)) = self.given_back(&x) {
                        x = y;
                    }
                    if matches!(x, Tm::Lam(..)) {
                        *a = x;
                    }
                }
                self.def_app(env, *d, &args)
            }
            Tm::Var(i) => match self.resolve(env, *i)? {
                Ent::Known(k) => {
                    let f = self.known.get(&k).cloned().ok_or(Outside::Phrase("an unknown function"))?;
                    self.apply_given(env, &f, &args)
                }
                Ent::Term(ft, s @ Sort::Fun(..)) => self.select(env, &ft, &s, &args),
                _ => out("an application of a non-function"),
            },
            // A lambda applied where it is written, under the locals it may use.
            Tm::Lam(..) => self.apply_known(env, env, h, &args),
            // A function from a value built here (a known instance's
            // dictionary, `Seq.size` at `Seq (Array Int)`): that function
            // applied, without building the value.
            Tm::Field(x, c, i, _) if self.built_field(x, *c, *i).is_some() => {
                let mut app = self.built_field(x, *c, *i).unwrap();
                for (a, m) in args {
                    let icit = if m == Mult::Zero { crate::core::Icit::Impl } else { crate::core::Icit::Expl };
                    app = Tm::App(Rc::new(app), Rc::new(a), icit, m, crate::core::Pos::NONE);
                }
                self.term(env, &app)
            }
            // A `match` (an `if`) or a `let` choosing the function: the
            // arguments pushed into its arms, `(if c then f else g) x` being
            // `if c then f x else g x`, so each arm's function is applied
            // where it is written (a lambda, a known function, #971).
            Tm::Case(..) | Tm::Let(..) => self.term(env, &push_app(h, &args)),
            Tm::Field(..) => {
                let (ft, s) = self.term(env, h)?;
                self.select(env, &ft, &s, &args)
            }
            Tm::Meta(m) if self.e.g.meta(*m).is_some() => {
                let z = self.zonk(env.len(), t);
                if has_meta(&z) {
                    return out("an unsolved unknown");
                }
                self.term(env, &z)
            }
            _ => out("an unsupported application"),
        }
    }

    /// The sorts of a `forall`'s variables, over the obligation's locals.
    fn forall_sorts(&mut self, lvl: usize, pi: &Tm) -> Tx<Vec<Sort>> {
        let mut inner: Vec<Ent> = (0..lvl).map(|k| Ent::Opaque(format!("@{k}"))).collect();
        let mut out_ = Vec::new();
        let mut t = pi.clone();
        while let Tm::Pi(_, _, _, a, b, _) = t {
            let s = self.sort_of(&inner, &a)?;
            inner.push(Ent::Term(String::new(), s.clone()));
            out_.push(s);
            t = (*b).clone();
        }
        Ok(out_)
    }

    /// A `forall`'s body at the given values, if its variables have those
    /// sorts, and what the values must satisfy to be in its variables'
    /// types (`domain_terms`): to be assumed of them where the `forall` is
    /// proved, and the condition under which it holds of them where it is
    /// a premise (#115).
    fn forall_body_at(&mut self, lvl: usize, pi: &Tm, names: &[String], sorts: &[Sort]) -> Tx<Option<(String, Vec<String>)>> {
        let mut inner: Vec<Ent> = (0..lvl).map(|k| Ent::Opaque(format!("@{k}"))).collect();
        let mut guards = Vec::new();
        let mut left = false;
        let mut tys: Vec<(String, Typed)> = Vec::new();
        let mut t = pi.clone();
        let mut k = 0;
        while let Tm::Pi(_, _, _, a, b, _) = t {
            let s = self.sort_of(&inner, &a)?;
            if sorts.get(k) != Some(&s) {
                return Ok(None);
            }
            let gap = std::mem::replace(&mut self.gap, false);
            guards.extend(self.domain_terms(&inner, &a, &names[k], &s));
            left |= std::mem::replace(&mut self.gap, gap);
            let vars = (0..inner.len()).map(Val::var).collect::<crate::core::Env>();
            if names[k].starts_with("|forall.") {
                self.shown_tys.insert(names[k].clone(), Typed { env: Rc::new(inner.clone()), ty: eval(&self.e.g, &vars, &a) });
            }
            if self.has_held(&s) {
                tys.push((names[k].clone(), Typed { env: Rc::new(inner.clone()), ty: eval(&self.e.g, &vars, &a) }));
            }
            inner.push(Ent::Term(names[k].clone(), s));
            t = (*b).clone();
            k += 1;
        }
        if k != sorts.len() {
            return Ok(None);
        }
        // Where something their types say can't be stated, that they are of
        // them is a condition of its own, of which nothing else is known.
        if left {
            let c = sym(&format!("in-forall#{}", self.consts.len()));
            self.consts.push(format!("(declare-const {c} Bool)"));
            guards.push(c);
        }
        // Its body is about values of its variables' types: another
        // `forall` given at the same values may have others.
        let saved = (!tys.is_empty()).then(|| self.term_tys.clone());
        self.term_tys.extend(tys);
        let r = self.reached_under(&guards, |b| b.term(&inner, &t));
        if let Some(saved) = saved {
            self.term_tys = saved;
        }
        let (bt, bs) = r?;
        Ok((bs == Sort::Bool).then_some((bt, guards)))
    }

    /// `a and b`, `a or b` and `a implies b`: which, and `a` and `b`.
    fn connective<'t>(&self, t: &'t Tm) -> Option<(Conn, &'t Tm, &'t Tm)> {
        connective(self.wk(), t)
    }

    /// The goal `t` with each `forall` in a positive place (the goal, under
    /// `and` or `or`, after `implies`) at fresh values (#632, #912), whose
    /// names and sorts are added to `sets`. What the whole goal's values
    /// must satisfy to be in its variables' types is added to `facts`; a
    /// `forall` inside, true of every value outside them, holds where they
    /// are.
    fn goal_at_fresh(&mut self, lvl: usize, t: &Tm, whole: bool, sets: &mut Vec<(Vec<String>, Vec<Sort>)>, facts: &mut Vec<String>) -> Tx<String> {
        if let Tm::PrimApp(Prim::Forall(_), a, _) = t {
            if let [pi] = a.as_slice() {
                let one = merged(self.wk(), pi);
                let outer = pis(pi);
                let pi = one.as_ref().unwrap_or(pi);
                let sorts = self.forall_sorts(lvl, pi)?;
                let first = self.goal_vars;
                let names: Vec<String> = (0..sorts.len()).map(|k| format!("|forall.{}|", first + k)).collect();
                for (n, s) in names.iter().zip(&sorts) {
                    self.consts.push(format!("(declare-const {n} {})", s.render(self.e)));
                    // Named past the context, in `goal_vars`' order.
                    self.shown.push((n.clone(), self.shown_name(self.ctx_src.len() + self.goal_vars), s.clone()));
                    self.goal_vars += 1;
                    if *s == Sort::Str {
                        self.string_vars.push(n.clone());
                    }
                }
                let (g, domain) = self.forall_body_at(lvl, pi, &names, &sorts)?.ok_or(Outside::Phrase("a `forall`"))?;
                // A fact over the outer one's variables only is given too.
                if one.is_some() {
                    sets.push((names[..outer].to_vec(), sorts[..outer].to_vec()));
                }
                sets.push((names, sorts));
                if whole {
                    facts.extend(domain);
                    return Ok(g);
                }
                return Ok(implies(&domain, g));
            }
        }
        if has_forall(t) {
            if let Some((conn, a, b)) = self.connective(t) {
                // Where the goal is false, `a` said of fresh values is false
                // when `a` is, so it is where `b` is reached.
                let a = match conn {
                    Conn::And | Conn::Or => self.goal_at_fresh(lvl, a, false, sets, facts)?,
                    Conn::Implies => self.bool_ctx(lvl, a)?,
                };
                let b = self.reached_under(&[conn.then(&a)], |x| x.goal_at_fresh(lvl, b, false, sets, facts))?;
                return Ok(conn.said(&a, &b));
            }
        }
        self.bool_ctx(lvl, t)
    }

    /// `t`, a `Bool` over the obligation's locals.
    fn bool_ctx(&mut self, lvl: usize, t: &Tm) -> Tx<String> {
        let (g, s) = self.term_ctx(lvl, t)?;
        if s != Sort::Bool {
            return out("a goal that is not a `Bool`");
        }
        Ok(g)
    }

    /// A fact with a `forall` in it: each `forall` in a positive place
    /// given at each of `sets`' values over the same types, never as a
    /// quantified formula (#632, #912); one given at none is `true`. `None`
    /// for a `forall` in any other place.
    fn fact_at_fresh(&mut self, lvl: usize, t: &Tm, sets: &[(Vec<String>, Vec<Sort>)]) -> Option<String> {
        if let Tm::PrimApp(Prim::Forall(_), a, _) = t {
            let [pi] = a.as_slice() else { return None };
            let one = merged(self.wk(), pi);
            let mut at: Vec<String> = sets.iter().filter_map(|(n, s)| self.premise_at(lvl, pi, n, s)).collect();
            if let Some(one) = &one {
                at.extend(sets.iter().filter_map(|(n, s)| self.premise_at(lvl, one, n, s)));
            }
            return Some(match at.len() {
                0 => "true".to_string(),
                1 => at.into_iter().next().unwrap_or_default(),
                _ => format!("(and {})", at.join(" ")),
            });
        }
        if !has_forall(t) {
            return self.bool_ctx(lvl, t).ok();
        }
        let (conn, a, b) = self.connective(t)?;
        // The fact holds, so `a` is false where what is said of it is.
        let a = match conn {
            Conn::And | Conn::Or => self.fact_at_fresh(lvl, a, sets)?,
            Conn::Implies if has_forall(a) => return None,
            Conn::Implies => self.bool_ctx(lvl, a).ok()?,
        };
        let b = self.reached_under(&[conn.then(&a)], |x| x.fact_at_fresh(lvl, b, sets))?;
        Some(conn.said(&a, &b))
    }

    /// A `forall` premise at the values `forall_body_at` gave it: its body
    /// where they are in its variables' types.
    fn premise_at(&mut self, lvl: usize, pi: &Tm, names: &[String], sorts: &[Sort]) -> Option<String> {
        let (b, guards) = self.forall_body_at(lvl, pi, names, sorts).ok()??;
        Some(implies(&guards, b))
    }

    /// Proving `xs == ys` for arrays or bytes (#75): they are equal if their
    /// lengths are and so are their elements at a fresh index `w`, which is
    /// how an equality follows from a `forall` over the indexes. The
    /// disjunction to add to the goal, and each `forall` in scope over one
    /// `Nat` or `Int` given at `w` when `w` is an index. Z3 alone doesn't
    /// conclude that two sequences are equal from their elements.
    fn extensional(&mut self, lvl: usize, goal: &Tm, facts: &ObFacts) -> Tx<Option<(String, Vec<String>)>> {
        let Tm::PrimApp(Prim::Eq, sides, _) = goal else { return Ok(None) };
        if sides.len() < 2 {
            return Ok(None);
        }
        let (a, sa) = self.term_ctx(lvl, &sides[0])?;
        if !matches!(sa, Sort::Seq(_)) {
            return Ok(None);
        }
        let (b, sb) = self.term_ctx(lvl, &sides[1])?;
        self.expect(&sb, &sa)?;
        let w = "|ext.index|".to_string();
        self.consts.push(format!("(declare-const {w} Int)"));
        let inside = format!("(and (<= 0 {w}) (< {w} (seq.len {a})))");
        let ext = format!("(and (= (seq.len {a}) (seq.len {b})) (=> {inside} (= (seq.nth {a} {w}) (seq.nth {b} {w}))))");
        let (nat, int) = (self.wk().nat, self.wk().int);
        let mut at = Vec::new();
        for f in facts.iter() {
            let Tm::PrimApp(Prim::Forall(_), fa, _) = self.quote_ctx(lvl, f) else { continue };
            let [pi] = fa.as_slice() else { continue };
            let Tm::Pi(_, _, _, dom, body, _) = pi else { continue };
            // One variable, whose every value in range is an index: a
            // refinement of `Int` would hold of fewer.
            let index = match self.zonk(lvl, dom) {
                Tm::Def(d) => Some(d) == nat,
                Tm::TyCon(t) => Some(t) == int,
                Tm::TyConApp(t, ref args) => args.is_empty() && Some(t) == int,
                _ => false,
            };
            if !index || matches!(**body, Tm::Pi(..)) {
                continue;
            }
            if let Some(b) = self.premise_at(lvl, pi, std::slice::from_ref(&w), &[Sort::Int]) {
                at.push(format!("(=> {inside} {b})"));
            }
        }
        Ok(Some((ext, at)))
    }

    /// `forall x y : …` (#632): proved (so Z3 refutes its negation with
    /// fresh values, without quantifier instantiation), and assumed only to
    /// check a counterexample (#77), or as what a type equation says
    /// (`Prim::SameValues`). Its variables range over their types:
    /// a `Nat` is non-negative and a refinement's predicates hold (#112).
    fn forall(&mut self, env: &[Ent], pi: &Tm) -> Tx<(String, Sort)> {
        let d = self.binder_mark();
        let mut inner = env.to_vec();
        let mut binds = Vec::new();
        let mut guards = Vec::new();
        let mut t = pi.clone();
        let mut k = 0;
        while let Tm::Pi(_, _, _, a, b, _) = t {
            let s = self.sort_of(&inner, &a)?;
            let n = format!("|all{d}.{k}|");
            binds.push(format!("({n} {})", s.render(self.e)));
            guards.extend(self.domain_terms(&inner, &a, &n, &s));
            inner.push(Ent::Term(n, s));
            t = (*b).clone();
            k += 1;
        }
        let saved = self.in_def;
        self.in_def = true;
        self.lam_depth += 1;
        let r = self.term(&inner, &t);
        self.lam_depth -= 1;
        self.in_def = saved;
        let (bt, bs) = r?;
        if bs != Sort::Bool || binds.is_empty() {
            return out("a `forall` that is not a `Bool`");
        }
        let all = format!("(forall ({}) {})", binds.join(" "), implies(&guards, bt));
        Ok((name_binders(&all, &d), Sort::Bool))
    }

    /// A callee's postcondition's `forall`, assumed of the call (#1107): a
    /// fact of every value of its variables' types, which Z3 uses wherever
    /// the query reads the call's result as the statement does (`reads`).
    /// `true`, nothing given, where a variable's type says something the
    /// prover can't state: the fact would be of values it needn't hold of.
    fn promised(&mut self, env: &[Ent], pi: &Tm) -> Tx<(String, Sort)> {
        let nothing = Ok(("true".to_string(), Sort::Bool));
        let Some(Ent::Term(call, _)) = self.promise.and_then(|k| env.get(k)).cloned() else { return nothing };
        let mark = self.binder_mark();
        let (mut inner, mut names, mut sorts, mut guards) = (env.to_vec(), Vec::new(), Vec::new(), Vec::new());
        let mut t = merged(self.wk(), pi).unwrap_or_else(|| pi.clone());
        while let Tm::Pi(_, _, _, a, b, _) = t {
            let s = self.sort_of(&inner, &a)?;
            let n = format!("|all{mark}.{}|", names.len());
            let Some(g) = self.guard_terms(&inner, &a, &n, &s) else { return nothing };
            guards.extend(g);
            inner.push(Ent::Term(n.clone(), s.clone()));
            names.push(n);
            sorts.push(s);
            t = (*b).clone();
        }
        // A read of `a ++ b` or of a slice at a variable is of its parts, as
        // one the query makes is (`index_parts`).
        let saved = (self.bound_parts.replace(Vec::new()), self.fact_seen.clone());
        let said = self.under_forall(&names, &sorts, &mark, &guards, |x| x.term(&inner, &t));
        self.fact_seen = saved.1;
        let parts = std::mem::replace(&mut self.bound_parts, saved.0).unwrap_or_default();
        let (said, s) = said?;
        if s != Sort::Bool {
            return out("a `forall` that is not a `Bool`");
        }
        let body = implies(&guards, said);
        let at = reads(&body, &names, &call);
        if at.is_empty() {
            return nothing;
        }
        // Z3 rewrites `seq.nth` to a conditional on whether the index is in
        // range, which a trigger of `seq.nth` then never matches at an index
        // it can't decide: the trigger is the read in range.
        let at: String = at
            .iter()
            .map(|p| format!(" :pattern ({})", p.iter().map(|x| super::print_sx(x).replace("(seq.nth ", "(seq.nth_i ")).collect::<Vec<_>>().join(" ")))
            .collect();
        let body = if parts.is_empty() { body } else { format!("(and {body} {})", parts.join(" ")) };
        let binds: Vec<String> = names.iter().zip(&sorts).map(|(n, s)| format!("({n} {})", s.render(self.e))).collect();
        Ok((name_binders(&format!("(forall ({}) (! {body}{at}))", binds.join(" ")), &mark), Sort::Bool))
    }

    /// `f`, translating under a `forall` over `names`, reached where
    /// `guards` hold. A call it makes of them has its callee's
    /// postcondition, wherever Z3 has that call (`lam_axioms`).
    fn under_forall<R>(&mut self, names: &[String], sorts: &[Sort], mark: &str, guards: &[String], f: impl FnOnce(&mut Self) -> Tx<R>) -> Tx<R> {
        // In a definition's axiom, its parameters would be free in them.
        let top = !self.in_def && self.lam_depth == 0;
        let saved_posts = if top { self.lam_posts.replace((Vec::new(), HashSet::new())) } else { None };
        let saved = std::mem::replace(&mut self.in_def, true);
        self.lam_depth += 1;
        let r = self.reached_under(guards, f);
        self.lam_depth -= 1;
        self.in_def = saved;
        if top {
            let posts = std::mem::replace(&mut self.lam_posts, saved_posts).map(|p| p.0).unwrap_or_default();
            if r.is_ok() {
                self.lam_axioms(posts, names, sorts, mark);
            }
        }
        r
    }

    /// Apply the function value `ft` (of sort `s`) to `args` (#630).
    fn select(&mut self, env: &[Ent], ft: &str, s: &Sort, args: &[(Tm, Mult)]) -> Tx<(String, Sort)> {
        let mut app = ft.to_string();
        let mut sort = s.clone();
        let mut ats = Vec::new();
        for (a, m) in args {
            if *m == Mult::Zero {
                continue;
            }
            let Sort::Fun(p, r) = sort else { return out("an application of a non-function") };
            // A function argument is a function value: a lambda is Z3's
            // `lambda`, inside a reflected body too (#231).
            let arg = if matches!(*p, Sort::Fun(..)) {
                self.fun_value(env, a, &p)
            } else {
                self.term(env, a).and_then(|(t, s)| self.expect(&s, &p).map(|_| t))
            };
            let at = match arg {
                Ok(at) => at,
                // A function value the prover can't represent (a lambda, a
                // partial application), given to a function it knows only by
                // its type: a fresh value of its sort, of which nothing is
                // assumed. Its refinements are checked where it is given, and
                // the call's result has what the callee's type promises of
                // every argument. Not where the value depends on bound
                // variables (a reflected body, a lambda's, a `forall`'s), as
                // one constant would stand for all of them.
                Err(_) if matches!(*p, Sort::Fun(..)) && !self.in_def => {
                    let n = sym(&format!("fun#{}", self.fun_args));
                    self.fun_args += 1;
                    self.consts.push(format!("(declare-const {n} {})", p.render(self.e)));
                    n
                }
                Err(e) => return Err(e),
            };
            app = format!("(select {app} {at})");
            ats.push((at, *p));
            sort = *r;
        }
        // A local function of a refined type: its postconditions (#580).
        if !self.in_def && !matches!(sort, Sort::Fun(..)) && self.fun_tys.contains_key(ft) && self.first_met(&app) {
            let ft = ft.to_string();
            self.fun_post_facts(args, &ats, &ft, &app, &sort);
        }
        Ok((app, sort))
    }

    /// `arg` as a function value of sort `want` (#630): a parameter or field
    /// already is one; a lambda becomes Z3's `lambda`, and anything else (a
    /// named function, a partial application, a local function) one that
    /// applies it.
    fn fun_value(&mut self, env: &[Ent], arg: &Tm, want: &Sort) -> Tx<String> {
        if !matches!(want, Sort::Fun(..)) {
            return out("a function value of a non-function type");
        }
        let mut ps = Vec::new();
        let mut w = want;
        while let Sort::Fun(p, r) = w {
            ps.push((**p).clone());
            w = r;
        }
        let arg = self.plain_fun(&self.zonk(env.len(), arg), env.len());
        if let Tm::Var(i) = &arg {
            match self.resolve(env, *i)? {
                Ent::Term(t, Sort::Fun(..)) => return Ok(t),
                Ent::Known(k) => {
                    let f = self.known.get(&k).cloned().ok_or(Outside::Phrase("an unknown function"))?;
                    return self.fun_value(&[], &f, want);
                }
                _ => {}
            }
        }
        let d = self.binder_mark();
        let names: Vec<String> = (0..ps.len()).map(|k| format!("|lam{d}.{k}|")).collect();
        let mut inner = env.to_vec();
        let mut body = arg;
        let mut used = 0;
        while used < ps.len() {
            let Tm::Lam(_, m, _, b) = &body else { break };
            if *m == Mult::Zero {
                inner.push(Ent::Opaque("erased parameter".into()));
            } else {
                inner.push(Ent::Term(names[used].clone(), ps[used].clone()));
                used += 1;
            }
            let b = (**b).clone();
            body = b;
        }
        let rest = ps.len() - used;
        if rest > 0 {
            // Apply what is left to the remaining parameters.
            let mut app = crate::core::shift(&body, rest, 0);
            for k in 0..rest {
                inner.push(Ent::Term(names[used + k].clone(), ps[used + k].clone()));
                app = Tm::App(Rc::new(app), Rc::new(Tm::Var(rest - 1 - k)), crate::core::Icit::Expl, Mult::Many, crate::core::Pos::NONE);
            }
            body = app;
        } else if matches!(body, Tm::Lam(..)) {
            return out("a lambda with more parameters than its type");
        }
        let saved = self.in_def;
        // A lambda of the query: its calls' postconditions hold of every
        // value of its parameters (`lam_axioms`).
        let top = !saved && self.lam_depth == 0;
        let saved_posts = if top { self.lam_posts.replace((Vec::new(), HashSet::new())) } else { None };
        self.in_def = true;
        self.lam_depth += 1;
        let r = self.term(&inner, &body);
        self.lam_depth -= 1;
        self.in_def = saved;
        if top {
            let posts = std::mem::replace(&mut self.lam_posts, saved_posts).map(|p| p.0).unwrap_or_default();
            if r.is_ok() {
                self.lam_axioms(posts, &names, &ps, &d);
            }
        }
        let (bt, _) = r?;
        let mut v = bt;
        for (n, s) in names.iter().zip(&ps).rev() {
            v = format!("(lambda (({n} {})) {v})", s.render(self.e));
        }
        Ok(self.lambda_written(name_binders(&v, &d), want.render(self.e)))
    }

    /// The lambda `text`, of sort `sort`, kept in `lam_sorts`.
    fn lambda_written(&mut self, text: String, sort: String) -> String {
        self.lam_sorts.insert(text.clone(), sort);
        text
    }

    /// A placeholder for the binders of a lambda or `forall` being
    /// translated, replaced by `name_binders` once its body is.
    fn binder_mark(&mut self) -> String {
        self.binder_marks += 1;
        format!("?{}", self.binder_marks)
    }

    /// Is this binder's type a class's dictionary (#615)?
    /// Whether a binder of type `t` is `Eq`'s dictionary, which holds
    /// nothing (#1274).
    fn is_eq_dict_ty(&self, t: &Tm) -> bool {
        self.e.is_eq_dict_tm(t)
    }

    fn is_dict_ty(&self, t: &Tm) -> bool {
        let h = t.head();
        match h {
            Tm::TyCon(id) | Tm::TyConApp(id, _) => self.e.class_defs.contains_key(id),
            Tm::Meta(m) => matches!(self.e.g.meta(*m).map(|v| force(&self.e.g, v)), Some(Val::TyCon(id, _)) if self.e.class_defs.contains_key(&id)),
            _ => false,
        }
    }

    /// The position of a class function's dictionary binder: the one its
    /// body reads its field from. Its own class clauses' dictionaries are
    /// implicit too, and come first when it takes a class's parameter
    /// explicitly (the class's dictionary follows that parameter).
    fn dict_pos(&self, d: DefId) -> Option<usize> {
        let mut body = self.e.g.defs[d.0 as usize].body.as_ref();
        let mut k = 0;
        while let Some(Tm::Lam(_, _, _, b)) = body {
            body = Some(&**b);
            k += 1;
        }
        if let Some(mut r) = body {
            while let Tm::App(f, ..) = r {
                r = f;
            }
            if let Tm::Field(x, _, _, _) = r {
                if let Tm::Var(j) = **x {
                    if j < k {
                        return Some(k - 1 - j);
                    }
                }
            }
        }
        // Without a body: the first dictionary binder.
        let mut t = self.e.g.defs[d.0 as usize].ty.clone();
        let mut k = 0;
        while let Tm::Pi(_, m, i, a, b, _) = t {
            if m == Mult::Many && i == crate::core::Icit::Impl && self.is_dict_ty(&a) {
                return Some(k);
            }
            t = (*b).clone();
            k += 1;
        }
        None
    }

    /// `f x …` for class function `f` (`d`) given a known instance's
    /// dictionary: the instance's own function, applied to the same
    /// arguments, taken from the dictionary's definition; and whether that
    /// function is a primitive under another name (`prim_alias`).
    fn member_app(&mut self, env: &[Ent], d: DefId, args: &[(Tm, Mult)], inner: &[Ent]) -> Tx<Option<((String, Sort), bool)>> {
        let Some(pos) = self.dict_pos(d) else { return Ok(None) };
        let Some(Ent::Known(key)) = inner.get(pos) else { return Ok(None) };
        let Some(dict) = self.known.get(key).cloned() else { return Ok(None) };
        // The dictionary: an instance's function applied to its arguments.
        let (h, dargs) = dict.spine_cloned();
        let Tm::Def(dd) = h else { return Ok(None) };
        if !self.e.dict_defs.contains(dd) {
            return Ok(None);
        }
        let Some(mut body) = self.e.g.defs[dd.0 as usize].body.clone() else { return Ok(None) };
        for _ in 0..dargs.len() {
            match body {
                Tm::Lam(_, _, _, b) => body = (*b).clone(),
                _ => return Ok(None),
            }
        }
        // Its field for this function.
        let name = self.e.g.defs[d.0 as usize].name.clone();
        let (hb, fields) = body.spine_cloned();
        let (con, mut all) = match hb {
            Tm::Con(c) => (*c, fields),
            Tm::ConApp(c, v) => (*c, v.clone()),
            _ => return Ok(None),
        };
        let cty = self.e.g.cons[con.0 as usize].ty;
        let np = self.e.g.arity_ty(cty);
        if all.len() < np {
            return Ok(None);
        }
        all.drain(..np);
        let Some(cd) = self.e.class_defs.get(&cty) else { return Ok(None) };
        // The dictionary's fields: the class's types (#133), then its functions.
        let Some(fi) = cd.methods().iter().position(|m| **m == *name).map(|k| k + cd.method_offset()) else { return Ok(None) };
        let Some(field) = all.get(fi).cloned() else { return Ok(None) };
        // The environment: the dictionary's arguments, then the call's explicit ones.
        let mut ienv: Vec<Ent> = Vec::new();
        let mut dty = self.e.g.defs[dd.0 as usize].ty.clone();
        let stored = self.dict_args.get(key).cloned();
        for (j, a) in dargs.iter().enumerate() {
            let Tm::Pi(_, _, _, dom, cod, _) = dty else { return Ok(None) };
            let e = if let Some(e) = stored.as_ref().and_then(|s| s.get(j)) {
                e.clone()
            } else if self.is_kind(&dom) {
                self.ty_fun(env, a).ok_or(Outside::Phrase("a type constructor the prover can't see"))?
            } else if self.is_type(&dom) {
                Ent::Ty(self.sort_of(env, a)?, self.desc_key(env, a), Bound::Widest)
            } else if let Some(k2) = self.is_dict_ty(&dom).then(|| self.known_fun(env, a)).flatten() {
                Ent::Known(k2)
            } else {
                let (at, s) = self.term(env, a)?;
                Ent::Term(at, s)
            };
            ienv.push(e);
            dty = (*cod).clone();
        }
        // The function's own type arguments (M25: a polymorphic field takes
        // them first), then its explicit ones.
        let mut tyargs = Vec::new();
        {
            let mut t = self.e.g.defs[d.0 as usize].ty.clone();
            let mut k = 0;
            while let Tm::Pi(x, _, _, a, b, _) = t {
                if k >= pos {
                    break;
                }
                if self.is_type(&a) && !cd.params.iter().any(|p| **p == *x) {
                    tyargs.push(inner[k].clone());
                }
                t = (*b).clone();
                k += 1;
            }
        }
        let field_tys = {
            let mut n = 0;
            let mut f = &field;
            while let Tm::Lam(_, Mult::Zero, crate::core::Icit::Impl, b) = f {
                n += 1;
                f = b;
            }
            n
        };
        // A polymorphic field's type parameters are bound to the call's
        // type arguments directly (its body refers to the dictionary's own).
        let mut field = field;
        if field_tys == tyargs.len() {
            for _ in 0..field_tys {
                let Tm::Lam(_, _, _, b) = field else { unreachable!() };
                field = (*b).clone();
            }
            ienv.extend(tyargs);
        }
        // The arguments after the dictionary, and the explicit ones before
        // it (a class's parameter passed explicitly, #161, among them: the
        // dictionary's field takes it too). The function's own class clauses'
        // dictionaries come first, wherever they are: the class's follows a
        // class's parameter passed explicitly, so a clause may precede it,
        // or, when the clause mentions that parameter, follow it after the
        // call's explicit arguments.
        let mut rest: Vec<Ent> = Vec::new();
        {
            let mut t = self.e.g.defs[d.0 as usize].ty.clone();
            let mut k = 0;
            let mut clauses = 0;
            while let Tm::Pi(_, m, i, a, b, _) = t {
                if k != pos && m == Mult::Many && i == crate::core::Icit::Impl && self.is_dict_ty(&a) {
                    let Some(e) = inner.get(k) else { break };
                    rest.insert(clauses, e.clone());
                    clauses += 1;
                } else if k > pos || (k < pos && i == crate::core::Icit::Expl) {
                    let Some(e) = inner.get(k) else { break };
                    rest.push(e.clone());
                }
                t = (*b).clone();
                k += 1;
            }
            rest.extend(inner.get(k..).unwrap_or_default().iter().cloned());
        }
        // The function's own class clauses' dictionaries (`Seq s` of
        // `fn weigh by xs : Seq s, …`), the first arguments after the
        // class's: bound directly too, as its body may use its type
        // parameters.
        let mut rest = rest.into_iter();
        while let Tm::Lam(_, Mult::Many, crate::core::Icit::Impl, b) = &field {
            let Some(e) = rest.next() else { break };
            ienv.push(e);
            field = (**b).clone();
        }
        let rest: Vec<Ent> = rest.collect();
        let n = rest.len();
        ienv.extend(rest);
        let mut app = crate::core::shift(&field, n, 0);
        for j in 0..n {
            app = Tm::App(Rc::new(app), Rc::new(Tm::Var(n - 1 - j)), crate::core::Icit::Expl, Mult::Many, crate::core::Pos::NONE);
        }
        let _ = args;
        let alias = match app.spine() {
            (Tm::Def(f), fargs) => {
                let fargs: Vec<(Tm, Mult)> = fargs.iter().map(|a| ((***a).clone(), Mult::Many)).collect();
                self.prim_alias(*f, &fargs).is_some()
            }
            _ => false,
        };
        Ok(Some((self.term(&ienv, &app)?, alias)))
    }

    /// A call of `d` given a lambda (a `do` block's line's `bind` and the
    /// rest of the block, §9.2), as the body of the function it calls, at a
    /// known instance through a class's function: the lambda put in, so
    /// that where the body calls it, the call is the lambda's body, with no
    /// function value made of it (§7.3). Only where that function is
    /// visible, can't recurse (unfolding it again and again would never
    /// end) and has no postcondition (which its call would have, and its
    /// body need not show). `None` where it isn't so.
    fn unfolded_at_lambda(&mut self, env: &[Ent], d: DefId, args: &[(Tm, Mult)]) -> Tx<Option<(String, Sort)>> {
        let g = &self.e.g;
        // A value that is no function, nor a type or a dictionary: a
        // variable of its own, so that the body's `match` on it stays one.
        let mut ty = g.defs[d.0 as usize].ty.clone();
        let mut fresh = Vec::new();
        for (a, m) in args {
            let Tm::Pi(_, _, _, dom, cod, _) = ty else { return Ok(None) };
            fresh.push(*m != Mult::Zero && !matches!(a, Tm::Lam(..)) && !self.is_dict_ty(&dom) && !self.is_type(&dom) && !self.is_kind(&dom));
            ty = (*cod).clone();
        }
        let n = env.len();
        let f = fresh.iter().filter(|x| **x).count();
        let mut call = Tm::Def(d);
        let mut j = 0;
        for ((a, m), fr) in args.iter().zip(&fresh) {
            let a = if *fr {
                j += 1;
                Tm::Var(f - j)
            } else {
                crate::core::shift(a, f, 0)
            };
            let icit = if *m == Mult::Zero { crate::core::Icit::Impl } else { crate::core::Icit::Expl };
            call = Tm::App(Rc::new(call), Rc::new(a), icit, *m, crate::core::Pos::NONE);
        }
        let v = crate::core::without_delta(g, || crate::core::eval(g, &g.id_env(n + f), &call));
        let Some((target, body)) = self.e.unfold_member(v) else { return Ok(None) };
        let has_post = self.e.specs.get(&target).is_some_and(|s| s.preds.iter().any(|p| p.is_post));
        if has_post || !self.reflected(target) || matches!(body, Val::Lam(..)) || self.can_recurse(target) {
            return Ok(None);
        }
        let body = crate::core::without_delta(g, || quote(g, n + f, &body));
        let mut inner = env.to_vec();
        for ((a, _), _) in args.iter().zip(&fresh).filter(|(_, fr)| **fr) {
            let e = match a {
                Tm::Var(i) => self.resolve(env, *i)?,
                _ => {
                    let (t, s) = self.term(env, a)?;
                    Ent::Term(t, s)
                }
            };
            inner.push(e);
        }
        // A body outside the fragment: the call as it is, uninterpreted.
        Ok(self.term(&inner, &body).ok())
    }

    /// Whether `d`'s body reaches `d` again, through the bodies of the
    /// definitions it mentions.
    fn can_recurse(&self, d: DefId) -> bool {
        let here = self.e.uid;
        if let Some(r) = RECURSES.with(|t| {
            let t = t.borrow();
            if t.0 == here { t.1.get(&d).copied() } else { None }
        }) {
            return r;
        }
        let g = &self.e.g;
        let mut seen = HashSet::new();
        let mut stack: Vec<DefId> = Vec::new();
        fn mention(t: &Tm, stack: &mut Vec<DefId>) {
            if let Tm::Def(x) = t {
                stack.push(*x);
            }
            t.each_sub(|x, _| mention(x, stack));
        }
        if let Some(b) = &g.defs[d.0 as usize].body {
            mention(b, &mut stack);
        }
        let mut r = false;
        while let Some(x) = stack.pop() {
            if x == d {
                r = true;
                break;
            }
            if seen.insert(x) {
                if let Some(b) = &g.defs[x.0 as usize].body {
                    mention(b, &mut stack);
                }
            }
        }
        RECURSES.with(|t| {
            let mut t = t.borrow_mut();
            if t.0 != here {
                *t = (here, HashMap::new());
            }
            t.1.insert(d, r);
        });
        r
    }

    /// Type `v` computed as the type checker computes it (§8.9): a proved
    /// type function to completion, however many steps it takes, and the
    /// functions of the module whose obligation this is unfolding, their
    /// bodies visible here as they were while it was checked (§6).
    fn force_type(&self, v: Val) -> Val {
        let g = &self.e.g;
        crate::core::with_module_open(g, &self.user, || {
            let saved = g.fuel.replace(crate::core::DEFAULT_FUEL);
            let u = crate::core::force(g, v);
            g.fuel.set(saved);
            u
        })
    }

    /// `force_type`, stopping at an alias, whose name carries facts.
    fn reduced(&self, v: &Val) -> Val {
        let g = &self.e.g;
        crate::core::with_module_open(g, &self.user, || {
            let saved = g.fuel.replace(crate::core::DEFAULT_FUEL);
            // A `match` at its head too, on what isn't computed yet.
            let u = self.e.reduce_type(&crate::core::force_cases(g, v.clone()));
            g.fuel.set(saved);
            u
        })
    }

    /// Should `d`'s definition be visible to the solver (#506)?
    /// `d` applied to `args` where its body is a primitive applied to its
    /// parameters (`Seq`'s `len` for lists, arrays and strings, the
    /// built-in length): that primitive applied to `args`. The function
    /// names the primitive and adds nothing a proof needs, while a
    /// definition of its own, which Z3 unfolds, cost it far more work than
    /// the primitive. So is how an array and a string are built, `Build`'s
    /// functions there: Z3's sequence of one element, and `++` (§9.8). That
    /// building is matching's inverse, the class's postcondition, Z3 knows
    /// of them.
    fn prim_alias(&self, d: DefId, args: &[(Tm, Mult)]) -> Option<Tm> {
        if !self.reflected(d) {
            return None;
        }
        let mut body = self.e.g.defs[d.0 as usize].body.as_ref()?;
        for _ in args {
            match body {
                Tm::Lam(_, _, _, b) => body = b,
                _ => return None,
            }
        }
        // Its operands are its parameters, and types made of them.
        fn of_params(t: &Tm) -> bool {
            match t {
                Tm::Var(_) | Tm::TyCon(_) => true,
                Tm::TyConApp(_, v) => v.iter().all(of_params),
                _ => false,
            }
        }
        // A builtin of them, besides.
        fn built(e: &Elab, t: &Tm) -> bool {
            match t {
                Tm::Lit(_) => true,
                Tm::PrimApp(_, v, _) => v.iter().all(|x| of_params(x) || built(e, x)),
                Tm::App(..) => match t.spine() {
                    (Tm::Def(d), args) => e.g.defs[d.0 as usize].body.is_none() && args.iter().all(|a| of_params(a)),
                    _ => false,
                },
                _ => false,
            }
        }
        let alias = match body {
            Tm::PrimApp(_, operands, _) if operands.iter().all(of_params) => true,
            _ => self.e.builds_member(d) && built(self.e, body),
        };
        if !alias {
            return None;
        }
        let n = args.len();
        fn put(t: &Tm, args: &[(Tm, Mult)], n: usize) -> Tm {
            match t {
                Tm::Var(i) if *i < n => args[n - 1 - i].0.clone(),
                _ => t.map_sub(|x, _| put(x, args, n)),
            }
        }
        Some(put(body, args, n))
    }

    /// What a call of a visible function that gives back one of its
    /// parameters is: that argument (`the t x` is `x`), applied to whatever
    /// else the call is given; and the type the call gives it. Only of a
    /// function that says nothing of its result but that it is the
    /// parameter, of the parameter's type: a call of another brings what its
    /// postconditions, or its result's type, say.
    fn given_back(&self, t: &Tm) -> Option<(Tm, Tm)> {
        let mut args = Vec::new();
        let mut head = t;
        while let Tm::App(f, a, i, m, p) = head {
            args.push((a, *i, *m, *p));
            head = f;
        }
        let Tm::Def(d) = head else { return None };
        if !self.reflected(*d) {
            return None;
        }
        args.reverse();
        let info = &self.e.g.defs[d.0 as usize];
        let mut body = info.body.as_ref()?;
        let mut ty = &info.ty;
        let mut doms = Vec::new();
        while let (Tm::Lam(_, _, _, b), Tm::Pi(_, _, _, a, r, _)) = (body, ty) {
            doms.push(a);
            (body, ty) = (b, r);
        }
        let n = doms.len();
        let Tm::Var(i) = body else { return None };
        if n > args.len() || *i >= n {
            return None;
        }
        // The parameter's type, where the result's is written: past it and
        // the parameters after it.
        let given = crate::core::shift(doms[n - 1 - i], i + 1, 0);
        if self.tm_text(&given)? != self.tm_text(ty)? {
            return None;
        }
        // Over the parameters and the result: `r == x`, or no postcondition.
        let is_given = |t: &Tm| matches!(t, Tm::Var(j) if *j == 0 || *j == i + 1);
        let says = |p: &crate::elab::Pred| p.is_post && !matches!(&p.tm, Tm::PrimApp(Prim::Eq, xs, _) if xs.iter().take(2).all(is_given));
        if self.e.specs.get(d).is_some_and(|s| s.preds.iter().any(says)) {
            return None;
        }
        let mut r = (**args[n - 1 - i].0).clone();
        for (a, i, m, p) in &args[n..] {
            r = Tm::App(Rc::new(r), (*a).clone(), *i, *m, *p);
        }
        // The arguments put in for the parameters.
        fn put(t: &Tm, depth: usize, n: usize, args: &[(&Rc<Tm>, crate::core::Icit, Mult, crate::core::Pos)]) -> Tm {
            match t {
                Tm::Var(j) if *j >= depth + n => Tm::Var(j - n),
                Tm::Var(j) if *j >= depth => crate::core::shift(args[n - 1 - (j - depth)].0, depth, 0),
                _ => t.map_sub(|x, k| put(x, depth + k, n, args)),
            }
        }
        Some((r, put(ty, 0, n, &args)))
    }

    /// `t`, a function value under `depth` binders, as the function it is
    /// (§7.3): `the (Int -> Int) (\v -> v)` is `\v -> v`, and so is
    /// `\v -> the Int v`, so that a lambda is one function whether its type,
    /// or its result's, is written or not. A call that isn't the function
    /// itself stays one where its type is refined (`the Nat (f v)`): what it
    /// says of the value, the value written alone wouldn't.
    fn plain_fun(&self, t: &Tm, depth: usize) -> Tm {
        let mut t = t.clone();
        while let Some((x, _)) = self.given_back(&t) {
            t = x;
        }
        self.plain_calls(&t, depth)
    }

    fn plain_calls(&self, t: &Tm, depth: usize) -> Tm {
        if let Some((x, ty)) = self.given_back(t) {
            let g = &self.e.g;
            if !self.e.refined_anywhere(&eval(g, &g.id_env(depth), &ty)) {
                return self.plain_calls(&x, depth);
            }
        }
        t.map_sub(|x, k| self.plain_calls(x, depth + k))
    }

    fn reflected(&self, d: DefId) -> bool {
        visible(self.e, &self.user, d) && !self.large_constant(d)
    }

    /// A constant whose value is `array.from` of a list literal, its
    /// elements closed terms the solver can see: declared, with its length
    /// and each element asserted (#638). Equations on `seq.nth` are cheap for
    /// Z3 where the value as a term (`seq.++` of 2,000 units) is not.
    fn array_table(&mut self, d: DefId, rs: &Sort) -> Tx<Option<(String, Sort)>> {
        let name = {
            let info = &self.e.g.defs[d.0 as usize];
            sym(&format!("{}.{}", info.module, info.name))
        };
        if self.funs.contains_key(&name) {
            return Ok(Some((name, rs.clone())));
        }
        let here = self.e.uid;
        let found = TABLES.with(|t| {
            let mut t = t.borrow_mut();
            if t.0 != here {
                *t = (here, BTreeMap::new());
            }
            t.1.get(&name).cloned()
        });
        let (delta, facts, _) = match found {
            Some(x) => x,
            None => {
                // Translated once, in an empty builder, and replayed in each
                // query's (as `define_shared` does for definitions).
                let given = std::mem::take(&mut self.tables_given);
                let mut saved_sizes = std::mem::take(&mut self.size_defs);
                let saved = (
                    std::mem::take(&mut self.datatypes),
                    std::mem::take(&mut self.sorts),
                    std::mem::take(&mut self.funs),
                    std::mem::take(&mut self.asserts),
                    std::mem::take(&mut self.table_facts),
                    std::mem::take(&mut self.inst_sorts),
                    std::mem::take(&mut self.doms),
                    std::mem::take(&mut self.dom_memo),
                    std::mem::take(&mut self.dom_guards),
                    std::mem::take(&mut self.dom_probe),
                    std::mem::take(&mut self.dom_quiet),
                );
                let saved_grown = std::mem::take(&mut self.grown);
                let saved_ways = (std::mem::take(&mut self.dom_way), std::mem::take(&mut self.restrict_way), std::mem::take(&mut self.size_way));
                let r = self.table_fresh(d, rs);
                (self.dom_way, self.restrict_way, self.size_way) = saved_ways;
                let delta = Delta {
                    datatypes: std::mem::replace(&mut self.datatypes, saved.0).into_iter().collect(),
                    sorts: std::mem::replace(&mut self.sorts, saved.1).into_iter().collect(),
                    funs: std::mem::replace(&mut self.funs, saved.2).into_iter().collect(),
                    size_defs: std::mem::replace(&mut self.size_defs, std::mem::take(&mut saved_sizes)).into_iter().collect(),
                    asserts: std::mem::replace(&mut self.asserts, saved.3),
                    inst_sorts: std::mem::replace(&mut self.inst_sorts, saved.5).into_iter().collect(),
                    doms: std::mem::replace(&mut self.doms, saved.6).into_iter().collect(),
                    dom_guards: std::mem::replace(&mut self.dom_guards, saved.8).into_iter().collect(),
                    grown: std::mem::replace(&mut self.grown, saved_grown),
                    ..Delta::default()
                };
                self.dom_memo = saved.7;
                self.dom_probe = saved.9;
                self.dom_quiet = saved.10;
                let facts = std::mem::replace(&mut self.table_facts, saved.4);
                self.tables_given = given;
                let Some(indexed) = r? else { return Ok(None) };
                let table = (delta, facts, indexed);
                TABLES.with(|t| t.borrow_mut().1.insert(name.clone(), table.clone()));
                table
            }
        };
        self.datatypes.extend(delta.datatypes);
        self.sorts.extend(delta.sorts);
        for (k, v) in delta.funs {
            self.funs.entry(k).or_insert(v);
        }
        for (k, v) in delta.size_defs {
            self.size_defs.entry(k).or_insert(v);
        }
        self.asserts.extend(delta.asserts);
        self.inst_sorts.extend(delta.inst_sorts);
        self.doms.extend(delta.doms);
        self.dom_guards.extend(delta.dom_guards);
        self.grown.extend(delta.grown);
        if self.tables_given.insert(name.clone()) {
            self.table_facts.extend(facts);
        }
        Ok(Some((name, rs.clone())))
    }

    /// Translates table `d` into this (empty) builder: `None` where it
    /// isn't one, else how it is indexed where it is an array of literals.
    fn table_fresh(&mut self, d: DefId, rs: &Sort) -> Tx<Option<Option<Indexed>>> {
        let info = &self.e.g.defs[d.0 as usize];
        if matches!(info.ty, Tm::Pi(..)) || !visible(self.e, &self.user, d) {
            return Ok(None);
        }
        let Some(body) = info.body.clone() else { return Ok(None) };
        let name = sym(&format!("{}.{}", info.module, info.name));
        let table = if matches!(rs, Sort::Seq(_)) { array_literal(self.e, &body) } else { None };
        let Some(elems) = table else {
            // Any other large constant: its value as one equation, also only
            // in the full query.
            if !self.large_constant(d) || !closed(&body, 0) {
                return Ok(None);
            }
            if !self.funs.contains_key(&name) {
                self.funs.insert(name.clone(), format!("(declare-fun {name} () {})", rs.render(self.e)));
                let saved = self.in_def;
                self.in_def = true;
                let r = self.term(&[], &body);
                self.in_def = saved;
                // Not a value with a type error (§7.3).
                if let Ok((t, s)) = r {
                    if self.expect(&s, rs).is_ok() {
                        self.table_facts.push(format!("(assert (= {name} {t}))\n"));
                    }
                }
            }
            return Ok(Some(None));
        };
        let elem = match rs {
            Sort::Seq(e) => (**e).clone(),
            _ => Sort::Int,
        };
        let decl = format!("(declare-fun {name} () {})", rs.render(self.e));
        let at = sym(&format!("{}.{}#at", info.module, info.name));
        let indexed = Indexed { decl: decl.clone(), len: elems.len(), at_decl: format!("(declare-fun {at} (Int) {})", elem.render(self.e)), at, name: name.clone() };
        if !self.funs.contains_key(&name) {
            self.funs.insert(name.clone(), decl);
            self.asserts.push(format!("(= (seq.len {name}) {})", elems.len()));
            let saved = self.in_def;
            self.in_def = true;
            for (i, x) in elems.iter().enumerate() {
                match self.term(&[], x) {
                    Ok((t, s)) if self.expect(&s, &elem).is_ok() => {
                        self.table_facts.push(format!("(assert (= (seq.nth {name} {i}) {t}))\n"))
                    }
                    _ => break,
                }
            }
            self.in_def = saved;
        }
        Ok(Some(Some(indexed)))
    }

    /// A constant whose value is large: not reflected as a definition (a
    /// 2,000-unit term in a recursive definition is slow for Z3) but given
    /// as an equation in the full query (#638).
    fn large_constant(&self, d: DefId) -> bool {
        let info = &self.e.g.defs[d.0 as usize];
        !matches!(info.ty, Tm::Pi(..)) && info.body.as_ref().is_some_and(|b| tm_size(b, LARGE_CONSTANT) >= LARGE_CONSTANT)
    }

    fn def_app(&mut self, env: &[Ent], d: DefId, args: &[(Tm, Mult)]) -> Tx<(String, Sort)> {
        if let Some(t) = self.prim_alias(d, args) {
            return self.term(env, &t);
        }
        // A class's function at a known instance whose function is a
        // primitive (`len xs` on an array): that primitive, whatever the
        // dictionary would need (its type's descriptor, unknown for
        // `Array (Seq.Elem s)`).
        if self.e.class_methods.contains(&d) {
            let mut tm = Tm::Def(d);
            for (a, m) in args {
                let icit = if *m == Mult::Zero { crate::core::Icit::Impl } else { crate::core::Icit::Expl };
                tm = Tm::App(Rc::new(tm), Rc::new(a.clone()), icit, *m, crate::core::Pos::NONE);
            }
            if let Some(u) = self.e.member_at_instance(env.len(), &tm) {
                if let (Tm::Def(f), fargs) = u.spine() {
                    let fargs: Vec<(Tm, Mult)> = fargs.iter().map(|a| ((***a).clone(), Mult::Many)).collect();
                    if let Some(t) = self.prim_alias(*f, &fargs) {
                        return self.term(env, &t);
                    }
                }
            }
        }
        if args.iter().any(|(a, m)| *m != Mult::Zero && matches!(a, Tm::Lam(..))) {
            if let Some(r) = self.unfolded_at_lambda(env, d, args)? {
                return Ok(r);
            }
        }
        let info = &self.e.g.defs[d.0 as usize];
        let qualified = format!("{}.{}", info.module, info.name);
        let ty = info.ty.clone();
        let info_ty = ty.clone();
        // Walk the binders: type arguments pick the instance, values are arguments.
        let mut tys = Vec::new();
        let mut descs: Vec<String> = Vec::new();
        let mut funs: Vec<String> = Vec::new();
        let mut tables: Vec<(usize, DefId)> = Vec::new();
        let mut vals = Vec::new();
        let mut post_env = Vec::new();
        let mut closed_tys: Vec<(usize, Tm)> = Vec::new();
        let mut inner: Vec<Ent> = Vec::new();
        let dpos = if self.e.class_methods.contains(&d) { self.dict_pos(d) } else { None };
        // The values of arguments that hold types (`ts~Types`, #662), for the
        // parameter types computed from them; unknowns for the others.
        let mut type_vals: Vec<Val> = Vec::new();
        let mut computed = false;
        let mut t = ty;
        let mut k = 0;
        while let Tm::Pi(_, _, _, a, b, _) = t.clone() {
            let Some((arg, _)) = args.get(k) else {
                // A named function or a partial application as a value
                // (§7.3): one applying it, given values for the parameters
                // it is not given.
                let partial = match self.e.hidden_home(&self.user, &qualified) {
                    Some(home) => text!("a partial application of a private function of `{}`", module_named(&home)),
                    None => text!("a partial application of `{}`", self.e.named_def(d)),
                };
                if !self.values_only(&inner, &t) {
                    return Err(Outside::Of(partial));
                }
                let Ok(want @ Sort::Fun(..)) = self.sort_of(&inner, &t) else { return Err(Outside::Of(partial)) };
                let mut tm = Tm::Def(d);
                for (a, m) in args {
                    let icit = if *m == Mult::Zero { crate::core::Icit::Impl } else { crate::core::Icit::Expl };
                    tm = Tm::App(Rc::new(tm), Rc::new(a.clone()), icit, *m, crate::core::Pos::NONE);
                }
                return Ok((self.fun_value(env, &tm, &want)?, want));
            };
            let a = if computed {
                let v = crate::core::eval(&self.e.g, &crate::core::Env::from(type_vals.clone()), &a);
                quote(&self.e.g, inner.len(), &self.e.reduce_type(&v))
            } else {
                (*a).clone()
            };
            type_vals.push(Val::var(inner.len()));
            // `Eq`'s dictionary holds nothing: not passed to the solver, so
            // every one is the same (#1274).
            if self.is_eq_dict_ty(&a) {
                inner.push(Ent::Opaque("Eq".into()));
                post_env.push(Ent::Opaque("Eq".into()));
                t = (*b).clone();
                k += 1;
                continue;
            }
            // An argument holding types: closed, it is a value the types after
            // it are computed from; it is not passed to the solver.
            if let Tm::TyCon(id) | Tm::TyConApp(id, _) = self.zonk(inner.len(), &a) {
                if self.e.holds_types(id) {
                    let z = self.zonk(env.len(), arg);
                    let mut fv = std::collections::BTreeSet::new();
                    crate::core::free_vars(&z, 0, &mut fv);
                    if !fv.is_empty() {
                        return out("a type computed from a value the prover can't see");
                    }
                    let shown = crate::core::show(&self.e.g, &[], &z);
                    *type_vals.last_mut().unwrap() = crate::core::eval(&self.e.g, &crate::core::Env::new(), &z);
                    computed = true;
                    tys.push(Sort::Unin(format!("val#{shown}"), Vec::new()));
                    inner.push(Ent::Opaque(shown.clone()));
                    post_env.push(Ent::Opaque(shown));
                    t = (*b).clone();
                    k += 1;
                    continue;
                }
            }
            // A type the function is given the descriptor of (§9.11): the
            // descriptor picks the instance too.
            // `size` is translated by its definition (§5.3), whatever
            // descriptor it is given when the program runs.
            let described = exact(self.e, d).is_none() && self.e.g.well_known.desc_params.get(&d).is_some_and(|ps| ps.contains(&k));
            if self.is_kind(&a) {
                // A type constructor (M25): it picks the instance.
                let mut e = self.ty_fun(env, arg).ok_or(Outside::Phrase("a type constructor the prover can't see"))?;
                let key = match &mut e {
                    Ent::TyFun(t, ps, ds) if described => {
                        if ds.iter().any(|d| d.is_none()) {
                            return out(NO_DESC);
                        }
                        let key = format!("tyfun#{}{ds:?}", self.tyfun_text(*t, ps));
                        descs.push(key.clone());
                        key
                    }
                    Ent::TyFun(t, ps, ds) => {
                        ds.iter_mut().for_each(|d| *d = None);
                        format!("tyfun#{}", self.tyfun_text(*t, ps))
                    }
                    Ent::TyVar(n) => {
                        if described {
                            descs.push(n.clone());
                        }
                        format!("tyvar#{n}")
                    }
                    _ => unreachable!(),
                };
                self.ty_funs.insert(key.clone(), e.clone());
                tys.push(Sort::Unin(key, Vec::new()));
                inner.push(e.clone());
                post_env.push(e);
                t = (*b).clone();
                k += 1;
                continue;
            }
            if self.is_type(&a) {
                let s = self.sort_of(env, arg)?;
                // Kept for the callee's conditions and body even where it
                // doesn't pick the instance: a call there may be given it.
                let desc = self.desc_key(env, arg);
                if described {
                    descs.push(desc.clone().ok_or(Outside::Phrase(NO_DESC))?);
                }
                let at = self.zonk(env.len(), arg);
                if closed(&at, 0) {
                    closed_tys.push((k, at));
                }
                tys.push(s.clone());
                inner.push(Ent::Ty(s.clone(), desc.clone(), Bound::Widest));
                post_env.push(Ent::Ty(s, desc, Bound::Widest));
            } else {
                let dict = self.is_dict_ty(&a);
                if dict || matches!(self.zonk(inner.len(), &a), Tm::Pi(..)) {
                    // A known function argument picks a specialized instance;
                    // any other is passed as a value (#630). So does a known
                    // dictionary (#615).
                    // At an opaque dictionary (below), a function is passed
                    // as a value, so that equal functions are equal.
                    let opaque = !dict && dpos.and_then(|p| inner.get(p)).is_some_and(|e| matches!(e, Ent::Term(_, Sort::Unin(..))));
                    // So does a function Z3 can't see into (sealed, or a
                    // builtin), where the argument can be a value (#231): a
                    // specialized symbol would be unrelated to the same call
                    // made with the function as a value, as inside a body
                    // where the lambda mentions the body's variables.
                    // A function given to one Z3 can't see into is restricted
                    // to the parameter's type in the call (§7.3), so
                    // functions equal there give equal results. What the
                    // callee promises of it holds of it as it is: of the
                    // same function.
                    let as_value = if !dict && !opaque && !self.reflected(d) {
                        let want = self.sort_of(&inner, &a)?;
                        self.fun_value(env, arg, &want).ok().map(|fv| (fv, want))
                    } else {
                        None
                    };
                    if let Some((fv, want)) = as_value {
                        funs.push("*".into());
                        let at = self.restrict(&inner, &a, &fv, &want).unwrap_or_else(|_| fv.clone());
                        vals.push(at);
                        inner.push(Ent::Term(fv.clone(), want.clone()));
                        post_env.push(Ent::Term(fv, want));
                        t = (*b).clone();
                        k += 1;
                        continue;
                    }
                    let known = if opaque {
                        None
                    } else if dict {
                        match self.known_fun(env, arg) {
                            Some(k) => Some(k),
                            // A class's function's own: only read (§14).
                            None => self.known_dict_as(env, arg, dpos == Some(k))?,
                        }
                    } else {
                        self.known_fun(env, arg)
                    };
                    let Some(key) = known else {
                        let want = self.sort_of(&inner, &a)?;
                        let fv = if dict {
                            let (t, s) = self.term(env, arg)?;
                            self.expect(&s, &want)?;
                            t
                        } else {
                            self.fun_value(env, arg, &want)?
                        };
                        funs.push("*".into());
                        let at = if opaque { self.restrict(&inner, &a, &fv, &want).unwrap_or_else(|_| fv.clone()) } else { fv.clone() };
                        vals.push(at);
                        inner.push(Ent::Term(fv.clone(), want.clone()));
                        post_env.push(Ent::Term(fv, want));
                        t = (*b).clone();
                        k += 1;
                        continue;
                    };
                    // A dictionary built from dictionaries in scope: the
                    // instance is specialized at its key over slots, and
                    // given what is in them.
                    match self.slots.get(&key).cloned() {
                        Some((over, values)) => {
                            funs.push(over);
                            vals.extend(values.into_iter().map(|v| v.0));
                        }
                        None => funs.push(key.clone()),
                    }
                    inner.push(Ent::Known(key.clone()));
                    post_env.push(Ent::Known(key));
                    t = (*b).clone();
                    k += 1;
                    continue;
                }
                // A value the types after it are computed from, in a
                // function whose types have no sorts without it: known, it
                // picks the instance, as a known function does.
                if occurs(&b, 0) && self.sorts_need_values(d) {
                    let key = self.known_value(env, arg).ok_or(Outside::Phrase(VALUE_TYPE))?;
                    funs.push(key.clone());
                    inner.push(Ent::Known(key.clone()));
                    post_env.push(Ent::Known(key));
                    t = (*b).clone();
                    k += 1;
                    continue;
                }
                // A table given to a function whose body the prover sees
                // picks the instance too, as a known function does.
                if let Some(table) = self.table_arg(env, d, arg)? {
                    let key = self.table_key(table);
                    tables.push((k, table));
                    inner.push(Ent::Known(key.clone()));
                    post_env.push(Ent::Known(key));
                    t = (*b).clone();
                    k += 1;
                    continue;
                }
                let ps = self.sort_of(&inner, &a)?;
                let (at, s) = self.term(env, arg)?;
                self.expect(&s, &ps)?;
                self.keep_type(env, arg, &at, &s);
                vals.push(at.clone());
                inner.push(Ent::Term(at.clone(), ps.clone()));
                post_env.push(Ent::Term(at, ps));
            }
            t = (*b).clone();
            k += 1;
        }
        if k < args.len() {
            return out("a function returning a function");
        }
        if computed {
            let v = crate::core::eval(&self.e.g, &crate::core::Env::from(type_vals.clone()), &t);
            t = quote(&self.e.g, inner.len(), &self.e.reduce_type(&v));
        }
        let rs = self.sort_of(&inner, &t)?;
        // Builtins with a meaning in the solver.
        match exact(self.e, d) {
            // Of a list, the recursive definition over its datatype; of
            // any other sequence, its body, as any function's.
            Some(Exact::BagOf) => {
                if let (Some(Sort::Data(id, ps)), Some(xs)) = (tys.first(), vals.last()) {
                    if Some(*id) == self.e.g.well_known.list {
                        let elem = ps.first().cloned().unwrap_or(Sort::Int);
                        let f = self.ensure_bag_of(&elem)?;
                        return Ok((format!("({f} {xs})"), Sort::Bag(Box::new(elem))));
                    }
                }
            }
            Some(Exact::BagEmpty) => {
                let elem = tys.first().cloned().unwrap_or(Sort::Int);
                return Ok((format!("((as const (Array {} Int)) 0)", elem.render(self.e)), Sort::Bag(Box::new(elem))));
            }
            Some(Exact::BagAdd) => {
                let elem = tys.first().cloned().unwrap_or(Sort::Int);
                let (x, b) = (&vals[0], &vals[1]);
                return Ok((format!("(store {b} {x} (+ (select {b} {x}) 1))"), Sort::Bag(Box::new(elem))));
            }
            Some(Exact::BagCount) => {
                // A count is a `Nat`, as at a call of any function giving
                // one: Z3's array could count a value negatively, a
                // program's bag can't.
                let app = format!("(select {} {})", vals[1], vals[0]);
                self.nat_fact(&app);
                return Ok((app, Sort::Int));
            }
            Some(Exact::BagSum) => {
                let elem = tys.first().cloned().unwrap_or(Sort::Int);
                return Ok((format!("((_ map (+ (Int Int) Int)) {} {})", vals[0], vals[1]), Sort::Bag(Box::new(elem))));
            }
            // How much a value holds, counted as its type says.
            Some(Exact::Size) => {
                let s = tys.first().cloned().ok_or(Outside::Phrase("`size` without its type"))?;
                return Ok((self.size_term(&vals[0], &s)?, Sort::Size));
            }
            Some(Exact::Bytes) => return Ok((self.bytes_of(&vals[0]), Sort::Seq(Box::new(Sort::Int)))),
            // An array but its first element: the slice after it, as the
            // runtime's primitive makes it, so a sequence pattern's rest is
            // known (`x :: rest` on `b"ab" ++ post` leaves `b"b" ++ post`, #232).
            Some(Exact::ArrayRest) => {
                let xs = &vals[0];
                return Ok((self.seq_extract(xs, "1", &format!("(- (seq.len {xs}) 1)")), rs));
            }
            // Elements `i` to `j`, not `j`: the slice the runtime's
            // primitive makes, so its elements are known.
            Some(Exact::ArraySlice) => {
                let (xs, i, j) = (&vals[0], &vals[1], &vals[2]);
                return Ok((self.seq_extract(xs, i, &format!("(- {j} {i})")), rs));
            }
            Some(Exact::ArrayEmpty) => return Ok((format!("(as seq.empty {})", rs.render(self.e)), rs)),
            Some(Exact::ArrayOne) => return Ok((self.seq_unit(&vals[0]), rs)),
            // `word` occurs in `src` at `i` (the Rust primitive, exactly).
            Some(Exact::MatchesAt) => {
                let (src, i, w) = (&vals[0], &vals[1], &vals[2]);
                return Ok((
                    format!("(and (<= (+ {i} (seq.len {w})) (seq.len {src})) (= (seq.extract {src} {i} (seq.len {w})) {w}))"),
                    Sort::Bool,
                ));
            }
            None => {}
        }
        // A constant array of literals (a table): its length and each
        // element, as facts (#638).
        if args.is_empty() {
            if let Some(r) = self.array_table(d, &rs)? {
                return Ok(r);
            }
        }
        // A class's function of a known instance's dictionary is that
        // instance's function (#615).
        if self.e.class_methods.contains(&d) {
            if let Some((r, alias)) = self.member_app(env, d, args, &inner)? {
                let (app, _) = r;
                // A primitive's translation says all its result's type does.
                if self.gathers_posts() && !alias {
                    // A `Nat` result where the class's preconditions hold.
                    let spec = self.e.specs.get(&d);
                    let has_pre = spec.is_some_and(|s| s.preds.iter().any(|p| !p.is_post));
                    let nat = has_pre && self.is_nat_tm(&t);
                    let has_post = spec.is_some_and(|s| s.preds.iter().any(|p| p.is_post));
                    if (has_post || nat) && !self.post_gathered(&app) {
                        post_env.push(Ent::Term(app.clone(), rs.clone()));
                        let path = self.path.clone();
                        self.gather_post(&app, PostUse { def: d, env: post_env, nat, parts: Vec::new(), path, types: self.arg_types(env.len(), &info_ty, args), caller: env.to_vec(), wide: None, reached: None, tys: closed_tys.clone(), free: Vec::new(), extra: Vec::new(), given: self.in_given });
                    }
                }
                return Ok((app, rs));
            }
        }
        // At a dictionary Z3 can't see into (a class over a type
        // constructor, M25), a class's function is uninterpreted: one
        // function per dictionary and type arguments (#615 i).
        let opaque_dict = self.e.class_methods.contains(&d)
            && self.dict_pos(d).and_then(|p| inner.get(p)).is_some_and(|e| matches!(e, Ent::Term(_, Sort::Unin(..))));
        // Otherwise a class's function, and an instance's dictionary, are
        // inlined: reading a field of the dictionary.
        if !opaque_dict && (self.e.class_methods.contains(&d) || self.e.dict_defs.contains(&d)) {
            if let Some(mut body) = self.e.g.defs[d.0 as usize].body.clone() {
                for _ in 0..inner.len() {
                    match body {
                        Tm::Lam(_, _, _, b) => body = (*b).clone(),
                        _ => return out("a class's function that is not a function"),
                    }
                }
                let (app, s) = self.term(&inner, &body)?;
                self.expect(&s, &rs)?;
                if self.gathers_posts() {
                    let has_post = self.e.specs.get(&d).is_some_and(|s| s.preds.iter().any(|p| p.is_post));
                    // What the result's type says of it: a class's type's
                    // predicates (#176), of the result or of its parts.
                    let parts = if self.post_gathered(&app) { Vec::new() } else { self.part_terms(&post_env, &t, &app, &rs) };
                    if (has_post || !parts.is_empty()) && !self.post_gathered(&app) {
                        post_env.push(Ent::Term(app.clone(), rs.clone()));
                        let path = self.path.clone();
                        self.gather_post(&app, PostUse { def: d, env: post_env, nat: false, parts, path, types: self.arg_types(env.len(), &info_ty, args), caller: env.to_vec(), wide: None, reached: None, tys: closed_tys.clone(), free: Vec::new(), extra: Vec::new(), given: self.in_given });
                    }
                }
                return Ok((app, rs));
            }
        }
        let inst = Inst { def: d, tys: tys.clone(), funs: funs.clone(), descs, tables };
        let name = self.inst_name(&inst);
        if !self.insts.contains_key(&inst) && !self.funs.contains_key(&name) {
            if self.reflected(d) && !opaque_dict {
                self.insts.insert(inst.clone(), None);
                self.inst_queue.push(inst.clone());
            } else {
                let mut arg_sorts = Vec::new();
                for e in &post_env {
                    if let Ent::Term(_, s) = e {
                        arg_sorts.push(s.render(self.e));
                    }
                }
                self.funs.insert(name.clone(), format!("(declare-fun {name} ({}) {})", arg_sorts.join(" "), rs.render(self.e)));
                self.string_builtin(d, &name);
                if self.is_nat_tm(&t) {
                    self.nat_axiom(&name, &arg_sorts, false);
                }
            }
        }
        let app = if vals.is_empty() { name } else { format!("({name} {})", vals.join(" ")) };
        if self.gathers_posts() {
            // At a call on program values the result is a `Nat` where the
            // callee's precondition holds (outside it, a reflected body such
            // as `n - 1` can be negative).
            let nat = self.is_nat_tm(&t);
            let spec = self.e.specs.get(&d);
            let has_pre = spec.is_some_and(|s| s.preds.iter().any(|p| !p.is_post));
            let has_post = spec.is_some_and(|s| s.preds.iter().any(|p| p.is_post));
            // In a body, the arguments are the parameters' terms: a `Nat`
            // result is so where they are of the callee's types, like a
            // postcondition.
            let in_body = self.in_def;
            if nat && !has_pre && !in_body {
                let a = app.clone();
                self.nat_fact(&a);
            }
            let nat = nat && (has_pre || in_body);
            let mut parts = Vec::new();
            if !self.post_gathered(&app) {
                // The result's type at these arguments: a type argument
                // may be refined too (`Pair Bool (s~Nat, s > 3)` for `Pair a b`).
                let at = if computed { None } else { self.result_type_at(env.len(), &info_ty, args) };
                parts = match at {
                    Some(rt) => self.part_terms(env, &rt, &app, &rs),
                    None => self.part_terms(&post_env, &t, &app, &rs),
                };
                // The result's own refinement where a type argument gives it
                // (`r~a` at a `Digit`, #916): its postconditions don't.
                if let Some(base) = (!computed).then(|| self.result_base_at(env.len(), &info_ty, args)).flatten() {
                    for p in self.top_terms(env, &base, &app, &rs) {
                        if !parts.contains(&p) {
                            parts.push(p);
                        }
                    }
                }
            }
            // A function with a `forall` precondition: the calls in its body
            // are reached where this one is (`reached_fn`).
            let reached = (self.forall_pre(d) && self.insts.contains_key(&inst)).then(|| {
                let f = self.reached_fn(&inst);
                let at = if vals.is_empty() { f.clone() } else { format!("({f} {})", vals.join(" ")) };
                (f, at)
            });
            if (has_post || nat || reached.is_some() || !parts.is_empty() || self.measured(d)) && !self.post_gathered(&app) {
                // One given descriptors is a function of its own at each.
                let wide = if inst.descs.is_empty() && inst.tables.is_empty() { self.wide_types(env.len(), &info_ty, args) } else { None };
                post_env.push(Ent::Term(app.clone(), rs.clone()));
                let path = self.path.clone();
                self.gather_post(&app, PostUse { def: d, env: post_env, nat, parts, path, types: self.arg_types(env.len(), &info_ty, args), caller: env.to_vec(), wide, reached, tys: closed_tys.clone(), free: Vec::new(), extra: Vec::new(), given: self.in_given });
            }
        }
        Ok((app, rs))
    }

    /// That the bag `x`, of values of sort `elem`, is a list's: `bag.of`
    /// of the list `bag.list` gives for it.
    fn bag_list(&mut self, elem: &Sort, x: &str) -> Tx<String> {
        let of = self.ensure_bag_of(elem)?;
        let es = elem.render(self.e);
        let Some(list) = self.e.g.well_known.list else { return out("no lists") };
        let name = if *elem == Sort::Int { "|bag.list|".to_string() } else { sym(&format!("bag.list<{es}>")) };
        let l = ty_sym(self.e, list);
        self.funs.entry(name.clone()).or_insert_with(|| format!("(declare-fun {name} ((Array {es} Int)) ({l} {es}))"));
        Ok(format!("(= {x} ({of} ({name} {x})))"))
    }

    /// `bag.of` on lists of `elem` (#553, #625).
    fn ensure_bag_of(&mut self, elem: &Sort) -> Tx<String> {
        let es = elem.render(self.e);
        let name = if *elem == Sort::Int { "|bag.of|".to_string() } else { sym(&format!("bag.of<{es}>")) };
        if self.funs.contains_key(&name) {
            return Ok(name);
        }
        let e = self.e;
        let wk = &e.g.well_known;
        let (Some(list), Some(cons)) = (wk.list, wk.cons) else { return out("no lists") };
        if let std::collections::btree_map::Entry::Vacant(v) = self.datatypes.entry(list) {
            v.insert(1);
            self.datatype_decl(list)?;
        }
        let def = format!(
            "(define-fun-rec {name} ((xs ({l} {es}))) (Array {es} Int) (ite ({c} xs) (let ((b ({name} ({t} xs))) (h ({hd} xs))) (store b h (+ (select b h) 1))) ((as const (Array {es} Int)) 0)))",
            l = ty_sym(self.e, list),
            c = tester(self.e, cons),
            t = sel_sym(self.e, cons, 1),
            hd = sel_sym(self.e, cons, 0),
        );
        self.funs.insert(name.clone(), def);
        Ok(name)
    }

    fn prim(&mut self, env: &[Ent], p: &Prim, args: &[Tm]) -> Tx<(String, Sort)> {
        // `==` at a type holding functions compares them at their
        // parameters' types (§7.3).
        if matches!(p, Prim::Eq | Prim::Ne) && args.len() == 3 {
            if let Some(r) = self.eq_at(env, p, args)? {
                return Ok(r);
            }
        }
        let mut ts = Vec::new();
        let n = match p {
            Prim::Sub | Prim::Index | Prim::Eq | Prim::Ne => 2,
            Prim::Len => 1,
            _ => args.len(),
        };
        for a in &args[..n.min(args.len())] {
            ts.push(self.term(env, a)?);
        }
        let bin = |op: &str, ts: &[(String, Sort)], s: Sort| Ok((format!("({op} {} {})", ts[0].0, ts[1].0), s));
        // An operator the type checker rejected (`<` on a record) keeps
        // its operands (§7.3): their sorts say so.
        let list = self.wk().list;
        let is_list = |s: &Sort| matches!(s, Sort::Data(id, _) if Some(*id) == list);
        if let (Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge, Sort::Size) = (p, &ts[0].1) {
            self.expect(&ts[1].1, &Sort::Size)?;
            let (a, b) = if matches!(p, Prim::Lt | Prim::Le) { (&ts[0].0, &ts[1].0) } else { (&ts[1].0, &ts[0].0) };
            return Ok((Self::size_less(a, b, matches!(p, Prim::Lt | Prim::Gt)), Sort::Bool));
        }
        match p {
            Prim::Add | Prim::Sub | Prim::Mul | Prim::Div | Prim::Rem | Prim::Neg | Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge => {
                for (_, s) in &ts {
                    self.expect(s, &Sort::Int)?;
                }
            }
            Prim::Eq | Prim::Ne | Prim::Concat => {
                self.expect(&ts[1].1, &ts[0].1)?;
                // Of a type the prover can't restrict to (`eq_at`), values
                // holding functions aren't compared.
                if matches!(p, Prim::Eq | Prim::Ne) && args.len() == 3 {
                    let s = ts[0].1.clone();
                    if self.holds_fun(&s) {
                        return out("a comparison of values holding functions of a type the prover can't see");
                    }
                }
            }
            Prim::Index => self.expect(&ts[1].1, &Sort::Int)?,
            _ => {}
        }
        match p {
            Prim::Add => bin("+", &ts, Sort::Int),
            Prim::Sub => bin("-", &ts, Sort::Int),
            Prim::Mul => bin("*", &ts, Sort::Int),
            Prim::Div => bin("div", &ts, Sort::Int),
            Prim::Rem => bin("mod", &ts, Sort::Int),
            Prim::Neg => Ok((format!("(- {})", ts[0].0), Sort::Int)),
            Prim::Lt => bin("<", &ts, Sort::Bool),
            Prim::Le => bin("<=", &ts, Sort::Bool),
            Prim::Gt => bin(">", &ts, Sort::Bool),
            Prim::Ge => bin(">=", &ts, Sort::Bool),
            Prim::Eq => bin("=", &ts, Sort::Bool),
            Prim::Ne => Ok((format!("(not (= {} {}))", ts[0].0, ts[1].0), Sort::Bool)),
            Prim::Concat => match &ts[0].1 {
                s @ (Sort::Str | Sort::Seq(_)) => {
                    let s = s.clone();
                    let t = self.seq_concat(&ts[0].0, &ts[1].0);
                    Ok((t, s))
                }
                s if is_list(s) => {
                    let s = s.clone();
                    let f = self.list_fun("append", &s, 2, s.clone())?;
                    Ok((format!("({f} {} {})", ts[0].0, ts[1].0), s))
                }
                // Only strings, arrays and lists have `++`.
                _ => Err(self.ill_sorted()),
            },
            Prim::Len => match &ts[0].1 {
                Sort::Seq(_) => Ok((format!("(seq.len {})", ts[0].0), Sort::Int)),
                // A string's length is its characters.
                Sort::Str => {
                    let t = format!("({CHARS} {})", ts[0].0);
                    self.nat_fact(&t);
                    Ok((t, Sort::Int))
                }
                s if is_list(s) => {
                    let s = s.clone();
                    let f = self.list_fun("len", &s, 1, Sort::Int)?;
                    let ls = s.render(self.e);
                    self.nat_axiom(&f, &[ls], true);
                    let t = format!("({f} {})", ts[0].0);
                    self.nat_fact(&t);
                    Ok((t, Sort::Int))
                }
                // Only strings, arrays and lists have `len`.
                _ => Err(self.ill_sorted()),
            },
            Prim::Index => {
                let elem = match &ts[0].1 {
                    Sort::Seq(e) => (**e).clone(),
                    Sort::Str => Sort::Int,
                    _ => return Err(self.ill_sorted()),
                };
                let t = format!("(seq.nth {} {})", ts[0].0, ts[1].0);
                // An element has its type's refinement (#624): a `U8` of
                // `Bytes` is `>= 0` and `< 256`.
                if self.in_def && self.bound_parts.is_some() {
                    self.index_parts(&ts[0].0, &ts[1].0);
                } else if !self.in_def && self.first_met(&t) {
                    self.index_parts(&ts[0].0, &ts[1].0);
                    if let Some(ety) = args.get(2) {
                        let facts = self.value_terms(env, ety, &t, &elem);
                        self.reached_facts(facts);
                    }
                    if let Sort::Data(..) = &elem {
                        self.real_values.push((t.clone(), elem.clone(), self.path.clone()));
                    }
                }
                Ok((t, elem))
            }
            Prim::Par => Ok(ts[0].clone()),
            Prim::When => out("a `when`"),
            Prim::Builtin(n) => Err(Outside::Of(match self.e.hidden_home(&self.user, n) {
                Some(home) => text!("a private function built into `{}`", module_named(&home)),
                None => text!("the builtin `{}`", verbatim(n)),
            })),
            Prim::Forall(_) | Prim::SameValues => out("a `forall`"),
            Prim::Have => unreachable!("its value is its last argument (`term`)"),
        }
    }

    /// The size (§5.3) of term `t` of sort `s`: its parts, and the sum of
    /// its numbers' distances from zero, which only breaks ties.
    fn size_term(&mut self, t: &str, s: &Sort) -> Tx<String> {
        let (p, n) = self.size_pair(t, s)?;
        for x in [&p, &n] {
            if x.starts_with("(|#") {
                self.nat_fact(x);
            }
        }
        self.sorts.insert(SIZE.into(), 0);
        Ok(format!("({} {p} {n})", sym(SIZE_MK)))
    }

    /// `t`'s parts and numbers, each a term.
    fn size_pair(&mut self, t: &str, s: &Sort) -> Tx<(String, String)> {
        let (hp, hn) = self.size_holds(s)?;
        let zero = || "0".to_string();
        Ok(match s {
            Sort::Int => (zero(), format!("(abs {t})")),
            Sort::Size => size_split(t),
            Sort::Str => (format!("({CHARS} {t})"), zero()),
            Sort::Seq(e) => {
                let (ep, en) = self.size_holds(e)?;
                let len = format!("(seq.len {t})");
                let p = if ep { format!("(+ {len} ({} {t}))", self.size_seq(e, 0)?) } else { len };
                let n = if en { format!("({} {t})", self.size_seq(e, 1)?) } else { zero() };
                (p, n)
            }
            Sort::Data(..) => {
                self.size_fun(s)?;
                let f = |k: usize, on: bool, me: &Self| if on { format!("({} {t})", me.size_name(k, s)) } else { zero() };
                (f(0, hp, self), f(1, hn, self))
            }
            Sort::Unin(..) if hp => (format!("({} {t})", self.size_unin(s, 0)), format!("({} {t})", self.size_unin(s, 1))),
            _ => (zero(), zero()),
        })
    }

    /// The name of the function giving the parts (`k` 0) or the numbers
    /// (1) of a value of sort `s`.
    fn size_name(&self, k: usize, s: &Sort) -> String {
        sym(&format!("{}{}>", SIZE_FNS[k], s.render(self.e)))
    }

    /// Whether a value of sort `s` can hold parts, and numbers: yes, for all
    /// this knows, where a sort is grown from one that holds it (`grow`).
    fn size_holds(&mut self, s: &Sort) -> Tx<(bool, bool)> {
        let mut todo: Vec<(Sort, Way)> = vec![(s.clone(), Vec::new())];
        let mut seen: HashSet<Sort> = HashSet::new();
        let (mut p, mut n) = (false, false);
        while let Some((x, mut way)) = todo.pop() {
            if (p && n) || !seen.insert(x.clone()) {
                continue;
            }
            match &x {
                Sort::Int => n = true,
                Sort::Str => p = true,
                Sort::Size => (p, n) = (true, true),
                Sort::Seq(e) => {
                    p = true;
                    todo.push(((**e).clone(), way));
                }
                Sort::Unin(u, _) => {
                    if !self.size_none(u) {
                        (p, n) = (true, true);
                    }
                }
                Sort::Data(id, sargs) => {
                    if self.nested(*id) {
                        let node = self.sort_node(&x);
                        if grow::grown(&way, &node) {
                            (p, n) = (true, true);
                            continue;
                        }
                        way.push((Rc::new(node), x.clone()));
                    }
                    let senv = self.sort_env(*id, sargs);
                    for c in self.e.g.tys[id.0 as usize].ctors.clone() {
                        for (k, f) in self.con_fields(c, &senv)? {
                            if self.e.g.is_runtime_field(c, k) {
                                p = true;
                                todo.push((f, way.clone()));
                            }
                        }
                    }
                }
                Sort::Bool | Sort::Bag(_) | Sort::Fun(..) => {}
            }
        }
        Ok((p, n))
    }

    /// Whether the uninterpreted sort named `n` is a built-in type without
    /// constructors, whose values have no size.
    fn size_none(&self, n: &str) -> bool {
        self.e.g.tys.iter().any(|t| t.ctors.is_empty() && format!("{}.{}", t.module, t.name) == *n)
    }

    /// The function giving what the elements (of sort `e`) of a sequence
    /// hold: the sum of their parts (`k` 0) or of their numbers (1). Z3 is
    /// given what it is for no elements, one, and `++`, and that a slice
    /// holds no more than the sequence it is of: lemmas, as a string's
    /// length has (`chars_fun`), its definition given in the query for a
    /// model (`Query::sums`).
    fn size_seq(&mut self, e: &Sort, k: usize) -> Tx<String> {
        let r = e.render(self.e);
        let f = sym(&format!("{SUM}{}{r}>", SIZE_FNS[k]));
        if !self.funs.contains_key(&f) {
            self.funs.insert(f.clone(), format!("(declare-fun {f} ((Seq {r})) Int)"));
            self.nat_axiom(&f, &[format!("(Seq {r})")], true);
            let one = self.size_pair("x", e)?;
            let one = if k == 0 { one.0 } else { one.1 };
            let first = self.size_pair("(seq.nth s 0)", e)?;
            let first = if k == 0 { first.0 } else { first.1 };
            let rest = "(seq.extract s 1 (- (seq.len s) 1))";
            self.model_defs.insert(f.clone(), format!("(define-fun-rec {f} ((s (Seq {r}))) Int{SUM_BODY}(+ {first} ({f} {rest}))))"));
            let facts = [
                ("empty", format!("(= ({f} (as seq.empty (Seq {r}))) 0)")),
                ("unit", format!("(forall ((x {r})) (! (= ({f} (seq.unit x)) {one}) :pattern (({f} (seq.unit x)))))")),
                ("concat", format!("(forall ((x (Seq {r})) (y (Seq {r}))) (! (= ({f} (seq.++ x y)) (+ ({f} x) ({f} y))) :pattern (({f} (seq.++ x y)))))")),
                ("slice", format!("(forall ((s (Seq {r})) (i Int) (n Int)) (! (<= ({f} (seq.extract s i n)) ({f} s)) :pattern (({f} (seq.extract s i n)))))")),
                (
                    "rest",
                    format!("(forall ((s (Seq {r})) (n Int)) (! (=> (and (< 0 (seq.len s)) (= n (- (seq.len s) 1))) (= ({f} s) (+ {first} ({f} (seq.extract s 1 n))))) :pattern (({f} (seq.extract s 1 n)))))"),
                ),
            ];
            for (k, a) in facts {
                let key = format!("{f}.{k}");
                self.axioms.insert(key.clone(), a);
                self.lemmas.insert(key);
            }
        }
        Ok(f)
    }

    /// `a < b` (`strict`) or `a <= b` of sizes: by their parts, and then
    /// by their numbers.
    fn size_less(a: &str, b: &str, strict: bool) -> String {
        let ((ap, an), (bp, bn)) = (size_split(a), size_split(b));
        let last = if strict { "<" } else { "<=" };
        match (ap == bp, an == bn) {
            (true, _) => format!("({last} {an} {bn})"),
            (_, true) => format!("({last} {ap} {bp})"),
            _ => format!("({} {ap} {an} {bp} {bn})", sym(SIZE_LT[usize::from(!strict)])),
        }
    }

    /// What the solver is told of builtin `d` of `std.string`, named `name`,
    /// where its postconditions can't say it in characters: an axiom of the
    /// function, declared, and its definition in the query for a model. (Not
    /// a definition here too: Z3 deepens its unfolding of every definition
    /// together, and never ends.)
    fn string_builtin(&mut self, d: DefId, name: &str) {
        let info = &self.e.g.defs[d.0 as usize];
        if &*info.module != "std.string" {
            return;
        }
        let base = name.trim_end_matches('|').trim_end_matches(&*info.name).to_string();
        let first = format!("{base}string_first|");
        let (axiom, model) = match &*info.name {
            "from_char" => (
                format!("(forall ((c Int)) (! (= ({name} c) (seq.unit c)) :pattern (({name} c))))"),
                Some(format!("((c Int)) {STR} (seq.unit c)")),
            ),
            "string_first" => (
                format!("(forall ((s {STR})) (! (=> (< 0 (seq.len s)) (= ({name} s) (seq.nth s 0))) :pattern (({name} s))))"),
                Some(format!("((s {STR})) Int (seq.nth s 0)")),
            ),
            "string_rest" => {
                self.funs.entry(first.clone()).or_insert_with(|| format!("(declare-fun {first} ({STR}) Int)"));
                (
                    format!("(forall ((s {STR})) (! (=> (< 0 (seq.len s)) (= s (seq.++ (seq.unit ({first} s)) ({name} s)))) :pattern (({name} s))))"),
                    Some(format!("((s {STR})) {STR} (seq.extract s 1 (- (seq.len s) 1))")),
                )
            }
            // A string whose bytes begin another's begins it: no character's
            // bytes begin another character's.
            "string_prefix" => {
                self.bytes_fun();
                (
                    format!("(forall ((s {STR}) (k Int)) (! (=> (seq.prefixof ({BYTES} ({name} s k)) ({BYTES} s)) (seq.prefixof ({name} s k) s)) :pattern (({name} s k))))"),
                    None,
                )
            }
            _ => return,
        };
        let key = format!("{name}{STRING_AXIOM}");
        self.axioms.insert(key.clone(), axiom);
        self.lemmas.insert(key);
        if let Some(m) = model {
            self.model_defs.insert(name.to_string(), format!("(define-fun-rec {name} {m})"));
        }
    }

    /// An array of `Char`, as a type: what a string is to the solver.
    fn chars_ty(&self) -> Option<Tm> {
        let g = &self.e.g;
        let char = g.well_known.layouts.iter().find(|(d, _)| &*g.defs[d.0 as usize].name == "Char")?.0;
        Some(Tm::TyConApp(g.well_known.array?, vec![Tm::Def(char)]))
    }

    /// A string literal: its characters' scalar values.
    fn string_literal(&mut self, s: &str) -> String {
        let chars: Vec<u32> = s.chars().map(u32::from).collect();
        let t = smt_ints(&chars);
        self.literals.insert(t.clone(), s.as_bytes().to_vec());
        t
    }

    /// The UTF-8 bytes of the string `x`: a literal's, written out; otherwise
    /// a function of it Z3 is given facts about (`bytes_fun`), with those
    /// that hold of every string said of this one, for the queries that
    /// leave out quantified ones. Those of `a ++ b` are `a`'s and then `b`'s.
    fn bytes_of(&mut self, x: &str) -> String {
        if let Some(b) = self.literals.get(x) {
            return smt_bytes(&b.clone());
        }
        self.bytes_fun();
        let t = format!("({BYTES} {x})");
        if !self.in_def && self.fact_seen.insert(format!("bytes {x}")) {
            self.asserts.push(format!("(= ({TEXT} {t}) {x})"));
            self.asserts.push(format!("(and (<= (seq.len {x}) (seq.len {t})) (<= (seq.len {t}) (* 4 (seq.len {x}))))"));
            if let Some(v) = self.valid_utf8(&t) {
                self.asserts.push(v);
            }
        }
        // Written out, but with the function applied to `a ++ b` said to be
        // that too: a string equal to it, however it is written, then has
        // the same bytes.
        if let Some(SeqPart::Concat(a, b)) = self.parts.get(x).cloned() {
            let (a, b) = (self.bytes_of(&a), self.bytes_of(&b));
            let whole = self.seq_concat(&a, &b);
            if !self.in_def && self.fact_seen.insert(format!("whole {x}")) {
                self.asserts.push(format!("(= {t} {whole})"));
            }
            return whole;
        }
        t
    }

    /// The string whose UTF-8 bytes are `b`.
    fn text_of(&mut self, b: &str) -> String {
        if let Some(x) = b.strip_prefix(&format!("({BYTES} ")).and_then(|x| x.strip_suffix(')')) {
            return x.to_string();
        }
        self.bytes_fun();
        self.text_fact();
        let t = format!("({TEXT} {b})");
        if !self.in_def && self.fact_seen.insert(format!("text {b}")) {
            if let Some(v) = self.valid_utf8(b) {
                self.asserts.push(format!("(=> {v} (= ({BYTES} {t}) {b}))"));
            }
        }
        t
    }

    /// A string made of valid UTF-8 has those bytes: a lemma, given only
    /// where a string is made of bytes. Of the other strings with a `TEXT`,
    /// those said to be made of their own bytes (`bytes_fun`), it says
    /// nothing new.
    fn text_fact(&mut self) {
        let key = format!("{BYTES}.text");
        if self.axioms.contains_key(&key) {
            return;
        }
        let saved = std::mem::replace(&mut self.in_def, true);
        let valid = self.valid_utf8("a0");
        self.in_def = saved;
        if let Some(b) = valid {
            self.axioms.insert(key.clone(), format!("(forall ((a0 (Seq Int))) (! (=> {b} (= ({BYTES} ({TEXT} a0)) a0)) :pattern (({TEXT} a0))))"));
            self.lemmas.insert(key);
        }
    }

    /// A string's UTF-8 bytes, as a function of its characters. Z3 is given
    /// what they are for no characters, one, and characters after
    /// characters; that the string is the one with those bytes; how many
    /// they are; and that they begin with the first character's. Those facts
    /// are lemmas (`lemmas`): the query for a model defines the functions by
    /// recursion instead.
    ///
    /// Each fact is true of every sequence of integers, not only of those
    /// that are characters, so none needs a guard: a number that is no
    /// character is given itself as its one byte (`enc`), no byte being
    /// negative or past `0xD7FF`. So no character's bytes, nor such a number's,
    /// begin another's, and different sequences have different bytes. And
    /// `valid_utf8 b` says that `b` is the bytes of some sequence, which for
    /// bytes, each below 256, is what the builtin computes.
    fn bytes_fun(&mut self) {
        if self.funs.contains_key(BYTES) {
            return;
        }
        let unit = |x: &str| format!("(seq.unit {x})");
        let cont = |d: &str| format!("(seq.unit (+ 128 (mod {d} 64)))");
        self.funs.insert(
            ENC.into(),
            format!(
                "(define-fun {ENC} ((c Int)) (Seq Int) (ite (or (< c 128) (and (<= 55296 c) (< c 57344)) (<= 1114112 c)) (seq.unit c) (ite (< c 2048) (seq.++ {} {}) (ite (< c 65536) (seq.++ {} {} {}) (seq.++ {} {} {} {})))))",
                unit("(+ 192 (div c 64))"),
                cont("c"),
                unit("(+ 224 (div c 4096))"),
                cont("(div c 64)"),
                cont("c"),
                unit("(+ 240 (div c 262144))"),
                cont("(div c 4096)"),
                cont("(div c 64)"),
                cont("c"),
            ),
        );
        self.funs.insert(BYTES.into(), format!("(declare-fun {BYTES} ({STR}) (Seq Int))"));
        self.funs.insert(TEXT.into(), format!("(declare-fun {TEXT} ((Seq Int)) {STR})"));
        self.model_defs.insert(
            BYTES.into(),
            format!("(define-fun-rec {BYTES} ((s {STR})) (Seq Int) (ite (= (seq.len s) 0) (as seq.empty (Seq Int)) (seq.++ ({ENC} (seq.nth s 0)) ({BYTES} (seq.extract s 1 (- (seq.len s) 1))))))"),
        );
        // Each first byte says how many follow, if they are there.
        let at = |k: usize| format!("(seq.nth b {k})");
        let from = |n: usize| format!("({TEXT} (seq.extract b {n} (- (seq.len b) {n})))");
        self.model_defs.insert(
            TEXT.into(),
            format!(
                "(define-fun-rec {TEXT} ((b (Seq Int))) {STR} (ite (= (seq.len b) 0) (as seq.empty (Seq Int)) (ite (and (<= 194 {0} 223) (<= 2 (seq.len b))) (seq.++ (seq.unit (+ (* 64 (- {0} 192)) (- {1} 128))) {4}) (ite (and (<= 224 {0} 239) (<= 3 (seq.len b))) (seq.++ (seq.unit (+ (* 4096 (- {0} 224)) (* 64 (- {1} 128)) (- {2} 128))) {5}) (ite (and (<= 240 {0} 244) (<= 4 (seq.len b))) (seq.++ (seq.unit (+ (* 262144 (- {0} 240)) (* 4096 (- {1} 128)) (* 64 (- {2} 128)) (- {3} 128))) {6}) (seq.++ (seq.unit {0}) {7}))))))",
                at(0), at(1), at(2), at(3), from(2), from(3), from(4), from(1),
            ),
        );
        // A character's first byte.
        let lead = |c: &str| format!("(ite (or (< {c} 128) (and (<= 55296 {c}) (< {c} 57344)) (<= 1114112 {c})) {c} (ite (< {c} 2048) (+ 192 (div {c} 64)) (ite (< {c} 65536) (+ 224 (div {c} 4096)) (+ 240 (div {c} 262144)))))");
        // `a0` is the axioms' own: nothing is asserted of it on the way.
        let saved = std::mem::replace(&mut self.in_def, true);
        let (of_string, of_bytes) = (self.valid_utf8(&format!("({BYTES} a0)")), self.valid_utf8("a0"));
        self.in_def = saved;
        // What is so of any string's bytes: one fact, as one term asks for it.
        let mut each = format!("(= ({TEXT} ({BYTES} a0)) a0) (<= (seq.len a0) (seq.len ({BYTES} a0))) (<= (seq.len ({BYTES} a0)) (* 4 (seq.len a0)))");
        if let (Some(s), Some(b)) = (of_string, of_bytes) {
            each += &format!(" {s}");
            let f = b.trim_start_matches('(').split(' ').next().unwrap_or_default().to_string();
            self.model_defs.insert(f.clone(), format!("(define-fun-rec {f} ((a0 (Seq Int))) Bool (= ({BYTES} ({TEXT} a0)) a0))"));
        }
        let facts = [
            ("each", format!("(forall ((a0 {STR})) (! (and {each}) :pattern (({BYTES} a0))))")),
            ("empty", format!("(= ({BYTES} (as seq.empty (Seq Int))) (as seq.empty (Seq Int)))")),
            ("unit", format!("(forall ((c Int)) (! (= ({BYTES} (seq.unit c)) ({ENC} c)) :pattern (({BYTES} (seq.unit c)))))")),
            ("concat", format!("(forall ((x {STR}) (y {STR})) (! (= ({BYTES} (seq.++ x y)) (seq.++ ({BYTES} x) ({BYTES} y))) :pattern (({BYTES} (seq.++ x y)))))")),
            ("first", format!("(forall ((a0 {STR})) (! (=> (< 0 (seq.len a0)) (= (seq.nth ({BYTES} a0) 0) {})) :pattern ((seq.nth ({BYTES} a0) 0))))", lead("(seq.nth a0 0)"))),
        ];
        for (k, a) in facts {
            let key = format!("{BYTES}.{k}");
            self.axioms.insert(key.clone(), a);
            self.lemmas.insert(key);
        }
    }

    /// The size functions of an uninterpreted sort, a type parameter's (or
    /// an opaque datatype's): counts Z3 knows nothing more of.
    fn size_unin(&mut self, s: &Sort, k: usize) -> String {
        let f = self.size_name(k, s);
        let r = s.render(self.e);
        self.funs.entry(f.clone()).or_insert_with(|| format!("(declare-fun {f} ({r}) Int)"));
        self.nat_axiom(&f, &[r], false);
        f
    }

    /// Define the size functions of datatype sort `s` (§5.3), with those of
    /// the datatype sorts it holds, as the program's functions are
    /// (`size_defs`, given with the reflected definitions): a query that
    /// leaves definitions out leaves these out too. One grown from a sort
    /// on the way to it (`size_way`) waits (`grow`).
    fn size_fun(&mut self, s: &Sort) -> Tx<()> {
        if self.size_defs.contains_key(&self.size_name(0, s)) {
            return Ok(());
        }
        if !self.size_way.is_empty() && grow::grown(&self.size_way, &self.sort_node(s)) {
            let way = self.size_way.clone();
            self.grown.sizes.entry(s.clone()).or_insert(way);
            return Ok(());
        }
        self.define_size(s)
    }

    /// Define datatype sort `s`'s size functions. A constructor with fields
    /// is a part, and has its fields'. Fields not kept at run time aren't
    /// counted.
    fn define_size(&mut self, s: &Sort) -> Tx<()> {
        self.grown.sizes.remove(s);
        let r = s.render(self.e);
        let holds = self.size_holds(s)?;
        let on = [holds.0, holds.1];
        // Named before their bodies are made, which apply them.
        for k in 0..2 {
            let f = self.size_name(k, s);
            self.size_defs.insert(f.clone(), (format!("({f} ((p0 {r})) Int)"), "0".into(), format!("(declare-fun {f} ({r}) Int)")));
        }
        let Sort::Data(id, sargs) = s else { return Ok(()) };
        let nested = self.nested(*id);
        if nested {
            self.size_way.push((Rc::new(self.sort_node(s)), s.clone()));
        }
        let cases = self.size_cases(*id, sargs);
        if nested {
            self.size_way.pop();
        }
        let cases = cases?;
        for k in 0..2 {
            let f = self.size_name(k, s);
            if !on[k] {
                self.size_defs.remove(&f);
                continue;
            }
            // As a `match` on the value is translated: each constructor
            // tested in order, the last one the case left.
            let mut cs = cases.clone();
            let mut body = cs.pop().map_or_else(|| "0".to_string(), |(_, b)| b[k].clone());
            for (c, b) in cs.into_iter().rev() {
                if b[k] != body {
                    body = format!("(ite ({} p0) {} {body})", self.tester_at(c, sargs), b[k]);
                }
            }
            self.nat_axiom(&f, std::slice::from_ref(&r), true);
            if let Some(d) = self.size_defs.get_mut(&f) {
                d.1 = body;
            }
        }
        Ok(())
    }

    /// The parts and the numbers of `p0` made with each constructor of
    /// datatype `id` at `sargs`.
    fn size_cases(&mut self, id: TyId, sargs: &[Sort]) -> Tx<Vec<(ConId, [String; 2])>> {
        let senv = self.sort_env(id, sargs);
        let mut cases = Vec::new();
        for c in self.e.g.tys[id.0 as usize].ctors.clone() {
            let (mut ps, mut ns) = (Vec::new(), Vec::new());
            for (k, y) in self.con_fields(c, &senv)? {
                if !self.e.g.is_runtime_field(c, k) {
                    continue;
                }
                if ps.is_empty() {
                    ps.push("1".to_string());
                }
                let field = format!("({} p0)", self.sel_at(c, k, sargs));
                let (p, n) = self.size_pair(&field, &y)?;
                ps.extend((p != "0").then_some(p));
                ns.extend((n != "0").then_some(n));
            }
            cases.push((c, [sum(ps), sum(ns)]));
        }
        Ok(cases)
    }

    /// Sort `s` as a tree, a type constructor's key as the one it names.
    fn sort_node(&self, s: &Sort) -> Node {
        grow::sort_tree(s, &|n| match self.ty_funs.get(n)? {
            Ent::TyFun(id, ps, _) => Some(Node::new(format!("constructor {}", id.0), ps.iter().map(|p| self.sort_node(p)).collect())),
            _ => None,
        })
    }

    /// `t`, a text of the query, with less of what sizes are (§5.3), which
    /// most proofs don't need and Z3 would unfold. Of the numbers in an
    /// array's elements, and in a value whose type holds others of its own
    /// type (a tree), it says nothing: they decide only between sizes of as
    /// many parts. And a size of any other type is only at least zero where
    /// nothing but another size's definition mentions it (a token's, in a
    /// list of tokens): a value has more parts than what it holds, whatever
    /// that is. `None` if the query says nothing of sizes.
    fn without_numbers(&self, focus: &Focus, t: &str) -> Option<String> {
        if !self.sorts.contains_key(SIZE) {
            return None;
        }
        let of_numbers = |f: &str| {
            let f = f.trim_start_matches(['|', '#']);
            f.strip_prefix(SUM).unwrap_or(f).starts_with(SIZE_FNS[1])
        };
        let recurses = |f: &String| {
            let (mut seen, mut stack) = (HashSet::new(), vec![f.trim_matches('|')]);
            while let Some(g) = stack.pop() {
                for n in self.size_defs.get(&format!("|{g}|")).into_iter().flat_map(|d| symbols(&d.1)) {
                    if n == f.trim_matches('|') {
                        return true;
                    }
                    if seen.insert(n) {
                        stack.push(n);
                    }
                }
            }
            false
        };
        let (deep, mut off): (BTreeSet<String>, BTreeSet<String>) = self.size_defs.keys().cloned().partition(|f| recurses(f));
        let numbers: BTreeSet<String> = deep.into_iter().filter(|f| of_numbers(f)).collect();
        let mut keep = |text: &str| {
            for n in symbols(text) {
                off.remove(&format!("|{n}|"));
            }
        };
        focus.group.iter().filter(|g| !self.size_defs.contains_key(&g.0)).for_each(|g| keep(&g.2));
        let line = |a: &String| format!("(assert {a})\n");
        let positive: HashSet<String> = self.size_defs.keys().filter_map(|f| self.axioms.get(f)).map(line).collect();
        let facts: HashSet<String> = self.axioms.iter().filter(|(k, _)| of_numbers(k) && (numbers.contains(*k) || k.starts_with(&format!("|#{SUM}")))).map(|(_, a)| line(a)).collect();
        t.split_inclusive('\n').filter(|l| l.starts_with("(assert ") && !positive.contains(*l) && !facts.contains(*l)).for_each(keep);
        off.extend(numbers);
        let t = match focus.declaring(&off) {
            Some((all, some)) => t.replacen(&all, &some, 1),
            None => t.to_string(),
        };
        Some(t.split_inclusive('\n').filter(|l| !facts.contains(*l)).collect())
    }

    /// What the lists `++` makes hold (§5.3): what both hold. By induction
    /// on the first, so Z3 is given it.
    fn size_appended(&mut self) {
        let list = self.wk().cons.map(|c| ty_sym(self.e, self.e.g.cons[c.0 as usize].ty)).unwrap_or_default();
        for (f, (head, _, _)) in self.size_defs.clone() {
            let Some(r) = head.split_once("((p0 ").and_then(|h| h.1.strip_suffix(")) Int)")) else { continue };
            let app = sym(&format!("list.append<{r}>"));
            if !r.starts_with(&format!("({list} ")) || !self.funs.contains_key(&app) {
                continue;
            }
            let key = format!("{f}.append");
            self.axioms.insert(key.clone(), format!("(forall ((x {r}) (y {r})) (! (= ({f} ({app} x y)) (+ ({f} x) ({f} y))) :pattern (({f} ({app} x y)))))"));
            self.lemmas.insert(key);
        }
    }

    /// `++` and `len` on lists, as recursive functions.
    fn list_fun(&mut self, what: &str, list: &Sort, _arity: usize, _res: Sort) -> Tx<String> {
        let e = self.e;
        let wk = &e.g.well_known;
        let (Some(cons), Some(nil)) = (wk.cons, wk.nil) else { return out("no lists") };
        let ls = list.render(self.e);
        let name = sym(&format!("list.{what}<{ls}>"));
        if self.funs.contains_key(&name) {
            return Ok(name);
        }
        let is_cons = tester(self.e, cons);
        let hd = sel_sym(self.e, cons, 0);
        let tl = sel_sym(self.e, cons, 1);
        let def = match what {
            "len" => format!("(define-fun-rec {name} ((xs {ls})) Int (ite ({is_cons} xs) (+ 1 ({name} ({tl} xs))) 0))"),
            _ => format!(
                "(define-fun-rec {name} ((xs {ls}) (ys {ls})) {ls} (ite ({is_cons} xs) ((as {c} {ls}) ({hd} xs) ({name} ({tl} xs) ys)) ys))",
                c = con_sym(self.e, cons)
            ),
        };
        let _ = nil;
        self.funs.insert(name.clone(), def);
        Ok(name)
    }

    fn case(&mut self, env: &[Ent], s: &Tm, c: &CaseTm) -> Tx<(String, Sort)> {
        let (st, ss) = self.term(env, s)?;
        let x = st.clone();
        let mut arms: Vec<(Option<String>, String, Sort)> = Vec::new();
        match &ss {
            Sort::Bool => {
                for (con, _, body) in &c.branches {
                    if matches!(body, Tm::Error) {
                        continue;
                    }
                    let cond = if Some(*con) == self.wk().true_con { x.clone() } else { format!("(not {x})") };
                    let (bt, bs) = self.arm(env, &arms, Some(&cond), body)?;
                    arms.push((Some(cond), bt, bs));
                }
            }
            Sort::Data(id, sargs) => {
                self.inst_sorts.insert(ss.clone());
                let senv = self.sort_env(*id, sargs);
                // The type's arguments, where the query knows the type of
                // the value matched: its fields' types are at them.
                let held = self.has_held(&ss);
                let of = (!self.in_def || held).then(|| self.type_of(env, s)).flatten();
                let of = of.and_then(|t| match force(&self.e.g, t.ty) {
                    Val::TyCon(i, args) if i == *id => Some((t.env, args)),
                    _ => None,
                });
                for (con, n, body) in &c.branches {
                    if matches!(body, Tm::Error) {
                        continue;
                    }
                    if self.e.g.cons[con.0 as usize].ty != *id {
                        return Err(self.ill_sorted());
                    }
                    let fs = self.con_fields(*con, &senv)?;
                    let cond = format!("({} {x})", self.tester_at(*con, sargs));
                    let mut used = BTreeSet::new();
                    crate::core::free_vars(body, 0, &mut used);
                    // What its fields' types are over: its type's scope, and
                    // the fields before each.
                    let mut at = of.as_ref().map(|(tenv, args)| (tenv.to_vec(), args.iter().cloned().collect::<Vec<Val>>()));
                    let mut env2 = env.to_vec();
                    for k in 0..*n {
                        match fs.iter().find(|(i, _)| *i == k) {
                            Some((_, fsort)) => {
                                let sel = format!("({} {x})", self.sel_at(*con, k, sargs));
                                let read = self.field_read(at.as_ref().map(|(e, v)| (&e[..], &v[..])), *con, k, sel, fsort);
                                env2.push(match read {
                                    Ok((x, xs)) => {
                                        if let Some((tenv, vals)) = &at {
                                            self.pattern_facts(tenv, vals, *con, k, &x, &xs, &cond, used.contains(&(n - 1 - k)));
                                        }
                                        Ent::Term(x, xs)
                                    }
                                    // Its type has no sort: outside where it is used.
                                    Err(_) => Ent::Opaque(VALUE_TYPE.into()),
                                });
                            }
                            None => {
                                let s = self.type_field_sort(*con, k, &senv);
                                env2.push(Ent::Ty(s, None, Bound::Widest));
                            }
                        }
                        if let (Some((tenv, vals)), Some(e)) = (&mut at, env2.last()) {
                            vals.push(Val::var(tenv.len()));
                            tenv.push(e.clone());
                        }
                    }
                    let (bt, bs) = self.arm(&env2, &arms, Some(&cond), body)?;
                    arms.push((Some(cond), bt, bs));
                }
            }
            // A string's one constructor holds its bytes (#170).
            Sort::Str => {
                let b = self.bytes_of(&x);
                for (_, n, body) in &c.branches {
                    if matches!(body, Tm::Error) {
                        continue;
                    }
                    let mut env2 = env.to_vec();
                    env2.extend((0..*n).map(|_| Ent::Term(b.clone(), Sort::Seq(Box::new(Sort::Int)))));
                    let (bt, bs) = self.arm(&env2, &arms, None, body)?;
                    arms.push((None, bt, bs));
                }
            }
            _ => {}
        }
        for (l, body) in &c.lits {
            if matches!(body, Tm::Error) {
                continue;
            }
            let (lt, ls) = match l {
                Lit::Num(n) => (smt_int(*n), Sort::Int),
                Lit::Big(n) => (smt_int((**n).clone()), Sort::Int),
                Lit::Str(s) => (self.string_literal(s), Sort::Str),
                Lit::Bytes(b) => (smt_bytes(b), Sort::Seq(Box::new(Sort::Int))),
            };
            self.expect(&ss, &ls)?;
            let cond = format!("(= {x} {lt})");
            let (bt, bs) = self.arm(env, &arms, Some(&cond), body)?;
            arms.push((Some(cond), bt, bs));
        }
        if let Some(d) = c.default.as_ref().filter(|d| !matches!(d, Tm::Error)) {
            let (bt, bs) = self.arm(env, &arms, None, d)?;
            arms.push((None, bt, bs));
        }
        let Some((_, last, sort)) = arms.pop() else { return out("a `match` with no reachable arm") };
        for (_, _, s) in &arms {
            self.expect(s, &sort)?;
        }
        let mut acc = last;
        while let Some((cond, bt, _)) = arms.pop() {
            acc = match cond {
                Some(c) => format!("(ite {c} {bt} {acc})"),
                None => bt,
            };
        }
        Ok((acc, sort))
    }

    /// A value a `match` names, field `k` of constructor `c` (its term
    /// `sel`, of sort `fs`): its type is the field's at `vals`, the matched
    /// value's type's arguments and the fields before it, over `env`. It
    /// has what that type says (§7.3), however deep it is in a value the
    /// query has, where `cond` (its constructor) holds and the arm uses it.
    #[allow(clippy::too_many_arguments)]
    fn pattern_facts(&mut self, env: &[Ent], vals: &[Val], c: ConId, k: usize, sel: &str, fs: &Sort, cond: &str, used: bool) {
        let g = &self.e.g;
        let fty = eval(g, &crate::core::Env::from(vals.to_vec()), &g.cons[c.0 as usize].fields[k].3);
        self.term_tys.entry(sel.to_string()).or_insert_with(|| Typed { env: Rc::new(env.to_vec()), ty: fty.clone() });
        if self.in_def || !used || !self.first_met(&format!("pattern {sel}")) {
            return;
        }
        let ty = quote(g, env.len(), &fty);
        self.reached_under(&[cond.to_string()], |b| {
            let facts = b.apart(|b| b.value_terms(env, &ty, sel, fs));
            b.reached_facts(facts);
            if let Sort::Data(..) = fs {
                b.real_values.push((sel.to_string(), fs.clone(), b.path.clone()));
            }
        });
    }

    /// The type of the value `t` (over `env`), where the query has it, with
    /// the scope it is over: a local's, a value a `match` names or a `let`
    /// binds (`term_tys`), a field's at its record's type, a function's
    /// result at its arguments.
    fn type_of(&mut self, env: &[Ent], t: &Tm) -> Option<Typed> {
        // Two scopes, `env` second, and its variables there.
        let both = |first: &Rc<Vec<Ent>>| {
            let all: Vec<Ent> = first.iter().chain(env).cloned().collect();
            let vars = (first.len()..all.len()).map(Val::var).collect::<crate::core::Env>();
            (Rc::new(all), vars)
        };
        let g = &self.e.g;
        match t {
            Tm::Var(i) => match &env[env.len().checked_sub(1 + i)?] {
                Ent::Opaque(m) => {
                    let l: usize = m.strip_prefix('@')?.parse().ok()?;
                    let ty = self.ctx_src.get(l)?.ty.clone();
                    Some(Typed { env: Rc::new((0..self.ctx_src.len()).map(|k| Ent::Opaque(format!("@{k}"))).collect()), ty })
                }
                Ent::Term(x, _) => self.term_tys.get(x).cloned(),
                _ => None,
            },
            Tm::Def(d) => Some(Typed { env: Rc::default(), ty: eval(g, &crate::core::Env::new(), &g.defs[d.0 as usize].ty) }),
            Tm::ConApp(c, args) => {
                let id = g.cons[c.0 as usize].ty;
                let vars = (0..env.len()).map(Val::var).collect::<crate::core::Env>();
                let ty = Tm::TyConApp(id, args[..g.arity_ty(id)].to_vec());
                Some(Typed { env: Rc::new(env.to_vec()), ty: eval(g, &vars, &ty) })
            }
            Tm::App(f, a, ..) => {
                let f = self.type_of(env, f)?;
                let Val::Pi(_, _, _, _, c, _) = force(&self.e.g, f.ty) else { return None };
                let (env, vars) = both(&f.env);
                Some(Typed { env, ty: crate::core::apply_closure(&self.e.g, &c, eval(&self.e.g, &vars, a)) })
            }
            Tm::Field(x, c, i, p) => {
                let of = self.type_of(env, x)?;
                let g = &self.e.g;
                let Val::TyCon(id, args) = force(g, of.ty) else { return None };
                if id != g.cons[c.0 as usize].ty {
                    return None;
                }
                let mut vals: Vec<Val> = args.iter().cloned().collect();
                let (env, vars) = if *i == 0 { (of.env, crate::core::Env::new()) } else { both(&of.env) };
                vals.extend((0..*i).map(|j| eval(g, &vars, &Tm::Field(x.clone(), *c, j, *p))));
                Some(Typed { env, ty: eval(g, &crate::core::Env::from(vals), &g.cons[c.0 as usize].fields[*i].3) })
            }
            _ => None,
        }
    }

    /// A `match` arm's body, translated where it is reached: after the
    /// arms before it (`arms`), which fail, at its own condition, if any.
    /// An arm after one with no condition is never reached.
    fn arm(&mut self, env: &[Ent], arms: &[(Option<String>, String, Sort)], cond: Option<&str>, body: &Tm) -> Tx<(String, Sort)> {
        let n = self.path.len();
        for (c, _, _) in arms {
            match c {
                Some(c) => self.path.push(format!("(not {c})")),
                None => self.path.push("false".into()),
            }
        }
        self.path.extend(cond.map(str::to_string));
        let r = self.term(env, body);
        self.path.truncate(n);
        r
    }

    // ── reflected definitions and postconditions ────────────────────────────

    /// The next instance to define: those the query refers to, then those
    /// that what it refers to grown does where the obligation has values of
    /// its sort (`grow`).
    fn next_instance(&mut self) -> Option<Inst> {
        while self.inst_queue.is_empty() && self.define_grown() {}
        self.inst_queue.pop()
    }

    /// Define one of the things referred to grown, whose sort is one of the
    /// obligation's terms' and not of what it was reached from, if any. Each
    /// way has a sort once, and the sorts are the obligation's, so this ends.
    fn define_grown(&mut self) -> bool {
        let wanted = |uses: &HashSet<Sort>, s: &Sort, way: &Way| uses.contains(s) && !way.iter().any(|(_, w)| w == s);
        let next = |uses: &HashSet<Sort>, m: &BTreeMap<String, GrownType>| m.iter().find(|(_, g)| wanted(uses, &g.sort, &g.way)).map(|(n, g)| (n.clone(), g.clone()));
        let saved = std::mem::replace(&mut self.in_def, true);
        let found = if let Some((name, g)) = next(&self.uses, &self.grown.doms) {
            self.grown.doms.remove(&name);
            if !self.doms.contains_key(&name) {
                let node = self.skeleton_node(&name, &g.ty, &g.sort);
                self.dom_way = g.way;
                match &g.sort {
                    Sort::Data(id, sargs) => self.define_dom(&g.ty, DomOf::Data(*id, sargs), &g.sort, &name, node),
                    Sort::Seq(es) => self.define_dom(&g.ty, DomOf::Array(es), &g.sort, &name, node),
                    Sort::Bag(es) => self.define_dom(&g.ty, DomOf::Bag(es), &g.sort, &name, node),
                    _ => {}
                }
                self.dom_way.clear();
            }
            true
        } else if let Some((name, g)) = next(&self.uses, &self.grown.restricts) {
            self.grown.restricts.remove(&name);
            if let (Sort::Data(id, sargs), false) = (&g.sort, self.axioms.contains_key(&name)) {
                let node = self.skeleton_node(&name, &g.ty, &g.sort);
                self.restrict_way = g.way;
                // Where it can't be, it stays a function Z3 knows nothing of.
                let _ = self.define_restrict(&g.ty, *id, sargs, &g.sort, &name, node);
                self.restrict_way.clear();
            }
            true
        } else if let Some((s, way)) = self.grown.sizes.iter().find(|(s, w)| wanted(&self.uses, s, w)).map(|(s, w)| (s.clone(), w.clone())) {
            self.grown.sizes.remove(&s);
            self.size_way = way;
            let _ = self.define_size(&s);
            self.size_way.clear();
            true
        } else {
            false
        };
        self.in_def = saved;
        found
    }

    /// Whether `inst` is one of a function that calls itself at types made
    /// from its own, reached from another of it, grown, and its types
    /// aren't those of the obligation's terms: it is then not defined, and
    /// Z3 knows only that equal arguments give equal results.
    fn grown_call(&self, inst: &Inst) -> bool {
        if inst.tys.is_empty() || !self.callers.contains_key(inst) {
            return false;
        }
        let node = |i: &Inst| Node::new(format!("function {}", i.def.0), i.tys.iter().map(|s| self.sort_node(s)).collect());
        let own = node(inst);
        let mut seen = HashSet::new();
        let mut up = self.callers.get(inst);
        let mut grown = false;
        while let Some(c) = up.filter(|c| seen.insert(*c)) {
            grown |= c.def == inst.def && own.grown_from(&node(c));
            up = self.callers.get(c);
        }
        grown && self.growth.remakes_types(inst.def) && !inst.tys.iter().all(|t| self.uses.iter().any(|u| grow::within(t, u)))
    }

    /// The definitions: all reflected; all uninterpreted; and the parts to
    /// reflect some only (`focus`).
    fn define_instances(&mut self) -> (Vec<String>, Vec<String>, Focus) {
        while let Some(inst) = self.next_instance() {
            let before = self.inst_queue.len();
            let r = if self.grown_call(&inst) {
                self.cut.insert(inst.def);
                out("a function called at ever larger types")
            } else {
                self.define_shared(&inst)
            };
            for i in &self.inst_queue[before..] {
                self.callers.entry(i.clone()).or_insert_with(|| inst.clone());
            }
            // A `Nat` result is non-negative, for every argument.
            let mut ty = self.e.g.defs[inst.def.0 as usize].ty.clone();
            while let Tm::Pi(_, _, _, _, b, _) = ty {
                ty = (*b).clone();
            }
            // Z3 applies the definition to values no program can build
            // (`Option Nat` is `Option Int` to it; invariants and
            // preconditions aren't in sorts), where a `Nat` body can be
            // negative. So "the result is >= 0 for every argument" is stated
            // only when it holds for every solver value (`nonneg_fn`).
            if self.is_nat_tm(&ty) && self.nonneg_fn(inst.def, &mut Vec::new()) {
                if let Ok((_, params, _)) = self.inst_sig(&inst) {
                    let name = self.inst_name(&inst);
                    let sorts: Vec<String> = params.iter().map(|(_, s)| s.render(self.e)).collect();
                    self.nat_axiom(&name, &sorts, r.is_ok());
                }
            }
            self.insts.insert(inst, r.ok());
        }
        // A `reached_fn` whose definition couldn't be translated gives nothing.
        let fns: Vec<Inst> = self.insts.keys().filter(|i| self.forall_pre(i.def)).cloned().collect();
        for inst in fns {
            let name = self.reached_fn(&inst);
            if self.reached_defs.contains_key(&name) {
                continue;
            }
            if let Ok((_, params, _)) = self.inst_sig(&inst) {
                let binds: Vec<String> = params.iter().map(|(n, s)| format!("({n} {})", s.render(self.e))).collect();
                self.reached_defs.insert(name.clone(), (format!("(define-fun {name} ({}) Bool true)", binds.join(" ")), Vec::new()));
            }
        }
        // What is left grown is declared: a function Z3 knows nothing of.
        for (name, g) in std::mem::take(&mut self.grown.doms) {
            let decl = format!("(declare-fun {name} ({}{}) Bool)", g.sort.render(self.e), g.ty.sorts(self.e));
            self.doms.entry(name).or_insert(Member { decl, axioms: Vec::new(), is: None });
        }
        for s in std::mem::take(&mut self.grown.sizes).into_keys() {
            if !self.size_defs.contains_key(&self.size_name(0, &s)) {
                self.size_unin(&s, 0);
                self.size_unin(&s, 1);
            }
        }
        let mut decls = Vec::new();
        let mut opaque = Vec::new();
        let mut group = Vec::new();
        let all: Vec<(Inst, Option<Defn>)> = self.insts.iter().map(|(a, b)| (a.clone(), b.clone())).collect();
        // Instances at types of one sort (`String` and `Bytes` are both
        // `(Seq Int)`, §7.3) have one SMT name: each name is defined, or
        // else declared, once.
        let defined: HashSet<String> = all.iter().filter_map(|(_, d)| d.as_ref().map(|(n, _, _)| n.clone())).collect();
        let mut seen = HashSet::new();
        for (inst, def) in &all {
            let name = match def {
                Some((n, _, _)) => n.clone(),
                None => self.inst_name(inst),
            };
            if (def.is_none() && defined.contains(&name)) || !seen.insert(name) {
                continue;
            }
            match def {
                Some((name, head, body)) => {
                    let d = self.uninterp_decl(inst);
                    if let Some(d) = &d {
                        opaque.push(d.clone());
                    }
                    group.push((name.clone(), head.clone(), body.clone(), d));
                }
                None => {
                    // Not translatable: uninterpreted.
                    if let Some(d) = self.uninterp_decl(inst) {
                        decls.push(d);
                    }
                }
            }
        }
        // Size functions (`size_fun`), with the definitions.
        for (name, (head, body, decl)) in &self.size_defs {
            opaque.push(decl.clone());
            group.push((name.clone(), head.clone(), body.clone(), Some(decl.clone())));
        }
        let reflected = !group.is_empty();
        let mut copies = String::new();
        if reflected {
            let parts: Vec<(&str, &str, &str)> = group.iter().map(|g| (g.0.as_str(), g.1.as_str(), g.2.as_str())).collect();
            let (c, bodies) = definitions(&parts, self.defs.map(|d| &d.1), &self.lam_sorts);
            copies = c;
            for (g, (h, b)) in group.iter_mut().zip(bodies) {
                g.1 = h;
                g.2 = b;
            }
            let heads: Vec<&str> = group.iter().map(|g| g.1.as_str()).collect();
            let bodies: Vec<&str> = group.iter().map(|g| g.2.as_str()).collect();
            decls.push(format!("{copies}(define-funs-rec ({}) ({}))", heads.join(" "), bodies.join(" ")));
        }
        // The uninterpreted variant shares the rest (`decls` minus the group).
        let mut only = decls.clone();
        if reflected {
            only.pop();
        }
        let focus = Focus { others: only.clone(), copies, group };
        if reflected {
            only.extend(opaque);
        }
        (decls, only, focus)
    }

    fn inst_name(&self, inst: &Inst) -> String {
        if let Some(n) = self.defs.and_then(|d| d.2.borrow().names.get(inst).cloned()) {
            return n;
        }
        let n = self.inst_name_of(inst);
        if let Some(d) = self.defs {
            d.2.borrow_mut().names.insert(inst.clone(), n.clone());
        }
        n
    }

    fn inst_name_of(&self, inst: &Inst) -> String {
        let info = &self.e.g.defs[inst.def.0 as usize];
        let mut q = format!("{}.{}", info.module, info.name);
        if !inst.tys.is_empty() {
            q += &format!("<{}>", inst.tys.iter().map(|s| s.render(self.e)).collect::<Vec<_>>().join(","));
        }
        if !inst.funs.is_empty() {
            q += &format!("[{}]", inst.funs.join(","));
        }
        if !inst.descs.is_empty() {
            q += &format!("{{{}}}", inst.descs.join(","));
        }
        for (k, t) in &inst.tables {
            let info = &self.e.g.defs[t.0 as usize];
            q += &format!("@{k}={}.{}", info.module, info.name);
        }
        sym(&q)
    }

    /// If `arg` (under `env`) is a known function value, its key.
    /// A dictionary built by an instance from types of the obligation and
    /// known dictionaries (`Functor (Pair k)` with `k` a type parameter,
    /// M25): known, its arguments kept by its key.
    /// `read`: the dictionary a class's function is called with, only
    /// read: the call is its instance's function's, given the dictionary's
    /// arguments (§14), and the descriptors only a dictionary built keeps
    /// aren't needed (§9.11) where they aren't known. Where they are, its
    /// key is the one the dictionary built has.
    fn known_dict(&mut self, env: &[Ent], arg: &Tm) -> Tx<Option<String>> {
        self.known_dict_as(env, arg, false)
    }

    fn known_dict_as(&mut self, env: &[Ent], arg: &Tm, read: bool) -> Tx<Option<String>> {
        let arg = self.zonk(env.len(), arg);
        let (h, dargs) = arg.spine_cloned();
        let Tm::Def(dd) = h else { return Ok(None) };
        if !self.e.dict_defs.contains(dd) {
            return Ok(None);
        }
        let mut dty = self.e.g.defs[dd.0 as usize].ty.clone();
        let mut ents = Vec::new();
        let mut parts = Vec::new();
        let mut values: Vec<(String, Sort)> = Vec::new();
        for a in &dargs {
            let Tm::Pi(_, _, _, dom, cod, _) = dty else { return Ok(None) };
            if self.is_kind(&dom) {
                let Some(mut e) = self.ty_fun(env, a) else { return Ok(None) };
                let described = self.e.g.well_known.desc_params.get(dd).is_some_and(|ps| ps.contains(&ents.len()));
                parts.push(match &mut e {
                    Ent::TyFun(t, ps, ds) => {
                        let mut part = self.tyfun_text(*t, ps);
                        if !described || (read && ds.iter().any(|d| d.is_none())) {
                            ds.iter_mut().for_each(|d| *d = None);
                        } else if ds.iter().any(|d| d.is_none()) {
                            return Ok(None);
                        } else {
                            part += &format!("{ds:?}");
                        }
                        part
                    }
                    Ent::TyVar(n) => n.clone(),
                    _ => return Ok(None),
                });
                ents.push(e);
            } else if self.is_type(&dom) {
                let s = self.sort_of(env, a)?;
                // A type whose descriptor the dictionary keeps (§9.11):
                // the dictionary is one of each.
                let described = self.e.g.well_known.desc_params.get(dd).is_some_and(|ps| ps.contains(&ents.len()));
                let desc = if let Some(key) = described.then(|| self.desc_key(env, a)).flatten() {
                    parts.push(format!("{}{{{key}}}", s.render(self.e)));
                    Some(key)
                } else if described && !read {
                    return Ok(None);
                } else {
                    parts.push(s.render(self.e));
                    None
                };
                ents.push(Ent::Ty(s, desc, Bound::Widest));
            } else if self.is_dict_ty(&dom) {
                // A dictionary in scope (an instance's context in its own
                // functions, `Seq s` of `Seq (Wrap s)`): the value it is,
                // so the instance's functions are read from the instance,
                // not from a dictionary built of them.
                // Its key has a slot for it (`slots`).
                if let Tm::Var(i) = self.zonk(env.len(), a) {
                    if let Ok(Ent::Term(t, s @ Sort::Data(..))) = self.resolve(env, i) {
                        parts.push(SLOT.to_string());
                        ents.push(Ent::Term(SLOT.to_string(), s.clone()));
                        values.push((t, s));
                        dty = (*cod).clone();
                        continue;
                    }
                }
                let k = match self.known_fun(env, a) {
                    Some(k) => k,
                    None => match self.known_dict(env, a)? {
                        Some(k) => k,
                        None => return Ok(None),
                    },
                };
                // One built from dictionaries in scope: its key over slots,
                // whose values are this one's too.
                let k = match self.slots.get(&k).cloned() {
                    Some((over, vs)) => {
                        values.extend(vs);
                        over
                    }
                    None => k,
                };
                parts.push(k.clone());
                ents.push(Ent::Known(k));
            } else {
                return Ok(None);
            }
            dty = (*cod).clone();
        }
        let info = &self.e.g.defs[dd.0 as usize];
        let key = format!("dict#{}.{}[{}]", info.module, info.name, parts.join(";"));
        self.known.insert(key.clone(), arg);
        self.dict_args.insert(key.clone(), ents);
        Ok(Some(self.fill_slots(&key, &values)))
    }

    /// How many slots the key of a known dictionary has (`SLOT`), its
    /// arguments' too: their sorts, in order.
    fn slot_sorts(&self, key: &str) -> Vec<Sort> {
        let mut out = Vec::new();
        for e in self.dict_args.get(key).into_iter().flatten() {
            match e {
                Ent::Term(t, s) if t == SLOT => out.push(s.clone()),
                Ent::Known(k) => out.extend(self.slot_sorts(k)),
                _ => {}
            }
        }
        out
    }

    /// The known dictionary `key`, a key over slots, with `values` in its
    /// slots, in order: its key (`key` itself without slots).
    fn fill_slots(&mut self, key: &str, values: &[(String, Sort)]) -> String {
        if values.is_empty() {
            return key.to_string();
        }
        let filled = format!("{key}@({})", values.iter().map(|v| v.0.as_str()).collect::<Vec<_>>().join(";"));
        if self.slots.contains_key(&filled) {
            return filled;
        }
        let Some(tm) = self.known.get(key).cloned() else { return key.to_string() };
        let mut rest = values;
        let mut ents = Vec::new();
        for e in self.dict_args.get(key).cloned().unwrap_or_default() {
            ents.push(match e {
                Ent::Term(t, _) if t == SLOT => {
                    let (v, rest2) = rest.split_first().expect("a value for each slot");
                    rest = rest2;
                    Ent::Term(v.0.clone(), v.1.clone())
                }
                Ent::Known(k) => {
                    let (vs, rest2) = rest.split_at(self.slot_sorts(&k).len());
                    rest = rest2;
                    Ent::Known(self.fill_slots(&k, vs))
                }
                e => e,
            });
        }
        self.known.insert(filled.clone(), tm);
        self.dict_args.insert(filled.clone(), ents);
        self.slots.insert(filled.clone(), (key.to_string(), values.to_vec()));
        filled
    }

    /// If `arg` (under `env`) is a value known at compile time (a closed
    /// term, or a local that is one), its key.
    fn known_value(&mut self, env: &[Ent], arg: &Tm) -> Option<String> {
        let key = self.known_fun(env, arg)?;
        self.known_values.insert(key.clone());
        Some(key)
    }

    /// The table (an array of literals, given by its length and elements,
    /// `Indexed`) that `arg` (under `env`) is, where it is an argument of
    /// `d`, a function whose body the prover sees: the call picks `d`'s
    /// instance at it (`Inst::tables`), as a known function does. Passed as
    /// a value, the table would be a sequence of its length in the query,
    /// which Z3 builds a model of element by element; the instance's body
    /// uses it only as written, by its length and elements where that is
    /// all it does. The instance is the function's definition with the
    /// table put in, so it gives the call's value.
    fn table_arg(&mut self, env: &[Ent], d: DefId, arg: &Tm) -> Tx<Option<DefId>> {
        if exact(self.e, d).is_some() || !self.reflected(d) || self.e.class_methods.contains(&d) || self.e.dict_defs.contains(&d) {
            return Ok(None);
        }
        let t = match self.zonk(env.len(), arg) {
            Tm::Def(t) => t,
            Tm::Var(i) => match self.resolve(env, i)? {
                Ent::Known(k) if self.known_values.contains(&k) => match self.known.get(&k) {
                    Some(Tm::Def(t)) => *t,
                    _ => return Ok(None),
                },
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let ty = self.e.g.defs[t.0 as usize].ty.clone();
        let Ok(rs) = self.sort_of(&[], &ty) else { return Ok(None) };
        let Some((name, _)) = self.array_table(t, &rs)? else { return Ok(None) };
        let indexed = TABLES.with(|tb| {
            let tb = tb.borrow();
            tb.0 == self.e.uid && tb.1.get(&name).is_some_and(|x| x.2.is_some())
        });
        Ok(indexed.then_some(t))
    }

    /// The key of table `t` as a known value (`table_arg`): its name, as
    /// `known_fun` gives a definition's.
    fn table_key(&mut self, t: DefId) -> String {
        let info = &self.e.g.defs[t.0 as usize];
        let key = format!("{}.{}", info.module, info.name);
        self.known.insert(key.clone(), Tm::Def(t));
        self.known_values.insert(key.clone());
        key
    }

    /// Do the types in `d`'s signature have sorts only where its value
    /// arguments they are computed from are known (`r~Array (pick b)`)? Then
    /// those arguments pick its instance (§7.3).
    fn sorts_need_values(&mut self, d: DefId) -> bool {
        if let Some(r) = self.need_values.get(&d) {
            return *r;
        }
        let saved = (self.sorts.clone(), self.datatypes.clone());
        let mut env: Vec<Ent> = Vec::new();
        // Each value parameter's level.
        let mut values: Vec<usize> = Vec::new();
        let mut t = self.e.g.defs[d.0 as usize].ty.clone();
        let mut r = false;
        // Whether a type that has no sort mentions a value parameter.
        let on_value = |t: &Tm, n: usize, values: &[usize]| values.iter().any(|l| occurs(t, n - 1 - l));
        loop {
            let (a, b) = match &t {
                Tm::Pi(_, _, _, a, b, _) => ((**a).clone(), Some((**b).clone())),
                _ => (t.clone(), None),
            };
            let n = env.len();
            let a = self.zonk(n, &a);
            if b.is_some() && self.is_kind(&a) {
                env.push(Ent::TyVar(format!("T{n}")));
            } else if b.is_some() && self.is_type(&a) {
                env.push(Ent::Ty(Sort::Unin(format!("T{n}"), Vec::new()), None, Bound::Widest));
            } else if b.is_some() && (self.is_dict_ty(&a) || matches!(self.zonk(n, &a), Tm::Pi(..))) {
                env.push(Ent::Opaque("function".into()));
            } else {
                match self.sort_of(&env, &a) {
                    Ok(s) => env.push(Ent::Term(String::new(), s)),
                    Err(_) if n > 0 && on_value(&a, n, &values) => {
                        r = true;
                        break;
                    }
                    Err(_) => env.push(Ent::Opaque("parameter".into())),
                }
                values.push(n);
            }
            match b {
                Some(b) => t = b,
                None => break,
            }
        }
        (self.sorts, self.datatypes) = saved;
        self.need_values.insert(d, r);
        r
    }

    /// `t` as text naming what it mentions by module and name, never by
    /// number (`KnownCache::text`). Every name this encoding derives from a
    /// term or type is made of such text, so adding an unrelated
    /// declaration, which renumbers definitions, renames nothing in a
    /// query: Z3's search depends on names. `None` if `t` holds an unknown.
    fn tm_text(&self, t: &Tm) -> Option<String> {
        self.e.g.known_disk.borrow_mut().text(&self.e.g, t)
    }

    /// The key of type constructor `t` applied to arguments of sorts `ps`
    /// (`Ent::TyFun`), its last argument missing.
    fn tyfun_text(&self, t: TyId, ps: &[Sort]) -> String {
        let head = self.tm_text(&Tm::TyCon(t)).unwrap_or_default();
        format!("{head}[{}]", ps.iter().map(|p| p.render(self.e)).collect::<Vec<_>>().join(","))
    }

    fn known_fun(&mut self, env: &[Ent], arg: &Tm) -> Option<String> {
        let arg = self.zonk(env.len(), arg);
        if let Some(k) = self.made_known(env, &arg) {
            return Some(k);
        }
        if let Tm::Var(i) = &arg {
            return match self.resolve(env, *i).ok()? {
                Ent::Known(k) => Some(k),
                _ => None,
            };
        }
        if !closed(&arg, 0) {
            return None;
        }
        let arg = self.plain_fun(&arg, 0);
        // One normal form, so the same function written in two places (say, a
        // lambda in a body and in a lemma, one with its pattern `let`s still
        // there) is one key.
        let arg = if matches!(arg, Tm::Def(_)) { arg } else { quote(&self.e.g, 0, &eval(&self.e.g, &crate::core::Env::new(), &arg)) };
        // And one way of writing what it means: `==` in a specification
        // carries the type it compares at, in a body it doesn't, and they
        // mean the same where that type holds no functions (`eq_at`).
        let arg = self.plain_eqs(&arg);
        // And each class's type at a known instance as the type it is.
        let arg = self.class_types_at(&arg, 0);
        let h = arg.head();
        let key = match h {
            Tm::Def(d) if matches!(arg, Tm::Def(_)) => {
                let info = &self.e.g.defs[d.0 as usize];
                format!("{}.{}", info.module, info.name)
            }
            _ => {
                // Binder names don't matter: `\x -> …` written twice is one
                // function. Definitions are named by module and name, so an
                // unrelated declaration doesn't rename the function.
                let text = self.tm_text(&arg)?;
                let key = fun_name(self.e.uid, text);
                if std::env::var_os("CHECKERS_KNOWN_DUMP").is_some() {
                    eprintln!("KNOWN {key} {arg:?}");
                }
                key
            }
        };
        self.known.insert(key.clone(), arg);
        Some(key)
    }

    /// `t`, under `depth` binders, with each class's type at a known
    /// instance written as the type the instance gives (`class_type_at`):
    /// `Seq.Elem (Array U8)` is `U8`, so a dictionary built at one (a
    /// lemma's, at its type parameter) is the dictionary built at the other
    /// (the goal's), one function to the prover.
    fn class_types_at(&self, t: &Tm, depth: usize) -> Tm {
        let g = &self.e.g;
        if let (Tm::Def(d), args) = t.spine() {
            if g.assoc_def(*d).is_some_and(|(_, _, n)| args.len() == n + 1) {
                let vars = (0..depth).map(Val::var).collect::<crate::core::Env>();
                if let Some(v) = crate::core::class_type_at(g, &eval(g, &vars, t)) {
                    return self.class_types_at(&quote(g, depth, &v), depth);
                }
            }
        }
        t.map_sub(|x, k| self.class_types_at(x, depth + k))
    }

    /// `t` with each `==` and `!=` that carries the type it compares at
    /// written without it where that type is closed and holds no
    /// functions: there the prover reads both the same (`prim`, `eq_at`),
    /// so a lambda in a body and the same lambda in a specification are one
    /// function (§7.3).
    fn plain_eqs(&mut self, t: &Tm) -> Tm {
        if let Tm::PrimApp(p @ (Prim::Eq | Prim::Ne), args, _) = t {
            if args.len() == 3 && closed(&args[2], 0) {
                let saved = (self.sorts.clone(), self.datatypes.clone());
                let plain = self.sort_of(&[], &args[2]).is_ok_and(|s| !self.holds_fun(&s));
                (self.sorts, self.datatypes) = saved;
                if plain {
                    return Tm::PrimApp(p.clone(), vec![self.plain_eqs(&args[0]), self.plain_eqs(&args[1])], crate::core::Pos::NONE);
                }
            }
        }
        t.map_sub(|x, _| self.plain_eqs(x))
    }

    /// `arg`, a clause's dictionary read from a known one (`d.$clause ()`,
    /// `made_clause`): the dictionary the instance makes for it, known too
    /// (`known_dict_field`). It is over the same arguments as `d`, where
    /// `d` is an instance's function applied to them (`dict_args`).
    fn made_known(&mut self, env: &[Ent], arg: &Tm) -> Option<String> {
        let Tm::App(g, u, ..) = arg else { return None };
        if !matches!(&**u, Tm::ConApp(c, v) if v.is_empty() && Some(*c) == self.e.g.well_known.unit_con) {
            return None;
        }
        let Tm::Field(x, c, i, _) = &**g else { return None };
        if !self.made_clause(*c, *i) {
            return None;
        }
        let made = |d: &Tm| match crate::native::ir::known_dict_field(&self.e.g, d, *c, *i)? {
            Tm::Lam(_, _, _, body) => Some(crate::core::rename_free(&body, 0, &|x| x - 1)),
            _ => None,
        };
        // The dictionary: one in scope, or an instance's written where it
        // is read (a class's lemma at a known type, its clause's dictionary
        // read from it, #1272).
        let k = match **x {
            Tm::Var(v) => match self.resolve(env, v) {
                Ok(Ent::Known(k)) => k,
                _ => return None,
            },
            _ if closed(x, 0) => {
                let d = made(x)?;
                return if closed(&d, 0) { self.known_fun(&[], &d) } else { None };
            }
            _ => self.known_dict(env, x).ok().flatten()?,
        };
        let tm = self.known.get(&k)?.clone();
        if closed(&tm, 0) {
            let d = made(&tm)?;
            return if closed(&d, 0) { self.known_fun(&[], &d) } else { None };
        }
        // Over `d`'s arguments: the made dictionary must be an instance's
        // function applied to them, in their order.
        let (f, m) = dict_over_vars(&tm)?;
        let d = made(&f)?;
        let (dh, dargs) = d.spine();
        if !matches!(dh, Tm::Def(_)) || dargs.len() != m || dargs.iter().enumerate().any(|(j, a)| !matches!(***a, Tm::Var(x) if x == m - 1 - j)) {
            return None;
        }
        // Over `d`'s slots, if it has any, filled as `d`'s are.
        let (over, values) = self.slots.get(&k).cloned().unwrap_or_else(|| (k.clone(), Vec::new()));
        let ents = self.dict_args.get(&over)?.clone();
        let key = format!("{over}#{}", i);
        self.known.insert(key.clone(), d);
        self.dict_args.insert(key.clone(), ents);
        Some(self.fill_slots(&key, &values))
    }

    /// Apply a function term over `scope` (empty for a closed one) to
    /// arguments under `env`.
    fn apply_known(&mut self, env: &[Ent], scope: &[Ent], f: &Tm, args: &[(Tm, Mult)]) -> Tx<(String, Sort)> {
        let (inner, body) = self.applied_known(env, scope, f, args)?;
        self.term(&inner, &body)
    }

    /// `apply_known` of a function a local is known to be (`Ent::Known`).
    fn apply_given(&mut self, env: &[Ent], f: &Tm, args: &[(Tm, Mult)]) -> Tx<(String, Sort)> {
        let (inner, body) = self.applied_known(env, &[], f, args)?;
        let given = std::mem::replace(&mut self.in_given, true);
        let r = self.term(&inner, &body);
        self.in_given = given;
        r
    }

    /// The body of `f` at `args`, and its environment.
    fn applied_known(&mut self, env: &[Ent], scope: &[Ent], f: &Tm, args: &[(Tm, Mult)]) -> Tx<(Vec<Ent>, Tm)> {
        match f {
            Tm::Lam(..) => {
                // The body sees its scope and its parameters.
                let mut inner = scope.to_vec();
                let base = inner.len();
                let mut body = f;
                let mut taken = 0;
                for (a, m) in args {
                    if *m == Mult::Zero {
                        // A type argument (M25).
                        let e = match self.ty_fun(env, a) {
                            Some(e) => e,
                            None => Ent::Ty(self.sort_of(env, a)?, self.desc_key(env, a), Bound::Widest),
                        };
                        inner.push(e);
                    } else if let Tm::Var(i) = a {
                        // A known function stays known.
                        let e = self.resolve(env, *i)?;
                        inner.push(e);
                    } else {
                        let (at, s) = self.term(env, a)?;
                        inner.push(Ent::Term(at, s));
                    }
                    if let Tm::Lam(_, _, _, b) = body {
                        if base + taken == inner.len() - 1 {
                            body = b;
                            taken += 1;
                        }
                    }
                }
                if matches!(body, Tm::Lam(..)) {
                    return out("a partially applied lambda");
                }
                // A lambda returning a function (a dictionary's polymorphic
                // field, M25): apply what it returns to the other arguments.
                let n = args.len();
                let mut body = crate::core::shift(body, n - taken, 0);
                for (j, (_, m)) in args.iter().enumerate().skip(taken) {
                    let i = if *m == Mult::Zero { crate::core::Icit::Impl } else { crate::core::Icit::Expl };
                    body = Tm::App(Rc::new(body), Rc::new(Tm::Var(n - 1 - j)), i, *m, crate::core::Pos::NONE);
                }
                Ok((inner, body))
            }
            _ => {
                // Re-express the arguments as variables of a fresh environment.
                let mut inner = Vec::new();
                let mut tms = Vec::new();
                let n = args.len();
                for (k, (a, m)) in args.iter().enumerate() {
                    let ent = match self.known_fun(env, a) {
                        Some(key) => Ent::Known(key),
                        None => match self.term(env, a) {
                            Ok((t, s)) => Ent::Term(t, s),
                            Err(e) => match self.sort_of(env, a) {
                                Ok(s) => Ent::Ty(s, self.desc_key(env, a), Bound::Widest),
                                Err(_) => return Err(e),
                            },
                        },
                    };
                    inner.push(ent);
                    tms.push((Tm::Var(n - 1 - k), *m));
                }
                let mut app = f.clone();
                for (t, m) in tms {
                    app = Tm::App(Rc::new(app), Rc::new(t), crate::core::Icit::Expl, m, crate::core::Pos::NONE);
                }
                Ok((inner, app))
            }
        }
    }

    fn inst_sig(&mut self, inst: &Inst) -> Tx<InstSig> {
        let ty = self.e.g.defs[inst.def.0 as usize].ty.clone();
        let mut env = Vec::new();
        let mut params = Vec::new();
        let mut t = ty;
        let mut tk = 0;
        let mut fk = 0;
        let mut dk = 0;
        let mut k = 0;
        let mut described_at = Vec::new();
        while let Tm::Pi(_, _, _, a, b, _) = t.clone() {
            // `Eq`'s dictionary: not passed (`def_app`).
            if self.is_eq_dict_ty(&a) {
                env.push(Ent::Opaque("Eq".into()));
                t = (*b).clone();
                k += 1;
                continue;
            }
            if self.is_kind(&a) {
                let e = match inst.tys.get(tk) {
                    Some(Sort::Unin(key, _)) => self.ty_funs.get(key).cloned(),
                    _ => None,
                };
                env.push(e.ok_or(Outside::Phrase("a type constructor"))?);
                if self.e.g.well_known.desc_params.get(&inst.def).is_some_and(|ps| ps.contains(&k)) {
                    dk += 1;
                }
                tk += 1;
            } else if self.is_type(&a) {
                // A type it is given the descriptor of: the instance's.
                let described = self.e.g.well_known.desc_params.get(&inst.def).is_some_and(|ps| ps.contains(&k));
                let sort = inst.tys.get(tk).cloned().unwrap_or(Sort::Int);
                let desc = if described {
                    described_at.push(k);
                    let d = inst.descs.get(dk).cloned().ok_or(Outside::Phrase(NO_DESC))?;
                    dk += 1;
                    Some(d)
                } else {
                    // Not given one, the descriptor its sort names, if it
                    // names one type: what the body's types show by, as
                    // where it is called at that type.
                    self.sort_type(&sort).and_then(|t| self.desc_key(&[], &t))
                };
                env.push(Ent::Ty(sort, desc, Bound::Widest));
                tk += 1;
            } else if self.is_dict_ty(&a) || matches!(self.zonk(env.len(), &a), Tm::Pi(..)) {
                let key = inst.funs.get(fk).cloned().ok_or(Outside::Phrase("a function parameter"))?;
                fk += 1;
                if key == "*" {
                    let s = self.sort_of(&env, &a)?;
                    let n = format!("p{k}");
                    params.push((n.clone(), s.clone()));
                    env.push(Ent::Term(n, s));
                } else {
                    // A known dictionary's slots: parameters.
                    let values: Vec<(String, Sort)> =
                        self.slot_sorts(&key).into_iter().enumerate().map(|(j, s)| (format!("p{k}s{j}"), s)).collect();
                    params.extend(values.iter().cloned());
                    let filled = self.fill_slots(&key, &values);
                    env.push(Ent::Known(filled));
                }
            } else if occurs(&b, 0) && self.sorts_need_values(inst.def) {
                // A value picking the instance (`def_app`).
                let key = inst.funs.get(fk).cloned().ok_or(Outside::Phrase(VALUE_TYPE))?;
                fk += 1;
                env.push(Ent::Known(key));
            } else if let Some(&(_, table)) = inst.tables.iter().find(|(p, _)| *p == k) {
                // A table picking the instance (`def_app`).
                let key = self.table_key(table);
                env.push(Ent::Known(key));
            } else {
                let s = self.sort_of(&env, &a)?;
                let n = format!("p{k}");
                params.push((n.clone(), s.clone()));
                env.push(Ent::Term(n, s));
            }
            t = (*b).clone();
            k += 1;
        }
        let r = self.sort_of(&env, &t)?;
        self.bind_types(&mut env, &self.e.g.defs[inst.def.0 as usize].ty.clone(), Some(&described_at));
        Ok((env, params, r))
    }

    /// The type a sort is the sort of, where it is of one type only: a
    /// datatype's of types that are, a tuple's. Not `Int` (`Nat`, `U8`) nor
    /// a sequence's (`Bytes`, `Array a`).
    fn sort_type(&self, s: &Sort) -> Option<Tm> {
        match s {
            Sort::Data(id, args) => {
                let ti = &self.e.g.tys[id.0 as usize];
                if ti.params.len() != args.len() || !ti.params.iter().all(|(_, t)| crate::core::is_type_former(t)) {
                    return None;
                }
                if args.is_empty() {
                    return Some(Tm::TyCon(*id));
                }
                let ts = args.iter().map(|a| self.sort_type(a)).collect::<Option<Vec<_>>>()?;
                Some(Tm::TyConApp(*id, ts))
            }
            _ => None,
        }
    }

    /// An instance's declaration, uninterpreted. Its sorts are those of its
    /// definition, declared already.
    fn uninterp_decl(&mut self, inst: &Inst) -> Option<String> {
        if let Some(d) = self.defs.and_then(|d| d.2.borrow().uninterp.get(inst).cloned()) {
            return d;
        }
        let d = self.uninterp_decl_of(inst);
        if let Some(defs) = self.defs {
            defs.2.borrow_mut().uninterp.insert(inst.clone(), d.clone());
        }
        d
    }

    fn uninterp_decl_of(&mut self, inst: &Inst) -> Option<String> {
        let name = self.inst_name(inst);
        let (_, params, r) = self.inst_sig(inst).ok()?;
        Some(format!(
            "(declare-fun {name} ({}) {})",
            params.iter().map(|(_, s)| s.render(self.e)).collect::<Vec<_>>().join(" "),
            r.render(self.e)
        ))
    }

    fn define(&mut self, inst: &Inst) -> Tx<Defn> {
        // Its body's values are its own, as its parameters' names are.
        let saved = std::mem::take(&mut self.term_tys);
        let r = self.apart(|b| b.define_apart(inst));
        self.term_tys = saved;
        r
    }

    fn define_apart(&mut self, inst: &Inst) -> Tx<Defn> {
        let name = self.inst_name(inst);
        let (env, params, r) = self.inst_sig(inst)?;
        let mut body = self.e.g.defs[inst.def.0 as usize].body.clone().ok_or(Outside::Phrase("no body"))?;
        for _ in 0..env.len() {
            match body {
                Tm::Lam(_, _, _, b) => body = (*b).clone(),
                _ => return out("a body that is not a function"),
            }
        }
        // Its parameters' types, where a field is read only at its type.
        let mut ty = self.e.g.defs[inst.def.0 as usize].ty.clone();
        for k in 0..env.len() {
            let Tm::Pi(_, _, _, dom, cod, _) = ty else { break };
            if let Ent::Term(x, s) = &env[k] {
                if self.has_held(s) {
                    let vars = (0..k).map(Val::var).collect::<crate::core::Env>();
                    self.term_tys.insert(x.clone(), Typed { env: Rc::new(env[..k].to_vec()), ty: eval(&self.e.g, &vars, &dom) });
                }
            }
            ty = (*cod).clone();
        }
        let saved = self.in_def;
        self.in_def = true;
        let saved_posts = std::mem::replace(&mut self.body_posts, self.bodies.then(|| (Vec::new(), HashSet::new())));
        let saved_path = std::mem::take(&mut self.path);
        let r_body = self.term(&env, &body);
        let guard = self.domain(inst, &env);
        let mut posts = std::mem::replace(&mut self.body_posts, saved_posts).map(|p| p.0).unwrap_or_default();
        self.path = saved_path;
        // A definition with a `forall` precondition of its own: what its
        // body's calls give where a call of it is reached (`reached_fn`).
        if self.forall_pre(inst.def) {
            self.define_reached(inst, &params, &posts);
        }
        // A call whose postcondition holds where it is reached is reached in
        // the body where the definition's parameters are of their types and
        // its preconditions hold: the call was proved there. In a definition
        // with a `forall` precondition of its own, where a call of it is
        // reached instead (`define_reached`).
        let own = if posts.is_empty() { None } else { self.reached(inst.def, &env) };
        posts.retain(|p| own.is_some() || !self.forall_pre(p.def));
        self.in_def = saved;
        let (mut bt, bs) = r_body?;
        self.expect(&bs, &r)?;
        // A definition recursing by `decreasing` ends only where its
        // precondition holds and its parameters are of their types: Z3 gets
        // the equation there, and an unknown value elsewhere (M17).
        if let Some(guard) = guard? {
            let out_name = format!("|{}#outside|", name.trim_matches('|'));
            self.funs.insert(
                out_name.clone(),
                format!(
                    "(declare-fun {out_name} ({}) {})",
                    params.iter().map(|(_, s)| s.render(self.e)).collect::<Vec<_>>().join(" "),
                    r.render(self.e)
                ),
            );
            let args: Vec<&str> = params.iter().map(|(n, _)| n.as_str()).collect();
            let outside = if args.is_empty() { out_name } else { format!("({out_name} {})", args.join(" ")) };
            bt = format!("(ite {guard} {bt} {outside})");
        }
        let head = format!(
            "({name} ({}) {})",
            params.iter().map(|(n, s)| format!("({n} {})", s.render(self.e))).collect::<Vec<_>>().join(" "),
            r.render(self.e)
        );
        self.body_post_axioms(inst.def, &name, &params, posts, own.as_deref());
        Ok((name, head, bt))
    }

    /// Where a definition recursing by `decreasing` is known to end: its
    /// parameters are of their types, and its preconditions hold. None for other
    /// definitions (structural recursion ends on every value Z3 can build).
    fn domain(&mut self, inst: &Inst, env: &[Ent]) -> Tx<Option<String>> {
        if !self.measured(inst.def) {
            return Ok(None);
        }
        let spec = self.e.specs.get(&inst.def).cloned().unwrap_or_default();
        // Its recursion ends without the preconditions: only types matter.
        let everywhere = self.e.ends_everywhere.lock().unwrap_or_else(|e| e.into_inner()).contains(&inst.def);
        // Its parameters are of their types: its obligations to end were
        // proved of such values.
        // Preconditions, elaborated with the result in scope after the parameters.
        let mut penv = env.to_vec();
        penv.push(Ent::Opaque("the result".into()));
        let types = self.param_types(0, &self.e.g.defs[inst.def.0 as usize].ty.clone(), &vec![None; env.len()]);
        let Some(mut conds) = self.type_domain(&penv, &[], &types) else {
            return out("a definition recursing by `decreasing` over values the prover can't tell from others");
        };
        // A `forall` (#632) is proved at each call; termination doesn't rest on it.
        for pred in spec.preds.iter().filter(|p| !p.is_post && !everywhere && !has_forall(&p.tm)) {
            conds.push(self.prop(&penv, &pred.tm)?);
        }
        Ok(match conds.len() {
            0 => None,
            1 => conds.pop(),
            _ => Some(format!("(and {})", conds.join(" "))),
        })
    }

    /// Where the body of `def` (its parameters `env`) is reached: its
    /// parameters are of their types and its preconditions hold. `None` if
    /// one of them is a `forall`, which can't be a guard, or can't be
    /// translated.
    fn reached(&mut self, def: DefId, env: &[Ent]) -> Option<Vec<String>> {
        let spec = self.e.specs.get(&def).cloned().unwrap_or_default();
        let mut penv = env.to_vec();
        penv.push(Ent::Opaque("the result".into()));
        let types = self.param_types(0, &self.e.g.defs[def.0 as usize].ty.clone(), &vec![None; env.len()]);
        let mut out = self.arg_domains(&penv, &[], &types)?;
        // Calls in the preconditions are not the body's.
        let saved = self.body_posts.take();
        let mut ok = true;
        for pred in spec.preds.iter().filter(|p| !p.is_post) {
            match (!has_forall(&pred.tm)).then(|| self.prop(&penv, &pred.tm)) {
                Some(Ok(t)) => out.push(t),
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        self.body_posts = saved;
        ok.then_some(out)
    }

    /// Calls' postconditions are gathered here: in the query's goal and
    /// facts, or in the reflected body being translated (`body_posts`),
    /// outside a lambda, whose variables aren't the body's parameters.
    fn gathers_posts(&self) -> bool {
        !self.in_def || (self.lam_posts.is_some() && self.lam_depth == 1) || (self.body_posts.is_some() && self.lam_depth == 0)
    }

    /// The function of an instance of a definition with a `forall`
    /// precondition and a body the solver sees, over its parameters: what
    /// the calls in its body give, each where the body reaches it. The body
    /// is reached where a call of it is, and so are its calls, though the
    /// `forall` that proves them can't guard them (§9.9): a call of it that
    /// is reached gives this function at its arguments. Calls with a `forall`
    /// precondition of their own only: a quantified fact (`body_post_axioms`)
    /// gives the others wherever the body is unfolded. One function for each
    /// instance, its calls' given by theirs: no larger than the bodies.
    fn reached_fn(&self, inst: &Inst) -> String {
        format!("|{}#reached|", self.inst_name(inst).trim_matches('|'))
    }

    /// Define `reached_fn` for `inst`, from the postconditions of the calls
    /// in its body (`posts`, over its parameters `params`). Not those of a
    /// call of itself, or of a function calling it back: the functions
    /// refer to each other only down the call graph, so each is defined
    /// before those using it, without recursion.
    fn define_reached(&mut self, inst: &Inst, params: &[(String, Sort)], posts: &[PostUse]) {
        let name = self.reached_fn(inst);
        let mut parts = Vec::new();
        let mut uses = Vec::new();
        let saved = self.body_posts.take();
        for p in posts {
            if !self.forall_pre(p.def) || p.def == inst.def || self.reaches(p.def, inst.def) {
                continue;
            }
            let Some(pres) = self.post_guard(p) else { continue };
            let goals = self.post_goals(p);
            if let Some((f, _)) = &p.reached {
                uses.push(f.clone());
            }
            parts.extend(goals.into_iter().map(|g| implies(&pres, g)));
        }
        self.body_posts = saved;
        dedup(&mut parts);
        let body = match parts.len() {
            0 => "true".to_string(),
            1 => parts.pop().unwrap_or_default(),
            _ => format!("(and {})", parts.join(" ")),
        };
        let binds: Vec<String> = params.iter().map(|(n, s)| format!("({n} {})", s.render(self.e))).collect();
        self.reached_defs.insert(name.clone(), (format!("(define-fun {name} ({}) Bool {body})", binds.join(" ")), uses));
    }

    /// The `reached_fn`s' definitions, each after those it uses.
    fn reached_text(&self) -> String {
        fn visit(n: &str, defs: &BTreeMap<String, (String, Vec<String>)>, done: &mut HashSet<String>, out: &mut String) {
            if !done.insert(n.to_string()) {
                return;
            }
            let Some((d, uses)) = defs.get(n) else { return };
            for u in uses {
                visit(u, defs, done, out);
            }
            *out += d;
            *out += "\n";
        }
        let mut done = HashSet::new();
        let mut out = String::new();
        for n in self.reached_defs.keys() {
            visit(n, &self.reached_defs, &mut done, &mut out);
        }
        out
    }

    /// What a gathered call's postcondition says of its result, where its
    /// guard holds: the postconditions, a `Nat` result, what its type says,
    /// and what the calls in its body give (`reached_fn`).
    fn post_goals(&mut self, p: &PostUse) -> Vec<String> {
        let mut goals = Vec::new();
        if p.nat {
            if let Some(Ent::Term(r, _)) = p.env.last() {
                goals.push(format!("(>= {r} 0)"));
            }
        }
        goals.extend(self.posts_said(p));
        goals.extend(p.parts.iter().cloned());
        if let Some((_, at)) = &p.reached {
            goals.push(at.clone());
        }
        // The arguments of a call that is reached are of their types: its
        // equation holds there (`domain`), so Z3 needn't work it out from
        // what it knows of each part to unfold the call.
        if self.measured(p.def) {
            goals.extend(self.type_domain(&p.env, &p.caller, &p.types).into_iter().flatten());
        }
        goals
    }

    /// The postconditions of the call `p`.
    fn posts_said(&mut self, p: &PostUse) -> Vec<String> {
        let spec = self.e.specs.get(&p.def).cloned().unwrap_or_default();
        let mut goals = Vec::new();
        for pred in spec.preds.iter().filter(|x| x.is_post) {
            // At other types, one that mentions none of them says the same.
            if !p.free.is_empty() && !p.free.iter().any(|(m, _)| self.has_unknown(&pred.tm, *m)) {
                continue;
            }
            let call = has_forall(&pred.tm).then(|| p.env.len() - 1);
            let saved = std::mem::replace(&mut self.promise, call);
            let said = self.said(p, &pred.tm);
            self.promise = saved;
            if let Ok(t) = said {
                if t != "true" {
                    goals.push(t);
                }
            }
        }
        goals
    }

    /// Whether `d` recurses by `decreasing`, by a measure written or guessed
    /// (#641).
    fn measured(&self, d: DefId) -> bool {
        self.e.specs.get(&d).is_some_and(|s| s.measure.is_some()) || self.e.guessed.contains(&d)
    }

    /// `arg_domains` as a condition Z3 splits on: a function's by its
    /// predicate (`fun_pred`), without a quantifier.
    fn type_domain(&mut self, env: &[Ent], caller: &[Ent], types: &[Tm]) -> Option<Vec<String>> {
        let in_guard = std::mem::replace(&mut self.in_lambda_guard, true);
        let conds = self.arg_domains(env, caller, types);
        self.in_lambda_guard = in_guard;
        conds
    }

    /// Whether `t` mentions the unknown `m`, through solved ones.
    fn has_unknown(&self, t: &Tm, m: crate::core::MetaId) -> bool {
        if let Tm::Meta(x) = t {
            return *x == m || self.e.g.meta(*x).is_some_and(|v| self.has_unknown(&quote(&self.e.g, 1 << 20, &v), m));
        }
        t.any_sub(|x, _| self.has_unknown(x, m))
    }

    /// Condition `t` of the callee of `p`, over its parameters and result, as
    /// it is at the call.
    fn said(&mut self, p: &PostUse, t: &Tm) -> Tx<String> {
        fn in_lambda(t: &Tm, i: usize, under: bool) -> bool {
            match t {
                Tm::Var(j) => under && *j == i,
                Tm::Lam(_, _, _, b) => in_lambda(b, i + 1, true),
                _ => t.any_sub(|x, k| in_lambda(x, i + k, under)),
            }
        }
        fn at_var(t: &Tm, i: usize, ty: &Tm) -> Tm {
            match t {
                Tm::Var(j) if *j == i => ty.clone(),
                _ => t.map_sub(|x, k| at_var(x, i + k, ty)),
            }
        }
        fn at_unknown(t: &Tm, depth: usize, by: &dyn Fn(crate::core::MetaId, usize) -> Option<Tm>) -> Tm {
            if let Tm::Meta(m) = t.head() {
                if let Some(ty) = by(*m, depth) {
                    return ty;
                }
            }
            t.map_sub(|x, k| at_unknown(x, depth + k, by))
        }
        let n = p.env.len();
        let mut t = self.zonk(n, t);
        // The types put in are closed, so no variable of theirs is caught.
        for (k, ty) in &p.tys {
            let i = n - 1 - k;
            if in_lambda(&t, i, false) {
                t = at_var(&t, i, ty);
            }
        }
        if p.free.is_empty() {
            return self.prop(&p.env, &t);
        }
        let total = n + p.extra.len();
        let t = at_unknown(&t, 0, &|m, depth| {
            p.free.iter().find(|(x, _)| *x == m).map(|(_, ty)| match ty {
                FreeTy::Closed(ty) => ty.clone(),
                FreeTy::Extra(k) => Tm::Var(total - 1 - k + depth),
            })
        });
        let env: Vec<Ent> = p.extra.iter().chain(&p.env).cloned().collect();
        self.prop(&env, &t)
    }

    /// `p`, and its postconditions at each type put in for their free types
    /// (`Obligation::post_types`).
    fn at_types(&self, p: PostUse) -> Vec<PostUse> {
        let mut out: Vec<PostUse> = Vec::new();
        for (free, extra) in self.post_types.get(&p.def).into_iter().flatten() {
            out.push(PostUse { nat: false, parts: Vec::new(), reached: None, free: free.clone(), extra: extra.clone(), ..p.clone() });
        }
        out.insert(0, p);
        out
    }

    /// `d` has a `forall` precondition (#632): proved at each call, but no
    /// guard of its postcondition, which holds where the call is reached.
    fn forall_pre(&self, d: DefId) -> bool {
        self.e.specs.get(&d).is_some_and(|s| s.preds.iter().any(|p| !p.is_post && has_forall(&p.tm)))
    }

    /// The guard of a gathered postcondition: the callee's preconditions,
    /// and where the call is reached. `None` where a precondition can't be
    /// translated.
    fn post_guard(&mut self, p: &PostUse) -> Option<Vec<String>> {
        let spec = self.e.specs.get(&p.def).cloned().unwrap_or_default();
        let mut pres = Vec::new();
        for pred in spec.preds.iter().filter(|x| !x.is_post && !has_forall(&x.tm)) {
            pres.push(self.said(p, &pred.tm).ok()?);
        }
        pres.extend(p.path.iter().cloned());
        dedup(&mut pres);
        Some(pres)
    }

    /// The postcondition of the call `app` is gathered already, where it is
    /// reached (`path`) or everywhere.
    fn post_gathered(&self, app: &str) -> bool {
        let seen = match (&self.lam_posts, &self.body_posts) {
            (Some((_, seen)), _) if self.in_def && self.lam_depth == 1 => seen,
            (_, Some((_, seen))) if self.in_def => seen,
            _ => &self.post_seen,
        };
        seen.contains(app) || seen.contains(&self.at_path(app))
    }

    /// Gather the postcondition of the call `app`.
    fn gather_post(&mut self, app: &str, p: PostUse) {
        let app = self.at_path(app);
        if self.in_def && self.lam_depth == 1 {
            if let Some((posts, seen)) = &mut self.lam_posts {
                if seen.insert(app) {
                    posts.push(p);
                }
                return;
            }
        }
        match &mut self.body_posts {
            Some((posts, seen)) if self.in_def => {
                if seen.insert(app) {
                    posts.push(p);
                }
            }
            _ => {
                if self.post_seen.insert(app) {
                    self.posts.push(p);
                }
            }
        }
    }

    /// The postconditions of the calls in the reflected body of `name`, as
    /// axioms over its parameters, used where `name` is applied (#343): Z3
    /// unfolds the body there. Each holds where the callee's preconditions
    /// do, and its arguments are of its parameters' types (a `Nat` is
    /// non-negative, a refinement's predicates hold): so for every argument
    /// Z3 tries, whether the body reaches the call or not. A definition
    /// without parameters (a constant) has one body, unfolded wherever it is
    /// named: its calls' postconditions are facts, with no quantifier.
    fn body_post_axioms(&mut self, def: DefId, name: &str, params: &[(String, Sort)], posts: Vec<PostUse>, own: Option<&[String]>) {
        let binds: Vec<String> = params.iter().map(|(n, s)| format!("({n} {})", s.render(self.e))).collect();
        let app = format!("({name} {})", params.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join(" "));
        // The callee's conditions are translated as a body's are: calls in
        // them add nothing more.
        let saved = std::mem::replace(&mut self.in_def, true);
        for (k, p) in posts.into_iter().enumerate() {
            // A call of the function itself, or of one calling it back,
            // would make a term the axiom applies to again, without end.
            if p.def == def || self.reaches(p.def, def) {
                continue;
            }
            let own = own.filter(|_| !p.given);
            let by_args = if own.is_some() || self.forall_pre(p.def) { None } else { self.post_implication(&p) };
            let reached = own.filter(|_| by_args.is_none()).map(|own| {
                let mut guard = own.to_vec();
                guard.extend(p.path.iter().cloned());
                (guard, self.post_goals(&p))
            });
            let body = match (by_args, reached) {
                (Some(b), _) => b,
                (None, Some((guard, goals))) => match implied(guard, goals) {
                    Some(b) => b,
                    None => continue,
                },
                (None, None) => continue,
            };
            let body = match if self.forall_pre(p.def) { None } else { self.wide_implication(&p) } {
                Some(wide) => format!("(and {body} {wide})"),
                None => body,
            };
            let axiom = if params.is_empty() { body } else { format!("(forall ({}) (! {body} :pattern ({app})))", binds.join(" ")) };
            self.body_axioms.insert(format!("{}#post{k}", name.trim_matches('|')), axiom);
        }
        self.in_def = saved;
    }

    /// What a gathered call's postcondition says, translated as a body's
    /// conditions are (in `in_def`): where its guard holds (`post_guard`)
    /// and its arguments are of its parameters' types, what it says of its
    /// result (`post_goals`). None if there is nothing to say or a
    /// precondition is outside the fragment.
    fn post_implication(&mut self, p: &PostUse) -> Option<String> {
        let mut pres = self.arg_domains(&p.env[..p.env.len() - 1], &p.caller, &p.types)?;
        pres.extend(self.post_guard(p)?);
        let goals = self.post_goals(p);
        implied(pres, goals)
    }

    /// The postconditions of a gathered call where its arguments are of its
    /// parameters' types but for the type arguments' refinements
    /// (`wide_types`): that the result of `array.set` at `Array U32` is as
    /// long as the array is true of any array. The query may not know the
    /// array to be of `U32`, given as bytes or in a list of them. `None` where
    /// those types ask the same of the arguments.
    fn wide_implication(&mut self, p: &PostUse) -> Option<String> {
        let env = &p.env[..p.env.len() - 1];
        let mut pres = self.arg_domains(env, &p.caller, p.wide.as_ref()?)?;
        if self.arg_domains(env, &p.caller, &p.types)? == pres {
            return None;
        }
        pres.extend(self.post_guard(p)?);
        let goals = self.posts_said(p);
        implied(pres, goals)
    }

    /// The postconditions of the calls in the body of a lambda of the query
    /// (`lam_posts`), as facts for every value of its parameters `names`
    /// (with sorts `sorts`), each guarded by its call: wherever Z3 applies
    /// the lambda (a named function or a partial application as a value, an
    /// `if` choosing between functions), the call it makes has the callee's
    /// postcondition, as a call written out does (§7.1).
    fn lam_axioms(&mut self, posts: Vec<PostUse>, names: &[String], sorts: &[Sort], mark: &str) {
        let saved = std::mem::replace(&mut self.in_def, true);
        for p in posts.into_iter().flat_map(|p| self.at_types(p)).collect::<Vec<_>>() {
            // A callee with a `forall` precondition: its postcondition's
            // guard is where the call is reached, inside the lambda.
            if self.forall_pre(p.def) {
                continue;
            }
            let Some(Ent::Term(app, _)) = p.env.last().cloned() else { continue };
            let mentions = |t: &str| names.iter().any(|n| t.contains(n.as_str()));
            if !mentions(&app) {
                // Of no parameter: a fact, where some parameters' values
                // reach it. Z3 finds the values itself: no term of them
                // names the call.
                let Some(mut body) = self.post_implication(&p) else { continue };
                if mentions(&body) {
                    let binds: Vec<String> =
                        names.iter().zip(sorts).filter(|(n, _)| body.contains(n.as_str())).map(|(n, s)| format!("({n} {})", s.render(self.e))).collect();
                    body = format!("(forall ({}) {body})", binds.join(" "));
                }
                let axiom = name_binders(&body, mark);
                if self.fact_seen.insert(axiom.clone()) {
                    self.asserts.push(axiom);
                }
                continue;
            }
            // Z3 refuses interpreted operators in a pattern (arithmetic, a
            // lambda): such an argument is a variable of the fact, which
            // then holds at every value of it, as the callee's
            // postcondition does.
            let Some((mut p, app, vars)) = abstract_args(p, &app, mark, names.len()) else { continue };
            // What its result type says of its parts names the call as it is:
            // true at the parameters the pattern binds.
            // With an argument a variable, they would be said of it too.
            p.parts.retain(|x| vars.is_empty() && names.iter().all(|n| !x.contains(n.as_str()) || app.contains(n.as_str())));
            let Some(body) = self.post_implication(&p) else { continue };
            // Over the parameters the call is given; Z3's patterns name
            // every variable they bind.
            let mut binds: Vec<String> =
                names.iter().zip(sorts).filter(|(n, _)| app.contains(n.as_str())).map(|(n, s)| format!("({n} {})", s.render(self.e))).collect();
            if names.iter().any(|n| body.contains(n.as_str()) && !app.contains(n.as_str())) {
                continue;
            }
            binds.extend(vars.iter().map(|(z, s)| format!("({z} {})", s.render(self.e))));
            let axiom = format!("(forall ({}) (! {body} :pattern ({app})))", binds.join(" "));
            let axiom = name_binders(&axiom, mark);
            if self.fact_seen.insert(axiom.clone()) {
                self.asserts.push(axiom);
            }
        }
        self.in_def = saved;
    }

    /// `from`'s body applies `to`, through any number of definitions' bodies.
    fn reaches(&mut self, from: DefId, to: DefId) -> bool {
        let mut seen = HashSet::new();
        let mut stack = vec![from];
        while let Some(d) = stack.pop() {
            if !seen.insert(d) {
                continue;
            }
            let refs = self.def_refs.entry(d).or_insert_with(|| {
                let mut out = Vec::new();
                if let Some(b) = &self.e.g.defs[d.0 as usize].body {
                    def_refs(b, &mut out);
                }
                out
            });
            if refs.contains(&to) {
                return true;
            }
            stack.extend(refs.iter().copied());
        }
        false
    }

    /// The types of the parameters of a callee of type `ty`, over the `n`
    /// locals where it is called and then its own parameters: each type
    /// argument put in, so that a parameter is of the call's type (a `Digit`
    /// for `x~a` at `a` = `Digit`).
    fn arg_types<'t>(&self, n: usize, ty: &Tm, args: impl IntoIterator<Item = &'t (Tm, Mult)>) -> Vec<Tm> {
        let args: Vec<Option<&Tm>> = args.into_iter().map(|a| Some(&a.0)).collect();
        self.param_types(n, ty, &args)
    }

    /// `arg_types`, each type argument without refinements. A postcondition
    /// is proved for every type, so it holds at these too, where the call is
    /// the same one. `None` where it may not be (a dictionary or a type
    /// equation is of the types), and for a parameter that is a function,
    /// which may take only refined values.
    fn wide_types<'t>(&self, n: usize, ty: &Tm, args: impl IntoIterator<Item = &'t (Tm, Mult)>) -> Option<Vec<Tm>> {
        let g = &self.e.g;
        let args: Vec<Option<&Tm>> = args.into_iter().map(|a| Some(&a.0)).collect();
        let types = self.param_types_by(n, ty, &args, &|a| self.e.unrefined(&a));
        let fixed = |(k, t): (usize, &Tm)| {
            let vars = (0..n + k).map(Val::var).collect::<crate::core::Env>();
            self.is_dict_ty(t) || self.is_eq_dict_ty(t) || matches!(force(g, eval(g, &vars, t)), Val::Pi(..))
        };
        (!types.iter().enumerate().any(fixed)).then_some(types)
    }

    fn param_types(&self, n: usize, ty: &Tm, args: &[Option<&Tm>]) -> Vec<Tm> {
        self.param_types_by(n, ty, args, &|a| a)
    }

    /// `param_types`, each type argument put in as `by` gives it.
    fn param_types_by(&self, n: usize, ty: &Tm, args: &[Option<&Tm>], by: &dyn Fn(Val) -> Val) -> Vec<Tm> {
        let g = &self.e.g;
        let vars = (0..n).map(Val::var).collect::<crate::core::Env>();
        let mut v = eval(g, &crate::core::Env::new(), ty);
        let mut out = Vec::new();
        for (k, a) in args.iter().enumerate() {
            let Val::Pi(_, _, _, dom, c, _) = force(g, v) else { break };
            let dom = quote(g, n + k, &dom);
            let at = match a {
                Some(a) if self.is_type(&dom) || self.is_kind(&dom) => by(eval(g, &vars, a)),
                _ => Val::var(n + k),
            };
            out.push(dom);
            v = crate::core::apply_closure(g, &c, at);
        }
        out
    }

    /// What a callee's arguments, the elements of `env`, satisfy, being of
    /// its parameters' types `types` (`param_types`, over `caller` and then
    /// `env`). `None` where some of it is outside the fragment.
    fn arg_domains(&mut self, env: &[Ent], caller: &[Ent], types: &[Tm]) -> Option<Vec<String>> {
        let mut out = Vec::new();
        for (k, dom) in types.iter().enumerate() {
            let at: Vec<Ent> = caller.iter().chain(&env[..k]).cloned().collect();
            match env.get(k)? {
                // A dictionary is one the program has: no value holds one.
                _ if self.is_type(dom) || self.is_kind(dom) || self.is_dict_ty(dom) || self.is_eq_dict_ty(dom) => {}
                Ent::Term(a, s) => out.extend(self.guard_terms(&at, dom, a, s)?),
                // A known value was checked against its type, at every value
                // where its type mentions none; a function, of the arguments
                // the types given there have.
                Ent::Known(key) => {
                    let mut fv = BTreeSet::new();
                    crate::core::free_vars(dom, 0, &mut fv);
                    let narrower = matches!(self.zonk(at.len(), dom), Tm::Pi(..)) && self.narrower(&at, dom);
                    if !narrower && !fv.iter().any(|&i| matches!(self.resolve(&at, i), Ok(Ent::Term(..) | Ent::Known(_)))) {
                        continue;
                    }
                    let f = self.known.get(key).cloned()?;
                    let s = self.sort_of(&at, dom).ok()?;
                    let a = if matches!(s, Sort::Fun(..)) { self.fun_value(&[], &f, &s).ok()? } else { self.term(&[], &f).ok()?.0 };
                    out.extend(self.guard_terms(&at, dom, &a, &s)?);
                }
                _ => {}
            }
        }
        Some(out)
    }

    fn assume_posts(&mut self) {
        let mut rounds = 0;
        while !self.posts.is_empty() && rounds < super::free::POST_ROUNDS {
            rounds += 1;
            let posts = std::mem::take(&mut self.posts);
            for p in posts.into_iter().flat_map(|p| self.at_types(p)).collect::<Vec<_>>() {
                // The postcondition holds where the precondition does: a
                // `forall` precondition is proved at the call (#632), and Z3
                // can't use it in a guard without instantiating it, so where
                // the call is reached instead.
                // A call or a value read in its condition is reached there
                // too, and one in what it says of its result where that is
                // said.
                self.path.clone_from(&p.path);
                if let Some(pres) = self.post_guard(&p) {
                    self.path = pres;
                    let goals = self.post_goals(&p);
                    self.reached_facts(goals);
                }
                self.path.clear();
            }
        }
    }

    /// Say that the variables of a counterexample are values of the shape
    /// they have in model `m`, with each computed field in them (`HELD`) a
    /// variable of the type it has there, that type's facts said of it. That
    /// type may be computed from another variable, so it is the one its
    /// value in `m` makes.
    fn open(&mut self, m: &Opening) {
        let vars: Vec<(String, Sort)> = self.shown.iter().map(|(n, _, s)| (n.clone(), s.clone())).collect();
        let mut fixed: HashSet<String> = HashSet::new();
        let mut at: HashMap<String, (Vec<Ent>, Vec<Val>, Val)> = HashMap::new();
        for (x, s) in &vars {
            if let (true, Some(ty)) = (self.may_hold(s), self.shown_tys.get(x).cloned()) {
                let (vals, tm) = self.at_model(&ty, m, &mut fixed);
                let v = eval(&self.e.g, &crate::core::Env::from(vals.clone()), &tm);
                at.insert(x.clone(), (ty.env.to_vec(), vals, v));
            }
        }
        for (x, s) in &vars {
            let Some(sx) = m.values.get(x) else { continue };
            if let Some((env, _, ty)) = at.get(x) {
                let name = x.trim_matches('|').to_string();
                let mut p = Place { at: &name, n: 0, fixed: fixed.contains(x), path: Some(x.clone()) };
                if let Some((t, shown)) = self.open_in(m, env, ty, s, sx, &mut p) {
                    self.asserts.push(format!("(= {x} {t})"));
                    self.opened.values.push((x.clone(), shown));
                }
            } else if fixed.contains(x) {
                let is = written(sx).map(|v| format!("(= {x} {v})"));
                self.opened.shape.extend(is.clone());
                self.asserts.extend(is);
            }
        }
    }

    /// `ty`, and the values in `m` of the scope it is over where it
    /// mentions them, whose names `fixed` gets.
    fn at_model(&mut self, ty: &Typed, m: &Opening, fixed: &mut HashSet<String>) -> (Vec<Val>, Tm) {
        let n = ty.env.len();
        let tm = self.quote_ctx(n, &ty.ty);
        let mut vals: Vec<Val> = (0..n).map(Val::var).collect();
        let mut free = BTreeSet::new();
        crate::core::free_vars(&tm, 0, &mut free);
        for i in free.into_iter().filter(|i| *i < n) {
            if let Some(v) = self.level_at(&ty.env, n - 1 - i, m, fixed) {
                vals[n - 1 - i] = v;
            }
        }
        (vals, tm)
    }

    /// The value in `m` of level `k` of scope `env`: a variable's, or what a
    /// `let`'s is of theirs.
    fn level_at(&mut self, env: &[Ent], k: usize, m: &Opening, fixed: &mut HashSet<String>) -> Option<Val> {
        let local = match &env[k] {
            Ent::Opaque(at) => Some(at.strip_prefix('@')?.parse::<usize>().ok()?),
            _ => None,
        };
        let ent = match local {
            Some(l) => self.ctx.get(l)?.clone(),
            None => Some(env[k].clone()),
        };
        if let Some(Ent::Term(t, s)) = &ent {
            if let (Some(sx), Some(ty)) = (m.values.get(t), self.shown_tys.get(t).cloned()) {
                fixed.insert(t.clone());
                let (vals, tm) = self.at_model(&ty, m, fixed);
                let ty = eval(&self.e.g, &crate::core::Env::from(vals), &tm);
                return self.model_val(sx, &ty, s);
            }
        }
        let l = local?;
        let def = self.ctx_src.get(l)?.def?;
        let env: Vec<Ent> = (0..l).map(|k| Ent::Opaque(format!("@{k}"))).collect();
        let (vals, tm) = self.at_model(&Typed { env: Rc::new(env), ty: def.clone() }, m, fixed);
        Some(eval(&self.e.g, &crate::core::Env::from(vals), &tm))
    }

    /// The model's value `x`, of type `ty` and sort `s`, as the type checker
    /// has it; `None` where it holds what Z3 gives no value for.
    fn model_val(&mut self, x: &super::Sx, ty: &Val, s: &Sort) -> Option<Val> {
        match s {
            Sort::Int => match super::integer(x)? {
                Tm::Lit(l) => Some(Val::Lit(l)),
                _ => None,
            },
            Sort::Bool => match x {
                super::Sx::Atom(a) => Some(self.e.g.bool_val(a == "true")),
                _ => None,
            },
            Sort::Str => Some(Val::Lit(Lit::Str(Rc::from(super::seq_text(x)?)))),
            // Bytes: the type checker has no value for another array.
            Sort::Seq(_) => {
                let Val::TyCon(id, params) = self.shape_val(ty) else { return None };
                let u8 = |e: &Val| matches!((e, self.e.u8_ty()), (Val::Neutral(crate::core::Head::Def(a), _), Val::Neutral(crate::core::Head::Def(b), _)) if *a == b);
                (Some(id) == self.e.g.well_known.array && params.first().is_some_and(u8)).then_some(())?;
                Some(Val::Lit(Lit::Bytes(Rc::from(super::seq_bytes(x)?))))
            }
            Sort::Data(id, sargs) => {
                let (c, args) = self.model_con_of(x, *id, sargs)?;
                let env = self.sort_env(*id, sargs);
                let sorts = self.con_fields(c, &env).ok()?;
                let Val::TyCon(_, params) = self.shape_val(ty) else { return None };
                let mut all = params.to_vec();
                let mut args = args.iter();
                for (k, f) in self.e.g.cons[c.0 as usize].fields.clone().iter().enumerate() {
                    let (_, fs) = sorts.iter().find(|(j, _)| *j == k)?;
                    let fty = eval(&self.e.g, &crate::core::Env::from(all.clone()), &f.3);
                    all.push(self.model_val(args.next()?, &fty, fs)?);
                }
                Some(Val::Con(c, all.into()))
            }
            // The table it is: `\x -> if x == k then v else …`.
            Sort::Fun(k, r) => {
                use crate::core::{CaseTm, Icit, Mult, Prim};
                let Val::Pi(_, _, _, a, b, _) = self.shape_val(ty) else { return None };
                let (yes, no) = (self.e.g.well_known.true_con?, self.e.g.well_known.false_con?);
                let (default, entries) = super::array_table(x)?;
                let result = b;
                let of = |b: &mut Self, x: &super::Sx, key: Val| {
                    let ty = crate::core::apply_closure(&b.e.g, &result, key);
                    Some(quote(&b.e.g, 0, &b.model_val(x, &ty, r)?))
                };
                let mut body = of(self, default, Val::var(0))?;
                for (key, v) in entries.into_iter().rev() {
                    let key = self.model_val(key, &a, k)?;
                    let v = of(self, v, key.clone())?;
                    let test = Tm::PrimApp(Prim::Eq, vec![Tm::Var(0), quote(&self.e.g, 0, &key)], crate::core::Pos::NONE);
                    let arms = CaseTm { branches: vec![(no, 0, body), (yes, 0, v)], lits: Vec::new(), default: None, moot: Vec::new(), arms: Vec::new(), names: Default::default() };
                    body = Tm::Case(Rc::new(test), Rc::new(arms));
                }
                let lam = Tm::Lam(crate::core::Name::from("x"), Mult::Many, Icit::Expl, Rc::new(body));
                Some(eval(&self.e.g, &crate::core::Env::default(), &lam))
            }
            _ => None,
        }
    }

    /// The type constructor `ty` is, through its aliases and refinements.
    fn shape_val(&self, ty: &Val) -> Val {
        self.force_type(self.e.unrefined_head(&self.force_type(ty.clone())))
    }

    /// The constructor of type `id` a model's value is built with, and its
    /// fields.
    fn model_con_of<'x>(&mut self, x: &'x super::Sx, id: TyId, sargs: &[Sort]) -> Option<(ConId, &'x [super::Sx])> {
        let (name, args) = super::con_parts(x)?;
        let c = self.e.g.tys[id.0 as usize].ctors.clone().into_iter().find(|c| self.con_at(*c, sargs).trim_matches('|') == name.trim_matches('|'))?;
        Some((c, args))
    }

    /// Whether a value of sort `s` may hold a computed field (`HELD`).
    fn may_hold(&mut self, s: &Sort) -> bool {
        fn within(s: &Sort, ids: &mut Vec<TyId>) -> bool {
            match s {
                Sort::Unin(..) => is_held(s),
                Sort::Seq(x) | Sort::Bag(x) => within(x, ids),
                Sort::Fun(p, r) => within(p, ids) || within(r, ids),
                Sort::Data(id, xs) => {
                    ids.push(*id);
                    xs.iter().any(|x| within(x, ids))
                }
                Sort::Int | Sort::Bool | Sort::Str | Sort::Size => false,
            }
        }
        let mut ids = Vec::new();
        if within(s, &mut ids) {
            return true;
        }
        let mut seen = HashSet::new();
        while let Some(id) = ids.pop() {
            if !seen.insert(id) || self.opaque(id) {
                continue;
            }
            let env = self.decl_env(id);
            for c in self.e.g.tys[id.0 as usize].ctors.clone() {
                let Ok(fs) = self.decl_fields(c, &env) else { continue };
                if fs.iter().any(|(_, s)| within(s, &mut ids)) {
                    return true;
                }
            }
        }
        false
    }

    /// A variable of its own for a part of a value, of sort `s`.
    fn part(&mut self, p: &mut Place, s: &Sort) -> String {
        let name = sym(&format!("part {}.{}", p.at, p.n));
        p.n += 1;
        self.consts.push(format!("(declare-const {name} {})", s.render(self.e)));
        name
    }

    /// The model's value `x`, of type `ty` over scope `env` and sort `s`, in
    /// shape: a term for it, and the same written with the names of its
    /// parts, to be shown. `None` for a value not understood.
    fn open_in(&mut self, m: &Opening, env: &[Ent], ty: &Val, s: &Sort, x: &super::Sx, p: &mut Place) -> Option<(String, String)> {
        if is_held(s) {
            return Some(self.open_field(m, env, ty, p));
        }
        if !self.may_hold(s) {
            let c = self.part(p, s);
            if let (true, Some(v)) = (p.fixed, written(x)) {
                self.asserts.push(format!("(= {c} {v})"));
                self.opened.shape.extend(p.path.as_ref().map(|t| format!("(= {t} {v})")));
            }
            self.opened.parts.push(c.clone());
            return Some((c.clone(), c));
        }
        match s {
            Sort::Data(id, sargs) => {
                let (c, args) = self.model_con_of(x, *id, sargs)?;
                let senv = self.sort_env(*id, sargs);
                let sorts = self.con_fields(c, &senv).ok()?;
                let head = format!("(as {} {})", self.con_at(c, sargs), s.render(self.e));
                let path = p.path.clone();
                if let Some(t) = &path {
                    let is = self.tester_at(c, sargs);
                    self.opened.shape.push(format!("({is} {t})"));
                }
                let Val::TyCon(_, params) = self.shape_val(ty) else { return None };
                let fields = self.e.g.cons[c.0 as usize].fields.clone();
                let mut all = params.to_vec();
                let mut ext = env.to_vec();
                let mut args = args.iter();
                let (mut ts, mut shown) = (Vec::new(), Vec::new());
                for (k, f) in fields.iter().enumerate() {
                    // Its value, where a later field's type is computed from it.
                    let mut val = Val::var(ext.len());
                    let mut ent = Ent::Opaque(VALUE_TYPE.into());
                    if let Some((_, fs)) = sorts.iter().find(|(j, _)| *j == k) {
                        let a = args.next()?;
                        let fty = eval(&self.e.g, &crate::core::Env::from(all.clone()), &f.3);
                        let read = fields[k + 1..].iter().enumerate().any(|(j, g)| occurs(&g.3, j));
                        let was = p.fixed;
                        p.fixed |= read;
                        p.path = path.as_ref().map(|t| format!("({} {t})", self.sel_at(c, k, sargs)));
                        let r = self.open_in(m, &ext, &fty, fs, a, p);
                        p.fixed = was;
                        let (t, sh) = r?;
                        if read {
                            val = self.model_val(a, &fty, fs).unwrap_or(val);
                        }
                        if !is_held(fs) {
                            ent = Ent::Term(t.clone(), fs.clone());
                        }
                        ts.push(t);
                        shown.push(sh);
                    }
                    all.push(val);
                    ext.push(ent);
                }
                let build = |ts: &[String]| if ts.is_empty() { head.clone() } else { format!("({head} {})", ts.join(" ")) };
                // What its type says of it, however deep it is.
                let c = self.part(p, s);
                self.asserts.push(format!("(= {c} {})", build(&ts)));
                let tm = quote(&self.e.g, env.len(), ty);
                let facts = self.apart(|b| b.value_terms(env, &tm, &c, s));
                self.asserts.extend(facts);
                Some((c, build(&shown)))
            }
            Sort::Seq(es) => {
                let shape = quote(&self.e.g, env.len(), &self.shape_val(ty));
                let elem = self.array_elem(&shape)?;
                let vars = (0..env.len()).map(Val::var).collect::<crate::core::Env>();
                let elem = eval(&self.e.g, &vars, &elem);
                let mut units: Vec<(String, String)> = Vec::new();
                let items = super::seq_items(x)?;
                let path = p.path.clone();
                self.opened.shape.extend(path.as_ref().map(|t| format!("(= (seq.len {t}) {})", items.len())));
                for (k, i) in items.into_iter().enumerate() {
                    p.path = path.as_ref().map(|t| format!("(seq.nth {t} {k})"));
                    let (t, sh) = self.open_in(m, env, &elem, es, &i, p)?;
                    units.push((format!("(seq.unit {t})"), format!("(seq.unit {sh})")));
                }
                let all = |us: Vec<&String>| match us.len() {
                    0 => format!("(as seq.empty {})", s.render(self.e)),
                    1 => us[0].clone(),
                    _ => format!("(seq.++ {})", us.into_iter().cloned().collect::<Vec<_>>().join(" ")),
                };
                Some((all(units.iter().map(|u| &u.0).collect()), all(units.iter().map(|u| &u.1).collect())))
            }
            Sort::Bag(k) => {
                let shape = quote(&self.e.g, env.len(), &self.shape_val(ty));
                let elem = self.bag_elem(&shape)?;
                let vars = (0..env.len()).map(Val::var).collect::<crate::core::Env>();
                let elem = eval(&self.e.g, &vars, &elem);
                self.open_table(m, env, (&elem, k), (&elem, &Sort::Int), s, x, p)
            }
            Sort::Fun(k, r) => {
                let Val::Pi(_, _, _, a, b, _) = self.shape_val(ty) else { return None };
                let result = crate::core::apply_closure(&self.e.g, &b, Val::var(env.len()));
                let mut ext = env.to_vec();
                ext.push(Ent::Opaque(VALUE_TYPE.into()));
                self.open_table(m, &ext, (&a, k), (&result, r), s, x, p)
            }
            _ => None,
        }
    }

    /// `open_in` for an array Z3 gives as a table, from keys of a type and
    /// sort to values of another.
    #[allow(clippy::too_many_arguments)]
    fn open_table(&mut self, m: &Opening, env: &[Ent], k: (&Val, &Sort), v: (&Val, &Sort), s: &Sort, x: &super::Sx, p: &mut Place) -> Option<(String, String)> {
        let (default, entries) = super::array_table(x)?;
        p.path = None;
        let (d, dsh) = self.open_in(m, env, v.0, v.1, default, p)?;
        let head = format!("(as const {})", s.render(self.e));
        let (mut t, mut shown) = (format!("({head} {d})"), format!("({head} {dsh})"));
        for (key, value) in entries {
            let (kt, ksh) = self.open_in(m, env, k.0, k.1, key, p)?;
            let (vt, vsh) = self.open_in(m, env, v.0, v.1, value, p)?;
            t = format!("(store {t} {kt} {vt})");
            shown = format!("(store {shown} {ksh} {vsh})");
        }
        Some((t, shown))
    }

    /// A computed field of type `ty` over scope `env`: a variable for what
    /// is written there, and one for what is read, at the sort its type has,
    /// with that type's facts. Where its type has no sort, the first alone.
    fn open_field(&mut self, m: &Opening, env: &[Ent], ty: &Val, p: &mut Place) -> (String, String) {
        let at = format!("{}.{}", p.at, p.n);
        let h = self.part(p, &held_sort());
        let tm = quote(&self.e.g, env.len(), &self.reduced(ty));
        let s = self.sort_of(env, &tm);
        if matches!(s, Err(_) | Ok(Sort::Unin(..))) {
            // An enum without constructors has no value.
            let none = |i: &crate::core::TyInfo| i.ctors.is_empty() && !i.is_abstract;
            if matches!(self.shape_val(ty), Val::TyCon(id, _) if none(&self.e.g.tys[id.0 as usize])) {
                self.opened.new += 1;
                self.asserts.push("false".into());
            }
        }
        let Ok(s) = s else { return (h.clone(), h) };
        let v = sym(&format!("field {at}"));
        self.consts.push(format!("(declare-const {v} {})", s.render(self.e)));
        let (read, write) = self.held(&s);
        self.asserts.push(format!("(= ({read} {h}) {v})"));
        // One value is written one way. Of functions and bags no query
        // writes one (`hold`), so it is said of those shown alone, each as it
        // is in its domain (`restrict`): Z3 finds no model with a function
        // of their arrays.
        if self.holds_fun(&s) || self.holds_bag(&s) {
            let whole = self.restrict(env, &tm, &v, &s).unwrap_or_else(|_| v.clone());
            for (h2, (whole2, s2)) in &self.opened.wholes {
                if *s2 == s {
                    self.asserts.push(format!("(=> (= {whole} {whole2}) (= {h} {h2}))"));
                }
            }
            self.opened.wholes.push((h.clone(), (whole, s.clone())));
        } else {
            self.asserts.push(format!("(= ({write} {v}) {h})"));
        }
        let facts = self.apart(|b| b.value_terms(env, &tm, &v, &s));
        self.asserts.extend(facts);
        self.opened.fields.insert(h.clone(), (v.clone(), s.clone()));
        match m.values.get(&v) {
            Some(x) if self.may_hold(&s) => {
                let mut inner = Place { at: &at, n: 0, fixed: p.fixed, path: None };
                if let Some((t, shown)) = self.open_in(m, env, ty, &s, x, &mut inner) {
                    self.asserts.push(format!("(= {v} {t})"));
                    self.opened.values.push((v, shown));
                }
            }
            Some(x) if p.fixed => self.asserts.extend(written(x).map(|x| format!("(= {v} {x})"))),
            Some(_) => {}
            None => {
                self.opened.new += 1;
                if m.plain {
                    let t = self.plain(&v, &s, &mut Vec::new());
                    self.asserts.extend(t);
                }
            }
        }
        (h.clone(), h)
    }

    /// That `x`, of sort `s`, holds no computed field: none where that says
    /// nothing. A value of a type inside one of the same type (`seen`) isn't
    /// needed for the smallest value without one.
    fn plain(&mut self, x: &str, s: &Sort, seen: &mut Vec<Sort>) -> Option<String> {
        if is_held(s) || seen.contains(s) {
            return Some("false".into());
        }
        if !self.may_hold(s) {
            return None;
        }
        match s {
            Sort::Seq(_) => Some(format!("(= (seq.len {x}) 0)")),
            Sort::Data(id, sargs) => {
                seen.push(s.clone());
                let env = self.sort_env(*id, sargs);
                let mut cases = Vec::new();
                for c in self.e.g.tys[id.0 as usize].ctors.clone() {
                    let Ok(fs) = self.con_fields(c, &env) else { continue };
                    let mut all = vec![format!("({} {x})", self.tester_at(c, sargs))];
                    for (k, fs) in fs {
                        let sel = format!("({} {x})", self.sel_at(c, k, sargs));
                        all.extend(self.plain(&sel, &fs, seen));
                    }
                    if !all.contains(&"false".to_string()) {
                        cases.push(format!("(and true {})", all.join(" ")));
                    }
                }
                seen.pop();
                Some(if cases.is_empty() { "false".into() } else { format!("(or false {})", cases.join(" ")) })
            }
            _ => None,
        }
    }

    /// The full query for an obligation: facts, and the negated goal.
    pub fn query(self, ob: &Obligation) -> Tx<Query> {
        Ok(self.query_shown(ob)?.0)
    }

    /// `query`, and how a counterexample to it is shown.
    pub fn query_shown(mut self, ob: &Obligation) -> Tx<(Query, Shown)> {
        self.ctx = vec![None; ob.ctx.len()];
        self.ctx_src = ob.ctx.clone();
        self.names = Some(ob.scope(&self.e.g));
        self.goal_vars = 0;
        // A value a `let` holds, wherever it is part of another, is the
        // local, named once (`define_let`): the query has it once however
        // often it is used.
        self.lets = ob.let_holds(&self.e.g);
        self.reps = ob.reps.clone();
        let lvl = ob.ctx.len();
        for (d, ats) in &ob.post_types {
            for at in ats {
                let env: Vec<Ent> = (0..lvl).map(|k| Ent::Opaque(format!("@{k}"))).collect();
                let mut free = Vec::new();
                let mut extra = Vec::new();
                for (m, t) in at {
                    free.push((*m, if closed(t, 0) {
                        FreeTy::Closed(t.clone())
                    } else {
                        extra.push(Ent::Ty(self.sort_of(&env, t)?, self.desc_key(&env, t), Bound::Widest));
                        FreeTy::Extra(extra.len() - 1)
                    }));
                }
                self.post_types.entry(*d).or_default().push((free, extra));
            }
        }
        let goal_tm = self.quote_ctx(lvl, &ob.goal);
        let mut facts = Vec::new();
        // Proving a `forall` (#632), the whole goal or in a positive place in
        // it (#912): its body, at fresh values. A `forall` in scope over the
        // same types is given at those values (how a function passes its
        // own hypothesis on), and at the variables of a lemma's `forall`
        // its proof has in scope.
        let mut sets = Vec::new();
        if !ob.fresh.is_empty() {
            let mut names = Vec::new();
            let mut sorts = Vec::new();
            for &l in &ob.fresh {
                let (n, s) = self.term_ctx(lvl, &Tm::Var(lvl - 1 - l))?;
                names.push(n);
                sorts.push(s);
            }
            sets.push((names, sorts));
        }
        let (goal, gs) = if has_forall(&goal_tm) {
            (self.goal_at_fresh(lvl, &goal_tm, true, &mut sets, &mut facts)?, Sort::Bool)
        } else {
            let (g, s) = self.term_ctx(lvl, &goal_tm)?;
            match self.extensional(lvl, &goal_tm, &ob.facts)? {
                Some((ext, at)) => {
                    facts.extend(at);
                    (format!("(or {g} {ext})"), s)
                }
                None => (g, s),
            }
        };
        if gs != Sort::Bool {
            return out("a goal that is not a `Bool`");
        }
        let mut dropped = Vec::new();
        let mut ill_typed = Vec::new();
        let mut foralls = false;
        for (k, f) in ob.facts.iter().enumerate() {
            let tm = self.quote_ctx(lvl, f);
            // A `forall` is used only by name, with `have` (#632), and at
            // the goal's fresh values (#912), except to check a
            // counterexample: the rest of the fact is given.
            let r = if has_forall(&tm) && !self.foralls {
                foralls = true;
                match self.fact_at_fresh(lvl, &tm, &sets) {
                    Some(t) => Ok((t, Sort::Bool)),
                    None => continue,
                }
            } else {
                self.term_ctx(lvl, &tm)
            };
            // A fact the solver can't see is simply not assumed.
            match r {
                Ok((t, Sort::Bool)) if self.named => facts.push(format!("(! {t} :named |fact.{k}|)")),
                Ok((t, Sort::Bool)) => facts.push(t),
                Ok(_) => {}
                Err(why) if why.is_type_error() => ill_typed.push(k),
                Err(why) => {
                    if !dropped.contains(&why) {
                        dropped.push(why);
                    }
                }
            }
        }
        for s in std::mem::take(&mut self.apart_from) {
            self.asserts.push(format!("(not {s})"));
        }
        self.opens = self.shown.clone().iter().any(|(_, _, s)| self.may_hold(s));
        if let Some(m) = self.opening.take() {
            self.open(&m);
        }
        self.assume_posts();
        let (defs, opaque_defs, focus) = self.define_instances();
        // A counterexample may give such a function any result.
        dropped.extend(self.cut.iter().map(|d| Outside::Of(text!("`{}` at ever larger types", self.e.named_def(*d)))));
        let reflected = defs.len() != opaque_defs.len() || defs.iter().zip(&opaque_defs).any(|(a, b)| a != b);
        // Definitions may mention new datatypes; postconditions inside them are not assumed.
        let sorts = self.sort_decls()?;
        for (x, s, path) in std::mem::take(&mut self.real_values) {
            let Some(h) = self.head_of(&s).filter(|h| self.based.contains(h)) else { continue };
            self.asserts.push(implies(&path, format!("(not ({} {x}))", is_sym(&h.base(self.e)))));
        }
        // Membership predicates no guard uses (nor another's definition,
        // nor one whose facts give a guard's: an array's give its
        // elements') are left out, and so are the facts that values are
        // members.
        let mut needed: BTreeSet<String> = BTreeSet::new();
        let mut todo: Vec<String> = self.dom_guards.iter().cloned().collect();
        while let Some(p) = todo.pop() {
            if !needed.insert(p.clone()) {
                continue;
            }
            if let Some(m) = self.doms.get(&p) {
                todo.extend(self.doms.keys().filter(|q| m.axioms.iter().any(|a| a.contains(q.as_str()))).cloned());
            }
            todo.extend(self.doms.iter().filter(|(_, m)| m.axioms.iter().any(|a| a.contains(p.as_str()))).map(|(q, _)| q.clone()));
        }
        let unneeded: HashSet<String> = self.doms.keys().filter(|p| !needed.contains(*p)).cloned().collect();
        if !unneeded.is_empty() {
            self.doms.retain(|p, _| needed.contains(p));
            let strip = |t: &mut String| *t = strip_apps(t, &unneeded);
            self.asserts.iter_mut().for_each(strip);
            // A `let`'s value (`define_let`).
            self.consts.iter_mut().for_each(strip);
            facts.iter_mut().for_each(strip);
            self.axioms.values_mut().for_each(strip);
            self.body_axioms.values_mut().for_each(strip);
            self.table_facts.iter_mut().for_each(strip);
            self.reached_defs.values_mut().for_each(|(d, _)| strip(d));
        }
        self.size_appended();
        let mut text = String::new();
        if self.named {
            text += "(set-option :produce-unsat-cores true)\n";
        }
        text += &super::options(super::RLIMIT);
        text += "(set-logic ALL)\n";
        let strings_at = text.len();
        text += &format!("(define-sort {STR} () (Seq Int))\n");
        let strings_len = text.len() - strings_at;
        for s in sorts {
            text += &s;
            text += "\n";
        }
        let sorts_end = text.len();
        // Every declaration, then every definition: a declaration mentions
        // only sorts, and a definition only sorts, declarations and the
        // definitions before it. The membership predicates are declared
        // here, in every variant of the query (their facts are axioms,
        // below, which the lighter variants leave out), as a definition
        // can mention one: a function value restricted to its domain.
        // First of all, a function that uses no other (`ENC`): a declaration
        // may be replaced by a definition that uses it (`model_defs`).
        for f in self.funs.values() {
            if f.starts_with("(define-fun ") {
                text += f;
                text += "\n";
            }
        }
        for f in self.funs.values() {
            if f.starts_with("(declare-fun") {
                text += f;
                text += "\n";
            }
        }
        for m in self.doms.values() {
            text += &m.decl;
            text += "\n";
        }
        for f in self.funs.values() {
            if f.starts_with("(define-fun-rec") || f.starts_with("(define-funs-rec") {
                text += f;
                text += "\n";
            }
        }
        let defs_at = text.len();
        for d in &defs {
            text += d;
            text += "\n";
        }
        let defs_end = text.len();
        // After the definitions they mention, each after those it uses: in
        // every variant of the query, as what they say is true of the
        // functions whether Z3 sees their bodies or not.
        text += &self.reached_text();
        let mut axioms = String::new();
        for m in self.doms.values() {
            for a in &m.axioms {
                axioms += &format!("(assert {a})\n");
            }
        }
        for a in self.axioms.values() {
            axioms += &format!("(assert {a})\n");
        }
        // Last, so that the query with every definition uninterpreted, which
        // has none of what the bodies say, leaves them out.
        let mut body_axioms = String::new();
        for a in self.body_axioms.values() {
            body_axioms += &format!("(assert {a})\n");
        }
        axioms += &body_axioms;
        let split = text.len();
        text += &axioms;
        for c in &self.consts {
            text += c;
            text += "\n";
        }
        // The facts in scope, and the same without the memberships of
        // functions (`without_members`), for the variants of the query
        // that leave out the quantified axioms.
        let asserts_at = text.len();
        let mut lean_asserts = String::new();
        let mut members = false;
        // That strings' lengths aren't negative (`CHARS`).
        let mut counts = String::new();
        for (k, a) in self.asserts.iter().enumerate() {
            if is_count(a) {
                counts += &format!("(assert {a})\n");
                continue;
            }
            let lean = without_members(a);
            members |= lean.is_some();
            let lean = lean.as_deref().unwrap_or(a);
            if self.named {
                text += &format!("(assert (! {a} :named |given.{k}|))\n");
                lean_asserts += &format!("(assert (! {lean} :named |given.{k}|))\n");
            } else {
                text += &format!("(assert {a})\n");
                lean_asserts += &format!("(assert {lean})\n");
            }
        }
        let asserts_end = text.len();
        for a in &facts {
            text += &format!("(assert {a})\n");
        }
        text += &format!("(assert (not {goal}))\n(check-sat)\n");
        if self.named {
            text += "(get-unsat-core)\n";
        }
        if !self.shown.is_empty() {
            text += &format!("(get-value ({}))\n", self.shown.iter().map(|s| &s.0).chain(self.opened.fields.values().map(|f| &f.0)).chain(&self.opened.parts).cloned().collect::<Vec<_>>().join(" "));
        }
        // The instances of parametric datatypes (tuples too) the query may
        // use, for `with_inst_sorts`.
        let inst_syms: Vec<(usize, String, Vec<String>)> = self
            .inst_sorts
            .iter()
            .enumerate()
            .filter_map(|(k, s)| {
                let syms: Vec<String> = match s {
                    Sort::Data(id, args) if !args.is_empty() && !self.nested(*id) => self.e.g.tys[id.0 as usize]
                        .ctors
                        .iter()
                        .flat_map(|&c| {
                            let n = self.e.g.cons[c.0 as usize].fields.len();
                            [tester(self.e, c), con_sym(self.e, c)].into_iter().chain((0..n).map(move |j| sel_sym(self.e, c, j)))
                        })
                        .collect(),
                    _ => return None,
                };
                Some((k, s.render(self.e), syms))
            })
            .collect();
        // What follows the axioms, without the memberships of functions.
        let lean_tail = if members {
            format!("{}{lean_asserts}{}", &text[split + axioms.len()..asserts_at], &text[asserts_end..])
        } else {
            text[split + axioms.len()..].to_string()
        };
        let without_axioms = (!axioms.is_empty() || members || text.contains(CHARS)).then(|| {
            let mut t = format!("{}{lean_tail}", &text[..split]);
            if t.contains(CHARS) {
                let goal = t.rfind("(assert (not ").unwrap_or(t.len());
                t.insert_str(goal, &counts);
                t.insert_str(sorts_end, &chars_decl());
            }
            t
        });
        let body_at = split + axioms.len() - body_axioms.len();
        let without_bodies = (!body_axioms.is_empty()).then(|| format!("{}{}", &text[..body_at], &text[split + axioms.len()..]));
        let decls: String = opaque_defs.iter().map(|d| format!("{d}\n")).collect();
        let facts_only = reflected.then(|| format!("{}{decls}{}{}", &text[..defs_at], &text[defs_end..body_at], &text[split + axioms.len()..]));
        // What strings' bytes are stays in every weaker query that proves:
        // without it, `(s ++ t).bytes` says nothing of `s` and `t`.
        let strings: String =
            self.axioms.iter().filter(|(k, _)| k.starts_with(BYTES) || k.ends_with(STRING_AXIOM)).map(|(_, a)| format!("(assert {a})\n")).collect();
        let facts_lean = reflected.then(|| format!("{}{decls}{}{strings}{lean_tail}", &text[..defs_at], &text[defs_end..split]));
        let with_defs = |d: String| format!("{}{d}{}{strings}{lean_tail}", &text[..defs_at], &text[defs_end..split]);
        // A `let`'s name mentions what its value does.
        let focused = focus.mentioned_in(&self.with_let_values(&goal), false).map(with_defs);
        let premised = focus.mentioned_in(&self.with_let_values(&facts.join("\n")), true).map(with_defs);
        // Tables' elements go only in the full query: the weaker ones first
        // try without them, and most proofs about a table need only its
        // length (#638), the first one too (`lean`).
        let (text, no_tables, lean, without_axioms, without_bodies) = match text.rfind("(assert (not ") {
            Some(k) if !self.table_facts.is_empty() => {
                let full = format!("{}{}{}", &text[..k], self.table_facts.concat(), &text[k..]);
                let lean = without_bodies.clone().or_else(|| Some(text.clone()));
                let without_axioms = without_axioms.or_else(|| Some(text.clone()));
                let without_bodies = without_bodies.map(|t| match t.rfind("(assert (not ") {
                    Some(k) => format!("{}{}{}", &t[..k], self.table_facts.concat(), &t[k..]),
                    None => t,
                });
                (full, Some(text), lean, without_axioms, without_bodies)
            }
            _ => (text, None, None, without_axioms, without_bodies),
        };
        // So does some of what sizes are: most proofs need the rest only.
        let lean = match self.without_numbers(&focus, lean.as_ref().or(without_bodies.as_ref()).unwrap_or(&text)) {
            Some(t) => Some(t),
            None => lean,
        };
        // Each variant without the quantified facts a predicate guards
        // leaves out that predicate too, as the full query does.
        let members = self.funs.iter().filter(|(p, d)| p.starts_with("|in-#") && d.starts_with("(declare-fun")).map(|(p, _)| p);
        let doms: Vec<&str> = self.doms.keys().chain(members).map(String::as_str).collect();
        // The functions that have a definition: `(define-fun-rec f ((`, or
        // `(f ((` among the heads of `define-funs-rec`.
        let bodies: Vec<&str> = text.lines().filter(|l| l.starts_with("(define-fun")).collect();
        let computed: HashSet<&str> = self
            .doms
            .values()
            .filter_map(|m| m.is.as_deref())
            .flat_map(|is| is.split('|').skip(1).step_by(2))
            .filter(|f| bodies.iter().any(|b| b.contains(&format!("|{f}| (("))))
            .collect();
        let computed: HashSet<String> = computed.into_iter().map(str::to_string).collect();
        let lone = |t: String| {
            let t = unasked_doms(&t, &self.doms, &doms).unwrap_or(t);
            let t = unguarded_doms(&t, &doms).unwrap_or(t);
            defined_doms(&t, &self.doms, &computed).unwrap_or(t)
        };
        let (text, no_tables, lean, without_axioms, without_bodies) = (lone(text), no_tables.map(lone), lean.map(lone), without_axioms.map(lone), without_bodies.map(lone));
        let (facts_only, facts_lean, focused, premised) = (facts_only.map(lone), facts_lean.map(lone), focused.map(lone), premised.map(lone));
        let (text, no_tables, lean, without_bodies) = (counted(text), no_tables.map(counted), lean.map(counted), without_bodies.map(counted));
        let (facts_only, facts_lean, focused, premised) = (facts_only.map(counted), facts_lean.map(counted), focused.map(counted), premised.map(counted));
        let lemmas: Vec<String> = self.lemmas.iter().filter_map(|k| self.axioms.get(k)).map(|a| counted(format!("(assert {a})\n"))).collect();
        let mut model_defs: Vec<(String, String)> =
            self.model_defs.iter().filter_map(|(f, d)| Some((format!("{}\n", self.funs.get(f)?), format!("{d}\n")))).collect();
        model_defs.push((chars_decl(), format!("(define-fun {CHARS} ((s {STR})) Int (seq.len s))\n")));
        let (mut text, mut no_tables, mut lean, mut without_axioms, mut without_bodies) = (text, no_tables, lean, without_axioms, without_bodies);
        let (mut facts_only, mut facts_lean, mut focused, mut premised, mut lemmas) = (facts_only, facts_lean, focused, premised, lemmas);
        // A table every text uses only through its length and elements is
        // given as those (`Indexed`): the same facts, without a sequence for
        // Z3 to build a model of.
        let indexed: Vec<Indexed> = TABLES.with(|t| {
            let t = t.borrow();
            if t.0 != self.e.uid {
                return Vec::new();
            }
            t.1.iter().filter(|(k, _)| self.funs.contains_key(*k)).filter_map(|(_, (_, _, i))| i.clone()).collect()
        });
        for ix in &indexed {
            let mut texts: Vec<&mut String> = vec![&mut text];
            texts.extend([&mut no_tables, &mut lean, &mut without_axioms, &mut without_bodies, &mut facts_only, &mut facts_lean, &mut focused, &mut premised].into_iter().flatten());
            texts.extend(lemmas.iter_mut());
            texts.extend(model_defs.iter_mut().flat_map(|(l, d)| [l, d]));
            let Some(rewritten) = texts.iter().map(|t| ix.rewrite(t)).collect::<Option<Vec<String>>>() else { continue };
            for (t, r) in texts.into_iter().zip(rewritten) {
                *t = r;
            }
        }
        // The order of sizes written out, as each text is best asked.
        let order = |t: &mut String, eager: bool| {
            if let Some(o) = ordered(t, eager) {
                *t = o;
            }
        };
        order(&mut text, false);
        lean.iter_mut().for_each(|t| order(t, true));
        [&mut no_tables, &mut without_axioms, &mut without_bodies, &mut facts_only, &mut facts_lean, &mut focused, &mut premised].into_iter().flatten().for_each(|t| order(t, false));
        // A query without strings doesn't define them: any declaration moves
        // Z3's search.
        let mut sorts_end = sorts_end;
        if !text[strings_at + strings_len..].contains(STR) && !without_axioms.as_ref().is_some_and(|t| t.contains(CHARS)) {
            let cut = |t: &mut String| t.replace_range(strings_at..strings_at + strings_len, "");
            cut(&mut text);
            [&mut no_tables, &mut lean, &mut without_axioms, &mut without_bodies, &mut facts_only, &mut facts_lean, &mut focused, &mut premised].into_iter().flatten().for_each(cut);
            sorts_end -= strings_len;
        }
        // Each text Z3 is given declares the instances it needs.
        let sorted = |t: &mut String| *t = with_inst_sorts(t, sorts_end, &inst_syms);
        sorted(&mut text);
        [&mut no_tables, &mut lean, &mut without_axioms, &mut without_bodies, &mut facts_only, &mut facts_lean, &mut focused, &mut premised].into_iter().flatten().for_each(sorted);
        let whole = |t: Option<String>| t.map(Text::Whole);
        let query = Query {
            sorts_end,
            inst_syms,
            text: Text::Whole(text),
            lemmas,
            model_defs,
            no_tables: whole(no_tables),
            lean: whole(lean),
            without_axioms: whole(without_axioms),
            without_bodies: whole(without_bodies),
            facts_only: whole(facts_only),
            facts_lean: whole(facts_lean),
            focused: whole(focused),
            premised: whole(premised),
            dropped,
            ill_typed,
            foralls,
            elements: self.elements_left,
            element_arrays: self.element_arrays,
        };
        let shown = Shown { vars: self.shown, strings: self.string_vars, arrays: self.array_vars, cons: self.con_sorts, opened: self.opened, opens: self.opens };
        Ok((query, shown))
    }
}

/// The fact `a` without the memberships of functions it assumes (§7.2):
/// each `forall` that `fun_terms` makes, where it is a fact (not under a
/// negation or in a condition) said true, so what is left is weaker. `None`
/// where it has none.
fn without_members(a: &str) -> Option<String> {
    if !a.contains("(forall ((|all") {
        return None;
    }
    let x = super::parse_sx(a).into_iter().next()?;
    let mut changed = false;
    let x = drop_members(x, &mut changed);
    changed.then(|| super::print_sx(&x))
}

/// A function's membership, as `fun_terms` makes it: `(forall ((|all…| s)
/// …) (! φ :pattern ((select f …))))`.
fn is_membership(x: &Sx) -> bool {
    let Sx::List(items) = x else { return false };
    let [Sx::Atom(q), Sx::List(binds), Sx::List(body)] = &items[..] else { return false };
    let first_bound = matches!(binds.first(), Some(Sx::List(b)) if matches!(b.first(), Some(Sx::Atom(v)) if v.starts_with("|all")));
    let pattern = match &body[..] {
        [Sx::Atom(bang), _, Sx::Atom(k), Sx::List(ps)] => {
            bang == "!" && k == ":pattern" && matches!(&ps[..], [Sx::List(app)] if matches!(app.first(), Some(Sx::Atom(s)) if s == "select"))
        }
        _ => false,
    };
    q == "forall" && first_bound && pattern
}

/// `x`, a fact, with each function's membership said where `x` holds only
/// if it does (a conjunct, a consequence, a branch, a quantifier's body)
/// replaced by `true`.
fn drop_members(x: Sx, changed: &mut bool) -> Sx {
    if is_membership(&x) {
        *changed = true;
        return Sx::Atom("true".into());
    }
    let Sx::List(items) = x else { return x };
    let head = match items.first() {
        Some(Sx::Atom(h)) => h.as_str(),
        _ => return Sx::List(items),
    };
    // The positions of `items` where a fact is said true.
    let n = items.len();
    let positive: Box<dyn Fn(usize) -> bool> = match head {
        "and" => Box::new(|k| k >= 1),
        "=>" => Box::new(move |k| k == n - 1 && k >= 2),
        "ite" => Box::new(|k| k == 2 || k == 3),
        "forall" | "let" => Box::new(|k| k == 2),
        "!" => Box::new(|k| k == 1),
        _ => return Sx::List(items),
    };
    Sx::List(items.into_iter().enumerate().map(|(k, y)| if positive(k) { drop_members(y, changed) } else { y }).collect())
}

/// `t` with a constant of each instance of a parametric datatype (a tuple
/// too) among `inst` it needs, declared after its datatypes (which end at
/// `sorts_end`). Z3 instantiates a parametric datatype at a sort only once
/// the sort is written: its recognizers, fields and constructor at
/// `(Option s)` reached only through another datatype's field (a
/// dictionary's `s -> Option s`) are unknown without it, or ambiguous once
/// two other instances could be meant (`(s, s)` beside `(Int, s)` and
/// `(Bool, s)`, all with a second part of `s`). Qualifying the symbol
/// (`as`) can't help: it names the result's sort, not the argument's, and
/// Z3 has no instance to pick. So each such sort not written before its
/// datatype's first use is declared; the rest of the text is unchanged.
/// Decided on each text Z3 is given, as a lighter one can leave out the
/// line that writes the sort in the full one. A text made from one that
/// already has them (`Query::without_lemmas`) has them decided afresh:
/// those declarations are no uses, and are left out first, so each sort is
/// declared once, as for a text that never had them.
fn with_inst_sorts(t: &str, sorts_end: usize, inst: &[(usize, String, Vec<String>)]) -> String {
    let mut uses = &t[sorts_end..];
    while uses.starts_with("(declare-const |sort#") {
        uses = uses.split_once('\n').map_or("", |(_, rest)| rest);
    }
    let mut written = String::new();
    for (k, r, syms) in inst {
        let first_use = syms.iter().filter_map(|f| uses.find(&format!("({f} "))).min();
        if first_use.is_some_and(|u| uses.find(r.as_str()).is_none_or(|w| w > u)) {
            written += &format!("(declare-const |sort#{k}| {r})\n");
        }
    }
    format!("{}{written}{uses}", &t[..sorts_end])
}

/// `t`, a variant of a query, without the membership predicates among `doms`
/// (each with its axioms) that none of its guards asks about, nor another
/// left in: as the whole query leaves them out (`Builder::query`), where a
/// definition this variant doesn't have was the one to ask. `names` has the
/// predicates a guard may ask about: a type parameter's and a string's too,
/// of which a type's facts say its parts are (an `Array a`'s elements are
/// members of `a`). What is left out is that values are members, so it says
/// less. A bag's stays: a value it
/// counts has its type's facts only by it.
fn unasked_doms(t: &str, doms: &BTreeMap<String, Member>, names: &[&str]) -> Option<String> {
    if doms.is_empty() {
        return None;
    }
    let axioms: HashSet<String> = doms.values().flat_map(|m| &m.axioms).map(|a| format!("(assert {a})\n")).collect();
    let rest: String = t.split_inclusive('\n').filter(|l| !axioms.contains(*l)).collect();
    let free = undecided(&rest, names).0;
    let mut todo: Vec<&str> = names.iter().copied().filter(|p| !free.contains(p) || p.starts_with("|in-#Bag.")).collect();
    let mut asked: HashSet<&str> = HashSet::new();
    while let Some(p) = todo.pop() {
        if asked.insert(p) {
            let its = doms.get(p).map_or(&[][..], |m| &m.axioms);
            todo.extend(doms.iter().filter(|(q, m)| its.iter().any(|a| a.contains(q.as_str())) || m.axioms.iter().any(|a| a.contains(p))).map(|(q, _)| q.as_str()));
        }
    }
    let unasked: HashSet<String> = doms.keys().filter(|p| !asked.contains(p.as_str())).cloned().collect();
    if unasked.is_empty() {
        return None;
    }
    let out: HashSet<String> = unasked.iter().flat_map(|p| &doms[p].axioms).map(|a| format!("(assert {a})\n")).collect();
    let kept: String = t.split_inclusive('\n').filter(|l| !out.contains(*l) && !unasked.iter().any(|d| l.starts_with(&format!("(declare-fun {d} ")))).collect();
    Some(strip_apps(&kept, &unasked))
}

/// `t`, a variant of a query, with each membership predicate that is all it
/// says of a value (`Member::is`) defined as that, in place of its
/// declaration and axioms: Z3 then has no quantified facts to use, and a
/// model it gives is one of the values the types have. Not one of a
/// recursive type, whose definition would use itself; nor one that mentions
/// a function among `computed`, whose definition comes later; nor one Z3
/// finds a fact to use by (in a pattern, which can't have a defined one).
fn defined_doms(t: &str, doms: &BTreeMap<String, Member>, computed: &HashSet<String>) -> Option<String> {
    let mut own: HashSet<String> = HashSet::new();
    let mut open: BTreeMap<&str, &str> = BTreeMap::new();
    for (p, m) in doms {
        let Some(is) = &m.is else { continue };
        let mut names = is.split('|').skip(1).step_by(2);
        // One it mentions that this variant leaves out can't be called true:
        // a guard would then say less.
        if t.contains(&m.decl) && !names.any(|f| computed.contains(f) || (f.starts_with("in-#") && !t.contains(&format!("(declare-fun |{f}| ")))) {
            open.insert(p, is);
        }
    }
    // Those a pattern has, of a fact that isn't their own.
    let axiom_of: HashMap<String, &str> = open.keys().flat_map(|p| doms[*p].axioms.iter().map(move |a| (format!("(assert {a})\n"), *p))).collect();
    for l in t.split_inclusive('\n') {
        let mut rest = l;
        while let Some(k) = rest.find(":pattern (") {
            rest = &rest[k + 9..];
            let pattern = first_term(rest);
            open.retain(|p, _| axiom_of.get(l) == Some(p) || !pattern.contains(p));
        }
    }
    // Each after those it mentions.
    let mut defs = String::new();
    while let Some(p) = open.iter().find(|(_, is)| {
        let body = is.split_once(") Bool ").map_or(**is, |b| b.1);
        !open.keys().any(|q| body.contains(q))
    }).map(|(p, _)| *p) {
        defs += open.remove(p)?;
        defs += "\n";
        own.insert(p.to_string());
    }
    if own.is_empty() {
        return None;
    }
    let out: HashSet<String> = own.iter().flat_map(|p| doms[p].axioms.iter().map(|a| format!("(assert {a})\n")).chain([format!("{}\n", doms[p].decl)])).collect();
    let mut kept = String::with_capacity(t.len() + defs.len());
    // After the last declaration of a function before the first definition.
    let lines: Vec<&str> = t.split_inclusive('\n').collect();
    let first = lines.iter().position(|l| l.starts_with("(declare-fun")).unwrap_or(0);
    let ends = |l: &&str| l.starts_with("(define-fun") || l.starts_with("(assert") || l.starts_with("(declare-const");
    let end = lines[first..].iter().position(ends).map_or(lines.len(), |k| first + k);
    for (k, l) in lines.iter().enumerate() {
        if k == end {
            kept += &defs;
        }
        if !out.contains(*l) {
            kept += l;
        }
    }
    Some(kept)
}

/// `t` without the membership predicates among `doms` that decide nothing in
/// it: with those true of everything, each formula is true, or says no more
/// than it did. Then a model of `t` is one of the text without them, and one
/// of that is one of `t`, so the answer is the same. A predicate that no
/// guard asks about is one, with what its axioms say of its parts: Z3 can't
/// build a model of quantified facts it could do without. `None` where every
/// one decides something.
fn unguarded_doms(t: &str, doms: &[&str]) -> Option<String> {
    if doms.is_empty() {
        return None;
    }
    let (free, truths) = undecided(t, doms);
    if free.is_empty() {
        return None;
    }
    let unused: HashSet<String> = free.iter().map(|d| d.to_string()).collect();
    let mut kept = String::with_capacity(t.len());
    for (k, l) in t.split_inclusive('\n').enumerate() {
        if unused.iter().any(|d| l.starts_with(&format!("(declare-fun {d} "))) {
            continue;
        }
        if truths.contains(&k) {
            // A fact named for the unsat core keeps its name.
            if let Some(n) = l.rfind(" :named |") {
                kept += &format!("(assert (! true{}", &l[n..]);
            }
            continue;
        }
        kept += l;
    }
    Some(strip_apps(&kept, &unused))
}

/// The predicates among `doms` that decide nothing in `t` (`unguarded_doms`),
/// and the lines of it that are true with those true of everything.
fn undecided<'d>(t: &str, doms: &[&'d str]) -> (HashSet<&'d str>, HashSet<usize>) {
    let goal = t.rfind("\n(assert (not ").map_or(t.len(), |k| k + 1);
    let mut free: HashSet<&'d str> = doms.iter().copied().collect();
    let mut formulas: Vec<(usize, Sx)> = Vec::new();
    let mut at = 0;
    for (k, line) in t.split_inclusive('\n').enumerate() {
        let start = at;
        at += line.len();
        if !doms.iter().any(|d| line.contains(d)) || line.starts_with("(declare-fun ") {
            continue;
        }
        let formula = if line.starts_with("(assert ") && start < goal { super::parse_sx(line).pop() } else { None };
        match formula {
            Some(Sx::List(mut x)) if x.len() == 2 => formulas.push((k, x.swap_remove(1))),
            // The goal, or a definition: true or false of a value, it is used.
            _ => free.retain(|d| !line.contains(d)),
        }
    }
    let mut truths: HashSet<usize>;
    loop {
        truths = HashSet::new();
        let mut asked = Vec::new();
        for (k, x) in &formulas {
            let from = asked.len();
            if where_all_members(x, Some(true), &free, &mut asked) == Some(true) {
                asked.truncate(from);
                truths.insert(*k);
            }
        }
        let before = free.len();
        for d in asked {
            free.remove(d.as_str());
        }
        if free.len() == before {
            break;
        }
    }
    (free, truths)
}

/// The value of formula `x`, where it is known once the predicates `free` are
/// true of everything. Where that makes it say more than it did (`pos`: it
/// is asserted, denied, or either), those that do go in `asked`.
fn where_all_members(x: &Sx, pos: Option<bool>, free: &HashSet<&str>, asked: &mut Vec<String>) -> Option<bool> {
    let items = match x {
        Sx::Atom(a) => {
            return match a.as_str() {
                "true" => Some(true),
                "false" => Some(false),
                _ => None,
            }
        }
        Sx::List(items) => items,
    };
    let from = asked.len();
    let head = if let Some(Sx::Atom(h)) = items.first() { h.as_str() } else { "" };
    let args = items.get(1..).unwrap_or_default();
    if free.contains(head) {
        if pos != Some(true) {
            asked.push(head.to_string());
        }
        return Some(true);
    }
    let not = pos.map(|p| !p);
    let value = match (head, args) {
        ("and", _) => {
            let vs: Vec<_> = args.iter().map(|a| where_all_members(a, pos, free, asked)).collect();
            if vs.contains(&Some(false)) { Some(false) } else { vs.iter().all(|v| *v == Some(true)).then_some(true) }
        }
        ("or", _) => {
            let vs: Vec<_> = args.iter().map(|a| where_all_members(a, pos, free, asked)).collect();
            if vs.contains(&Some(true)) { Some(true) } else { vs.iter().all(|v| *v == Some(false)).then_some(false) }
        }
        ("=>", [ps @ .., c]) => {
            let vs: Vec<_> = ps.iter().map(|a| where_all_members(a, not, free, asked)).collect();
            let c = where_all_members(c, pos, free, asked);
            if c == Some(true) || vs.contains(&Some(false)) {
                Some(true)
            } else {
                (c == Some(false) && vs.iter().all(|v| *v == Some(true))).then_some(false)
            }
        }
        ("not", [a]) => where_all_members(a, not, free, asked).map(|v| !v),
        ("ite", [c, a, b]) => {
            let c = where_all_members(c, None, free, asked);
            let (a, b) = (where_all_members(a, pos, free, asked), where_all_members(b, pos, free, asked));
            match c {
                Some(true) => a,
                Some(false) => b,
                None => a.filter(|_| a == b),
            }
        }
        ("forall" | "exists", [_, a]) => where_all_members(a, pos, free, asked),
        // A pattern needs the predicates it has, and a name is none.
        ("!", [a, rest @ ..]) => {
            let v = where_all_members(a, pos, free, asked);
            for r in rest {
                where_all_members(r, None, free, asked);
            }
            v
        }
        _ => {
            for a in items {
                where_all_members(a, None, free, asked);
            }
            None
        }
    };
    // What says nothing where it is says no more than it did.
    if value.is_some() && value == pos {
        asked.truncate(from);
    }
    value
}

/// `t` with each application of one of `names`, `(p x)`, as `true`: a
/// fact left out. Quoted symbols and strings are skipped whole, as they
/// may hold parentheses.
fn strip_apps(t: &str, names: &HashSet<String>) -> String {
    let b = t.as_bytes();
    let mut out = String::with_capacity(t.len());
    let mut i = 0;
    let mut copied = 0;
    while i < b.len() {
        match b[i] {
            b'|' => i += t[i + 1..].find('|').map_or(b.len() - i, |k| k + 2),
            b'"' => {
                i += 1;
                while i < b.len() {
                    if b[i] == b'"' {
                        if b.get(i + 1) == Some(&b'"') {
                            i += 2;
                            continue;
                        }
                        break;
                    }
                    i += 1;
                }
                i += 1;
            }
            b'(' if t[i + 1..].starts_with("|in-#") => {
                let end = t[i + 2..].find('|').map_or(b.len(), |k| i + 3 + k);
                if !names.contains(&t[i + 1..end]) {
                    i += 1;
                    continue;
                }
                // The application's end.
                let mut depth = 0;
                let mut j = i;
                while j < b.len() {
                    match b[j] {
                        b'|' => {
                            j += t[j + 1..].find('|').map_or(b.len() - j, |k| k + 2);
                            continue;
                        }
                        b'(' => depth += 1,
                        b')' => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                    j += 1;
                }
                out += &t[copied..i];
                out += "true";
                i = j + 1;
                copied = i;
            }
            _ => i += 1,
        }
    }
    out += &t[copied.min(t.len())..];
    out
}

/// A dictionary an instance builds, `d a…` (its head a definition): the
/// same application to the variables of an environment of its arguments
/// alone (`d #m-1 … #0`), and their number.
fn dict_over_vars(t: &Tm) -> Option<(Tm, usize)> {
    let mut apps = Vec::new();
    let mut h = t;
    while let Tm::App(f, _, i, m, _) = h {
        apps.push((*i, *m));
        h = f;
    }
    if !matches!(h, Tm::Def(_)) {
        return None;
    }
    apps.reverse();
    let n = apps.len();
    let mut out_ = h.clone();
    for (j, (i, m)) in apps.into_iter().enumerate() {
        out_ = Tm::App(Rc::new(out_), Rc::new(Tm::Var(n - 1 - j)), i, m, crate::core::Pos::NONE);
    }
    Some((out_, n))
}

/// No variable of `t` reaches outside `depth` enclosing binders.
/// Does variable `i` occur in `t`?
fn occurs(t: &Tm, i: usize) -> bool {
    match t {
        Tm::Var(j) => *j == i,
        _ => t.any_sub(|x, n| occurs(x, i + n)),
    }
}

fn closed(t: &Tm, depth: usize) -> bool {
    match t {
        Tm::Var(i) => *i < depth,
        Tm::Meta(_) | Tm::Error => false,
        _ => t.all_sub(|x, n| closed(x, depth + n)),
    }
}

/// `abstract_args`'s call, its pattern, and its variables with their sorts.
type Abstracted = (PostUse, String, Vec<(String, Sort)>);

/// The gathered call `p`, whose term is `app`, with each argument Z3 can't
/// take in a pattern (`pattern_term`) a variable of the fact about it, the
/// binder `mark`'s from `first` on: the call as a pattern, and the variables
/// with their sorts. None if `app` isn't a call of the program's own
/// function, or an argument isn't one of the call's.
fn abstract_args(mut p: PostUse, app: &str, mark: &str, first: usize) -> Option<Abstracted> {
    let Some(Sx::List(mut items)) = super::parse_sx(app).pop() else { return None };
    if !matches!(items.first(), Some(Sx::Atom(h)) if h.starts_with('|')) {
        return None;
    }
    let last = p.env.len().checked_sub(1)?;
    let mut vars: Vec<(String, Sort)> = Vec::new();
    for item in items.iter_mut().skip(1) {
        let text = super::print_sx(item);
        if pattern_term(&text) {
            continue;
        }
        let z = format!("|lam{mark}.{}|", first + vars.len());
        let mut sort = None;
        for e in &mut p.env[..last] {
            if let Ent::Term(t, s) = e {
                if super::parse_sx(t).pop().as_ref() == Some(&*item) {
                    sort = Some(s.clone());
                    *e = Ent::Term(z.clone(), s.clone());
                }
            }
        }
        vars.push((z.clone(), sort?));
        *item = Sx::Atom(z);
    }
    let pattern = super::print_sx(&Sx::List(items));
    let s = match &p.env[last] {
        Ent::Term(_, s) => s.clone(),
        _ => return None,
    };
    p.env[last] = Ent::Term(pattern.clone(), s);
    Some((p, pattern, vars))
}

/// A part of a pattern Z3 can't have, made a variable of the fact
/// (`pattern_of`): the variable, its sort, and the part, all as text.
type PatternPart = (String, String, String);

/// The variable `var(k)` standing for the part `u` (of sort `sort`) in a
/// pattern: the one `parts` gives it already, or a new one.
fn pattern_var(u: &Sx, sort: String, var: &dyn Fn(usize) -> String, parts: &mut Vec<PatternPart>) -> Sx {
    let text = super::print_sx(u);
    if let Some(p) = parts.iter().find(|p| p.2 == text) {
        return Sx::Atom(p.0.clone());
    }
    let z = var(parts.len());
    parts.push((z.clone(), sort, text));
    Sx::Atom(z)
}

/// The operators Z3 refuses in a pattern, anywhere in it (a lambda's body
/// too): it warns and drops the pattern (`pattern_validator`).
const PATTERN_REFUSED: [&str; 7] = ["ite", "and", "or", "not", "=>", "xor", "distinct"];

/// Whether Z3 takes `x` in a pattern: no operator of `PATTERN_REFUSED`.
fn patternable(x: &Sx) -> bool {
    match x {
        Sx::Atom(_) => true,
        Sx::List(items) => !matches!(items.first(), Some(Sx::Atom(h)) if PATTERN_REFUSED.contains(&h.as_str())) && items.iter().all(patternable),
    }
}

/// Whether `t` can be a quantifier's pattern: applications of the program's
/// own symbols (`|…|`: functions, constructors, selectors, locals) and
/// `select` only. Z3 refuses interpreted operators there (`not`, `ite`,
/// arithmetic), as a call's result over `a - b` would have.
fn pattern_term(t: &str) -> bool {
    let mut quoted = false;
    let b = t.as_bytes();
    for (i, &c) in b.iter().enumerate() {
        match c {
            b'|' => quoted = !quoted,
            b'(' if !quoted => {
                let rest = &t[i + 1..];
                if !(rest.starts_with('|') || rest.starts_with("select ")) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn smt_bytes(b: &[u8]) -> String {
    smt_ints(&b.iter().map(|&x| u32::from(x)).collect::<Vec<_>>())
}

/// `CHARS`, of which nothing is known.
fn chars_decl() -> String {
    format!("(declare-fun {CHARS} ({STR}) Int)\n")
}

/// `t` with strings' lengths said as `seq.len` (`CHARS`).
fn counted(t: String) -> String {
    if t.contains(CHARS) { t.replace(CHARS, "seq.len") } else { t }
}

/// Whether the fact `a` says only that a string's length isn't negative,
/// which `seq.len` says itself.
fn is_count(a: &str) -> bool {
    fn says(x: &Sx) -> bool {
        let Sx::List(items) = x else { return false };
        match &items[..] {
            [Sx::Atom(f), _, then] if f == "=>" => says(then),
            [Sx::Atom(f), Sx::List(n), Sx::Atom(zero)] => f == ">=" && zero == "0" && matches!(n.first(), Some(Sx::Atom(c)) if c == CHARS),
            _ => false,
        }
    }
    a.contains(CHARS) && super::parse_sx(a).iter().all(says)
}

fn smt_ints(b: &[u32]) -> String {
    if b.is_empty() {
        return "(as seq.empty (Seq Int))".into();
    }
    let units: Vec<String> = b.iter().map(|x| format!("(seq.unit {x})")).collect();
    if units.len() == 1 {
        units[0].clone()
    } else {
        format!("(seq.++ {})", units.join(" "))
    }
}

/// Is a value `Nat`-typed? (for `only_if_nat` obligations)
pub fn is_nat(e: &Elab, ty: &Val) -> bool {
    crate::core::is_nat(&e.g, ty)
}

/// `t` under the conditions `guards`.
/// The definitions `t` names.
fn def_refs(t: &Tm, out: &mut Vec<DefId>) {
    if let Tm::Def(d) = t {
        if !out.contains(d) {
            out.push(*d);
        }
    }
    t.any_sub(|x, _| {
        def_refs(x, out);
        false
    });
}

/// `xs` without repeats, in order.
fn dedup(xs: &mut Vec<String>) {
    let mut seen = HashSet::new();
    xs.retain(|x| seen.insert(x.clone()));
}

fn implies(guards: &[String], t: String) -> String {
    match guards {
        [] => t,
        [g] => format!("(=> {g} {t})"),
        _ => format!("(=> (and {}) {t})", guards.join(" ")),
    }
}

/// A connective of `Bool`s, as a `Case` (`Builder::connective`).
#[derive(Clone, Copy)]
enum Conn {
    And,
    Or,
    Implies,
}

impl Conn {
    /// Where the second operand is reached, the first being `a`.
    fn then(self, a: &str) -> String {
        match self {
            Conn::And | Conn::Implies => a.to_string(),
            Conn::Or => format!("(not {a})"),
        }
    }

    fn said(self, a: &str, b: &str) -> String {
        let op = match self {
            Conn::And => "and",
            Conn::Or => "or",
            Conn::Implies => "=>",
        };
        format!("({op} {a} {b})")
    }
}

/// `goals` where `pres` hold. `None` if there are none.
fn implied(mut pres: Vec<String>, mut goals: Vec<String>) -> Option<String> {
    dedup(&mut pres);
    dedup(&mut goals);
    let goal = match goals.len() {
        0 => return None,
        1 => goals.remove(0),
        _ => format!("(and {})", goals.join(" ")),
    };
    Some(implies(&pres, goal))
}

/// The number of variables of a `forall`'s Π.
fn pis(t: &Tm) -> usize {
    match t {
        Tm::Pi(_, _, _, _, b, _) => 1 + pis(b),
        _ => 0,
    }
}

/// The Π of a `forall` whose conclusion is another, under any premises, as
/// one over the variables of both: `forall x : p, forall y : q` is
/// `forall x y : p implies q`. `None` where its conclusion isn't one.
pub fn merged(wk: &crate::core::WellKnown, pi: &Tm) -> Option<Tm> {
    /// The `forall` `t` concludes: its Π.
    fn concluded<'t>(wk: &crate::core::WellKnown, t: &'t Tm) -> Option<&'t Tm> {
        match t {
            Tm::PrimApp(Prim::Forall(_), a, _) => a.first(),
            _ => match connective(wk, t) {
                Some((Conn::Implies, _, b)) => concluded(wk, b),
                _ => None,
            },
        }
    }
    /// `t` with `new` in place of the `forall` it concludes.
    fn conclude(wk: &crate::core::WellKnown, t: &Tm, new: Tm) -> Tm {
        let Tm::Case(s, c) = t else { return new };
        let branches = c.branches.iter().map(|(k, n, b)| (*k, *n, if Some(*k) == wk.true_con { conclude(wk, b, new.clone()) } else { b.clone() })).collect();
        Tm::Case(s.clone(), Rc::new(crate::core::CaseTm { branches, lits: Vec::new(), default: None, moot: Vec::new(), arms: c.arms.clone(), names: c.names.clone() }))
    }
    /// `body`, under the variables of the `forall` it concludes.
    fn under(wk: &crate::core::WellKnown, inner: &Tm, body: &Tm) -> Tm {
        match inner {
            Tm::Pi(x, m, i, a, b, o) => Tm::Pi(x.clone(), *m, *i, a.clone(), Rc::new(under(wk, b, &crate::core::shift(body, 1, 0))), *o),
            _ => conclude(wk, body, inner.clone()),
        }
    }
    if let Tm::Pi(x, m, i, a, b, o) = pi {
        return Some(Tm::Pi(x.clone(), *m, *i, a.clone(), Rc::new(merged(wk, b)?), *o));
    }
    let inner = concluded(wk, pi)?;
    let inner = merged(wk, inner).unwrap_or_else(|| inner.clone());
    Some(under(wk, &inner, pi))
}

/// Where Z3 uses a fact about every value of `names` (`promised`): at each
/// smallest read of `call` in `body` that has all of them, or, where none
/// has, at the smallest reads that have them all together. A read applies a
/// function, an index or a field to `call`, or to a read of it, and to the
/// variables: never an operator Z3 interprets, which no trigger matches. No
/// set where a variable is in no read: E0289 at the signature
/// (`Elab::check_promises`, which asks the same of its terms).
fn reads(body: &str, names: &[String], call: &str) -> Vec<Vec<Sx>> {
    const INTERPRETED: [&str; 20] =
        ["=", "<", "<=", ">", ">=", "+", "-", "*", "div", "mod", "ite", "and", "or", "not", "=>", "xor", "distinct", "seq.++", "seq.unit", "seq.extract"];
    fn vars(x: &Sx, names: &[String], out: &mut BTreeSet<String>) {
        match x {
            Sx::Atom(a) if names.contains(a) => {
                out.insert(a.clone());
            }
            Sx::Atom(_) => {}
            Sx::List(items) => items.iter().for_each(|y| vars(y, names, out)),
        }
    }
    fn vars_of(x: &Sx, names: &[String]) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        vars(x, names, &mut out);
        out
    }
    // A part with no variable (an argument of the call) is a term like any
    // other, whatever its operator.
    fn matched(x: &Sx, names: &[String]) -> bool {
        match x {
            Sx::List(items) if !vars_of(x, names).is_empty() => {
                !is_binder(items) && !matches!(items.first(), Some(Sx::Atom(h)) if INTERPRETED.contains(&h.as_str())) && items.iter().all(|y| matched(y, names))
            }
            _ => true,
        }
    }
    fn within(x: &Sx, y: &Sx) -> bool {
        x == y || matches!(y, Sx::List(items) if items.iter().any(|z| within(x, z)))
    }
    fn go(x: &Sx, names: &[String], call: &Sx, out: &mut Vec<(Sx, BTreeSet<String>)>) {
        let Sx::List(items) = x else { return };
        if is_binder(items) || x == call {
            return;
        }
        items.iter().for_each(|y| go(y, names, call, out));
        let vs = vars_of(x, names);
        if !vs.is_empty() && matched(x, names) && within(call, x) && !out.iter().any(|(y, _)| y == x) {
            out.push((x.clone(), vs));
        }
    }
    let Some(call) = super::parse_sx(call).pop() else { return Vec::new() };
    let mut all = Vec::new();
    for x in super::parse_sx(body) {
        go(&x, names, &call, &mut all);
    }
    // The smallest with the variables it has: `r[i]`, not `f r[i]`.
    let small: Vec<&(Sx, BTreeSet<String>)> = all.iter().filter(|(x, v)| !all.iter().any(|(y, w)| y != x && w == v && within(y, x))).collect();
    let whole: Vec<Vec<Sx>> = small.iter().filter(|(_, v)| v.len() == names.len()).map(|(x, _)| vec![x.clone()]).collect();
    if !whole.is_empty() {
        return whole;
    }
    let mut had = BTreeSet::new();
    let mut set = Vec::new();
    for (x, v) in small {
        if !v.is_subset(&had) {
            had.extend(v.iter().cloned());
            set.push(x.clone());
        }
    }
    if had.len() == names.len() { vec![set] } else { Vec::new() }
}

fn has_forall(t: &Tm) -> bool {
    matches!(t, Tm::PrimApp(Prim::Forall(_), _, _)) || t.any_sub(|x, _| has_forall(x))
}

/// `a and b`, `a or b` and `a implies b` (a `Case` on a `Bool` with a
/// literal branch): which, and `a` and `b`.
fn connective<'t>(wk: &crate::core::WellKnown, t: &'t Tm) -> Option<(Conn, &'t Tm, &'t Tm)> {
    let Tm::Case(s, c) = t else { return None };
    if c.branches.len() != 2 || !c.lits.is_empty() || c.default.is_some() {
        return None;
    }
    let br = |k: Option<ConId>| c.branches.iter().find(|b| Some(b.0) == k).map(|b| &b.2);
    let (tb, fb) = (br(wk.true_con)?, br(wk.false_con)?);
    let lit = |x: &Tm| match x {
        Tm::ConApp(k, a) if a.is_empty() => Some(Some(*k) == wk.true_con),
        _ => None,
    };
    match (lit(tb), lit(fb)) {
        (_, Some(false)) => Some((Conn::And, s, tb)),
        (_, Some(true)) => Some((Conn::Implies, s, tb)),
        (Some(true), _) => Some((Conn::Or, s, fb)),
        _ => None,
    }
}

/// The variables of each `forall` in a positive place of the goal `t`
/// (the goal, under `and` or `or`, after `implies`), which it is proved at
/// fresh values of (`goal_at_fresh`, in its order): each name, and where it
/// is bound if in `module`'s source.
pub fn goal_vars(wk: &crate::core::WellKnown, module: &str, t: &Tm, out: &mut Vec<(crate::core::Name, Option<u32>)>) {
    if let Tm::PrimApp(Prim::Forall(bound), a, _) = t {
        if let [pi] = a.as_slice() {
            let mut pt = pi;
            let mut k = 0;
            while let Tm::Pi(x, _, _, _, b, _) = pt {
                out.push((x.clone(), bound.at(module, k)));
                k += 1;
                pt = b;
            }
            // One it concludes is proved with it (`merged`).
            while let Some((Conn::Implies, _, b)) = connective(wk, pt) {
                pt = b;
            }
            if matches!(pt, Tm::PrimApp(Prim::Forall(_), ..)) {
                goal_vars(wk, module, pt, out);
            }
            return;
        }
    }
    if has_forall(t) {
        if let Some((conn, a, b)) = connective(wk, t) {
            goal_vars(wk, module, b, out);
            if !matches!(conn, Conn::Implies) {
                goal_vars(wk, module, a, out);
            }
        }
    }
}

/// The elements of `array.from [x, y, …]`, if `t` is that.
fn array_literal(e: &Elab, t: &Tm) -> Option<Vec<Tm>> {
    let (head, args) = t.spine();
    let Tm::Def(d) = head else { return None };
    let info = &e.g.defs[d.0 as usize];
    if &*info.module != "std.collection.array" || &*info.name != "from" {
        return None;
    }
    let mut list: &Tm = args.last()?;
    let mut out = Vec::new();
    loop {
        match list {
            Tm::ConApp(c, xs) => {
                let name = &e.g.cons[c.0 as usize].name;
                match (&**name, xs.len()) {
                    ("Nil", _) => return Some(out),
                    ("Cons", n) if n >= 2 => {
                        if !closed(&xs[n - 2], 0) {
                            return None;
                        }
                        out.push(xs[n - 2].clone());
                        list = &xs[n - 1];
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
}

/// How many term nodes make a constant large (#640 g).
const LARGE_CONSTANT: usize = 1000;

/// The number of nodes in `t`, counted up to `cap`.
fn tm_size(t: &Tm, cap: usize) -> usize {
    let mut n = 0;
    let mut stack = vec![t];
    while let Some(t) = stack.pop() {
        n += 1;
        if n >= cap {
            return n;
        }
        match t {
            Tm::App(a, b, ..) | Tm::Pi(_, _, _, a, b, _) => {
                stack.push(a);
                stack.push(b);
            }
            Tm::Lam(_, _, _, b) | Tm::Field(b, _, _, _) => stack.push(b),
            Tm::Let(_, _, a, b, c) => {
                stack.push(a);
                stack.push(b);
                stack.push(c);
            }
            Tm::ConApp(_, v) | Tm::TyConApp(_, v) | Tm::PrimApp(_, v, _) => stack.extend(v.iter()),
            Tm::Case(s, c) => {
                stack.push(s);
                stack.extend(c.branches.iter().map(|b| &b.2));
                stack.extend(c.lits.iter().map(|b| &b.1));
                stack.extend(c.default.iter());
            }
            _ => {}
        }
    }
    n
}

/// An integer in SMT-LIB, where a negative number is `(- n)`.
fn smt_int(n: impl Into<num_bigint::BigInt>) -> String {
    let n: num_bigint::BigInt = n.into();
    match n.sign() {
        num_bigint::Sign::Minus => format!("(- {})", n.magnitude()),
        _ => n.to_string(),
    }
}

/// `h` (a `match` or a `let`) applied to `args`, with the arguments pushed
/// into it: each arm's body (the `let`'s) applied to them, shifted past the
/// variables the arm binds. Arms that are themselves a `match` or a `let`
/// take them in turn when translated.
fn push_app(h: &Tm, args: &[(Tm, Mult)]) -> Tm {
    let apply = |body: &Tm, by: usize| {
        // An arm the type checker reported an error in stays one.
        if matches!(body, Tm::Error) {
            return Tm::Error;
        }
        let mut app = body.clone();
        for (a, m) in args {
            let icit = if *m == Mult::Zero { crate::core::Icit::Impl } else { crate::core::Icit::Expl };
            app = Tm::App(Rc::new(app), Rc::new(crate::core::shift(a, by, 0)), icit, *m, crate::core::Pos::NONE);
        }
        app
    };
    match h {
        Tm::Case(s, c) => Tm::Case(
            s.clone(),
            Rc::new(CaseTm {
                branches: c.branches.iter().map(|(con, n, b)| (*con, *n, apply(b, *n))).collect(),
                lits: c.lits.iter().map(|(l, b)| (l.clone(), apply(b, 0))).collect(),
                default: c.default.as_ref().map(|d| apply(d, 0)),
                moot: Vec::new(),
                // The same arms, where they were.
                arms: c.arms.clone(),
                names: c.names.clone(),
            }),
        ),
        Tm::Let(x, m, ty, v, b) => Tm::Let(x.clone(), *m, ty.clone(), v.clone(), Rc::new(apply(b, 1))),
        _ => apply(h, 0),
    }
}

#[cfg(test)]
mod tests {
    use super::{defined_doms, unasked_doms, unguarded_doms, Member};
    use std::collections::{BTreeMap, HashSet};

    const P: &str = "|in-#Array.0123456789abcdef|";

    fn query(facts: &[&str]) -> String {
        let mut t = format!("(declare-fun {P} ((Seq Int)) Bool)\n");
        for f in facts {
            t += &format!("(assert {f})\n");
        }
        t + "(assert (not (= x y)))\n(check-sat)\n"
    }

    #[test]
    fn positive_ground_facts_are_left_out() {
        let t = query(&[&format!("({P} xs)"), &format!("(=> c (and ({P} ys) d))")]);
        let out = unguarded_doms(&t, &[P]).expect("left out");
        assert_eq!(out, "(assert (=> c (and true d)))\n(assert (not (= x y)))\n(check-sat)\n");
    }

    const Q: &str = "|in-#Low.0123456789abcdef|";

    /// `Low`, a record whose field is positive, and whose other field is an
    /// array: two predicates, the first defined by the second.
    fn low() -> BTreeMap<String, Member> {
        let decl = |p: &str, s: &str| format!("(declare-fun {p} ({s}) Bool)");
        let low = Member {
            decl: decl(Q, "Low"),
            axioms: vec![format!("(forall ((|dom.x| Low)) (! (=> ({Q} |dom.x|) (and (> (n |dom.x|) 0) ({P} (xs |dom.x|)))) :pattern (({Q} |dom.x|))))")],
            is: Some(format!("(define-fun {Q} ((|dom.x| Low)) Bool (and (> (n |dom.x|) 0) ({P} (xs |dom.x|))))")),
        };
        let array = Member { decl: decl(P, "(Seq Int)"), axioms: vec![format!("(forall ((|dom.x| (Seq Int))) (! (=> ({P} |dom.x|) (>= (seq.nth |dom.x| 0) 0)) :pattern (({P} |dom.x|))))")], is: None };
        BTreeMap::from([(Q.to_string(), low), (P.to_string(), array)])
    }

    fn text(doms: &BTreeMap<String, Member>, without: &[&str], facts: &[String]) -> String {
        let kept = || doms.iter().filter(|(p, _)| !without.contains(&p.as_str())).map(|(_, m)| m);
        let mut t: String = kept().map(|m| format!("{}\n", m.decl)).collect();
        t += &kept().flat_map(|m| &m.axioms).chain(facts).map(|f| format!("(assert {f})\n")).collect::<String>();
        t + "(assert (not (= x y)))\n(check-sat)\n"
    }

    #[test]
    fn a_predicate_no_guard_asks_about_is_left_out_with_its_axioms() {
        let doms = low();
        let names = [P, Q, "|in-#a#0|"];
        let out = unasked_doms(&text(&doms, &[], &[format!("({Q} v)")]), &doms, &names).expect("left out");
        assert_eq!(out, "(assert true)\n(assert (not (= x y)))\n(check-sat)\n");
        // A guard asks about one, and so about what it says of its parts.
        let guarded = text(&doms, &[], &[format!("({Q} v)"), format!("(=> ({Q} v) d)")]);
        assert!(unasked_doms(&guarded, &doms, &names).is_none());
        // A guard about a type parameter asks about the types whose parts
        // are members of it.
        let elements = Member { decl: format!("(declare-fun {P} ((Seq a)) Bool)"), axioms: vec![format!("(forall ((|dom.x| (Seq a))) (! (=> ({P} |dom.x|) (|in-#a#0| (seq.nth |dom.x| 0))) :pattern (({P} |dom.x|))))")], is: None };
        let doms = BTreeMap::from([(P.to_string(), elements)]);
        let t = text(&doms, &[], &[format!("({P} xs)"), "(=> (|in-#a#0| y) d)".to_string()]);
        assert!(unasked_doms(&t, &doms, &names).is_none());
    }

    #[test]
    fn a_predicate_that_is_all_it_says_is_defined() {
        let doms = low();
        let guard = format!("(=> ({Q} v) d)");
        let out = defined_doms(&text(&doms, &[], std::slice::from_ref(&guard)), &doms, &HashSet::new()).expect("defined");
        let (low, array) = (&doms[Q], &doms[P]);
        assert_eq!(out, format!("{}\n{}\n(assert {})\n(assert {guard})\n(assert (not (= x y)))\n(check-sat)\n", array.decl, low.is.as_deref().unwrap(), array.axioms[0]));
        // Not where a predicate it mentions is left out: with that called
        // true, the guard would hold of more.
        assert!(defined_doms(&text(&doms, &[P], std::slice::from_ref(&guard)), &doms, &HashSet::new()).is_none());
        // Nor where another fact is used by it.
        let used = format!("(forall ((v Low)) (! (=> ({Q} v) d) :pattern (({Q} v))))");
        assert!(defined_doms(&text(&doms, &[], &[used]), &doms, &HashSet::new()).is_none());
    }

    #[test]
    fn a_guard_keeps_it() {
        for f in [format!("(=> ({P} xs) d)"), format!("(not ({P} xs))"), format!("(ite ({P} xs) a b)"), format!("(forall ((v (Seq Int))) (! (=> ({P} v) d) :pattern ((f v))))")] {
            let t = query(&[&format!("({P} ys)"), &f]);
            assert!(unguarded_doms(&t, &[P]).is_none(), "{f}");
        }
        let goal = format!("(declare-fun {P} ((Seq Int)) Bool)\n(assert ({P} ys))\n(assert (not ({P} ys)))\n(check-sat)\n");
        assert!(unguarded_doms(&goal, &[P]).is_none());
    }

    /// A text that already declares its instances' sorts, given to
    /// `with_inst_sorts` again with a line changed: each sort is declared
    /// once, as for the changed text given once. The declarations already
    /// there are no uses: each writes `(|Pair| `, the first use of every
    /// instance of `Pair`.
    #[test]
    fn instance_sorts_are_declared_once_however_often_decided() {
        let sorts = "(declare-datatypes ((|Pair| 2)) ((par (A B) ((|Pair| (|fst| A) (|snd| B))))))\n";
        let inst = [(2, "(|Pair| Int Bool)".to_string(), vec!["|Pair|".to_string()]), (4, "(|Pair| Bool Int)".to_string(), vec!["|Pair|".to_string()])];
        let decide = |t: &str| super::with_inst_sorts(t, sorts.len(), &inst);
        let declared = |t: &str, k: usize| t.matches(&format!("(declare-const |sort#{k}| ")).count();
        let body = "(assert (= x (|Pair| 1 true)))\n(assert (= y (|Pair| false 2)))\n(check-sat)\n";
        let once = decide(&format!("{sorts}{body}"));
        assert_eq!((declared(&once, 2), declared(&once, 4)), (1, 1), "{once}");
        assert_eq!(decide(&once), once);
        // A line taken out after the sorts were decided: decided again, the
        // text is as if it never had it.
        let without = once.replace("(assert (= y (|Pair| false 2)))\n", "(assert (= y (|snd| x)))\n");
        let again = decide(&without);
        assert_eq!(again, decide(&format!("{sorts}{}", body.replace("(assert (= y (|Pair| false 2)))\n", "(assert (= y (|snd| x)))\n"))));
        assert_eq!((declared(&again, 2), declared(&again, 4)), (1, 1), "{again}");
    }
}
