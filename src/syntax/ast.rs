//! Surface AST (§9.2). Names are not yet resolved; `json.parse` is a
//! `Field` on `Var("json")` until name resolution decides it is qualified.

use super::token::Op;
use crate::source::Span;

#[derive(Clone, Debug)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Module {
    pub name: Option<QName>,
    pub imports: Imports,
    pub decls: Vec<Decl>,
    /// It has a template (#132): `std.string`, which declares the classes
    /// templates are built through, is loaded for it.
    pub templates: bool,
}

/// A module's imports: those read, which it stands for as a list, and what
/// those with syntax errors may bring besides.
#[derive(Clone, Debug, Default)]
pub struct Imports {
    pub read: Vec<Import>,
    pub unread: Unread,
}

impl std::ops::Deref for Imports {
    type Target = Vec<Import>;
    fn deref(&self) -> &Vec<Import> {
        &self.read
    }
}

impl std::ops::DerefMut for Imports {
    fn deref_mut(&mut self) -> &mut Vec<Import> {
        &mut self.read
    }
}

impl<'a> IntoIterator for &'a Imports {
    type Item = &'a Import;
    type IntoIter = std::slice::Iter<'a, Import>;
    fn into_iter(self) -> Self::IntoIter {
        self.read.iter()
    }
}

/// What imports with syntax errors may bring besides what is read of them
/// (§12 *Errors that follow from an error*).
#[derive(Clone, Debug, Default)]
pub struct Unread {
    /// The names written where they aren't read, each of which may be a
    /// name or a qualifier they bring.
    pub names: Vec<String>,
    /// They may bring any name: one isn't written (`x as` and nothing), or
    /// the list is cut off and its module isn't read.
    pub any_name: bool,
    /// They may bring any qualifier: it isn't written (`import geo.`).
    pub any_qualifier: bool,
}

#[derive(Clone, Debug)]
pub struct QName {
    pub parts: Vec<Ident>,
    pub span: Span,
}

impl QName {
    pub fn dotted(&self) -> String {
        self.parts.iter().map(|p| p.name.as_str()).collect::<Vec<_>>().join(".")
    }
}

#[derive(Clone, Debug)]
pub struct Import {
    pub path: QName,
    /// The names it lists: exactly what it brings in (§6 rule 15).
    pub items: Option<Vec<ImportItem>>,
    /// Its list has a syntax error: it may bring any name of the module's.
    pub unfinished: bool,
    /// `as`'s, for the qualifier an import without a list brings.
    pub alias: Option<Ident>,
    pub span: Span,
    /// `export import` or `internal import` (§6 rule 12): the module
    /// passes the names on, and the keyword's span.
    pub reexport: Option<(Reexport, Span)>,
}

impl Import {
    /// The qualifier it brings: `as`'s, else the module's last part; none
    /// with a list (§6 rule 15). (`import m (x) as q`, an error, brings
    /// both, so that uses of either aren't errors too.)
    pub fn qualifier(&self) -> Option<&Ident> {
        self.alias.as_ref().or(self.path.parts.last().filter(|_| self.items.is_none()))
    }
}

/// A name in an import's list: `x`, or `x as y` (§6 rule 15).
#[derive(Clone, Debug)]
pub struct ImportItem {
    /// The name in the module imported.
    pub name: Ident,
    /// The name given it here, if another.
    pub alias: Option<Ident>,
}

impl ImportItem {
    /// The name it brings in.
    pub fn local(&self) -> &Ident {
        self.alias.as_ref().unwrap_or(&self.name)
    }
}

/// Who a re-export passes its names on to (§6 rule 12).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reexport {
    /// `export import`: every importer.
    Export,
    /// `internal import`: the package's other modules (§6 rule 10).
    Internal,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Export {
    No,
    Yes,
    Abstract,
    Transparent,
}

#[derive(Clone, Debug)]
pub struct Decl {
    /// Whether, and how, the declaration is seen outside its module:
    /// after `export` or `internal`.
    pub export: Export,
    /// Written `internal` (§6 rule 10): `export` is seen by the package's
    /// other modules only, and is private outside the package.
    pub internal: bool,
    pub kind: DeclKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mult {
    Many,
    Ghost,
    Own,
}

#[derive(Clone, Debug)]
pub enum Constraint {
    /// `x~T`, `x~ghost T`, `x~own T`; `kw` is where `ghost` or `own` is
    /// written (empty for `Many`).
    Typed { name: Ident, mult: Mult, kw: Span, ty: Expr },
    /// A Bool/Prop predicate.
    Pred(Expr),
    /// `name: p`, a precondition with a name, which may contain `forall`
    /// (#632); used in the body by `have name a b …`.
    Named(Ident, Expr),
}

/// `(param~dom, preds…)`, or with `arrow`, `(param~dom -> result~cod, preds…)`.
#[derive(Clone, Debug)]
pub struct RefineTy {
    pub param: Option<Ident>,
    /// `own` written on the parameter of a refined function type (#672 b).
    pub own: bool,
    pub dom: Expr,
    pub arrow: Option<(Option<Ident>, Expr)>,
    pub preds: Vec<Expr>,
}

impl RefineTy {
    /// The names it binds.
    pub fn binders(&self) -> Vec<String> {
        let mut v: Vec<String> = self.param.iter().map(|p| p.name.clone()).collect();
        if let Some((Some(r), _)) = &self.arrow {
            v.push(r.name.clone());
        }
        v
    }

    /// Its type expressions (the parameter's, then the result's).
    pub fn types(&self) -> Vec<&Expr> {
        let mut v = vec![&self.dom];
        if let Some((_, t)) = &self.arrow {
            v.push(t);
        }
        v
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Polarity {
    Pos,
    Neg,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub polarity: Option<Polarity>,
    pub name: Ident,
}

#[derive(Clone, Debug)]
pub struct Ctor {
    pub name: Ident,
    pub params: Vec<Ident>,
    pub constraints: Vec<Constraint>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Field {
    pub name: Ident,
    pub mult: Mult,
    pub ty: Expr,
    pub preds: Vec<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum DeclKind {
    Fn {
        partial: bool,
        /// A `test` (§17): checked as a `partial fn` is, its postcondition
        /// checked by running it, never proved; never called by code.
        test: bool,
        name: Ident,
        params: Vec<Ident>,
        result: Option<Ident>,
        constraints: Vec<Constraint>,
        decreasing: Option<Expr>,
        body: Block,
    },
    Enum {
        name: Ident,
        params: Vec<Param>,
        constraints: Vec<Constraint>,
        ctors: Vec<Ctor>,
        /// `__resource`, its one line: a resource the runtime implements,
        /// declared only in the standard library (§8.4).
        resource: Option<Span>,
    },
    Record {
        name: Ident,
        params: Vec<Param>,
        constraints: Vec<Constraint>,
        fields: Vec<Field>,
    },
    Alias {
        name: Ident,
        params: Vec<Ident>,
        constraints: Vec<Constraint>,
    },
    Lemma {
        name: Ident,
        params: Vec<Ident>,
        constraints: Vec<Constraint>,
        /// `decreasing e`, the first line of the proof: the induction's
        /// measure (#76).
        decreasing: Option<Expr>,
        lets: Vec<(Pattern, Expr)>,
        ensures: Expr,
        proof: Option<Block>,
    },
    Const {
        name: Ident,
        value: Expr,
    },
    /// `class Ord a` and what each instance must supply (#615); a class may
    /// take several type parameters (`class Hole s h`, #145).
    Class {
        name: Ident,
        params: Vec<Ident>,
        /// Its parameters' kinds, where its header gives them (`class
        /// Functor f : f~(+Type -> Type)`): each a `Constraint::Typed`.
        kinds: Vec<Constraint>,
        /// Clauses on its parameters (`class Monad m : Applicative m`,
        /// #1272), written as an instance's context is.
        context: Vec<Expr>,
        members: Vec<ClassMember>,
    },
    /// `instance Ord (List a) : Ord a` (#615); a type for each of the
    /// class's parameters (`instance Hole Format a : Display a`, #145).
    /// The class is `Con` (`Ord`), or `Field` of a `Var` through its
    /// module's qualifier (`order.Ord`).
    Instance {
        class: Expr,
        tys: Vec<Expr>,
        context: Vec<Expr>,
        members: Vec<InstMember>,
    },
}

/// A requirement of a class: a function's signature, or a lemma's statement.
#[derive(Clone, Debug)]
pub enum ClassMember {
    /// `type Name`, or `type Name = T` with a default (#133); either may
    /// be followed by constraints on it (`: Ord Name`, `: u~Name, u < 256`,
    /// #176).
    Type { name: Ident, default: Option<Expr>, constraints: Vec<Constraint>, span: Span },
    /// `default`: its body, which an instance that leaves the function out
    /// takes (#338).
    Fn { name: Ident, params: Vec<Ident>, result: Option<Ident>, constraints: Vec<Constraint>, default: Option<ClassDefault>, span: Span },
    Lemma { name: Ident, params: Vec<Ident>, constraints: Vec<Constraint>, lets: Vec<(Pattern, Expr)>, ensures: Expr, span: Span },
}

/// A class's function's default (#338): `transparent`, its body is visible
/// to importers at every instance that takes it.
#[derive(Clone, Debug)]
pub struct ClassDefault {
    pub transparent: bool,
    pub decreasing: Option<Expr>,
    pub body: Block,
}

/// What an instance supplies: a function's body, or a lemma's proof.
#[derive(Clone, Debug)]
pub enum InstMember {
    /// `type Name = T`: the class's type at this instance (#133).
    Type { name: Ident, ty: Expr, span: Span },
    /// `sig`: a signature of its own, refining the class's (#225): the
    /// result's name and the constraints. `None`: the class's.
    /// `transparent`: its body is visible to importers' proofs (#249).
    Fn {
        transparent: bool,
        name: Ident,
        params: Vec<Ident>,
        sig: Option<(Option<Ident>, Vec<Constraint>)>,
        decreasing: Option<Expr>,
        body: Block,
        span: Span,
    },
    Lemma { name: Ident, params: Vec<Ident>, decreasing: Option<Expr>, proof: Option<Block>, span: Span },
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub result: Box<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Let(Pattern, Expr),
    Have(Expr),
    /// `have x~T`: `x` has type `T` (#660)
    HaveType(Ident, Expr),
    /// A bare expression line that is not the block's last; must be `Unit` (#527)
    Expr(Expr),
    /// `pat <- e` in a `do` block: `bind e (\pat -> rest)` (#1008).
    Bind(Pattern, Expr),
    /// A bare line of a `do` block but its last: `bind e (\_ -> rest)`,
    /// its result of any type thrown away.
    Then(Expr),
    /// `let t = T`, binding a type `ghost`: what an instance's function has
    /// for a class's parameter it takes explicitly (`t~ghost Type`, #161).
    /// Never parsed; made when an instance is read.
    GhostLet(Ident, Expr),
}

#[derive(Clone, Debug)]
pub struct When {
    pub binds: Vec<(Ident, Expr)>,
    pub sched: Ident,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Lit {
    Int(String),
    Byte(u8),
    Char(char),
    Str(String),
    Bytes(Vec<u8>),
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    /// Schedule a behaviour asynchronously; has type `Unit`.
    When(When),
    /// lower-case name
    Var(String),
    /// Upper-case name: constructor, type, or constant (resolved later, #521)
    Con(String),
    Lit(Lit),
    Unit,
    Tuple(Vec<Expr>),
    List(Vec<Expr>),
    App(Box<Expr>, Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
    /// Function type `a -> b`; with a mark, a kind (`+Type -> Type`) whose
    /// type constructors use that argument only as the mark says (§9.8).
    Arrow(Option<Polarity>, Box<Expr>, Box<Expr>),
    /// A refinement type `(n~Int, n >= 5)` or a refined function type
    /// `(x~Int -> y~Int, x >= 5, y > x)` written inside a type (#576).
    Refine(Box<RefineTy>),
    Neg(Box<Expr>),
    /// `own (a -> b)`: a function used exactly once (§8.4).
    Own(Box<Expr>),
    /// `(+)`
    OpRef(Op),
    /// `(x +)`
    SectionL(Op, Box<Expr>),
    /// `(+ x)`
    SectionR(Op, Box<Expr>),
    /// glued `e.name`
    Field(Box<Expr>, Ident),
    /// glued `e[i]`
    Index(Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<Arm>),
    Lambda(Vec<Pattern>, Box<Expr>),
    Block(Block),
    /// `do` and its block (#1008): `Stmt::Bind` and `Stmt::Then` lines
    /// join computations with the `Monad` class's `bind`.
    Do(Block),
    Auto,
    Admit,
    /// `par (e1, …, en)` (#522)
    Par(Vec<Expr>),
    /// `forall x y : x~a, y~a, p x y` (#632): variables, then clauses that
    /// mention them, the last the conclusion.
    Forall(Vec<Ident>, Vec<Constraint>),
    /// `tag"text {e | o1, o2} text"` (#132): the tag, and the template's
    /// text and holes in order.
    Template(Box<Expr>, Vec<TemplatePiece>),
    /// Placeholder for a token the lexer rejected.
    Error,
}

/// A piece of a template (#132).
#[derive(Clone, Debug)]
pub enum TemplatePiece {
    /// Text, its escapes read, and where it is written.
    Text(String, Span),
    /// `{e | o1, o2}`: the value (None for `{}` and `{| …}`, a new
    /// parameter), the options, and the span of the hole, braces included.
    Hole { value: Option<Expr>, options: Vec<Expr>, span: Span },
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pat: Pattern,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Pattern {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum PatKind {
    Wild,
    Var(String),
    Lit(Lit),
    Neg(String),
    Unit,
    Con(Ident, Vec<Pattern>),
    Tuple(Vec<Pattern>),
    List(Vec<Pattern>),
    Cons(Box<Pattern>, Box<Pattern>),
    Or(Vec<Pattern>),
    /// `Ctor { a, b = p }` (#519)
    Record(Ident, Vec<(Ident, Pattern)>),
}

impl TemplatePiece {
    /// The expressions in it: a hole's value, then its options.
    pub fn exprs(&self) -> impl Iterator<Item = &Expr> {
        let (v, os): (Option<&Expr>, &[Expr]) = match self {
            TemplatePiece::Text(..) => (None, &[]),
            TemplatePiece::Hole { value, options, .. } => (value.as_ref(), options),
        };
        v.into_iter().chain(os.iter())
    }
}

impl ClassMember {
    pub fn name(&self) -> &Ident {
        match self {
            ClassMember::Type { name, .. } | ClassMember::Fn { name, .. } | ClassMember::Lemma { name, .. } => name,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            ClassMember::Type { span, .. } | ClassMember::Fn { span, .. } | ClassMember::Lemma { span, .. } => *span,
        }
    }
}

impl InstMember {
    pub fn name(&self) -> &Ident {
        match self {
            InstMember::Type { name, .. } | InstMember::Fn { name, .. } | InstMember::Lemma { name, .. } => name,
        }
    }
}

/// Syntax written and read back (`crate::persist`): what the elaborated
/// modules kept across builds hold of it (classes' members, instances'
/// heads).
mod kept {
    use super::*;
    use crate::{persist_enum, persist_struct};

    persist_struct!(Ident { name, span });
    persist_struct!(Module { name, imports, decls, templates });
    persist_struct!(Imports { read, unread });
    persist_struct!(Unread { names, any_name, any_qualifier });
    persist_struct!(QName { parts, span });
    persist_struct!(Import { path, items, unfinished, alias, span, reexport });
    persist_struct!(ImportItem { name, alias });
    persist_enum!(Reexport { Export, Internal });
    persist_enum!(Export { No, Yes, Abstract, Transparent });
    persist_struct!(Decl { export, internal, kind, span });
    persist_enum!(Mult { Many, Ghost, Own });
    persist_enum!(Constraint { Typed { name, mult, kw, ty }, Pred(a), Named(a, b) });
    persist_struct!(RefineTy { param, own, dom, arrow, preds });
    persist_enum!(Polarity { Pos, Neg });
    persist_struct!(Param { polarity, name });
    persist_struct!(Ctor { name, params, constraints, span });
    persist_struct!(Field { name, mult, ty, preds, span });
    persist_enum!(DeclKind {
        Fn { partial, test, name, params, result, constraints, decreasing, body },
        Enum { name, params, constraints, ctors, resource },
        Record { name, params, constraints, fields },
        Alias { name, params, constraints },
        Lemma { name, params, constraints, decreasing, lets, ensures, proof },
        Const { name, value },
        Class { name, params, kinds, context, members },
        Instance { class, tys, context, members }
    });
    persist_enum!(ClassMember {
        Type { name, default, constraints, span },
        Fn { name, params, result, constraints, default, span },
        Lemma { name, params, constraints, lets, ensures, span }
    });
    persist_struct!(ClassDefault { transparent, decreasing, body });
    persist_enum!(InstMember {
        Type { name, ty, span },
        Fn { transparent, name, params, sig, decreasing, body, span },
        Lemma { name, params, decreasing, proof, span }
    });
    persist_struct!(Block { stmts, result, span });
    persist_enum!(Stmt { Let(a, b), Have(a), HaveType(a, b), Expr(a), Bind(a, b), Then(a), GhostLet(a, b) });
    persist_struct!(When { binds, sched, body, span });
    persist_struct!(Expr { kind, span });
    persist_enum!(Lit { Int(a), Byte(a), Char(a), Str(a), Bytes(a) });
    persist_enum!(ExprKind {
        When(a),
        Var(a),
        Con(a),
        Lit(a),
        Unit,
        Tuple(a),
        List(a),
        App(a, b),
        Binary(a, b, c),
        Arrow(mark, a, b),
        Refine(a),
        Neg(a),
        Own(a),
        OpRef(a),
        SectionL(a, b),
        SectionR(a, b),
        Field(a, b),
        Index(a, b),
        If(a, b, c),
        Match(a, b),
        Lambda(a, b),
        Block(a),
        Do(a),
        Auto,
        Admit,
        Par(a),
        Forall(a, b),
        Template(a, b),
        Error
    });
    persist_enum!(TemplatePiece { Text(a, b), Hole { value, options, span } });
    persist_struct!(Arm { pat, guard, body, span });
    persist_struct!(Pattern { kind, span });
    persist_enum!(PatKind { Wild, Var(a), Lit(a), Neg(a), Unit, Con(a, b), Tuple(a), List(a), Cons(a, b), Or(a), Record(a, b) });
}
