//! Erasure (§13.1): core terms → runtime code. Types, implicit and `ghost`
//! arguments become `Erased`; everything else keeps its shape (de Bruijn
//! indices included). Closure conversion (`lower`) starts from here.

use crate::core::{eval, max_var, CaseTm, ConId, DefId, Globals, Head, Icit, Mult, Prim, Tm, Val};
use std::rc::Rc;
use std::sync::Arc;

/// A literal at run time.
#[derive(Clone)]
pub enum Lit {
    Num(i128),
    /// An integer outside `i128`'s range, in decimal.
    Big(Arc<str>),
    Str(Arc<str>),
    Bytes(Arc<[u8]>),
}

pub enum Ir {
    Var(usize),
    Global(DefId),
    Erased,
    Lit(Lit),
    Lam(Option<DefId>, Arc<Ir>),
    /// A call: head and arguments, flattened from nested applications.
    Call(Arc<Ir>, Vec<Arc<Ir>>),
    Let(Arc<Ir>, Arc<Ir>),
    Tuple(Vec<Arc<Ir>>),
    /// Component `i`; with the flag, and the rest after it (#673).
    Proj(Arc<Ir>, usize, bool),
    Field(Arc<Ir>, usize),
    /// Saturated constructor: fields only.
    Con(ConId, Vec<Arc<Ir>>),
    /// A constructor used as a function.
    ConFn(ConId),
    /// A primitive; the flag marks `Nat` subtraction (checked, #536), or
    /// indexing an `Array U8` (a bytes object, #624); and where it is written
    /// (a guarded one that fails when compiling is reported there, §8.9).
    Prim(Op, Vec<Arc<Ir>>, bool, crate::core::Pos),
    /// `par (e1, …, en)`: the components, evaluated in parallel (#562).
    Par(Vec<Arc<Ir>>),
    Case(Arc<Ir>, Arc<IrCase>),
    /// Code of definition `d` (or of none) placed in another's by an
    /// optimization (`inline`): a runtime error in it names `d`.
    At(Option<DefId>, Arc<Ir>),
    /// Code the type checker reported an error for; never reached in a checked program.
    Fail(&'static str),
    /// A value known when the program is compiled (§8.9), laid out as it is
    /// at run time: a node of static data.
    Static(Arc<super::lower::Static>, u32),
}

/// A primitive operation at run time (`Prim` without the type checker's
/// builtin names, so that code can be shared between threads).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Concat,
    Len,
    Index,
    Par,
    When,
    /// A type constructor's descriptor applied to one more argument's (#170).
    TypeApply,
    /// `[x1, …, xn]`, an array: its elements' layout, then the elements.
    ArrayOf,
    /// `[c1, …, cn]`, a string: its characters.
    StringOf,
}

impl Op {
    /// Every operation, as code written with names reads them back.
    pub const ALL: [Op; 20] = [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::Div,
        Op::Rem,
        Op::Neg,
        Op::Eq,
        Op::Ne,
        Op::Lt,
        Op::Le,
        Op::Gt,
        Op::Ge,
        Op::Concat,
        Op::Len,
        Op::Index,
        Op::Par,
        Op::When,
        Op::TypeApply,
        Op::ArrayOf,
        Op::StringOf,
    ];

    pub fn of(p: &Prim) -> Option<Op> {
        Some(match p {
            Prim::Add => Op::Add,
            Prim::Sub => Op::Sub,
            Prim::Mul => Op::Mul,
            Prim::Div => Op::Div,
            Prim::Rem => Op::Rem,
            Prim::Neg => Op::Neg,
            Prim::Eq => Op::Eq,
            Prim::Ne => Op::Ne,
            Prim::Lt => Op::Lt,
            Prim::Le => Op::Le,
            Prim::Gt => Op::Gt,
            Prim::Ge => Op::Ge,
            Prim::Concat => Op::Concat,
            Prim::Len => Op::Len,
            Prim::Index => Op::Index,
            Prim::Par => Op::Par,
            Prim::When => Op::When,
            Prim::Builtin(_) | Prim::Forall(_) | Prim::SameValues | Prim::Have => return None,
        })
    }
}

/// The messages of `Ir::Fail`: code written with names reads one back as
/// one of these.
pub const FAIL_PRIMITIVE: &str = "an unexpected primitive";
pub const FAIL_MATCH: &str = "no arm of a `match` matches this value";
pub const FAILS: [&str; 2] = [FAIL_PRIMITIVE, FAIL_MATCH];

pub struct IrCase {
    pub branches: Vec<(ConId, usize, Arc<Ir>)>,
    pub lits: Vec<(Lit, Arc<Ir>)>,
    pub default: Option<Arc<Ir>>,
}

pub fn lit_value(l: &crate::core::Lit) -> Lit {
    match l {
        crate::core::Lit::Num(n) => Lit::Num(*n),
        crate::core::Lit::Big(n) => Lit::Big(Arc::from(n.to_string())),
        crate::core::Lit::Str(s) => Lit::Str(Arc::from(&**s)),
        crate::core::Lit::Bytes(b) => Lit::Bytes(Arc::from(&**b)),
    }
}

pub struct Compiler<'g> {
    pub g: &'g Globals,
    pub owner: Option<DefId>,
    /// Where calls passing known instances' dictionaries get specialized
    /// copies (`spec`); `None`: nowhere.
    pub spec: Option<super::spec::SpecCx<'g>>,
    /// The functions known to be bound to the variables in scope: one entry
    /// per binder the code being compiled is under (`spec`).
    fns: super::spec::Fns,
    /// Where to note each type described, if anywhere (`called`).
    noted: Option<&'g std::cell::RefCell<Vec<crate::core::Desc>>>,
}

impl<'g> Compiler<'g> {
    /// Erasure without specialization.
    pub fn new(g: &'g Globals, owner: Option<DefId>) -> Self {
        Compiler { g, owner, spec: None, fns: Default::default(), noted: None }
    }

    /// Erasure with specialization, in `spec`.
    pub fn specializing(g: &'g Globals, owner: Option<DefId>, spec: super::spec::SpecCx<'g>) -> Self {
        Compiler { g, owner, spec: Some(spec), fns: Default::default(), noted: None }
    }

    /// Erasure without specialization, noting in `noted` each type the code
    /// gives a descriptor of.
    pub fn noting(g: &'g Globals, owner: Option<DefId>, noted: &'g std::cell::RefCell<Vec<crate::core::Desc>>) -> Self {
        Compiler { noted: Some(noted), ..Compiler::new(g, owner) }
    }

    /// This compiler, for code under `n` more binders.
    fn under(&self, n: usize) -> Compiler<'g> {
        let mut fns = self.fns.clone();
        fns.extend(std::iter::repeat_n(None, n));
        Compiler { fns, ..*self }
    }

    /// This compiler, for code under one more binder, bound to the known
    /// function `f`.
    fn knowing(&self, f: &Rc<super::spec::Bound>) -> Compiler<'g> {
        let mut fns = self.fns.clone();
        fns.push(Some(f.clone()));
        Compiler { fns, ..*self }
    }

    /// Variable `i`, as a value: if it is bound to a known function, its
    /// closure is built.
    fn var(&self, i: usize) -> Ir {
        if let Some(Some(b)) = self.fns.len().checked_sub(i + 1).and_then(|l| self.fns.get(l)) {
            b.used.set(true);
        }
        Ir::Var(i)
    }

    /// `t` with its variables bound to known functions marked as such
    /// (`spec::know`), if it is small enough to be put into a copy or a
    /// `let`'s body: where it is called, passed, or bound. A larger term's
    /// variables are marked as its parts are compiled.
    fn know(&self, t: &Rc<Tm>) -> Rc<Tm> {
        if self.fns.is_empty() || !super::spec::small(t) {
            return t.clone();
        }
        Rc::new(super::spec::know(t, &self.fns, 0))
    }

    pub fn compile(&self, t: &Tm) -> Arc<Ir> {
        Arc::new(self.go(t))
    }

    pub fn go_pub(&self, t: &Tm) -> Ir {
        self.go(t)
    }

    fn go(&self, t: &Tm) -> Ir {
        match t {
            Tm::Var(i) => self.var(*i),
            // A type, or a function giving one, says nothing as a value: its
            // code is run only for a descriptor (`computed`).
            Tm::Def(d) if self.gives_type(*d) => Ir::Erased,
            Tm::App(..) if matches!(t.head(), Tm::Def(d) if self.gives_type(*d)) => Ir::Erased,
            // A constant known at compile time is its value (§8.9).
            Tm::Def(d) => match crate::core::known_const(self.g, *d) {
                Some(v) => self.go(&v),
                None => Ir::Global(self.reported(*d)),
            },
            // A constructor without arguments is the value it builds; one
            // stored as its one kept field (#170), used as a function,
            // returns that argument.
            // A plain product's constructor as a function: the flat
            // object of its fields (§14); with no fields, `()`'s word.
            Tm::Con(c) if self.g.is_plain_con(*c) => {
                let nf = self.g.cons[c.0 as usize].fields.len();
                let body = self.flat((0..nf).map(|i| Arc::new(Ir::Var(nf - 1 - i))).collect());
                (0..self.g.arity_con(*c)).fold(body, |b, _| Ir::Lam(self.owner, Arc::new(b)))
            }
            Tm::Con(c) if self.g.arity_con(*c) == 0 => Ir::Con(*c, Vec::new()),
            Tm::Con(c) => match self.g.unboxed_field(*c) {
                Some(k) => {
                    let np = self.g.arity_ty(self.g.cons[c.0 as usize].ty);
                    let n = self.g.arity_con(*c);
                    let body = if self.g.is_dict_type_field(*c, k) { Ir::Erased } else { Ir::Var(n - 1 - np - k) };
                    (0..n).fold(body, |b, _| Ir::Lam(self.owner, Arc::new(b)))
                }
                None => Ir::ConFn(*c),
            },
            Tm::TyCon(_) | Tm::Univ(_) | Tm::Pi(..) | Tm::TyConApp(..) | Tm::Meta(_) => Ir::Erased,
            Tm::Lam(_, _, _, b) => Ir::Lam(self.owner, self.under(1).compile(b)),
            Tm::App(..) => {
                if let Some(built) = self.built(t) {
                    return built;
                }
                if let Some(direct) = known_instance(self.g, t) {
                    return self.go(&direct);
                }
                let mut known = Vec::new();
                let mut h = t;
                while let Tm::App(f, a, _, m, _) = h {
                    known.push((self.know(a), *m));
                    h = f;
                }
                known.reverse();
                let spine: Vec<(&Rc<Tm>, Mult)> = known.iter().map(|(a, m)| (a, *m)).collect();
                // A dictionary's field called: its function's own type
                // variables, as the class's function passes them (§9.8).
                let field_params = match h {
                    Tm::Field(_, c, i, _) => Some(self.field_type_params(*c, *i)),
                    _ => None,
                };
                // A value stored as its one field, that field read: the value.
                let h = stored(self.g, h);
                let head = match h {
                    Tm::Var(_) => super::spec::know(h, &self.fns, 0),
                    _ => h.clone(),
                };
                let h = &head;
                // A value stored as its one field (an `IoResult`, a record
                // of an action) applied to more arguments (the world, §14):
                // that field applied to them.
                if let Tm::Con(c) = h {
                    let n = self.g.arity_con(*c);
                    if spine.len() > n {
                        if let Some(k) = self.g.unboxed_field(*c) {
                            let np = self.g.arity_ty(self.g.cons[c.0 as usize].ty);
                            let call = spine[n..].iter().fold((**spine[np + k].0).clone(), |c, (a, m)| Tm::App(Rc::new(c), (*a).clone(), Icit::Expl, *m, crate::core::Pos::NONE));
                            return self.go(&call);
                        }
                    }
                }
                // A variable bound to a known function, called: the
                // function, called directly.
                if let Some((_, f)) = super::spec::known_var(h) {
                    let call = spine.iter().fold((*f).clone(), |c, (a, m)| Tm::App(Rc::new(c), (*a).clone(), Icit::Expl, *m, crate::core::Pos::NONE));
                    return self.go(&call);
                }
                // Code of another definition applied (a lambda's body put
                // into a copy, `spec`): the arguments, then that code.
                if let Some((o, inner)) = super::spec::marked(h) {
                    // A definition's function (one no runtime error names,
                    // passed from code of `o`): its arguments that run
                    // bound in order, then the call compiled as code of
                    // `o`, so it is `o`'s copy (`spec::report`) and its
                    // erased arguments are what the call needs (#170).
                    if let Tm::Def(d) = inner {
                        // A type is put in as written, as a ghost argument
                        // is: bound, it would be only its layout (§9.11).
                        let types = type_params(self.g, *d);
                        let bound = |k: usize, m: Mult| m != Mult::Zero && !types.contains(&k);
                        let r = spine.iter().enumerate().filter(|(k, (_, m))| bound(*k, *m)).count();
                        let mut j = 0;
                        let call = spine.iter().enumerate().fold(inner.clone(), |c, (k, (a, m))| {
                            let a = if !bound(k, *m) {
                                crate::core::rename_free(a, 0, &|v| v + r)
                            } else {
                                j += 1;
                                Tm::Var(r - j)
                            };
                            Tm::App(Rc::new(c), Rc::new(a), Icit::Expl, *m, crate::core::Pos::NONE)
                        });
                        let body = Ir::At(o, self.at(o).under(r).compile(&call));
                        return bind_in_order(spine.iter().enumerate().filter(|(k, (_, m))| bound(*k, *m)).map(|(_, (a, _))| self.go(a)).collect(), body);
                    }
                    let n = spine.len();
                    let inner = self.at(o).go(&crate::core::rename_free(inner, 0, &|v| v - 1));
                    let call = Ir::Call(Arc::new(shift(&inner, n, 0)), (0..n).rev().map(|i| Arc::new(Ir::Var(i))).collect());
                    let args = spine.iter().map(|(a, m)| if *m == Mult::Zero { self.erased(a) } else { self.go(a) }).collect();
                    return bind_in_order(args, Ir::At(o, Arc::new(call)));
                }
                // A lambda applied (an instance's function as its dictionary
                // has it, at a known instance): `let`s, in order, as the
                // call would bind its parameters.
                if let Tm::Lam(x, m, _, b) = h {
                    let mut body = (**b).clone();
                    for (a, am) in &spine[1..] {
                        body = Tm::App(Rc::new(body), Rc::new(crate::core::rename_free(a, 0, &|v| v + 1)), Icit::Expl, *am, crate::core::Pos::NONE);
                    }
                    let (a, am) = spine[0];
                    let m = if *m == Mult::Zero || am == Mult::Zero { Mult::Zero } else { *m };
                    // One that computes nothing is put in: a dictionary
                    // stays known. A known function is bound by the `let`
                    // (below), so that it stays known too.
                    if m == Mult::Zero || inert(self.g, a) || known_dict(self.g, a) {
                        return self.go(&subst(&body, &[(**a).clone()], 0));
                    }
                    return self.go(&Tm::Let(x.clone(), m, Rc::new(Tm::Error), a.clone(), Rc::new(body)));
                }
                // A partial application passed whose arguments compute
                // something: those, and the arguments before them, bound
                // first, in order, so that it is a known function (an
                // action given to `bind`, `pure (n + 1)`, §14).
                if let (Tm::Def(_), Some(_)) = (h, self.spec) {
                    if let Some(t2) = self.name_pap_args(h, &spine) {
                        return self.go(&t2);
                    }
                }
                // A call passing a known instance's dictionary: its copy
                // with the dictionary put in (`spec`).
                let copy = match (h, self.spec) {
                    (Tm::Def(f), Some(cx)) => super::spec::specialize(self.g, cx, self.owner, *f, &spine),
                    _ => None,
                };
                // A function showing values of a type parameter gets that
                // type's descriptor (#170).
                let described = match h {
                    Tm::Def(d) => self.g.well_known.desc_params.get(d),
                    _ => field_params.as_ref(),
                };
                let types = match h {
                    Tm::Def(d) => type_params(self.g, *d),
                    _ => Default::default(),
                };
                let put = |k: usize| copy.as_ref().is_some_and(|c| c.put.get(k).copied().unwrap_or(false));
                let gone = |k: usize| copy.as_ref().is_some_and(|c| c.gone.get(k).copied().unwrap_or(false));
                let mut args: Vec<Arc<Ir>> = spine
                    .into_iter()
                    .enumerate()
                    .filter(|(k, _)| !gone(*k))
                    .map(|(k, (a, m))| match m {
                        _ if put(k) => Arc::new(Ir::Erased),
                        // Ghost or not (`t~Type`): a type as a value is
                        // otherwise only its layout.
                        _ if described.is_some_and(|ps| ps.contains(&k)) => Arc::new(self.descriptor(a)),
                        _ if types.contains(&k) => Arc::new(self.erased(a)),
                        Mult::Zero => Arc::new(self.erased(a)),
                        _ => self.compile(a),
                    })
                    .collect();
                // A constructor with all its arguments is built directly.
                if let Tm::Con(c) = h {
                    if args.len() == self.g.arity_con(*c) {
                        let ci = &self.g.cons[c.0 as usize];
                        let np = self.g.arity_ty(ci.ty);
                        let (_, targs) = t.spine();
                        if let Some(k) = self.g.unboxed_field(*c) {
                            return if self.g.is_dict_type_field(*c, k) { self.descriptor(targs[np + k]) } else { self.go(targs[np + k]) };
                        }
                        if self.g.is_plain_con(*c) {
                            return self.flat(targs[np..].iter().map(|a| self.compile(a)).collect());
                        }
                        let fields = args
                            .into_iter()
                            .skip(np)
                            .zip(&ci.fields)
                            .enumerate()
                            .map(|(k, (a, f))| match f.1 {
                                Mult::Zero if self.dict_type_field(*c, k) => Arc::new(self.descriptor(targs[np + k])),
                                Mult::Zero => Arc::new(Ir::Erased),
                                _ if crate::core::is_type_former(&f.3) => Arc::new(Ir::Erased),
                                _ => a,
                            })
                            .collect();
                        return Ir::Con(*c, fields);
                    }
                }
                match copy {
                    Some(c) => {
                        // The functions' variables, after the arguments the
                        // copy is made for.
                        let tail = args.split_off(c.at - c.gone.iter().filter(|g| **g).count());
                        args.extend(c.caps.iter().map(|v| Arc::new(self.var(*v))));
                        args.extend(tail);
                        Ir::Call(Arc::new(Ir::Global(c.id)), args)
                    }
                    None => Ir::Call(self.compile(h), args),
                }
            }
            Tm::Let(..) if super::spec::marked(t).is_some() => {
                let Some((o, b)) = super::spec::marked(t) else { unreachable!() };
                Ir::At(o, Arc::new(self.at(o).go(&crate::core::rename_free(b, 0, &|v| v - 1))))
            }
            // A variable bound to a known function, as a value.
            Tm::Let(..) if super::spec::known_var(t).is_some() => {
                let Some((v, _)) = super::spec::known_var(t) else { unreachable!() };
                self.go(v)
            }
            // A known function stays known where it is called or passed to
            // a copy (`spec`); its closure is built only if the body uses
            // it otherwise, and then once.
            Tm::Let(_, m, _, v, b) if *m != Mult::Zero => {
                let v = self.know(v);
                if self.known_fn(&v) {
                    let f = super::spec::known_var(&v).map_or(&*v, |(_, f)| f);
                    let bound = Rc::new(super::spec::Bound { f: f.clone(), used: Default::default() });
                    let body = self.knowing(&bound).compile(b);
                    let v = if bound.used.get() { self.compile(&v) } else { Arc::new(Ir::Erased) };
                    return Ir::Let(v, body);
                }
                Ir::Let(self.compile(&v), self.under(1).compile(b))
            }
            Tm::Let(_, _, _, _, b) => Ir::Let(Arc::new(Ir::Erased), self.under(1).compile(b)),
            Tm::Lit(l) => Ir::Lit(lit_value(l)),
            Tm::Known(k) => self.known(k),
            // A tuple is a flat object at run time (§14): `Pair x (Pair y
            // z)` is `(x, y, z)`, its `second` the parts after the first.
            Tm::ConApp(c, args) if self.g.is_plain_con(*c) => {
                let np = self.g.arity_ty(self.g.cons[c.0 as usize].ty);
                self.flat(args[np..].iter().map(|a| self.compile(a)).collect())
            }
            // A field of a plain product: a word of its flat object, the
            // last the rest of them.
            // Of a last field that is one too, laid out in place: a word
            // further on in the same object (`t.y.x` reads `t`'s second
            // word, not a new object of `t.y`'s).
            Tm::Field(x, c, i, _) if self.g.is_plain_con(*c) => {
                let mut base: &Tm = x;
                let mut offset = 0;
                while let Tm::Field(y, d, k, _) = base {
                    if !self.g.is_plain_con(*d) || *k + 1 != self.g.cons[d.0 as usize].fields.len() {
                        break;
                    }
                    offset += k;
                    base = y;
                }
                Ir::Proj(self.compile(base), offset + *i, *i + 1 == self.g.cons[c.0 as usize].fields.len())
            }
            Tm::Field(x, c, i, _) => match self.g.unboxed_field(*c) {
                Some(k) if k == *i => self.go(x),
                Some(_) => Ir::Erased,
                None => Ir::Field(self.compile(x), *i),
            },
            Tm::ConApp(c, args) => {
                let ci = &self.g.cons[c.0 as usize];
                let np = self.g.arity_ty(ci.ty);
                if let Some(k) = self.g.unboxed_field(*c) {
                    return if self.g.is_dict_type_field(*c, k) { self.descriptor(&args[np + k]) } else { self.go(&args[np + k]) };
                }
                let fields = args[np..]
                    .iter()
                    .zip(&ci.fields)
                    .enumerate()
                    .map(|(k, (a, f))| match f.1 {
                        Mult::Zero if self.dict_type_field(*c, k) => Arc::new(self.descriptor(a)),
                        Mult::Zero => Arc::new(Ir::Erased),
                        _ if crate::core::is_type_former(&f.3) => Arc::new(Ir::Erased),
                        _ => self.compile(a),
                    })
                    .collect();
                Ir::Con(*c, fields)
            }
            Tm::PrimApp(p, args, pos) => {
                if let Prim::Par = p {
                    if let Some(xs) = args.first().and_then(|t| crate::core::tuple_tm_parts(self.g, t)) {
                        return Ir::Par(xs.into_iter().map(|x| self.compile(x)).collect());
                    }
                }
                // `when` is an action (§8.5): run on the world, it schedules
                // its body.
                if let Prim::When = p {
                    let mut xs: Vec<Arc<Ir>> = args.iter().map(|a| Arc::new(shift(&self.compile(a), 1, 0))).collect();
                    xs.push(Arc::new(Ir::Var(0)));
                    return Ir::Lam(self.owner, Arc::new(Ir::Prim(Op::When, xs, false, crate::core::Pos::NONE)));
                }
                // The flag: `Nat` subtraction (checked), indexing an
                // `Array U8`, whose element is a byte (#624), or a string's
                // length, its characters.
                let nat = match p {
                    Prim::Sub => args.get(2).is_some_and(|ty| self.is_nat(ty)),
                    Prim::Index => args.get(2).is_some_and(|ty| self.is_bytes_elem(ty)),
                    Prim::Len => args.get(1).is_some_and(|ty| self.is_string(ty)),
                    _ => false,
                };
                let n = match p {
                    Prim::Sub | Prim::Index | Prim::Eq | Prim::Ne => 2,
                    Prim::Len => 1,
                    _ => args.len(),
                };
                match Op::of(p) {
                    Some(op) => Ir::Prim(op, args.iter().take(n).map(|a| self.compile(a)).collect(), nat, *pos),
                    None => Ir::Fail(FAIL_PRIMITIVE),
                }
            }
            Tm::Case(s, c) => match c.branches.first() {
                // A plain product (§14), a flat object: its fields.
                Some((con, n, body)) if self.g.is_plain_con(*con) => self.flat_case(s, *n, body, &|me: &Self, t: &Tm| me.go(t)),
                // A value stored as its one kept field (#170): the arm's
                // fields are that value and erased ones.
                Some((con, n, body)) if self.g.unboxed_field(*con).is_some() => {
                    let k = self.g.unboxed_field(*con).unwrap_or(0);
                    // `s` is bound first, then each field: field `j` sees
                    // `s` at index `j`. The body's other variables move past `s`.
                    let mut ir = shift(&self.under(*n).go(body), 1, *n);
                    for j in (0..*n).rev() {
                        let v = if j == k { Ir::Var(j) } else { Ir::Erased };
                        ir = Ir::Let(Arc::new(v), Arc::new(ir));
                    }
                    Ir::Let(self.compile(s), Arc::new(ir))
                }
                _ => Ir::Case(self.compile(s), Arc::new(self.case(c))),
            },
            Tm::Error | Tm::Shown(_) => Ir::Fail(FAIL_MATCH),
        }
    }

    /// `match s` on a plain product of `n` fields (§14), `body` under
    /// them; a `match` on its last field that `body` is, of a plain product
    /// in turn, and so on: each field read from the one flat object,
    /// `(a, b, c)` taking `s` apart into `a`, `b` and `c`, not into `a` and
    /// a tuple of `b` and `c`. A last field taken apart so is taken out of
    /// `s` only where something else uses it. A product without fields
    /// (`()`) has no last field, so it ends the chain: variable 0 under it
    /// is one bound before it. `go` compiles the innermost body.
    fn flat_case(&self, s: &Tm, n: usize, body: &Tm, go: &dyn Fn(&Self, &Tm) -> Ir) -> Ir {
        // Each level's first word in the object, its number of fields, and
        // whether its last is used besides being matched by the next.
        let mut levels: Vec<(usize, usize, bool)> = vec![(0, n, true)];
        let mut inner = body;
        while let (Tm::Case(x, c), Some((start, k @ 1.., last_used))) = (inner, levels.last_mut()) {
            let ([(con, m, b)], true, None) = (&c.branches[..], c.lits.is_empty(), &c.default) else { break };
            if !self.g.is_plain_con(*con) || !matches!(**x, Tm::Var(0)) {
                break;
            }
            let mut free = std::collections::BTreeSet::new();
            crate::core::free_vars(b, *m, &mut free);
            // `m` binders in, variable 0 here is still the level's last field.
            *last_used = free.contains(&0);
            let next = *start + *k - 1;
            levels.push((next, *m, true));
            inner = b;
        }
        let total: usize = levels.iter().map(|l| l.1).sum();
        // `s` is bound first, then each level's fields: binding `m` sees
        // `s` at index `m`.
        let mut parts = Vec::new();
        for (j, (start, k, used)) in levels.iter().enumerate() {
            for i in 0..*k {
                let m = parts.len();
                let last = i + 1 == *k;
                parts.push(if !last {
                    Ir::Proj(Arc::new(Ir::Var(m)), start + i, false)
                } else if j + 1 == levels.len() || *used {
                    Ir::Proj(Arc::new(Ir::Var(m)), start + i, true)
                } else {
                    Ir::Erased
                });
            }
        }
        let mut ir = shift(&go(&self.under(total), inner), 1, total);
        for part in parts.into_iter().rev() {
            ir = Ir::Let(Arc::new(part), Arc::new(ir));
        }
        Ir::Let(self.compile(s), Arc::new(ir))
    }

    /// A plain product's flat object of these fields (§14): a last field
    /// that is one built here is laid out in place.
    fn flat(&self, mut fields: Vec<Arc<Ir>>) -> Ir {
        if let Some(last) = fields.pop() {
            match &*last {
                Ir::Tuple(rest) if rest.len() >= 2 => fields.extend(rest.iter().cloned()),
                _ => fields.push(last),
            }
        }
        Ir::Tuple(fields)
    }

    /// The function to call for definition `d` here: its copy whose
    /// runtime errors name this code's owner, if no runtime error names `d`
    /// (`spec::report`).
    fn reported(&self, d: DefId) -> DefId {
        match self.spec {
            Some(cx) => super::spec::report(self.g, cx, self.owner, d),
            None => d,
        }
    }

    /// `h` applied to `spine`, with the arguments of each partial
    /// application of a definition's function in it that compute something
    /// bound by `let`s before the call, and every argument before them that
    /// does too, in order: the same values, computed in the same order, and
    /// the partial applications known functions. `None` if there is none.
    fn name_pap_args(&self, h: &Tm, spine: &[(&Rc<Tm>, Mult)]) -> Option<Tm> {
        let g = self.g;
        let cx = self.spec?;
        let simple = |a: &Tm| inert(g, a) || known_dict(g, a) || matches!(a, Tm::Lam(..));
        let pap = |a: &Tm| -> bool {
            let (f, xs) = a.spine();
            !xs.is_empty() && matches!(f, Tm::Def(d) if super::spec::arity(g, cx, *d).is_some_and(|n| xs.len() < n)) && !super::spec::known_fn(g, cx, a)
        };
        // Each argument: as written (`None`, over the context), or the
        // `let` bound to it; a partial application, its head and arguments.
        enum Part {
            Kept(Tm),
            Bound(usize),
        }
        let mut lets: Vec<Tm> = Vec::new();
        // Each argument: its parts with how each is passed, the term it
        // is if kept as written, and how it is passed.
        type Arg = (Vec<(Part, Icit, Mult)>, Option<Tm>, Mult);
        let mut args: Vec<Arg> = Vec::new();
        let bind = |lets: &mut Vec<Tm>, t: &Tm| {
            lets.push(crate::core::rename_free(t, 0, &|v| v + lets.len()));
            Part::Bound(lets.len() - 1)
        };
        // A class's function at a known instance is that instance's.
        let direct: Vec<Rc<Tm>> = spine.iter().map(|(a, m)| if *m == Mult::Zero { (*a).clone() } else { known_instance(g, a).map_or_else(|| (*a).clone(), Rc::new) }).collect();
        let spine: Vec<(&Rc<Tm>, Mult)> = direct.iter().zip(spine).map(|(a, (_, m))| (a, *m)).collect();
        let last = spine.iter().rposition(|(a, m)| *m != Mult::Zero && pap(a))?;
        // A type is kept as written, as a ghost argument is: bound, it
        // would be only its layout (§9.11).
        let types = |f: &Tm| match f {
            Tm::Def(d) => type_params(g, *d),
            _ => Default::default(),
        };
        let own_types = types(h);
        for (k, (a, m)) in spine.iter().enumerate() {
            if *m == Mult::Zero || k > last || simple(a) || own_types.contains(&k) {
                args.push((vec![(Part::Kept((***a).clone()), Icit::Expl, *m)], None, *m));
            } else if pap(a) {
                let mut sub = Vec::new();
                let mut x: &Tm = a;
                while let Tm::App(f, y, i, ym, _) = x {
                    sub.push((y.clone(), *i, *ym));
                    x = f;
                }
                sub.reverse();
                let sub_types = types(x);
                let parts = sub
                    .into_iter()
                    .enumerate()
                    .map(|(j, (y, i, ym))| if ym == Mult::Zero || simple(&y) || sub_types.contains(&j) { (Part::Kept((*y).clone()), i, ym) } else { (bind(&mut lets, &y), i, ym) })
                    .collect();
                args.push((parts, Some(x.clone()), *m));
            } else {
                let b = bind(&mut lets, a);
                args.push((vec![(b, Icit::Expl, *m)], None, *m));
            }
        }
        let n = lets.len();
        if n == 0 {
            return None;
        }
        let tm = |p: &Part| match p {
            Part::Kept(t) => crate::core::rename_free(t, 0, &|v| v + n),
            Part::Bound(j) => Tm::Var(n - 1 - j),
        };
        let app = |f: Tm, x: Tm, i: Icit, m: Mult| Tm::App(Rc::new(f), Rc::new(x), i, m, crate::core::Pos::NONE);
        let mut call = h.clone();
        for (parts, head, m) in &args {
            let x = match head {
                Some(hd) => parts.iter().fold(crate::core::rename_free(hd, 0, &|v| v + n), |c, (y, i, ym)| app(c, tm(y), *i, *ym)),
                None => tm(&parts[0].0),
            };
            call = app(call, x, Icit::Expl, *m);
        }
        Some(lets.into_iter().rev().fold(call, |b, v| Tm::Let(Rc::from("$a"), Mult::Many, Rc::new(Tm::Error), Rc::new(v), Rc::new(b))))
    }

    /// `x1 :: … :: xn :: rest` of a sequence whose `Build` instance puts
    /// one element before the rest with `++`, as the standard library's do:
    /// `[x1, …, xn] ++ rest`, or `[x1, …, xn]` where `rest` is `[]`, its
    /// elements put in one array (or string) as it is made (§14).
    fn built(&self, t: &Tm) -> Option<Ir> {
        let mut items = Vec::new();
        let mut one = None;
        let mut rest: Option<Tm> = Some(t.clone());
        while let Some((op, layout, x, xs)) = rest.as_ref().and_then(|t| self.one_before(t)) {
            one = one.or(Some((op, layout)));
            items.push(self.compile(&x));
            rest = (!self.builds_nil(&xs)).then(|| (*xs).clone());
        }
        let (op, layout) = one?;
        let of = Ir::Prim(op, layout.into_iter().map(Arc::new).chain(items).collect(), false, crate::core::Pos::NONE);
        Some(match rest {
            None => of,
            Some(xs) => Ir::Prim(Op::Concat, vec![Arc::new(of), self.compile(&xs)], false, crate::core::Pos::NONE),
        })
    }

    /// `x` and `xs` of a call of an instance's `Build.cons` whose body is
    /// `array_one x ++ xs` or `from_char x ++ xs`: how those are made, and
    /// an array's elements' layout.
    #[allow(clippy::type_complexity)]
    fn one_before(&self, t: &Tm) -> Option<(Op, Option<Ir>, Rc<Tm>, Rc<Tm>)> {
        let call = known_instance(self.g, t)?;
        let (h, args) = call.spine();
        let mut body = match h {
            Tm::Def(d) => self.g.defs.get(d.0 as usize)?.body.as_ref()?,
            _ => return None,
        };
        let mut n = 0;
        while let Tm::Lam(_, _, _, b) = body {
            body = b;
            n += 1;
        }
        let Tm::PrimApp(Prim::Concat, parts, _) = body else { return None };
        let [first, Tm::Var(0), ..] = &parts[..] else { return None };
        let (f, xs) = first.spine();
        let Tm::Def(f) = f else { return None };
        if n != args.len() || n < 2 || !matches!(xs.last().map(|x| &***x), Some(Tm::Var(1))) {
            return None;
        }
        let info = &self.g.defs[f.0 as usize];
        let (op, layout) = match (&*info.module, &*info.name) {
            ("std.collection.array", "array_one") => {
                let Tm::Var(v) = &**xs[0] else { return None };
                (Op::ArrayOf, Some(self.erased(args[n - 1 - v])))
            }
            ("std.string", "from_char") => (Op::StringOf, None),
            _ => return None,
        };
        Some((op, layout, args[n - 2].clone(), args[n - 1].clone()))
    }

    /// Is `t` a sequence's `Build.nil`, at a known instance?
    fn builds_nil(&self, t: &Tm) -> bool {
        let Some(call) = known_instance(self.g, t) else { return false };
        let (h, args) = call.spine();
        let Tm::Def(d) = h else { return false };
        let Some(mut body) = self.g.defs.get(d.0 as usize).and_then(|i| i.body.as_ref()) else { return false };
        let mut n = 0;
        while let Tm::Lam(_, _, _, b) = body {
            body = b;
            n += 1;
        }
        let empty = match body.head() {
            Tm::Def(f) => {
                let info = &self.g.defs[f.0 as usize];
                (&*info.module, &*info.name) == ("std.collection.array", "array_empty")
            }
            Tm::Lit(crate::core::Lit::Str(s)) => s.is_empty(),
            _ => false,
        };
        empty && n == args.len()
    }

    /// This compiler, for code of definition `o` (a runtime error in it
    /// names `o`).
    fn at(&self, o: Option<DefId>) -> Compiler<'g> {
        Compiler { owner: o, fns: self.fns.clone(), ..*self }
    }

    /// A known function small enough to substitute (`spec`), where
    /// functions are specialized.
    fn known_fn(&self, t: &Tm) -> bool {
        self.spec.is_some_and(|cx| super::spec::substitutes_fns() && super::spec::small_fn(self.g, cx, t))
    }

    fn case(&self, c: &CaseTm) -> IrCase {
        IrCase {
            branches: c.branches.iter().map(|(con, n, b)| (*con, *n, self.under(*n).compile(b))).collect(),
            lits: c.lits.iter().map(|(l, b)| (lit_value(l), self.compile(b))).collect(),
            default: c.default.as_ref().map(|d| self.compile(d)),
        }
    }

    /// A class's type in its dictionary (#133): a field the dictionary
    /// keeps the type's layout word in, for generic code's arrays of it.
    /// A known value as code: a literal, or static data laid out as the
    /// value is at run time, erased as `Tm::ConApp` is above (a type
    /// stored as its one kept field is that field; an erased field is
    /// nothing, but a dictionary's type descriptor, which the value holds
    /// as it was at run time). A loop over the value's nodes.
    fn known(&self, k: &crate::known::Value) -> Ir {
        use super::lower::{SNode, Static};
        use crate::known::Node;
        use checkers_rt::word as w;
        if let Some(l) = k.lit() {
            return Ir::Lit(lit_value(&l));
        }
        let mut out = Static::default();
        let mut at: crate::known::FxMap<u32, u32> = Default::default();
        for x in k.graph.reachable(k.id) {
            let id = match k.graph.node(x) {
                Node::Int(n) if w::fits(*n) => out.add(SNode::Word(w::mk_int(*n as i64))),
                Node::Int(n) => out.add(SNode::Big(num_bigint::BigInt::from(*n))),
                Node::Big(n) => out.add(SNode::Big(n.clone())),
                Node::Str(s) => out.add(SNode::Bytes(Arc::from(s.as_bytes()))),
                Node::Bytes(b) => out.add(SNode::Bytes(Arc::from(&**b))),
                Node::Unit => out.add(SNode::Word(w::UNIT)),
                Node::Erased => out.add(SNode::Word(w::ERASED)),
                Node::Closure(crate::known::Code::Def(d)) => out.add(SNode::Global(d.0)),
                Node::Closure(crate::known::Code::Con(c)) => out.add(SNode::ConFn(c.0)),
                Node::Closure(crate::known::Code::Lam(code)) => out.add(SNode::Lam(code.clone())),
                Node::Pap(xs) => out.add(SNode::Obj { kind: w::K_PAP, tag: 0, fields: xs.iter().map(|p| at[p]).collect() }),
                Node::Size(xs) => out.size(at[&xs[0]], at[&xs[1]]),
                Node::Tuple(xs) if xs.is_empty() => out.add(SNode::Word(w::UNIT)),
                Node::Tuple(xs) => out.tuple(xs.iter().map(|p| at[p]).collect()),
                Node::Array(l, xs) => out.add(SNode::Array { layout: *l, elems: xs.iter().map(|p| at[p]).collect() }),
                // A plain product: its words, flat; with no fields, `()`'s word.
                Node::Con(c, xs) if self.g.is_plain_con(*c) && xs.is_empty() => out.add(SNode::Word(w::UNIT)),
                Node::Con(c, xs) if self.g.is_plain_con(*c) => out.tuple(xs.iter().map(|p| at[p]).collect()),
                Node::Con(c, xs) => {
                    let ci = &self.g.cons[c.0 as usize];
                    match self.g.unboxed_field(*c) {
                        Some(f) => at[&xs[f]],
                        None if ci.fields.is_empty() => out.add(SNode::Word(w::nullary(c.0))),
                        None => {
                            let fields = xs
                                .iter()
                                .zip(&ci.fields)
                                .enumerate()
                                .map(|(f, (p, fi))| match fi.1 {
                                    Mult::Zero if !self.dict_type_field(*c, f) => out.add(SNode::Word(w::ERASED)),
                                    _ => at[p],
                                })
                                .collect();
                            out.add(SNode::Obj { kind: w::K_CON, tag: c.0 as u64, fields })
                        }
                    }
                }
            };
            at.insert(x, id);
        }
        // A word (a constructor without fields, `()`) is code of its own,
        // as static data read back is: what `match` and the inliner resolve.
        Static::ir(&Arc::new(out), at[&k.id])
    }

    fn dict_type_field(&self, c: crate::core::ConId, k: usize) -> bool {
        self.g.is_dict_type_field(c, k)
    }

    /// The positions of the implicit type variables field `k` of
    /// constructor `c` takes, a polymorphic function (a dictionary's field
    /// for a class's function, §9.8): each is given its descriptor.
    fn field_type_params(&self, c: crate::core::ConId, k: usize) -> std::collections::BTreeSet<usize> {
        let mut out = std::collections::BTreeSet::new();
        let mut t = &self.g.cons[c.0 as usize].fields[k].3;
        let mut n = 0;
        while let Tm::Pi(_, _, icit, dom, body, _) = t {
            if *icit == Icit::Impl && crate::core::is_type_former(dom) {
                out.insert(n);
            }
            t = body;
            n += 1;
        }
        out
    }

    /// `f`, computing a type in this code as its module sees it: its own
    /// functions' bodies unsealed (§6), so a type computed by one of them
    /// (`pick True`) is the type it computes to, and is laid out and
    /// described as that type.
    fn in_module<T>(&self, f: impl FnOnce() -> T) -> T {
        match self.owner.and_then(|d| self.g.defs.get(d.0 as usize)) {
            Some(info) => crate::core::with_module_open(self.g, &info.module, f),
            None => f(),
        }
    }

    /// An erased argument. A type is passed as its layout word (#624): an
    /// array of it is laid out by that word; anything else as nothing.
    fn erased(&self, a: &Tm) -> Ir {
        let h = a.head();
        let typelike = match h {
            Tm::Var(_) | Tm::Meta(_) | Tm::TyCon(_) | Tm::TyConApp(..) => true,
            Tm::Def(d) => self.g.defs.get(d.0 as usize).is_some_and(|i| matches!(i.ty, Tm::Univ(_))) || self.g.assoc_field(*d).is_some(),
            _ => false,
        };
        if !typelike {
            return Ir::Erased;
        }
        self.in_module(|| self.erased_type(a))
    }

    fn erased_type(&self, a: &Tm) -> Ir {
        let depth = max_var(a).map_or(0, |m| m + 1);
        let env = (0..depth).map(Val::var).collect::<crate::core::Env>();
        let v = eval(self.g, &env, a);
        // A class's type at a dictionary passed at run time (#133): its
        // layout word, kept in the dictionary.
        let read = crate::core::force(self.g, v.clone());
        if let Val::Neutral(Head::Var(x), sp) = &read {
            if *x < depth && self.g.class_type_read(sp).is_some() {
                if let Tm::Field(d, c, i, _) = crate::core::quote(self.g, depth, &read) {
                    return self.class_type(&d, c, i);
                }
            }
        }
        match crate::core::layout_of(self.g, &v) {
            Ok(0) => Ir::Erased,
            Ok(l) => Ir::Lit(Lit::Num(l as i128)),
            Err(level) if level < depth => self.var(depth - 1 - level),
            Err(_) => Ir::Erased,
        }
    }

    /// A function computing the descriptor of field `k` of constructor `c`,
    /// whose type `t` is computed when its value is shown (#170): it takes
    /// the type's parameters' descriptors, then the earlier fields' values.
    pub fn field_type_fn(&self, c: crate::core::ConId, k: usize, t: &Tm) -> Ir {
        let values = crate::core::values_in(self.g, c, k);
        (0..values.len()).fold(self.under(values.len()).type_code(t, &values), |b, _| Ir::Lam(self.owner, Arc::new(b)))
    }

    /// Whether `d` is a type or a function giving one.
    fn gives_type(&self, d: DefId) -> bool {
        self.g.defs.get(d.0 as usize).is_some_and(|i| crate::core::is_type_former(&i.ty))
    }

    /// Definition `d`'s code, from its `body`. A function giving a type
    /// (`pick`), run only for a descriptor, computes that: it takes types as
    /// their descriptors.
    pub fn definition(&self, d: Option<DefId>, body: &Tm) -> Arc<Ir> {
        let Some(info) = d.and_then(|d| self.g.defs.get(d.0 as usize)).filter(|i| crate::core::is_type_former(&i.ty)) else {
            return self.compile(body);
        };
        let (mut values, mut ty, mut b) = (Vec::new(), &info.ty, body);
        while let Tm::Lam(_, _, _, x) = b {
            values.push(match ty {
                Tm::Pi(_, _, _, dom, cod, _) => {
                    ty = cod;
                    !crate::core::is_type_former(dom)
                }
                _ => false,
            });
            b = x;
        }
        Arc::new((0..values.len()).fold(self.under(values.len()).type_code(b, &values), |b, _| Ir::Lam(self.owner, Arc::new(b))))
    }

    /// Code computing a type's descriptor: `match`es on values (earlier
    /// fields) pick the type; each type picked is described. `values`:
    /// which variables in scope, by level, are values and not types.
    fn type_code(&self, t: &Tm, values: &[bool]) -> Ir {
        let under = |con: crate::core::ConId, n: usize| -> Vec<bool> {
            let fields = &self.g.cons[con.0 as usize].fields;
            values.iter().copied().chain((0..n).map(|k| fields.get(k).is_none_or(|f| !crate::core::is_type_former(&f.3)))).collect()
        };
        match t {
            Tm::Case(s, c) => match c.branches.first() {
                Some((con, n, body)) if self.g.is_plain_con(*con) => self.flat_case(s, *n, body, &|me: &Self, t: &Tm| me.type_code(t, &under(*con, *n))),
                Some((con, n, body)) if self.g.unboxed_field(*con).is_some() => {
                    let k = self.g.unboxed_field(*con).unwrap_or(0);
                    let mut ir = shift(&self.under(*n).type_code(body, &under(*con, *n)), 1, *n);
                    for j in (0..*n).rev() {
                        let v = if j == k { Ir::Var(j) } else { Ir::Erased };
                        ir = Ir::Let(Arc::new(v), Arc::new(ir));
                    }
                    Ir::Let(self.compile(s), Arc::new(ir))
                }
                _ => Ir::Case(
                    self.compile(s),
                    Arc::new(IrCase {
                        branches: c.branches.iter().map(|(con, n, b)| (*con, *n, Arc::new(self.under(*n).type_code(b, &under(*con, *n))))).collect(),
                        lits: c.lits.iter().map(|(l, b)| (lit_value(l), Arc::new(self.type_code(b, values)))).collect(),
                        default: c.default.as_ref().map(|d| Arc::new(self.type_code(d, values))),
                    }),
                ),
            },
            Tm::Let(_, m, ty, v, b) => {
                let is_type = crate::core::is_type_former(ty);
                let v = match m {
                    _ if is_type => Arc::new(self.type_code(v, values)),
                    Mult::Zero => Arc::new(Ir::Erased),
                    _ => self.compile(v),
                };
                let values: Vec<bool> = values.iter().copied().chain([!is_type]).collect();
                Ir::Let(v, Arc::new(self.under(1).type_code(b, &values)))
            }
            // A type constructor picked, then applied.
            Tm::App(f, a, ..) if matches!(t.head(), Tm::Case(..) | Tm::Let(..)) => self.type_apply(self.type_code(f, values), a, values),
            _ => self.descriptor_in(t, values),
        }
    }

    /// The type constructor described by `f` applied to `a`, a type or a
    /// value.
    fn type_apply(&self, f: Ir, a: &Tm, values: &[bool]) -> Ir {
        let env = (0..values.len()).map(Val::var).collect::<crate::core::Env>();
        let is_value = |l: usize| values.get(l).copied().unwrap_or(false);
        let a = match self.in_module(|| crate::core::is_value_arg(self.g, &eval(self.g, &env, a), &is_value)) {
            true => Ir::Tuple(vec![self.compile(a), Arc::new(marked_as(checkers_rt::desc::VALUE))]),
            false => self.type_code(a, values),
        };
        Ir::Prim(Op::TypeApply, vec![Arc::new(f), Arc::new(a)], false, crate::core::Pos::NONE)
    }

    /// A type argument's descriptor (#170): built from its arguments'
    /// descriptors, a type variable's word, or a dictionary's type.
    pub fn descriptor(&self, a: &Tm) -> Ir {
        let depth = max_var(a).map_or(0, |m| m + 1);
        self.descriptor_in(a, &vec![false; depth])
    }

    /// `descriptor`, under variables that may be values.
    fn descriptor_in(&self, a: &Tm, values: &[bool]) -> Ir {
        let env = (0..values.len()).map(Val::var).collect::<crate::core::Env>();
        let is_value = |l: usize| values.get(l).copied().unwrap_or(false);
        let d = self.in_module(|| crate::core::desc_at(self.g, &eval(self.g, &env, a), &is_value));
        if let Some(noted) = self.noted {
            noted.borrow_mut().push(d.clone());
        }
        self.desc_ir(&d, values)
    }

    /// The descriptor of type `t`, computed by running it (`Desc::Computed`).
    fn computed(&self, t: &Tm, values: &[bool]) -> Ir {
        let (h, args) = t.spine();
        match h {
            // A function giving a type: called with the arguments it takes
            // (`definition`), then what it gives applied to the rest.
            Tm::Def(d) => {
                let info = &self.g.defs[d.0 as usize];
                let (mut n, mut b) = (0, info.body.as_ref());
                while let Some(Tm::Lam(_, _, _, x)) = b {
                    n += 1;
                    b = Some(x);
                }
                // Given fewer, it is a type constructor: a function of the
                // others.
                if args.len() < n {
                    let more = n - args.len();
                    let mut call = crate::core::shift(t, more, 0);
                    for k in (0..more).rev() {
                        call = Tm::App(Rc::new(call), Rc::new(Tm::Var(k)), Icit::Expl, Mult::Many, crate::core::Pos::NONE);
                    }
                    let mut ty = &info.ty;
                    let mut inner = values.to_vec();
                    for k in 0..n {
                        let Tm::Pi(_, _, _, dom, cod, _) = ty else { break };
                        if k >= args.len() {
                            inner.push(!crate::core::is_type_former(dom));
                        }
                        ty = cod;
                    }
                    inner.resize(values.len() + more, false);
                    return (0..more).rev().fold(self.under(more).computed(&call, &inner), |b, _| type_fn(self.owner, b));
                }
                let mut ty = &info.ty;
                let given: Vec<Arc<Ir>> = args[..n]
                    .iter()
                    .map(|a| {
                        let mut is_type = false;
                        if let Tm::Pi(_, _, _, dom, cod, _) = ty {
                            is_type = crate::core::is_type_former(dom);
                            ty = cod;
                        }
                        if is_type { Arc::new(self.type_code(a, values)) } else { self.compile(a) }
                    })
                    .collect();
                let f = Ir::Global(*d);
                let call = if n == 0 { f } else { Ir::Call(Arc::new(f), given) };
                args[n..].iter().fold(call, |f, a| self.type_apply(f, a, values))
            }
            Tm::Case(..) | Tm::Let(..) => self.type_code(t, values),
            // A class's type in a dictionary that is itself read or built.
            Tm::Field(x, c, i, _) if self.dict_type_field(*c, *i) => {
                let f = self.class_type(x, *c, *i);
                args.iter().fold(f, |f, a| self.type_apply(f, a, values))
            }
            _ => Ir::Erased,
        }
    }

    /// A class's type, field `i` of the dictionary `d` of constructor `c`:
    /// its word.
    fn class_type(&self, d: &Tm, c: crate::core::ConId, i: usize) -> Ir {
        if self.g.unboxed_field(c) == Some(i) {
            self.go(d)
        } else {
            Ir::Field(self.compile(d), i)
        }
    }

    /// Field `i` of the dictionary at index `x`, of constructor `c`: the
    /// dictionary itself if that is its only kept field (#170).
    fn dict_field(&self, x: usize, c: crate::core::ConId, i: usize) -> Ir {
        if self.g.unboxed_field(c) == Some(i) {
            self.var(x)
        } else {
            Ir::Field(Arc::new(self.var(x)), i)
        }
    }

    fn desc_ir(&self, d: &crate::core::Desc, values: &[bool]) -> Ir {
        use crate::core::Desc;
        let depth = values.len();
        match d {
            Desc::Known(tag, args) if args.is_empty() => Ir::Lit(Lit::Num(*tag as i128)),
            Desc::Known(tag, args) => {
                let mut parts: Vec<Arc<Ir>> = args.iter().map(|x| Arc::new(self.desc_ir(x, values))).collect();
                parts.push(Arc::new(Ir::Lit(Lit::Num(*tag as i128))));
                Ir::Tuple(parts)
            }
            Desc::Var(level) if *level < depth => self.var(depth - 1 - level),
            Desc::Dict(level, c, i) if *level < depth => self.dict_field(depth - 1 - level, *c, *i),
            // A value, or a header's dictionary: computed here, and marked
            // as a value.
            Desc::Value(v) | Desc::Clause(v) => {
                let t = crate::core::quote(self.g, depth, v);
                Ir::Tuple(vec![Arc::new(self.go(&t)), Arc::new(marked_as(checkers_rt::desc::VALUE))])
            }
            Desc::Apply(level, args) if *level < depth => args.iter().fold(self.var(depth - 1 - level), |f, a| {
                Ir::Prim(Op::TypeApply, vec![Arc::new(f), Arc::new(self.desc_ir(a, values))], false, crate::core::Pos::NONE)
            }),
            Desc::Computed(v) => self.computed(&crate::core::quote(self.g, depth, v), values),
            // A function of one type or value, giving the descriptor.
            Desc::Fun(v) => match crate::core::quote(self.g, depth, &crate::core::force(self.g, v.clone())) {
                Tm::Lam(_, _, _, b) => {
                    let values: Vec<bool> = values.iter().copied().chain([false]).collect();
                    type_fn(self.owner, self.under(1).type_code(&b, &values))
                }
                t => self.computed(&t, values),
            },
            _ => Ir::Erased,
        }
    }

    /// Is this element type `U8`'s layout, so an element is a byte (#624)?
    fn is_bytes_elem(&self, ty: &Tm) -> bool {
        let depth = max_var(ty).map_or(0, |m| m + 1);
        let env = (0..depth).map(Val::var).collect::<crate::core::Env>();
        self.in_module(|| crate::core::layout_of(self.g, &eval(self.g, &env, ty))) == Ok(checkers_rt::array::Layout::U8 as u8)
    }

    /// Is this type term `String`? It may mention local variables and
    /// solved metas.
    fn is_string(&self, ty: &Tm) -> bool {
        let depth = max_var(ty).map_or(0, |m| m + 1);
        let env = (0..depth).map(Val::var).collect::<crate::core::Env>();
        let v = self.in_module(|| crate::core::force(self.g, eval(self.g, &env, ty)));
        matches!(v, Val::TyCon(id, _) if Some(id) == self.g.well_known.string)
    }

    /// Is this type term `Nat`? It may mention local variables and solved metas.
    fn is_nat(&self, ty: &Tm) -> bool {
        let depth = max_var(ty).map_or(0, |m| m + 1);
        let env = (0..depth).map(Val::var).collect::<crate::core::Env>();
        self.in_module(|| crate::core::is_nat(self.g, &eval(self.g, &env, ty)))
    }
}

/// `t`, under `depth` binders of the body of a closed function of
/// `args.len()` parameters, with those parameters replaced by `args`.
pub fn subst(t: &Tm, args: &[Tm], depth: usize) -> Tm {
    match t {
        Tm::Var(i) if *i >= depth && i - depth < args.len() => {
            crate::core::rename_free(&args[args.len() - 1 - (i - depth)], 0, &|x| x + depth)
        }
        Tm::Var(i) if *i >= depth => Tm::Var(i - args.len()),
        _ => t.map_sub(|x, n| subst(x, args, depth + n)),
    }
}


/// Shift the free de Bruijn indices of `ir` from `cutoff` on up by `k`.
/// `body` under a `let` for each of `args`, the first outermost: argument
/// `k`, code of the scope outside them all, is computed under the `let`s of
/// those before it, so its variables move past them.
fn bind_in_order(args: Vec<Ir>, body: Ir) -> Ir {
    args.iter().enumerate().rev().fold(body, |b, (k, v)| Ir::Let(Arc::new(shift(v, k, 0)), Arc::new(b)))
}

pub fn shift(ir: &Ir, k: usize, cutoff: usize) -> Ir {
    fn go(ir: &Ir, k: usize, depth: usize) -> Ir {
        let a = |x: &Arc<Ir>, d: usize| Arc::new(go(x, k, d));
        let all = |xs: &[Arc<Ir>], d: usize| xs.iter().map(|x| a(x, d)).collect::<Vec<_>>();
        match ir {
            Ir::Var(i) if *i >= depth => Ir::Var(i + k),
            Ir::Var(i) => Ir::Var(*i),
            Ir::Global(d) => Ir::Global(*d),
            Ir::Erased => Ir::Erased,
            Ir::Lit(v) => Ir::Lit(v.clone()),
            Ir::Lam(o, b) => Ir::Lam(*o, a(b, depth + 1)),
            Ir::Call(h, xs) => Ir::Call(a(h, depth), all(xs, depth)),
            Ir::Let(v, b) => Ir::Let(a(v, depth), a(b, depth + 1)),
            Ir::Tuple(xs) => Ir::Tuple(all(xs, depth)),
            Ir::Proj(x, i, r) => Ir::Proj(a(x, depth), *i, *r),
            Ir::Field(x, i) => Ir::Field(a(x, depth), *i),
            Ir::Con(c, xs) => Ir::Con(*c, all(xs, depth)),
            Ir::ConFn(c) => Ir::ConFn(*c),
            Ir::Prim(op, xs, n, pos) => Ir::Prim(*op, all(xs, depth), *n, *pos),
            Ir::Par(xs) => Ir::Par(all(xs, depth)),
            Ir::Case(s, c) => Ir::Case(
                a(s, depth),
                Arc::new(IrCase {
                    branches: c.branches.iter().map(|(con, n, b)| (*con, *n, a(b, depth + n))).collect(),
                    lits: c.lits.iter().map(|(l, b)| (l.clone(), a(b, depth))).collect(),
                    default: c.default.as_ref().map(|d| a(d, depth)),
                }),
            ),
            Ir::At(o, x) => Ir::At(*o, a(x, depth)),
            Ir::Fail(m) => Ir::Fail(m),
            Ir::Static(v, id) => Ir::Static(v.clone(), *id),
        }
    }
    go(ir, k, cutoff)
}

/// Field `field` of `dict`, a dictionary an instance's function builds
/// from all its arguments (`d` of `instance C (T a) : C a`): the value the
/// instance gives it, with the arguments put in.
pub fn known_dict_field(g: &Globals, dict: &Tm, con: ConId, field: usize) -> Option<Tm> {
    let (dh, dargs) = dict.spine();
    let Tm::Def(b) = dh else { return None };
    if !g.well_known.dict_fns.contains(b) {
        return None;
    }
    let mut built = g.defs.get(b.0 as usize)?.body.as_ref()?;
    let mut n = 0;
    while let Tm::Lam(_, _, _, x) = built {
        n += 1;
        built = x;
    }
    if n != dargs.len() {
        return None;
    }
    let (bh, fields) = built.spine_cloned();
    let (c, all) = match (built, bh) {
        (Tm::ConApp(c, v), _) => (*c, v.clone()),
        (_, Tm::Con(c)) if fields.len() == g.arity_con(*c) => (*c, fields),
        _ => return None,
    };
    if c != con {
        return None;
    }
    let np = g.arity_ty(g.cons[c.0 as usize].ty);
    let member = all.get(np + field)?;
    let dargs: Vec<Tm> = dargs.iter().map(|a| (***a).clone()).collect();
    Some(subst(member, &dargs, 0))
}

/// A class's function at a known instance's dictionary, as a direct
/// call of that instance's function (§14; and for its preconditions,
/// #225): `f {Seq (Array a)} xs` is
/// `Seq (Array a).f a xs`, the field the dictionary's function would
/// build, with the dictionary's arguments (its types and its context's
/// dictionaries). Building a dictionary does nothing but allocate, so
/// not building it changes no result; the call's own arguments are
/// passed in the same order. `None` when `t` isn't such a call.
pub fn known_instance(g: &Globals, t: &Tm) -> Option<Tm> {
    let wk = &g.well_known;
    let mut spine = Vec::new();
    let mut h = t;
    while let Tm::App(f, a, i, m, _) = h {
        spine.push((a.clone(), *i, *m));
        h = f;
    }
    spine.reverse();
    let Tm::Def(f) = h else { return None };
    if !wk.class_fns.contains(f) {
        return None;
    }
    // The class's function: `\ … {d} x y -> d.f x y`.
    let mut body = g.defs.get(f.0 as usize)?.body.as_ref()?;
    let mut mults = Vec::new();
    while let Tm::Lam(_, m, _, b) = body {
        mults.push(*m);
        body = b;
    }
    let k = mults.len();
    if spine.len() < k {
        return None;
    }
    let mut read = Vec::new();
    let mut r = body;
    while let Tm::App(g, a, i, m, _) = r {
        read.push((a.clone(), *i, *m));
        r = g;
    }
    read.reverse();
    let Tm::Field(x, con, field, _) = r else { return None };
    let Tm::Var(j) = **x else { return None };
    if j >= k {
        return None;
    }
    // Each parameter it keeps is passed once, in order: the call
    // evaluates the same arguments in the same order. An argument that
    // computes nothing (a variable, a literal, a dictionary built from
    // instances, as a class's function's own clauses pass theirs) may
    // be passed in another place.
    let mut passed = Vec::new();
    for (a, _, _) in &read {
        match **a {
            Tm::Var(v) if v < k && v != j && !passed.contains(&(k - 1 - v)) => passed.push(k - 1 - v),
            _ => return None,
        }
    }
    let kept: Vec<usize> = (0..k).filter(|p| mults[*p] != Mult::Zero && *p != k - 1 - j).collect();
    let passed_kept: Vec<usize> = passed.iter().copied().filter(|p| mults[*p] != Mult::Zero).collect();
    let mut sorted = passed_kept.clone();
    sorted.sort_unstable();
    let inert = |p: &usize| inert(g, &spine[*p].0) || known_dict(g, &spine[*p].0);
    let computed: Vec<usize> = passed_kept.iter().copied().filter(|p| !inert(p)).collect();
    if sorted != kept || computed.windows(2).any(|w| w[0] >= w[1]) {
        return None;
    }
    // The dictionary: an instance's function applied to all its arguments.
    let dict = &spine[k - 1 - j].0;
    let (dh, dargs) = dict.spine();
    let Tm::Def(b) = dh else { return None };
    if !wk.dict_fns.contains(b) {
        return None;
    }
    let mut built = g.defs.get(b.0 as usize)?.body.as_ref()?;
    let mut bmults = Vec::new();
    while let Tm::Lam(_, m, _, x) = built {
        bmults.push(*m);
        built = x;
    }
    if bmults.len() != dargs.len() {
        return None;
    }
    // Its kept arguments (the context's dictionaries) are dictionaries
    // in scope or known instances': values, computed by nothing else.
    if !dargs.iter().zip(&bmults).all(|(a, m)| *m == Mult::Zero || known_dict(g, a)) {
        return None;
    }
    let (bh, fields) = built.spine_cloned();
    let (c, all) = match (built, bh) {
        (Tm::ConApp(c, v), _) => (*c, v.clone()),
        (_, Tm::Con(c)) if fields.len() == g.arity_con(*c) => (*c, fields),
        _ => return None,
    };
    if c != *con {
        return None;
    }
    let np = g.arity_ty(g.cons[c.0 as usize].ty);
    let member = all.get(np + field)?;
    let dargs: Vec<Tm> = dargs.iter().map(|a| (***a).clone()).collect();
    let mut out = subst(member, &dargs, 0);
    let mut args = Vec::new();
    for (a, i, m) in &read {
        let Tm::Var(v) = **a else { return None };
        args.push((spine[k - 1 - v].0.clone(), *i, *m));
    }
    args.extend(spine[k..].iter().cloned());
    // A field of a polymorphic function (a class over a type
    // constructor) takes its own types first: they are erased, so
    // substituted.
    let mut args = args.into_iter().peekable();
    while let (Tm::Lam(_, Mult::Zero, _, b), Some(_)) = (&out, args.peek()) {
        let (a, _, _) = args.next()?;
        out = subst(b, &[(*a).clone()], 0);
    }
    Some(args.fold(out, |f, (a, i, m)| Tm::App(Rc::new(f), a, i, m, crate::core::Pos::NONE)))
}

/// A term that computes nothing: a variable, a literal, or a constant whose
/// value is known at compile time (which is compiled as that value, §8.9).
/// The positions of `d`'s leading binders that are types or type
/// constructors: an argument there is nothing when the program runs but
/// its layout or descriptor, given where it is passed.
fn type_params(g: &Globals, d: DefId) -> std::collections::BTreeSet<usize> {
    let mut out = std::collections::BTreeSet::new();
    let Some(info) = g.defs.get(d.0 as usize) else { return out };
    let mut t = &info.ty;
    let mut n = 0;
    while let Tm::Pi(_, _, _, dom, body, _) = t {
        if crate::core::is_type_former(dom) {
            out.insert(n);
        }
        t = body;
        n += 1;
    }
    out
}

/// The last word of a descriptor that isn't a type's: `VALUE` or `FUN`.
fn marked_as(id: u32) -> Ir {
    Ir::Lit(Lit::Num(checkers_rt::desc::tag(Some(id), 0) as i128))
}

/// The descriptor of a type constructor that is a function, whose `body`
/// is under its parameter.
fn type_fn(owner: Option<DefId>, body: Ir) -> Ir {
    Ir::Tuple(vec![Arc::new(Ir::Lam(owner, Arc::new(body))), Arc::new(marked_as(checkers_rt::desc::FUN))])
}

pub fn inert(g: &Globals, t: &Tm) -> bool {
    match t {
        Tm::Var(_) | Tm::Lit(_) => true,
        Tm::Def(d) => crate::core::known_const(g, *d).is_some(),
        _ => false,
    }
}

/// A dictionary computed by nothing but building dictionaries: a
/// variable, or an instance's function applied to such dictionaries
/// and types.
pub fn known_dict(g: &Globals, t: &Tm) -> bool {
    match t.spine() {
        (Tm::Var(_), args) => args.is_empty(),
        (Tm::Def(b), args) if g.well_known.dict_fns.contains(b) => {
            let mut built = g.defs.get(b.0 as usize).and_then(|i| i.body.as_ref());
            args.iter().all(|a| match built {
                Some(Tm::Lam(_, m, _, x)) => {
                    built = Some(x);
                    *m == Mult::Zero || known_dict(g, a)
                }
                _ => false,
            })
        }
        _ => false,
    }
}


impl Ir {
    /// The immediate subterms, each with the number of variables it is under
    /// that `self` binds.
    pub fn subterms(&self) -> Vec<(&Ir, usize)> {
        match self {
            Ir::Var(_) | Ir::Global(_) | Ir::Erased | Ir::Lit(_) | Ir::ConFn(_) | Ir::Fail(_) | Ir::Static(..) => Vec::new(),
            Ir::Lam(_, b) => vec![(&**b, 1)],
            Ir::Call(h, xs) => std::iter::once(&**h).chain(xs.iter().map(|x| &**x)).map(|x| (x, 0)).collect(),
            Ir::Let(v, b) => vec![(&**v, 0), (&**b, 1)],
            Ir::Tuple(xs) | Ir::Con(_, xs) | Ir::Prim(_, xs, _, _) | Ir::Par(xs) => xs.iter().map(|x| (&**x, 0)).collect(),
            Ir::Proj(x, _, _) | Ir::Field(x, _) | Ir::At(_, x) => vec![(&**x, 0)],
            Ir::Case(s, c) => {
                let mut out = vec![(&**s, 0)];
                out.extend(c.branches.iter().map(|(_, n, b)| (&**b, *n)));
                out.extend(c.lits.iter().map(|(_, b)| (&**b, 0)));
                out.extend(c.default.iter().map(|d| (&**d, 0)));
                out
            }
        }
    }

    /// The same node with each immediate subterm `s` replaced by `f(s, k)`,
    /// `k` being the number of variables `self` binds around it.
    pub fn map_subterms(&self, mut f: impl FnMut(&Ir, usize) -> Ir) -> Ir {
        let mut a = |x: &Arc<Ir>, k: usize| Arc::new(f(x, k));
        match self {
            Ir::Var(i) => Ir::Var(*i),
            Ir::Global(d) => Ir::Global(*d),
            Ir::Erased => Ir::Erased,
            Ir::Lit(v) => Ir::Lit(v.clone()),
            Ir::ConFn(c) => Ir::ConFn(*c),
            Ir::Fail(m) => Ir::Fail(m),
            Ir::Static(v, id) => Ir::Static(v.clone(), *id),
            Ir::Lam(o, b) => Ir::Lam(*o, a(b, 1)),
            Ir::Call(h, xs) => {
                let h = a(h, 0);
                Ir::Call(h, xs.iter().map(|x| a(x, 0)).collect())
            }
            Ir::Let(v, b) => {
                let v = a(v, 0);
                Ir::Let(v, a(b, 1))
            }
            Ir::Tuple(xs) => Ir::Tuple(xs.iter().map(|x| a(x, 0)).collect()),
            Ir::Con(c, xs) => Ir::Con(*c, xs.iter().map(|x| a(x, 0)).collect()),
            Ir::Prim(op, xs, n, pos) => Ir::Prim(*op, xs.iter().map(|x| a(x, 0)).collect(), *n, *pos),
            Ir::Par(xs) => Ir::Par(xs.iter().map(|x| a(x, 0)).collect()),
            Ir::Proj(x, i, r) => Ir::Proj(a(x, 0), *i, *r),
            Ir::Field(x, i) => Ir::Field(a(x, 0), *i),
            Ir::At(o, x) => Ir::At(*o, a(x, 0)),
            Ir::Case(s, c) => {
                let s = a(s, 0);
                let branches = c.branches.iter().map(|(con, n, b)| (*con, *n, a(b, *n))).collect();
                let lits = c.lits.iter().map(|(l, b)| (l.clone(), a(b, 0))).collect();
                let default = c.default.as_ref().map(|d| a(d, 0));
                Ir::Case(s, Arc::new(IrCase { branches, lits, default }))
            }
        }
    }
}

/// `t` without the reads of a field that its value is stored as (a
/// one-field type's, #170), which erasure leaves out: `m.run` is `m`.
pub fn stored<'t>(g: &Globals, mut t: &'t Tm) -> &'t Tm {
    while let Tm::Field(x, c, i, _) = t {
        if g.unboxed_field(*c) != Some(*i) {
            break;
        }
        t = x;
    }
    t
}

/// The body to run for `d`: generated, or elaborated.
pub fn body_of(g: &Globals, d: DefId) -> Option<Tm> {
    if let Some(b) = action_body(g, d) {
        return Some(b);
    }
    let info = g.defs.get(d.0 as usize)?;
    let body = info.body.clone()?;
    Some(world_taken(g, &info.ty, body))
}

/// A function whose result is an action (`Io a`, §8) takes the world as
/// one more parameter, applying its body to it: `f x = act` is compiled as
/// `f x w = act w`. Its calls by the runtime, and its body once `bind`'s is
/// inlined, are then code run in order, not closures built and applied
/// (§14). What the body computes before the action is computed each time
/// the action runs; it is pure, so only its cost may differ. A body with
/// fewer parameters than its type (`f = g`) is left as it is.
fn world_taken(g: &Globals, ty: &Tm, body: Tm) -> Tm {
    let mut n = 0;
    let mut t = crate::core::eval(g, &crate::core::Env::new(), ty);
    while let crate::core::Val::Pi(_, _, _, _, c, _) = crate::core::force_meta(g, t.clone()) {
        t = crate::core::apply_closure(g, &c, crate::core::Val::var(n));
        n += 1;
    }
    if !stored_as_action(g, t, n) {
        return body;
    }
    let mut binders = Vec::new();
    let mut inner = &body;
    for _ in 0..n {
        let Tm::Lam(x, m, i, b) = inner else { return body };
        binders.push((x.clone(), *m, *i));
        inner = b;
    }
    let app = Tm::App(Rc::new(crate::core::rename_free(inner, 0, &|v| v + 1)), Rc::new(Tm::Var(0)), Icit::Expl, Mult::Many, crate::core::Pos::NONE);
    let body = Tm::Lam(Rc::from("w"), Mult::Many, Icit::Expl, Rc::new(app));
    binders.into_iter().rev().fold(body, |b, (x, m, i)| Tm::Lam(x, m, i, Rc::new(b)))
}

/// Whether a value of type `t` (under `n` variables) is stored as an
/// action: `Io a`, or a type with one constructor whose one field kept at
/// run time is stored as one (`IoResult e a`, a record of an `Io (Result e
/// a)`), which erasure leaves out (§13.1).
fn stored_as_action(g: &Globals, mut t: crate::core::Val, n: usize) -> bool {
    let mut seen = std::collections::HashSet::new();
    loop {
        let crate::core::Val::TyCon(c, args) = crate::core::force_meta(g, t) else { return false };
        if Some(c) == g.well_known.io || Some(c) == g.well_known.io_once {
            return true;
        }
        // A type stored as itself, through its field, is no action.
        if !seen.insert(c) {
            return false;
        }
        let [con] = g.tys[c.0 as usize].ctors[..] else { return false };
        let Some(k) = g.unboxed_field(con) else { return false };
        // The field's type, in the context of the type's parameters and
        // the earlier fields (unknown here).
        let mut env: Vec<crate::core::Val> = args.iter().cloned().collect();
        env.extend((0..k).map(|i| crate::core::Val::var(n + i)));
        t = crate::core::eval(g, &crate::core::Env::from(env), &g.cons[con.0 as usize].fields[k].3);
    }
}

/// The builtins compiled from code the compiler writes, not called in the
/// runtime: `Io`'s `pure` and `bind` (§8). An action is a function of the
/// world, so that a chain of `bind`s is code run in order once inlined.
pub const COMPILED: [&str; 2] = ["std.io.Applicative Io.pure", "std.io.Monad Io.bind"];

/// The code of one of `COMPILED`: `pure x` is `\w -> x`, and `bind act k`
/// is `\w -> k (act w) w`, after the parameters its type gives it.
fn action_body(g: &Globals, d: DefId) -> Option<Tm> {
    let info = g.defs.get(d.0 as usize)?;
    if &*info.module != "std.io" || info.body.is_some() {
        return None;
    }
    let bind = match &*info.name {
        "Applicative Io.pure" => false,
        "Monad Io.bind" => true,
        _ => return None,
    };
    let mut binders = Vec::new();
    let mut t = &info.ty;
    while let Tm::Pi(x, m, i, _, b, _) = t {
        binders.push((x.clone(), *m, *i));
        t = b;
    }
    // The run-time parameters, the last ones: `x`, or `act` and `k`.
    let app = |f: Tm, a: Tm| Tm::App(Rc::new(f), Rc::new(a), Icit::Expl, Mult::Many, crate::core::Pos::NONE);
    let body = if bind {
        // Under the parameters and `w`: `w` is 0, `k` 1, `act` 2.
        app(app(Tm::Var(1), app(Tm::Var(2), Tm::Var(0))), Tm::Var(0))
    } else {
        Tm::Var(1)
    };
    let body = Tm::Lam(Rc::from("w"), Mult::Many, Icit::Expl, Rc::new(body));
    Some(binders.into_iter().rev().fold(body, |b, (x, m, i)| Tm::Lam(x, m, i, Rc::new(b))))
}

/// The definitions code refers to.
pub fn globals_in(ir: &Ir, out: &mut Vec<DefId>) {
    match ir {
        Ir::Global(d) => out.push(*d),
        Ir::Lam(_, b) => globals_in(b, out),
        Ir::Call(h, xs) => {
            globals_in(h, out);
            xs.iter().for_each(|x| globals_in(x, out));
        }
        Ir::Let(a, b) => {
            globals_in(a, out);
            globals_in(b, out);
        }
        Ir::Tuple(xs) | Ir::Con(_, xs) | Ir::Prim(_, xs, _, _) | Ir::Par(xs) => xs.iter().for_each(|x| globals_in(x, out)),
        Ir::Proj(x, _, _) | Ir::Field(x, _) | Ir::At(_, x) => globals_in(x, out),
        // The functions static data holds.
        Ir::Static(v, id) => {
            for x in v.reachable(*id) {
                match v.node(x) {
                    super::lower::SNode::Global(d) => out.push(DefId(*d)),
                    super::lower::SNode::Lam(code) => globals_in(&code.ir, out),
                    _ => {}
                }
            }
        }
        Ir::Case(s, c) => {
            globals_in(s, out);
            c.branches.iter().for_each(|(_, _, b)| globals_in(b, out));
            c.lits.iter().for_each(|(_, b)| globals_in(b, out));
            if let Some(d) = &c.default {
                globals_in(d, out);
            }
        }
        _ => {}
    }
}

/// What `write_text` asks its caller to name: a definition, a
/// constructor, static data, or whose code a part is.
pub enum Named<'a> {
    Def(DefId),
    Con(ConId),
    Static(&'a Arc<super::lower::Static>, u32),
    Owner(Option<DefId>),
}

/// Code written exactly, as text: equal texts, equal code. `name` writes
/// what the text names (`None`: it can't, and neither can the text).
/// Recursive over the code's nesting, as compiling it is.
pub fn write_text(ir: &Ir, name: &mut dyn FnMut(Named, &mut String) -> Option<()>, out: &mut String) -> Option<()> {
    use std::fmt::Write;
    let list = |xs: &[Arc<Ir>], name: &mut dyn FnMut(Named, &mut String) -> Option<()>, out: &mut String| -> Option<()> {
        out.push('(');
        for x in xs {
            write_text(x, name, out)?;
            out.push(',');
        }
        out.push(')');
        Some(())
    };
    match ir {
        Ir::Var(i) => write!(out, "v{i}").unwrap(),
        Ir::Global(d) => name(Named::Def(*d), out)?,
        Ir::Erased => out.push('_'),
        Ir::Lit(Lit::Num(n)) => write!(out, "{n}").unwrap(),
        Ir::Lit(Lit::Big(s)) => write!(out, "big{s}").unwrap(),
        Ir::Lit(Lit::Str(s)) => write!(out, "{s:?}").unwrap(),
        Ir::Lit(Lit::Bytes(b)) => write!(out, "b{b:?}").unwrap(),
        Ir::Lam(o, b) => {
            out.push('\\');
            name(Named::Owner(*o), out)?;
            out.push('.');
            write_text(b, name, out)?;
        }
        Ir::Call(h, xs) => {
            out.push('@');
            write_text(h, name, out)?;
            list(xs, name, out)?;
        }
        Ir::Let(v, b) => {
            out.push_str("let ");
            write_text(v, name, out)?;
            out.push(';');
            write_text(b, name, out)?;
        }
        Ir::Tuple(xs) => {
            out.push('t');
            list(xs, name, out)?;
        }
        Ir::Proj(x, i, r) => {
            write!(out, "proj{i}{r} ").unwrap();
            write_text(x, name, out)?;
        }
        Ir::Field(x, i) => {
            write!(out, "field{i} ").unwrap();
            write_text(x, name, out)?;
        }
        Ir::Con(c, xs) => {
            out.push('c');
            name(Named::Con(*c), out)?;
            list(xs, name, out)?;
        }
        Ir::ConFn(c) => {
            out.push('f');
            name(Named::Con(*c), out)?;
        }
        Ir::Prim(op, xs, nat, _) => {
            write!(out, "{op:?}{nat}").unwrap();
            list(xs, name, out)?;
        }
        Ir::Par(xs) => {
            out.push_str("par");
            list(xs, name, out)?;
        }
        Ir::Case(s, c) => {
            out.push_str("case ");
            write_text(s, name, out)?;
            out.push('{');
            for (con, n, b) in &c.branches {
                name(Named::Con(*con), out)?;
                write!(out, " {n}->").unwrap();
                write_text(b, name, out)?;
                out.push(';');
            }
            for (l, b) in &c.lits {
                write_text(&Ir::Lit(l.clone()), name, out)?;
                out.push_str("->");
                write_text(b, name, out)?;
                out.push(';');
            }
            if let Some(d) = &c.default {
                out.push_str("_->");
                write_text(d, name, out)?;
            }
            out.push('}');
        }
        Ir::At(o, x) => {
            out.push_str("at ");
            name(Named::Owner(*o), out)?;
            out.push(' ');
            write_text(x, name, out)?;
        }
        Ir::Fail(m) => write!(out, "fail{m:?}").unwrap(),
        Ir::Static(v, id) => name(Named::Static(v, *id), out)?,
    }
    Some(())
}

/// The free variables of `ir`, as indices outside it.
pub fn free_vars(ir: &Ir, out: &mut std::collections::BTreeSet<usize>) {
    fn go(ir: &Ir, depth: usize, out: &mut std::collections::BTreeSet<usize>) {
        match ir {
            Ir::Var(i) if *i >= depth => {
                out.insert(i - depth);
            }
            _ => {
                for (x, n) in ir.subterms() {
                    go(x, depth + n, out);
                }
            }
        }
    }
    go(ir, 0, out)
}

/// `ir` with each definition `d` it refers to replaced by `f(d)`, where
/// that is some closed code.
pub fn map_globals(ir: &Ir, f: &dyn Fn(DefId) -> Option<Ir>) -> Ir {
    match ir {
        Ir::Global(d) => f(*d).unwrap_or(Ir::Global(*d)),
        _ => ir.map_subterms(|x, _| map_globals(x, f)),
    }
}

/// `ir` with each free variable `i` renamed to `f(i)`.
pub fn rename(ir: &Ir, f: &dyn Fn(usize) -> usize) -> Ir {
    fn go(ir: &Ir, f: &dyn Fn(usize) -> usize, depth: usize) -> Ir {
        match ir {
            Ir::Var(i) if *i >= depth => Ir::Var(f(i - depth) + depth),
            _ => ir.map_subterms(|x, n| go(x, f, depth + n)),
        }
    }
    go(ir, f, 0)
}

/// `ir`, under `m` lambdas, with the variables they bind replaced by
/// closed code `args` (the first lambda's by the first): the body.
pub fn apply_closed(ir: &Ir, args: &[Arc<Ir>]) -> Ir {
    fn go(ir: &Ir, args: &[Arc<Ir>], depth: usize) -> Ir {
        let m = args.len();
        match ir {
            Ir::Var(i) if *i >= depth && i - depth < m => shift(&args[m - 1 - (i - depth)], 0, 0),
            Ir::Var(i) if *i >= depth => Ir::Var(i - m),
            _ => ir.map_subterms(|x, n| go(x, args, depth + n)),
        }
    }
    let mut b = ir;
    for _ in args {
        match b {
            Ir::Lam(_, x) => b = x,
            _ => unreachable!("code under as many lambdas as arguments"),
        }
    }
    go(b, args, 0)
}

/// Code shown as the type checker shows a term (`core::show`), at
/// precedence `p` (0: anywhere, 1: an operand, 2: an argument): a known
/// lambda's code (§8.9), with `names` the text of each variable in scope
/// (the values it captured, then its parameters'). Erased arguments aren't
/// shown; a variable is named as it is bound, the first of `x`, `y`, `z`,
/// `w`, `x1`, … not in scope.
pub fn show_code(g: &Globals, ir: &Ir, names: &mut Vec<String>, p: u8) -> String {
    show_code_with(g, ir, names, p, &|d| g.defs.get(d.0 as usize).map(|i| i.name.to_string()))
}

/// `show_code`, with each definition's function named by `global` (`_`
/// where it gives none): a copy of one too (`ckc stage`).
pub fn show_code_with(g: &Globals, ir: &Ir, names: &mut Vec<String>, p: u8, global: &dyn Fn(DefId) -> Option<String>) -> String {
    let show_code = |g: &Globals, ir: &Ir, names: &mut Vec<String>, p: u8| show_code_with(g, ir, names, p, global);
    let paren = |c: bool, s: String| if c { format!("({s})") } else { s };
    let fresh = |names: &Vec<String>| {
        (0..).map(|k| if k < 4 { ["x", "y", "z", "w"][k].to_string() } else { format!("{}{}", ["x", "y", "z", "w"][k % 4], k / 4) }).find(|x| !names.contains(x)).expect("a name")
    };
    let con_name = |c: ConId| g.cons[c.0 as usize].name.to_string();
    match ir {
        Ir::Var(i) => names.get(names.len().wrapping_sub(1 + i)).cloned().unwrap_or_else(|| "_".into()),
        Ir::Global(d) => global(*d).unwrap_or_else(|| "_".into()),
        Ir::Erased | Ir::Fail(_) => "_".into(),
        Ir::Lit(Lit::Num(n)) => n.to_string(),
        Ir::Lit(Lit::Big(s)) => s.to_string(),
        Ir::Lit(Lit::Str(s)) => format!("{s:?}"),
        Ir::Lit(Lit::Bytes(b)) => format!("b{:?}", String::from_utf8_lossy(b)),
        Ir::Lam(_, b) => {
            let x = fresh(names);
            names.push(x.clone());
            let s = format!("\\{x} -> {}", show_code(g, b, names, 0));
            names.pop();
            paren(p > 0, s)
        }
        Ir::Call(h, args) => {
            let args: Vec<&Arc<Ir>> = args.iter().filter(|a| !matches!(***a, Ir::Erased)).collect();
            if args.is_empty() {
                return show_code(g, h, names, p);
            }
            let mut s = show_code(g, h, names, 2);
            for a in args {
                s += " ";
                s += &show_code(g, a, names, 2);
            }
            paren(p > 1, s)
        }
        Ir::Let(v, b) => {
            let vs = show_code(g, v, names, 0);
            let x = fresh(names);
            names.push(x.clone());
            let s = format!("let {x} = {vs}; {}", show_code(g, b, names, 0));
            names.pop();
            paren(p > 0, s)
        }
        Ir::Tuple(xs) => format!("({})", xs.iter().map(|x| show_code(g, x, names, 0)).collect::<Vec<_>>().join(", ")),
        Ir::Proj(x, i, _) | Ir::Field(x, i) => format!("{}.{i}", show_code(g, x, names, 2)),
        Ir::At(_, x) => show_code(g, x, names, p),
        Ir::ConFn(c) => con_name(*c),
        Ir::Con(c, xs) => {
            let xs: Vec<&Arc<Ir>> = xs.iter().filter(|a| !matches!(***a, Ir::Erased)).collect();
            if Some(*c) == g.well_known.cons && xs.len() == 2 {
                return paren(p > 0, format!("{} :: {}", show_code(g, xs[0], names, 2), show_code(g, xs[1], names, 1)));
            }
            if xs.is_empty() {
                return if Some(*c) == g.well_known.nil { "[]".into() } else { con_name(*c) };
            }
            let args: Vec<String> = xs.iter().map(|x| show_code(g, x, names, 2)).collect();
            paren(p > 1, format!("{} {}", con_name(*c), args.join(" ")))
        }
        Ir::Prim(op, xs, _, _) => {
            let sym = match op {
                Op::Add => "+",
                Op::Sub => "-",
                Op::Mul => "*",
                Op::Div => "/",
                Op::Rem => "%",
                Op::Eq => "==",
                Op::Ne => "!=",
                Op::Lt => "<",
                Op::Le => "<=",
                Op::Gt => ">",
                Op::Ge => ">=",
                Op::Concat => "++",
                _ => "",
            };
            match (op, xs.as_slice()) {
                (_, [a, b]) if !sym.is_empty() => paren(p > 0, format!("{} {sym} {}", show_code(g, a, names, 2), show_code(g, b, names, 2))),
                (Op::Neg, [a]) => format!("-{}", show_code(g, a, names, 2)),
                // An array's layout is how it is stored, not what it holds.
                (Op::ArrayOf, [_, xs @ ..]) | (Op::StringOf, xs) => {
                    format!("[{}]", xs.iter().map(|x| show_code(g, x, names, 0)).collect::<Vec<_>>().join(", "))
                }
                (Op::Index, [a, i, ..]) => format!("{}[{}]", show_code(g, a, names, 2), show_code(g, i, names, 0)),
                _ => {
                    let name = if matches!(op, Op::Len) { "len".to_string() } else { format!("{op:?}").to_lowercase() };
                    let args: Vec<String> = xs.iter().map(|x| show_code(g, x, names, 2)).collect();
                    paren(p > 1, format!("{name} {}", args.join(" ")))
                }
            }
        }
        Ir::Par(xs) => paren(p > 1, format!("par ({})", xs.iter().map(|x| show_code(g, x, names, 0)).collect::<Vec<_>>().join(", "))),
        Ir::Case(s, c) => {
            let wk = &g.well_known;
            let arm = |con: Option<ConId>| c.branches.iter().find(|(b, n, _)| Some(*b) == con && *n == 0).map(|(_, _, b)| b);
            if let (Some(t), Some(f), true) = (arm(wk.true_con), arm(wk.false_con), c.branches.len() == 2) {
                let s = format!("if {} then {} else {}", show_code(g, s, names, 0), show_code(g, t, names, 0), show_code(g, f, names, 0));
                return paren(p > 0, s);
            }
            // One line: `match s (P -> e; Q -> f)`.
            let mut arms = Vec::new();
            for (con, n, b) in &c.branches {
                let ci = &g.cons[con.0 as usize];
                let mut xs = Vec::new();
                for k in 0..*n {
                    let x = fresh(names);
                    names.push(x.clone());
                    if ci.fields.get(k).is_none_or(|f| f.1 != crate::core::Mult::Zero) {
                        xs.push(x);
                    }
                }
                let pat = if Some(*con) == wk.cons && xs.len() == 2 {
                    format!("{} :: {}", xs[0], xs[1])
                } else if Some(*con) == wk.nil {
                    "[]".to_string()
                } else if xs.is_empty() {
                    con_name(*con)
                } else {
                    format!("{} {}", con_name(*con), xs.join(" "))
                };
                arms.push(format!("{pat} -> {}", show_code(g, b, names, 0)));
                names.truncate(names.len() - n);
            }
            for (l, b) in &c.lits {
                arms.push(format!("{} -> {}", show_code(g, &Ir::Lit(l.clone()), names, 0), show_code(g, b, names, 0)));
            }
            if let Some(d) = &c.default {
                arms.push(format!("_ -> {}", show_code(g, d, names, 0)));
            }
            paren(p > 0, format!("match {} ({})", show_code(g, s, names, 0), arms.join("; ")))
        }
        Ir::Static(v, id) => show_static(g, v, *id, p),
    }
}

/// Static data shown as `show_code` shows code. Recursive over the value's
/// depth: code holds small values.
pub fn show_static(g: &Globals, v: &Arc<super::lower::Static>, id: u32, p: u8) -> String {
    use super::lower::SNode;
    use checkers_rt::word as w;
    let paren = |c: bool, s: String| if c { format!("({s})") } else { s };
    match v.node(id) {
        SNode::Word(x) if w::is_int(*x) => w::int_of(*x).to_string(),
        SNode::Word(x) if *x == w::UNIT => "()".into(),
        SNode::Word(x) if *x & 7 == 2 => {
            let c = ConId((*x >> 3) as u32);
            if Some(c) == g.well_known.nil { "[]".into() } else { g.cons[c.0 as usize].name.to_string() }
        }
        SNode::Word(_) => "_".into(),
        SNode::Big(n) => n.to_string(),
        SNode::Bytes(b) => match std::str::from_utf8(b) {
            Ok(s) => format!("{s:?}"),
            Err(_) => format!("b{:?}", String::from_utf8_lossy(b)),
        },
        SNode::Global(d) => g.defs[*d as usize].name.to_string(),
        SNode::ConFn(c) => g.cons[*c as usize].name.to_string(),
        SNode::Lam(code) => show_code(g, &code.ir, &mut Vec::new(), p),
        SNode::Code(_) => "<function>".into(),
        SNode::Array { elems, .. } => format!("[{}]", elems.iter().map(|e| show_static(g, v, *e, 0)).collect::<Vec<_>>().join(", ")),
        SNode::Obj { kind, fields, .. } if *kind == w::K_TUPLE => format!("({})", fields.iter().map(|e| show_static(g, v, *e, 0)).collect::<Vec<_>>().join(", ")),
        SNode::Obj { kind, tag, fields } if *kind == w::K_CON => {
            let c = ConId(*tag as u32);
            if Some(c) == g.well_known.cons && fields.len() == 2 {
                return paren(p > 0, format!("{} :: {}", show_static(g, v, fields[0], 2), show_static(g, v, fields[1], 1)));
            }
            let args: Vec<String> = fields.iter().filter(|f| !matches!(v.node(**f), SNode::Word(x) if *x == w::ERASED)).map(|f| show_static(g, v, *f, 2)).collect();
            paren(p > 1 && !args.is_empty(), format!("{} {}", g.cons[c.0 as usize].name, args.join(" ")).trim_end().to_string())
        }
        SNode::Obj { kind, .. } if *kind == w::K_SIZE => "<size>".into(),
        SNode::Obj { fields, .. } => {
            let parts: Vec<String> = fields.iter().map(|f| show_static(g, v, *f, 2)).collect();
            paren(p > 1, parts.join(" "))
        }
    }
}
