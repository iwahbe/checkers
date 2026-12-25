//! What running closed code reaches when it runs at compile time (§8.9,
//! §12): the definitions its code mentions, through their bodies, and what
//! the runtime calls of the program's own code, which no code mentions. The
//! runtime's printer (`std.string`'s `debug`, §9.11) calls a type's own
//! `Debug` instance, and it and `size` (§5.3) call the functions computing
//! the types of fields from earlier ones.
//!
//! Which of those a run may call is decided by the types it has
//! descriptors of (§14). Those are noted by the code that builds them
//! (`Compiler::noting`), so nothing here says on its own which types a value
//! may be shown by.

use super::ir::Compiler;
use crate::core::{desc_of, eval, field_type, ConId, DefId, Desc, Env, FieldType, Globals, Mentions, Tm, TyId, Val};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// The program's code the runtime may call during a run.
#[derive(Clone, Default, Debug)]
pub struct Called {
    /// Hand-written `Debug` instances' functions.
    pub insts: BTreeSet<DefId>,
    /// Fields, by constructor, whose types are computed from earlier ones:
    /// the functions computing them.
    pub fields: BTreeSet<(ConId, usize)>,
}

impl Called {
    /// All of the program's.
    pub fn all(g: &Globals) -> Called {
        Called {
            insts: g.shown_by().map(|(_, d)| *d).collect(),
            fields: super::field_fns(g).into_iter().map(|(c, k, _)| (c, k)).collect(),
        }
    }

    pub fn add(&mut self, o: Called) {
        self.insts.extend(o.insts);
        self.fields.extend(o.fields);
    }
}

/// The types some code describes.
#[derive(Default)]
pub struct Described {
    tys: BTreeSet<TyId>,
    /// Whether it describes one not worked out, whose values are shown by
    /// their constructors.
    stuck: bool,
}

/// What each definition's code describes, kept between walks of one program.
pub type Memo = Rc<RefCell<HashMap<DefId, Rc<Described>>>>;

/// Something a run reaches.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reached {
    Def(DefId),
    /// The type of this constructor's field, computed from earlier ones.
    Field(ConId, usize),
}

/// Code to look through for the types it describes.
enum Code {
    Term(Tm),
    Def(DefId),
    Field(ConId, usize, Tm),
}

/// A walk over what running closed code reaches, each thing once. Whoever
/// walks says of each definition whether to go on into it (`enter`), or
/// that what its code mentions is known already (`pass`).
pub struct Reach<'g> {
    g: &'g Globals,
    memo: Memo,
    todo: Vec<Reached>,
    seen: HashSet<DefId>,
    /// The code reached: looked through once it runs the printer or `size`.
    code: Vec<Code>,
    passed: Vec<DefId>,
    /// Whether it runs the printer, `size`, or the printer's derived form,
    /// which the sides of a false closed lemma are shown in: of the
    /// instances, that calls the standard library's alone.
    prints: bool,
    measures: bool,
    derives: bool,
    /// The types described, and those mentioned: a value of a type not
    /// worked out is of one of these.
    tys: BTreeSet<TyId>,
    stuck: bool,
    mentioned: HashSet<TyId>,
    /// The types whose fields' types were looked at.
    opened: HashSet<TyId>,
    called: Called,
}

impl<'g> Reach<'g> {
    pub fn new(g: &'g Globals, memo: Memo) -> Reach<'g> {
        Reach {
            g,
            memo,
            todo: Vec::new(),
            seen: HashSet::new(),
            code: Vec::new(),
            passed: Vec::new(),
            prints: false,
            measures: false,
            derives: false,
            tys: BTreeSet::new(),
            stuck: false,
            mentioned: HashSet::new(),
            opened: HashSet::new(),
            called: Called::default(),
        }
    }

    /// Closed code `t` runs.
    pub fn run(&mut self, t: &Tm) {
        self.mention(t);
        self.code.push(Code::Term(t.clone()));
    }

    /// A value of closed type `ty` is shown in the derived form.
    pub fn derive(&mut self, ty: &Tm) {
        self.derives = true;
        self.mention(ty);
        let d = describe(&[desc_of(self.g, &eval(self.g, &Env::new(), ty))], self.g, false);
        self.add(&d);
    }

    /// Something reached and not given before.
    pub fn next_reached(&mut self) -> Option<Reached> {
        loop {
            if let Some(x) = self.todo.pop() {
                return Some(x);
            }
            if !self.calls() {
                return None;
            }
            for d in std::mem::take(&mut self.passed) {
                self.enter(d);
            }
            for c in std::mem::take(&mut self.code) {
                self.look(c);
            }
            let (tys, looked) = (self.tys.len(), self.opened.len() + self.called.insts.len());
            self.call();
            if self.todo.is_empty() && self.code.is_empty() && self.tys.len() == tys && self.opened.len() + self.called.insts.len() == looked {
                return None;
            }
        }
    }

    /// Whether the runtime calls the program's code, if it has any to call:
    /// a type described then matters wherever it is.
    pub fn calls(&self) -> bool {
        self.prints || self.measures || self.derives
    }

    /// What the runtime may call, once `next_reached` has given everything.
    pub fn called(self) -> Called {
        self.called
    }

    /// The definitions given.
    pub fn defs(&self) -> &HashSet<DefId> {
        &self.seen
    }

    /// Go on into definition `d`: what its code reaches is given too.
    pub fn enter(&mut self, d: DefId) {
        self.prints |= self.g.is_printer(d);
        self.measures |= self.g.is_size(d);
        if let Some(b) = self.g.defs.get(d.0 as usize).and_then(|i| i.body.as_ref()) {
            self.mention(b);
            self.code.push(Code::Def(d));
        }
    }

    /// What `d`'s code mentions needs no look, and runs neither the
    /// printer nor `size`; the types it describes still count where other
    /// code does.
    pub fn pass(&mut self, d: DefId) {
        self.passed.push(d);
    }

    fn mention(&mut self, t: &Tm) {
        let mut m = Mentions::default();
        self.g.mentions(t, &mut m);
        self.mentioned.extend(m.tys);
        for d in m.defs {
            self.reach(d);
        }
    }

    fn reach(&mut self, d: DefId) {
        if self.seen.insert(d) {
            self.todo.push(Reached::Def(d));
        }
    }

    fn add(&mut self, d: &Described) {
        self.tys.extend(&d.tys);
        self.stuck |= d.stuck;
    }

    /// The types code `c` describes.
    fn look(&mut self, c: Code) {
        let g = self.g;
        let noted = |owner: Option<DefId>, f: &dyn Fn(&Compiler)| {
            let out = RefCell::new(Vec::new());
            f(&Compiler::noting(g, owner, &out));
            Rc::new(describe(&out.take(), g, false))
        };
        let d = match c {
            Code::Term(t) => noted(None, &|c| drop(c.compile(&t))),
            Code::Field(con, k, t) => noted(None, &|c| drop(c.field_type_fn(con, k, &t))),
            Code::Def(d) => {
                let known = self.memo.borrow().get(&d).cloned();
                known.unwrap_or_else(|| {
                    let r = noted(Some(d), &|c| drop(super::ir::body_of(g, d).map(|b| c.compile(&b))));
                    self.memo.borrow_mut().insert(d, r.clone());
                    r
                })
            }
        };
        self.add(&d);
    }

    /// What the runtime calls to show and measure values of the types
    /// described so far, as `checkers_rt::ops` and `checkers_rt::size` do.
    fn call(&mut self) {
        let g = self.g;
        let mut own = HashSet::new();
        for (t, f) in g.shown_by() {
            // The derived form shows some values by their constructors
            // alone: any of the standard library's instances may be called.
            let std = self.derives && g.defs[f.0 as usize].module.starts_with("std.");
            if std || self.prints && (self.tys.contains(t) || self.stuck && self.mentioned.contains(t)) {
                if self.called.insts.insert(*f) {
                    self.reach(*f);
                }
                // One given its type's dictionaries isn't called where the
                // descriptor has none (§9.8): the fields are shown.
                if g.tys[t.0 as usize].dicts == 0 {
                    own.insert(*t);
                }
            }
        }
        for t in self.tys.clone() {
            if !self.measures && own.contains(&t) || !self.opened.insert(t) {
                continue;
            }
            for c in &g.tys[t.0 as usize].ctors {
                self.open(*c);
            }
        }
    }

    /// The types of constructor `c`'s fields.
    fn open(&mut self, c: ConId) {
        let g = self.g;
        let fields = &g.cons[c.0 as usize].fields;
        let np = g.arity_ty(g.cons[c.0 as usize].ty);
        for (k, f) in fields.iter().enumerate() {
            if !g.is_runtime_field(c, k) || f.2 != crate::core::Icit::Expl {
                continue;
            }
            match field_type(g, c, k) {
                FieldType::Fixed => {
                    let env = (0..np + k).map(Val::var).collect::<Env>();
                    let d = describe(&[desc_of(g, &eval(g, &env, &f.3))], g, true);
                    self.add(&d);
                }
                FieldType::FromFields(ty) => {
                    if self.called.fields.insert((c, k)) {
                        self.todo.push(Reached::Field(c, k));
                    }
                    self.mention(&ty);
                    self.code.push(Code::Field(c, k, ty));
                }
                // No descriptor names it, and none is asked for (E0293).
                FieldType::NotKept(_) => {}
            }
        }
    }
}

/// The types descriptors `ds` name; `field`: the types of a type's field,
/// where all but the type's parameters is unknown to the runtime
/// (`super::field_template`).
fn describe(ds: &[Desc], g: &Globals, field: bool) -> Described {
    let mut out = Described::default();
    let mut work: Vec<&Desc> = ds.iter().collect();
    while let Some(d) = work.pop() {
        match d {
            Desc::Known(tag, args) => {
                // A tuple's and the like name no type of the program.
                out.tys.extend(checkers_rt::desc::tag_id(*tag).filter(|t| (*t as usize) < g.tys.len()).map(TyId));
                work.extend(args);
            }
            Desc::Apply(_, args) => {
                out.stuck |= field;
                work.extend(args);
            }
            Desc::Dict(..) => out.stuck |= field,
            Desc::Stuck(_) => out.stuck = true,
            // Described where the code is given it, or a value.
            Desc::Var(_) | Desc::Value(_) | Desc::Clause(_) => {}
        }
    }
    out
}
