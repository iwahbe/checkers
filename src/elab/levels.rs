//! PROTOTYPE census (#1617): places where a type that holds types is given
//! where the all-lowest assignment of levels would need a small one.
use super::Elab;
use crate::core::{eval, force, quote, DefId, Env, Globals, Tm, TyId, Val};
use std::cell::RefCell;
use std::collections::HashMap;

thread_local! { pub static PROOFS: RefCell<Vec<(DefId, Tm)>> = const { RefCell::new(Vec::new()) }; }

struct S<'a> {
    e: &'a Elab,
    big: HashMap<TyId, bool>,
    bigdef: HashMap<DefId, bool>,
    out: Vec<String>,
    here: String,
}

fn g_of<'a>(e: &'a Elab) -> &'a Globals {
    &e.g
}

impl S<'_> {
    fn ty_big(&mut self, t: TyId) -> bool {
        if let Some(b) = self.big.get(&t) {
            return *b;
        }
        self.big.insert(t, false);
        let g = g_of(self.e);
        let mut b = false;
        for c in &g.tys[t.0 as usize].ctors {
            for (_, _, _, f) in &g.cons[c.0 as usize].fields {
                b |= self.big_ty(f, 0);
            }
        }
        self.big.insert(t, b);
        b
    }
    /// Whether type expression `t` is large when every `Type` is the lowest.
    fn big_ty(&mut self, t: &Tm, fuel: usize) -> bool {
        match t {
            Tm::Univ(_) => true,
            Tm::Pi(_, _, _, a, b, _) => self.big_ty(a, fuel) || self.big_ty(b, fuel),
            Tm::Lam(_, _, _, b) => self.big_ty(b, fuel),
            Tm::TyCon(c) => self.ty_big(*c),
            Tm::TyConApp(c, args) => self.ty_big(*c) || args.iter().any(|a| self.is_type(a) && self.big_ty(a, fuel)),
            Tm::Let(_, _, _, _, b) => self.big_ty(b, fuel),
            Tm::Case(_, c) => {
                let mut b = false;
                for (_, _, x) in &c.branches { b |= self.big_ty(x, fuel); }
                for (_, x) in &c.lits { b |= self.big_ty(x, fuel); }
                if let Some(x) = &c.default { b |= self.big_ty(x, fuel); }
                b
            }
            Tm::App(..) | Tm::Def(_) => {
                let Tm::Def(d) = t.head() else { return false };
                let d = *d;
                let info = &self.e.g.defs[d.0 as usize];
                if !crate::core::is_type_former(&info.ty) { return false }
                if let Some(b) = self.bigdef.get(&d) { return *b }
                self.bigdef.insert(d, false);
                let mut b = false;
                if let Some(body) = info.body.clone() {
                    b = self.big_ty(&body, fuel + 1);
                }
                self.bigdef.insert(d, b);
                b || t.spine().1.iter().any(|a| self.is_type(a) && self.big_ty(a, fuel))
            }
            _ => false,
        }
    }
    /// Is `t` a type, or a function giving one, by its form.
    fn is_type(&self, t: &Tm) -> bool {
        match t {
            Tm::Univ(_) | Tm::Pi(..) | Tm::TyCon(_) | Tm::TyConApp(..) => true,
            Tm::Lam(_, _, _, b) | Tm::Let(_, _, _, _, b) => self.is_type(b),
            Tm::Case(_, c) => c.branches.iter().any(|x| self.is_type(&x.2)) || c.lits.iter().any(|x| self.is_type(&x.1)) || c.default.as_ref().is_some_and(|x| self.is_type(x)),
            Tm::App(..) | Tm::Def(_) => matches!(t.head(), Tm::Def(d) if crate::core::is_type_former(&self.e.g.defs[d.0 as usize].ty)),
            _ => false,
        }
    }
    fn show(&self, t: &Tm, n: usize) -> String {
        let names: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let _ = names;
        let g = g_of(self.e);
        let v = eval(g, &g.id_env(n), t);
        let cx = {
            let mut cx = super::Cx::default();
            for i in 0..n { cx.bind(&format!("v{i}"), Val::Error, crate::core::Mult::Many); }
            cx
        };
        let _ = (quote as fn(&Globals, usize, &Val) -> Tm, force as fn(&Globals, Val) -> Val, Env::new());
        self.e.show_val(&cx, &v).plain()
    }
    fn arg(&mut self, of: &str, a: &Tm, n: usize) {
        if self.is_type(a) && self.big_ty(a, 0) {
            let s = self.show(a, n);
            let line = format!("{}: `{of}` is given `{s}`", self.here);
            if !self.out.contains(&line) { self.out.push(line); }
        }
    }
    fn go(&mut self, t: &Tm, n: usize) {
        let g = g_of(self.e);
        match t {
            Tm::App(f, a, ..) => {
                let h = match f.head() {
                    Tm::Def(d) => g.defs[d.0 as usize].name.to_string(),
                    Tm::Con(c) => g.cons[c.0 as usize].name.to_string(),
                    Tm::TyCon(c) => g.tys[c.0 as usize].name.to_string(),
                    Tm::Var(_) => "<local>".into(),
                    Tm::Field(_, c, i, _) => format!(".{}", g.cons[c.0 as usize].fields[*i].0),
                    _ => "<term>".into(),
                };
                self.arg(&h, a, n);
            }
            Tm::ConApp(c, v) => { let h = g.cons[c.0 as usize].name.to_string(); for a in v { self.arg(&h, a, n) } }
            Tm::TyConApp(c, v) => { let h = g.tys[c.0 as usize].name.to_string(); for a in v { self.arg(&h, a, n) } }
            _ => {}
        }
        t.each_sub(|x, k| self.go(x, n + k));
    }
}

pub fn scan(e: &Elab) {
    let Ok(want) = std::env::var("CHECKERS_LEVELS") else { return };
    let mut s = S { e, big: HashMap::new(), bigdef: HashMap::new(), out: Vec::new(), here: String::new() };
    let g = &e.g;
    let all = want == "all";
    let ok = |m: &str| all || e.root.as_deref() == Some(m) || e.user_modules.iter().any(|u| u == m);
    let mut bigs = Vec::new();
    for (i, ti) in g.tys.iter().enumerate() {
        if s.ty_big(TyId(i as u32)) && ok(&ti.module) { bigs.push(format!("{}.{}", ti.module, ti.name)); }
        if !ok(&ti.module) { continue }
        s.here = format!("type {}.{}", ti.module, ti.name);
        for c in &ti.ctors {
            let np = ti.params.len();
            let fs = &g.cons[c.0 as usize].fields;
            for (k, f) in fs.iter().enumerate() { s.go(&f.3, np + k); }
            for p in e.con_invs.get(c).into_iter().flatten() { s.go(&p.tm, np + fs.len()); }
            for q in e.con_teqs.get(c).into_iter().flatten() { s.go(&q.lhs, np + fs.len()); s.go(&q.rhs, np + fs.len()); s.arg("==", &q.lhs, np + fs.len()); s.arg("==", &q.rhs, np + fs.len()); }
        }
        for p in e.ty_conds.get(&TyId(i as u32)).into_iter().flatten() { s.go(&p.tm, np_of(ti)); }
    }
    for (i, d) in g.defs.iter().enumerate() {
        if !ok(&d.module) { continue }
        s.here = format!("{}.{}", d.module, d.name);
        s.go(&d.ty, 0);
        if let Some(b) = &d.body { let b = crate::core::zonk_metas(g, 0, b); s.go(&b, 0); }
        if let Some(sp) = e.specs.get(&DefId(i as u32)) {
            for q in &sp.teqs { s.arg("==", &q.lhs, sp.n_binders); s.arg("==", &q.rhs, sp.n_binders); }
        }
    }
    PROOFS.with(|p| for (d, t) in p.borrow().iter() {
        let i = &g.defs[d.0 as usize];
        if !ok(&i.module) { continue }
        s.here = format!("proof {}.{}", i.module, i.name);
        let mut n = 0;
        let mut ty = &i.ty;
        while let Tm::Pi(_, _, _, _, b, _) = ty { n += 1; ty = b; }
        s.go(t, n + 40);
    });
    for b in bigs { eprintln!("LARGE {b}"); }
    for l in &s.out { eprintln!("USE {l}"); }
    if std::env::var_os("CHECKERS_LEVELS_EXIT").is_some() { std::process::exit(0); }
}

fn np_of(t: &crate::core::TyInfo) -> usize { t.params.len() }
