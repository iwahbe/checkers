//! `ckc stage` (§8.9): each function of a module as native code compiles
//! it, with what is known when compiling computed. The code shown is a
//! function's erased code once small functions are inlined, calls are
//! specialized on the values known in them, and what is known is folded
//! (`native::lower`), written in Checkers' layout. A copy of a function
//! made for known arguments is named by the function and the values put
//! in (`power[n = 2]`), and shown after the module's functions. A copy
//! called from one place only, with all its arguments, is shown there,
//! as native code puts it (§14): its parameters bound to the arguments.

use crate::core::{DefId, Globals, Mult, Tm};
use crate::native::ir::{shift, show_code_with, Ir};
use crate::native::lower::Program;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// The functions of `roots` (definitions of one module), and the copies
/// made of them, as `program` lowered them (`Program::shown`).
pub fn show(g: &Globals, program: &Program, roots: &[DefId]) -> String {
    let specs = program.specs.borrow();
    let shown = program.shown.as_deref().unwrap_or_default();
    let ours = |d: u32| roots.contains(&DefId(specs.origin(d)));
    let name = |d: DefId| -> Option<String> {
        let of = specs.origin(d.0);
        let base = g.defs.get(of as usize)?.name.to_string();
        Some(match specs.copy(d.0) {
            Some(c) if !c.label.is_empty() => format!("{base}[{}]", c.label),
            _ => base,
        })
    };
    let mut code: HashMap<u32, Arc<Ir>> = shown.iter().cloned().collect();
    let put = put_in_callers(&mut code, &|d| specs.copy(d).is_some());
    let mut out = String::new();
    let mut each = |d: u32| {
        if put.contains(&d) {
            return;
        }
        let ir = &code[&d];
        let of = specs.origin(d);
        let names = crate::native::spec::param_names(g, DefId(of));
        let mults = mults(g, DefId(of));
        // The binder each parameter of the code is, as far as known.
        let binders: Vec<Option<usize>> = match specs.copy(d) {
            Some(c) => c.binders.clone(),
            None => (0..names.len()).map(Some).collect(),
        };
        let header = name(DefId(d)).unwrap_or_default();
        out += &show_def(g, &header, ir, &binders, &names, &mults, &name);
        out.push('\n');
    };
    // The module's own functions first, in the order declared, then the
    // copies, in the order made.
    for r in roots {
        if shown.iter().any(|(d, _)| *d == r.0) {
            each(r.0);
        }
    }
    for (d, _) in shown.iter().filter(|(d, _)| specs.copy(*d).is_some() && ours(*d)) {
        each(*d);
    }
    out
}

/// Each copy (`copy`) of `code` called from one place only, with all its
/// arguments, and calling itself nowhere, put there (`once`): the copies
/// put in callers.
fn put_in_callers(code: &mut HashMap<u32, Arc<Ir>>, copy: &dyn Fn(u32) -> bool) -> HashSet<u32> {
    let mut put = HashSet::new();
    loop {
        // Each function's references, and whether each is a call with all
        // its arguments; by the code it is in.
        let mut refs: HashMap<u32, Vec<(u32, bool)>> = HashMap::new();
        for (d, ir) in code.iter() {
            if !put.contains(d) {
                references(ir, *d, code, &mut refs);
            }
        }
        let mut ds: Vec<u32> = refs.keys().copied().collect();
        ds.sort_unstable();
        let next = ds.into_iter().find(|c| copy(*c) && !put.contains(c) && matches!(refs[c].as_slice(), [(by, true)] if by != c));
        let Some(c) = next else { return put };
        let by = refs[&c][0].0;
        let body = code[&c].clone();
        let new = Arc::new(put_call(&code[&by], c, &body));
        code.insert(by, new);
        put.insert(c);
    }
}

/// The references to the functions of `code` in `ir`, code of `here`.
fn references(ir: &Ir, here: u32, code: &HashMap<u32, Arc<Ir>>, out: &mut HashMap<u32, Vec<(u32, bool)>>) {
    match ir {
        Ir::Call(h, args) if matches!(**h, Ir::Global(_)) => {
            let Ir::Global(f) = **h else { unreachable!() };
            let full = code.get(&f.0).is_some_and(|c| crate::native::lower::lams(c).0 <= args.len());
            out.entry(f.0).or_default().push((here, full));
            for a in args {
                references(a, here, code, out);
            }
        }
        Ir::Global(f) => out.entry(f.0).or_default().push((here, false)),
        _ => {
            for (x, _) in ir.subterms() {
                references(x, here, code, out);
            }
        }
    }
}

/// `ir` with its call of `c`, whose code is `body`, replaced by that
/// code: each argument that is a variable or a literal put in its
/// parameter's place, each other bound by a `let`, in order.
fn put_call(ir: &Ir, c: u32, body: &Ir) -> Ir {
    match ir {
        Ir::Call(h, args) if matches!(**h, Ir::Global(f) if f.0 == c) => {
            let args: Vec<Arc<Ir>> = args.iter().map(|a| Arc::new(put_call(a, c, body))).collect();
            let n = crate::native::lower::lams(body).0;
            let (now, rest) = args.split_at(n);
            let simple = |a: &Ir| matches!(a, Ir::Var(_) | Ir::Lit(_) | Ir::Static(..) | Ir::Erased | Ir::Global(_));
            let lets: Vec<&Arc<Ir>> = now.iter().filter(|a| !simple(a)).collect();
            let m = lets.len();
            let mut k = 0;
            let given: Vec<Arc<Ir>> = now
                .iter()
                .map(|a| {
                    if simple(a) {
                        Arc::new(shift(a, m, 0))
                    } else {
                        k += 1;
                        Arc::new(Ir::Var(m - k))
                    }
                })
                .collect();
            let inner = subst(crate::native::lower::under_lams(body, n), &given, 0);
            let mut out = inner;
            for (j, v) in lets.iter().enumerate().rev() {
                out = Ir::Let(Arc::new(shift(v, j, 0)), Arc::new(out));
            }
            if rest.is_empty() {
                out
            } else {
                Ir::Call(Arc::new(out), rest.to_vec())
            }
        }
        _ => ir.map_subterms(|x, _| put_call(x, c, body)),
    }
}

/// `ir`, under `depth` binders, with its free variables `0..args.len()`
/// (the innermost last) replaced by `args`, which are over the scope
/// outside them.
fn subst(ir: &Ir, args: &[Arc<Ir>], depth: usize) -> Ir {
    let m = args.len();
    match ir {
        Ir::Var(i) if *i >= depth && i - depth < m => shift(&args[m - 1 - (i - depth)], depth, 0),
        Ir::Var(i) if *i >= depth => Ir::Var(i - m),
        _ => ir.map_subterms(|x, k| subst(x, args, depth + k)),
    }
}

/// The multiplicity of each of `f`'s binders.
fn mults(g: &Globals, f: DefId) -> Vec<Mult> {
    let mut out = Vec::new();
    let mut ty = g.defs.get(f.0 as usize).map(|i| &i.ty);
    while let Some(Tm::Pi(_, m, _, _, b, _)) = ty {
        out.push(*m);
        ty = Some(b);
    }
    out
}

/// One function: `fn name params =` and its body as a block. A parameter
/// that is an erased binder of the function (a type, a proof) isn't
/// shown, as the code never uses it.
fn show_def(g: &Globals, name: &str, ir: &Ir, binders: &[Option<usize>], names: &[String], mults: &[Mult], global: &dyn Fn(DefId) -> Option<String>) -> String {
    let mut ns: Vec<String> = Vec::new();
    let mut params = Vec::new();
    let mut body = ir;
    let mut k = 0;
    while let Ir::Lam(_, b) = body {
        let binder = binders.get(k).copied().flatten();
        let base = binder.and_then(|j| names.get(j)).map_or("x", |n| n.as_str());
        let x = fresh(&ns, base);
        if binder.is_none_or(|j| mults.get(j) != Some(&Mult::Zero)) {
            params.push(x.clone());
        }
        ns.push(x);
        body = b;
        k += 1;
    }
    let mut out = format!("fn {name}");
    for p in &params {
        out += " ";
        out += p;
    }
    out += " =\n";
    block(g, &mut ns, body, 1, &mut out, global);
    out
}

/// `base`, or `base1`, `base2`, … if it is in scope already.
fn fresh(ns: &[String], base: &str) -> String {
    let base = base.trim_start_matches('$');
    let base = if base.is_empty() || base == "_" { "x" } else { base };
    let mut cand = base.to_string();
    let mut k = 1;
    while ns.contains(&cand) {
        cand = format!("{base}{k}");
        k += 1;
    }
    cand
}

fn block(g: &Globals, ns: &mut Vec<String>, ir: &Ir, ind: usize, out: &mut String, global: &dyn Fn(DefId) -> Option<String>) {
    let pad = "    ".repeat(ind);
    let expr = |ns: &mut Vec<String>, x: &Ir| show_code_with(g, x, ns, 0, global);
    match ir {
        Ir::At(_, x) => block(g, ns, x, ind, out, global),
        Ir::Let(v, b) => {
            let x = fresh(ns, "x");
            // A value that is a `match` is a block of its own.
            if matches!(**v, Ir::Case(..)) {
                out.push_str(&format!("{pad}let {x} =\n"));
                block(g, ns, v, ind + 1, out, global);
            } else {
                let shown = expr(ns, v);
                out.push_str(&format!("{pad}let {x} = {shown}\n"));
            }
            ns.push(x);
            block(g, ns, b, ind, out, global);
            ns.pop();
        }
        Ir::Case(s, c) => {
            let wk = &g.well_known;
            let arm = |con: Option<crate::core::ConId>| c.branches.iter().find(|b| Some(b.0) == con && b.1 == 0).map(|b| &b.2);
            if let (Some(tb), Some(fb), 2) = (arm(wk.true_con), arm(wk.false_con), c.branches.len()) {
                out.push_str(&format!("{pad}if {}\n", expr(ns, s)));
                block(g, ns, tb, ind + 1, out, global);
                out.push_str(&format!("{pad}else\n"));
                block(g, ns, fb, ind + 1, out, global);
                return;
            }
            out.push_str(&format!("{pad}match {}\n", expr(ns, s)));
            for (con, n, b) in &c.branches {
                let ci = &g.cons[con.0 as usize];
                let mut shown = Vec::new();
                for k in 0..*n {
                    let f = ci.fields.get(k).map_or("x".to_string(), |f| f.0.to_string());
                    let x = fresh(ns, &f);
                    ns.push(x.clone());
                    if ci.fields.get(k).is_none_or(|f| f.1 != Mult::Zero) {
                        shown.push(x);
                    }
                }
                let pat = if Some(*con) == wk.cons && shown.len() == 2 {
                    format!("{} :: {}", shown[0], shown[1])
                } else if Some(*con) == wk.nil {
                    "[]".to_string()
                } else if shown.is_empty() {
                    ci.name.to_string()
                } else {
                    format!("{} {}", ci.name, shown.join(" "))
                };
                out.push_str(&format!("{pad}    {pat} ->\n"));
                block(g, ns, b, ind + 2, out, global);
                ns.truncate(ns.len() - n);
            }
            for (l, b) in &c.lits {
                let lt = expr(ns, &Ir::Lit(l.clone()));
                out.push_str(&format!("{pad}    {lt} ->\n"));
                block(g, ns, b, ind + 2, out, global);
            }
            if let Some(d) = &c.default {
                out.push_str(&format!("{pad}    _ ->\n"));
                block(g, ns, d, ind + 2, out, global);
            }
        }
        _ => out.push_str(&format!("{pad}{}\n", expr(ns, ir))),
    }
}
