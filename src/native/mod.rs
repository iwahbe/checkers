//! Native code (M8, #555, SPEC §14): erasure (`ir`), closure conversion
//! (`lower`), reference counting (`rc`), Cranelift (`codegen`), run in
//! memory (compile-time evaluation, `eval`) or written as an executable
//! (`build`). The runtime is the `checkers_rt` crate.

pub mod called;
pub mod codegen;
pub mod eval;
pub mod fold;
pub mod inline;
pub mod ir;
pub mod lower;
pub mod once;
pub mod rc;
pub mod spec;
pub mod tailrec;
pub mod unbox;
pub mod wide;

use crate::core::{DefId, Globals};
use cranelift_codegen::settings::{self, Configurable};


/// The descriptor the runtime reads (`checkers_rt::prog::install`).
pub(crate) fn descriptor(g: &Globals, p: &lower::Program) -> String {
    let mut d = String::new();
    let fns: Vec<(crate::core::ConId, usize)> = field_fns(g).into_iter().map(|(c, k, _)| (c, k)).collect();
    for (i, c) in g.cons.iter().enumerate() {
        let shown: String = c
            .fields
            .iter()
            .map(|f| if f.2 == crate::core::Icit::Expl && f.1 != crate::core::Mult::Zero { '1' } else { '0' })
            .collect();
        let templates: Vec<String> = (0..c.fields.len()).map(|k| field_template(g, crate::core::ConId(i as u32), k, &fns).write()).collect();
        let templates = if templates.is_empty() { "-".to_string() } else { templates.join(";") };
        // The fields a value's size counts (§5.3): values kept at run time.
        let counted: String = (0..c.fields.len())
            .map(|k| {
                let ci = crate::core::ConId(i as u32);
                if g.is_runtime_field(ci, k) && !g.is_type_field(ci, k) { '1' } else { '0' }
            })
            .collect();
        d += &format!("con {} {} {} {} {} {templates} {counted}\n", c.name, g.arity_con(crate::core::ConId(i as u32)), g.arity_ty(c.ty), shown, c.ty.0);
    }
    // Types shown otherwise than by their constructors (#170).
    let wk = &g.well_known;
    for (i, t) in g.tys.iter().enumerate() {
        let id = Some(crate::core::TyId(i as u32));
        let kind = if id == wk.list {
            "list"
        } else if id == wk.array {
            "array"
        } else if id == wk.string {
            "string"
        } else if id == wk.size {
            "size"
        } else if &*t.module == "std.collection.bag" && &*t.name == "Bag" {
            "bag"
        } else if id == wk.io || id == wk.io_once {
            // An action is shown as nothing but that (§9.11).
            "action"
        } else {
            "-"
        };
        let unboxed = t.ctors.first().and_then(|c| g.unboxed_field(*c).map(|k| format!("{}:{k}", c.0)));
        // A plain product, laid out flat (§14): its constructor.
        let flat = g.plain_con(crate::core::TyId(i as u32)).map(|c| c.0.to_string());
        if kind != "-" || unboxed.is_some() || flat.is_some() {
            d += &format!("ty {i} {kind} {} {}\n", unboxed.as_deref().unwrap_or("-"), flat.as_deref().unwrap_or("-"));
        }
    }
    // The order a type takes its arguments in, where it isn't their order
    // (§9.8: a header's dictionary right after what its clause mentions),
    // so a type constructor applied at run time gets its argument where
    // the type keeps it.
    for (i, t) in g.tys.iter().enumerate() {
        if !t.order.is_empty() {
            d += &format!("order {i} {}\n", t.order.iter().map(|k| k.to_string()).collect::<Vec<_>>().join(" "));
        }
    }
    for n in &p.names {
        d += &format!("def {n}\n");
    }
    // Each type with a hand-written `Debug`: which of the instances'
    // functions shows it (#126), how many of its type's arguments it takes
    // (its parameters, then its header's dictionaries), whether it is the
    // standard library's (`std`), which the derived form uses too: it is
    // how `String` is shown, and how many dictionaries it takes.
    for (k, (t, f)) in g.shown_by().enumerate() {
        let from = if g.defs[f.0 as usize].module.starts_with("std.") { "std" } else { "-" };
        d += &format!("debug {} {k} {} {from} {}\n", t.0, lower::type_params(g, *f), g.tys[t.0 as usize].dicts);
    }
    let wk = &g.well_known;
    let find = |module: &str, name: &str| {
        g.cons.iter().position(|c| &*c.name == name && &*g.tys[c.ty.0 as usize].module == module).map(|i| i as u32)
    };
    let known: [(&str, Option<u32>); 17] = [
        ("true", wk.true_con.map(|c| c.0)),
        ("false", wk.false_con.map(|c| c.0)),
        ("some", wk.some.map(|c| c.0)),
        ("none", wk.none.map(|c| c.0)),
        ("ok", wk.ok.map(|c| c.0)),
        ("err", wk.err.map(|c| c.0)),
        ("nil", wk.nil.map(|c| c.0)),
        ("cons", wk.cons.map(|c| c.0)),
        ("system", find("std.system", "System")),
        ("success", find("std.system", "Success")),
        ("failure", find("std.system", "Failure")),
        ("entry", find("std.files", "Entry")),
        ("output", find("std.proc", "Output")),
        ("spawned", find("std.proc", "Spawned")),
        ("inherit", find("std.proc", "Inherit")),
        ("pipe", find("std.proc", "Pipe")),
        ("discard", find("std.proc", "Discard")),
    ];
    for (k, v) in known {
        if let Some(v) = v {
            d += &format!("known {k} {v}\n");
        }
    }
    if let Some(s) = find("std.system", "System") {
        for f in &g.cons[s as usize].fields {
            d += &format!("system {}\n", f.0);
        }
    }
    d
}

/// The fields whose types are computed from earlier fields (#170), in the
/// order of the runtime's table of functions computing them: constructor,
/// field, and its type. Not those of types set aside (§12).
pub(crate) fn field_fns(g: &Globals) -> Vec<(crate::core::ConId, usize, crate::core::Tm)> {
    let mut out = Vec::new();
    for (i, ci) in g.cons.iter().enumerate() {
        let c = crate::core::ConId(i as u32);
        if g.set_aside_tys.contains(&ci.ty) {
            continue;
        }
        for k in 0..ci.fields.len() {
            if g.is_runtime_field(c, k) && ci.fields[k].2 == crate::core::Icit::Expl {
                if let crate::core::FieldType::FromFields(t) = crate::core::field_type(g, c, k) {
                    out.push((c, k, t));
                }
            }
        }
    }
    out
}

/// Field `k` of constructor `c`'s type, from its type's parameters (#170);
/// `fns`: the fields whose types are computed, in their table's order.
fn field_template(g: &Globals, c: crate::core::ConId, k: usize, fns: &[(crate::core::ConId, usize)]) -> checkers_rt::desc::Template {
    use crate::core::Desc;
    use checkers_rt::desc::Template;
    if let Some(i) = fns.iter().position(|x| *x == (c, k)) {
        return Template::Fn(i);
    }
    let ci = &g.cons[c.0 as usize];
    let np = g.arity_ty(ci.ty);
    let env = (0..np + k).map(crate::core::Val::var).collect::<crate::core::Env>();
    let v = crate::core::eval(g, &env, &ci.fields[k].3);
    fn go(d: &Desc, np: usize) -> Template {
        match d {
            Desc::Known(tag, args) => Template::Con(*tag, args.iter().map(|a| go(a, np)).collect()),
            Desc::Var(l) if *l < np => Template::Param(*l),
            // One of the type's own header dictionaries (§9.8).
            Desc::Clause(crate::core::Val::Neutral(crate::core::Head::Var(l), sp)) if sp.is_empty() && *l < np => Template::Param(*l),
            Desc::Stuck(layout) => Template::Con(checkers_rt::desc::tag(None, *layout), Vec::new()),
            _ => Template::Unknown,
        }
    }
    go(&crate::core::desc_of(g, &v), np)
}

/// Closure-convert and reference-count the program, for a machine whose
/// functions return at most `max_parts` words (`codegen::return_words`).
/// `ckc stage` (§8.9): the functions `roots` (of one module), and the
/// copies made of them, as native code compiles them (`crate::stage`); or
/// the operations found to fail when they run.
pub fn stage(g: &Globals, roots: &[DefId]) -> Result<String, Vec<fold::Failed>> {
    let mut p = lower::Program::new(g);
    p.fold = !fold::off();
    p.specs.borrow_mut().for_values = true;
    p.specs.borrow_mut().labels = true;
    p.shown = Some(Vec::new());
    let rs: Vec<u32> = roots.iter().map(|d| d.0).collect();
    lower::Lowerer::new(g, &mut p).add_defs(&rs);
    if !p.failed.is_empty() && !g.proved {
        return Err(p.failed);
    }
    Ok(crate::stage::show(g, &p, roots))
}

/// The operations found to fail when they run (§8.9 *Failures*) in the
/// code of `roots` and what it reaches, as native code compiles it: for
/// `ckc check`.
pub fn failures(g: &Globals, roots: &[DefId]) -> Vec<fold::Failed> {
    let mut p = lower::Program::new(g);
    p.fold = !fold::off();
    p.specs.borrow_mut().for_values = true;
    let rs: Vec<u32> = roots.iter().map(|d| d.0).collect();
    lower::Lowerer::new(g, &mut p).add_defs(&rs);
    p.failed
}

fn prepare(g: &Globals, main: DefId, max_parts: usize) -> lower::Program {
    let steps = spec::steps();
    let mut p = lower::lower(g, main);
    if std::env::var_os("CHECKERS_SPEC_STEPS").is_some() {
        eprintln!("specialization: {} steps", spec::steps() - steps);
    }
    crate::phase::time("once", || once::program(&mut p));
    p.max_parts = max_parts;
    rc_new(g, &mut p);
    p
}

/// Code generation for this machine, as `ckc build` writes it.
fn host_isa() -> Result<std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>, String> {
    cranelift_native::builder()?.finish(flags()?).map_err(|e| e.to_string())
}

/// The settings for compiled programs: optimized, position independent.
fn flags() -> Result<settings::Flags, String> {
    let mut fb = settings::builder();
    fb.set("opt_level", "speed").map_err(|e| e.to_string())?;
    fb.set("is_pic", "true").map_err(|e| e.to_string())?;
    // Cranelift's tail calls rely on frame pointers.
    fb.set("preserve_frame_pointers", "true").map_err(|e| e.to_string())?;
    fb.set("enable_verifier", verifier()).map_err(|e| e.to_string())?;
    Ok(settings::Flags::new(fb))
}

/// Whether Cranelift checks the code it is given (its IR verifier): in
/// this crate's own tests (`CHECKERS_VERIFY_NATIVE=1`, which the golden
/// tests set), not in users' builds, where it took a third of code
/// generation's time.
fn verifier() -> &'static str {
    if cfg!(test) || std::env::var_os("CHECKERS_VERIFY_NATIVE").is_some() {
        "true"
    } else {
        "false"
    }
}

/// The most words a function returns in registers on this machine.
pub fn host_return_words() -> usize {
    static WORDS: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *WORDS.get_or_init(|| host_isa().map_or(1, |isa| codegen::return_words(&*isa)))
}

/// Reference counting for the functions added since the last call.
pub(crate) fn rc_new(g: &Globals, p: &mut lower::Program) {
    let from = p.rc_done;
    crate::phase::time("tail recursion", || tailrec::program(&mut p.funcs, from, g.well_known.nil.map(|c| c.0), g.proved));
    crate::phase::time("unboxing", || unbox::program(p, from));
    crate::phase::time("reference counting", || rc_rest(g, p, from));
}

fn rc_rest(g: &Globals, p: &mut lower::Program, from: usize) {
    let fields_of = |c: u32| g.cons[c as usize].fields.len();
    let steps = rc::steps();
    for f in &mut p.funcs[from..] {
        f.body = rc::forward_aliases(std::mem::replace(&mut f.body, lower::E::Erased));
    }
    // The functions made closures (as values, or as `main`): a closure's
    // code takes its arguments owned, and a call of it in tail position
    // stays one (§14), so each of these owns its parameters.
    let mut closures = Vec::new();
    if let Some(lower::DefShape::Fn { func, .. }) = p.defs.get(&p.main) {
        closures.push(*func);
    }
    let mut values = Vec::new();
    for f in &p.funcs[from..] {
        rc::closures_in(&f.body, &mut values, &mut closures);
    }
    for d in values {
        if let Some(lower::DefShape::Fn { func, .. }) = p.defs.get(&d) {
            closures.push(*func);
        }
    }
    rc::infer_borrowed(&p.funcs, from, &mut p.borrowed, &fields_of, &closures);
    let rets: Vec<usize> = p.funcs.iter().map(|f| f.rets).collect();
    let rets = |f: u32| rets[f as usize];
    for (i, f) in p.funcs[from..].iter_mut().enumerate() {
        rc::function((from + i) as u32, f, &fields_of, &p.borrowed, &rets);
    }
    // One compiled before, with borrowed parameters, made a closure only
    // now, is entered through code that drops them after the call.
    for i in closures {
        if let (Some(b), false) = (p.borrowed.get(&i), p.entries.contains_key(&i)) {
            let e = rc::owned_entry(i, &p.funcs[i as usize], b);
            p.entries.insert(i, p.funcs.len() as u32);
            p.funcs.push(e);
        }
    }
    if std::env::var_os("CHECKERS_RC_STEPS").is_some() {
        eprintln!("reference counting: {} steps", rc::steps() - steps);
    }
    if dumps_any() {
        for (i, f) in p.funcs.iter().enumerate().skip(from).filter(|(_, f)| dumps(&f.name)) {
            if let lower::FnKind::Merged { into } = f.kind {
                eprintln!("ckf_{i} {}: put into ckf_{into}, its one caller", f.name);
                continue;
            }
            let rets = if f.rets == 1 { String::new() } else { format!(", {} results", f.rets) };
            eprintln!("ckf_{i} {} ({} params{rets}):\n{}", f.name, f.params.len(), dump(&f.body, 1));
        }
    }
    p.rc_done = p.funcs.len();
}

/// `CHECKERS_NATIVE_DUMP`: `1` dumps every function; a list of names
/// separated by commas, the functions of those names (and copies of them).
fn dump_names() -> &'static Option<Vec<String>> {
    static NAMES: std::sync::OnceLock<Option<Vec<String>>> = std::sync::OnceLock::new();
    NAMES.get_or_init(|| {
        let v = std::env::var("CHECKERS_NATIVE_DUMP").ok()?;
        Some(if v == "1" { Vec::new() } else { v.split(',').map(|s| s.trim().to_string()).collect() })
    })
}

/// Whether `CHECKERS_NATIVE_DUMP` asks for any dump.
pub(crate) fn dumps_any() -> bool {
    dump_names().is_some()
}

/// Whether `CHECKERS_NATIVE_DUMP` asks for the function named `name`.
pub(crate) fn dumps(name: &str) -> bool {
    dump_names().as_ref().is_some_and(|ns| ns.is_empty() || ns.iter().any(|n| n == name))
}

/// An in-memory module for this machine, with the runtime's symbols.
pub(crate) fn jit_module() -> cranelift_jit::JITModule {
    jit_module_with(&[])
}

/// `jit_module`, with some of the runtime's symbols at other addresses.
fn jit_module_with(instead: &[(&'static str, *const u8)]) -> cranelift_jit::JITModule {
    let mut jb = jit_builder();
    jb.symbol("ck_invoke", shared_invoke() as *const u8);
    for (name, ptr) in checkers_rt::symbols() {
        let ptr = instead.iter().find(|(n, _)| *n == name).map_or(ptr, |(_, p)| *p);
        jb.symbol(name, ptr);
    }
    cranelift_jit::JITModule::new(jb)
}

fn jit_builder() -> cranelift_jit::JITBuilder {
    // Cranelift's tail calls rely on frame pointers.
    cranelift_jit::JITBuilder::with_flags(
        &[("opt_level", "speed"), ("preserve_frame_pointers", "true"), ("enable_verifier", verifier())],
        cranelift_module::default_libcall_names(),
    )
    .expect("a JIT for this machine")
}

/// The Rust-to-native dispatcher depends only on the host's calling
/// conventions, not on a program. Compile it once for all JIT modules,
/// including the evaluators created while checking types and staging.
fn shared_invoke() -> checkers_rt::prog::Invoke {
    static INVOKE: std::sync::OnceLock<checkers_rt::prog::Invoke> = std::sync::OnceLock::new();
    *INVOKE.get_or_init(|| {
        let g = Globals::default();
        let module = cranelift_jit::JITModule::new(jit_builder());
        let mut gen = codegen::Gen::new(module, lower::Program::new(&g), &g);
        gen.define_new();
        gen.m.finalize_definitions().expect("finish the native dispatcher");
        let code = gen.m.get_finalized_function(gen.invoke);
        // The dispatcher has the runtime's Invoke signature. Its code
        // must outlive every program and every thread using it.
        let invoke = unsafe { std::mem::transmute::<*const u8, checkers_rt::prog::Invoke>(code) };
        std::mem::forget(gen.m);
        invoke
    })
}

fn dump(e: &lower::E, d: usize) -> String {
    use lower::E;
    let ind = "  ".repeat(d);
    match e {
        E::Let(x, a, b) => format!("{ind}let v{x} =\n{}\n{}", dump(a, d + 1), dump(b, d)),
        E::Dup(x, b) => format!("{ind}dup v{x}\n{}", dump(b, d)),
        E::Drop(x, b) => format!("{ind}drop v{x}\n{}", dump(b, d)),
        E::DropReuse(x, t, n, b) => format!("{ind}v{t} = drop_reuse v{x} ({n})\n{}", dump(b, d)),
        E::At(o, b) => format!("{ind}at def{o}:\n{}", dump(b, d + 1)),
        E::Case { scrut, arms, lits, default } => {
            let mut s = format!("{ind}case v{scrut}");
            for a in arms {
                let fs: Vec<String> = a.fields.iter().map(|f| f.map_or("_".into(), |v| format!("v{v}"))).collect();
                s += &format!("\n{ind}| con{} {} ->\n{}", a.con, fs.join(" "), dump(&a.body, d + 1));
            }
            for (l, b) in lits {
                s += &format!("\n{ind}| {} ->\n{}", dump(l, 0).trim(), dump(b, d + 1));
            }
            if let Some(x) = default {
                s += &format!("\n{ind}| _ ->\n{}", dump(x, d + 1));
            }
            s
        }
        E::Call { f, args, tail } => {
            format!("{ind}{}call ckf_{f}({})", if *tail { "tail " } else { "" }, args.iter().map(|a| dump(a, 0).trim().to_string()).collect::<Vec<_>>().join(", "))
        }
        E::Apply { f, args, tail } => format!(
            "{ind}{}apply {} ({})",
            if *tail { "tail " } else { "" },
            dump(f, 0).trim(),
            args.iter().map(|a| dump(a, 0).trim().to_string()).collect::<Vec<_>>().join(", ")
        ),
        E::Borrow { op, args, drops } => format!(
            "{ind}{op:?}({}){}",
            args.iter().map(|a| dump(a, 0).trim().to_string()).collect::<Vec<_>>().join(", "),
            if drops.is_empty() { String::new() } else { format!(" drop {:?}", drops) }
        ),
        E::Con { con, fields, reuse } => format!(
            "{ind}con{con}{}({})",
            reuse.map_or(String::new(), |t| format!("@v{t}")),
            fields.iter().map(|a| dump(a, 0).trim().to_string()).collect::<Vec<_>>().join(", ")
        ),
        E::MkClo { f, captured } => format!("{ind}closure ckf_{f} {:?}", captured),
        E::Var(v) => format!("{ind}v{v}"),
        E::Int(n) => format!("{ind}{n}"),
        E::Global(g) => format!("{ind}global{g}"),
        E::Tuple(xs) => format!("{ind}({})", xs.iter().map(|a| dump(a, 0).trim().to_string()).collect::<Vec<_>>().join(", ")),
        E::Multi(xs) => format!("{ind}multi({})", xs.iter().map(|a| dump(a, 0).trim().to_string()).collect::<Vec<_>>().join(", ")),
        E::LetMulti(xs, a, b) => format!(
            "{ind}let {} =\n{}\n{}",
            xs.iter().map(|x| format!("v{x}")).collect::<Vec<_>>().join(" "),
            dump(a, d + 1),
            dump(b, d)
        ),
        E::Str(s) => format!("{ind}{s:?}"),
        E::Static(..) => format!("{ind}static"),
        other => format!("{ind}{}", match other {
            E::Erased => "erased".to_string(),
            E::Unit => "()".to_string(),
            E::Bytes(_) => "b\"…\"".to_string(),
            E::ConFn(c) => format!("conf{c}"),
            E::Par(_) => "par".to_string(),
            E::Fail(m) => format!("fail {m}"),
            _ => "?".to_string(),
        }),
    }
}

/// Compile `main` in `module` (in memory) and run it: the exit code. Only
/// this crate's tests run a whole program in memory; `ckc` writes programs
/// out (`build`). `name`: the program's file, for `CHECKERS_PHASE_TIME`.
#[cfg(test)]
fn run_in(module: cranelift_jit::JITModule, g: &Globals, main: DefId, args: &[Vec<u8>], threads: usize, name: &str) -> Result<i32, Vec<fold::Failed>> {
    let p = prepare(g, main, host_return_words());
    // An operation found to fail when it runs is an error (§8.9), in a
    // program that relies on an `admit`: the program doesn't run. In one
    // that relies on none, it is in code that never runs.
    if !p.failed.is_empty() && !g.proved {
        return Err(p.failed);
    }
    // The check (§8.9): a compiler bug, and the program doesn't run.
    if !p.residual.is_empty() {
        for r in &p.residual {
            eprintln!("{r}");
        }
        return Ok(101);
    }
    let desc = descriptor(g, &p);
    let mut gen = codegen::Gen::importing_invoke(module, p, g);
    crate::phase::time("code generation", || gen.define_new());
    let main_clo = gen.main_closure();
    let debug = gen.debug_table();
    let mut module = gen.m;
    crate::phase::time("code generation", || module.finalize_definitions().expect("finish native code"));
    let debug = match debug {
        Some(codegen::Placed::Word(x)) => x,
        Some(codegen::Placed::Data(d, o)) => module.get_finalized_data(d).0 as u64 + o as u64,
        None => 0,
    };
    let (clo, _) = module.get_finalized_data(main_clo);
    crate::phase::report(name);
    let invoke = shared_invoke();
    let main_w = clo as u64;
    let owner = main.0;
    let args = args.to_vec();
    // `main` and its callees may recurse deeply: a large stack.
    let code = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || checkers_rt::entry::run_main(&desc, invoke, debug, main_w, owner, &args, threads))
        .expect("spawn the main thread")
        .join()
        .unwrap_or(70);
    // The code must outlive every thread that runs it.
    std::mem::forget(module);
    Ok(code)
}

/// Why a program isn't built: operations found to fail when they run
/// (§8.9), or another error.
pub enum Stopped {
    Failed(Vec<fold::Failed>),
    Error(String),
}

impl From<String> for Stopped {
    fn from(e: String) -> Stopped {
        Stopped::Error(e)
    }
}

impl std::fmt::Display for Stopped {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Stopped::Failed(fs) => write!(f, "operations that fail when they run: {fs:?}"),
            Stopped::Error(e) => f.write_str(e),
        }
    }
}

/// The program as an object file for `isa`, with a C `main`.
/// With `code`, the functions whose code the program's last build kept
/// there aren't compiled again (`code_cache`), and this build's is kept.
pub fn object(
    g: &Globals,
    main: DefId,
    isa: std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>,
    code: Option<crate::code_cache::Place>,
) -> Result<Vec<u8>, Stopped> {
    let p = prepare(g, main, codegen::return_words(&*isa));
    if !p.failed.is_empty() && !g.proved {
        return Err(Stopped::Failed(p.failed));
    }
    if !p.residual.is_empty() {
        return Err(Stopped::Error(p.residual.join("\n")));
    }
    let desc = descriptor(g, &p);
    // What code depends on besides its own text: the machine and
    // Cranelift's settings.
    let code = code.map(|mut c| {
        c.header += &format!("machine {}\n{}", isa.triple(), isa.flags());
        for f in isa.isa_flags() {
            c.header += &format!("{f}\n");
        }
        crate::code_cache::Pack::open(c)
    });
    let ob = cranelift_object::ObjectBuilder::new(isa, "checkers_program", cranelift_module::default_libcall_names())
        .map_err(|e| e.to_string())?;
    let module = cranelift_object::ObjectModule::new(ob);
    let mut gen = codegen::Gen::new(module, p, g);
    gen.code = code;
    crate::phase::time("code generation", || {
        gen.define_new();
        gen.define_c_main(&desc);
    });
    if std::env::var_os("CHECKERS_COMPILED").is_some() {
        eprintln!("functions compiled: {} of {}", gen.compiled.0, gen.compiled.1);
    }
    if let Some(pack) = gen.code.take() {
        crate::phase::time("keeping code", || pack.save());
    }
    Ok(crate::phase::time("object file", || gen.m.finish().emit().map_err(|e| e.to_string()))?)
}

/// Write an executable (`checkers build`) at `out`, linked under the name
/// `name`.
///
/// The name a program is linked under is part of it: macOS's linker signs
/// the program with it. So `name` is the program's own (its file's), never
/// `out`'s: a program is the same, byte for byte, wherever it is written
/// (`-o`, or `.checkers/programs/`, copied to `-o` later).
pub fn build(g: &Globals, main: DefId, name: &str, out: &std::path::Path, code: Option<crate::code_cache::Place>) -> Result<(), Stopped> {
    let bytes = object(g, main, host_isa()?, code)?;
    let dir = std::env::temp_dir().join(format!("checkers-build-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let obj = dir.join("program.o");
    std::fs::write(&obj, bytes).map_err(|e| e.to_string())?;
    let lib = runtime_library()?;
    // Linked as `name` in a directory of its own beside `out`, then
    // renamed: `out` may be running, or written by another build at once
    // (two `checkers run`s of one program).
    let out_name = out.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let private = out.with_file_name(format!(".{out_name}.{}", crate::known_cache::unique()));
    std::fs::create_dir(&private).map_err(|e| format!("cannot write `{}`: {e}", out.display()))?;
    let linked = private.join(name);
    let status = crate::phase::time("linking", || {
        std::process::Command::new(std::env::var("CC").unwrap_or_else(|_| "cc".into()))
            .arg("-o")
            .arg(&linked)
            .arg(&obj)
            .arg(&lib)
            .args(SYSTEM_LIBS)
            .status()
    });
    let _ = std::fs::remove_dir_all(&dir);
    let placed = match status {
        Ok(s) if s.success() => std::fs::rename(&linked, out).map_err(|e| format!("cannot write `{}`: {e}", out.display())),
        Ok(s) => Err(format!("linking failed ({s})")),
        Err(e) => Err(format!("running the C compiler to link: {e}")),
    };
    let _ = std::fs::remove_dir_all(&private);
    Ok(placed?)
}

/// The system libraries the runtime (a Rust static library) needs.
#[cfg(target_os = "linux")]
const SYSTEM_LIBS: &[&str] = &["-lpthread", "-ldl", "-lm", "-lrt", "-lutil", "-lgcc_s", "-lc"];
/// On macOS everything is in libSystem, which the C compiler links anyway.
#[cfg(target_vendor = "apple")]
const SYSTEM_LIBS: &[&str] = &[];

/// The runtime library to link programs with: the `libcheckers_rt.a` built
/// with this `ckc`, the one whose symbol table names `ck_runtime_<BUILD>`
/// (`rt/build.rs`, #1488). It is the one `CHECKERS_RT_LIB` names, else one
/// next to `ckc` (an installed copy) or where Cargo built it: in `deps/`
/// beside `ckc`, or beside the runtime's build script's directory (Cargo
/// before 1.100: `<profile>/build/checkers_rt-<hash>/out` and
/// `<profile>/deps/`; since: `<profile>/build/checkers_rt/<hash>/out`, the
/// library in another `<hash>/out` there). A library from another build of
/// the runtime is never linked: finding only those is an error, not a
/// program that fails to link or misbehaves.
pub(crate) fn runtime_library() -> Result<std::path::PathBuf, String> {
    static FOUND: std::sync::OnceLock<Result<std::path::PathBuf, String>> = std::sync::OnceLock::new();
    FOUND.get_or_init(find_runtime_library).clone()
}

fn find_runtime_library() -> Result<std::path::PathBuf, String> {
    use std::path::{Path, PathBuf};
    let symbol = format!("ck_runtime_{}", checkers_rt::BUILD);
    if let Some(p) = std::env::var_os("CHECKERS_RT_LIB") {
        let p = PathBuf::from(p);
        return match names_symbol(&p, &symbol) {
            Ok(true) => Ok(p),
            Ok(false) => Err(format!("CHECKERS_RT_LIB names `{}`, a runtime library built for another `ckc`", p.display())),
            Err(e) => Err(format!("CHECKERS_RT_LIB names `{}`, which is not a runtime library: {e}", p.display())),
        };
    }
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Some(dir) = std::env::current_exe().ok().as_deref().and_then(Path::parent) {
        // An installation: `bin/ckc` beside `lib/checkers/`, which holds the
        // standard library and the runtime library built with this `ckc`.
        // It links that one only, never one Cargo built somewhere else.
        let installed = dir.join("..").join("lib").join("checkers");
        if installed.is_dir() {
            let installed = std::fs::canonicalize(&installed).unwrap_or(installed);
            let place = format!("in `{}`", installed.display());
            return find_in(&[installed], &symbol, &place, "install Checkers again, or set CHECKERS_RT_LIB to the library's path");
        }
        dirs.push(dir.to_path_buf());
        dirs.push(dir.join("deps"));
    }
    let out = Path::new(checkers_rt::BUILD_OUT_DIR);
    if let Some(pkg) = out.parent().and_then(Path::parent) {
        if pkg.file_name().is_some_and(|n| n == "checkers_rt") {
            if let Ok(rd) = std::fs::read_dir(pkg) {
                dirs.extend(rd.flatten().map(|e| e.path().join("out")));
            }
        } else if let Some(profile) = pkg.parent() {
            dirs.push(profile.join("deps"));
        }
    }
    find_in(&dirs, &symbol, CARGO_PLACE, CARGO_HELP)
}

/// Where a `ckc` that isn't installed looks, and what to do when it finds nothing.
const CARGO_PLACE: &str = "next to `ckc` or where Cargo builds it";
const CARGO_HELP: &str =
    "build `ckc` again with Cargo, which builds the runtime library with it, or set CHECKERS_RT_LIB to the library's path";

/// The newest `libcheckers_rt*.a` in `dirs` that defines `symbol`, or why
/// there is none: `place` says where `dirs` are, `help` what to do.
fn find_in(dirs: &[std::path::PathBuf], symbol: &str, place: &str, help: &str) -> Result<std::path::PathBuf, String> {
    use std::path::PathBuf;
    let mut found: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    for d in dirs {
        let Ok(rd) = std::fs::read_dir(d) else { continue };
        for e in rd.flatten() {
            let name = e.file_name();
            let name = name.to_string_lossy();
            if name.starts_with("libcheckers_rt") && name.ends_with(".a") {
                let path = std::fs::canonicalize(e.path()).unwrap_or_else(|_| e.path());
                if found.iter().all(|(_, p)| *p != path) {
                    let t = e.metadata().and_then(|m| m.modified()).unwrap_or(std::time::UNIX_EPOCH);
                    found.push((t, path));
                }
            }
        }
    }
    // The newest first: the one built with `ckc` usually is.
    found.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    for (_, p) in &found {
        if names_symbol(p, symbol) == Ok(true) {
            return Ok(p.clone());
        }
    }
    Err(match found.as_slice() {
        [] => format!("the runtime library (libcheckers_rt.a) was not found {place}; {help}"),
        [(_, p)] => format!("the runtime library built with this `ckc` was not found, only `{}`, built for another `ckc`; {help}", p.display()),
        [(_, p), rest @ ..] => format!(
            "the runtime library built with this `ckc` was not found, only libraries built for another `ckc`: `{}` and {} more; {help}",
            p.display(),
            rest.len()
        ),
    })
}

/// Whether the static library `path` defines the symbol `symbol`: a search of
/// its symbol table (the archive's first member, `/` or `__.SYMDEF`), or of
/// the whole archive if it has none.
fn names_symbol(path: &std::path::Path, symbol: &str) -> Result<bool, String> {
    use std::io::Read;
    let mut f = std::fs::File::open(path).map_err(|e| e.to_string())?;
    let mut head = [0u8; 68];
    f.read_exact(&mut head).map_err(|_| "not an archive".to_string())?;
    if &head[..8] != b"!<arch>\n" {
        return Err("not an archive".into());
    }
    // A member's header: its name (16 bytes), times and modes (32), size (10).
    let name = &head[8..24];
    let size: Option<u64> = std::str::from_utf8(&head[56..66]).ok().and_then(|s| s.trim().parse().ok());
    let symtab = name.starts_with(b"/ ") || name.starts_with(b"/SYM64/") || name.starts_with(b"__.SYMDEF") || name.starts_with(b"#1/");
    let mut bytes = Vec::new();
    match size {
        Some(n) if symtab => f.take(n).read_to_end(&mut bytes),
        _ => f.read_to_end(&mut bytes),
    }
    .map_err(|e| e.to_string())?;
    // Every symbol table, and every object's string table, ends a name with
    // a NUL (macOS's begin with `_`).
    let mut needle = symbol.as_bytes().to_vec();
    needle.push(0);
    Ok(bytes.windows(needle.len()).any(|w| w == needle))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A static library of no objects whose symbol table names `symbol`.
    fn archive(path: &std::path::Path, symbol: &str) {
        let mut table = vec![0, 0, 0, 1, 0, 0, 0, 0];
        table.extend_from_slice(symbol.as_bytes());
        table.push(0);
        if table.len() % 2 == 1 {
            table.push(b'\n');
        }
        let mut a = b"!<arch>\n".to_vec();
        a.extend_from_slice(format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", "/", 0, 0, 0, 0, table.len()).as_bytes());
        a.extend_from_slice(&table);
        std::fs::write(path, a).unwrap();
    }

    /// The runtime library defining the symbol is found, the newest of
    /// those that do, never a newer one that doesn't; with none, the
    /// message names what was passed over.
    #[test]
    fn runtime_library_by_symbol() {
        let dir = std::env::temp_dir().join(format!("checkers-find-rt-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (old, new) = (dir.join("old"), dir.join("new"));
        std::fs::create_dir_all(&old).unwrap();
        std::fs::create_dir_all(&new).unwrap();
        let dirs = [new.clone(), old.clone(), dir.join("missing")];
        assert_eq!(
            find_in(&dirs, "ck_runtime_1", CARGO_PLACE, CARGO_HELP),
            Err("the runtime library (libcheckers_rt.a) was not found next to `ckc` or where Cargo builds it; build `ckc` again with Cargo, which builds the runtime library with it, or set CHECKERS_RT_LIB to the library's path".into())
        );
        archive(&old.join("libcheckers_rt-a.a"), "ck_runtime_1");
        std::thread::sleep(std::time::Duration::from_millis(20));
        archive(&new.join("libcheckers_rt-b.a"), "ck_runtime_2");
        assert_eq!(find_in(&dirs, "ck_runtime_1", CARGO_PLACE, CARGO_HELP), Ok(old.join("libcheckers_rt-a.a").canonicalize().unwrap()));
        assert_eq!(find_in(&dirs, "ck_runtime_2", CARGO_PLACE, CARGO_HELP), Ok(new.join("libcheckers_rt-b.a").canonicalize().unwrap()));
        // A prefix of a symbol is not the symbol.
        let err = find_in(&dirs, "ck_runtime_", CARGO_PLACE, CARGO_HELP).unwrap_err();
        assert!(err.starts_with("the runtime library built with this `ckc` was not found, only libraries built for another `ckc`: `"), "{err}");
        assert!(err.contains("libcheckers_rt-b.a` and 1 more;"), "{err}");
        let err = find_in(&dirs[1..], "ck_runtime_3", CARGO_PLACE, CARGO_HELP).unwrap_err();
        assert!(err.starts_with("the runtime library built with this `ckc` was not found, only `"), "{err}");
        assert!(err.ends_with("libcheckers_rt-a.a`, built for another `ckc`; build `ckc` again with Cargo, which builds the runtime library with it, or set CHECKERS_RT_LIB to the library's path"), "{err}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    const MACHINES: [(&str, usize); 4] =
        [("x86_64-unknown-linux-gnu", 8), ("x86_64-apple-darwin", 8), ("aarch64-unknown-linux-gnu", 6), ("aarch64-apple-darwin", 6)];

    fn isa(triple: &str) -> std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa> {
        cranelift_codegen::isa::lookup_by_name(triple).expect(triple).finish(flags().unwrap()).expect(triple)
    }

    /// Each machine returns as many words in registers as its `tail`
    /// calling convention has registers for, and no more.
    #[test]
    fn return_words_by_machine() {
        for (triple, n) in MACHINES {
            assert_eq!(codegen::return_words(&*isa(triple)), n, "{triple}");
        }
    }

    /// The shared dispatcher calls code in independent modules at every
    /// supported arity, including arguments passed on the stack.
    #[test]
    fn shared_dispatcher_calls_every_arity() {
        use checkers_rt::word as w;
        for offset in [10, 100] {
            let g = Globals::default();
            let mut p = lower::Program::new(&g);
            for n in 0..=lower::MAX_ARITY {
                p.funcs.push(lower::Func {
                    name: format!("arity_{n}"),
                    owner: lower::NO_OWNER,
                    kind: lower::FnKind::Global,
                    params: (0..n as u32).collect(),
                    body: if n == 0 { lower::E::Int(offset) } else { lower::E::Var(n as u32 - 1) },
                    nvars: n as u32,
                    rets: 1,
                    bounds: Default::default(),
                });
            }
            let mut gen = codegen::Gen::importing_invoke(jit_module(), p, &g);
            gen.define_new();
            gen.m.finalize_definitions().unwrap();
            let invoke = shared_invoke();
            for n in 0..=lower::MAX_ARITY {
                let args: Vec<_> = (0..n).map(|i| w::mk_int(offset + i as i64)).collect();
                let code = gen.m.get_finalized_function(gen.func_id(n as u32)) as u64;
                let result = invoke(code, w::ERASED, args.as_ptr(), n as u64);
                assert_eq!(result, w::mk_int(offset + n.saturating_sub(1) as i64), "arity {n}");
            }
            // No values or threads retain this module's code.
            unsafe { gen.m.free_memory() };
        }
    }

    /// The functions of a test program in tests/run/, ready to compile.
    fn funcs_of(name: &'static str, f: impl FnOnce(&lower::Program) + Send + 'static) {
        let path = format!("{}/tests/run/{name}", env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(&path).unwrap();
        let dir = std::path::Path::new(&path).parent().unwrap().to_path_buf();
        crate::with_big_stack(move || {
            let (e, main, report) = crate::ready_to_run(name, &text, &dir, false).map_err(|r| r.report).unwrap();
            assert_eq!(report, "");
            f(&prepare(&e.g, main, host_return_words()));
        })
    }

    /// How many parameters a copy takes, as `spec` makes it.
    fn copy_params(c: &spec::Copy) -> usize {
        match &c.body {
            spec::Body::Term(t) => {
                let (mut n, mut b) = (0, t);
                while let crate::core::Tm::Lam(_, _, _, x) = b {
                    n += 1;
                    b = x;
                }
                n
            }
            spec::Body::Folded { code, .. } => lower::lams(code).0,
            spec::Body::Lambda => unreachable!("no code names a lambda's copy"),
        }
    }

    /// A copy made for a known dictionary takes neither the dictionary nor
    /// the type (tests/run/copy_params.ck): `lo`'s copies take `x` and `y`.
    /// A copy that would take nothing keeps one parameter. The copies are
    /// read as `spec` makes them, before small functions are inlined.
    #[test]
    fn copies_take_no_dictionaries() {
        funcs_of("copy_params.ck", |p| {
            let specs = p.specs.borrow();
            let arity = |name: &str| {
                let mut out: Vec<usize> = specs
                    .copies
                    .iter()
                    .filter(|c| p.names[c.of.0 as usize] == name)
                    .map(copy_params)
                    .collect();
                out.dedup();
                out
            };
            // `lo`'s copies for a dictionary take its two values (`lo 5 3`
            // in `pick`'s copy, both known, is computed, §8.9).
            assert_eq!(arity("lo"), [2]);
            assert_eq!(arity("nothing"), [1]);
        })
    }

    /// A standard library function called from a program with a value known
    /// when compiling is specialized on it (§14), as the program's own are
    /// (tests/run/std_specialized.ck): `take 2 args` calls a copy of `take`
    /// that takes only the list.
    #[test]
    fn std_calls_are_specialized_on_known_values() {
        funcs_of("std_specialized.ck", |p| {
            let specs = p.specs.borrow();
            let arities: Vec<usize> = specs
                .copies
                .iter()
                .filter(|c| p.names[c.of.0 as usize] == "take")
                .map(copy_params)
                .collect();
            assert!(arities.contains(&1), "take's copies take {arities:?} parameters");
        })
    }

    /// A call is specialized on an argument known only once other code is
    /// folded, as on a literal (§8.9, tests/run/late_specialized.ck): both
    /// of `main`'s calls of `scale`, in the lines of its `do` block, call a
    /// copy taking only `x`.
    #[test]
    fn late_known_arguments_are_specialized_on() {
        fn calls(e: &lower::E, out: &mut Vec<u32>) {
            use lower::E;
            match e {
                E::Call { f, args, .. } => {
                    out.push(*f);
                    args.iter().for_each(|a| calls(a, out));
                }
                E::Dup(_, b) | E::Drop(_, b) | E::DropReuse(_, _, _, b) | E::At(_, b) => calls(b, out),
                E::Borrow { args, .. } | E::Tuple(args) | E::Par(args) | E::Multi(args) => args.iter().for_each(|a| calls(a, out)),
                E::Let(_, a, b) | E::LetMulti(_, a, b) => {
                    calls(a, out);
                    calls(b, out);
                }
                E::Apply { f, args, .. } => {
                    calls(f, out);
                    args.iter().for_each(|a| calls(a, out));
                }
                E::Con { fields, .. } => fields.iter().for_each(|a| calls(a, out)),
                E::Case { arms, lits, default, .. } => {
                    arms.iter().for_each(|a| calls(&a.body, out));
                    lits.iter().for_each(|(_, b)| calls(b, out));
                    default.iter().for_each(|d| calls(d, out));
                }
                _ => {}
            }
        }
        funcs_of("late_specialized.ck", |p| {
            // `main`'s calls, and those of the copies of `Io`'s `bind` its
            // `do` block calls: its lines.
            let main = p.funcs.iter().find(|f| f.name == "main").expect("main");
            let mut out = Vec::new();
            calls(&main.body, &mut out);
            let mut seen = std::collections::HashSet::new();
            let mut k = 0;
            while k < out.len() {
                let g = out[k];
                if p.funcs[g as usize].name == "Monad Io.bind" && seen.insert(g) {
                    calls(&p.funcs[g as usize].body, &mut out);
                }
                k += 1;
            }
            let scale: Vec<usize> = out.iter().map(|f| &p.funcs[*f as usize]).filter(|f| f.name == "scale").map(|f| f.params.len()).collect();
            assert_eq!(scale, [1, 1], "{}", dump(&main.body, 0));
            let copies: std::collections::HashSet<u32> = out.iter().copied().filter(|f| p.funcs[*f as usize].name == "scale").collect();
            assert_eq!(copies.len(), 1, "one copy serves both calls");
        })
    }

    /// In a development build, recursion on a known value makes one copy,
    /// not one per step (§8.9 *Unrolling*, tests/run/known_recursion.ck):
    /// `down 3 x`'s copy calls the general `down` with `2`.
    #[test]
    fn recursion_on_a_known_value_makes_one_copy_in_development() {
        funcs_of("known_recursion.ck", |p| {
            let specs = p.specs.borrow();
            let down: Vec<usize> = specs.copies.iter().filter(|c| p.names[c.of.0 as usize] == "down").map(copy_params).collect();
            assert_eq!(down, [1]);
        })
    }

    /// A value given through `std.hint.blackbox` is not known when compiling
    /// (§8.9, tests/run/blackbox.ck): `main` calls it and adds at run time.
    #[test]
    fn blackbox_is_not_folded() {
        funcs_of("blackbox.ck", |p| {
            let main = p.funcs.iter().find(|f| f.name == "main").expect("main");
            let code = dump(&main.body, 0);
            assert!(code.contains("ckb_hint_blackbox") && code.contains("Prim(Add"), "{code}");
        })
    }

    /// Whether `e` duplicates or drops `v`.
    fn counts(e: &lower::E, v: lower::V) -> bool {
        use lower::E;
        match e {
            E::Dup(x, b) | E::Drop(x, b) | E::DropReuse(x, _, _, b) => *x == v || counts(b, v),
            E::Borrow { drops, args, .. } => drops.contains(&v) || args.iter().any(|a| counts(a, v)),
            E::Let(_, a, b) | E::LetMulti(_, a, b) => counts(a, v) || counts(b, v),
            E::Call { args, .. } | E::Tuple(args) | E::Par(args) | E::Multi(args) => args.iter().any(|a| counts(a, v)),
            E::Apply { f, args, .. } => counts(f, v) || args.iter().any(|a| counts(a, v)),
            E::Con { fields, .. } => fields.iter().any(|a| counts(a, v)),
            E::Case { arms, lits, default, .. } => {
                arms.iter().any(|a| counts(&a.body, v)) || lits.iter().any(|(_, b)| counts(b, v)) || default.as_ref().is_some_and(|d| counts(d, v))
            }
            E::At(_, b) => counts(b, v),
            _ => false,
        }
    }

    /// A parameter a loop only reads and passes on unchanged is borrowed
    /// (tests/run/borrowed_params.ck): `walk`'s `n` is neither duplicated
    /// nor dropped; `longer` borrows the string it compares with and owns
    /// the list whose cells it reuses. Both are recursive, so neither is
    /// inlined.
    #[test]
    fn loops_borrow_what_they_pass_on() {
        funcs_of("borrowed_params.ck", |p| {
            let func = |name: &str| p.funcs.iter().position(|f| f.name == name).unwrap();
            let walk = func("walk");
            assert_eq!(p.borrowed.get(&(walk as u32)).map(Vec::as_slice), Some(&[true, false, false][..]));
            assert!(!counts(&p.funcs[walk].body, p.funcs[walk].params[0]));
            assert_eq!(p.borrowed.get(&(func("longer") as u32)).map(Vec::as_slice), Some(&[true, false][..]));
        })
    }

    /// Results returned as their parts, six to eight words wide
    /// (tests/run/unboxed_wide.ck), compile for every machine: none returns
    /// more words than the machine has registers for, and each returns as
    /// many as it can.
    #[test]
    fn wide_results_compile_for_every_machine() {
        crate::with_big_stack(|| {
            let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/run/unboxed_wide.ck");
            let text = std::fs::read_to_string(path).unwrap();
            let dir = std::path::Path::new(path).parent().unwrap();
            let (e, main, report) = crate::ready_to_run("unboxed_wide.ck", &text, dir, false).map_err(|r| r.report).unwrap();
            assert_eq!(report, "");
            for (triple, n) in MACHINES {
                let p = prepare(&e.g, main, n);
                let widest = p.funcs.iter().map(|f| f.rets).max().unwrap();
                assert_eq!(widest, n, "{triple}: the widest result");
                object(&e.g, main, isa(triple), None).unwrap_or_else(|m| panic!("{triple}: {m}"));
            }
        })
    }

    /// Each function's name and machine code for `triple`, of the program
    /// in `tests/run/<name>.ck`, every runtime error's owner written as 0:
    /// code put into another function names where it came from.
    fn machine_code(name: &str, triple: &str) -> Vec<(String, String)> {
        machine_code_as(name, triple, true)
    }

    /// `machine_code`, as if the program were `proved` or not (§13.3).
    fn machine_code_as(name: &str, triple: &str, proved: bool) -> Vec<(String, String)> {
        let path = format!("{}/tests/run/{name}.ck", env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(&path).unwrap();
        let dir = std::path::Path::new(&path).parent().unwrap();
        let (mut e, main, report) = crate::ready_to_run(&format!("{name}.ck"), &text, dir, false).map_err(|r| r.report).unwrap();
        assert_eq!(report, "");
        assert!(e.g.proved, "`{name}` relies on an `admit`");
        e.g.proved = proved;
        let isa = isa(triple);
        let p = prepare(&e.g, main, codegen::return_words(&*isa));
        let ob = cranelift_object::ObjectBuilder::new(isa, "test", cranelift_module::default_libcall_names()).unwrap();
        let mut gen = codegen::Gen::new(cranelift_object::ObjectModule::new(ob), p, &e.g);
        gen.disasm = Some(Vec::new());
        gen.define_new();
        gen.disasm.unwrap()
    }

    /// The code of the function named `f` (the only one).
    fn code_of<'a>(code: &'a [(String, String)], f: &str) -> &'a str {
        let found: Vec<&(String, String)> = code.iter().filter(|(n, _)| n == f).collect();
        assert_eq!(found.len(), 1, "functions named `{f}`");
        &found[0].1
    }

    /// The table of hand-written `Debug` instances is static data, laid out
    /// when the program is compiled (tests/run/debug_table_static.ck): its
    /// code is its value, so the runtime is handed the value and runs
    /// nothing to build it.
    #[test]
    fn debug_table_is_static() {
        funcs_of("debug_table_static.ck", |p| {
            let f = p.debug.expect("a table of `Debug` instances");
            assert!(matches!(p.funcs[f as usize].body, lower::E::Static(..)), "{}", dump(&p.funcs[f as usize].body, 0));
        })
    }

    /// Known parts of code are computed when compiling (§8.9,
    /// tests/run/folded.ck): `x < LIMIT * 2` compiles as `x < 2097152`, and
    /// `scale 3 x` calls a copy of `scale` for `3` whose code is `by_hand`'s,
    /// the general `scale` not being compiled at all.
    #[test]
    fn known_parts_are_computed() {
        crate::with_big_stack(|| {
            for (triple, _) in MACHINES {
                let code = machine_code("folded", triple);
                assert_eq!(code_of(&code, "under"), code_of(&code, "under_number"), "{triple}");
                assert_eq!(code_of(&code, "scale"), code_of(&code, "by_hand"), "{triple}");
            }
        })
    }

    /// An operation computed when compiling whose value is a function is
    /// static data (§8.9, tests/run/folded_function.ck): the arms of `pick`
    /// and `pick_partial` are closures laid out in the program, as the
    /// constants `by_hand` and `by_hand_partial` return are, a lambda's and
    /// a function given an argument. No function of the program builds a
    /// closure or a partial application when it runs.
    #[test]
    fn functions_computed_when_compiling_are_static() {
        fn builds(e: &lower::E) -> bool {
            use lower::E;
            match e {
                E::MkClo { .. } => true,
                E::Apply { f, args, .. } => matches!(**f, E::Global(_)) || builds(f) || args.iter().any(builds),
                E::Dup(_, b) | E::Drop(_, b) | E::DropReuse(_, _, _, b) | E::At(_, b) => builds(b),
                E::Borrow { args, .. } | E::Tuple(args) | E::Par(args) | E::Multi(args) | E::Call { args, .. } => args.iter().any(builds),
                E::Let(_, a, b) | E::LetMulti(_, a, b) => builds(a) || builds(b),
                E::Con { fields, .. } => fields.iter().any(builds),
                E::Case { arms, lits, default, .. } => arms.iter().any(|a| builds(&a.body)) || lits.iter().any(|(_, b)| builds(b)) || default.iter().any(|d| builds(d)),
                _ => false,
            }
        }
        funcs_of("folded_function.ck", |p| {
            let names = ["main", "pick", "pick_partial", "by_hand", "by_hand_partial"];
            for f in p.funcs.iter().filter(|f| names.contains(&f.name.as_str())) {
                assert!(!builds(&f.body), "`{}` builds a closure:\n{}", f.name, dump(&f.body, 0));
            }
        })
    }

    /// Actions chained by a `bind` written in the program
    /// (tests/run/monadic_bind.ck) compile to direct calls: no function of
    /// the program builds a closure or calls one, and `walk`, binding once
    /// per step, calls itself in tail position: a loop.
    #[test]
    fn monadic_binds_are_direct_calls() {
        fn applies(e: &lower::E) -> bool {
            use lower::E;
            match e {
                E::MkClo { .. } | E::Apply { .. } => true,
                E::Dup(_, b) | E::Drop(_, b) | E::DropReuse(_, _, _, b) | E::At(_, b) => applies(b),
                E::Borrow { args, .. } | E::Tuple(args) | E::Par(args) | E::Multi(args) | E::Call { args, .. } => args.iter().any(applies),
                E::Let(_, a, b) | E::LetMulti(_, a, b) => applies(a) || applies(b),
                E::Con { fields, .. } => fields.iter().any(applies),
                E::Case { arms, lits, default, .. } => arms.iter().any(|a| applies(&a.body)) || lits.iter().any(|(_, b)| applies(b)) || default.iter().any(|d| applies(d)),
                _ => false,
            }
        }
        fn tail_calls(e: &lower::E, f: u32) -> bool {
            use lower::E;
            match e {
                E::Call { f: g, tail, .. } => *tail && *g == f,
                E::Dup(_, b) | E::Drop(_, b) | E::DropReuse(_, _, _, b) | E::At(_, b) | E::Let(_, _, b) | E::LetMulti(_, _, b) => tail_calls(b, f),
                E::Case { arms, lits, default, .. } => arms.iter().any(|a| tail_calls(&a.body, f)) || lits.iter().any(|(_, b)| tail_calls(b, f)) || default.iter().any(|d| tail_calls(d, f)),
                _ => false,
            }
        }
        funcs_of("monadic_bind.ck", |p| {
            let names = ["main", "pure", "bind", "step", "by_lambdas", "add", "step_add", "by_names", "by_actions", "walk"];
            for f in p.funcs.iter().filter(|f| names.contains(&f.name.as_str())) {
                assert!(!applies(&f.body), "`{}` builds or calls a closure:\n{}", f.name, dump(&f.body, 0));
            }
            let walk: Vec<usize> = (0..p.funcs.len()).filter(|i| p.funcs[*i].name == "walk").collect();
            assert!(walk.iter().any(|i| tail_calls(&p.funcs[*i].body, *i as u32)), "no `walk` calls itself: {walk:?}");
        })
    }

    /// A lambda's closure computed when compiling is one function however
    /// the code computing it was compiled (§8.9,
    /// tests/run/folded_lambda_shared.ck): `pick`'s `wrap [1]`, folded in
    /// `pick`'s code where `onto xs []` calls a copy of `onto`, and the
    /// constant `ONE`, computed by itself, are one value, so the program
    /// has one function for each of its two lambdas' closures.
    #[test]
    fn equal_lambda_closures_are_one_function() {
        funcs_of("folded_lambda_shared.ck", |p| {
            let lambdas: Vec<&str> = p.funcs.iter().filter(|f| matches!(f.kind, lower::FnKind::Lambda { .. })).map(|f| f.name.as_str()).collect();
            assert_eq!(lambdas.len(), 2, "{lambdas:?}");
        })
    }

    /// A lambda that captures nothing, in a function's code, is static
    /// data (§8.9, tests/run/closed_lambda.ck): `closed` returns closures
    /// laid out in the program, so it allocates nothing (no `ck_alloc`).
    #[test]
    fn closed_lambdas_are_static() {
        crate::with_big_stack(|| {
            for (triple, _) in MACHINES {
                let code = machine_code("closed_lambda", triple);
                let c = code_of(&code, "closed");
                assert!(!c.contains("ck_alloc"), "{triple}: `closed` allocates:\n{c}");
            }
        })
    }

    /// Code put into a function from another (`at`: a small function
    /// inlined) compiles as the same code written there: a comparison's
    /// `Bool` is branched on, not built and dropped, and a remainder by a
    /// small integer is known to be one (tests/run/at_compare.ck).
    #[test]
    fn code_from_another_function_compiles_the_same() {
        crate::with_big_stack(|| {
            for (triple, _) in MACHINES {
                let code = machine_code("at_compare", triple);
                assert_eq!(code_of(&code, "pick"), code_of(&code, "pick_int"), "{triple}");
                assert_eq!(code_of(&code, "step"), code_of(&code, "step_int"), "{triple}");
            }
        })
    }

    /// Integers whose types bound them (tests/run/bounded_ints.ck) need no
    /// runtime: no small-integer test, overflow check or zero test, so no
    /// slow path calling the runtime and no `drop`s. A product of two `I32`s
    /// can reach 2^62, past the small integers: it keeps its check.
    #[test]
    fn bounded_integers_need_no_runtime() {
        crate::with_big_stack(|| {
            for (triple, _) in MACHINES {
                let code = machine_code("bounded_ints", triple);
                for f in ["add_bytes", "spread", "halves", "take"] {
                    let c = code_of(&code, f);
                    assert!(!c.contains("ext_name"), "{triple}: `{f}` calls the runtime:\n{c}");
                }
                assert!(code_of(&code, "product").contains("ext_name"), "{triple}: `product` without its overflow path");
            }
        })
    }

    /// A chain of five `bind`s (tests/run/bind_chain.ck) is one function,
    /// each continuation's copy of `bind` put into the copy before it, the
    /// one caller: the same machine code as the same steps written one
    /// after the other, so it does the same work.
    #[test]
    fn bind_chains_compile_as_the_direct_style() {
        crate::with_big_stack(|| {
            for (triple, _) in MACHINES {
                let code = machine_code("bind_chain", triple);
                assert_eq!(code_of(&code, "bind"), code_of(&code, "direct"), "{triple}");
            }
        })
    }

    /// A function called from one place is put there with its parameters'
    /// bounds (tests/run/merged_bounds.ck): `sum_bytes`, put into `picked`,
    /// adds the `U8`s `picked` reads from fields as it did as a function of
    /// its own, with no overflow path (`ckw_add`), though fields' types
    /// give no bounds.
    #[test]
    fn merged_functions_keep_their_bounds() {
        crate::with_big_stack(|| {
            for (triple, _) in MACHINES {
                let code = machine_code("merged_bounds", triple);
                let c = code_of(&code, "picked");
                assert!(!c.contains("ckw_add"), "{triple}: `picked` has an overflow path:\n{c}");
            }
        })
    }

    /// A loop over bytes (tests/run/loop_code.ck, `walk`) calls the runtime
    /// only where a value isn't what its code expects: an argument that
    /// isn't an array (`ck_len`), an index that isn't a small integer
    /// (`ckw_cmp`), and bytes stored neither as bytes nor as words
    /// (`ck_index`: reading goes by the header, §14 *Arrays*). Reading
    /// the elements, `i + 1` and the `Bool` of the
    /// `and` need none. The same loop at a type parameter, called at
    /// `Bytes` (`same`), is a copy for `U8`: the same code.
    #[test]
    fn loops_over_bytes_need_no_runtime() {
        crate::with_big_stack(|| {
            for (triple, _) in MACHINES {
                let code = machine_code("loop_code", triple);
                let walk = code_of(&code, "walk");
                let called: std::collections::BTreeSet<&str> =
                    walk.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| w.starts_with("ck_") || w.starts_with("ckw_")).collect();
                assert!(called.iter().all(|f| ["ck_len", "ckw_cmp", "ck_index"].contains(f)), "{triple}: `walk` calls {called:?}:\n{walk}");
                assert_eq!(code_of(&code, "same"), walk, "{triple}");
            }
        })
    }

    /// A value known at compile time compiles as the same value written as
    /// a literal (tests/run/known_bounds.ck): as a bound, `a < math.pow 2
    /// 32` as `a < 4294967296`, `a < LIMIT` as `a < 1000`, and a std or
    /// sealed function's value (`count` of an array, the program's own
    /// `limits.power_of_two`) as `256`, and so is a value computed by a
    /// function of the same module (`own_size`); in code, `LIMIT` as `1000`.
    #[test]
    fn known_bounds_compile_as_literals() {
        crate::with_big_stack(|| {
            for (triple, _) in MACHINES {
                let code = machine_code("known_bounds", triple);
                assert_eq!(code_of(&code, "by_call"), code_of(&code, "by_literal"), "{triple}");
                assert_eq!(code_of(&code, "by_name"), code_of(&code, "by_number"), "{triple}");
                assert_eq!(code_of(&code, "with_name"), code_of(&code, "with_number"), "{triple}");
                assert_eq!(code_of(&code, "by_std"), code_of(&code, "by_bytes"), "{triple}");
                assert_eq!(code_of(&code, "by_own"), code_of(&code, "by_bytes"), "{triple}");
                assert_eq!(code_of(&code, "by_module"), code_of(&code, "by_bytes"), "{triple}");
            }
        })
    }

    /// A constant only code generation wants (tests/run/known_release.ck,
    /// `FAR`, past the work limit): compiled as its value in a release
    /// build, not in a development one, where it costs too much (§8.9).
    #[test]
    fn release_builds_compute_constants_to_completion() {
        crate::with_big_stack(|| {
            let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/run/known_release.ck");
            let text = std::fs::read_to_string(path).unwrap();
            let dir = std::path::Path::new(path).parent().unwrap();
            for release in [false, true] {
                let (e, ..) = crate::ready_to_run("known_release.ck", &text, dir, release).map_err(|r| r.report).unwrap();
                let far = e.g.defs.iter().position(|d| &*d.name == "FAR" && &*d.module == "known_release").unwrap();
                let known = crate::core::known_const(&e.g, crate::core::DefId(far as u32));
                assert_eq!(known.is_some(), release, "release: {release}");
            }
        })
    }

    /// Constants of every type known at compile time are static data
    /// (§8.9): a program's code has no constant computed on first use
    /// (`FnKind::Caf`, read through a slot checked for `UNSET`).
    #[test]
    fn known_constants_have_no_first_use_code() {
        crate::with_big_stack(|| {
            for name in ["known_baked", "known_arrays", "known_closures", "known_closure"] {
                let path = format!("{}/tests/run/{name}.ck", env!("CARGO_MANIFEST_DIR"));
                let text = std::fs::read_to_string(&path).unwrap();
                let dir = std::path::Path::new(&path).parent().unwrap().to_path_buf();
                let (e, main, _) = crate::ready_to_run(&format!("{name}.ck"), &text, &dir, false).map_err(|r| r.report).unwrap();
                let p = super::prepare(&e.g, main, super::host_return_words());
                // A definition's constant (not the closed code a program
                // runs once at start, its `Debug` instances' table).
                let cafs: Vec<&str> = p
                    .funcs
                    .iter()
                    .filter(|f| matches!(f.kind, super::lower::FnKind::Caf) && (f.owner as usize) < e.g.defs.len())
                    .map(|f| f.name.as_str())
                    .collect();
                assert!(cafs.is_empty(), "{name}: computed on first use: {cafs:?}");
            }
        })
    }

    /// A 128-bit `/` or `%` by a constant below 2^32 multiplies rather than
    /// divides (tests/run/wide_division_constant.ck): the program's function
    /// for each such divisor has no division instruction, where the one for
    /// a divisor given when the program runs has.
    #[test]
    fn constant_divisors_have_no_division() {
        crate::with_big_stack(|| {
            // An instruction whose name is a division's (not a symbol named
            // with one, `ck_div`, the runtime's, past 128 bits).
            let divides = |code: &str| code.lines().any(|l| l.split_whitespace().next().is_some_and(|w| matches!(w.trim_end_matches(|c: char| !c.is_ascii_alphabetic()), "div" | "udiv" | "sdiv" | "idiv" | "divq" | "udiv_imm")));
            for (triple, _) in MACHINES {
                let code = machine_code("wide_division_constant", triple);
                for f in ["ckw_div_by_10", "ckw_rem_by_10", "ckw_div_by_7", "ckw_div_by_4294967295"] {
                    let c = code_of(&code, f);
                    assert!(!divides(c), "{triple}: `{f}` divides:\n{c}");
                }
                assert!(divides(code_of(&code, "ckw_div")), "{triple}: `ckw_div` doesn't divide");
            }
        })
    }

    /// A guarded operation whose obligation is proved has no run-time check
    /// (§13.3, tests/run/proved_guards.ck): a division by a divisor proved
    /// not zero is one whose bounds show it, and a `Nat` subtraction, a
    /// division and an index are shorter than where their checks are kept.
    /// (A `when`'s check is the runtime's, told whether to make it.)
    #[test]
    fn proved_operations_have_no_checks() {
        crate::with_big_stack(|| {
            for (triple, _) in MACHINES {
                let code = machine_code("proved_guards", triple);
                assert_eq!(code_of(&code, "nonzero"), code_of(&code, "positive"), "{triple}");
                let checked = machine_code_as("proved_guards", triple, false);
                for f in ["nat_less", "nonzero", "byte_at"] {
                    let (proved, kept) = (code_of(&code, f), code_of(&checked, f));
                    assert!(proved.lines().count() < kept.lines().count(), "{triple}: `{f}` keeps its check:\n{proved}");
                }
            }
        })
    }

    /// Integers' inline paths (tests/run/small_int_edges.ck: overflow
    /// checks, constants, comparisons branched on; wide_int_edges.ck: on
    /// 128 bits) compile for every machine, whose overflow-checking and
    /// 128-bit instructions differ.
    #[test]
    fn integer_paths_compile_for_every_machine() {
        crate::with_big_stack(|| {
            for name in ["small_int_edges.ck", "wide_int_edges.ck"] {
                let path = format!("{}/tests/run/{name}", env!("CARGO_MANIFEST_DIR"));
                let text = std::fs::read_to_string(&path).unwrap();
                let dir = std::path::Path::new(&path).parent().unwrap();
                let (e, main, report) = crate::ready_to_run(name, &text, dir, false).map_err(|r| r.report).unwrap();
                assert_eq!(report, "");
                for (triple, _) in MACHINES {
                    object(&e.g, main, isa(triple), None).unwrap_or_else(|m| panic!("{name}, {triple}: {m}"));
                }
            }
        })
    }

    /// Calls of the runtime's arithmetic, counted.
    static ARITHMETIC: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    fn counted() {
        ARITHMETIC.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }

    extern "C" fn add(a: u64, b: u64) -> u64 {
        counted();
        checkers_rt::ops::ck_add(a, b)
    }
    extern "C" fn sub(a: u64, b: u64) -> u64 {
        counted();
        checkers_rt::ops::ck_sub(a, b)
    }
    extern "C" fn natsub(a: u64, b: u64, o: u64) -> u64 {
        counted();
        checkers_rt::ops::ck_natsub(a, b, o)
    }
    extern "C" fn mul(a: u64, b: u64) -> u64 {
        counted();
        checkers_rt::ops::ck_mul(a, b)
    }
    extern "C" fn div(a: u64, b: u64, o: u64) -> u64 {
        counted();
        checkers_rt::ops::ck_div(a, b, o)
    }
    extern "C" fn rem(a: u64, b: u64, o: u64) -> u64 {
        counted();
        checkers_rt::ops::ck_rem(a, b, o)
    }
    extern "C" fn neg(a: u64) -> u64 {
        counted();
        checkers_rt::ops::ck_neg(a)
    }
    extern "C" fn cmp(a: u64, b: u64) -> i64 {
        counted();
        checkers_rt::ops::ck_cmp(a, b)
    }
    extern "C" fn eq(a: u64, b: u64, o: u64) -> u64 {
        counted();
        checkers_rt::ops::ck_eq(a, b, o)
    }
    extern "C" fn ne(a: u64, b: u64, o: u64) -> u64 {
        counted();
        checkers_rt::ops::ck_ne(a, b, o)
    }

    /// Numbers within 128 bits (tests/run/wide_int_inline.ck: small
    /// integers whose operations overflow a word, and two-word numbers)
    /// are computed in compiled code (the program's 128-bit functions):
    /// running the program calls none of the runtime's arithmetic.
    #[test]
    fn numbers_within_128_bits_need_no_runtime() {
        crate::with_big_stack(|| {
            let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/run/wide_int_inline.ck");
            let text = std::fs::read_to_string(path).unwrap();
            let dir = std::path::Path::new(path).parent().unwrap();
            let (e, main, report) = crate::ready_to_run("wide_int_inline.ck", &text, dir, false).map_err(|r| r.report).unwrap();
            assert_eq!(report, "");
            let counting: [(&'static str, *const u8); 10] = [
                ("ck_add", add as *const u8),
                ("ck_sub", sub as *const u8),
                ("ck_natsub", natsub as *const u8),
                ("ck_mul", mul as *const u8),
                ("ck_div", div as *const u8),
                ("ck_rem", rem as *const u8),
                ("ck_neg", neg as *const u8),
                ("ck_cmp", cmp as *const u8),
                ("ck_eq", eq as *const u8),
                ("ck_ne", ne as *const u8),
            ];
            let code = run_in(jit_module_with(&counting), &e.g, main, &[], 1, "");
            assert_eq!(code.ok(), Some(0));
            assert_eq!(ARITHMETIC.load(std::sync::atomic::Ordering::Relaxed), 0, "calls of the runtime's arithmetic");
        })
    }
}
