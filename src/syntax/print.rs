//! S-expression dump of the surface AST (`checkers parse`). Stable output for golden tests.

use super::ast::*;

pub fn module(m: &Module) -> String {
    let mut out = String::new();
    match &m.name {
        Some(q) => out += &format!("(module {})\n", q.dotted()),
        None => out += "(module ?)\n",
    }
    for i in &m.imports {
        let kw = match i.reexport {
            Some((Reexport::Export, _)) => "export-import",
            Some((Reexport::Internal, _)) => "internal-import",
            None => "import",
        };
        out += &format!("({kw} {}", i.path.dotted());
        if let Some(items) = &i.items {
            let shown = |i: &ImportItem| match &i.alias {
                Some(a) => format!("({} as {})", i.name.name, a.name),
                None => i.name.name.clone(),
            };
            out += &format!(" ({})", items.iter().map(shown).collect::<Vec<_>>().join(" "));
        }
        if let Some(a) = &i.alias {
            out += &format!(" as {}", a.name);
        }
        out += ")\n";
    }
    for d in &m.decls {
        out += &decl(d);
        out += "\n";
    }
    out
}

fn names(v: &[Ident]) -> String {
    v.iter().map(|i| i.name.as_str()).collect::<Vec<_>>().join(" ")
}

fn ind(n: usize) -> String {
    "  ".repeat(n)
}

fn decl(d: &Decl) -> String {
    let ex = match (d.export, d.internal) {
        (Export::No, _) => "",
        (Export::Yes, false) => "export ",
        (Export::Abstract, false) => "export-abstract ",
        (Export::Transparent, false) => "export-transparent ",
        (Export::Yes, true) => "internal ",
        (Export::Abstract, true) => "internal-abstract ",
        (Export::Transparent, true) => "internal-transparent ",
    };
    match &d.kind {
        DeclKind::Fn { partial, test, name, params, result, constraints, decreasing, body } => {
            let mut s = format!(
                "({ex}{} {} ({})",
                if *test {
                    "test"
                } else if *partial {
                    "partial fn"
                } else {
                    "fn"
                },
                name.name,
                names(params)
            );
            if let Some(r) = result {
                s += &format!(" -> {}", r.name);
            }
            s += &cons(constraints, 1);
            if let Some(e) = decreasing {
                s += &format!("\n{}(decreasing {})", ind(1), expr(e, 1));
            }
            s += &format!("\n{}{})", ind(1), block(body, 1));
            s
        }
        DeclKind::Enum { name, params, constraints, ctors, resource } => {
            let mut s = format!("({ex}enum {} ({})", name.name, pnames(params));
            s += &cons(constraints, 1);
            for c in ctors {
                s += &format!("\n{}(ctor {} ({})", ind(1), c.name.name, names(&c.params));
                s += &cons(&c.constraints, 2);
                s += ")";
            }
            if resource.is_some() {
                s += &format!("\n{}(resource)", ind(1));
            }
            s + ")"
        }
        DeclKind::Record { name, params, constraints, fields } => {
            let mut s = format!("({ex}record {} ({})", name.name, pnames(params));
            s += &cons(constraints, 1);
            for f in fields {
                s += &format!("\n{}(field {}{} {}", ind(1), f.name.name, mult(f.mult), expr(&f.ty, 2));
                for p in &f.preds {
                    s += &format!(" {}", expr(p, 2));
                }
                s += ")";
            }
            s + ")"
        }
        DeclKind::Alias { name, params, constraints } => {
            format!("({ex}type {} ({}){})", name.name, names(params), cons(constraints, 1))
        }
        DeclKind::Lemma { name, params, constraints, decreasing, lets, ensures, proof } => {
            let mut s = format!("({ex}lemma {} ({})", name.name, names(params));
            s += &cons(constraints, 1);
            for (p, e) in lets {
                s += &format!("\n{}(let {} {})", ind(1), pat(p), expr(e, 1));
            }
            s += &format!("\n{}(ensures {})", ind(1), expr(ensures, 1));
            if let Some(e) = decreasing {
                s += &format!("\n{}(decreasing {})", ind(1), expr(e, 1));
            }
            if let Some(b) = proof {
                s += &format!("\n{}(proof {})", ind(1), block(b, 2));
            }
            s + ")"
        }
        DeclKind::Const { name, value } => format!("({ex}const {} {})", name.name, expr(value, 1)),
        DeclKind::Class { name, params, kinds, context, members } => {
            let mut s = format!("({ex}class {} {}", name.name, names(params));
            let clauses: Vec<String> = kinds.iter().map(|c| constraint(c, 1)).chain(context.iter().map(|e| expr(e, 1))).collect();
            if !clauses.is_empty() {
                s += &format!(" (: {})", clauses.join(" "));
            }
            for m in members {
                match m {
                    ClassMember::Type { name, default, constraints, .. } => {
                        s += &format!("\n{}(type {}", ind(1), name.name);
                        if let Some(t) = default {
                            s += &format!(" {}", expr(t, 2));
                        }
                        s += &cons(constraints, 2);
                        s += ")";
                    }
                    ClassMember::Fn { name, params, result, constraints, default, .. } => {
                        let t = if default.as_ref().is_some_and(|d| d.transparent) { "transparent " } else { "" };
                        s += &format!("\n{}({t}fn {} ({})", ind(1), name.name, names(params));
                        if let Some(r) = result {
                            s += &format!(" -> {}", r.name);
                        }
                        s += &cons(constraints, 2);
                        if let Some(d) = default {
                            if let Some(e) = &d.decreasing {
                                s += &format!("\n{}(decreasing {})", ind(2), expr(e, 2));
                            }
                            s += &format!("\n{}{}", ind(2), block(&d.body, 2));
                        }
                        s += ")";
                    }
                    ClassMember::Lemma { name, params, constraints, lets, ensures, .. } => {
                        s += &format!("\n{}(lemma {} ({})", ind(1), name.name, names(params));
                        s += &cons(constraints, 2);
                        for (p, e) in lets {
                            s += &format!("\n{}(let {} {})", ind(2), pat(p), expr(e, 2));
                        }
                        s += &format!("\n{}(ensures {}))", ind(2), expr(ensures, 2));
                    }
                }
            }
            s + ")"
        }
        DeclKind::Instance { class, tys, context, members } => {
            let mut s = format!("(instance {}", expr(class, 1));
            for ty in tys {
                s += &format!(" {}", expr(ty, 1));
            }
            if !context.is_empty() {
                s += &format!(" (: {})", list(context, 1));
            }
            for m in members {
                match m {
                    InstMember::Type { name, ty, .. } => {
                        s += &format!("\n{}(type {} {})", ind(1), name.name, expr(ty, 2));
                    }
                    InstMember::Fn { transparent, name, params, sig, decreasing, body, .. } => {
                        let t = if *transparent { "transparent " } else { "" };
                        s += &format!("\n{}({t}fn {} ({})", ind(1), name.name, names(params));
                        if let Some((result, constraints)) = sig {
                            if let Some(r) = result {
                                s += &format!(" -> {}", r.name);
                            }
                            s += &cons(constraints, 2);
                        }
                        if let Some(e) = decreasing {
                            s += &format!("\n{}(decreasing {})", ind(2), expr(e, 2));
                        }
                        s += &format!("\n{}{})", ind(2), block(body, 2));
                    }
                    InstMember::Lemma { name, params, decreasing, proof, .. } => {
                        s += &format!("\n{}(lemma {} ({})", ind(1), name.name, names(params));
                        if let Some(e) = decreasing {
                            s += &format!("\n{}(decreasing {})", ind(2), expr(e, 2));
                        }
                        if let Some(b) = proof {
                            s += &format!("\n{}(proof {})", ind(2), block(b, 3));
                        }
                        s += ")";
                    }
                }
            }
            s + ")"
        }
    }
}

fn pnames(ps: &[Param]) -> String {
    ps.iter()
        .map(|p| format!("{}{}", mark(p.polarity), p.name.name))
        .collect::<Vec<_>>()
        .join(" ")
}

fn mark(p: Option<Polarity>) -> &'static str {
    match p {
        Some(Polarity::Pos) => "+",
        Some(Polarity::Neg) => "-",
        None => "",
    }
}

fn mult(m: Mult) -> &'static str {
    match m {
        Mult::Many => "",
        Mult::Ghost => " ghost",
        Mult::Own => " own",
    }
}

fn cons(cs: &[Constraint], depth: usize) -> String {
    if cs.is_empty() {
        return String::new();
    }
    let items: Vec<String> = cs.iter().map(|c| constraint(c, depth)).collect();
    format!("\n{}(: {})", ind(depth), items.join(" "))
}

fn constraint(c: &Constraint, depth: usize) -> String {
    match c {
        Constraint::Typed { name, mult: m, ty, .. } => {
            format!("({}~{} {})", name.name, mult(*m).trim(), expr(ty, depth)).replace("~ ", "~")
        }
        Constraint::Pred(e) => expr(e, depth),
        Constraint::Named(n, e) => format!("({}: {})", n.name, expr(e, depth)),
    }
}

fn block(b: &Block, depth: usize) -> String {
    block_as("block", b, depth)
}

/// A block's statements as `(head …)`; a plain block of one expression is
/// that expression.
fn block_as(head: &str, b: &Block, depth: usize) -> String {
    let mut parts = Vec::new();
    for s in &b.stmts {
        parts.push(match s {
            Stmt::Let(p, e) => format!("(let {} {})", pat(p), expr(e, depth + 1)),
            Stmt::Have(e) => format!("(have {})", expr(e, depth + 1)),
            Stmt::HaveType(x, t) => format!("(have-type {} {})", x.name, expr(t, depth + 1)),
            Stmt::GhostLet(x, e) => format!("(ghost-let {} {})", x.name, expr(e, depth + 1)),
            Stmt::Expr(e) => expr(e, depth + 1),
            Stmt::Bind(p, e) => format!("(<- {} {})", pat(p), expr(e, depth + 1)),
            Stmt::Then(e) => format!("(then {})", expr(e, depth + 1)),
        });
    }
    parts.push(expr(&b.result, depth + 1));
    if parts.len() == 1 && head == "block" {
        return parts.pop().unwrap();
    }
    format!("({head}\n{}{})", ind(depth + 1), parts.join(&format!("\n{}", ind(depth + 1))))
}

fn lit(l: &Lit) -> String {
    match l {
        Lit::Int(s) => s.clone(),
        Lit::Byte(b) => format!("'{}'", escape_byte(*b)),
        Lit::Char(c) => format!("c'{}'", c.escape_default()),
        Lit::Str(s) => format!("{s:?}"),
        Lit::Bytes(b) => format!("b\"{}\"", b.iter().map(|b| escape_byte(*b)).collect::<String>()),
    }
}

fn escape_byte(b: u8) -> String {
    match b {
        b'\n' => "\\n".into(),
        b'\r' => "\\r".into(),
        b'\t' => "\\t".into(),
        b'\\' => "\\\\".into(),
        b'\'' => "\\'".into(),
        b'"' => "\\\"".into(),
        0x20..=0x7e => (b as char).to_string(),
        _ => format!("\\x{b:02x}"),
    }
}

pub fn expr(e: &Expr, depth: usize) -> String {
    match &e.kind {
            ExprKind::When(w) => format!(
                "(when ({}) using {}\n{}{})",
                w.binds.iter().map(|(n, c)| format!("({} {})", n.name, expr(c, depth + 2))).collect::<Vec<_>>().join(" "),
                w.sched.name,
                ind(depth + 2),
                block(&w.body, depth + 2)
            ),
        ExprKind::Var(n) | ExprKind::Con(n) => n.clone(),
        ExprKind::Forall(vs, cs) => {
            let vars: Vec<&str> = vs.iter().map(|v| v.name.as_str()).collect();
            format!("(forall ({}){})", vars.join(" "), cons(cs, depth + 1))
        }
        ExprKind::Lit(l) => lit(l),
        ExprKind::Unit => "()".into(),
        ExprKind::Tuple(v) => format!("(tuple {})", list(v, depth)),
        ExprKind::List(v) => format!("[{}]", list(v, depth)),
        ExprKind::App(f, a) => {
            // flatten curried application
            let mut args = vec![a.as_ref()];
            let mut head = f.as_ref();
            while let ExprKind::App(f2, a2) = &head.kind {
                args.push(a2);
                head = f2;
            }
            args.reverse();
            let args: Vec<String> = args.iter().map(|a| expr(a, depth)).collect();
            format!("({} {})", expr(head, depth), args.join(" "))
        }
        ExprKind::Binary(op, l, r) => format!("({} {} {})", op.as_str(), expr(l, depth), expr(r, depth)),
        ExprKind::Arrow(m, a, b) => format!("(-> {}{} {})", mark(*m), expr(a, depth), expr(b, depth)),
        ExprKind::Refine(r) => {
            let name = |n: &Option<Ident>| n.as_ref().map_or("_".to_string(), |i| i.name.clone());
            let mut s = format!("(refine {}~{}", name(&r.param), expr(&r.dom, depth));
            if let Some((n, t)) = &r.arrow {
                s += &format!(" -> {}~{}", name(n), expr(t, depth));
            }
            for p in &r.preds {
                s += &format!(" {}", expr(p, depth));
            }
            s + ")"
        }
        ExprKind::Neg(x) => format!("(neg {})", expr(x, depth)),
        ExprKind::Own(x) => format!("(own {})", expr(x, depth)),
        ExprKind::OpRef(op) => format!("({})", op.as_str()),
        ExprKind::SectionL(op, x) => format!("(section {} {} _)", op.as_str(), expr(x, depth)),
        ExprKind::SectionR(op, x) => format!("(section {} _ {})", op.as_str(), expr(x, depth)),
        ExprKind::Field(x, n) => format!("{}.{}", expr(x, depth), n.name),
        ExprKind::Index(x, i) => format!("(index {} {})", expr(x, depth), expr(i, depth)),
        ExprKind::If(c, t, f) => format!(
            "(if {}\n{}{}\n{}{})",
            expr(c, depth),
            ind(depth + 1),
            expr(t, depth + 1),
            ind(depth + 1),
            expr(f, depth + 1)
        ),
        ExprKind::Match(s, arms) => {
            let mut out = format!("(match {}", expr(s, depth));
            for a in arms {
                out += &format!("\n{}({}", ind(depth + 1), pat(&a.pat));
                if let Some(g) = &a.guard {
                    out += &format!(" if {}", expr(g, depth + 2));
                }
                out += &format!(" -> {})", expr(&a.body, depth + 2));
            }
            out + ")"
        }
        ExprKind::Lambda(ps, b) => format!(
            "(\\ ({}) {})",
            ps.iter().map(pat).collect::<Vec<_>>().join(" "),
            expr(b, depth)
        ),
        ExprKind::Block(b) => block(b, depth),
        ExprKind::Do(b) => block_as("do", b, depth),
        ExprKind::Auto => "auto".into(),
        ExprKind::Admit => "admit".into(),
        ExprKind::Error => "<error>".into(),
        ExprKind::Template(t, ps) => {
            let mut out = format!("(template {}", expr(t, depth));
            for p in ps {
                out += &match p {
                    TemplatePiece::Text(s, _) => format!(" {s:?}"),
                    TemplatePiece::Hole { value, options, .. } => {
                        let v = value.as_ref().map_or("_".to_string(), |v| expr(v, depth));
                        if options.is_empty() {
                            format!(" (hole {v})")
                        } else {
                            format!(" (hole {v} | {})", list(options, depth))
                        }
                    }
                };
            }
            out + ")"
        }
        ExprKind::Par(v) => format!("(par {})", list(v, depth)),
    }
}

fn list(v: &[Expr], depth: usize) -> String {
    v.iter().map(|e| expr(e, depth)).collect::<Vec<_>>().join(" ")
}

pub fn pat(p: &Pattern) -> String {
    match &p.kind {
        PatKind::Wild => "_".into(),
        PatKind::Var(n) => n.clone(),
        PatKind::Lit(l) => lit(l),
        PatKind::Neg(s) => format!("-{s}"),
        PatKind::Unit => "()".into(),
        PatKind::Con(n, args) if args.is_empty() => n.name.clone(),
        PatKind::Con(n, args) => {
            format!("({} {})", n.name, args.iter().map(pat).collect::<Vec<_>>().join(" "))
        }
        PatKind::Tuple(v) => format!("(tuple {})", v.iter().map(pat).collect::<Vec<_>>().join(" ")),
        PatKind::List(v) => format!("[{}]", v.iter().map(pat).collect::<Vec<_>>().join(" ")),
        PatKind::Cons(h, t) => format!("(:: {} {})", pat(h), pat(t)),
        PatKind::Or(v) => format!("(| {})", v.iter().map(pat).collect::<Vec<_>>().join(" ")),
        PatKind::Record(c, fs) => format!(
            "({} {{{}}})",
            c.name,
            fs.iter().map(|(f, p)| format!("{}={}", f.name, pat(p))).collect::<Vec<_>>().join(" ")
        ),
    }
}
