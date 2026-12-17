#!/usr/bin/env python3
"""Random queries for the solver package (#72), answered by it and by Z3.

    scripts/smt-generate.py OURS COUNT [SEED]

Writes COUNT random queries in the subset `ckc` writes, a tenth of each
kind: propositional (Boolean constants under `and`, `or`, `not`, `=>`, `ite`
and `=`); also with `let` and with uninterpreted functions and integer
comparisons as atoms (an atom under a `let` is one of its own); equalities
(`equality`: a declared sort, constants, functions of one and two
arguments and a predicate over it, atoms that are equalities between its
terms or the predicate, for the equality check, #751); datatypes
(`datatypes`: a list with a parameter and a pair, their constructors,
selectors and testers, atoms that are equalities and testers, for the
datatype steps, #799); difference constraints (`difference`: integer
constants, atoms `x - y <= c`, `x < c`, `x = y`, `x = c` and the like, for
arithmetic, #798); linear constraints (`linear`: sums of integer constants
times numerals, compared with numerals and with each other); and
difference constraints over applications (`exchange`: `(f x)` for `x` of
a declared sort compared only by equalities, beside integer constants, for
the equalities arithmetic takes from the e-graph); and sequence lengths
(`lengths`: sequences of integers, their units and concatenations,
nested, and atoms that compare their lengths with each other and with
numerals or equate a sequence with such a term, for the length steps,
#986); and division by numerals (`divisions`: integer constants, their
`div` and `mod` by nonzero numerals, negative ones too, compared with
each other and with numerals, for the division steps, #986); and division
by terms (`quotients`: integer constants, their `div` and `mod` by each
other and by sums, compared with each other, with the divisors and with
numerals, for the steps by a term, #986); and products of two terms
(`products`: integer constants, their products, compared with each
other, with the factors and with numerals, under facts that bound the
factors, for the product steps, #986); and `ite`
terms (`ites`: integer constants and `ite`s of them, nested, under
conditions that compare them, in sums and comparisons, for the `ite`
steps, #986). It answers each with
OURS (`smt/main.ck` built: `OURS < QUERY`) and with `z3 -in`, prints how
many got each pair of answers, and exits 1, printing those queries, if
OURS answered `unsat` where Z3 did not; if, for a propositional, an
equality, a difference or an exchange query, OURS answered anything but
`unsat` where Z3 answered `unsat` (an equality query applies no function
to a `Bool`, so the equality check decides it; a set of difference
constraints with a rational solution has an integer one, so arithmetic
decides it, given the equalities between applications the e-graph has,
and an exchange query needs no other); or if `OURS why` doesn't say
`valid: …` of a query OURS answers `unsat`. A datatype query Z3 answers
`unsat` and OURS doesn't is counted, not an error: the datatype steps
leave out that some tester holds and acyclicity (`x` is never
`(cons a x)`); nor is a linear query, which may have only a rational
solution, nor a lengths, a divisions, a quotients or an `ites` query, which
may too; nor a products query, as the product steps give only bounds of
a product (not its value where the factors' are known, nor its strict
sign). For each query OURS refutes it also asks `OURS why` how many
clauses the refutation learned (none when unit propagation alone refutes
it; at least one when the search needed a decision), and prints how many
needed one and the largest refutations.
"""

import random
import subprocess
import sys


def formula(rng, atoms, depth, lets):
    """A random Boolean formula over `atoms`, with `let`s if `lets`."""
    if depth == 0 or rng.random() < 0.25:
        a = rng.choice(atoms)
        return a if rng.random() < 0.6 else f"(not {a})"
    k = rng.random()
    sub = lambda: formula(rng, atoms, depth - 1, lets)
    if k < 0.25:
        return "(and " + " ".join(sub() for _ in range(rng.randint(2, 3))) + ")"
    if k < 0.5:
        return "(or " + " ".join(sub() for _ in range(rng.randint(2, 3))) + ")"
    if k < 0.6:
        return f"(not {sub()})"
    if k < 0.7:
        return f"(=> {sub()} {sub()})"
    if k < 0.8:
        return f"(ite {sub()} {sub()} {sub()})"
    if k < 0.9:
        return f"(= {sub()} {sub()})"
    if k < 0.95 or not lets:
        return rng.choice(["true", "false"])
    b = sub()
    return f"(let ((|b| {b})) {formula(rng, atoms + ['|b|'], depth - 1, lets)})"


def clause(rng, atoms):
    lits = [rng.choice(atoms) for _ in range(3)]
    return "(or " + " ".join(a if rng.random() < 0.5 else f"(not {a})" for a in lits) + ")"


def equality_query(rng):
    """Equalities between terms of a declared sort `U`, and a predicate."""
    lines = ["(set-logic ALL)", "(declare-sort U 0)"]
    names = [f"c{i}" for i in range(rng.randint(2, 5))]
    for n in names:
        lines.append(f"(declare-const {n} U)")
    lines += ["(declare-fun f (U) U)", "(declare-fun g (U U) U)", "(declare-fun q (U) Bool)"]

    def term(depth):
        if depth == 0 or rng.random() < 0.4:
            return rng.choice(names)
        if rng.random() < 0.6:
            return f"(f {term(depth - 1)})"
        return f"(g {term(depth - 1)} {term(depth - 1)})"

    atoms = []
    for _ in range(rng.randint(3, 8)):
        if rng.random() < 0.75:
            atoms.append(f"(= {term(2)} {term(2)})")
        else:
            atoms.append(f"(q {term(2)})")
    facts = [formula(rng, atoms, rng.randint(0, 2), False) for _ in range(rng.randint(1, 6))]
    for fct in facts:
        lines.append(f"(assert {fct})")
    lines.append(f"(assert (not {formula(rng, atoms, rng.randint(0, 2), False)}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def datatype_query(rng):
    """Equalities and testers over a list of a declared sort `U` and a pair."""
    lines = [
        "(set-logic ALL)",
        "(declare-sort U 0)",
        "(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))",
        "(declare-datatypes ((P 0)) (((mk (fst U) (snd U)))))",
    ]
    es = [f"e{i}" for i in range(rng.randint(2, 4))]
    ls = [f"l{i}" for i in range(rng.randint(1, 3))]
    ps = [f"p{i}" for i in range(rng.randint(1, 2))]
    lines += [f"(declare-const {n} U)" for n in es]
    lines += [f"(declare-const {n} (L U))" for n in ls]
    lines += [f"(declare-const {n} P)" for n in ps]

    def elem(depth):
        k = rng.random()
        if depth == 0 or k < 0.5:
            return rng.choice(es)
        if k < 0.75:
            return f"(hd {lst(depth - 1)})"
        return f"({rng.choice(['fst', 'snd'])} {pair(depth - 1)})"

    def lst(depth):
        k = rng.random()
        if depth == 0 or k < 0.4:
            return rng.choice(ls)
        if k < 0.55:
            return "(as nil (L U))"
        if k < 0.85:
            return f"(cons {elem(depth - 1)} {lst(depth - 1)})"
        return f"(tl {lst(depth - 1)})"

    def pair(depth):
        if depth == 0 or rng.random() < 0.5:
            return rng.choice(ps)
        return f"(mk {elem(depth - 1)} {elem(depth - 1)})"

    atoms = []
    for _ in range(rng.randint(3, 8)):
        k = rng.random()
        if k < 0.35:
            atoms.append(f"(= {lst(2)} {lst(2)})")
        elif k < 0.6:
            atoms.append(f"(= {elem(2)} {elem(2)})")
        elif k < 0.75:
            atoms.append(f"(= {pair(2)} {pair(2)})")
        else:
            atoms.append(f"({rng.choice(['is-nil', 'is-cons'])} {lst(2)})")
    facts = [formula(rng, atoms, rng.randint(0, 2), False) for _ in range(rng.randint(1, 6))]
    for fct in facts:
        lines.append(f"(assert {fct})")
    lines.append(f"(assert (not {formula(rng, atoms, rng.randint(0, 2), False)}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def query(rng, with_functions):
    lines = ["(set-logic ALL)"]
    cnf = rng.random() < 0.5
    # Larger for clauses, so the search needs many decisions.
    nb = rng.randint(5, 40) if cnf else rng.randint(2, 9)
    atoms = [f"p{i}" for i in range(nb)]
    for a in atoms:
        lines.append(f"(declare-const {a} Bool)")
    if with_functions:
        lines += [
            "(declare-const x Int)",
            "(declare-const y Int)",
            "(declare-fun f (Int) Int)",
            "(declare-fun g (Int Int) Int)",
            "(declare-fun q (Int) Bool)",
        ]
        ints = ["x", "y", "(f x)", "(f y)", "(g x y)", "(f (f x))", "(g y x)", "(ite p0 x y)"]
        for _ in range(rng.randint(2, 6)):
            k = rng.random()
            a, b = rng.choice(ints), rng.choice(ints)
            if k < 0.4:
                atoms.append(f"(q {a})")
            elif k < 0.7:
                atoms.append(f"(= {a} {b})")
            else:
                atoms.append(f"(< {a} {b})")
    facts = []
    if cnf:
        # Random 3-clauses near the threshold where half are satisfiable.
        for _ in range(int(len(atoms) * rng.uniform(3.8, 4.8))):
            facts.append(clause(rng, atoms))
    else:
        for _ in range(rng.randint(1, 6)):
            facts.append(formula(rng, atoms, rng.randint(1, 4), with_functions))
    for f in facts:
        lines.append(f"(assert {f})")
    goal = formula(rng, atoms, rng.randint(0, 3), with_functions)
    lines.append(f"(assert (not {goal}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def first_line(out):
    return out.decode(errors="replace").strip().split("\n")[0] if out.strip() else "(nothing)"


def difference_query(rng):
    """Difference constraints between integer constants, under `and`, `or`,
    `not`, `=>`."""
    names = [f"x{i}" for i in range(rng.randint(2, 5))]
    lines = ["(set-logic ALL)"] + [f"(declare-const {n} Int)" for n in names]
    atoms = []
    for _ in range(rng.randint(3, 8)):
        a, b = rng.sample(names, 2)
        c = rng.randint(-5, 5)
        lit = f"(- {-c})" if c < 0 else str(c)
        k = rng.random()
        if k < 0.3:
            atoms.append(f"({rng.choice(['<=', '<', '>=', '>'])} (- {a} {b}) {lit})")
        elif k < 0.5:
            atoms.append(f"({rng.choice(['<=', '<', '>=', '>'])} {a} {b})")
        elif k < 0.7:
            atoms.append(f"({rng.choice(['<=', '<', '>=', '>'])} {a} {lit})")
        elif k < 0.85:
            atoms.append(f"(= {a} {b})")
        else:
            atoms.append(f"(= {a} {lit})")
    facts = [formula(rng, atoms, rng.randint(0, 2), False) for _ in range(rng.randint(1, 6))]
    for fct in facts:
        lines.append(f"(assert {fct})")
    lines.append(f"(assert (not {formula(rng, atoms, rng.randint(0, 2), False)}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"



def linear_query(rng):
    """Linear constraints: sums of integer constants times numerals."""
    names = [f"x{i}" for i in range(rng.randint(2, 4))]
    lines = ["(set-logic ALL)"] + [f"(declare-const {n} Int)" for n in names]

    def num(c):
        return f"(- {-c})" if c < 0 else str(c)

    def side():
        parts = []
        for n in rng.sample(names, rng.randint(1, len(names))):
            k = rng.randint(-4, 4) or 1
            parts.append(n if k == 1 else f"(* {num(k)} {n})")
        if rng.random() < 0.3:
            parts.append(num(rng.randint(-6, 6)))
        t = parts[0]
        for p in parts[1:]:
            t = f"(+ {t} {p})"
        return t

    atoms = []
    for _ in range(rng.randint(2, 6)):
        rhs = num(rng.randint(-10, 10)) if rng.random() < 0.6 else side()
        atoms.append(f"({rng.choice(['<=', '<', '>=', '>', '='])} {side()} {rhs})")
    facts = [formula(rng, atoms, rng.randint(0, 2), False) for _ in range(rng.randint(1, 5))]
    for fct in facts:
        lines.append(f"(assert {fct})")
    lines.append(f"(assert (not {formula(rng, atoms, rng.randint(0, 2), False)}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def exchange_query(rng):
    """Difference constraints over integer constants `y` and applications
    `(f x)` of a function, the `x` of a declared sort and compared only by
    equalities: arithmetic needs from the e-graph an equality between two
    applications (`x0 = x1` makes `(f x0)` and `(f x1)` one class), and
    nothing it implies is needed back."""
    lines = ["(set-logic ALL)", "(declare-sort U 0)", "(declare-fun f (U) Int)"]
    xs = [f"x{i}" for i in range(rng.randint(2, 4))]
    ys = [f"y{i}" for i in range(rng.randint(1, 3))]
    lines += [f"(declare-const {n} U)" for n in xs]
    lines += [f"(declare-const {n} Int)" for n in ys]
    terms = ys + [f"(f {x})" for x in xs]
    atoms = []
    for _ in range(rng.randint(3, 8)):
        k = rng.random()
        if k < 0.3:
            a, b = rng.sample(xs, 2)
            atoms.append(f"(= {a} {b})")
        else:
            a, b = rng.sample(terms, 2)
            c = rng.randint(-3, 3)
            lit = f"(- {-c})" if c < 0 else str(c)
            if k < 0.6:
                atoms.append(f"({rng.choice(['<=', '<', '>=', '>'])} (- {a} {b}) {lit})")
            elif k < 0.85:
                atoms.append(f"({rng.choice(['<=', '<', '>=', '>'])} {a} {b})")
            else:
                atoms.append(f"(= {a} {b})")
    facts = [formula(rng, atoms, rng.randint(0, 2), False) for _ in range(rng.randint(1, 6))]
    for fct in facts:
        lines.append(f"(assert {fct})")
    lines.append(f"(assert (not {formula(rng, atoms, rng.randint(0, 2), False)}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def lengths_query(rng):
    """Lengths of sequences of integers: `(seq.len t)` for `t` a sequence
    constant, a unit, or a concatenation of two or three of those, nested
    up to two deep, compared with each other and with numerals; and
    equalities between a sequence constant and such a term."""
    ss = [f"s{i}" for i in range(rng.randint(1, 3))]
    lines = ["(set-logic ALL)"] + [f"(declare-const {n} (Seq Int))" for n in ss] + ["(declare-const x Int)"]

    def seq(depth=2):
        k = rng.random()
        if depth == 0 or k < 0.4:
            return rng.choice(ss) if rng.random() < 0.7 else f"(seq.unit {rng.choice(['x', '0', '1'])})"
        return "(seq.++ " + " ".join(seq(depth - 1) for _ in range(rng.randint(2, 3))) + ")"

    def length():
        return f"(seq.len {seq()})"

    def side():
        t = length()
        return f"(+ {t} {length()})" if rng.random() < 0.3 else t

    atoms = []
    for _ in range(rng.randint(2, 6)):
        if rng.random() < 0.2:
            atoms.append(f"(= {rng.choice(ss)} {seq()})")
            continue
        rhs = str(rng.randint(0, 4)) if rng.random() < 0.5 else side()
        atoms.append(f"({rng.choice(['<=', '<', '>=', '>', '='])} {side()} {rhs})")
    facts = [formula(rng, atoms, rng.randint(0, 2), False) for _ in range(rng.randint(1, 4))]
    for fct in facts:
        lines.append(f"(assert {fct})")
    lines.append(f"(assert (not {formula(rng, atoms, rng.randint(0, 2), False)}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def divisions_query(rng):
    """Division by numerals: `(div x k)` and `(mod x k)` for integer
    constants `x` and nonzero numerals `k`, negative ones written
    `(- n)`, in sums compared with each other and with numerals."""
    xs = [f"x{i}" for i in range(rng.randint(1, 3))]
    lines = ["(set-logic ALL)"] + [f"(declare-const {n} Int)" for n in xs]

    def num(c):
        return f"(- {-c})" if c < 0 else str(c)

    def term():
        k = rng.random()
        if k < 0.25:
            return rng.choice(xs)
        d = num(rng.choice([2, 3, 5, 7, -2, -3]))
        return f"({'div' if k < 0.6 else 'mod'} {rng.choice(xs)} {d})"

    def side():
        t = term()
        if rng.random() < 0.3:
            c = rng.choice([2, 3, -2])
            t = f"(* {num(c)} {t})"
        return f"(+ {t} {term()})" if rng.random() < 0.3 else t

    atoms = []
    for _ in range(rng.randint(2, 6)):
        rhs = num(rng.randint(-6, 8)) if rng.random() < 0.6 else side()
        atoms.append(f"({rng.choice(['<=', '<', '>=', '>', '='])} {side()} {rhs})")
    facts = [formula(rng, atoms, rng.randint(0, 2), False) for _ in range(rng.randint(1, 4))]
    for fct in facts:
        lines.append(f"(assert {fct})")
    lines.append(f"(assert (not {formula(rng, atoms, rng.randint(0, 2), False)}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def quotients_query(rng):
    """Division by terms: `(div x y)` and `(mod x y)` for integer
    constants `x` and divisors that are constants or sums of them (never
    numerals), in sums compared with each other, with the divisors and
    with numerals."""
    xs = [f"x{i}" for i in range(rng.randint(2, 4))]
    lines = ["(set-logic ALL)"] + [f"(declare-const {n} Int)" for n in xs]

    def num(c):
        return f"(- {-c})" if c < 0 else str(c)

    def divisor():
        return rng.choice(xs) if rng.random() < 0.7 else f"(+ {rng.choice(xs)} {rng.choice(xs)})"

    def term():
        k = rng.random()
        if k < 0.25:
            return rng.choice(xs)
        return f"({'div' if k < 0.5 else 'mod'} {rng.choice(xs)} {divisor()})"

    def side():
        t = term()
        return f"(+ {t} {term()})" if rng.random() < 0.3 else t

    atoms = []
    for _ in range(rng.randint(2, 6)):
        r = rng.random()
        rhs = num(rng.randint(-4, 6)) if r < 0.4 else divisor() if r < 0.7 else f"(- {divisor()})" if r < 0.8 else side()
        atoms.append(f"({rng.choice(['<=', '<', '>=', '>', '='])} {side()} {rhs})")
    for _ in range(rng.randint(0, 2)):
        atoms.append(f"({rng.choice(['<', '>', '='])} {divisor()} 0)")
    facts = [formula(rng, atoms, rng.randint(0, 2), False) for _ in range(rng.randint(1, 4))]
    for fct in facts:
        lines.append(f"(assert {fct})")
    lines.append(f"(assert (not {formula(rng, atoms, rng.randint(0, 2), False)}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def products_query(rng):
    """Products of two terms: `(* x y)` for integer constants `x` and `y`,
    in sums compared with each other, with the constants and with
    numerals, beside facts that compare the constants with 0 and 1."""
    xs = [f"x{i}" for i in range(rng.randint(2, 3))]
    lines = ["(set-logic ALL)"] + [f"(declare-const {n} Int)" for n in xs]

    def num(c):
        return f"(- {-c})" if c < 0 else str(c)

    def term():
        if rng.random() < 0.3:
            return rng.choice(xs)
        return f"(* {rng.choice(xs)} {rng.choice(xs)})"

    def side():
        t = term()
        return f"(+ {t} {term()})" if rng.random() < 0.3 else t

    atoms = []
    for _ in range(rng.randint(2, 5)):
        r = rng.random()
        rhs = num(rng.randint(-4, 6)) if r < 0.5 else rng.choice(xs) if r < 0.8 else side()
        atoms.append(f"({rng.choice(['<=', '<', '>=', '>', '='])} {side()} {rhs})")
    for _ in range(rng.randint(1, 3)):
        atoms.append(f"({rng.choice(['<', '<=', '>', '>=', '='])} {rng.choice(xs)} {rng.choice(['0', '1', '(- 1)'])})")
    facts = [formula(rng, atoms, rng.randint(0, 1), False) for _ in range(rng.randint(1, 4))]
    for fct in facts:
        lines.append(f"(assert {fct})")
    lines.append(f"(assert (not {formula(rng, atoms, rng.randint(0, 2), False)}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def ites_query(rng):
    """`ite` terms: integer constants and `ite`s of them (nested up to
    twice), each under a condition that compares constants, in sums and
    comparisons with each other and with numerals."""
    xs = [f"x{i}" for i in range(rng.randint(1, 3))]
    lines = ["(set-logic ALL)"] + [f"(declare-const {n} Int)" for n in xs]

    def num(c):
        return f"(- {-c})" if c < 0 else str(c)

    def cond():
        return f"({rng.choice(['<=', '<', '>=', '>', '='])} {rng.choice(xs)} {rng.choice(xs + [num(rng.randint(-3, 5))])})"

    def term(depth):
        k = rng.random()
        if depth == 0 or k < 0.35:
            return rng.choice(xs) if rng.random() < 0.7 else num(rng.randint(-3, 5))
        return f"(ite {cond()} {term(depth - 1)} {term(depth - 1)})"

    def side():
        t = term(2)
        return f"(+ {t} {term(1)})" if rng.random() < 0.3 else t

    atoms = []
    for _ in range(rng.randint(2, 6)):
        rhs = num(rng.randint(-4, 8)) if rng.random() < 0.6 else side()
        atoms.append(f"({rng.choice(['<=', '<', '>=', '>', '='])} {side()} {rhs})")
    facts = [formula(rng, atoms, rng.randint(0, 2), False) for _ in range(rng.randint(1, 4))]
    for fct in facts:
        lines.append(f"(assert {fct})")
    lines.append(f"(assert (not {formula(rng, atoms, rng.randint(0, 2), False)}))")
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def main():
    if len(sys.argv) not in (3, 4):
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    ours, count = sys.argv[1], int(sys.argv[2])
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) == 4 else 0)
    pairs = {}
    bad = []
    kinds = ["propositional", "functions", "equality", "datatypes", "difference", "linear", "exchange", "lengths",
             "divisions", "quotients", "products", "ites"]
    makers = {"equality": equality_query, "datatypes": datatype_query, "difference": difference_query,
              "linear": linear_query, "exchange": exchange_query, "lengths": lengths_query,
              "divisions": divisions_query, "quotients": quotients_query, "products": products_query,
              "ites": ites_query}
    learned = {k: [] for k in kinds}
    for i in range(count):
        kind = kinds[i % len(kinds)]
        if kind in makers:
            q = makers[kind](rng)
        else:
            q = query(rng, kind == "functions")
        a = first_line(subprocess.run([ours], input=q.encode(), capture_output=True).stdout)
        z = first_line(subprocess.run(["z3", "-in"], input=q.encode(), capture_output=True).stdout)
        pairs[(kind, a, z)] = pairs.get((kind, a, z), 0) + 1
        if a == "unsat":
            why = first_line(subprocess.run([ours, "why"], input=q.encode(), capture_output=True).stdout)
            # `valid: N steps, M learned, R rounds`; anything else disagrees with `unsat`.
            words = why.split()
            if len(words) == 7 and words[0] == "valid:" and words[1].isdigit() and words[3].isdigit() and words[5].isdigit() and words[6] in ("round", "rounds"):
                learned[kind].append((int(words[3]), int(words[1])))
            else:
                bad.append(q + f"; `{ours} why` says: {why}\n")
        if (a == "unsat") != (z == "unsat") and (a == "unsat" or kind in ("propositional", "equality", "difference", "exchange")):
            bad.append(q)
    print("| Queries | Ours | Z3's | Count |\n|---|---|---|---|")
    for (kind, a, z), n in sorted(pairs.items()):
        print(f"| {kind} | `{a}` | `{z}` | {n} |")
    print("\n| Queries | Ours `unsat` | needing a learned clause | most learned | most steps |\n|---|---|---|---|---|")
    for kind, xs in learned.items():
        needing = sum(1 for m, _ in xs if m > 0)
        most = max((m for m, _ in xs), default=0)
        steps = max((n for _, n in xs), default=0)
        print(f"| {kind} | {len(xs)} | {needing} | {most} | {steps} |")
    print(f"\nOurs `unsat` where Z3 is not, or propositional, equality, difference or exchange and not `unsat` where Z3 is: {len(bad)}")
    for q in bad:
        print(q)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
