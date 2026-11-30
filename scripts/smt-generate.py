#!/usr/bin/env python3
"""Random queries for the solver package (#72), answered by it and by Z3.

    scripts/smt-generate.py OURS COUNT [SEED]

Writes COUNT random queries in the subset `ckc` writes, a quarter of each
kind: propositional (Boolean constants under `and`, `or`, `not`, `=>`, `ite`
and `=`); also with `let` and with uninterpreted functions and integer
comparisons as atoms (an atom under a `let` is one of its own); equalities
(`equality`: a declared sort, constants, functions of one and two
arguments and a predicate over it, atoms that are equalities between its
terms or the predicate, for the equality check, #751); and datatypes
(`datatypes`: a list with a parameter and a pair, their constructors,
selectors and testers, atoms that are equalities and testers, for the
datatype steps, #799). It answers each with OURS (`smt/main.ck`
built: `OURS < QUERY`) and with `z3 -in`, prints how many got each pair of
answers, and exits 1, printing those queries, if OURS answered `unsat`
where Z3 did not; if, for a propositional or an equality query, OURS
answered anything but `unsat` where Z3 answered `unsat` (an equality query
applies no function to a `Bool`, so the equality check decides it); or if
`OURS why` doesn't say `valid: …` of a query OURS answers `unsat`. A
datatype query Z3 answers `unsat` and OURS doesn't is counted, not an
error: the datatype steps leave out that some tester holds and acyclicity
(`x` is never `(cons a x)`). For each query OURS refutes it also asks
`OURS why` how many clauses the refutation learned (none when unit
propagation alone refutes it; at least one when the search needed a
decision), and prints how many needed one and the largest refutations.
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


def main():
    if len(sys.argv) not in (3, 4):
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    ours, count = sys.argv[1], int(sys.argv[2])
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) == 4 else 0)
    pairs = {}
    bad = []
    learned = {"propositional": [], "functions": [], "equality": [], "datatypes": []}
    for i in range(count):
        kind = ["propositional", "functions", "equality", "datatypes"][i % 4]
        if kind == "equality":
            q = equality_query(rng)
        elif kind == "datatypes":
            q = datatype_query(rng)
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
        if (a == "unsat") != (z == "unsat") and (a == "unsat" or kind in ("propositional", "equality")):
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
    print(f"\nOurs `unsat` where Z3 is not, or propositional or equality and not `unsat` where Z3 is: {len(bad)}")
    for q in bad:
        print(q)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
