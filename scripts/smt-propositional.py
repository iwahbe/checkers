#!/usr/bin/env python3
"""Which corpus queries are refuted by their Boolean structure alone.

    scripts/smt-propositional.py OURS CORPUS ROWS

OURS is `smt/main.ck` built, CORPUS a corpus directory (`MODULE/HASH.smt2`
and `.z3`), ROWS the rows `main compare --save` wrote for it. For each
query the corpus records as `unsat`, this writes the clauses our search
looks at (`OURS clauses`, in DIMACS form) and asks `z3 -dimacs` whether they
can all be satisfied. It prints how many are `unsat` that way, how many of
those our row answers `Valid`, and each one it doesn't, with its row. The
search is complete on its clauses when that list is empty. Exits 1 if it
isn't.
"""

import os
import subprocess
import sys


def main():
    if len(sys.argv) != 4:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    ours, corpus, rows_file = sys.argv[1:]
    rows = {}
    with open(rows_file) as f:
        for line in f:
            key, row = line.rstrip("\n").split("\t")
            rows[key] = row
    unsat = 0
    boolean = 0
    valid = 0
    missing = []
    unmade = []
    for module in sorted(os.listdir(corpus)):
        d = os.path.join(corpus, module)
        if not os.path.isdir(d):
            continue
        for name in sorted(os.listdir(d)):
            if not name.endswith(".smt2"):
                continue
            key = f"{module}/{name[:-5]}"
            with open(os.path.join(d, name[:-5] + ".z3")) as f:
                answer = [l for l in f.read().split("\n") if l and not l.startswith(";;")]
            if not answer or answer[0] != "unsat":
                continue
            unsat += 1
            with open(os.path.join(d, name), "rb") as f:
                src = f.read()
            made = subprocess.run([ours, "clauses"], input=src, capture_output=True)
            if made.returncode != 0:
                unmade.append((key, made.stdout.decode() + made.stderr.decode()))
                continue
            z3 = subprocess.run(["z3", "-dimacs", "-in"], input=made.stdout, capture_output=True)
            if z3.stdout.decode().strip().split("\n")[0] != "s UNSATISFIABLE":
                continue
            boolean += 1
            if rows.get(key, "").startswith("valid/"):
                valid += 1
            else:
                missing.append((key, rows.get(key, "(no row)")))
    print(f"Queries the corpus records as `unsat`: {unsat}")
    print(f"Their clauses can't all be satisfied (`z3 -dimacs`): {boolean}")
    print(f"Of those, `Valid` in {rows_file}: {valid}")
    print(f"Clauses not made (`main clauses` failed): {len(unmade)}")
    for key, why in unmade:
        print(f"- {key}: {why.strip()}")
    print(f"Refuted by their clauses but not `Valid`: {len(missing)}")
    for key, row in missing:
        print(f"- {key}: {row}")
    sys.exit(1 if missing or unmade else 0)


if __name__ == "__main__":
    main()
