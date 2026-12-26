# Prototype: `forall` in a postcondition (#1107)

Not to be merged. The programs the report on #1107 names, and what measured them.

- `CHECKERS_FORALL_POST`: how a caller is given it. `result` (the default): quantified, its triggers the result's reads; `all`: every smallest term's; `reads`: instantiated by `ckc` (doesn't finish on `loop.ck`); `name`: only at the goal's own fresh values.
- `CHECKERS_FORALL_NTH=1`: triggers on `seq.nth`, not `seq.nth_i`.
- `CHECKERS_FORALL_NO_PARTS=1`: without what a read of `a ++ b` or a slice is, inside the quantified fact.
- `CHECKERS_SET_FORALL=1`: without the exact translation of `array.set`. Its signature then needs `forall k : k~Nat, k < len xs, k != i, r[k] == xs[k]`.
- `OUT=DIR python3 prototype/1107/rewrite_std.py`: copies of std with lemmas made postconditions, for `CHECKERS_STD`.
- `cost.py BEFORE AFTER…`: compares the work of two checks.
