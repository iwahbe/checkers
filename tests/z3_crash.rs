//! A query Z3 crashes on doesn't take `ckc` down (SPEC §7.2): each query is
//! solved in a child process, and a crash is Z3 giving up on that query.
//! This query crashes Z3 5.3.3 every time, through its API and its command
//! line: a quantifier over a datatype with an array field, whose
//! instantiation runs out of work at a moment where Z3 dereferences null.

const CRASHES_Z3: &str = "\
(set-option :rlimit 1530)
(declare-datatypes ((R 0)) (((r (cnt (Array Int Int))))))
(declare-fun p (R Int) Bool)
(assert (forall ((s R) (y Int)) (! (< (select (cnt s) (+ y 1)) (select (cnt s) y)) :pattern ((p s y)))))
(declare-const d R)
(assert (p d 0))
(check-sat)
";

#[test]
fn a_crash_in_z3_is_giving_up() {
    checkers::verify::solve_in_children(env!("CARGO_BIN_EXE_ckc").into());
    assert_eq!(checkers::verify::z3_output(CRASHES_Z3), "unknown\n(Z3 crashed)");
    // The next query is solved by a new child.
    assert_eq!(checkers::verify::z3_output("(assert false)\n(check-sat)\n"), "unsat\n");
    // And a child is kept for the next.
    assert_eq!(checkers::verify::z3_output("(check-sat)\n"), "sat\n");
}
