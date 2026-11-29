module check_runtime_error

# A guarded operation that may fail is an obligation (§13.3): unproved, the
# `check`s that would reach it are set aside rather than run into the
# runtime error, and the obligation is reported. (A `check` that does stop
# with a runtime error, E0261, is in stack_overflow.ck.)

fn steps n -> r : n~Nat, r~Nat
    n - 3

check steps 2 == 0
check steps 5 == 2
check steps 7 == 5
