module past_errors

# Checking goes on past errors (#599): a syntax error and a type error, and
# still the other declarations' type errors, proofs and closed lemmas.

fn good x -> r : x~Nat, r~Nat
    x + 1

# A syntax error in the body: the header stays, so uses of `broken` see it.
fn broken x -> r : x~Nat, r~Nat
    x + + 1

# A type error.
fn mistyped x -> r : x~Nat, r~Nat
    "s"

# Proven and unproven as usual.
fn proven x -> r : x~Nat, r~Nat, r > x
    good x

fn unproven x -> r : x~Nat, r~Nat, r > 5
    x

# Set aside: they use a declaration with errors.
fn uses_broken x -> r : x~Nat, r~Nat, r > 100
    broken x + mistyped x

lemma uses_syntax_error
    ensures broken 1 == 1
lemma uses_type_error
    ensures mistyped 1 == 1

# Run as usual.
lemma good_adds_two
    ensures good 1 == 3
lemma unproven_identity
    ensures unproven 7 == 7
