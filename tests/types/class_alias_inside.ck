module class_alias_inside

# A class's function giving values of the class's type inside its result,
# used at a refinement alias: that the call has the class's type at the
# alias isn't known of it, it is what is to be shown.

record Held a
    held~a
    count~Int

class Give t
    fn option n -> r : n~Int, r~Option t
    fn nested n -> r : n~Int, r~Option (Option t)
    fn tuple n -> r : n~Int, r~(Bool, t)
    fn field n -> r : n~Int, r~Held t

instance Give Int
    fn option n
        Some n
    fn nested n
        Some (Some n)
    fn tuple n
        (True, n)
    fn field n
        Held n 0

fn by_option n -> r : n~Int, r~Option Nat
    option n

fn by_nested n -> r : n~Int, r~Option (Option Nat)
    nested n

fn by_tuple n -> r : n~Int, r~(Bool, Nat)
    tuple n

fn by_field n -> r : n~Int, r~Held Nat
    field n

fn by_match n -> r : n~Int, r~Nat
    match option n
        Some v -> v
        None   -> 0

# What is known where the call is made shows it.
fn guarded n -> r : n~Int, r~Option Nat
    if n >= 0 then option n else None

# Through generic code: for any arguments.
fn generic n -> r : Give t, n~Int, r~Option t
    option n

fn by_generic n -> r : n~Int, r~Option Nat
    generic n

# Each of two of the class's types is shown without the other.
class Both a b
    fn both n -> r : n~Int, r~(Option a, Option b)

instance Both Int Int
    fn both n
        (Some n, Some n)

fn by_both n -> r : n~Int, r~(Option Nat, Option Nat)
    both n
