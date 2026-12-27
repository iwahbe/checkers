module proof_type_unimported

# The type of a proof is shown in every module's messages, so writing it is
# explained in one that doesn't import `std.core` too, wherever it stands.

fn parameter p -> r : p~Proof (1 == 2), r~Nat
    0
