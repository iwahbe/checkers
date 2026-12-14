# A constructor checked against its type: the expected type gives the
# constructor's index before its arguments are checked, so an argument
# whose type mentions a field of the index has the type it was declared
# with.
module constructor_field_index

export record Index
    key~Nat

export enum At n : n~ghost Nat
    Here

export enum Box i : i~ghost Index
    Wrap x : x~At i.key

export fn wrap i x -> r : i~Index, x~At i.key, r~Box i
    Wrap x

fn keep i b -> r : i~ghost Index, b~Box i, r~Box i
    b

export fn wrap_arg i x -> r : i~Index, x~At i.key, r~Box i
    keep i (Wrap x)

export let ZERO = Index 0

export fn sample -> r : r~Box ZERO
    wrap ZERO Here
