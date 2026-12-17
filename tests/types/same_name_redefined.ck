# A declaration defined again in its module (E0350) is never what its name
# refers to: diagnostics show it numbered, and a note says where each is
# defined.
module same_name_redefined

enum A
    X

enum A
    Y

record R
    a~A

fn by_match r -> b : r~R, b~Bool
    match r.a
        Y -> True

fn by_value -> r : r~R
    R Y

# A type defined again whose constructor's name is free: a record after an
# enum.
enum P
    Q

record P
    n~Int

fn by_record -> r : r~P
    P 1
