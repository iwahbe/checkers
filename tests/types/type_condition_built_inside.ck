module type_condition_built_inside

record Tag ns : ns~List Int
    x~Int

record V ns : ns~List Nat
    tag~Tag ns

record Fn f : f~(Int -> Int)
    x~Int

record W f : f~(Int -> Nat)
    fn1~Fn f

record Gn f : f~(Nat -> Int)
    x~Int

record U f : f~(Int -> Int)
    gn~Gn f

record Several ns : ns~List Nat
    none~Option (V ns)
    tag~Tag ns

fn ints x -> r : x~Int, r~Int
    x

fn nats x -> r : x~Int, r~Nat
    3

fn literal t -> r : t~Tag [1, -1], r~Int
    (V t).tag.x

fn local ns t -> r : ns~List Int, t~Tag ns, r~Int
    (V t).tag.x

fn branch n t -> r : n~Int, t~Tag (if n > 0 then [] else [n]), r~Int
    (V t).tag.x

fn result t -> r : t~Fn ints, r~Int
    (W t).fn1.x

fn lambda_result t -> r : t~Fn (\_ -> -1), r~Int
    (W t).fn1.x

fn lambda_parameter t -> r : t~Gn (\x -> x), r~Int
    (U t).gn.x

fn after_another t -> r : t~Tag [-1], r~Int
    (Several None t).tag.x

fn fine_literal t -> r : t~Tag [1, 2], r~Int
    (V t).tag.x

fn fine_local ns t -> r : ns~List Nat, t~Tag ns, r~V ns
    V t

fn fine_branch n t -> r : n~Int, t~Tag (if n > 0 then [n] else []), r~Int
    (V t).tag.x

fn fine_result t -> r : t~Fn nats, r~Int
    (W t).fn1.x

fn fine_lambda t -> r : t~Fn (\x -> if x > 0 then x else 0), r~Int
    (W t).fn1.x
