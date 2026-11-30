# A class whose function's result's type mentions its parameter, for a
# module that gives an instance of it.
module class_home.boxed

export record Box n : n~Int, n > 0
    tag~Int

export class Make a
    fn make n x -> r : n~Int, n > 0, x~a, r~Box n
