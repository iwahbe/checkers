module std.monad

import std.core (Functor, Result, Ok, Err)

export class Applicative f : Functor f
    fn pure x -> r : x~a, r~f a

instance Applicative (Result e)
    fn pure x
        Ok x
