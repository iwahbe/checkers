# What is read of an import with a syntax error is kept.
module broken_imports

import a (x, 3, y)
import a (x y, z)
import a (X (Y, Z), w)
import a (x, , y)
import a (x as, y)
import a (x,)
import a (x) y
import a as
import a.
import a..b (x)
import a-b
import a {x}

fn f -> n : n~Int
    0

import b (x)
import b (y

fn g -> n : n~Int
    0
