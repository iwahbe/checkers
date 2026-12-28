module internal_imported.area

import internal_imported (twice)

export fn area x -> y : x~Int, y~Int
    twice x
