# Every module of the package that imports `internal_loaded.geometry` is
# loaded (this one): its `internal` declaration that none uses is unused,
# and the one this module uses is not.
module internal_loaded

import internal_loaded.geometry (twice)

export fn area x -> y : x~Int, y~Int
    twice x
