# An instance overlapping one in another module: that one is shown in its file.
module overlap_elsewhere

import overlap_elsewhere.shapes (Fill, Page)

record Mine
    n~Int

instance Fill Page Mine
    fn fill p m
        m.n
