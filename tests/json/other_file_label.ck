module other_file_label

# A label in another file has that file's path (§15.5).
import lib.fill (Fill, Page)

record Mine
    n~Int

instance Fill Page Mine
    fn fill p m
        m.n
