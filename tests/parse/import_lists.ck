# What an import can say: a module, by its name or another, or a list of
# names, each by its own or another.
module import_lists

import a.b
import a.b as c
import a.b (x, y as z, Shape, Circle as Round)
export import a.b (Shape as Figure,
                   area)
