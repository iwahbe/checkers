# A list brings no qualifier, so there is none to rename.
module import_list_and_qualifier

import a.b (x, y as z) as q
export import a.b (Shape) as q
