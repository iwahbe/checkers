# A constructor re-exported by name shows its type, which must be exported
# too.
module reexport_constructor

export import reexport_constructor.shapes (Circle, Oval as Egg)
