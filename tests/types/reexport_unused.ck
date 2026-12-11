# What a module re-exports to every importer is a root for unused code, as
# its exports are (§6 rule 12, §9.7): `reexported` is used, `unused` is not.
module reexport_unused

export import reexport_unused.a (reexported)
