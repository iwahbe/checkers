;; work 2235
sat
((|#name#1| (seq.unit 2))
 (|#nodes#0| (|#std.collection.list.Cons|
  (|#ck.packages.Node|
    (seq.unit 4)
    (seq.unit 5)
    (|#ck.manifest.PinnedPath| (seq.unit 12))
    (|#ck.manifest.Manifest|
      (seq.unit 3)
      (|#ck.manifest.Version| 13 14 15)
      (as |#std.collection.list.Nil|
          (|#std.collection.list.List| |#ck.manifest.Dep|)))
    (seq.unit 6))
  (as |#std.collection.list.Nil|
      (|#std.collection.list.List| |#ck.packages.Node|))))
 (|#o#2| (as seq.empty (Seq Int))))
