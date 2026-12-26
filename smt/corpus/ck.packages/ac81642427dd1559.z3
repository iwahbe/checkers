;; work 4970
sat
((|#name#1| (seq.unit 3))
 (|#nodes#0| (|#std.collection.list.Cons|
  (|#ck.packages.Node|
    (seq.unit 3)
    (seq.unit 4)
    (|#ck.manifest.PinnedPath| (seq.unit 15))
    (|#ck.manifest.Manifest|
      (seq.unit 2)
      (|#ck.manifest.Version| 17 18 19)
      (as |#std.collection.list.Nil|
          (|#std.collection.list.List| |#ck.manifest.Dep|)))
    (seq.unit 5))
  (as |#std.collection.list.Nil|
      (|#std.collection.list.List| |#ck.packages.Node|))))
 (|#best#2| (|#std.core.Some| (|#ck.packages.Node|
                    (seq.unit 11)
                    (seq.unit 12)
                    (|#ck.manifest.PinnedPath| (seq.unit 14))
                    (|#ck.manifest.Manifest|
                      (seq.unit 10)
                      (|#ck.manifest.Version| 23 24 25)
                      (as |#std.collection.list.Nil|
                          (|#std.collection.list.List| |#ck.manifest.Dep|)))
                    (seq.unit 13)))))
