;; work 3528
sat
((|#todo#1| (let ((a!1 (|#ck.packages.Need|
             (|#ck.manifest.Dep|
               (seq.unit 2)
               (|#ck.manifest.Path| (seq.unit 15)))
             (seq.unit 3)
             (seq.unit 4))))
  (|#std.collection.list.Cons|
    a!1
    (as |#std.collection.list.Nil|
        (|#std.collection.list.List| |#ck.packages.Need|)))))
 (|#nodes#2| (as |#std.collection.list.Nil|
    (|#std.collection.list.List| |#ck.packages.Node|)))
 (|#placed#12| (|#std.core.Ok| (|#std.core.Pair| (as seq.empty (Seq Int))
                                  (|#ck.manifest.PinnedPath| (seq.unit 14)))))
 (|#read#19| (|#std.core.Ok| (|#ck.manifest.Manifest|
                  (seq.unit 12)
                  (|#ck.manifest.Version| 0 7719 21238)
                  (as |#std.collection.list.Nil|
                      (|#std.collection.list.List| |#ck.manifest.Dep|))))))
