;; work 10370
sat
((|#todo#1| (let ((a!1 (|#ck.packages.Need|
             (|#ck.manifest.Dep|
               (seq.unit 18)
               (|#ck.manifest.Path| (seq.unit 18)))
             (seq.unit 18)
             (seq.unit 18))))
  (|#std.collection.list.Cons|
    a!1
    (as |#std.collection.list.Nil|
        (|#std.collection.list.List| |#ck.packages.Need|)))))
 (|#nodes#2| (as |#std.collection.list.Nil|
    (|#std.collection.list.List| |#ck.packages.Node|)))
 (|#placed#12| (|#std.core.Ok| (tuple2 (as seq.empty (Seq Int))
                        (|#ck.manifest.PinnedPath| (seq.unit 18)))))
 (|#read#18| (|#std.core.Ok| (|#ck.manifest.Manifest|
                  (as seq.empty (Seq Int))
                  (|#ck.manifest.Version| 1142 7719 21238)
                  (as |#std.collection.list.Nil|
                      (|#std.collection.list.List| |#ck.manifest.Dep|))))))
