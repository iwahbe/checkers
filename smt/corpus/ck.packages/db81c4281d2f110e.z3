;; work 3934
sat
((|#todo#1| (let ((a!1 (|#ck.packages.Need|
             (|#ck.manifest.Dep|
               (seq.unit 3)
               (|#ck.manifest.Path| (seq.unit 16)))
             (seq.unit 4)
             (seq.unit 5))))
  (|#std.collection.list.Cons|
    a!1
    (as |#std.collection.list.Nil|
        (|#std.collection.list.List| |#ck.packages.Need|)))))
 (|#nodes#2| (as |#std.collection.list.Nil|
    (|#std.collection.list.List| |#ck.packages.Node|)))
 (|#placed#12| (|#std.core.Ok| (|#std.core.Pair| (seq.unit 13)
                                  (|#ck.manifest.PinnedPath| (seq.unit 15)))))
 (|#read#19| (|#std.core.Ok| (|#ck.manifest.Manifest|
                  (seq.unit 2)
                  (|#ck.manifest.Version| 0 7719 21238)
                  (as |#std.collection.list.Nil|
                      (|#std.collection.list.List| |#ck.manifest.Dep|))))))
