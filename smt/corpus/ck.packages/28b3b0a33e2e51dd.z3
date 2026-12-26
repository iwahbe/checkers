;; work 3360
sat
((|#todo#1| (let ((a!1 (|#ck.packages.Need|
             (|#ck.manifest.Dep|
               (seq.unit 2)
               (|#ck.manifest.Path| (seq.unit 16)))
             (seq.unit 3)
             (seq.unit 4))))
  (|#std.collection.list.Cons|
    a!1
    (as |#std.collection.list.Nil|
        (|#std.collection.list.List| |#ck.packages.Need|)))))
 (|#nodes#2| (as |#std.collection.list.Nil|
    (|#std.collection.list.List| |#ck.packages.Node|)))
 (|#placed#12| (|#std.core.Ok| (|#std.core.Pair| (seq.unit 12)
                                  (|#ck.manifest.PinnedPath| (seq.unit 15)))))
 (|#read#19| ((as |#std.core.Err| (|#std.core.Result| (Seq Int) |#ck.manifest.Manifest|)) (seq.unit 13))))
