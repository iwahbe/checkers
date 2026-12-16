;; work 1412
sat
((|#read#2| (|#std.core.Ok| (as seq.empty (Seq Int))))
 (|#man#4| (let ((a!1 (|#std.collection.list.Cons|
             (|#ck.manifest.Dep|
               (seq.unit 3)
               (|#ck.manifest.Path| (seq.unit 5)))
             (as |#std.collection.list.Nil|
                 (|#std.collection.list.List| |#ck.manifest.Dep|)))))
  (|#std.core.Ok| (|#ck.manifest.Manifest|
                    (seq.unit 2)
                    (|#ck.manifest.Version| 0 7719 21238)
                    a!1))))
 (|#resolved#8| (|#std.core.Ok| (|#ck.packages.Build|
                  (|#ck.manifest.Manifest|
                    (seq.unit 4)
                    (|#ck.manifest.Version| 0 0 0)
                    (as |#std.collection.list.Nil|
                        (|#std.collection.list.List| |#ck.manifest.Dep|)))
                  (as |#std.collection.list.Nil|
                      (|#std.collection.list.List| |#ck.packages.Package|))))))
