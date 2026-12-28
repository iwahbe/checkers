;; work 1190
sat
((|#read#2| (|#std.core.Ok| (as seq.empty (Seq Int))))
 (|#man#4| (let ((a!1 (|#std.collection.list.Cons|
             (|#ck.manifest.Dep|
               (seq.unit 3)
               (|#ck.manifest.Path| (seq.unit 4)))
             (as |#std.collection.list.Nil|
                 (|#std.collection.list.List| |#ck.manifest.Dep|)))))
  (|#std.core.Ok| (|#ck.manifest.Manifest|
                    (seq.unit 2)
                    (|#ck.manifest.Version| 0 7719 21238)
                    a!1))))
 (|#resolved#8| ((as |#std.core.Err| (|#std.core.Result| (Seq Int) |#ck.packages.Build|)) (as seq.empty
                     (Seq Int)))))
