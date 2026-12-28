;; work 1131
sat
((|#read#2| (|#std.core.Ok| (as seq.empty (Seq Int))))
 (|#man#4| (let ((a!1 (|#std.collection.list.Cons|
             (|#ck.manifest.Dep|
               (seq.unit 3)
               (|#ck.manifest.Path| (seq.unit 4)))
             |#std.collection.list.Nil|)))
  (|#std.core.Ok| (|#ck.manifest.Manifest|
                    (seq.unit 2)
                    (|#ck.manifest.Version| 0 7719 21238)
                    a!1)))))
