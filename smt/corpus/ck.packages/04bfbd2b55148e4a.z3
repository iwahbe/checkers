;; work 1084
sat
((|#read#2| (|#std.core.Ok| (|#ck.manifest.Manifest|
                  (seq.unit 2)
                  (|#ck.manifest.Version| 0 7719 21238)
                  (as |#std.collection.list.Nil|
                      (|#std.collection.list.List| |#ck.manifest.Dep|)))))
 (|#lock_read#6| ((as |#std.core.Err|
     (|#std.core.Result| (Seq Int)
                         (|#std.collection.list.List| |#ck.manifest.Locked|))) (as seq.empty
                     (Seq Int)))))
