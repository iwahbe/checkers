;; work 1824
sat
((|#package#1| (seq.++ (seq.unit 115) (seq.unit 116) (seq.unit 100)))
 (|#read#10| (|#std.core.Ok| (as |#std.collection.list.Nil|
                    (|#std.collection.list.List| |#doc.Module|))))
 (|#made#14| ((as |#std.core.Ok| (|#std.core.Result| |#std.files.IoError| |#std.core.Unit|)) |#std.core.Unit|))
 (|#written#31| ((as |#std.core.Ok| (|#std.core.Result| (Seq Int) |#std.core.Unit|)) |#std.core.Unit|))
 (|#done#34| ((as |#std.core.Err| (|#std.core.Result| (Seq Int) |#std.core.Unit|)) (seq.++ (seq.unit 116)
                         (seq.unit 100)))))
