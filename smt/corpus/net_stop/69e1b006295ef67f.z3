;; work 826
sat
((|#sys#1| (|#std.system.System|
  |#std.terminal.Term!val!0|
  |#std.files.Fs!val!0|
  |#std.system.Env!val!0|
  |#std.system.Proc!val!0|
  |#std.system.Net!val!0|
  |#std.system.Clock!val!0|
  |#std.cown.Sched!val!0|))
 (|#listening#13| (|#std.prelude.Ok| |#std.net.Listener!val!0|))
 (|#connected#21| ((as |#std.prelude.Err|
     (|#std.prelude.Result| |#std.net.NetError| |#std.net.Conn|))
  |#std.net.Aborted|)))
