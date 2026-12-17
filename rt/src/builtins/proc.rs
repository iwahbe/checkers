//! Builtins of child processes (`std.proc`).

#[allow(unused_imports)]
use super::*;
use crate::fiber::blocking;
use crate::poll::PollFd;

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.proc.exec", "ckb_proc_exec", ckb_proc_exec),
    ("std.proc.with_env", "ckb_proc_with_env", ckb_proc_with_env),
    ("std.proc.run", "ckb_proc_run", ckb_proc_run),
    ("std.proc.spawn", "ckb_proc_spawn", ckb_proc_spawn),
    ("std.proc.wait", "ckb_proc_wait", ckb_proc_wait),
    ("std.proc.killer", "ckb_proc_killer", ckb_proc_killer),
    ("std.proc.kill", "ckb_proc_kill", ckb_proc_kill),
];

/// An exit code: 128 + the signal, if a signal ended the child.
fn code_of(st: std::process::ExitStatus) -> usize {
    #[cfg(unix)]
    let signal = std::os::unix::process::ExitStatusExt::signal(&st);
    #[cfg(not(unix))]
    let signal: Option<i32> = None;
    match (st.code(), signal) {
        (Some(c), _) => c as usize,
        (None, Some(sig)) => 128 + sig as usize,
        (None, None) => 1,
    }
}

/// The program and its arguments, the operating system's bytes as they
/// are, started through the capability `p`: with the environment variables
/// it sets (`proc.with_env`).
fn command(program: W, args: W, p: W) -> std::process::Command {
    use std::os::unix::ffi::OsStrExt;
    let os = |w: W| std::ffi::OsStr::from_bytes(&b(w)).to_os_string();
    let mut c = std::process::Command::new(os(program));
    c.args(list_items(args).into_iter().map(os));
    for (k, v) in env_of(p).iter() {
        c.env(std::ffi::OsStr::from_bytes(k), std::ffi::OsStr::from_bytes(v));
    }
    c
}

/// The environment variables `p` sets for the programs it starts, in order.
fn env_of(p: W) -> std::sync::Arc<Vec<(Vec<u8>, Vec<u8>)>> {
    match obj(p) {
        Some(Obj::Proc(vars)) => vars.clone(),
        _ if p == CAP_PROC => Default::default(),
        _ => bug("expected a process capability"),
    }
}

// `p`, setting the variables `vars` too, after those it sets; nothing runs.
builtin!(ckb_proc_with_env, |a| {
    let mut vars = (*env_of(a[1])).clone();
    for pair in list_items(a[0]) {
        vars.push((b(field(pair, 0)).to_vec(), b(field(pair, 1)).to_vec()));
    }
    new_obj(Obj::Proc(std::sync::Arc::new(vars)))
});

// Waiting for a child doesn't hold a behaviour's thread (#607).

builtin!(ckb_proc_exec, |a| {
    let mut c = command(a[0], a[1], a[2]);
    // Output written so far comes first.
    crate::io::flush();
    blocking(move || match c.status() {
        Ok(st) => ok(nat(code_of(st))),
        Err(e) => err(describe_io(&e)),
    })
});

builtin!(ckb_proc_run, |a| {
    let c = command(a[0], a[1], a[3]);
    let input = b(a[2]).to_vec();
    blocking(move || run_child(c, input))
});

fn run_child(mut c: std::process::Command, input: Vec<u8>) -> W {
    use std::process::Stdio;
    c.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = match c.spawn() {
        Ok(ch) => ch,
        Err(e) => return err(describe_io(&e)),
    };
    // The input is written on a thread of its own while the outputs are read.
    let mut pipe = child.stdin.take();
    let writer = std::thread::spawn(move || {
        if let Some(p) = pipe.as_mut() {
            let _ = p.write_all(&input);
        }
        drop(pipe);
    });
    let r = child.wait_with_output();
    let _ = writer.join();
    match r {
        Ok(o) => ok(output(code_of(o.status), &o.stdout, &o.stderr)),
        Err(e) => err(describe_io(&e)),
    }
}

builtin!(ckb_proc_spawn, |a| {
    use std::process::Stdio;
    let ss = a[2];
    let conns = [conn(field(ss, 0)), conn(field(ss, 1)), conn(field(ss, 2))];
    let stdio = |k: Conn| match k {
        Conn::Inherit => Stdio::inherit(),
        Conn::Pipe => Stdio::piped(),
        Conn::Discard => Stdio::null(),
    };
    let mut c = command(a[0], a[1], a[3]);
    c.stdin(stdio(conns[0])).stdout(stdio(conns[1])).stderr(stdio(conns[2]));
    // Output written so far comes before the child's.
    crate::io::flush();
    let mut child = match c.spawn() {
        Ok(ch) => ch,
        Err(e) => return err(describe_io(&e)),
    };
    // Our ends of the pipes wait in the poller, not on a thread (#607).
    let end_in = child.stdin.take().map(|p| new_file(FileState::Write(Box::new(std::io::BufWriter::new(PollFd::new(p.into()))))));
    let end_out = child.stdout.take().map(|p| new_file(FileState::Read(Box::new(std::io::BufReader::new(PollFd::new(p.into()))))));
    let end_err = child.stderr.take().map(|p| new_file(FileState::Read(Box::new(std::io::BufReader::new(PollFd::new(p.into()))))));
    let cell = crate::obj::ChildCell { pid: child.id() as i32, child: Mutex::new(Some(child)), reaped: Mutex::new(false) };
    let ch = new_obj(Obj::Child(std::sync::Arc::new(cell)));
    ok(spawned(ch, [end_in.unwrap_or(UNIT), end_out.unwrap_or(UNIT), end_err.unwrap_or(UNIT)]))
});

builtin!(ckb_proc_wait, |a| {
    let cell = match obj(a[0]) {
        Some(Obj::Child(c)) => c.clone(),
        _ => bug("expected a child process"),
    };
    let child = cell.child.lock().unwrap_or_else(|e| e.into_inner()).take();
    match child {
        Some(mut ch) => blocking(move || {
            // Wait for it to end without reaping it, then reap it under the
            // lock `kill` takes (see `ChildCell`).
            loop {
                let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
                let r = unsafe { libc::waitid(libc::P_PID, cell.pid as libc::id_t, &mut info, libc::WEXITED | libc::WNOWAIT) };
                if r == 0 || std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
                    break;
                }
            }
            let mut reaped = cell.reaped.lock().unwrap_or_else(|e| e.into_inner());
            let r = ch.wait();
            *reaped = true;
            drop(reaped);
            match r {
                Ok(st) => ok(nat(code_of(st))),
                Err(e) => err(describe_io(&e)),
            }
        }),
        None => err(io_err("this child was already waited for")),
    }
});

builtin!(ckb_proc_killer, |a| {
    let cell = match obj(a[0]) {
        Some(Obj::Child(c)) => c.clone(),
        _ => bug("expected a child process"),
    };
    new_tuple(&[dup(a[0]), new_obj(Obj::Killer(cell))])
});

// End the child (SIGKILL), unless it has already ended and been waited for.
builtin!(ckb_proc_kill, |a| {
    if let Some(Obj::Killer(cell)) = obj(a[0]) {
        let reaped = cell.reaped.lock().unwrap_or_else(|e| e.into_inner());
        if !*reaped {
            unsafe { libc::kill(cell.pid, libc::SIGKILL) };
        }
    }
    UNIT
});
