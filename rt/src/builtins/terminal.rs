//! Builtins of standard input and output (`std.terminal`).

#[allow(unused_imports)]
use super::*;

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.terminal.print_line", "ckb_print_line", ckb_print_line),
    ("std.terminal.eprint_line", "ckb_eprint_line", ckb_eprint_line),
    ("std.terminal.read_all", "ckb_read_all", ckb_read_all),
    ("std.terminal.read_line", "ckb_read_line", ckb_read_line),
    ("std.terminal.write", "ckb_write", ckb_write),
    ("std.terminal.write_bytes", "ckb_write_bytes", ckb_write_bytes),
    ("std.terminal.ewrite", "ckb_ewrite", ckb_ewrite),
    ("std.terminal.ewrite_bytes", "ckb_ewrite_bytes", ckb_ewrite_bytes),
    ("std.terminal.stdin", "ckb_terminal_stdin", ckb_terminal_stdin),
    ("std.terminal.stdout", "ckb_terminal_stdout", ckb_terminal_stdout),
    ("std.terminal.stderr", "ckb_terminal_stderr", ckb_terminal_stderr),
];

builtin!(ckb_print_line, |a| {
    crate::io::print_line(s(a[0]));
    UNIT
});

builtin!(ckb_eprint_line, |a| {
    crate::io::eprint_line(s(a[0]));
    UNIT
});

builtin!(ckb_read_all, |_a| match crate::io::read_all() {
    Ok(buf) => ok(new_bytes(&buf)),
    Err(e) => err(describe_io(&e)),
});

builtin!(ckb_read_line, |_a| line_result(crate::io::with_stdin(crate::io::read_line_bytes)));

builtin!(ckb_write, |a| {
    crate::io::write(s(a[0]).as_bytes());
    UNIT
});

builtin!(ckb_write_bytes, |a| {
    crate::io::write(&b(a[0]));
    UNIT
});

builtin!(ckb_ewrite, |a| {
    crate::io::ewrite(s(a[0]).as_bytes());
    UNIT
});

builtin!(ckb_ewrite_bytes, |a| {
    crate::io::ewrite(&b(a[0]));
    UNIT
});

builtin!(ckb_terminal_stdin, |_a| new_file(FileState::Stdin));

builtin!(ckb_terminal_stdout, |_a| new_file(FileState::Stdout));

builtin!(ckb_terminal_stderr, |_a| new_file(FileState::Stderr));
