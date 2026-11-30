//! Applying a function value (eval/apply). Native code calls known
//! functions directly and closures of the right arity through their code
//! pointer; everything else (partial and over-application) comes here.
//!
//! Ownership: `apply` consumes the function and the arguments, as compiled
//! code does (#567). A closure's code receives the closure itself as its
//! environment, and consumes it.

use std::cell::UnsafeCell;

use crate::prog::*;
use crate::word::*;

/// What is left of an application once every call but the last is made.
enum Next {
    /// The application's value: no code is left to call.
    Value(W),
    /// The closure's code is called with the closure and these arguments,
    /// as many as it takes.
    Call(W, Vec<W>),
}

pub fn apply(f: W, args: Vec<W>) -> W {
    match resolve(f, args) {
        Next::Value(v) => v,
        Next::Call(c, args) => (prog().invoke)(slot(c, 0), c, args.as_ptr(), args.len() as u64),
    }
}

/// Makes every call of `f args` but the last: a partial application's
/// arguments joined to the new ones, and a closure given more arguments
/// than it takes called with its own, its result given the rest.
fn resolve(f: W, args: Vec<W>) -> Next {
    let mut f = f;
    let mut args = args;
    loop {
        if args.is_empty() {
            return Next::Value(f);
        }
        if f == ERASED {
            args.into_iter().for_each(drop_w);
            return Next::Value(ERASED);
        }
        if !is_ptr(f) {
            bug("applied a value that is not a function");
        }
        match kind(f) {
            K_CLO => {
                let arity = tag(f) as usize;
                if args.len() < arity {
                    return Next::Value(pap(f, &[], args));
                }
                if args.len() == arity {
                    return Next::Call(f, args);
                }
                let rest = args.split_off(arity);
                let code = slot(f, 0);
                let r = (prog().invoke)(code, f, args.as_ptr(), arity as u64);
                f = r;
                args = rest;
            }
            K_PAP => {
                let held: Vec<W> = (1..=nfields(f)).map(|i| dup(slot(f, i))).collect();
                let g = dup(slot(f, 0));
                drop_w(f);
                let mut all = held;
                all.append(&mut args);
                f = g;
                args = all;
            }
            _ => bug("applied a value that is not a function"),
        }
    }
}

/// `f` waiting for more arguments: holds `held ++ more` (owned).
fn pap(f: W, held: &[W], more: Vec<W>) -> W {
    let n = held.len() + more.len();
    let w = alloc_obj(info(K_PAP, n as u64, 0), HDR + 8 + 8 * n);
    set_slot(w, 0, f);
    for (i, a) in held.iter().chain(more.iter()).enumerate() {
        set_slot(w, 1 + i, *a);
    }
    w
}

/// From native code: `f a1 … an`, consuming `f` and the arguments.
#[no_mangle]
/// # Safety
/// Called by native code with valid pointers (#569).
pub unsafe extern "C" fn ck_apply(f: W, args: *const W, n: u64) -> W {
    apply(f, unsafe { words(args, n) })
}

unsafe fn words(args: *const W, n: u64) -> Vec<W> {
    if n == 0 { Vec::new() } else { unsafe { std::slice::from_raw_parts(args, n as usize) }.to_vec() }
}

/// The most arguments a function's code takes (the compiler's
/// `lower::MAX_ARITY`).
pub const MAX_ARITY: usize = 64;

/// `ck_apply_tail`'s answer, read by the code that called it right after,
/// before anything else runs on this thread: the code to call (`0` for
/// none: the value is `env`), the closure it is called with, how many
/// arguments, and the arguments.
#[repr(C)]
pub struct TailCall {
    pub code: W,
    pub env: W,
    pub n: W,
    pub args: [W; MAX_ARITY],
}

thread_local! {
    static TAIL: UnsafeCell<TailCall> = const { UnsafeCell::new(TailCall { code: 0, env: 0, n: 0, args: [0; MAX_ARITY] }) };
}

/// From native code, for `f a1 … an` in tail position: makes every call
/// but the last, consuming `f` and the arguments, and says what is left
/// (`TailCall`), so that the caller makes the last call as a tail call
/// (§14 *Calls*) and a loop through partial applications runs in constant
/// stack.
#[no_mangle]
/// # Safety
/// Called by native code with valid pointers.
pub unsafe extern "C" fn ck_apply_tail(f: W, args: *const W, n: u64) -> W {
    let next = resolve(f, unsafe { words(args, n) });
    // Written after every call `resolve` made, which may have used it.
    TAIL.with(|t| {
        let t = unsafe { &mut *t.get() };
        match next {
            Next::Value(v) => {
                t.code = 0;
                t.env = v;
            }
            Next::Call(c, args) => {
                assert!(args.len() <= MAX_ARITY, "code taking {} arguments", args.len());
                t.code = slot(c, 0);
                t.env = c;
                t.n = args.len() as W;
                t.args[..args.len()].copy_from_slice(&args);
            }
        }
        t as *mut TailCall as W
    })
}
