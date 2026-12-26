//! Values written to bytes and read back (the elaborated modules kept
//! across builds, `elab::kept`): a compact binary form that keeps sharing.
//! Every `Rc` and `Arc` is written once and referred to after, so a value
//! read back shares exactly what the written one shared, and a graph of
//! closures over persistent environments takes the space it takes in
//! memory, never more.
//!
//! Writing never fails outright: a value this form can't hold (a pointer
//! kept as a number with nothing to find it by again, native code inside
//! a known value) makes the writer `refuse`, and nothing is kept. Reading
//! returns `None` for bytes that aren't a value of the type.
//!
//! Each type's fields are listed once (`persist_struct!`, `persist_enum!`),
//! destructured whole, so a field or variant added and not listed is a
//! compile error, never a field silently left out.

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::{BuildHasher, Hash};
use std::rc::Rc;
use std::sync::Arc;

/// Bytes being written.
#[derive(Default)]
pub struct W {
    pub buf: Vec<u8>,
    /// Each `Rc` or `Arc` written, by address: its number.
    shared: crate::known::FxMap<usize, u32>,
    next: u32,
    /// Why the value can't be written, if it can't.
    pub refused: Option<String>,
    /// Walking a value to find the unknowns it refers to, not writing it
    /// (`W::marking`): each unknown met, and no bytes.
    pub metas: Option<Vec<u32>>,
}

impl W {
    /// A writer that writes nothing and records each unknown (`MetaId`)
    /// the values walked refer to: what still needs its solution
    /// (`Elab::release_metas`). Shared allocations are walked once, as
    /// they are written once.
    pub fn marking() -> W {
        W { metas: Some(Vec::new()), ..W::default() }
    }

    pub fn u64(&mut self, mut x: u64) {
        if self.metas.is_some() {
            return;
        }
        while x >= 0x80 {
            self.buf.push((x as u8) | 0x80);
            x >>= 7;
        }
        self.buf.push(x as u8);
    }

    pub fn bytes(&mut self, b: &[u8]) {
        if self.metas.is_some() {
            return;
        }
        self.u64(b.len() as u64);
        self.buf.extend_from_slice(b);
    }

    /// The value can't be written: nothing will be kept.
    pub fn refuse(&mut self, why: impl Into<String>) {
        if self.refused.is_none() {
            self.refused = Some(why.into());
        }
    }

    /// A shared allocation at `addr`, held by `owners` (`Rc`s or
    /// `Arc`s): if written already, its number is written, and `true`.
    /// Else a marker that it follows, and whether others may refer to it
    /// again (with one owner, nothing else can: it isn't numbered).
    fn shared(&mut self, addr: usize, owners: usize) -> bool {
        if owners == 1 {
            self.u64(1);
            return false;
        }
        match self.shared.get(&addr) {
            Some(&n) => {
                self.u64(n as u64 + 2);
                true
            }
            None => {
                self.u64(0);
                false
            }
        }
    }

    /// The allocation at `addr` is written: it gets the next number, if
    /// it has more than one owner.
    fn written(&mut self, addr: usize, owners: usize) {
        if owners > 1 {
            self.shared.insert(addr, self.next);
            self.next += 1;
        }
    }
}

/// Bytes being read.
pub struct R<'a> {
    buf: &'a [u8],
    pos: usize,
    /// Each shared allocation read, by number.
    shared: Vec<Shared>,
}

/// A shared allocation read: an `Rc<T>` of a sized `T` as itself (no
/// allocation of its own), any other (`Rc<str>`, `Arc<T>`) boxed.
enum Shared {
    Rc(Rc<dyn Any>),
    Boxed(Box<dyn Any>),
}

impl<'a> R<'a> {
    pub fn new(buf: &'a [u8]) -> R<'a> {
        R { buf, pos: 0, shared: Vec::new() }
    }

    pub fn at_end(&self) -> bool {
        self.pos == self.buf.len()
    }

    pub fn u64(&mut self) -> Option<u64> {
        let mut x = 0u64;
        let mut shift = 0;
        loop {
            let b = *self.buf.get(self.pos)?;
            self.pos += 1;
            if shift >= 64 {
                return None;
            }
            x |= ((b & 0x7f) as u64) << shift;
            if b < 0x80 {
                return Some(x);
            }
            shift += 7;
        }
    }

    fn count(&mut self) -> Option<usize> {
        let n = self.u64()? as usize;
        // A length can't be more than the bytes left: every element takes one.
        (n <= self.buf.len() - self.pos).then_some(n)
    }

    pub fn bytes(&mut self) -> Option<&'a [u8]> {
        let n = self.count()?;
        let b = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Some(b)
    }

    /// A shared allocation: one read before (`Ok`), or that one follows
    /// (`Err`), to be numbered (`true`) or not.
    fn shared<T: Clone + 'static>(&mut self) -> Option<Result<T, bool>> {
        match self.u64()? {
            0 => Some(Err(true)),
            1 => Some(Err(false)),
            n => match self.shared.get(n as usize - 2)? {
                Shared::Boxed(b) => Some(Ok(b.downcast_ref::<T>()?.clone())),
                Shared::Rc(_) => None,
            },
        }
    }

    fn keep<T: Clone + 'static>(&mut self, x: &T, numbered: bool) {
        if numbered {
            self.shared.push(Shared::Boxed(Box::new(x.clone())));
        }
    }

    /// `shared`, for an `Rc<T>`.
    fn shared_rc<T: 'static>(&mut self) -> Option<Result<Rc<T>, bool>> {
        match self.u64()? {
            0 => Some(Err(true)),
            1 => Some(Err(false)),
            n => match self.shared.get(n as usize - 2)? {
                Shared::Rc(rc) => Some(Ok(rc.clone().downcast::<T>().ok()?)),
                Shared::Boxed(_) => None,
            },
        }
    }
}

pub trait Persist: Sized {
    fn put(&self, w: &mut W);
    fn get(r: &mut R) -> Option<Self>;
}

// ── scalars ─────────────────────────────────────────────────────────────────

macro_rules! persist_uint {
    ($($t:ty),*) => {$(
        impl Persist for $t {
            fn put(&self, w: &mut W) {
                w.u64(*self as u64)
            }
            fn get(r: &mut R) -> Option<$t> {
                <$t>::try_from(r.u64()?).ok()
            }
        }
    )*};
}
persist_uint!(u8, u16, u32, u64, usize);

macro_rules! persist_int {
    ($($t:ty),*) => {$(
        impl Persist for $t {
            fn put(&self, w: &mut W) {
                let x = *self as i64;
                w.u64(((x << 1) ^ (x >> 63)) as u64)
            }
            fn get(r: &mut R) -> Option<$t> {
                let u = r.u64()?;
                <$t>::try_from(((u >> 1) as i64) ^ -((u & 1) as i64)).ok()
            }
        }
    )*};
}
persist_int!(i8, i16, i32, i64, isize);

impl Persist for u128 {
    fn put(&self, w: &mut W) {
        w.u64(*self as u64);
        w.u64((*self >> 64) as u64);
    }
    fn get(r: &mut R) -> Option<u128> {
        let lo = r.u64()? as u128;
        Some(lo | (r.u64()? as u128) << 64)
    }
}

impl Persist for i128 {
    fn put(&self, w: &mut W) {
        (*self as u128).put(w)
    }
    fn get(r: &mut R) -> Option<i128> {
        Some(u128::get(r)? as i128)
    }
}

impl Persist for bool {
    fn put(&self, w: &mut W) {
        w.u64(*self as u64)
    }
    fn get(r: &mut R) -> Option<bool> {
        match r.u64()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
}

impl Persist for f64 {
    fn put(&self, w: &mut W) {
        w.u64(self.to_bits())
    }
    fn get(r: &mut R) -> Option<f64> {
        Some(f64::from_bits(r.u64()?))
    }
}

impl Persist for () {
    fn put(&self, _: &mut W) {}
    fn get(_: &mut R) -> Option<()> {
        Some(())
    }
}

impl Persist for String {
    fn put(&self, w: &mut W) {
        w.bytes(self.as_bytes())
    }
    fn get(r: &mut R) -> Option<String> {
        String::from_utf8(r.bytes()?.to_vec()).ok()
    }
}

impl Persist for Box<str> {
    fn put(&self, w: &mut W) {
        w.bytes(self.as_bytes())
    }
    fn get(r: &mut R) -> Option<Box<str>> {
        Some(String::get(r)?.into_boxed_str())
    }
}

impl Persist for std::path::PathBuf {
    fn put(&self, w: &mut W) {
        use std::os::unix::ffi::OsStrExt;
        w.bytes(self.as_os_str().as_bytes())
    }
    fn get(r: &mut R) -> Option<std::path::PathBuf> {
        use std::os::unix::ffi::OsStrExt;
        Some(std::path::PathBuf::from(std::ffi::OsStr::from_bytes(r.bytes()?)))
    }
}

/// The texts a `&'static str` field holds (a diagnostic's code, a kind of
/// declaration): read back as the one text of each kept for the process.
impl Persist for &'static str {
    fn put(&self, w: &mut W) {
        w.bytes(self.as_bytes())
    }
    fn get(r: &mut R) -> Option<&'static str> {
        static TEXTS: std::sync::Mutex<Option<HashSet<&'static str>>> = std::sync::Mutex::new(None);
        let s = std::str::from_utf8(r.bytes()?).ok()?;
        let mut texts = TEXTS.lock().unwrap_or_else(|p| p.into_inner());
        let texts = texts.get_or_insert_with(Default::default);
        if let Some(t) = texts.get(s) {
            return Some(t);
        }
        let t: &'static str = Box::leak(s.to_string().into_boxed_str());
        texts.insert(t);
        Some(t)
    }
}

// ── containers ──────────────────────────────────────────────────────────────

impl<T: Persist> Persist for Option<T> {
    fn put(&self, w: &mut W) {
        match self {
            None => w.u64(0),
            Some(x) => {
                w.u64(1);
                x.put(w)
            }
        }
    }
    fn get(r: &mut R) -> Option<Option<T>> {
        match r.u64()? {
            0 => Some(None),
            1 => Some(Some(T::get(r)?)),
            _ => None,
        }
    }
}

impl<T: Persist> Persist for Vec<T> {
    fn put(&self, w: &mut W) {
        w.u64(self.len() as u64);
        for x in self {
            x.put(w)
        }
    }
    fn get(r: &mut R) -> Option<Vec<T>> {
        let n = r.count()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(T::get(r)?)
        }
        Some(v)
    }
}

impl<T: Persist> Persist for Box<[T]> {
    fn put(&self, w: &mut W) {
        w.u64(self.len() as u64);
        for x in self.iter() {
            x.put(w)
        }
    }
    fn get(r: &mut R) -> Option<Box<[T]>> {
        Some(Vec::get(r)?.into_boxed_slice())
    }
}

impl<T: Persist> Persist for Box<T> {
    fn put(&self, w: &mut W) {
        (**self).put(w)
    }
    fn get(r: &mut R) -> Option<Box<T>> {
        Some(Box::new(T::get(r)?))
    }
}

impl<K: Persist + Eq + Hash, V: Persist, S: BuildHasher + Default> Persist for HashMap<K, V, S> {
    fn put(&self, w: &mut W) {
        w.u64(self.len() as u64);
        for (k, v) in self {
            k.put(w);
            v.put(w)
        }
    }
    fn get(r: &mut R) -> Option<HashMap<K, V, S>> {
        let n = r.count()?;
        let mut m = HashMap::with_capacity_and_hasher(n, S::default());
        for _ in 0..n {
            let k = K::get(r)?;
            m.insert(k, V::get(r)?);
        }
        Some(m)
    }
}

impl<K: Persist + Eq + Hash, S: BuildHasher + Default> Persist for HashSet<K, S> {
    fn put(&self, w: &mut W) {
        w.u64(self.len() as u64);
        for k in self {
            k.put(w)
        }
    }
    fn get(r: &mut R) -> Option<HashSet<K, S>> {
        let n = r.count()?;
        let mut m = HashSet::with_capacity_and_hasher(n, S::default());
        for _ in 0..n {
            m.insert(K::get(r)?);
        }
        Some(m)
    }
}

impl<K: Persist + Ord, V: Persist> Persist for BTreeMap<K, V> {
    fn put(&self, w: &mut W) {
        w.u64(self.len() as u64);
        for (k, v) in self {
            k.put(w);
            v.put(w)
        }
    }
    fn get(r: &mut R) -> Option<BTreeMap<K, V>> {
        let n = r.count()?;
        let mut m = BTreeMap::new();
        for _ in 0..n {
            let k = K::get(r)?;
            m.insert(k, V::get(r)?);
        }
        Some(m)
    }
}

impl<K: Persist + Ord> Persist for BTreeSet<K> {
    fn put(&self, w: &mut W) {
        w.u64(self.len() as u64);
        for k in self {
            k.put(w)
        }
    }
    fn get(r: &mut R) -> Option<BTreeSet<K>> {
        let n = r.count()?;
        let mut m = BTreeSet::new();
        for _ in 0..n {
            m.insert(K::get(r)?);
        }
        Some(m)
    }
}

impl<T: Persist> Persist for RefCell<T> {
    fn put(&self, w: &mut W) {
        match self.try_borrow() {
            Ok(x) => x.put(w),
            Err(_) => w.refuse("a cell borrowed while written"),
        }
    }
    fn get(r: &mut R) -> Option<RefCell<T>> {
        Some(RefCell::new(T::get(r)?))
    }
}

impl<T: Persist + Copy> Persist for Cell<T> {
    fn put(&self, w: &mut W) {
        self.get().put(w)
    }
    fn get(r: &mut R) -> Option<Cell<T>> {
        Some(Cell::new(T::get(r)?))
    }
}

impl<T: Persist> Persist for std::sync::Mutex<T> {
    fn put(&self, w: &mut W) {
        match self.try_lock() {
            Ok(x) => x.put(w),
            Err(_) => w.refuse("a lock held while written"),
        }
    }
    fn get(r: &mut R) -> Option<std::sync::Mutex<T>> {
        Some(std::sync::Mutex::new(T::get(r)?))
    }
}

// ── shared allocations ──────────────────────────────────────────────────────

impl<T: Persist + 'static> Persist for Rc<T> {
    fn put(&self, w: &mut W) {
        let (addr, owners) = (Rc::as_ptr(self) as *const u8 as usize, Rc::strong_count(self) + Rc::weak_count(self));
        if !w.shared(addr, owners) {
            (**self).put(w);
            w.written(addr, owners);
        }
    }
    fn get(r: &mut R) -> Option<Rc<T>> {
        let numbered = match r.shared_rc::<T>()? {
            Ok(x) => return Some(x),
            Err(numbered) => numbered,
        };
        let x = Rc::new(T::get(r)?);
        if numbered {
            r.shared.push(Shared::Rc(x.clone()));
        }
        Some(x)
    }
}

impl<T: Persist + Send + Sync + 'static> Persist for Arc<T> {
    fn put(&self, w: &mut W) {
        let (addr, owners) = (Arc::as_ptr(self) as *const u8 as usize, Arc::strong_count(self) + Arc::weak_count(self));
        if !w.shared(addr, owners) {
            (**self).put(w);
            w.written(addr, owners);
        }
    }
    fn get(r: &mut R) -> Option<Arc<T>> {
        let numbered = match r.shared::<Arc<T>>()? {
            Ok(x) => return Some(x),
            Err(numbered) => numbered,
        };
        let x = Arc::new(T::get(r)?);
        r.keep(&x, numbered);
        Some(x)
    }
}

macro_rules! persist_shared {
    ($rc:ident) => {
        impl Persist for $rc<str> {
            fn put(&self, w: &mut W) {
                let (addr, owners) = ($rc::as_ptr(self) as *const u8 as usize, $rc::strong_count(self) + $rc::weak_count(self));
                if !w.shared(addr, owners) {
                    w.bytes(self.as_bytes());
                    w.written(addr, owners);
                }
            }
            fn get(r: &mut R) -> Option<$rc<str>> {
                let numbered = match r.shared::<$rc<str>>()? {
                    Ok(x) => return Some(x),
                    Err(numbered) => numbered,
                };
                let x: $rc<str> = $rc::from(std::str::from_utf8(r.bytes()?).ok()?);
                r.keep(&x, numbered);
                Some(x)
            }
        }

        impl<T: Persist + 'static> Persist for $rc<[T]> {
            fn put(&self, w: &mut W) {
                let (addr, owners) = ($rc::as_ptr(self) as *const u8 as usize, $rc::strong_count(self) + $rc::weak_count(self));
                if !w.shared(addr, owners) {
                    w.u64(self.len() as u64);
                    for x in self.iter() {
                        x.put(w)
                    }
                    w.written(addr, owners);
                }
            }
            fn get(r: &mut R) -> Option<$rc<[T]>> {
                let numbered = match r.shared::<$rc<[T]>>()? {
                    Ok(x) => return Some(x),
                    Err(numbered) => numbered,
                };
                let x: $rc<[T]> = $rc::from(Vec::<T>::get(r)?);
                r.keep(&x, numbered);
                Some(x)
            }
        }
    };
}
persist_shared!(Rc);
persist_shared!(Arc);

// ── tuples ──────────────────────────────────────────────────────────────────

macro_rules! persist_tuple {
    ($($n:ident)+) => {
        impl<$($n: Persist),+> Persist for ($($n,)+) {
            #[allow(non_snake_case)]
            fn put(&self, w: &mut W) {
                let ($($n,)+) = self;
                $($n.put(w);)+
            }
            fn get(r: &mut R) -> Option<($($n,)+)> {
                Some(($($n::get(r)?,)+))
            }
        }
    };
}
persist_tuple!(A);
persist_tuple!(A B);
persist_tuple!(A B C);
persist_tuple!(A B C D);
persist_tuple!(A B C D E);
persist_tuple!(A B C D E F);
persist_tuple!(A B C D E F G);

impl<T: Persist, const N: usize> Persist for [T; N] {
    fn put(&self, w: &mut W) {
        for x in self {
            x.put(w)
        }
    }
    fn get(r: &mut R) -> Option<[T; N]> {
        let v: Vec<T> = (0..N).map(|_| T::get(r)).collect::<Option<_>>()?;
        v.try_into().ok()
    }
}

// ── structs and enums ───────────────────────────────────────────────────────

/// `Persist` for a struct, its fields listed: `persist_struct!(Span { start, end })`.
#[macro_export]
macro_rules! persist_struct {
    ($t:ty { $($f:ident),* $(,)? }) => {
        impl $crate::persist::Persist for $t {
            #[allow(unused_variables)]
            fn put(&self, w: &mut $crate::persist::W) {
                let Self { $($f),* } = self;
                $($crate::persist::Persist::put($f, w);)*
            }
            #[allow(unused_variables)]
            fn get(r: &mut $crate::persist::R) -> Option<Self> {
                Some(Self { $($f: $crate::persist::Persist::get(r)?),* })
            }
        }
    };
}

/// `Persist` for a tuple struct: `persist_newtype!(DefId(a))`.
#[macro_export]
macro_rules! persist_newtype {
    ($t:ident ( $($f:ident),* )) => {
        impl $crate::persist::Persist for $t {
            fn put(&self, w: &mut $crate::persist::W) {
                let Self($($f),*) = self;
                $($crate::persist::Persist::put($f, w);)*
            }
            fn get(r: &mut $crate::persist::R) -> Option<Self> {
                Some(Self($({ let _ = stringify!($f); $crate::persist::Persist::get(r)? }),*))
            }
        }
    };
}

/// `Persist` for an enum, every variant listed with names for its fields:
/// `persist_enum!(Sym { Def(a), Ty(a), Len, Named { name, at } })`.
#[macro_export]
macro_rules! persist_enum {
    ($t:ty { $($v:ident $( ( $($a:ident),* ) )? $( { $($f:ident),* } )? ),* $(,)? }) => {
        impl $crate::persist::Persist for $t {
            #[allow(unused_assignments, unused_variables, non_snake_case)]
            fn put(&self, w: &mut $crate::persist::W) {
                // Every variant is listed (a compile error otherwise).
                match self {
                    $(Self::$v { .. } => {})*
                }
                let mut tag = 0u64;
                $(
                    if let Self::$v $( ( $($a),* ) )? $( { $($f),* } )? = self {
                        w.u64(tag);
                        $($($crate::persist::Persist::put($a, w);)*)?
                        $($($crate::persist::Persist::put($f, w);)*)?
                        return;
                    }
                    tag += 1;
                )*
            }
            #[allow(unused_assignments)]
            fn get(r: &mut $crate::persist::R) -> Option<Self> {
                let t = r.u64()?;
                let mut tag = 0u64;
                $(
                    if t == tag {
                        return Some(Self::$v $( ( $({ let _ = stringify!($a); $crate::persist::Persist::get(r)? }),* ) )? $( { $($f: $crate::persist::Persist::get(r)?),* } )?);
                    }
                    tag += 1;
                )*
                None
            }
        }
    };
}

impl Persist for num_bigint::BigInt {
    fn put(&self, w: &mut W) {
        w.bytes(&self.to_signed_bytes_le())
    }
    fn get(r: &mut R) -> Option<num_bigint::BigInt> {
        Some(num_bigint::BigInt::from_signed_bytes_le(r.bytes()?))
    }
}

impl Persist for char {
    fn put(&self, w: &mut W) {
        w.u64(*self as u64)
    }
    fn get(r: &mut R) -> Option<char> {
        char::from_u32(u32::try_from(r.u64()?).ok()?)
    }
}

impl<T: Persist> Persist for std::cell::OnceCell<T> {
    fn put(&self, w: &mut W) {
        match self.get() {
            None => w.u64(0),
            Some(x) => {
                w.u64(1);
                x.put(w)
            }
        }
    }
    fn get(r: &mut R) -> Option<std::cell::OnceCell<T>> {
        let c = std::cell::OnceCell::new();
        if let Some(x) = Option::<T>::get(r)? {
            let _ = c.set(x);
        }
        Some(c)
    }
}

