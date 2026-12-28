//! A diagnostic's text: its wording, with each name in it marked as what
//! it names (`Marked`), so that filing the diagnostic (`Elab::finish`) can
//! tell apart two of one name and leave out another package's private ones
//! (SPEC §6 rules 8 and 9).
//!
//! A `Text` is made from what says what it names: `text!` for wording, and
//! for a name `mark` (`Elab::named_def` and the others), `written`,
//! `local_named`, `field_named`, `module_named`; `show_marked` for a type
//! or a term; `verbatim` for what is shown as it is (a path, an error of the
//! operating system's). There is no way from a `String` or a
//! `&str`: a diagnostic that gives a name as it is doesn't compile.

use super::{articles, unmark, Marked};
use std::fmt;

#[path = "../../macros/src/marked.rs"]
mod marked;

/// See the module's description. Its characters (`Deref`) are the shown
/// ones with the marks among them.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Text(String);

impl Text {
    pub fn new() -> Text {
        Text::default()
    }

    /// Text whose names the printer has marked, or a name just marked.
    pub(super) fn with_marks(s: String) -> Text {
        Text(s)
    }

    /// What `text!` writes: wording with only `Shown` values put in.
    pub fn written(args: fmt::Arguments) -> Text {
        Text(args.to_string())
    }

    /// The text of a diagnostic filed before, with its names already as
    /// its module refers to them: kept on disk (`verify::remember`).
    pub fn filed(s: String) -> Text {
        Text(s)
    }

    /// `source`, a type or an expression as written, each name in it
    /// (`words`) given as `name` marks it: as it is written when `name`
    /// knows it as nothing (a qualifier, a name nothing declares).
    pub fn quoted(source: &str, name: &mut dyn FnMut(&Word) -> Option<Text>) -> Text {
        let mut out = String::with_capacity(source.len());
        let mut done = 0;
        for w in words(source) {
            out.push_str(&source[done..w.start]);
            match name(&w) {
                Some(t) => out.push_str(&t.0),
                None => out.push_str(w.name),
            }
            done = w.start + w.name.len();
        }
        out.push_str(&source[done..]);
        Text(out)
    }

    /// The part of the text in `range`, of its characters with the marks.
    pub fn part(&self, range: impl std::slice::SliceIndex<str, Output = str>) -> Text {
        Text(self.0[range].to_string())
    }

    pub fn push(&mut self, t: &Text) {
        self.0.push_str(&t.0);
    }

    /// `texts` with `between` between each two.
    pub fn join<T: std::borrow::Borrow<Text>>(texts: impl IntoIterator<Item = T>, between: &Text) -> Text {
        let mut out = Text::new();
        for (i, t) in texts.into_iter().enumerate() {
            if i > 0 {
                out.push(between);
            }
            out.push(t.borrow());
        }
        out
    }

    /// The text with each name marked in it as `name` gives it.
    pub fn renamed(&self, name: &mut dyn FnMut(Marked, &str) -> Text) -> Text {
        Text(unmark(&self.0, &mut |m, n| name(m, n).0))
    }

    /// The text as shown: each name marked in it by the name `name` gives
    /// it. Only what files a diagnostic does this to one.
    pub fn shown_with(&self, name: &mut dyn FnMut(Marked, &str) -> String) -> Text {
        Text(articles(&unmark(&self.0, name)))
    }

    /// The text as shown when no two of its names need telling apart.
    pub fn plain(&self) -> String {
        super::plain(&self.0)
    }
}

/// `texts.joined(" and ")`: the texts with the phrase between each two.
pub trait Joined {
    fn joined(&self, between: &'static str) -> Text;
}

impl Joined for [Text] {
    fn joined(&self, between: &'static str) -> Text {
        Text::join(self, &wording(between))
    }
}

impl std::ops::Deref for Text {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

impl std::ops::AddAssign for Text {
    fn add_assign(&mut self, t: Text) {
        self.push(&t);
    }
}

impl crate::persist::Persist for Text {
    fn put(&self, w: &mut crate::persist::W) {
        self.0.put(w)
    }
    fn get(r: &mut crate::persist::R) -> Option<Text> {
        String::get(r).map(Text)
    }
}

/// What `text!` puts in a text: a text, whose names are marked, or what
/// can't be a name.
#[diagnostic::on_unimplemented(
    message = "a diagnostic's text can't have a `{Self}` put in: a name in it would have no mark",
    label = "not a `Text`",
    note = "a declaration is named by `Elab::named_def`, `named_ty`, `named_con` or `named_sym`; a type or term by `show_val` or `show_marked`; a name as written by `written`, `Elab::src_marked` or `mark_written`; a local by `local_named`, a field by `field_named`, a module by `module_named`; what is no name of the program's by `verbatim`"
)]
pub trait Shown {
    fn put(&self, f: &mut fmt::Formatter) -> fmt::Result;
}

impl Shown for Text {
    fn put(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl<T: Shown + ?Sized> Shown for &T {
    fn put(&self, f: &mut fmt::Formatter) -> fmt::Result {
        (**self).put(f)
    }
}
macro_rules! no_names {
    ($($t:ty)*) => { $(impl Shown for $t {
        fn put(&self, f: &mut fmt::Formatter) -> fmt::Result {
            fmt::Display::fmt(self, f)
        }
    })* };
}
no_names!(usize u8 u16 u32 u64 u128 isize i8 i16 i32 i64 i128 num_bigint::BigInt crate::syntax::token::Kw crate::syntax::token::Op);

/// Plain characters are never `Shown`, so a name can't be put in without a mark:
/// this doesn't compile if one of these is (each call has two candidates).
const _: fn() = || {
    trait NotShown<A> {
        fn check() {}
    }
    impl<T: ?Sized> NotShown<()> for T {}
    struct Is;
    impl<T: ?Sized + Shown> NotShown<Is> for T {}
    <String as NotShown<_>>::check();
    <str as NotShown<_>>::check();
    <char as NotShown<_>>::check();
    <super::Name as NotShown<_>>::check();
    <std::borrow::Cow<str> as NotShown<_>>::check();
};

/// A phrase chosen among several, as it is written in the compiler's source:
/// its names marked as `text!` marks its wording's.
pub fn wording(phrase: &'static str) -> Text {
    Text(marked::marked(phrase, &[]))
}

/// A value `text!` puts in. Only here does a `Text` have a `Display`: any
/// other `format!` would print its marks, so it takes `Text::plain`.
pub struct Put<'a, T: ?Sized>(&'a T);

impl<T: Shown + ?Sized> fmt::Display for Put<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.0.put(f)
    }
}

pub fn shown<T: Shown + ?Sized>(t: &T) -> Put<'_, T> {
    Put(t)
}

/// A name in a text as written, and whether it is a qualifier (`b` in
/// `b.T`).
pub struct Word<'a> {
    pub name: &'a str,
    pub qualifier: bool,
    start: usize,
}

/// The names in `text`, a type or an expression as written: neither a
/// name already marked, a field (`x.f`, `T.f`: after a `.`), nor words
/// inside string or character literals.
pub fn words(text: &str) -> Vec<Word<'_>> {
    let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    let chars: Vec<(usize, char)> = text.char_indices().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i].1;
        // A name marked already.
        if c == '\u{1}' {
            while i < chars.len() && chars[i].1 != '\u{3}' {
                i += 1;
            }
            i += 1;
            continue;
        }
        // A literal.
        if c == '"' || (c == '\'' && (i == 0 || !ident(chars[i - 1].1))) {
            let mut j = i + 1;
            while j < chars.len() && chars[j].1 != c {
                j += if chars[j].1 == '\\' { 2 } else { 1 };
            }
            i = j + 1;
            continue;
        }
        if !(c.is_alphabetic() || c == '_') || (i > 0 && (ident(chars[i - 1].1) || chars[i - 1].1 == '.')) {
            i += 1;
            continue;
        }
        let mut j = i;
        while j < chars.len() && ident(chars[j].1) {
            j += 1;
        }
        let end = chars.get(j).map_or(text.len(), |x| x.0);
        let qualifier = chars.get(j).is_some_and(|x| x.1 == '.') && chars.get(j + 1).is_some_and(|x| x.1.is_alphabetic() || x.1 == '_');
        out.push(Word { name: &text[chars[i].0..end], qualifier, start: chars[i].0 });
        i = j;
    }
    out
}
