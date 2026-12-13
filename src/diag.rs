//! Diagnostics: errors and warnings with source spans, rendered rustc-style.

use crate::source::{SourceFile, Span};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

/// Another place a diagnostic concerns, shown with its own source line,
/// dashes under it and its text.
#[derive(Clone, Debug)]
pub struct Label {
    /// The module it is in, when not the diagnostic's own.
    pub module: Option<String>,
    pub span: Span,
    pub text: String,
    /// Its file, when not the diagnostic's own: set when the diagnostic is
    /// filed (`Elab::finish`).
    pub file: Option<Arc<SourceFile>>,
}

#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub severity: Severity,
    /// Stable code such as `W001` (warnings) or `E0100` (errors).
    pub code: &'static str,
    pub message: String,
    pub span: Span,
    /// Short text printed under the caret line.
    pub label: Option<String>,
    pub help: Option<String>,
    /// Extra facts, printed as `= note: …` before the help line.
    pub notes: Vec<String>,
    /// Other places it concerns, each with its text, shown with the first
    /// in source order.
    pub secondary: Vec<Label>,
}

impl Diagnostic {
    pub fn error(code: &'static str, message: impl Into<String>, span: Span) -> Diagnostic {
        Diagnostic { severity: Severity::Error, code, message: message.into(), span, label: None, help: None, notes: Vec::new(), secondary: Vec::new() }
    }

    pub fn warning(code: &'static str, message: impl Into<String>, span: Span) -> Diagnostic {
        Diagnostic { severity: Severity::Warning, code, message: message.into(), span, label: None, help: None, notes: Vec::new(), secondary: Vec::new() }
    }

    pub fn with_label(mut self, label: impl Into<String>) -> Diagnostic {
        self.label = Some(label.into());
        self
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Diagnostic {
        self.notes.push(note.into());
        self
    }

    /// Each note given, if any.
    pub fn with_notes(mut self, notes: impl IntoIterator<Item = String>) -> Diagnostic {
        self.notes.extend(notes);
        self
    }

    /// Another place it concerns, in its own module, labelled.
    pub fn with_secondary(mut self, span: Span, text: impl Into<String>) -> Diagnostic {
        self.secondary.push(Label { module: None, span, text: text.into(), file: None });
        self
    }

    /// Another place it concerns, in module `module` (perhaps another
    /// file), labelled.
    pub fn with_secondary_in(mut self, module: impl Into<String>, span: Span, text: impl Into<String>) -> Diagnostic {
        self.secondary.push(Label { module: Some(module.into()), span, text: text.into(), file: None });
        self
    }

    pub fn with_help(mut self, help: impl Into<String>) -> Diagnostic {
        self.help = Some(help.into());
        self
    }

    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }

    /// Render one diagnostic against its source file.
    ///
    /// ```text
    /// error[E0450]: cannot prove `r < 10`, the postcondition of `by_post`
    ///   --> alias_chain.ck:19:17
    ///    |
    /// 19 | fn by_post x -> r : x~Int, x > 3, r~Mid
    ///    |                 ^ promised here
    /// 20 |     x
    ///    |     - the value returned
    /// ```
    ///
    /// Its places in `file` are shown together, in source order: carets
    /// under its span, dashes under the others. Places in other files
    /// follow, each file under a `:::` line. A place in another file not
    /// yet known (the diagnostic isn't filed) is left out.
    pub fn render(&self, file: &SourceFile) -> String {
        let kind = match self.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
        // The places in each file: this one first, then others in the
        // order their first place was given.
        let mut here = vec![Mark { span: self.span, text: self.label.as_deref(), primary: true }];
        let mut elsewhere: Vec<(&SourceFile, Vec<Mark>)> = Vec::new();
        for l in &self.secondary {
            let mark = Mark { span: l.span, text: Some(&l.text), primary: false };
            match (&l.module, &l.file) {
                (None, _) => here.push(mark),
                (Some(_), Some(f)) => match elsewhere.iter_mut().find(|(g, _)| std::ptr::eq(*g, &**f) || g.name == f.name) {
                    Some((_, ms)) => ms.push(mark),
                    None => elsewhere.push((f, vec![mark])),
                },
                (Some(_), None) => {}
            }
        }
        let last = |f: &SourceFile, ms: &[Mark]| ms.iter().map(|m| f.line_col(m.span.start).0).max().unwrap_or(0);
        let widest = elsewhere.iter().map(|(f, ms)| last(f, ms)).fold(last(file, &here), usize::max);
        let gutter = widest.to_string().len();
        let pad = " ".repeat(gutter);

        let (line, col) = file.line_col(self.span.start);
        let mut out = format!("{kind}[{}]: {}\n", self.code, self.message);
        out += &format!("{pad}--> {}:{line}:{col}\n", file.name);
        out += &format!("{pad} |\n");
        out += &snippet(file, &mut here, gutter);
        for (f, mut ms) in elsewhere {
            ms.sort_by_key(|m| (m.span.start, m.span.end));
            let (line, col) = f.line_col(ms[0].span.start);
            out += &format!("{pad}::: {}:{line}:{col}\n", f.name);
            out += &format!("{pad} |\n");
            out += &snippet(f, &mut ms, gutter);
        }
        // A note's further lines (a predicate in full) line up after `note: `.
        let more = format!("\n{pad}         ");
        for n in &self.notes {
            out += &format!("{pad} = note: {}\n", n.replace('\n', &more));
        }
        if let Some(help) = &self.help {
            out += &format!("{pad} = help: {help}\n");
        }
        out
    }
}

/// A place to show in a snippet: carets under the diagnostic's own span,
/// dashes under another's.
struct Mark<'a> {
    span: Span,
    text: Option<&'a str>,
    primary: bool,
}

/// The lines of `file` that `marks` are on, in order, numbered in a gutter
/// `gutter` wide, each followed by a row for each place on it (left to
/// right): carets or dashes under it (to the line's end, if it goes on) and
/// its text. A line between two shown is shown too; more are elided as
/// `...`.
fn snippet(file: &SourceFile, marks: &mut [Mark], gutter: usize) -> String {
    marks.sort_by_key(|m| {
        let (line, col) = file.line_col(m.span.start);
        (line, col, !m.primary)
    });
    let pad = " ".repeat(gutter);
    let mut out = String::new();
    let mut prev: Option<usize> = None;
    for m in marks.iter() {
        let (line, col) = file.line_col(m.span.start);
        let (end_line, end_col) = file.line_col(m.span.end);
        let text = file.line_text(line);
        if prev != Some(line) {
            match prev {
                Some(p) if line == p + 2 => out += &format!("{:>gutter$} | {}\n", p + 1, file.line_text(p + 1)),
                Some(p) if line > p + 2 => out += "...\n",
                _ => {}
            }
            out += &format!("{line:>gutter$} | {text}\n");
            prev = Some(line);
        }
        let width = if end_line == line {
            end_col.saturating_sub(col).max(1)
        } else {
            text.chars().count().saturating_sub(col - 1).max(1)
        };
        let lead: String = text
            .chars()
            .take(col - 1)
            .map(|c| if c == '\t' { '\t' } else { ' ' })
            .collect();
        let under = if m.primary { "^" } else { "-" };
        out += &format!("{pad} | {lead}{}", under.repeat(width));
        if let Some(t) = m.text {
            out += &format!(" {t}");
        }
        out += "\n";
    }
    out
}

/// Render all diagnostics, in source order, separated by blank lines.
pub fn render_all(file: &SourceFile, diags: &[Diagnostic]) -> String {
    let mut sorted: Vec<&Diagnostic> = diags.iter().collect();
    sorted.sort_by_key(|d| (d.span.start, d.span.end));
    sorted.iter().map(|d| d.render(file)).collect::<Vec<_>>().join("\n")
}

mod kept {
    use super::*;
    use crate::{persist_enum, persist_struct};
    persist_enum!(Severity { Error, Warning });
    persist_struct!(Label { module, span, text, file });
    persist_struct!(Diagnostic { severity, code, message, span, label, help, notes, secondary });
}
