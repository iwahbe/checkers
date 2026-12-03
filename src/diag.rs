//! Diagnostics: errors and warnings with source spans, rendered rustc-style.

use crate::source::{SourceFile, Span};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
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
    /// Other places it concerns, each with its label, shown after the
    /// first: in its file, or in the other file given.
    pub secondary: Vec<(Span, String, Option<Arc<Elsewhere>>)>,
}

/// A file other than a diagnostic's, where a secondary label is.
pub struct Elsewhere {
    pub file: SourceFile,
    /// The path tools are given for it (`--json`).
    pub path: String,
}

impl std::fmt::Debug for Elsewhere {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Elsewhere({})", self.path)
    }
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

    /// Another place it concerns, labelled.
    pub fn with_secondary(mut self, span: Span, label: impl Into<String>) -> Diagnostic {
        self.secondary.push((span, label.into(), None));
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
    /// warning[W001]: type name `json` should be UpperCamelCase
    ///  --> json.ck:3:6
    ///   |
    /// 3 | enum json
    ///   |      ^^^^ rename to `Json`
    /// ```
    pub fn render(&self, file: &SourceFile) -> String {
        let kind = match self.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
        let (line, col) = file.line_col(self.span.start);
        // Those in this file first, then each other file's.
        let mut others: Vec<(&SourceFile, Span, &str)> =
            self.secondary.iter().map(|(s, l, e)| (e.as_ref().map_or(file, |e| &e.file), *s, l.as_str())).collect();
        others.sort_by_key(|(f, s, _)| (!std::ptr::eq(*f, file), f.name.clone(), s.start, s.end));
        let last = others.iter().map(|(f, s, _)| f.line_col(s.start).0).fold(line, usize::max);
        let gutter = last.to_string().len();
        let pad = " ".repeat(gutter);

        let mut out = format!("{kind}[{}]: {}\n", self.code, self.message);
        out += &format!("{pad}--> {}:{line}:{col}\n", file.name);
        out += &format!("{pad} |\n");
        out += &snippet(file, self.span, self.label.as_deref(), gutter);
        for (f, span, label) in others {
            let (line, col) = f.line_col(span.start);
            out += &format!("{pad}::: {}:{line}:{col}\n", f.name);
            out += &format!("{pad} |\n");
            out += &snippet(f, span, Some(label), gutter);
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

/// A span's first line, numbered in a gutter `gutter` wide, with carets
/// under the span (to the line's end, if the span goes on) and the label.
fn snippet(file: &SourceFile, span: Span, label: Option<&str>, gutter: usize) -> String {
    let (line, col) = file.line_col(span.start);
    let (end_line, end_col) = file.line_col(span.end);
    let text = file.line_text(line);
    let pad = " ".repeat(gutter);
    let mut out = format!("{line:>gutter$} | {text}\n");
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
    out += &format!("{pad} | {lead}{}", "^".repeat(width));
    if let Some(label) = label {
        out += &format!(" {label}");
    }
    out += "\n";
    out
}

/// Render all diagnostics, in source order, separated by blank lines.
pub fn render_all(file: &SourceFile, diags: &[Diagnostic]) -> String {
    let mut sorted: Vec<&Diagnostic> = diags.iter().collect();
    sorted.sort_by_key(|d| (d.span.start, d.span.end));
    sorted.iter().map(|d| d.render(file)).collect::<Vec<_>>().join("\n")
}
