//! Functions' machine code kept across builds (§15.1): a build compiles
//! with Cranelift only the functions whose code changed since the last
//! build of the same program, and takes the rest from
//! `.checkers/code/`.
//!
//! A function's code is kept under the text of the Cranelift function it
//! was compiled from, with every function and data object it refers to
//! numbered by the order it first refers to them (`normalize`): that text
//! holds everything its machine code depends on but which symbols those
//! are, so a function whose callees or literals were renumbered by a
//! change elsewhere is still found. Its relocations are kept by those
//! numbers too, and given the build's own symbols when the code is used.
//! What else code depends on (the machine and Cranelift's settings, `ckc`
//! itself, the options and environment of the build) is the pack's
//! header: a pack whose header differs holds nothing for the build.
//!
//! Keys are compared by their whole text, never by a digest.
//!
//! Disk use is bounded: each program and mode (`release` or not) has one
//! pack, holding exactly the functions of its last build, and each build
//! replaces it. A program's pack is about the size of its code and the
//! text it was compiled from.

use cranelift_codegen::binemit::Reloc;
use cranelift_codegen::ir::{self, ExternalName, KnownSymbol, LibCall, UserExternalName};
use cranelift_codegen::{MachReloc, RelocTarget};
use cranelift_module::{FuncId, ModuleReloc, ModuleRelocTarget};
use std::collections::HashMap;
use std::path::PathBuf;

/// Where a program's pack is, and the header it must have.
pub struct Place {
    pub path: PathBuf,
    pub header: String,
}

/// A function's machine code, its relocations naming what the function
/// refers to by `normalize`'s numbers.
#[derive(Clone)]
pub struct Code {
    pub bytes: Vec<u8>,
    pub align: u64,
    relocs: Vec<Rel>,
}

#[derive(Clone)]
struct Rel {
    offset: u32,
    kind: Reloc,
    target: Target,
    addend: i64,
}

#[derive(Clone)]
enum Target {
    /// The function's `k`th name.
    Name(u32),
    LibCall(LibCall),
    Known(KnownSymbol),
    /// An offset in the function itself.
    Label(u32),
}

/// Number the functions and data objects `func` refers to by the order it
/// first refers to them, keeping their kinds (namespaces): the real names,
/// in that order, are returned. The function's own name is cleared, so
/// its text is the same wherever it is in the program.
pub fn normalize(func: &mut ir::Function) -> Vec<UserExternalName> {
    let names: Vec<UserExternalName> = func.params.user_named_funcs().values().cloned().collect();
    let mut params = ir::function::FunctionParameters::new();
    for (k, n) in names.iter().enumerate() {
        params.ensure_user_func_name(UserExternalName::new(n.namespace, k as u32));
    }
    func.params = params;
    func.name = ir::UserFuncName::default();
    names
}

impl Code {
    /// The code Cranelift compiled for a function `normalize`d.
    pub fn compiled(bytes: Vec<u8>, align: u64, relocs: &[MachReloc]) -> Code {
        let relocs = relocs
            .iter()
            .map(|r| Rel {
                offset: r.offset,
                kind: r.kind,
                addend: r.addend,
                target: match &r.target {
                    RelocTarget::ExternalName(ExternalName::User(k)) => Target::Name(k.as_u32()),
                    RelocTarget::ExternalName(ExternalName::LibCall(c)) => Target::LibCall(*c),
                    RelocTarget::ExternalName(ExternalName::KnownSymbol(s)) => Target::Known(*s),
                    RelocTarget::ExternalName(ExternalName::TestCase(_)) => unreachable!("a test's name in a program"),
                    RelocTarget::Label(l) => Target::Label(l.as_offset()),
                },
            })
            .collect();
        Code { bytes, align, relocs }
    }

    /// The relocations, for the function `me` whose names (`normalize`)
    /// are `names`.
    pub fn relocs(&self, me: FuncId, names: &[UserExternalName]) -> Vec<ModuleReloc> {
        self.relocs
            .iter()
            .map(|r| ModuleReloc {
                offset: r.offset,
                kind: r.kind,
                addend: r.addend,
                name: match &r.target {
                    Target::Name(k) => {
                        let n = &names[*k as usize];
                        ModuleRelocTarget::user(n.namespace, n.index)
                    }
                    Target::LibCall(c) => ModuleRelocTarget::LibCall(*c),
                    Target::Known(s) => ModuleRelocTarget::KnownSymbol(*s),
                    Target::Label(o) => ModuleRelocTarget::FunctionOffset(me, *o),
                },
            })
            .collect()
    }

    fn write(&self, out: &mut Vec<u8>) {
        field(out, self.align.to_string().as_bytes());
        field(out, &self.bytes);
        field(out, self.relocs.len().to_string().as_bytes());
        for r in &self.relocs {
            field(out, r.offset.to_string().as_bytes());
            field(out, reloc_code(r.kind).to_string().as_bytes());
            let t = match &r.target {
                Target::Name(k) => format!("n{k}"),
                Target::LibCall(c) => format!("c{c}"),
                Target::Known(s) => format!("k{s}"),
                Target::Label(o) => format!("l{o}"),
            };
            field(out, t.as_bytes());
            field(out, r.addend.to_string().as_bytes());
        }
    }

    /// Read back what `write` wrote; None if it isn't that.
    fn read(b: &[u8]) -> Option<Code> {
        fn num(f: &[u8]) -> Option<&str> {
            std::str::from_utf8(f).ok()
        }
        let mut at = 0;
        let mut next = || next_field(b, &mut at);
        let align: u64 = num(next()?)?.parse().ok()?;
        let bytes = next()?.to_vec();
        let n: usize = num(next()?)?.parse().ok()?;
        let mut relocs = Vec::with_capacity(n);
        for _ in 0..n {
            let offset: u32 = num(next()?)?.parse().ok()?;
            let kind = *RELOCS.get(num(next()?)?.parse::<usize>().ok()?)?;
            let t = num(next()?)?;
            let (c, rest) = (t.get(..1)?, t.get(1..)?);
            let target = match c {
                "n" => Target::Name(rest.parse().ok()?),
                "c" => Target::LibCall(rest.parse().ok()?),
                "k" => Target::Known(rest.parse().ok()?),
                "l" => Target::Label(rest.parse().ok()?),
                _ => return None,
            };
            let addend: i64 = num(next()?)?.parse().ok()?;
            relocs.push(Rel { offset, kind, target, addend });
        }
        Some(Code { bytes, align, relocs })
    }
}

/// The code of a program's last build, and of this one as it is compiled.
pub struct Pack {
    place: Place,
    /// The last build's pack: keys and their code, as ranges of `old`.
    old: Vec<u8>,
    index: HashMap<u64, Vec<(Span, Span)>>,
    /// This build's pack so far.
    new: Vec<u8>,
    /// Keys in `new`, written once each.
    written: std::collections::HashSet<u64>,
}

/// Where a field's bytes are in a pack.
type Span = std::ops::Range<usize>;

const MAGIC: &[u8] = b"checkers code 1";

fn hash(b: &[u8]) -> u64 {
    use std::hash::Hasher;
    let mut h = std::collections::hash_map::DefaultHasher::new();
    h.write(b);
    h.finish()
}

impl Pack {
    /// The pack at `place`, read if its header is `place.header`.
    pub fn open(place: Place) -> Pack {
        let mut new = Vec::new();
        field(&mut new, MAGIC);
        field(&mut new, place.header.as_bytes());
        let old = std::fs::read(&place.path).unwrap_or_default();
        let mut index: HashMap<u64, Vec<_>> = HashMap::new();
        let mut at = 0;
        if next_field(&old, &mut at) == Some(MAGIC) && next_field(&old, &mut at) == Some(place.header.as_bytes()) {
            while let Some(k) = next_field(&old, &mut at) {
                let kr = at - k.len()..at;
                let Some(v) = next_field(&old, &mut at) else { break };
                let vr = at - v.len()..at;
                index.entry(hash(k)).or_default().push((kr, vr));
            }
        }
        Pack { place, old, index, new, written: Default::default() }
    }

    /// The code kept under `key`, if any.
    pub fn get(&self, key: &str) -> Option<Code> {
        let k = key.as_bytes();
        let (_, v) = self.index.get(&hash(k))?.iter().find(|(kr, _)| &self.old[kr.clone()] == k)?;
        Code::read(&self.old[v.clone()])
    }

    /// Keep `code` under `key` in this build's pack.
    pub fn put(&mut self, key: &str, code: &Code) {
        let h = hash(key.as_bytes());
        // Two functions of one text have one code: kept once. (Two texts
        // of one hash: the second isn't kept, and is compiled next time.)
        if !self.written.insert(h) {
            return;
        }
        field(&mut self.new, key.as_bytes());
        let mut v = Vec::new();
        code.write(&mut v);
        field(&mut self.new, &v);
    }

    /// Replace the program's pack with this build's.
    pub fn save(self) {
        let Some(dir) = self.place.path.parent() else { return };
        if std::fs::create_dir_all(dir).is_err() {
            return;
        }
        // Written whole, then renamed: a reader never sees half of it.
        let tmp = dir.join(format!(".{}", crate::known_cache::unique()));
        if std::fs::write(&tmp, &self.new).is_err() || std::fs::rename(&tmp, &self.place.path).is_err() {
            let _ = std::fs::remove_file(&tmp);
        }
    }
}

/// Appends one field: its length, then its bytes.
fn field(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(b.len().to_string().as_bytes());
    out.push(b':');
    out.extend_from_slice(b);
}

/// The field of `b` at `at`, moving past it.
fn next_field<'a>(b: &'a [u8], at: &mut usize) -> Option<&'a [u8]> {
    let colon = *at + b.get(*at..)?.iter().position(|c| *c == b':')?;
    let len: usize = std::str::from_utf8(&b[*at..colon]).ok()?.parse().ok()?;
    let f = b.get(colon + 1..colon.checked_add(1 + len)?)?;
    *at = colon + 1 + len;
    Some(f)
}

/// Every kind of relocation, by its number in a pack.
const RELOCS: &[Reloc] = &[
    Reloc::Abs4,
    Reloc::Abs8,
    Reloc::X86PCRel4,
    Reloc::X86CallPCRel4,
    Reloc::X86CallPLTRel4,
    Reloc::X86GOTPCRel4,
    Reloc::X86SecRel,
    Reloc::Arm32Call,
    Reloc::Arm64Call,
    Reloc::S390xPCRel32Dbl,
    Reloc::S390xPLTRel32Dbl,
    Reloc::ElfX86_64TlsGd,
    Reloc::MachOX86_64Tlv,
    Reloc::MachOAarch64TlsAdrPage21,
    Reloc::MachOAarch64TlsAdrPageOff12,
    Reloc::Aarch64TlsDescAdrPage21,
    Reloc::Aarch64TlsDescLd64Lo12,
    Reloc::Aarch64TlsDescAddLo12,
    Reloc::Aarch64TlsDescCall,
    Reloc::Aarch64AdrGotPage21,
    Reloc::Aarch64AdrPrelPgHi21,
    Reloc::Aarch64AddAbsLo12Nc,
    Reloc::Aarch64Ld64GotLo12Nc,
    Reloc::RiscvCallPlt,
    Reloc::RiscvTlsGdHi20,
    Reloc::RiscvPCRelLo12I,
    Reloc::RiscvGotHi20,
    Reloc::RiscvPCRelHi20,
    Reloc::S390xTlsGd64,
    Reloc::S390xTlsGdCall,
    Reloc::PulleyPcRel,
    Reloc::PulleyCallIndirectHost,
    Reloc::S390xGOTRel32Dbl,
    Reloc::Aarch64Ldst64AbsLo12Nc,
    Reloc::Aarch64Ldst128AbsLo12Nc,
];

/// A relocation kind's number in `RELOCS`: a match over every kind, so a
/// kind Cranelift adds is a compile error here until it is listed.
fn reloc_code(r: Reloc) -> usize {
    use Reloc::*;
    match r {
        Abs4 => 0,
        Abs8 => 1,
        X86PCRel4 => 2,
        X86CallPCRel4 => 3,
        X86CallPLTRel4 => 4,
        X86GOTPCRel4 => 5,
        X86SecRel => 6,
        Arm32Call => 7,
        Arm64Call => 8,
        S390xPCRel32Dbl => 9,
        S390xPLTRel32Dbl => 10,
        ElfX86_64TlsGd => 11,
        MachOX86_64Tlv => 12,
        MachOAarch64TlsAdrPage21 => 13,
        MachOAarch64TlsAdrPageOff12 => 14,
        Aarch64TlsDescAdrPage21 => 15,
        Aarch64TlsDescLd64Lo12 => 16,
        Aarch64TlsDescAddLo12 => 17,
        Aarch64TlsDescCall => 18,
        Aarch64AdrGotPage21 => 19,
        Aarch64AdrPrelPgHi21 => 20,
        Aarch64AddAbsLo12Nc => 21,
        Aarch64Ld64GotLo12Nc => 22,
        RiscvCallPlt => 23,
        RiscvTlsGdHi20 => 24,
        RiscvPCRelLo12I => 25,
        RiscvGotHi20 => 26,
        RiscvPCRelHi20 => 27,
        S390xTlsGd64 => 28,
        S390xTlsGdCall => 29,
        PulleyPcRel => 30,
        PulleyCallIndirectHost => 31,
        S390xGOTRel32Dbl => 32,
        Aarch64Ldst64AbsLo12Nc => 33,
        Aarch64Ldst128AbsLo12Nc => 34,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reloc_codes_name_their_kinds() {
        for (k, r) in RELOCS.iter().enumerate() {
            assert_eq!(reloc_code(*r), k, "{r:?}");
        }
    }
}
