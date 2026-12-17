#!/bin/sh
# Lays out a release package of Checkers in DIR, which must not exist yet:
#
#   bin/ckc                         the compiler
#   bin/checkers                    the build tool, which finds `ckc` beside it
#   lib/checkers/std/               the standard library
#   lib/checkers/libcheckers_rt.a   the runtime library built with `ckc`
#   README.md, SPEC.md
#
# `ckc` finds the standard library and the runtime library in
# ../lib/checkers from its own directory (SPEC §14, §16.1, site/install.md).
# The release workflow (.github/workflows/release.yml) and tests/package.rs
# both lay out the package with this script, then try it with
# scripts/package_smoke.sh.
#
# usage: scripts/package.sh DIR CKC CHECKERS RUNTIME_LIBRARY
set -eu
if [ $# -ne 4 ]; then
    echo "usage: $0 DIR CKC CHECKERS RUNTIME_LIBRARY" >&2
    exit 2
fi
d=$1
root=$(cd "$(dirname "$0")/.." && pwd)
if [ -e "$d" ]; then
    echo "$0: $d already exists" >&2
    exit 1
fi
mkdir -p "$d/bin" "$d/lib/checkers"
cp "$2" "$d/bin/ckc"
cp "$3" "$d/bin/checkers"
cp -R "$root/stdlib" "$d/lib/checkers/std"
cp "$4" "$d/lib/checkers/libcheckers_rt.a"
cp "$root/README.md" "$root/SPEC.md" "$d/"
