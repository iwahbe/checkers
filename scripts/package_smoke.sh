#!/bin/sh
# Tries the package in DIR (laid out by scripts/package.sh) on its own: in
# a new directory, with an environment holding only HOME and a PATH of the
# package's bin/ and the system's directories (for the C compiler that
# links programs), it builds and runs a program with `checkers run` and runs
# a module's tests with `checkers test`. Nothing of the source tree is
# reachable: no `target/`, no `stdlib/`, no CHECKERS_* variables.
#
# usage: scripts/package_smoke.sh DIR
set -eu
if [ $# -ne 1 ]; then
    echo "usage: $0 DIR" >&2
    exit 2
fi
pkg=$(cd "$1" && pwd)
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$root/examples/wc.ck" "$work/"
printf 'one two\nthree\n' > "$work/words.txt"
cd "$work"

# Runs a command of the package's, in the environment described above.
packaged() {
    env -i HOME="$work" PATH="$pkg/bin:/usr/bin:/bin" "$@"
}

# Runs the package's `checkers` with the arguments after the first, and
# fails unless its standard output is the first.
expect() {
    want=$1
    shift
    echo "\$ checkers $*"
    got=$(packaged checkers "$@") || {
        echo "$0: \`checkers $*\` failed" >&2
        exit 1
    }
    printf '%s\n' "$got"
    if [ "$got" != "$want" ]; then
        printf '%s: `checkers %s` printed the above, not:\n%s\n' "$0" "$*" "$want" >&2
        exit 1
    fi
}

expect "2 3 14 words.txt" run wc.ck words.txt
expect "ok    wc.ck: counts_a_file
1 passed, 0 failed" test wc.ck
