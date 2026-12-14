#!/bin/sh
# Exercise the helper in the actual built object, without exporting it in the library.
set -eu
object=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
llvm=$(cd "$2" && pwd)
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
objcopy --globalize-symbol=quic_put16 "$object" "$tmp/quic.o"
"$llvm/clang" --target=x86_64-linux-gnu -c "$root/tests/runner/put16_linux_x86_64.s" -o "$tmp/harness.o"
"$llvm/ld.lld" --unresolved-symbols=ignore-all -e _start "$tmp/harness.o" "$tmp/quic.o" -o "$tmp/test"
"$tmp/test"
printf 'FUNCTION quic_put16 PASS\n'
