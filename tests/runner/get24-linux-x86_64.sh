#!/bin/sh
# Exercise the exact quic.o helper without exposing it in the shipped library.
# Usage: get24-linux-x86_64.sh <quic.o> <LLVM bin directory>
set -eu
object=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
llvm=$(cd "$2" && pwd)
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
objcopy --globalize-symbol=quic_get24 "$object" "$tmp/quic.o"
"$llvm/clang" --target=x86_64-linux-gnu -c "$root/tests/runner/get24_linux_x86_64.s" -o "$tmp/harness.o"
# The test invokes only this local helper. Other core references are never reached.
"$llvm/ld.lld" --unresolved-symbols=ignore-all -e _start "$tmp/harness.o" "$tmp/quic.o" -o "$tmp/test"
"$tmp/test"
printf 'FUNCTION quic_get24 PASS\n'
