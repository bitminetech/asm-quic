#!/bin/sh
# Exercise the local helper from the actual Linux x86-64 object.
set -eu
object=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
llvm=$(cd "$2" && pwd)
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
objcopy --globalize-symbol=quic_vlen "$object" "$tmp/quic.o"
"$llvm/clang" --target=x86_64-linux-gnu -c "$root/tests/runner/vlen_linux_x86_64.s" -o "$tmp/harness.o"
"$llvm/ld.lld" --unresolved-symbols=ignore-all -e _start "$tmp/harness.o" "$tmp/quic.o" -o "$tmp/test"
"$tmp/test"
