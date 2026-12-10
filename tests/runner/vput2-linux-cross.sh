#!/bin/sh
# Run the actual local helper under QEMU for each cross-target Linux ISA.
# Usage: vput2-linux-cross.sh ISA object LLVM_BIN OBJCOPY QEMU
set -eu
isa=$1
object=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
llvm=$(cd "$3" && pwd)
objcopy=$4
qemu=$5
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
case "$isa" in
  arm64) target=aarch64-linux-gnu ;;
  riscv64) target=riscv64-linux-gnu ;;
  *) echo "unsupported ISA: $isa" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
"$objcopy" --globalize-symbol=quic_vput2 "$object" "$tmp/quic.o"
"$llvm/clang" --target="$target" -c "$root/tests/runner/vput2_linux_$isa.s" -o "$tmp/harness.o"
"$llvm/ld.lld" --unresolved-symbols=ignore-all -e _start "$tmp/harness.o" "$tmp/quic.o" -o "$tmp/test"
"$qemu" "$tmp/test"
