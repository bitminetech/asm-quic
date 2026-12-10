#!/bin/sh
# Usage: vput-linux.sh ISA OBJECT LLVM_BIN OBJCOPY [QEMU]
set -eu
isa=$1
object=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
llvm=$(cd "$3" && pwd)
objcopy=$4
qemu=${5:-}
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
case "$isa" in
  x86_64) target=x86_64-linux-gnu ;;
  arm64) target=aarch64-linux-gnu ;;
  riscv64) target=riscv64-linux-gnu ;;
  *) echo "unsupported ISA: $isa" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
"$objcopy" --globalize-symbol=quic_vput "$object" "$tmp/quic.o"
"$llvm/clang" --target="$target" -ffreestanding -fno-builtin -fno-stack-protector -fno-pie -O2 \
  -c "$root/tests/runner/vput_linux.c" -o "$tmp/vectors.o"
"$llvm/clang" --target="$target" -c "$root/tests/runner/vput_linux_start.S" -o "$tmp/start.o"
"$llvm/ld.lld" --unresolved-symbols=ignore-all -e _start \
  "$tmp/start.o" "$tmp/vectors.o" "$tmp/quic.o" -o "$tmp/test"
if [ -n "$qemu" ]; then
  "$qemu" "$tmp/test"
else
  "$tmp/test"
fi
