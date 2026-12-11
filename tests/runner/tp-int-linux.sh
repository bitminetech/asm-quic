#!/bin/sh
# Run independent boundary vectors against a Linux quic.o, natively or in QEMU.
# Usage: tp-int-linux.sh ISA OBJECT LLVM_BIN OBJCOPY [QEMU]
set -eu
isa=$1
object=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
llvm=$3
objcopy=$4
qemu=${5-}
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
case $isa in
  x86_64)
    target=x86_64-linux-gnu
    printf '.globl _start\n_start:\n call run\n mov %%eax, %%edi\n mov $60, %%eax\n syscall\n' > "$tmp/start.s" ;;
  arm64)
    target=aarch64-linux-gnu
    printf '.globl _start\n_start:\n bl run\n mov x8, #93\n svc #0\n' > "$tmp/start.s" ;;
  riscv64)
    target=riscv64-linux-gnu
    printf '.globl _start\n_start:\n call run\n li a7, 93\n ecall\n' > "$tmp/start.s" ;;
  *) echo "unsupported ISA: $isa" >&2; exit 2 ;;
esac
python3 "$root/tests/generator/tp_int.py" > "$tmp/tp_int_vectors.h"
"$objcopy" --globalize-symbol=quic_tp_int "$object" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -fno-builtin -ffreestanding -nostdlib -static \
  -I"$tmp" -fuse-ld=lld -Wl,--unresolved-symbols=ignore-all -Wl,-e,_start \
  "$tmp/start.s" "$root/tests/runner/tp_int_linux.c" "$tmp/quic.o" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
