#!/bin/sh
# Run RFC 9001 lane vectors against the leaf in a built Linux quic.o.
# Usage: mask-header-linux.sh ISA OBJECT LLVM_BIN OBJCOPY [QEMU]
set -eu
isa=$1
object=$2
llvm=$3
objcopy=$4
qemu=${5-}
runner=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT HUP INT TERM

case $isa in
  x86_64)
    target=x86_64-linux-gnu
    printf '.globl _start\n_start:\n call run\n mov %%eax, %%edi\n mov $60, %%eax\n syscall\n' > "$temp/start.s" ;;
  arm64)
    target=aarch64-linux-gnu
    printf '.globl _start\n_start:\n bl run\n mov x8, #93\n svc #0\n' > "$temp/start.s" ;;
  riscv64)
    target=riscv64-linux-gnu
    printf '.globl _start\n_start:\n call run\n li a7, 93\n ecall\n' > "$temp/start.s" ;;
  *) echo "unsupported ISA: $isa" >&2; exit 2 ;;
esac

"$objcopy" --globalize-symbol=quic_mask_header "$object" "$temp/quic.o"
"$llvm/clang" --target="$target" -O2 -fno-builtin -ffreestanding -nostdlib -static \
  -fuse-ld=lld -Wl,--unresolved-symbols=ignore-all -Wl,-e,_start \
  "$temp/start.s" "$runner/mask_header_linux.c" "$temp/quic.o" -o "$temp/test"
${qemu:+"$qemu"} "$temp/test"
echo "PASS $isa quic_mask_header (262144 lane vectors)"
