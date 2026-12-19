#!/bin/sh
# Usage: check_tp_write_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY [QEMU]
set -eu
isa=$1
artifact=$2
llvm=$3
objcopy=$4
qemu=${5-}
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
# Set TP_WRITE_REFERENCE to the header emitted by QuicTPWriteReferenceVectors.lean.
set --
if [ -n "${TP_WRITE_REFERENCE:-}" ]; then
    set -- -include "$TP_WRITE_REFERENCE"
fi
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
  *) echo "Unsupported ISA $isa" >&2; exit 2 ;;
esac
if [ "$objcopy" = --linked-core ]; then
    test -n "${TP_WRITE_REFERENCE:-}"
    set -- "$@" "$artifact/core.s"
else
    "$objcopy" --globalize-symbol=quic_tp_write "$artifact/quic.o" "$tmp/quic.o"
    set -- "$@" "$tmp/quic.o" "$artifact"/crypto-*.o
fi
"$llvm/clang" "$@" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_tp_write_vectors.c" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
