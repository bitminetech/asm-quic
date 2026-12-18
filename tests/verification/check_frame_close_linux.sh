#!/bin/sh
# Usage: check_frame_close_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY [QEMU]
set -eu
isa=$1
artifact=$2
llvm=$3
objcopy=$4
qemu=${5-}
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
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
  *) echo "Unsupported ISA $isa" >&2; exit 2 ;;
esac
"$llvm/llvm-nm" -P "$artifact/quic.o" | awk '
    $2 == "a" && $1 ~ /^(C_(SIZE|STATE|ERROR|REASON|FLAGS|RTT_SMOOTH|RTT_VAR|P_ACK_DELAY|PTO_COUNT|CLOSE_AT|LOSS_AT|PING_AT)|CF_(GONE|CLOSE_FRAME)|CS_(CLOSING|DRAINING)|QUIC_ERR_PEER)$/ {
        printf "#define %s 0x%s\n", $1, $3
    }
' > "$tmp/quic_frame_close_layout.h"
"$objcopy" --globalize-symbol=quic_frame_close "$artifact/quic.o" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_frame_close_vectors.c" "$tmp/quic.o" \
    "$artifact"/crypto-*.o -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
