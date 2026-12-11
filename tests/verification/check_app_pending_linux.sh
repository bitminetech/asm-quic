#!/bin/sh
# Usage: check_app_pending_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY [QEMU]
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
  *) exit 2 ;;
esac
"$llvm/llvm-nm" -P "$artifact/quic.o" | awk '
    $2 == "a" && $1 ~ /^(ST_STREAM_OFF|C_(STATE|FLAGS|SPACES|RETIRE_SEQ|TX_SENT|TX_MAX|STREAM_HEAD)|CS_(ACTIVE|HANDSHAKE|CLOSING)|CF_(DONE_FRAME|MAX_DATA|MAX_STREAMS|PING|CHALLENGE)|SP_(SIZE|FLAGS)|SPF_(TX|DISCARDED|PROBE)|SPACE_APP|S_(SIZE|NEXT|ID|FLAGS|NLOST|SENT|WRITTEN|TX_MAX)|SF_(RESET_SEND|STOP_SEND|MSD|RX_DONE|RESET|FIN_LOST|FIN_WANT|FIN_SENT))$/ {
        printf "#define %s 0x%s\n", $1, $3
    }
' > "$tmp/quic_app_pending_layout.h"
"$objcopy" --globalize-symbol=quic_app_pending "$artifact/quic.o" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_app_pending_vectors.c" "$tmp/quic.o" \
    "$artifact"/crypto-*.o -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
