#!/bin/sh
# Usage: check_on_stream_write_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY [QEMU]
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
    $2 == "a" && $1 ~ /^(ST_(HEAP_(OFF|SIZE|USED|FREE)|FIXED|SIZE|CONFIG|(CONN|STREAM)_(OFF|COUNT))|C_(SIZE|GEN|STREAM_HEAD)|S_(SIZE|GEN|CONN|CONN_GEN|NEXT|Q_(HEAD|TAIL|BASE)|WRITTEN|ACKED|SENT|FLAGS|APP_CODE|NLOST|RX_FINAL)|SF_(LOCAL|FIN_WANT|RESET|RESET_SEND|STOP_SEND|TOLD_RESET|TELL_RESET|TELL_FIN|RX_DONE)|HB_(ORDER|HEADER|NEXT|PREV)|Q_(NEXT|LEN|DATA)|QUIC_(EVENT_STREAM_WRITE|EV_WRITE_DATA|OK|CFG_STREAM_QUEUE))$/ {
        printf "#define %s 0x%s\n", $1, $3
    }
' > "$tmp/quic_on_stream_write_layout.h"
"$objcopy" --globalize-symbol=quic_on_stream_write "$artifact/quic.o" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_on_stream_write_vectors.c" "$tmp/quic.o" \
    "$artifact"/crypto-*.o -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
