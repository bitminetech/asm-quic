#!/bin/sh
# Usage: check_conn_free_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY [QEMU]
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
    $2 == "a" && $1 ~ /^(ST_(FIXED|SIZE|CONFIG|DRBG_COUNT|(CONN|STREAM)_(OFF|COUNT)|HEAP_(OFF|SIZE|USED|FREE))|HB_(ORDER|HEADER|NEXT|PREV)|C_(SIZE|SENT|SENT_CAP|USED|TLS|TOKEN|STREAM_HEAD)|S_(SIZE|USED|CONN|NEXT|Q_HEAD|RX_HEAD)|SR_SIZE|QPH_(OFFSET|CAP|COUNT|PN|TIME|INFO)|QUIC_(OK|CFG_SENT))$/ {
        printf "#define %s 0x%s\n", $1, $3
    }
' > "$tmp/quic_conn_free_layout.h"
"$objcopy" --globalize-symbol=quic_stream_free --globalize-symbol=quic_conn_free \
    --globalize-symbol=quic_conn_new --globalize-symbol=quic_history_reserve "$artifact/quic.o" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_conn_free_vectors.c" "$tmp/quic.o" \
    "$artifact"/crypto-*.o -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
