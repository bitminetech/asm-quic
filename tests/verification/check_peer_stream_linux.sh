#!/bin/sh
# Usage: check_peer_stream_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY [QEMU]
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
    $2 == "a" && $1 ~ /^(ST_(FIXED|SIZE|CONFIG|(CONN|STREAM)_(OFF|COUNT))|ERR_(FLOW_CONTROL|FINAL_SIZE|STREAM_LIMIT|STREAM_STATE|INTERNAL)|C_(RX_SEEN|RX_DONE|RX_MAX|LOCAL_OPEN|PEER_OPEN|PEER_MAX|SIZE|GEN|USED|ROLE|P_SD_(LOCAL|REMOTE)|STREAM_HEAD)|S_(SIZE|GEN|USED|CONN|CONN_GEN|NEXT|ID|TAG|FLAGS|RESET_CODE|APP_CODE|RX_SEEN|RX_DONE|RX_FINAL|TX_MAX|RX_MAX)|SF_(TELL_FIN|TELL_OPEN|LOCAL|RESET|TOLD_RESET|TELL_RESET|RESET_SEND|RX_DONE)|QUIC_(OK|BUFFER_TOO_SMALL|CFG_STREAM_DATA))$/ {
        printf "#define %s 0x%s\n", $1, $3
    }
' > "$tmp/quic_peer_stream_layout.h"
"$objcopy" --globalize-symbol=quic_peer_stream --globalize-symbol=quic_on_reset_stream \
    --globalize-symbol=quic_on_max_stream_data --globalize-symbol=quic_on_stop_sending \
    "$artifact/quic.o" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_peer_stream_vectors.c" "$tmp/quic.o" \
    "$artifact"/crypto-*.o -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
