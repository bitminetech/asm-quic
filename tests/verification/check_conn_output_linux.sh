#!/bin/sh
# Usage: check_conn_output_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY [QEMU]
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
    $2 == "a" && $1 ~ /^(ST_(SIZE|NOW|STREAM_OFF|HEAP_(OFF|SIZE|FREE|USED))|SC_ACTIONS|HB_(ORDER|HEADER)|MAX_DATAGRAM|C_(STATE|ROLE|SPACES|SENT(_CAP|_COUNT)?|RTT_FIRST|FLAGS|CWND|IN_FLIGHT|STREAM_HEAD|RETIRE_SEQ|TX_MAX|TX_BYTES|RX_BYTES|LOSS_AT)|CS_(ACTIVE|HANDSHAKE)|CF_(PING|CWND_UNDERUSED|VALIDATED)|SP_(SIZE|FLAGS|LOSS_TIME|ACK_AT|CTX_LEN|CTX_SENT)|SPF_(TX|PROBE|DISCARDED)|SR_SIZE|S_(NEXT|ID|WRITTEN|TX_MAX)|QPH_(OFFSET|CAP|ENTRY_SIZE)|QUIC_(SCRATCH_SIZE|ACTION_SEND|ACT_(KIND|COUNT)|BL_(SIZE|OFFSET|COUNT|FIXED)))$/ {
        printf "#define %s 0x%s\n", $1, $3
    }
' > "$tmp/quic_conn_output_layout.h"
"$objcopy" --globalize-symbol=quic_conn_output "$artifact/quic.o" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_conn_output_vectors.c" "$tmp/quic.o" \
    "$artifact"/crypto-*.o -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
