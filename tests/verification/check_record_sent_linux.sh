#!/bin/sh
# Usage: check_record_sent_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY [QEMU]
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
    $2 == "a" && $1 ~ /^(ST_(NOW|FIXED|SIZE|CONN_(OFF|COUNT))|C_(SIZE|ROLE|STATE|SENT|SENT_(HEAD|COUNT|CAP)|IN_FLIGHT|SPACES|FLAGS|RTT_(SMOOTH|VAR)|P_ACK_DELAY|LOSS_AT|PTO_COUNT|RX_BYTES|TX_BYTES)|CF_(CONFIRMED|VALIDATED)|CS_ACTIVE|SP_(SIZE|LOSS_TIME|LAST_ELICIT|ELICIT|LARGEST_ACKED)|SR_(INFO|SIZE|FRAMES|PN|TIME|MAX_FRAMES)|SRF_(LIVE|ELICIT|FLIGHT)|QRS_[A-Z]+|QUIC_OK)$/ {
        printf "#define %s 0x%s\n", $1, $3
    }
' > "$tmp/quic_record_sent_layout.h"
"$objcopy" --globalize-symbol=quic_record_sent "$artifact/quic.o" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_record_sent_vectors.c" "$tmp/quic.o" \
    "$artifact"/crypto-*.o -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
