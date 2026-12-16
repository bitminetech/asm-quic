#!/bin/sh
# Usage: check_stream_lost_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY [QEMU]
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
for name in stream_lost stream_acked; do
    case "$name" in
        stream_lost) testfile="$root/quic_stream_lost_vectors.c" ;;
        stream_acked) testfile="$root/../runner/stream_ack_ranges.c" ;;
    esac
    "$objcopy" --globalize-symbol=quic_"$name" --globalize-symbol=quic_ref_acked \
        --globalize-symbol=quic_ref_lost --globalize-symbol=quic_stream_lost \
        --globalize-symbol=quic_record_gone "$artifact/quic.o" "$tmp/quic.o"
    "$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -fno-builtin \
        -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
        "$tmp/start.s" "$testfile" "$tmp/quic.o" "$artifact"/crypto-*.o -o "$tmp/test"
    ${qemu:+"$qemu"} "$tmp/test"
    echo "$isa quic_$name vectors passed"
done
