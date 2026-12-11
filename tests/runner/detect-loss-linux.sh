#!/bin/sh
# Run independent boundary vectors against a Linux quic.o, natively or in QEMU.
# Usage: detect-loss-linux.sh ISA OBJECT LLVM_BIN OBJCOPY [QEMU]
set -eu
isa=$1
object=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
llvm=$3
objcopy=$4
qemu=${5-}
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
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
  *) echo "unsupported ISA: $isa" >&2; exit 2 ;;
esac
python3 "$root/tests/generator/detect_loss.py" "$tmp/detect_loss_vectors.h" "$tmp/DetectLossVectors.lean"
nm -P "$object" | awk '
    $2 == "a" && $1 ~ /^(ST_(SIZE|NOW)|C_(SPACES|SENT(_CAP|_HEAD|_COUNT)?|RTT_(FIRST|LATEST|SMOOTH|MIN)|CWND|SSTHRESH|RECOVERY|IN_FLIGHT)|SP_(SIZE|ELICIT|LOSS_TIME|LARGEST_ACKED)|SR_(SIZE|PN|TIME|INFO)|QPH_(OFFSET|CAP|COUNT|ENTRY_SIZE|PN|TIME|INFO|ACKED))$/ {
        printf "#define %s 0x%s\n", $1, $3
    }
' > "$tmp/detect_loss_layout.h"
"$objcopy" --globalize-symbol=quic_detect_loss "$object" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -I"$tmp" -fno-builtin -ffreestanding -nostdlib -static \
  -fuse-ld=lld -Wl,--unresolved-symbols=ignore-all -Wl,-e,_start \
  "$tmp/start.s" "$root/tests/runner/detect_loss_linux.c" "$tmp/quic.o" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
