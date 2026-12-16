#!/bin/sh
# Run independent boundary vectors against a Linux quic.o, natively or in QEMU.
# Usage: discard-space-linux.sh ISA OBJECT LLVM_BIN OBJCOPY [QEMU]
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
nm -P "$object" | awk '
    $2 == "a" && $1 ~ /^(ST_|C_|CS_|CF_|SR_|SRF_|SP_|SPF_|HB_|SPACE_|T_STAGE$|TS_DONE$)/ {
        printf "#define %s 0x%s\n", $1, $3
    }
' > "$tmp/discard_layout.h"
"$objcopy" --globalize-symbol=quic_discard_space --globalize-symbol=quic_confirm \
    --globalize-symbol=quic_handshake_complete "$object" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -I"$tmp" -fno-builtin -ffreestanding -nostdlib -static \
  -fuse-ld=lld -Wl,--unresolved-symbols=ignore-all -Wl,-e,_start \
  "$tmp/start.s" "$root/tests/runner/discard_space_linux.c" "$tmp/quic.o" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
