#!/bin/sh
# Usage: check_app_frames_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY REFERENCE_HEADER [QEMU]
set -eu
isa=$1
artifact=$2
llvm=$3
objcopy=$4
reference=$5
qemu=${6-}
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cp "$reference" "$tmp/app_frames.h"
case $isa in
  x86_64)
    target=x86_64-linux-gnu
    cat > "$tmp/start.s" <<'END'
.globl _start
_start:
    call run
    mov %eax, %edi
    mov $60, %eax
    syscall
END
    ;;
  arm64)
    target=aarch64-linux-gnu
    cat > "$tmp/start.s" <<'END'
.globl _start
_start:
    bl run
    mov x8, #93
    svc #0
END
    ;;
  riscv64)
    target=riscv64-linux-gnu
    cat > "$tmp/start.s" <<'END'
.globl _start
_start:
    call run
    li a7, 93
    ecall
END
    ;;
  *) echo "Unsupported ISA $isa" >&2; exit 2 ;;
esac
if [ "$objcopy" = --linked-core ]; then
    set -- "$artifact/core.s"
else
    "$objcopy" --globalize-symbol=quic_app_frames --globalize-symbol=quic_ref_lost "$artifact/quic.o" "$tmp/quic.o"
    set -- "$tmp/quic.o" "$artifact"/crypto-*.o
fi
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_app_frames_vectors.c" "$@" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
