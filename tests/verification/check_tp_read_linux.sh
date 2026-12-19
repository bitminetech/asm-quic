#!/bin/sh
# Usage: check_tp_read_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY REFERENCE_HEADER [QEMU]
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
cp "$reference" "$tmp/tp_read.h"
case $isa in
  x86_64)
    target=x86_64-linux-gnu
    cat > "$tmp/start.s" <<'END'
.globl _start, read_params
_start:
    call run
    mov %eax, %edi
    mov $60, %eax
    syscall
read_params:
    push %rbx
    mov %rdx, %rbx
    call quic_tp_read
    pop %rbx
    ret
END
    ;;
  arm64)
    target=aarch64-linux-gnu
    cat > "$tmp/start.s" <<'END'
.globl _start, read_params
_start:
    bl run
    mov x8, #93
    svc #0
read_params:
    stp x19, x30, [sp, #-16]!
    mov x19, x2
    bl quic_tp_read
    ldp x19, x30, [sp], #16
    ret
END
    ;;
  riscv64)
    target=riscv64-linux-gnu
    cat > "$tmp/start.s" <<'END'
.globl _start, read_params
_start:
    call run
    li a7, 93
    ecall
read_params:
    addi sp, sp, -16
    sd ra, 0(sp)
    sd s1, 8(sp)
    mv s1, a2
    call quic_tp_read
    ld ra, 0(sp)
    ld s1, 8(sp)
    addi sp, sp, 16
    ret
END
    ;;
  *) echo "Unsupported ISA $isa" >&2; exit 2 ;;
esac
if [ "$objcopy" = --linked-core ]; then
    set -- "$artifact/core.s"
else
    "$objcopy" --globalize-symbol=quic_tp_read "$artifact/quic.o" "$tmp/quic.o"
    set -- "$tmp/quic.o" "$artifact"/crypto-*.o
fi
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_tp_read_vectors.c" "$@" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
