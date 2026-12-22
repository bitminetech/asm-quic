#!/bin/sh
# Usage: check_on_fin_linux.sh ISA ARTIFACT_DIR LLVM_BIN REFERENCE_HEADER [QEMU]
set -eu
isa=$1
artifact=$2
llvm=$3
reference=$4
qemu=${5-}
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cp "$reference" "$tmp/on_fin.h"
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
.globl invoke_on_fin
invoke_on_fin:
    push %rbp
    mov %rcx, %rbp
    call quic_on_fin
    pop %rbp
    ret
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
.globl invoke_on_fin
invoke_on_fin:
    stp x20, x30, [sp, #-16]!
    mov x20, x3
    bl quic_on_fin
    ldp x20, x30, [sp], #16
    ret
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
.globl invoke_on_fin
invoke_on_fin:
    addi sp, sp, -16
    sd s2, 0(sp)
    sd ra, 8(sp)
    mv s2, a3
    call quic_on_fin
    ld s2, 0(sp)
    ld ra, 8(sp)
    addi sp, sp, 16
    ret
END
    ;;
  *) echo "Unsupported ISA $isa" >&2; exit 2 ;;
esac
set -- "$artifact/core.s"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_on_fin_vectors.c" "$@" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
