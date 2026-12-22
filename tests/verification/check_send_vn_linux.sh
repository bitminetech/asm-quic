#!/bin/sh
# Usage: check_send_vn_linux.sh ISA ARTIFACT_DIR LLVM_BIN REFERENCE_HEADER [QEMU]
set -eu
isa=$1
artifact=$2
llvm=$3
reference=$4
qemu=${5-}
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cp "$reference" "$tmp/send_vn.h"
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
.globl invoke_send_vn
invoke_send_vn:
    push %r15
    push %r14
    sub $8, %rsp
    mov %rdi, %r15
    mov %rsi, %r14
    mov %rdx, %rdi
    mov %rcx, %rsi
    call quic_send_vn
    add $8, %rsp
    pop %r14
    pop %r15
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
.globl invoke_send_vn
invoke_send_vn:
    stp x27, x28, [sp, #-32]!
    stp x23, x30, [sp, #16]
    mov x27, x0
    mov x28, x1
    mov x0, x2
    mov x23, x3
    bl quic_send_vn
    ldp x23, x30, [sp, #16]
    ldp x27, x28, [sp], #32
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
.globl invoke_send_vn
invoke_send_vn:
    addi sp, sp, -32
    sd s9, 0(sp)
    sd s10, 8(sp)
    sd s5, 16(sp)
    sd ra, 24(sp)
    mv s9, a0
    mv s10, a1
    mv a0, a2
    mv s5, a3
    call quic_send_vn
    ld s9, 0(sp)
    ld s10, 8(sp)
    ld s5, 16(sp)
    ld ra, 24(sp)
    addi sp, sp, 32
    ret
END
    ;;
  *) echo "Unsupported ISA $isa" >&2; exit 2 ;;
esac
set -- "$artifact/core.s"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_send_vn_vectors.c" "$@" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
