#!/bin/sh
# Usage: check_maybe_key_update_linux.sh ISA ARTIFACT_DIR LLVM_BIN REFERENCE_HEADER [QEMU]
set -eu
isa=$1
artifact=$2
llvm=$3
reference=$4
qemu=${5-}
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cp "$reference" "$tmp/maybe_key_update.h"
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
.globl invoke_maybe_key_update
invoke_maybe_key_update:
    push %rbx
    push %r15
    sub $8, %rsp
    mov %rsi, %r15
    mov %rdi, %rbx
    call quic_maybe_key_update
    add $8, %rsp
    pop %r15
    pop %rbx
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
.globl invoke_maybe_key_update
invoke_maybe_key_update:
    stp x19, x30, [sp, #-16]!
    str x27, [sp, #-16]!
    mov x27, x1
    mov x19, x0
    bl quic_maybe_key_update
    ldr x27, [sp], #16
    ldp x19, x30, [sp], #16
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
.globl invoke_maybe_key_update
invoke_maybe_key_update:
    addi sp, sp, -32
    sd s1, 0(sp)
    sd ra, 8(sp)
    sd s9, 16(sp)
    mv s9, a1
    mv s1, a0
    call quic_maybe_key_update
    ld s9, 16(sp)
    ld s1, 0(sp)
    ld ra, 8(sp)
    addi sp, sp, 32
    ret
END
    ;;
  *) echo "Unsupported ISA $isa" >&2; exit 2 ;;
esac
set -- "$artifact/core.s"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_maybe_key_update_vectors.c" "$@" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
