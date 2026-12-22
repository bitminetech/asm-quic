#!/bin/sh
# Usage: check_handshake_keys_linux.sh ISA ARTIFACT_DIR LLVM_BIN REFERENCE_HEADER [QEMU]
set -eu
isa=$1
artifact=$2
llvm=$3
reference=$4
qemu=${5-}
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cp "$reference" "$tmp/handshake_keys.h"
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
.globl invoke_handshake_keys
invoke_handshake_keys:
    push %rbx
    push %rbp
    sub $8, %rsp
    mov %rsi, %rbp
    mov %rdi, %rbx
    call quic_handshake_keys
    add $8, %rsp
    pop %rbp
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
.globl invoke_handshake_keys
invoke_handshake_keys:
    stp x19, x30, [sp, #-32]!
    str x20, [sp, #16]
    mov x20, x1
    mov x19, x0
    bl quic_handshake_keys
    ldr x20, [sp, #16]
    ldp x19, x30, [sp], #32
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
.globl invoke_handshake_keys
invoke_handshake_keys:
    addi sp, sp, -32
    sd s2, 16(sp)
    mv s2, a1
    sd s1, 0(sp)
    sd ra, 8(sp)
    mv s1, a0
    call quic_handshake_keys
    ld s1, 0(sp)
    ld ra, 8(sp)
    ld s2, 16(sp)
    addi sp, sp, 32
    ret
END
    ;;
  *) echo "Unsupported ISA $isa" >&2; exit 2 ;;
esac
set -- "$artifact/core.s"
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_handshake_keys_vectors.c" "$@" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
