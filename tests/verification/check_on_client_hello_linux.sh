#!/bin/sh
# Usage: check_on_client_hello_linux.sh ISA ARTIFACT_DIR LLVM_BIN OBJCOPY REFERENCE_HEADER [QEMU]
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
cp "$reference" "$tmp/on_client_hello.h"
case $isa in
  x86_64)
    target=x86_64-linux-gnu
    cat > "$tmp/start.s" <<'END'
.globl _start, read_hello
_start:
    call run
    mov %eax, %edi
    mov $60, %eax
    syscall
read_hello:
    push %rbx
    push %r14
    push %rbp
    push %r15
    sub $8, %rsp
    mov %r8, %rbp
    mov %r9, %r15
    mov %rcx, %r14
    mov %rdx, %rbx
    call quic_on_client_hello
    add $8, %rsp
    pop %r15
    pop %rbp
    pop %r14
    pop %rbx
    ret
END
    ;;
  arm64)
    target=aarch64-linux-gnu
    cat > "$tmp/start.s" <<'END'
.globl _start, read_hello
_start:
    bl run
    mov x8, #93
    svc #0
read_hello:
    stp x19, x30, [sp, #-32]!
    stp x27, x28, [sp, #16]
    mov x27, x5
    stp x20, xzr, [sp, #-16]!
    mov x20, x4
    mov x28, x3
    mov x19, x2
    bl quic_on_client_hello
    ldp x20, xzr, [sp], #16
    ldp x27, x28, [sp, #16]
    ldp x19, x30, [sp], #32
    ret
END
    ;;
  riscv64)
    target=riscv64-linux-gnu
    cat > "$tmp/start.s" <<'END'
.globl _start, read_hello
_start:
    call run
    li a7, 93
    ecall
read_hello:
    addi sp, sp, -48
    sd s9, 24(sp)
    sd s2, 32(sp)
    mv s9, a5
    mv s2, a4
    sd ra, 0(sp)
    sd s1, 8(sp)
    sd s10, 16(sp)
    mv s10, a3
    mv s1, a2
    call quic_on_client_hello
    ld ra, 0(sp)
    ld s1, 8(sp)
    ld s10, 16(sp)
    ld s9, 24(sp)
    ld s2, 32(sp)
    addi sp, sp, 48
    ret
END
    ;;
  *) echo "Unsupported ISA $isa" >&2; exit 2 ;;
esac
if [ "$objcopy" = --linked-core ]; then
    set -- "$artifact/core.s"
else
    "$objcopy" --globalize-symbol=quic_on_client_hello "$artifact/quic.o" "$tmp/quic.o"
    set -- "$tmp/quic.o" "$artifact"/crypto-*.o
fi
"$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -I"$tmp" -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$root/quic_on_client_hello_vectors.c" "$@" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
