#!/bin/sh
# Usage: check_initial_install_linux.sh ISA ARTIFACT_DIR LLVM_BIN REFERENCE_HEADER [QEMU]
set -eu
isa=$1
artifact=$2
llvm=$3
reference=$4
qemu=${5-}
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cp "$reference" "$tmp/initial_install.h"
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
.globl invoke_initial_install
invoke_initial_install:
    push %rbx
    mov %rdi, %rbx
    mov %rsi, %rdi
    call quic_initial_install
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
.globl invoke_initial_install
invoke_initial_install:
    stp x19, x30, [sp, #-16]!
    mov x19, x0
    mov x0, x1
    bl quic_initial_install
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
.globl invoke_initial_install
invoke_initial_install:
    addi sp, sp, -16
    sd s1, 0(sp)
    sd ra, 8(sp)
    mv s1, a0
    mv a0, a1
    call quic_initial_install
    ld s1, 0(sp)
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
    "$tmp/start.s" "$root/quic_initial_install_vectors.c" "$@" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
