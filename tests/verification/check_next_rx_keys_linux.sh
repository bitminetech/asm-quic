#!/bin/sh
# Usage: check_next_rx_keys_linux.sh ISA ARTIFACT_DIR LLVM_BIN REFERENCE_HEADER [QEMU]
set -eu
isa=$1
artifact=$2
llvm=$3
reference=$4
qemu=${5-}
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cp "$reference" "$tmp/next_rx_keys.h"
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
.globl invoke_next_rx_keys
invoke_next_rx_keys:
    push %rbx
    mov %rdi, %rbx
    call quic_next_rx_keys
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
.globl invoke_next_rx_keys
invoke_next_rx_keys:
    stp x19, x30, [sp, #-16]!
    mov x19, x0
    bl quic_next_rx_keys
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
.globl invoke_next_rx_keys
invoke_next_rx_keys:
    addi sp, sp, -16
    sd s1, 0(sp)
    sd ra, 8(sp)
    mv s1, a0
    call quic_next_rx_keys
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
    "$tmp/start.s" "$root/quic_next_rx_keys_vectors.c" "$@" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
