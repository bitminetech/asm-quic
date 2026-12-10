#!/bin/sh
# Run independent boundary vectors against a Linux quic.o, natively or in QEMU.
# Usage: rd8-linux.sh ISA OBJECT LLVM_BIN OBJCOPY [QEMU]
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
    printf '.globl _start\n_start:\n call run\n mov %%eax, %%edi\n mov $60, %%eax\n syscall\n' > "$tmp/start.s"
    cat >> "$tmp/start.s" <<'ASM'
.globl parse_with_tls
parse_with_tls:
 push %rbp
 mov %rcx, %rbp
 mov %rdi, %rax
 mov %rsi, %rdi
 mov %rdx, %rsi
 call *%rax
 pop %rbp
 ret
ASM
    ;;
  arm64)
    target=aarch64-linux-gnu
    printf '.globl _start\n_start:\n bl run\n mov x8, #93\n svc #0\n' > "$tmp/start.s"
    cat >> "$tmp/start.s" <<'ASM'
.globl parse_with_tls
parse_with_tls:
 stp x20, x30, [sp, #-16]!
 mov x20, x3
 mov x9, x0
 mov x0, x1
 mov x1, x2
 blr x9
 ldp x20, x30, [sp], #16
 ret
ASM
    ;;
  riscv64)
    target=riscv64-linux-gnu
    printf '.globl _start\n_start:\n call run\n li a7, 93\n ecall\n' > "$tmp/start.s"
    cat >> "$tmp/start.s" <<'ASM'
.globl parse_with_tls
parse_with_tls:
 addi sp, sp, -16
 sd s2, 0(sp)
 sd ra, 8(sp)
 mv s2, a3
 mv t0, a0
 mv a0, a1
 mv a1, a2
 jalr t0
 ld s2, 0(sp)
 ld ra, 8(sp)
 addi sp, sp, 16
 ret
ASM
    ;;
  *) echo "unsupported ISA: $isa" >&2; exit 2 ;;
esac
"$objcopy" --globalize-symbol=quic_rd8 --globalize-symbol=quic_on_cert \
  --globalize-symbol=quic_on_server_hello --globalize-symbol=quic_alpn_libp2p \
  --globalize-symbol=quic_on_cr --globalize-symbol=quic_on_client_hello "$object" "$tmp/quic.o"
"$llvm/clang" --target="$target" -O2 -fno-builtin -ffreestanding -nostdlib -static \
  -fuse-ld=lld -Wl,--unresolved-symbols=ignore-all -Wl,-e,_start \
  "$tmp/start.s" "$root/tests/runner/rd8_linux.c" "$tmp/quic.o" -o "$tmp/test"
${qemu:+"$qemu"} "$tmp/test"
