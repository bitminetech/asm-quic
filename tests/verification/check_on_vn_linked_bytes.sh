#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -ne 5 ]; then
  echo 'usage: check_on_vn_linked_bytes.sh SEALED_IMAGE_DIR LLVM_BIN LLVM_OBJCOPY QEMU_AARCH64 QEMU_RISCV64' >&2
  exit 2
fi

images=$(cd "$1" && pwd)
llvm=$(cd "$2" && pwd)
objcopy=$3
qemu_arm=$4
qemu_rv=$5
repo=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fixture="$repo/tests/runner/on_vn_vectors.c"

for profile in linux-x86_64 linux-arm64 linux-riscv64 macos-x86_64 macos-arm64 windows-x86_64 windows-arm64; do
  runner=()
  case "$profile" in
    *-x86_64)
      target=x86_64-linux-gnu
      printf '.globl _start\n_start:\n call run\n mov %%eax, %%edi\n mov $60, %%eax\n syscall\n' > "$tmp/start.s"
      ;;
    *-arm64)
      target=aarch64-linux-gnu
      runner=("$qemu_arm")
      printf '.globl _start\n_start:\n bl run\n mov x8, #93\n svc #0\n' > "$tmp/start.s"
      ;;
    *-riscv64)
      target=riscv64-linux-gnu
      runner=("$qemu_rv")
      printf '.globl _start\n_start:\n call run\n li a7, 93\n ecall\n' > "$tmp/start.s"
      ;;
  esac
  # The x86-64 core uses rdi/rsi/rdx for its private ABI on every platform.
  cat > "$tmp/linked.s" <<ASM
.section .vntest,"ax"
.p2align 4
.globl quic_on_vn
quic_on_vn:
.incbin "$images/$profile.bin"
ASM
  "$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$fixture" "$tmp/linked.s" -o "$tmp/test"
  "$objcopy" --dump-section ".vntest=$tmp/body.bin" "$tmp/test"
  cmp "$tmp/body.bin" "$images/$profile.bin"
  "${runner[@]}" "$tmp/test"
  printf 'PASS %s exact function bytes and 49536 cases\n' "$profile"
done
