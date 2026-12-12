#!/usr/bin/env bash
set -euo pipefail

# Replay the extracted core body, with no external calls or data relocations.
# This exercises the function's own ABI, not native loaders or OS adapters.
if [ "$#" -ne 6 ]; then
  echo 'usage: check_core_image_vectors.sh FUNCTION EVIDENCE_ROOT LLVM_BIN LLVM_OBJCOPY QEMU_AARCH64 QEMU_RISCV64' >&2
  exit 2
fi
symbol=$1
shift
case "$symbol" in
  quic_action) tag=a6bfe93; cases=105799 ;;
  quic_tls_append) tag=e18de0f; cases=29830 ;;
  quic_heap_free) tag=c8a3318; cases=16785 ;;
  quic_der_int_put) tag=6e472f9; cases=262144 ;;
  quic_crypto_unacked) tag=1cf7c52; cases=30393 ;;
  *) echo "No isolated fixture for $symbol" >&2; exit 2 ;;
esac
images=$(cd "$1/trusted/${symbol//_/-}-images-$tag" && pwd)
llvm=$(cd "$2" && pwd)
objcopy=$3
qemu_arm=$4
qemu_rv=$5
repo=$(cd "$(dirname "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fixture="$repo/tests/runner/${symbol#quic_}_image_vectors.c"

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
  cat > "$tmp/linked.s" <<ASM
.section .quicfixture,"ax"
.p2align 4
.globl $symbol
$symbol:
.incbin "$images/$profile.bin"
ASM
  "$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$fixture" "$tmp/linked.s" -o "$tmp/test"
  "$objcopy" --dump-section ".quicfixture=$tmp/body.bin" "$tmp/test"
  cmp "$tmp/body.bin" "$images/$profile.bin"
  "${runner[@]}" "$tmp/test"
  printf 'PASS %s exact function bytes and %s cases\n' "$profile" "$cases"
done
