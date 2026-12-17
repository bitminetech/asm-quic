#!/bin/sh
# Build the shell loop at fixed placements with the same pinned LLVM as the library.
# The test harness and libSystem imports are external to the assembly proofs.
set -eu
arch=$1
out=$2
root=$(cd "$(dirname "$0")/../.." && pwd)
clang --target="$arch-apple-macos11" -std=c11 -Wall -Wextra -Werror -O2 \
    -DQUIC_MACOS_CROSS_TEST -nostdinc -isystem "$(clang -print-resource-dir)/include" \
    -ffreestanding -fbuiltin -fstack-protector-strong \
    -c "$root/tests/shell/loop.c" -o "$out/loop.o"
deps=""
for name in sha256 hmac aes x25519 p256 secp256k1 sha512 ed25519; do deps="$deps $out/crypto-$name.o"; done
ld64.lld -arch "$arch" -platform_version macos 11.0 11.0 -adhoc_codesign \
    "$out/loop.o" "$out/libasm-quic.a" $deps "$root/platform/macos/loop-system.tbd" -o "$out/loop"
