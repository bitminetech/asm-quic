#!/bin/sh
# Link the core test runner on a Mac against the library
# and the dependency objects that build.sh made.
# Usage: platform/macos/link-runner.sh ISA OUT_DIR    (ISA: x86_64 or arm64)
# The core runner uses the host Xcode clang and macOS SDK.
set -eu
isa=$1
out=$2
root=$(cd "$(dirname "$0")/../.." && pwd)

case "$isa" in
  x86_64) arch=x86_64; core=0x100009640 ;;
  arm64)  arch=arm64;  core=0x100008d50 ;;
  *) echo "unknown ISA: $isa" >&2; exit 2 ;;
esac

deps=""
for name in sha256 hmac aes x25519 p256 secp256k1 sha512 ed25519; do deps="$deps $out/crypto-$name.o"; done
# Reserve a fixed extent for the host harness. Xcode versions emit different
# amounts of C code before quic.o. The first core symbol (quic_copy) must
# start at the registered preferred address for this ISA.
tmp=$(mktemp -d "$out/link-runner.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
clang -arch "$arch" -mmacosx-version-min=11.0 -std=c11 -Os -Wall -Wextra -Werror \
    -c "$root/tests/runner/runner.c" -I"$root/platform/macos" -o "$tmp/runner.o"

link_runner() {
    printf '.text\n.p2align 4\n.space %d\n' "$1" > "$tmp/reserve.s"
    clang -arch "$arch" -mmacosx-version-min=11.0 -I"$root/platform/macos" "$tmp/runner.o" \
        "$root/tests/runner/abi_$isa.s" "$tmp/reserve.s" "$out/libasm-quic.a" \
        $deps -o "$tmp/runner"
    entry=$(nm -n "$tmp/runner" | awk '$3 == "quic_copy" {print "0x" $1}')
    test -n "$entry" || { echo "missing quic_copy in runner" >&2; exit 1; }
}

link_runner 0
room=$((core - entry))
if [ "$room" -lt 0 ]; then
    echo "macOS $isa test harness exceeds its text reservation by $((-room)) bytes" >&2
    exit 1
fi
if [ "$room" -gt 0 ]; then link_runner "$room"; fi
if [ "$((entry))" -ne "$((core))" ]; then
    echo "macOS $isa core linked at $entry, expected $core" >&2
    exit 1
fi
mv "$tmp/runner" "$out/runner"

# The artifact download loses executable mode. Keep the linked loop intact.
test -s "$out/loop"
chmod +x "$out/loop"
