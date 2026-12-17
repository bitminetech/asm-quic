#!/bin/sh
# Run the test runner and the shell loop test for macOS on this Mac, against
# the library that tests/runner/docker.sh built with the pinned LLVM.
# Usage: tests/runner/macos.sh VECTOR_DIR [NAME ...]
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
vectors=$1
shift
case "$(uname -m)" in
  arm64)  isa=arm64 ;;
  x86_64) isa=x86_64 ;;
  *) echo "unsupported Mac: $(uname -m)" >&2; exit 2 ;;
esac
"$root/platform/macos/link-runner.sh" $isa "$root/build/macos-$isa"
echo "== macos $isa"
"$root/build/macos-$isa/runner" "$vectors" "$@"
DYLD_BIND_AT_LAUNCH=1 "$root/build/macos-$isa/loop"
