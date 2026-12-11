#!/usr/bin/env bash
# Check the traced iteration against its sealed statement and linked leaf bytes.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
trusted=$(realpath -- "$1")
bin=$(realpath -- "$2")
export PATH="$bin:/usr/bin:/bin"
out=$(mktemp -d "$(realpath -- "$3")/x86-iteration.XXXXXXXX")
printf 'Replay directory %s\n' "$out"

seal=$trusted/range-insert-x86-iteration-expected-7ae9e78/source.tar
seal_sha=8695bd4edac8a5336ceb0440520f906abb93a9ed11a3887bf351960ec42d5f3b
printf '%s  %s\n' "$seal_sha" "$seal" | sha256sum -c
tar xf "$seal" -C "$out"
mkdir -p "$out/oleans/"{Models,Expected,Proofs} "$out/lean/Proofs"
cp "$root/lean/Proofs/QuicRangeInsertX86Iteration.lean" "$out/lean/Proofs/"
export LEAN_PATH="$out/oleans:$trusted/put24-x86-3a1ce9d/oleans"
cd "$out/lean"
for module in Models/QuicRangeInsertX86_64 Expected/QuicRangeInsertX86Iteration Proofs/QuicRangeInsertX86Iteration; do
  "$bin/lean" --trust=0 -s 262144 -o "$out/oleans/$module.olean" "$module.lean"
done
proof=Proofs.QuicRangeInsertX86Iteration
expected=Expected.QuicRangeInsertX86Iteration
"$bin/lean" --trust=0 --run "$root/tests/runner/lean/CheckScoped.lean" \
  "$proof" "$expected" Quic.RangeInsert.X86_64.iteration_traced Quic.RangeInsert.X86_64.IterationExpected |
  sed -n '/^PASS /p'
"$bin/leanchecker" --fresh "$proof"
cat > Image.lean <<'LEAN'
import Models.QuicRangeInsertX86_64
open Quic.RangeInsert.X86_64
#eval IO.FS.writeBinFile "x86_64.bin" ⟨image.toArray⟩
LEAN
"$bin/lean" --trust=0 Image.lean
cmp x86_64.bin "$trusted/range-insert-images-8fe8dbe/x86_64.bin"
printf 'PASS x86-64 reverse-copy iteration and sealed linked leaf image\n'
