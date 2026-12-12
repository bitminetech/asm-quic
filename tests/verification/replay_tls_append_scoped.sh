#!/usr/bin/env bash
# Build the independently sealed statements before loading candidate proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_tls_append_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
trusted=$evidence/trusted
expected=$trusted/tls-append-expected-507f0f3/source.tar
eth=$trusted/tls-append-ethlib-c8ebfed/source.tar

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' \
    a9ff29250dd30edee96b5936e7bbe86bdfff63b912d895f57cd44f45e1ddb7d6 "$expected" \
    14c8a5523ebaff0dbb5701c357611ede83e1b2ce20cfc119075d35c2664c4aff "$eth" | sha256sum -c
tar -xf "$expected"
mkdir eth oleans
tar -xf "$eth" -C eth
cp -a "$trusted/put24-arm64-f237434/oleans/Arm64" oleans/
cp -a "$trusted/put24-x86-3a1ce9d/oleans/X86" oleans/

build() {
    local module=$1 source=${2:-lean/$1.lean}
    mkdir -p "oleans/${module%/*}"
    timeout 90 lean -M 6000 -o "oleans/$module.olean" "$source"
}

while IFS= read -r module; do
    build "${module%.lean}" "eth/$module"
done < <(tar -tf "$eth")
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicTlsAppend \
    Expected/QuicTlsAppendReference Expected/QuicTlsAppendBaseline Expected/QuicTlsAppendARM64 \
    Expected/QuicTlsAppendX86_64; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for suffix in Reference Baseline ARM64 ARM64Loop ARM64Run ARM64Equal \
    X86_64 X86_64Loop X86_64Run X86_64Equal; do
    module="Proofs/QuicTlsAppend$suffix"
    source="lean/$module.lean"
    test ! -e "$source"
    cp "$repo/$source" "$source"
    build "$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

for isa in ARM64 X86_64; do
    for profile in linux macos windows; do
        lean --run "$repo/tests/runner/lean/CheckScoped.lean" \
            "Proofs.QuicTlsAppend${isa}Equal" "Expected.QuicTlsAppend$isa" \
            "Quic.TlsAppend.$isa.${profile}_equal" "Quic.TlsAppend.$isa.${profile^}Expected" | sed -n '/^PASS/p'
    done
done
for item in 'ethLibAgrees EthLibAgrees' 'storedAgrees StoredAgrees'; do
    read -r theorem statement <<< "$item"
    lean --run "$repo/tests/runner/lean/CheckScoped.lean" \
        Proofs.QuicTlsAppendReference Expected.QuicTlsAppendReference \
        "Quic.TlsAppend.$theorem" "Quic.TlsAppend.$statement" | sed -n '/^PASS/p'
done
timeout 90 leanchecker --fresh Proofs.QuicTlsAppendARM64Equal
printf 'PASS fresh ARM64 kernel replay\n'
timeout 90 leanchecker --fresh Proofs.QuicTlsAppendX86_64Equal
printf 'PASS fresh x86-64 kernel replay\n'

cat > Image.lean <<'LEAN'
import Expected.QuicTlsAppendARM64
import Expected.QuicTlsAppendX86_64

open Arm64 Quic.TlsAppend.ARM64

def main : IO Unit := do
  IO.FS.writeBinFile "arm64.bin" ⟨((words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec).toArray⟩
  IO.FS.writeBinFile "x86_64.bin" ⟨Quic.TlsAppend.X86_64.image.toArray⟩
LEAN
lean --run Image.lean
for isa in arm64 x86_64; do
    for profile in linux macos windows; do
        cmp "$isa.bin" "$trusted/quic-tls-append-images-e18de0f/$profile-$isa.bin"
        printf 'PASS linked instruction bytes %s-%s\n' "$profile" "$isa"
    done
done
lean "$repo/tests/verification/QuicTlsAppendReferenceVectors.lean"
