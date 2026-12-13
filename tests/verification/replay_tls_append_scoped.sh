#!/usr/bin/env bash
# Build the independently sealed statements before loading candidate proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_tls_append_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
trusted=$evidence/trusted
expected=$trusted/tls-append-aligned-9235c57/source.tar
eth=$trusted/tls-append-ethlib-c8ebfed/source.tar
manifest=$trusted/artifacts-990577e/runners.json
linked=$evidence/integration/quic-tls-append-linked-990577e.json

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' \
    6f01bfb03a470ceb5f9ff93c6c0787f45e4051ef199b661831c3f2f1d9ff8384 "$expected" \
    14c8a5523ebaff0dbb5701c357611ede83e1b2ce20cfc119075d35c2664c4aff "$eth" \
    41f6cd20ffcbbd8b55d339b35eb5aa1a71aee6944c080b66e44f51fe89db8fe2 "$manifest" \
    94260da2551c7845470506161f4cea3e8e49da3602092de733d46a40c75d19a5 "$linked" | sha256sum -c
tar -xf "$expected"
mkdir eth oleans
tar -xf "$eth" -C eth
cp -a "$trusted/put24-arm64-f237434/oleans/Arm64" oleans/
cp -a "$trusted/put24-x86-3a1ce9d/oleans/X86" oleans/
rv=$trusted/put24-riscv64-4d891dd/oleans
cp -a "$rv/LeanRV64D" "$rv/Sail" "$rv/Sail.olean" oleans/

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
    Expected/QuicTlsAppendX86_64 Models/RISCV64LinuxRAM Models/RISCV64StableRAM \
    Models/RISCV64WordRAM Expected/QuicTlsAppendRISCV64 Expected/QuicTlsAppendAligned \
    Expected/QuicTlsAppendARM64Aligned Expected/QuicTlsAppendX86_64Aligned \
    Expected/QuicTlsAppendRISCV64Aligned; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM; do
    source="lean/$module.lean"
    test ! -e "$source"
    cp "$repo/$source" "$source"
    build "$module"
done
for suffix in Reference Baseline Aligned ARM64 ARM64Loop ARM64Run ARM64Equal ARM64Aligned \
    X86_64 X86_64Loop X86_64Run X86_64Equal X86_64Aligned \
    RISCV64Decode RISCV64Scalar RISCV64Memory RISCV64Loop RISCV64Run RISCV64Equal RISCV64Aligned; do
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
        timeout 90 lean -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" \
            "Proofs.QuicTlsAppend${isa}Aligned" "Expected.QuicTlsAppend${isa}Aligned" \
            "Quic.TlsAppend.$isa.${profile}_aligned_equal" "Quic.TlsAppend.$isa.${profile^}AlignedExpected" | sed -n '/^PASS/p'
    done
done
timeout 90 lean -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" \
    Proofs.QuicTlsAppendRISCV64Aligned Expected.QuicTlsAppendRISCV64Aligned \
    Quic.TlsAppend.RISCV64.linux_aligned_equal Quic.TlsAppend.RISCV64.LinuxAlignedExpected | sed -n '/^PASS/p'
for item in 'ethLibAgrees EthLibAgrees' 'storedAgrees StoredAgrees'; do
    read -r theorem statement <<< "$item"
    timeout 90 lean -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" \
        Proofs.QuicTlsAppendReference Expected.QuicTlsAppendReference \
        "Quic.TlsAppend.$theorem" "Quic.TlsAppend.$statement" | sed -n '/^PASS/p'
done
timeout 90 leanchecker --fresh Proofs.QuicTlsAppendARM64Aligned
printf 'PASS fresh ARM64 kernel replay\n'
timeout 90 leanchecker --fresh Proofs.QuicTlsAppendX86_64Aligned
printf 'PASS fresh x86-64 kernel replay\n'
timeout 90 leanchecker --fresh Proofs.QuicTlsAppendRISCV64Aligned
printf 'PASS fresh RV64 kernel replay\n'

cat > Image.lean <<'LEAN'
import Expected.QuicTlsAppendARM64Aligned
import Expected.QuicTlsAppendX86_64Aligned
import Expected.QuicTlsAppendRISCV64Aligned

open Arm64 Quic.TlsAppend
open Quic.Put24.Contract (Profile)

def armImage := ARM64.prefixImage ++ (ARM64.words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec
def x86Image := X86_64.prefixImage ++ X86_64.image
def rvImage := (RISCV64.prefixBytes ++ RISCV64.bytes).map UInt8.ofBitVec

example (os : ARM64.OS) : (ARM64.registered os).image = armImage := rfl
example (os : X86_64.OS) : (X86_64.registered os).image = x86Image := rfl
example : RISCV64.registered.image = rvImage := rfl

def main : IO Unit := do
  IO.FS.writeBinFile "arm64.bin" ⟨armImage.toArray⟩
  IO.FS.writeBinFile "x86_64.bin" ⟨x86Image.toArray⟩
  IO.FS.writeBinFile "riscv64.bin" ⟨rvImage.toArray⟩
  let profiles : List (String × Profile) :=
    [("linux-arm64", .linuxArm), ("macos-arm64", .macosArm), ("windows-arm64", .windowsArm),
     ("linux-x86_64", .linuxX86), ("macos-x86_64", .macosX86), ("windows-x86_64", .windowsX86),
     ("linux-riscv64", .linuxRV)]
  for (name, profile) in profiles do
    let values := (alignedEntry profile).toNat :: (linkedCalls profile).map BitVec.toNat
    IO.println (String.intercalate " " (name :: values.map toString))
LEAN
timeout 90 lean -M 6000 --run Image.lean > sites.txt
python3 "$repo/tests/verification/check_tls_append_linked.py" "$evidence" "$PWD"
timeout 90 lean -M 6000 "$repo/tests/verification/QuicTlsAppendReferenceVectors.lean"
