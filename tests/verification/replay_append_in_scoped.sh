#!/usr/bin/env bash
# Rebuild the independently sealed statements before loading candidate proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_append_in_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
trusted=$evidence/trusted
reference=$trusted/append-in-reference-554884c/source.tar
expected=$trusted/append-in-aligned-638c6f6/source.tar
callee=$trusted/tls-append-aligned-9235c57/source.tar
eth=$trusted/tls-append-ethlib-c8ebfed/source.tar
manifest=$trusted/artifacts-990577e/runners.json
linked=$evidence/integration/quic-append-in-linked-990577e.json
focused=$evidence/integration/append-in-focused-990577e/quic_append_in.log

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' \
    caed7627a2352bff92df2b7ed6f895690b66c77f14dae52c011426e1f661e2d4 "$reference" \
    6cc035ed94c87b5ba5ef37f4e1af68a449e656872cc06fb93a98d9f255353533 "$expected" \
    6f01bfb03a470ceb5f9ff93c6c0787f45e4051ef199b661831c3f2f1d9ff8384 "$callee" \
    14c8a5523ebaff0dbb5701c357611ede83e1b2ce20cfc119075d35c2664c4aff "$eth" \
    41f6cd20ffcbbd8b55d339b35eb5aa1a71aee6944c080b66e44f51fe89db8fe2 "$manifest" \
    71d11381830d3803f406f6e73c8990fcc5fb30fd2958b851c433a7c9f0dcae3e "$linked" \
    d9d2198ea58aeeec575f355d90825ecf8af32588faa843728181910bdd9b9c4e "$focused" | sha256sum -c

mkdir reference eth oleans
tar -xf "$reference" -C reference
tar -xf "$callee"
tar -xkf "$expected"
tar -xf "$eth" -C eth
cmp reference/lean/Reference/QuicTlsAppend.lean lean/Reference/QuicTlsAppend.lean
cp reference/lean/Reference/QuicAppendIn.lean lean/Reference/
while IFS= read -r source; do
    cmp "$source" "$repo/$source"
done < <(find lean -type f -name '*.lean' | LC_ALL=C sort)
cp -a "$trusted/put24-arm64-f237434/oleans/Arm64" oleans/
cp -a "$trusted/put24-x86-3a1ce9d/oleans/X86" oleans/
rv=$trusted/put24-riscv64-4d891dd/oleans
cp -a "$rv/LeanRV64D" "$rv/Sail" "$rv/Sail.olean" oleans/

build() {
    local module=$1 source=${2:-lean/$1.lean}
    mkdir -p "oleans/${module%/*}"
    printf 'Build %s\n' "$module"
    timeout 120 lean -M 6000 -o "oleans/$module.olean" "$source"
}

while IFS= read -r module; do
    build "${module%.lean}" "eth/$module"
done < <(tar -tf "$eth")
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicTlsAppend \
    Reference/QuicAppendIn Expected/QuicTlsAppendReference Expected/QuicTlsAppendBaseline \
    Expected/QuicTlsAppendARM64 Expected/QuicTlsAppendX86_64 Models/RISCV64LinuxRAM \
    Models/RISCV64StableRAM Models/RISCV64WordRAM Expected/QuicTlsAppendRISCV64 \
    Expected/QuicTlsAppendAligned Expected/QuicTlsAppendARM64Aligned \
    Expected/QuicTlsAppendX86_64Aligned Expected/QuicTlsAppendRISCV64Aligned \
    Expected/QuicAppendInLinked Expected/QuicAppendInBaseline Expected/QuicAppendInARM64 \
    Expected/QuicAppendInX86_64 Expected/QuicAppendInRISCV64; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

candidate() {
    local module=$1 source="lean/$1.lean"
    test ! -e "$source"
    cp "$repo/$source" "$source"
    build "$module"
}
for module in Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM; do
    candidate "$module"
done
for suffix in Reference Baseline Aligned ARM64 ARM64Loop ARM64Run ARM64Equal ARM64Aligned \
    X86_64 X86_64Loop X86_64Run X86_64Equal X86_64Aligned \
    RISCV64Decode RISCV64Scalar RISCV64Memory RISCV64Loop RISCV64Run RISCV64Equal RISCV64Aligned; do
    candidate "Proofs/QuicTlsAppend$suffix"
done
for suffix in Reference Baseline ARM64 X86_64 RISCV64; do
    candidate "Proofs/QuicAppendIn$suffix"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

check() {
    timeout 120 lean -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" "$@" | sed -n '/^PASS/p'
}

check Proofs.QuicAppendInReference Reference.QuicAppendIn \
    Quic.AppendIn.ethLibAgrees Quic.AppendIn.EthLibAgrees
for item in 'ethLibAgrees EthLibAgrees' 'storedAgrees StoredAgrees'; do
    read -r theorem statement <<< "$item"
    check Proofs.QuicTlsAppendReference Expected.QuicTlsAppendReference \
        "Quic.TlsAppend.$theorem" "Quic.TlsAppend.$statement"
done
for isa in ARM64 X86_64 RISCV64; do
    profiles=(linux)
    if [ "$isa" != RISCV64 ]; then
        profiles+=(macos windows)
    fi
    for profile in "${profiles[@]}"; do
        check "Proofs.QuicTlsAppend${isa}Aligned" "Expected.QuicTlsAppend${isa}Aligned" \
            "Quic.TlsAppend.$isa.${profile}_aligned_equal" "Quic.TlsAppend.$isa.${profile^}AlignedExpected"
        check "Proofs.QuicAppendIn$isa" "Expected.QuicAppendIn$isa" \
            "Quic.AppendIn.$isa.${profile}_equal" "Quic.AppendIn.$isa.${profile^}Expected"
    done
    timeout 120 leanchecker --fresh "Proofs.QuicAppendIn$isa"
    printf 'PASS fresh %s kernel replay including the linked callee\n' "$isa"
done
timeout 120 lean -M 6000 --run "$repo/tests/verification/QuicAppendInImages.lean" > sites.txt
python3 "$repo/tests/verification/check_append_in_linked.py" "$evidence" "$PWD"

mkdir -p tests/verification
cp "$repo/tests/verification/QuicTlsAppendReferenceVectors.lean" tests/verification/
build tests/verification/QuicTlsAppendReferenceVectors tests/verification/QuicTlsAppendReferenceVectors.lean
timeout 120 lean -M 6000 "$repo/tests/verification/QuicAppendInVectors.lean"
