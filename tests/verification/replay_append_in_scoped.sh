#!/usr/bin/env bash
# Replay the candidate-free reference, expected closure and exact linked proof.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_append_in_scoped.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
trusted=$evidence/trusted
reference=$trusted/append-in-reference-554884c/source.tar
expected=$trusted/append-in-expected-9607499/source.tar
eth=$trusted/tls-append-ethlib-c8ebfed/source.tar
manifest=$trusted/artifacts-a594c90/runners.json
linked=$evidence/integration/quic-append-in-linked-a594c90.json
focused=$evidence/integration/focused-images-a594c90/quic_append_in.log

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' \
    caed7627a2352bff92df2b7ed6f895690b66c77f14dae52c011426e1f661e2d4 "$reference" \
    18304e1b26a242f9a4ecfe748558ff82b528c08eed11836777f56d6466dc11a0 "$expected" \
    14c8a5523ebaff0dbb5701c357611ede83e1b2ce20cfc119075d35c2664c4aff "$eth" \
    82e97be17a1adfd76c2d379ebb57f184d8ab1425984123b8819d13343c3fa933 "$manifest" \
    548a507b257aecf0178b35805c558ee06420c0584bc7e2d227b0625a0ed74b99 "$linked" \
    64c8f2048989bc40739151831e9435c1ea8aae93d52bf6277517a47f8e54a16b "$focused" | sha256sum -c

mkdir reference eth oleans rebuilt
tar -xf "$reference" -C reference
tar -xf "$expected"
tar -xf "$eth" -C eth
for m in QuicAppendIn QuicTlsAppend; do
    cmp "reference/lean/Reference/$m.lean" "lean/Reference/$m.lean"
done
cmp tests/verification/specialize_append_in_leaf.py "$repo/tests/verification/specialize_append_in_leaf.py"
python3 tests/verification/specialize_append_in_leaf.py Expected lean rebuilt
for source in rebuilt/Expected/*.lean; do
    cmp "$source" "lean/Expected/${source##*/}"
    cmp "$source" "$repo/lean/Expected/${source##*/}"
done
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
    Reference/QuicAppendIn Expected/QuicTlsAppendReference Models/RISCV64LinuxRAM \
    Models/RISCV64StableRAM Models/RISCV64WordRAM Expected/QuicAppendInLinked \
    Expected/QuicAppendInLeafBaseline Expected/QuicAppendInLeafARM64 \
    Expected/QuicAppendInLeafX86_64 Expected/QuicAppendInLeafRISCV64 \
    Expected/QuicAppendInBaseline Expected/QuicAppendInARM64 Expected/QuicAppendInX86_64 \
    Expected/QuicAppendInRISCV64; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

python3 tests/verification/specialize_append_in_leaf.py Proofs "$repo/lean" rebuilt
for module in Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM \
    Proofs/QuicTlsAppendReference Proofs/QuicAppendInReference; do
    source="lean/$module.lean"
    test ! -e "$source"
    cp "$repo/$source" "$source"
    build "$module"
done
for suffix in Baseline ARM64 ARM64Loop ARM64Run ARM64Equal X86_64 X86_64Loop X86_64Run X86_64Equal \
    RISCV64Decode RISCV64Scalar RISCV64Memory RISCV64Loop RISCV64Run RISCV64Equal; do
    module="Proofs/QuicAppendInLeaf$suffix"
    source="$module.lean"
    cmp "rebuilt/$source" "$repo/lean/$source"
    test ! -e "lean/$source"
    cp "rebuilt/$source" "lean/$source"
    build "$module"
done
for suffix in Baseline ARM64 X86_64 RISCV64; do
    module="Proofs/QuicAppendIn$suffix"
    source="lean/$module.lean"
    test ! -e "$source"
    cp "$repo/$source" "$source"
    build "$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

check() {
    timeout 120 lean -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" "$@" | sed -n '/^PASS/p'
}

check Proofs.QuicAppendInReference Reference.QuicAppendIn \
    Quic.AppendIn.ethLibAgrees Quic.AppendIn.EthLibAgrees
for isa in ARM64 X86_64 RISCV64; do
    profiles=(linux)
    if [ "$isa" != RISCV64 ]; then
        profiles+=(macos windows)
    fi
    for profile in "${profiles[@]}"; do
        check "Proofs.QuicAppendInLeaf${isa}Equal" "Expected.QuicAppendInLeaf$isa" \
            "Quic.AppendIn.Leaf.$isa.${profile}_equal" "Quic.AppendIn.Leaf.$isa.${profile^}Expected"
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
