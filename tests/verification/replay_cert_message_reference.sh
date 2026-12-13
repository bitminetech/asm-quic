#!/usr/bin/env bash
# Rebuild the independent ETHLIB wire bridge and compare the registered leaf bytes.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_cert_message_reference.sh EVIDENCE_ROOT LEAN_BIN OUTPUT_DIR}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
out=${3:?missing output directory}
profile=${4:-all}
case "$profile" in
    all|arm64|x86_64|riscv64) ;;
    *) printf 'Unknown Certificate profile %s\n' "$profile" >&2; exit 2 ;;
esac
trusted=$evidence/trusted
reference=$trusted/cert-message-reference-9d40e85/source.tar
expected=$trusted/cert-message-expected-6a7e9f2/source.tar
eth=$trusted/tls-append-ethlib-c8ebfed/source.tar

mkdir -- "$out"
cd -- "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD/oleans"
lean --version
printf '%s  %s\n' \
    55c82a9a25fdb3c27ad5b5d04319bf35e712bfe872c13427c6292aa90dd7caef "$reference" \
    86018b59d8781592ab2e231b16cab249f1c86c0222623666605b141bc18e60a7 "$expected" \
    14c8a5523ebaff0dbb5701c357611ede83e1b2ce20cfc119075d35c2664c4aff "$eth" | sha256sum -c

tar -xf "$expected"
mkdir eth oleans
tar -xOf "$reference" lean/Reference/QuicCertMessage.lean | cmp - lean/Reference/QuicCertMessage.lean
tar -xf "$eth" -C eth
cp -a "$trusted/put24-arm64-f237434/oleans/Arm64" oleans/
cp -a "$trusted/put24-x86-3a1ce9d/oleans/X86" oleans/
rv=$trusted/put24-riscv64-4d891dd/oleans
cp -a "$rv/LeanRV64D" "$rv/Sail" "$rv/Sail.olean" oleans/

build() {
    local module=$1 source=${2:-lean/$1.lean}
    mkdir -p "oleans/${module%/*}"
    timeout 180 lean -M 6000 -o "oleans/$module.olean" "$source"
}

while IFS= read -r module; do
    build "${module%.lean}" "eth/$module"
done < <(tar -tf "$eth")
for module in Proofs/Baseline Expected/QuicPut24Contract Reference/QuicCertMessage \
    Expected/QuicCertMessageReference Expected/QuicCertMessageBaseline \
    Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM \
    Expected/QuicCertMessageARM64 Expected/QuicCertMessageX86_64 Expected/QuicCertMessageRISCV64; do
    build "$module"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

module=Proofs/QuicCertMessageReference
test ! -e "lean/$module.lean"
cp "$repo/lean/$module.lean" "lean/$module.lean"
build "$module"
sha256sum -c expected-oleans.sha256 >/dev/null

timeout 180 lean -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" \
    Proofs.QuicCertMessageReference Expected.QuicCertMessageReference \
    Quic.CertMessage.wireAgrees Quic.CertMessage.WireAgrees
timeout 180 leanchecker --fresh Proofs.QuicCertMessageReference
printf 'PASS fresh Certificate reference kernel replay\n'

timeout 180 lean -M 6000 --run "$repo/tests/verification/QuicCertMessageReferenceVectors.lean"
timeout 180 lean -M 6000 --run "$repo/tests/verification/QuicCertMessageImages.lean"
python3 "$repo/tests/verification/check_cert_message_linked.py" "$evidence" linked.txt

candidate() {
    local module=$1
    test ! -e "lean/$module.lean"
    cp "$repo/lean/$module.lean" "lean/$module.lean"
    build "$module"
}

replay_profiles() {
    local isa=$1 mapping lower upper
    shift
    sha256sum -c expected-oleans.sha256 >/dev/null
    for mapping in "$@"; do
        read -r lower upper <<< "$mapping"
        timeout 180 lean -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" \
            "Proofs.QuicCertMessage$isa" "Expected.QuicCertMessage$isa" \
            "Quic.CertMessage.$isa.${lower}_equal" "Quic.CertMessage.$isa.${upper}Expected"
    done
    timeout 300 leanchecker --fresh "Proofs.QuicCertMessage$isa"
    printf 'PASS fresh Certificate %s kernel replay\n' "$isa"
}

candidate Proofs/QuicCertMessageBaseline
if [[ "$profile" == arm64 || "$profile" == all ]]; then
    for module in Steps Loop Scalar Walk Validate Emit Finish Run ''; do
        candidate "Proofs/QuicCertMessageARM64$module"
    done
    replay_profiles ARM64 'linux Linux' 'macos Macos' 'windows Windows'
fi
if [[ "$profile" == x86_64 || "$profile" == all ]]; then
    for module in Steps Loop Scalar Walk Validate Emit Finish Run ''; do
        candidate "Proofs/QuicCertMessageX86_64$module"
    done
    replay_profiles X86_64 'linux Linux' 'macos Macos' 'windows Windows'
fi
if [[ "$profile" == riscv64 || "$profile" == all ]]; then
    for module in LinuxRAM StableRAM WordRAM; do
        candidate "Proofs/RISCV64$module"
    done
    for module in Decode Steps Body Validate Memory Output Finish Header Run ''; do
        candidate "Proofs/QuicCertMessageRISCV64$module"
    done
    replay_profiles RISCV64 'linux Linux'
fi
