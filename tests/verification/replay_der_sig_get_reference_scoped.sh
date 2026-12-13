#!/usr/bin/env bash
# Rebuild the pinned reference closure and audit both directions of agreement.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_der_sig_get_reference_scoped.sh EVIDENCE_ROOT LEAN_BIN}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
trusted="$evidence/trusted"
out=$(mktemp -d "${TMPDIR:-/tmp}/der-sig-get-reference.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version

unpack() {
    local archive="$trusted/$1/source.tar"
    printf '%s  %s\n' "$2" "$archive" | sha256sum -c
    tar -xf "$archive"
}

unpack der-sig-get-reference-expected-1e82a08 bd539fc1ee75fceecd6a20a53082edd71a1cb1c74450812bc2056b55d1a8576e
unpack der-int-put-ethlib-c8ebfed 9025e628ee8728bcf727db3d8c57ac66249efbaa133107c7666196f3987cfbbe

build() {
    local module=$1 source=$2
    mkdir -p "oleans/${module%/*}"
    timeout 240 lean -M 6000 -s 131072 -DwarningAsError=true -o "oleans/$module.olean" "$source"
}

for module in EthLib/Base/ByteOrder EthLib/Serialization/Der; do
    cmp "$module.lean" "$trusted/ethlib-c8ebfed/$module.lean"
    build "$module" "$module.lean"
done
for module in Reference/QuicDerIntPut Reference/QuicDerIntGet Reference/QuicDerSigGet Expected/QuicDerSigGetReference; do
    cmp "lean/$module.lean" "$repo/lean/$module.lean"
    build "$module" "lean/$module.lean"
done
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in Requirements/QuicDerIntGet Proofs/QuicDerIntPutReference Proofs/QuicDerIntGetReference Proofs/QuicDerSigGetReference; do
    test ! -e "lean/$module.lean"
    mkdir -p "lean/${module%/*}"
    cp "$repo/lean/$module.lean" "lean/$module.lean"
    build "$module" "lean/$module.lean"
done
sha256sum -c expected-oleans.sha256 >/dev/null

cp "$repo/tests/runner/lean/CheckScoped.lean" .
cp "$repo/tests/runner/lean/QuicDerSigGetVectors.lean" .
lean --run CheckScoped.lean Proofs.QuicDerSigGetReference Expected.QuicDerSigGetReference \
    Quic.DerSigGet.accepted_agrees Quic.DerSigGet.AcceptedAgrees | sed -n '/^PASS/p'
lean --run CheckScoped.lean Proofs.QuicDerSigGetReference Expected.QuicDerSigGetReference \
    Quic.DerSigGet.ethlib_accepted Quic.DerSigGet.EthlibAccepted | sed -n '/^PASS/p'
timeout 600 leanchecker --fresh Proofs.QuicDerSigGetReference
printf 'PASS kernel replay DER signature reference agreement\n'
timeout 240 lean -M 6000 -s 131072 --run QuicDerSigGetVectors.lean
