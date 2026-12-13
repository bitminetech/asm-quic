#!/usr/bin/env bash
set -euo pipefail

base="$HOME/asm-quic-fv-01a25fb2"
lane="$base/quic-cid-put-aligned-agent"
trusted="$base/trusted"
export PATH="$HOME/.cache/asm-lean/lean-4.29.1/bin:/usr/bin:/bin"
ulimit -s unlimited

seal="$trusted/cid-put-aligned-418e77d/source.tar"
reference="$trusted/cid-put-reference-3fc060b/source.tar"
candidate="$lane/candidate-418e77d.tar"
vector_source="$lane/QuicCidPutVectors.lean"
manifest="$trusted/artifacts-6daaf54/runners.json"
calls="$base/integration/quic-cid-put-linked-6daaf54.json"
staging="$base/integration/quic-cid-put-staging-linked-6daaf54.json"
ethlib="$trusted/ethlib-c8ebfed"

printf '%s  %s\n' \
  dcdc66650afe66c134d15da6b6c6f7c2dea180cf2ba56df075466fc3155f671f "$seal" \
  6b1cf92e3a8899af1c8d4de66473fb18e4ae6c9a56debe34962ab10521853425 "$reference" \
  8cedf895ce719a07a5fa66a0daa0d69731e75a151d8cb5db72783c4a40bc53dc "$vector_source" \
  41aff3f072775eb296e479e15a8e065e7c771b4c37cb4c19fc604eed76a5762e "$candidate" \
  8eb4b73f71e22530e98cb5ad2c0d5cb9dbafaee82fffa0334cbaed9f02e009aa "$manifest" \
  1bd200ec44ca2b4da6ed32c6afd1d5c88511e2672d726bd4064be2bb84c1c12b "$calls" \
  1655ef2c0f0f11bf8ff67fe3ff30742759df6edfded9e379d1436126b7fd6465 "$staging" | sha256sum -c
sha256sum "$candidate" "$0"
[[ $(git -C "$ethlib" rev-parse HEAD) == c8ebfeda63e6603abb6e4db4531f2888bc6b49ec ]]
lean --version | grep -F "version 4.29.1"

work=$(mktemp -d "$lane/replay-418e77d.XXXXXX")
echo "$work"
cd "$work"
mkdir -p sealed frozen_reference candidate olean
tar xf "$seal" -C sealed
tar xf "$reference" -C frozen_reference
printf '%s  %s\n' \
  f3fb8f14a3c84feb98443339a7a13d1059a3960e2e8c86287a0b3344f3a77403 sealed/lean/Expected/QuicCidPutContract.lean \
  56f4cb6b2cd7f5901af393bc15ea7ac13bb59a668ca7802beb9307522174a5ef sealed/lean/Imports/ethlib/EthLib/Base/Bytes.lean \
  43d563da9b57117d205122217f99caf2a9550427ce9394e0f024729ca3d6d709 sealed/lean/Expected/QuicCidPutLinked.lean |
  sha256sum -c
cmp sealed/lean/Reference/QuicCidPut.lean frozen_reference/lean/Reference/QuicCidPut.lean
cmp sealed/lean/Imports/ethlib/EthLib/Base/ByteOrder.lean frozen_reference/lean/Imports/ethlib/EthLib/Base/ByteOrder.lean
cmp sealed/lean/Imports/ethlib/EthLib/Base/ByteOrder.lean "$ethlib/EthLib/Base/ByteOrder.lean"
for cache in "$trusted/put24-x86-3a1ce9d/oleans" "$trusted/put24-arm64-f237434/oleans" "$trusted/put24-riscv64-4d891dd/oleans" "$base/quic_copy/oleans"; do
  cp -as --update=none "$cache/." olean/
done
rm -f olean/{Expected,Models,Proofs,Reference}/QuicCidPut*
export LEAN_PATH="$work/olean"

declare -A done
phase=sealed
build() {
  local mod="$1" src='' dep
  [[ ${done[$mod]:-} ]] && return 0
  if [[ -f "sealed/lean/$mod.lean" ]]; then src=sealed/lean
  elif [[ -f "sealed/lean/Imports/ethlib/$mod.lean" ]]; then src=sealed/lean/Imports/ethlib
  elif [[ "$phase" == candidate && -f "candidate/lean/$mod.lean" ]]; then src=candidate/lean
  else
    return 0
  fi
  while read -r dep; do
    build "${dep//.//}"
  done < <(sed -n 's/^import \([^ ]*\).*$/\1/p' "$src/$mod.lean")
  rm -f "olean/$mod.olean"
  mkdir -p "olean/$(dirname "$mod")"
  printf 'Build %s from %s\n' "$mod" "$src"
  timeout 600 lean --trust=0 -j 1 -s 1048576 -M 6000 -DwarningAsError=true --root="$src" -o "olean/$mod.olean" "$src/$mod.lean"
  done[$mod]=1
}

while read -r source; do
  mod=${source#sealed/lean/}
  mod=${mod#Imports/ethlib/}
  build "${mod%.lean}"
done < <(find sealed -type f -name '*.lean' | sort)
find olean -name '*.olean' -type f -print0 | sort -z | xargs -0 sha256sum > expected.sha256
test ! -e olean/Proofs/QuicCidPutLinked.olean
timeout 600 lean --trust=0 -j 1 -M 6000 --run "$vector_source" | tee FocusedVectors.log

tar xf "$candidate" -C candidate
phase=candidate
for isa in X86_64 ARM64 RISCV64; do
  build "Proofs/QuicCidPut$isa"
done
build Proofs/QuicCidPutLinked
sha256sum --quiet -c expected.sha256
for row in linux_x86:LinuxX86 windows_x86:WindowsX86 macos_x86:MacosX86 linux_arm:LinuxArm windows_arm:WindowsArm macos_arm:MacosArm linux_rv:LinuxRV; do
  timeout 600 lean --trust=0 -j 1 -s 1048576 -M 6000 --run candidate/tests/runner/lean/CheckScoped.lean \
    Proofs.QuicCidPutLinked Expected.QuicCidPutLinked \
    "Quic.CidPut.Linked.${row%:*}_equal" "Quic.CidPut.Linked.${row#*:}Expected" > "${row%:*}.audit"
  sed -n '1p' "${row%:*}.audit"
done
timeout 600 leanchecker --fresh Proofs.QuicCidPutLinked
echo 'PASS fresh kernel Proofs.QuicCidPutLinked'
sha256sum ./*.audit FocusedVectors.log
