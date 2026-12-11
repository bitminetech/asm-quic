#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 4 ]]; then
  printf 'Usage: %s WORKSPACE LEAN_BIN LINKED_REPORT OUTPUT_DIRECTORY\n' "$0" >&2
  exit 2
fi
repo=$(cd "$(dirname "$0")/../.." && pwd)
workspace=$(cd "$1" && pwd)
lean_bin=$(cd "$2" && pwd)
export PATH="$lean_bin:$PATH"
if [[ $("$lean_bin/lean" --version) != 'Lean (version 4.29.1,'* ]]; then
  printf 'The registration requires Lean 4.29.1.\n' >&2
  exit 1
fi
linked_report=$(realpath "$3")
mkdir -p "$4"
output=$(cd "$4" && pwd)
trusted="$workspace/trusted"
fresh=$(mktemp -d "$output/replay.XXXXXX")
printf 'Replay files: %s\n' "$fresh"
checker="$fresh/CheckScoped.lean"
cp "$repo/tests/runner/lean/CheckScoped.lean" "$checker"

seal() {
  local archive="$trusted/$1/source.tar"
  printf '%s  %s\n' "$2" "$archive" | sha256sum -c
  tar --warning=no-unknown-keyword -xf "$archive" -C "$fresh"
}

# The frozen overlays provide the statements, byte models, and reference
# independently of the candidate proof sources copied below.
seal range-remove-baseline-expected-a281971 9e7e33b13145c6c746e8f44525967c6623fa9ca6fb5a25b11cbfb763cf136279
seal copy-x86-scoped-expected-9981046 895e1532d50bac5fcc70b13d1b9f008e3994b00e36e6a64771c1908111d12ef8
seal copy-arm-rv-scoped-expected-cd8a6e1 db6fd8f4f8a74be3527922b8db1103c7e54681deeb2a8d3f0f06e9d068ad48a6
seal copy-x86-determinate-expected-b2cd041 144dbd481eae7b877c962e2800791da6fa75d563635241076319fa5e046ce3d5
seal copy-arm-frame-expected-3b0b0b7 73cb65605b85d5c663e91dc01ad6571912d2cb55f778d51746ce40d1a49bf767
seal copy-rv-control-expected-8f67d3a ef522bb4f8494febda464b8bbf6eb49e2a881e3ecf04d67b467c9127e29c0e9c
seal copy-rv-mapped-expected-6a71a69 b7f469a36016045ea541da0c6b4c3fe78ce1db1f80729728c305e8b2cdad4cfd
seal copy-rv-observed-call-expected-635bf74 7a5205c15d896f38ec9c1cc3a2c30187daa4cf08c93a37709d4b236bac3a13fd
seal copy-x86-baseline-expected-33ad543 e819c55e1f53c6962786a78e4e5efe73be642134a3e0e598880cadcb37c93ecf
seal copy-arm-baseline-expected-5c5e87a 3248729d3316e06940bf68927f14d1c1a5081cfde3a621e8902c035cc4f16b0a
seal copy-rv-baseline-expected-4b56d8a 72d22d394252bf0d646afd6406850a8f6e5391745a968c76b635e29b3ed369f0

patch_file="$trusted/copy-x86-scoped-expected-9981046/ethlib-lean429.patch"
printf '%s  %s\n' 86b7a222cee197e20e60e6127ef5d40fb189c490b34d443d8112242ef1fc306a "$patch_file" | sha256sum -c
cp "$fresh/EthLib/Base/Bytes.lean" "$fresh/Bytes.exact.lean"
patch --quiet "$fresh/EthLib/Base/Bytes.lean" "$patch_file"
cp "$repo"/lean/Proofs/QuicCopy*.lean "$fresh/lean/Proofs/"
cp "$repo"/lean/Proofs/RISCV64{LinuxRAM,StableRAM,WordRAM}.lean "$fresh/lean/Proofs/"
printf '%s  %s\n' 6f0647cc4ca0b4b15db734efc03888eae2c37b925ab6511f11b9af25b4d5fa96 \
  "$repo/lean/Models/RISCV64WordRAM.lean" | sha256sum -c
cp "$repo/lean/Models/RISCV64WordRAM.lean" "$fresh/lean/Models/"

compile() {
  local mod
  for mod do
    "$lean_bin/lean" --trust=0 -s 262144 "$mod.lean" -o "$fresh/oleans/$mod.olean"
  done
}

registration() {
  local isa=$1 suffix=$2 namespace=$3
  shift 3
  local expected="Expected/QuicCopy${suffix}Baseline"
  local provider="Proofs/QuicCopy${suffix}Baseline"
  local prefix="Quic.Copy.$namespace"
  compile "$expected" "$provider"
  local declarations="$fresh/$isa.lean"
  printf 'import %s\n' "${expected//\//.}" > "$declarations"
  local row os profile title model expression pad
  for row do
    os=${row%:*}
    profile=${row#*:}
    case "$os" in
      linux) title=Linux ;;
      windows) title=Windows ;;
      macos) title=Macos ;;
    esac
    (cd "$fresh"; "$lean_bin/lean" --trust=0 --run "$checker" "${provider//\//.}" "${expected//\//.}" \
      "$prefix.${os}_equal" "$prefix.${title}Expected")
    model="($prefix.registered .$os)"
    expression="$prefix.image"
    pad="([] : List Nat)"
    if [[ "$isa" == riscv64 ]]; then
      model="$prefix.registered"
      expression="(($prefix.imageBytes.take $prefix.bodyLength).map UInt8.ofBitVec)"
      pad="(($prefix.imageBytes.drop $prefix.bodyLength).map BitVec.toNat)"
    fi
    cat >> "$declarations" <<LEAN
example : $model.image = $expression := rfl
#eval IO.FS.writeFile "$fresh/$os-$isa.registration" (reprStr (
  (Quic.Copy.Registered.linkedEntry .$profile).toNat,
  Quic.Copy.Registered.callCount .$profile,
  ($prefix.ordinary 0).map BitVec.toNat,
  $pad))
#eval IO.FS.writeBinFile "$fresh/$os-$isa.image" ⟨$expression.toArray⟩
LEAN
  done
  (cd "$fresh"; "$lean_bin/lean" --trust=0 "$declarations")
  "$lean_bin/leanchecker" --fresh "${provider//\//.}"
  for row do
    cmp "$fresh/${row%:*}-$isa.image" "$trusted/copy-images-2dfe5f7/$isa.bin"
  done
}

mkdir -p "$fresh"/oleans/{EthLib/Base,Expected,Models,Proofs,Reference}
cd "$fresh/lean"
export LEAN_PATH="$fresh/oleans:$trusted/put24-x86-3a1ce9d/oleans"
(cd "$fresh"; "$lean_bin/lean" --trust=0 EthLib/Base/Bytes.lean -o oleans/EthLib/Base/Bytes.olean)
compile Proofs/Baseline Reference/QuicCopy Expected/QuicCopyContract Expected/QuicPut24Contract \
  Expected/QuicCopyBaseline Proofs/QuicCopyReference Proofs/QuicCopyBaseline
(cd "$fresh"; "$lean_bin/lean" --trust=0 --run "$checker" Proofs.QuicCopyReference \
  Expected.QuicCopyContract Quic.Copy.referenceBytes Quic.Copy.ReferenceExpected)
compile Models/QuicCopyX86_64 Expected/QuicCopyX86_64 Proofs/QuicCopyX86_64
registration x86_64 X86 X86_64 linux:linuxX86 windows:windowsX86 macos:macosX86

export LEAN_PATH="$fresh/oleans:$trusted/put24-arm64-f237434/oleans"
compile Models/QuicCopyARM64 Expected/QuicCopyARM64 Proofs/QuicCopyARM64
registration arm64 ARM64 ARM64 linux:linuxArm windows:windowsArm macos:macosArm

export LEAN_PATH="$fresh/oleans:$trusted/put24-riscv64-4d891dd/oleans"
compile Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM \
  Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM \
  Models/QuicCopyRISCV64 Expected/QuicCopyRISCV64Decode Expected/QuicCopyRISCV64Fetch \
  Proofs/QuicCopyRISCV64Decode Proofs/QuicCopyRISCV64Fetch Expected/QuicCopyRISCV64Word \
  Proofs/QuicCopyRISCV64Word Expected/QuicCopyRISCV64RAM Proofs/QuicCopyRISCV64RAM \
  Expected/QuicCopyRISCV64Loop Proofs/QuicCopyRISCV64Loop
registration riscv64 RISCV64 RISCV64 linux:linuxRV

python3 "$repo/tests/verification/check_copy_registration.py" "$trusted/artifacts-2dfe5f7/runners.json" \
  "$workspace" "$linked_report" "$fresh" > "$output/registrations.jsonl"
cat "$output/registrations.jsonl"
