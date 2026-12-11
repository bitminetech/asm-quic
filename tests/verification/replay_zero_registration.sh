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
printf '%s  %s\n' \
  3e0d0d3d801675359f2d4cf9815bfdb417b20b92fdd9d48b3b14c95bbae28bbf "$lean_bin/lean" \
  1f389d542a5107452022674e0006ad8bca843584e2229e6a14793117788bbee3 "$lean_bin/leanchecker" | sha256sum -c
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
seal zero-x86-baseline-expected-44b9acb 1a2fb66a2c62fd85b1ca6a6558acff23e11036d3e926ee4e1c88d797c6f34c26
seal zero-arm-baseline-expected-f7e0128 c70ddd301884e270c8af5a64522ff0f802611b3d0ac9f68cdcc4596c9b5f348f
seal zero-rv-baseline-expected-591461e 0f03612c279a79341a1c5e006f38a6d2434ed0d52b14812d818345bfa6cd9e06

patch_file="$trusted/copy-x86-scoped-expected-9981046/ethlib-lean429.patch"
printf '%s  %s\n' 86b7a222cee197e20e60e6127ef5d40fb189c490b34d443d8112242ef1fc306a "$patch_file" | sha256sum -c
printf '%s  %s\n' 2dfdb04016ba5e7516e3740e99ff9f2238c572e3df3896c851376bf35481984b \
  "$fresh/EthLib/Base/Bytes.lean" | sha256sum -c
cp "$fresh/EthLib/Base/Bytes.lean" "$fresh/Bytes.exact.lean"
patch --quiet "$fresh/EthLib/Base/Bytes.lean" "$patch_file"
cp "$repo"/lean/Proofs/QuicZero*.lean "$fresh/lean/Proofs/"
(
  cd "$repo"
  sha256sum -c "$repo/tests/verification/quic-zero-ram-sources.sha256"
)
cp "$repo"/lean/Proofs/RISCV64{LinuxRAM,StableRAM,WordRAM}.lean "$fresh/lean/Proofs/"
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
  local expected="Expected/QuicZero${suffix}Baseline"
  local provider="Proofs/QuicZero${suffix}Baseline"
  local prefix="Quic.Zero.$namespace"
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
  (Quic.Zero.Registered.linkedEntry .$profile).toNat,
  Quic.Zero.Registered.callCount .$profile,
  ($prefix.ordinary 0).map BitVec.toNat,
  $pad))
#eval IO.FS.writeBinFile "$fresh/$os-$isa.image" ⟨$expression.toArray⟩
LEAN
  done
  (cd "$fresh"; "$lean_bin/lean" --trust=0 "$declarations")
  "$lean_bin/leanchecker" --fresh "${provider//\//.}"
  for row do
    cmp "$fresh/${row%:*}-$isa.image" "$trusted/zero-images-e3c5e43/$isa.bin"
  done
}

mkdir -p "$fresh"/oleans/{EthLib/Base,Expected,Models,Proofs,Reference}
cd "$fresh/lean"
export LEAN_PATH="$fresh/oleans:$trusted/put24-x86-3a1ce9d/oleans"
(cd "$fresh"; "$lean_bin/lean" --trust=0 EthLib/Base/Bytes.lean -o oleans/EthLib/Base/Bytes.olean)
compile Proofs/Baseline Reference/QuicZero Expected/QuicZeroContract Expected/QuicPut24Contract \
  Expected/QuicZeroBaseline Proofs/QuicZeroReference Proofs/QuicZeroBaseline
(cd "$fresh"; "$lean_bin/lean" --trust=0 --run "$checker" Proofs.QuicZeroReference \
  Expected.QuicZeroContract Quic.Zero.referenceBytes Quic.Zero.ReferenceExpected)
"$lean_bin/leanchecker" --fresh Proofs.QuicZeroReference
compile Models/QuicZeroX86_64 Expected/QuicZeroX86_64 Proofs/QuicZeroX86_64
registration x86_64 X86 X86_64 linux:linuxX86 windows:windowsX86 macos:macosX86

export LEAN_PATH="$fresh/oleans:$trusted/put24-arm64-f237434/oleans"
compile Models/QuicZeroARM64 Expected/QuicZeroARM64 Proofs/QuicZeroARM64
registration arm64 ARM64 ARM64 linux:linuxArm windows:windowsArm macos:macosArm

export LEAN_PATH="$fresh/oleans:$trusted/put24-riscv64-4d891dd/oleans"
compile Models/RISCV64LinuxRAM Models/RISCV64StableRAM Models/RISCV64WordRAM \
  Proofs/RISCV64LinuxRAM Proofs/RISCV64StableRAM Proofs/RISCV64WordRAM \
  Models/QuicZeroRISCV64 Expected/QuicZeroRISCV64Decode Expected/QuicZeroRISCV64Fetch \
  Proofs/QuicZeroRISCV64Decode Proofs/QuicZeroRISCV64Fetch Expected/QuicZeroRISCV64Word \
  Proofs/QuicZeroRISCV64Word Expected/QuicZeroRISCV64RAM Proofs/QuicZeroRISCV64RAM \
  Expected/QuicZeroRISCV64Loop Proofs/QuicZeroRISCV64Loop
registration riscv64 RISCV64 RISCV64 linux:linuxRV

python3 "$repo/tests/verification/check_zero_registration.py" "$trusted/artifacts-e3c5e43/runners.json" \
  "$workspace" "$linked_report" "$fresh" > "$output/registrations.jsonl"
cat "$output/registrations.jsonl"
