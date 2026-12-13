#!/usr/bin/env bash
# Rebuild the candidate-free certificate algorithm statements before adding proofs.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
evidence=$(cd -- "${1:?usage: replay_cert_alg_scoped.sh EVIDENCE_ROOT LEAN_BIN ISA}" && pwd)
lean_bin=$(cd -- "${2:?missing Lean bin directory}" && pwd)
isa=${3:?missing ISA}
trusted="$evidence/trusted"
systems=(Linux Macos Windows)
common_models=()
common_proofs=()
case "$isa" in
  arm64)
    suffix=ARM64
    vendor=put24-arm64-f237434
    vendor_modules=(Arm64)
    ;;
  x86_64)
    suffix=X86_64
    vendor=put24-x86-3a1ce9d
    vendor_modules=(X86)
    ;;
  riscv64)
    suffix=RISCV64
    vendor=put24-riscv64-4d891dd
    vendor_modules=(LeanRV64D Sail Sail.olean)
    systems=(Linux)
    common_models=(RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM)
    common_proofs=(RISCV64LinuxRAM RISCV64StableRAM RISCV64WordRAM
      QuicCertAlgRISCV64Decode QuicCertAlgRISCV64Read QuicCertAlgRISCV64Steps)
    ;;
  *) printf 'Unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac

frozen="$trusted/cert-alg-reference-04f76a6/source.tar"
expected="$trusted/cert-alg-expected-b61e26d/source.tar"
ethlib="$trusted/cert-alg-ethlib-c8ebfed/source.tar"
receipt="$evidence/integration/quic-cert-alg-linked-baad264.json"
runners="$trusted/artifacts-baad264/runners.json"
sha256sum -c <<SUMS
dbf64fff79ab7061b81857e0c265fea86784cc3b0891100c00f2b1a4e8d269c6  $frozen
a169de969db5d730192a77153561517bf6401adb37c9038b00020b951c97e4e3  $expected
e9f088b7ad322ed6f129baa59a3914254c504888f3a9ff0724328f00bae93c08  $ethlib
141f3509a562a079986605e1f870d176f1f27aa82e2e9e1ffec27d36d6fd3b44  $receipt
90b8da4bd406cf1cfa5d1e520e4e2594564164f0e4aea0433ed6531de77a7099  $runners
957353fabfb7b4c750cb375cb5505a80f116692b646956713f823fcb86639f8c  $evidence/integration/focused-images-baad264/quic_cert_alg.log
b025c5f8427d8dca2371e37615fc042ba11090a9468126877fa3c683d6377337  $evidence/integration/extended-images-baad264/quic_cert_alg_extended.log
SUMS

out=$(mktemp -d "${TMPDIR:-/tmp}/quic-cert-alg-$isa.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"
cd "$out"
export PATH="$lean_bin:$PATH" LEAN_PATH="$out/oleans"
lean --version
tar -xf "$expected"
for source in lean/Reference/QuicCertAlg.lean lean/Requirements/QuicCertAlg.lean \
  docs/reference/certificates.md include/state.inc include/quic.inc; do
  tar -xOf "$frozen" "$source" | cmp - "$source"
done
tar -xf "$ethlib"
mkdir oleans
for module in "${vendor_modules[@]}"; do cp -a "$trusted/$vendor/oleans/$module" oleans/; done

python3 <<'PYTHON'
from pathlib import Path
import hashlib
import re
import subprocess

seen = set()

def build(name):
    if name in seen or not name.startswith("EthLib."):
        return
    seen.add(name)
    source = Path(*name.split(".")).with_suffix(".lean")
    content = source.read_text()
    for dependency in re.findall(r"^(?:public )?import (\S+)", content, re.MULTILINE):
        build(dependency)
    if source.as_posix() == "EthLib/Cryptography/Secp256k1/Montgomery.lean":
        content = (content.replace("dite_eq_left", "dif_pos")
                   .replace("dite_eq_right", "dif_neg")
                   .replace("ite_eq_left", "if_pos").replace("ite_eq_right", "if_neg")
                   .replace("  rw [Nat.mul_add] at hmul",
                            "  dsimp only at hmul\n  rw [Nat.mul_add] at hmul", 1))
        compatibility_digest = "536391ca0578d042594be189ac20ac2cbbf01eafc229d0fdedf802741aa3b3e7"
        assert hashlib.sha256(content.encode()).hexdigest() == compatibility_digest
        source = Path("compatibility") / source
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(content)
    output = Path("oleans", *name.split(".")).with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["timeout", "180", "lean", "-j2", "-M", "6000", "--tstack=400000",
                    "-o", str(output), str(source)], check=True)

build("EthLib.Networking.Libp2p.Tls")
assert len(seen) == 35, seen
print("PASS pinned 35-module ETHLIB closure")
PYTHON

build() {
  local module=$1
  mkdir -p "oleans/${module%/*}"
  timeout 180 lean -j2 -M 6000 --tstack=400000 -o "oleans/$module.olean" "lean/$module.lean"
}
candidate() {
  local module=$1
  local source="lean/$module.lean"
  test ! -e "$source"
  cp "$repo/$source" "$source"
  build "$module"
}
for module in Reference/QuicCertAlg Requirements/QuicCertAlg Expected/QuicCertAlgReference \
  Proofs/Baseline Expected/QuicPut24Contract Expected/QuicCertAlgBaseline; do
  build "$module"
done
for module in "${common_models[@]}"; do build "Models/$module"; done
build "Models/QuicCertAlg$suffix"
build "Expected/QuicCertAlg${suffix}Baseline"
find oleans -name '*.olean' | LC_ALL=C sort | xargs sha256sum > expected-oleans.sha256

for module in QuicCertAlgReference QuicCertAlgBaseline "${common_proofs[@]}" "QuicCertAlg$suffix"; do
  candidate "Proofs/$module"
done
sha256sum -c expected-oleans.sha256 >/dev/null
printf 'PASS sealed expected artifacts unchanged\n'

scope() {
  timeout 90 lean -j2 -M 6000 --run "$repo/tests/runner/lean/CheckScoped.lean" "$@"
}
scope Proofs.QuicCertAlgReference Expected.QuicCertAlgReference \
  Quic.CertAlg.reference_correct Quic.CertAlg.ReferenceExpected > scope.log
for os in "${systems[@]}"; do
  scope "Proofs.QuicCertAlg$suffix" "Expected.QuicCertAlg${suffix}Baseline" \
    "Quic.CertAlg.$suffix.${os,,}_equal" "Quic.CertAlg.$suffix.${os}Expected" >> scope.log
done
sed -n '/^PASS/p' scope.log
for module in QuicCertAlgReference "QuicCertAlg$suffix"; do
  timeout 180 leanchecker --fresh "Proofs.$module" > "$module.kernel.log"
  printf 'PASS fresh kernel replay of %s\n' "$module"
done
timeout 90 lean -j2 -M 6000 --run "$repo/tests/lean/QuicCertAlgVectors.lean"

cat > Image.lean <<LEAN
import Models.QuicCertAlg$suffix

def main : IO Unit := do
  IO.FS.writeBinFile "image.bin" ⟨Quic.CertAlg.$suffix.image.toArray⟩
  for profile in ([.linuxX86, .macosX86, .windowsX86, .linuxArm, .macosArm, .windowsArm,
                    .linuxRV] : List Quic.Put24.Contract.Profile) do
    IO.println (toString (Quic.CertAlg.linkedEntry profile).toNat ++ " " ++
      toString (Quic.CertAlg.linkedCall profile).toNat)
LEAN
timeout 90 lean --run Image.lean > linked-sites.txt
python3 - "$receipt" "$evidence" "$runners" "$isa" "${systems[@]}" <<'PYTHON'
import hashlib
import json
from pathlib import Path
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
evidence = Path(sys.argv[2])
directory = evidence / "trusted/quic-cert-alg-images-baad264"
runners = json.loads(Path(sys.argv[3]).read_text())["artifacts"]
isa = sys.argv[4]
model = Path("image.bin").read_bytes()
profile_order = ("linux-x86_64", "macos-x86_64", "windows-x86_64", "linux-arm64",
                 "macos-arm64", "windows-arm64", "linux-riscv64")
sites = dict(zip(profile_order, (tuple(map(int, line.split()))
                                for line in Path("linked-sites.txt").read_text().splitlines()),
                 strict=True))

def signed(word, width):
    return (word ^ (1 << (width - 1))) - (1 << (width - 1))

for system in sys.argv[5:]:
    profile = f"{system.lower()}-{isa}"
    entry = receipt[profile]
    linked = (directory / f"{profile}.bin").read_bytes()
    runner = runners[profile]
    artifact = (evidence / runner["path"]).read_bytes()
    assert len(artifact) == runner["size"]
    assert hashlib.sha256(artifact).hexdigest() == runner["sha256"] == entry["artifact_sha256"]
    assert artifact.count(linked) == 1
    assert linked == bytes.fromhex(entry["image"])
    assert hashlib.sha256(linked).hexdigest() == entry["image_sha256"]
    assert model == linked + bytes.fromhex(entry["padding"])
    assert entry["nested"] == []
    (call,) = entry["calls"]
    assert call["caller"] == "quic_cert_check"
    site = call["site"]
    code = bytes.fromhex(call["bytes"])
    setup = call["argument_setup"]
    end = setup[0][0]
    caller_image = b""
    for address, encoding in setup:
        assert address == end
        instruction = bytes.fromhex(encoding)
        end += len(instruction)
        caller_image += instruction
    assert end == site
    caller_image += code + bytes.fromhex(call["continuation"])
    assert artifact.count(caller_image) == 1
    word = int.from_bytes(code, "little")
    if isa == "x86_64":
        assert len(code) == 5 and code[0] == 0xE8
        target = site + 5 + int.from_bytes(code[1:], "little", signed=True)
    elif isa == "arm64":
        assert len(code) == 4 and word >> 26 == 0b100101
        target = site + 4 * signed(word & 0x03FFFFFF, 26)
    else:
        assert len(code) == 4 and word & 0xFFF == 0x0EF
        displacement = ((word >> 31) << 20 | ((word >> 12) & 0xFF) << 12 |
                        ((word >> 20) & 1) << 11 | ((word >> 21) & 0x3FF) << 1)
        target = site + signed(displacement, 21)
    assert (target, site) == (entry["entry"], call["site"]) == sites[profile]
    print(f"PASS linked image and call target {profile}")
PYTHON
sha256sum image.bin expected-oleans.sha256
