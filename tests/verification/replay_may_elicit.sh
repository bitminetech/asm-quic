#!/usr/bin/env bash
# Rebuild the candidate-free expected modules and kernel-replay one ISA.
# Usage: replay_may_elicit.sh FV_ROOT LEAN_BIN_DIRECTORY ISA
set -euo pipefail
root=$(cd "$1" && pwd)
lean_bin=$(cd "$2" && pwd)
isa=$3
candidate=$(cd "$(dirname "$0")/../.." && pwd)
ring_seal="$root/trusted/ring-free-baseline-expected-f653f48"
seal="$root/trusted/may-elicit-linked-expected-fe41de4"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

case "$isa" in
  arm64)
    shared=arm64-f237434
    profile=ARM64
    ring_digest=a78dd0d12f7d8013338dc863852b730e8d2e0b99dbd290a5f7e770bc9ebc7656 ;;
  x86_64)
    shared=x86-3a1ce9d
    profile=X86_64
    ring_digest=09213db91c31dacdac1f184c51deb140779f1f7a712f01bccdf2576abd415e44 ;;
  riscv64)
    shared=riscv64-4d891dd
    profile=RISCV64
    ring_digest=b3851743dd1603b9f8058021142ffb5f2b59851a6b0c4987544a02d0c800a9c6 ;;
  *) printf 'unsupported ISA %s\n' "$isa" >&2; exit 2 ;;
esac
export PATH="$lean_bin:$PATH"
export LEAN_PATH="$work/oleans"
mkdir -p "$work/source" "$LEAN_PATH"/{Expected,Reference,Proofs}
printf '%s  %s\n' "$ring_digest" "$ring_seal/$isa-expected-oleans.tar.gz" |
  sha256sum -c -
printf '%s  %s\n' b2c66017c03545a161aef6e7fa520f050428b67549e84ce48b2fcc719d9f33e2 "$seal/source.tar" |
  sha256sum -c -
tar -xf "$seal/source.tar" -C "$work/source"
tar -xf "$ring_seal/$isa-expected-oleans.tar.gz" -C "$LEAN_PATH"
cp -a --update=none "$root/trusted/put24-$shared/oleans/." "$LEAN_PATH/"
cd "$work/source/lean"
for module in Reference/QuicMayElicit Expected/QuicMayElicit Expected/QuicMayElicitLinked; do
  lean -o "$LEAN_PATH/$module.olean" "$module.lean"
done
(
  cd "$LEAN_PATH/Expected"
  sha256sum -c <<'PINS'
0491204b8bed2056396f15013f58ef1330ae9594a73e19322a102115a5b03bea  QuicMayElicit.olean
e880ecc306cd3491ba1cb9d82fa42a2e6576ea10f37d4d74132c0fa16b24aabe  QuicMayElicitLinked.olean
PINS
)
# Ring-free proof dependencies are replayed with the candidate. The independently
# sealed ring-free model and expected modules above remain the imported interface.
cp -a --update=none "$root/quic_ring_free_baseline/dev-$isa/Proofs/." "$LEAN_PATH/Proofs/"
cd "$candidate/lean"
for module in QuicMayElicit QuicMayElicitLinked "QuicMayElicit$profile"; do
  lean -o "$LEAN_PATH/Proofs/$module.olean" "Proofs/$module.lean"
done
leanchecker --fresh "Proofs.QuicMayElicit$profile"
printf 'PASS fresh admission composition replay on %s\n' "$isa"

if [[ "$isa" = arm64 ]]; then
  arm_seal="$root/trusted/may-elicit-arm64-frame-expected-c935379/source.tar"
  printf '%s  %s\n' e451cf28b540d2d1016d43875f1631e9066ecd934522bcaef7a453c1de5f68be "$arm_seal" |
    sha256sum -c -
  tar -xf "$arm_seal" -C "$work/source"
  cd "$work/source/lean"
  lean -o "$LEAN_PATH/Expected/QuicMayElicitARM64Frame.olean" Expected/QuicMayElicitARM64Frame.lean
  printf '%s  %s\n' df8126e2145ef7b07c0ec31749193fb01583abbcba1a42f1790588892fd76798 \
    "$LEAN_PATH/Expected/QuicMayElicitARM64Frame.olean" | sha256sum -c -
  cd "$candidate/lean"
  lean -s 65536 -o "$LEAN_PATH/Proofs/QuicMayElicitARM64Prefix.olean" Proofs/QuicMayElicitARM64Prefix.lean
  leanchecker --fresh Proofs.QuicMayElicitARM64Prefix
  printf 'PASS fresh ARM64 fetched admission prefix replay\n'
  arm_exit_seal="$root/trusted/may-elicit-arm64-exit-expected-2a41358/source.tar"
  printf '%s  %s\n' 20ae99644dc86ca6f7c44d2b13f63e5af451b2388108f72eca3495da7112f976 "$arm_exit_seal" |
    sha256sum -c -
  tar -xf "$arm_exit_seal" -C "$work/source"
  cd "$work/source/lean"
  lean -o "$LEAN_PATH/Expected/QuicMayElicitARM64Exit.olean" Expected/QuicMayElicitARM64Exit.lean
  printf '%s  %s\n' 76e9c979b249bf5b90b4587093c9f77bbd3eab3d3caed004e7024416a3c06453 \
    "$LEAN_PATH/Expected/QuicMayElicitARM64Exit.olean" | sha256sum -c -
  cd "$candidate/lean"
  lean -s 65536 -o "$LEAN_PATH/Proofs/QuicMayElicitARM64Epilogue.olean" Proofs/QuicMayElicitARM64Epilogue.lean
  leanchecker --fresh Proofs.QuicMayElicitARM64Epilogue
  printf 'PASS fresh ARM64 fetched admission epilogue replay\n'
fi

if [[ "$isa" = x86_64 ]]; then
  x86_seal="$root/trusted/may-elicit-x86-frame-expected-7284f0b/source.tar"
  printf '%s  %s\n' b75442a39f42f08c24732a722c5f8507d00154bd1cf31035837035fc85852c24 "$x86_seal" |
    sha256sum -c -
  tar -xf "$x86_seal" -C "$work/source"
  cd "$work/source/lean"
  lean -o "$LEAN_PATH/Expected/QuicMayElicitX86Frame.olean" Expected/QuicMayElicitX86Frame.lean
  printf '%s  %s\n' 63ee02c2ba1798e7540173f01f463bef892b4b74d646cf63c388b3a175f8a480 \
    "$LEAN_PATH/Expected/QuicMayElicitX86Frame.olean" | sha256sum -c -
  cd "$candidate/lean"
  lean -o "$LEAN_PATH/Proofs/QuicMayElicitX86Prefix.olean" Proofs/QuicMayElicitX86Prefix.lean
  leanchecker --fresh Proofs.QuicMayElicitX86Prefix
  printf 'PASS fresh x86-64 fetched admission prefix replay\n'
  x86_exit_seal="$root/trusted/may-elicit-x86-exit-expected-5819a7d/source.tar"
  printf '%s  %s\n' dc775b6f37fa96097bb7e497f8c7fc39e192891262ec7ab6ee8e3ee4f34fe99d "$x86_exit_seal" |
    sha256sum -c -
  tar -xf "$x86_exit_seal" -C "$work/source"
  cd "$work/source/lean"
  lean -o "$LEAN_PATH/Expected/QuicMayElicitX86Exit.olean" Expected/QuicMayElicitX86Exit.lean
  printf '%s  %s\n' 2cf33794095458f8948c12f7088a27e3871cb87477a600e255a78fb92daf209b \
    "$LEAN_PATH/Expected/QuicMayElicitX86Exit.olean" | sha256sum -c -
  cd "$candidate/lean"
  lean -s 65536 -o "$LEAN_PATH/Proofs/QuicMayElicitX86Epilogue.olean" Proofs/QuicMayElicitX86Epilogue.lean
  leanchecker --fresh Proofs.QuicMayElicitX86Epilogue
  printf 'PASS fresh x86-64 fetched admission epilogue replay\n'
fi
