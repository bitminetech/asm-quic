#!/usr/bin/env bash
# Fetch exactly the source trees used for this ISA. Never load a model cache.
set -euo pipefail
isa=${1:?ISA}
root=${2:?model directory}

checkout_model() {
    local repo=$1 name=$2 commit=$3 dest="$root/$2-$3"
    git init --quiet "$dest"
    git -C "$dest" fetch --quiet --no-tags --depth=1 "https://github.com/$repo.git" "$commit"
    git -C "$dest" checkout --quiet --detach "$commit"
}

case "$isa" in
    arm64)
        ;;
    x86_64)
        checkout_model jyh/x86lean x86lean 2a32a6ec0b5ddfe625f3720ac647082830390917
        ;;
    riscv64)
        checkout_model rems-project/lean-sail lean-sail 079463134b9c50450b8393e1566a09fc492a34d9
        checkout_model opencompl/sail-riscv-lean sail-riscv-lean 51c635c460125ac87955d061fcd902ce03b8011f
        ;;
    *) echo "unknown ISA: $isa" >&2; exit 2 ;;
esac

# The shared scalar SHA-256 proof uses Arm64.Memory as its byte view on
# all three ISAs. Each proof also imports the target's instruction model.
checkout_model google-deepmind/code-verification arm64 b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b
