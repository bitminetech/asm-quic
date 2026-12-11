#!/usr/bin/env bash
# Replay the three ISA proofs and bind their images to seven development runners.
set -euo pipefail
verify=$(cd -- "$(dirname -- "$0")" && pwd)
trusted=$(cd -- "$1" && pwd)
lean_bin=$(cd -- "$2" && pwd)
artifact_root=$(cd -- "$3" && pwd)
objdump=$(realpath -- "$4")
out=$(mktemp -d "${TMPDIR:-/tmp}/range-remove-all.XXXXXXXX")
printf 'Evidence directory %s\n' "$out"

(
  cd "$artifact_root"
  python3 -B -E "$verify/check_range_remove_linked.py" . \
    "$trusted/artifacts-702a758/runners.json" "$trusted/range-remove-images-702a758" "$objdump"
) > "$out/linked.json"
printf '%s  %s\n' \
  54e55ed2bcafc6e5c0d18a4fe2af8f004c674e0f0c2e97080e0231cc4cd2e369 "$out/linked.json" | sha256sum -c

export RANGE_REMOVE_REGISTRATION_DIR="$out/registered"
mkdir "$RANGE_REMOVE_REGISTRATION_DIR"

replay_isa() {
  local target=$1 driver replay log
  case "$target" in
    arm64) driver=replay_range_remove_scoped.sh ;;
    x86_64) driver=replay_range_remove_x86.sh ;;
    riscv64) driver=replay_range_remove_rv64.sh ;;
  esac
  for replay in 1 2 3; do
    log="$out/$target-$replay.log"
    if ! bash "$verify/$driver" "$trusted" "$lean_bin" > "$log" 2>&1; then
      cat "$log" >&2
      return 1
    fi
    printf 'PASS %s replay %s (%s)\n' "$target" "$replay" "$log"
  done
}

pids=()
for target in arm64 x86_64 riscv64; do
  replay_isa "$target" &
  pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
  wait "$pid" || failed=1
done
if (( failed )); then
  exit 1
fi
python3 -B -E "$verify/check_range_remove_registration.py" "$out/linked.json" \
  "$trusted/artifacts-702a758/runners.json" "$RANGE_REMOVE_REGISTRATION_DIR" | tee "$out/registered.jsonl"
printf 'PASS registered development baselines for seven exact runners\n'
