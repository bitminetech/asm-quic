#!/bin/sh
# Trusted CI entry point. Invoke a reviewed copy from outside the candidate.
# Usage: [--target put16|put24] trusted-dir candidate-proof-dir runner config-name config-sha256 image@sha256:...
# The trusted caller pins this script, the verifier closure, the config digest,
# and the image digest. The config must name the exact CI-produced ELF digest.
set -eu
target=put16
if [ "${1-}" = --target ]; then
    [ "$#" -ge 2 ] || { echo 'missing target' >&2; exit 2; }
    target=$2
    shift 2
fi
case "$target" in put16|put24) ;; *) echo 'unsupported target' >&2; exit 2 ;; esac
[ "$#" -eq 6 ] || { echo 'expected trusted-dir candidate-proof-dir runner config-name config-sha256 image@sha256:...' >&2; exit 2; }
trusted=$(cd "$1" && pwd -P)
candidate=$(cd "$2" && pwd -P)
artifact=$(cd "$(dirname "$3")" && pwd -P)/$(basename "$3")
config=$4
config_sha=$5
image=$6
case "$config" in */*|.*|'') echo 'config must be a file name' >&2; exit 2 ;; esac
printf '%s\n' "$config_sha" | grep -Eq '^[0-9a-f]{64}$' || { echo 'invalid config SHA-256' >&2; exit 2; }
printf '%s\n' "$image" | grep -Eq '^.+@sha256:[0-9a-f]{64}$' || { echo 'CI image must have an immutable SHA-256 digest' >&2; exit 2; }
[ -f "$trusted/$config" ] && [ -f "$artifact" ] || { echo 'missing config or ELF artifact' >&2; exit 2; }
docker run --rm --network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges \
    --pids-limit=256 --tmpfs /tmp:rw,nosuid,nodev,size=2g,mode=1777 \
    --user "$(id -u):$(id -g)" \
    --mount "type=bind,src=$trusted,dst=/trusted,readonly" \
    --mount "type=bind,src=$candidate,dst=/candidate,readonly" \
    --mount "type=bind,src=$artifact,dst=/runner,readonly" \
    "$image" python3 /trusted/verifier/tests/runner/check_put16_arm64_equal.py \
    --target "$target" --config "/trusted/$config" --config-sha256 "$config_sha" \
    --trusted-oleans /trusted/oleans --lean-bin /opt/lean/bin/lean \
    --candidate-dir /candidate --image /trusted/expected-image.bin --artifact /runner
