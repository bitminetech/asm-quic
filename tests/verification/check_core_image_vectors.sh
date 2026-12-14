#!/usr/bin/env bash
set -euo pipefail

# Replay a core body with no external data relocations, optionally including
# leaf callees at their original displacements.
# This exercises the function's own ABI, not native loaders or OS adapters.
if [ "$#" -ne 6 ]; then
  echo 'usage: check_core_image_vectors.sh FUNCTION EVIDENCE_ROOT LLVM_BIN LLVM_OBJCOPY QEMU_AARCH64 QEMU_RISCV64' >&2
  exit 2
fi
symbol=$1
fixture_name=${symbol#quic_}
shift
callee=
case "$symbol" in
  quic_equal) tag=a9e70b6; cases=2407 ;;
  quic_append_in) tag=990577e; cases=29828; callee=quic-tls-append-images-990577e
    receipt=71d11381830d3803f406f6e73c8990fcc5fb30fd2958b851c433a7c9f0dcae3e ;;
  quic_der_sig_put) tag=a594c90; cases=524288; callee=quic-der-int-put-images-6e472f9
    receipt=3d67017533e0f33f15961209c9b3b4da67d9bd17aeba9fae2767782b87dd989f ;;
  quic_action) tag=a6bfe93; cases=105799 ;;
  quic_sigalgs_ok) tag=d7925c4; cases=134929 ;;
  quic_alpn_libp2p) tag=9d0dccf; cases=546952 ;;
  quic_der_wrap) tag=36c6742; cases=15416 ;;
  quic_stream_read) tag=0a73adf; cases=40420 ;;
  quic_der_int_get) tag=f0cbbfc; cases=286770 ;;
  quic_stream_drop_rx) tag=3050f92; cases=2736; callee=quic-heap-free-images-3050f92
    receipt=3e99b9549b82d7ea8d43fc7ffe4b63ce43c075ee1cfdb7609a9901d53d3d230c ;;
  quic_der_sig_get) tag=f5d6609; cases=241664; callee=quic-der-int-get-images-f5d6609
    receipt=b8a1cbcbd203fa2f366aeb1883b66635dfa11ebcd8751d0caf2d130b510519b4 ;;
  quic_conn_find_odcid) tag=d7ceae1; cases=124252 ;;
  quic_cv_put) tag=8daaf9a; cases=155312 ;;
  quic_cert_message) tag=f855a0d; cases=16392 ;;
  quic_recv_pn) tag=7e5a728; cases=199110; callee=quic-range-insert-images-7e5a728,quic-range-remove-images-7e5a728
    receipt=9f94c6c7c15c0ce0e7b4fe356df44db98515f87b13c8dee6198ecaa25b0f2605 ;;
  quic_cert_alg) tag=baad264; cases=3880 ;;
  quic_cert_alg_extended) tag=baad264; cases=195232; symbol=quic_cert_alg ;;
  quic_crx_compact) tag=16382f3; cases=19114 ;;
  quic_ext_understood) tag=4250719; cases=16777233 ;;
  quic_conn_find) tag=350a0a5; cases=589832 ;;
  quic_cid_put) tag=6daaf54; cases=2688 ;;
  quic_on_vn) tag=3e5ab10; cases=51072 ;;
  quic_der_digits) tag=9f27bd8; cases=75584 ;;
  quic_der_next) tag=df7a7b7; cases=66016 ;;
  quic_der_take) tag=a1b8ce4; cases=67456 ;;
  quic_drop_space_records) tag=9a50a21; cases=7464; callee=quic-record-at-images-9a50a21,quic-space-images-9a50a21,quic-ring-tidy-images-9a50a21
    receipt=a184bf138fa2e1f9642cc4ac6f4db70c91f811a32a37cfc4dfab22c6f0448f1c ;;
  quic_tls_append) tag=990577e; cases=29862 ;;
  quic_heap_free) tag=c8a3318; cases=16785 ;;
  quic_der_int_put) tag=6e472f9; cases=262144 ;;
  quic_crypto_unacked) tag=1cf7c52; cases=30393 ;;
  *) echo "No isolated fixture for $symbol" >&2; exit 2 ;;
esac
images=$(cd "$1/trusted/${symbol//_/-}-images-$tag" && pwd)
llvm=$(cd "$2" && pwd)
objcopy=$3
qemu_arm=$4
qemu_rv=$5
repo=$(cd "$(dirname "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fixture="$repo/tests/runner/${fixture_name}_image_vectors.c"
if [ "$symbol" = quic_der_take ]; then fixture="$repo/tests/runner/der-take/vectors.c"; fi
if [ "$symbol" = quic_der_next ]; then fixture="$repo/tests/runner/der-next/vectors.c"; fi
if [ "$symbol" = quic_der_digits ]; then fixture="$repo/tests/runner/der-digits/vectors.c"; fi
if [ "$symbol" = quic_on_vn ]; then fixture="$repo/tests/runner/on_vn_vectors.c"; fi
if [ "$symbol" = quic_conn_find ]; then fixture="$repo/tests/verification/quic_conn_find_vectors.c"; fi
if [ "$symbol" = quic_ext_understood ]; then fixture="$repo/tests/runner/ext_understood_vectors.c"; fi

for profile in linux-x86_64 linux-arm64 linux-riscv64 macos-x86_64 macos-arm64 windows-x86_64 windows-arm64; do
  runner=()
  case "$profile" in
    *-x86_64)
      target=x86_64-linux-gnu
      printf '.globl _start\n_start:\n call run\n mov %%eax, %%edi\n mov $60, %%eax\n syscall\n' > "$tmp/start.s"
      ;;
    *-arm64)
      target=aarch64-linux-gnu
      runner=("$qemu_arm")
      printf '.globl _start\n_start:\n bl run\n mov x8, #93\n svc #0\n' > "$tmp/start.s"
      ;;
    *-riscv64)
      target=riscv64-linux-gnu
      runner=("$qemu_rv")
      printf '.globl _start\n_start:\n call run\n li a7, 93\n ecall\n' > "$tmp/start.s"
      ;;
  esac
  top="$images/$profile.bin"
  if [ -n "$callee" ]; then
    audit="$1/integration/${symbol//_/-}-linked-$tag.json"
    python3 - "$audit" "$receipt" "$profile" "$top" "$1/trusted" "$callee" "$tmp" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

_, audit, receipt, profile, top, trusted, callee, tmp = sys.argv
raw = Path(audit).read_bytes()
if hashlib.sha256(raw).hexdigest() != receipt:
    raise SystemExit("Linked audit digest mismatch")
row = json.loads(raw)[profile]
edges = row["nested"]
body = Path(top).read_bytes()
if body.hex() != row["image"]:
    raise SystemExit("Wrapper image mismatch")
entry = row["entry"]
blocks = {entry: body + bytes.fromhex(row["padding"])}
paths = {name.rsplit("-images-", 1)[0]: Path(trusted) / name for name in callee.split(",")}
if {edge["callee"].replace("_", "-") for edge in edges} != set(paths):
    raise SystemExit("Unexpected set of callees")
for edge in edges:
    base = paths[edge["callee"].replace("_", "-")]
    leaf = base / (profile + "-fetch.bin")
    if not leaf.exists():
        leaf = base / (profile + ".bin")
    data = leaf.read_bytes()
    if hashlib.sha256(data).hexdigest() != edge["fetch_sha256"]:
        raise SystemExit("Callee image or padding mismatch")
    addr = edge["target"]
    if addr == entry or abs(addr - entry) > 65536 or blocks.setdefault(addr, data) != data:
        raise SystemExit("Invalid callee binding")

# A callee can precede or follow the entry. Keep every linked displacement.
start = min(blocks)
image = bytearray()
for addr, data in sorted(blocks.items()):
    gap = addr - start - len(image)
    if gap < 0:
        raise SystemExit("Overlapping linked bodies")
    image.extend(bytes(gap))
    image.extend(data)
Path(tmp, "prefix.bin").write_bytes(image[:entry-start])
Path(tmp, "wrapper.bin").write_bytes(image[entry-start:])
PY
    top="$tmp/wrapper.bin"
  else
    : > "$tmp/prefix.bin"
  fi
  cat "$tmp/prefix.bin" "$top" > "$tmp/expected.bin"
  cat > "$tmp/linked.s" <<ASM
.section .quicfixture,"ax"
.p2align 4
.incbin "$tmp/prefix.bin"
.globl $symbol
$symbol:
.incbin "$top"
ASM
  "$llvm/clang" --target="$target" -O2 -Wall -Wextra -Werror -fno-builtin \
    -ffreestanding -nostdlib -static -fuse-ld=lld -Wl,-e,_start \
    "$tmp/start.s" "$fixture" "$tmp/linked.s" -o "$tmp/test"
  "$objcopy" --dump-section ".quicfixture=$tmp/body.bin" "$tmp/test"
  cmp "$tmp/body.bin" "$tmp/expected.bin"
  "${runner[@]}" "$tmp/test"
  printf 'PASS %s exact function bytes and %s cases\n' "$profile" "$cases"
done
