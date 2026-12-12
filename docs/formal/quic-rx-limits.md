# Receive credit and final size

`quic_rx_limits` validates the end offset and any declared final size against
the stream and connection state described in [Streams](../reference/streams.md#function-quic_rx_limits).
It receives four pointers to the stream slot, connection slot, receive
request, and transport-error output. The transport-error word is
`NO_ERROR` (0), `FLOW_CONTROL_ERROR` (3), or `FINAL_SIZE_ERROR` (6).
The function returns the scalar status 0 and is a leaf on each profile.
The two callers are `quic_on_stream_frame` and `quic_on_reset_stream`.
Each caller has a 128-byte stack frame on ARM64 and x86-64 and a
144-byte frame on RV64. The x86-64 size includes the return address.

The reference uses ETHLIB's QUIC variable-length integer capacity at
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` and
models flow control and final-size accounting from RFC 9000 §§4.1, 4.5,
19.4 and 19.8. Credit is charged only for the increase in the highest
received offset. The reference distinguishes final-size errors from
stream or connection credit errors. Rejection preserves both slots
byte for byte. The slot layout and caller obligations come from the
pinned repository requirements.
[RFC 9000](https://www.rfc-editor.org/rfc/rfc9000.html)
[Reference source](../../lean/Reference/QuicRxLimits.lean)
[Reference theorem](../../lean/Proofs/QuicRxLimitsReference.lean)

## Proof statements

The linked model checks fetched execution up to the caller's continuation.
The `Baseline.Equal` statements cover the result and committed state,
failure atomicity, memory access bounds, preserved registers and effects,
termination, and the dependence of the access trace and timing on the
public key. Geometry requires separate buffers and an aligned call
frame. The RV64 model additionally requires the ordinary mapped RAM
grants and physical alias conditions specified in its `Loaded` predicate.

| Profiles | Candidate module | Exact expected module |
| --- | --- | --- |
| ARM64 Linux, macOS and Windows | `Proofs.QuicRxLimitsARM64` | `Expected.QuicRxLimitsARM64Baseline` |
| x86-64 Linux, macOS and Windows | `Proofs.QuicRxLimitsX86_64` | `Expected.QuicRxLimitsX86_64Baseline` |
| RV64 Linux | `Proofs.QuicRxLimitsRISCV64` | `Expected.QuicRxLimitsRISCV64Baseline` |

The platform theorem names are `linux_equal`, `macos_equal`, and
`windows_equal` in the corresponding `Quic.RxLimits` ISA namespace.

## Reproduction

The linked bytes come from assembly commit
`704ff906faeabb751d616d3b6d2aabeabc36637b`. The seven-profile runner
manifest under `trusted/artifacts-704ff90/runners.json` has SHA-256
`f44ada76df9bf7e4a6f9564abb9286b5e565bac538039bcf1434ef6577cf353b`.
The linked audit receipt at `integration/quic-rx-limits-linked-704ff90.json`
has SHA-256
`c42726986dad7b7bc841cc6e960aecc545173283628c875ac4bb3dfca1777fbf`.
Use [check_rx_limits_linked.py](../../tests/verification/check_rx_limits_linked.py)
to verify linked symbol bytes, callers, callees and the instruction partition
against the model. The RV64 fetch image includes two linked padding bytes
after the 110-byte leaf.

| Runner | Linked entry | Leaf bytes |
| --- | --- | ---: |
| linux-arm64 | `0x2541b0` | 160 |
| linux-riscv64 | `0x58660` | 110 |
| linux-x86_64 | `0x243e90` | 148 |
| macos-arm64 | `0x100014c20` | 160 |
| macos-x86_64 | `0x100015310` | 148 |
| windows-arm64 | `0x14001ded0` | 160 |
| windows-x86_64 | `0x14001f7e0` | 148 |

Use [replay_rx_limits_scoped.sh](../../tests/verification/replay_rx_limits_scoped.sh)
with the ISA, the evidence root, and the Lean 4.29.1 binary directory.
The replay checks the sealed reference and statement archives and ETHLIB
source bytes, rebuilds each independent expected closure, checks exact
statement equality and axioms with `CheckScoped`, runs
`leanchecker --fresh`, and compares the model image to the linked bytes.

| Independently sealed closure | SHA-256 of `source.tar` |
| --- | --- |
| `trusted/rx-limits-reference-bc72f33` | `1d33c306c5866b7485464bc3b900a68faab834dc5f77def6333b74286dbf3db6` |
| `trusted/rx-limits-arm64-263849c` | `b90f51c4b182c52110659c4596b82773d1500ff29ce1b04a705e7a6ffb337cca` |
| `trusted/rx-limits-x86-c520e76` | `cc0e071dd786be724c6764707c6b6bedc106e74e7d59c7b15dec9f4308604b36` |
| `trusted/rx-limits-rv-f2613eb` | `f86575877c2649c93b6342e5d0ea9f93970a60a497d0a5ff0ce3d69278a20420` |

All seven scoped checks accepted the exact statements with the standard axioms
`propext`, `Quot.sound`, and `Classical.choice`. All three fresh kernel replays
and linked-image comparisons passed. The working directories and immutable
log digests below are relative to `quic-rx-limits-agent`.

| Replay working directory | SHA-256 of the log under `evidence-final` |
| --- | --- |
| `rx-limits-arm64.Ge3oluFq` | `5179aaabae92f0d2608b7d95b8e9a3348883249d33af965b66d7e916b78a51c0` |
| `rx-limits-x86_64.PkVZugOb` | `9efb44cfc99b91de6afe0dad537e2d2cd90beb62e3fa20163602609c384d3396` |
| `rx-limits-riscv64.mezR7XZv` | `d14905bcd6704a9b783bfd469c724142f811a8ef6c5afae8c2f769c3667170e0` |

The seven-profile linked audit log `evidence-final/rx-linked-final-audit-output`
has SHA-256 `1765ed07dd2aea4bd5b99112c42ef339727d2a9def9376a9c2e985dc8f1c1035`.
It matched the instruction partition, the two caller call sites and zero
leaf callees on all seven linked executables.

The direct fixture exercises 16 named cases and 139,968 combinations of
edge values, including successful credit consumption, repeated input,
inconsistent final offsets, overflow, and full slot and frame preservation.
The assembly harness and Lean reference runner use the same inputs. The
ARM64, x86-64, and RV64 Linux profiles and the ARM64 macOS profile
passed the full runtime suites and the 139,984 direct cases. Direct runtime logs are under
`quic-rx-limits-agent/focused-704ff90`.

| Direct runtime log | SHA-256 |
| --- | --- |
| `linux-arm64.log` | `ac765b83c43658de546d47c527850c5ecbeaa6b0852566cd24082eb6507da188` |
| `linux-riscv64.log` | `dc77437ac54c775808febd49520380cfdaa60e4a6b520f1274dc30654bdaf533` |
| `linux-x86_64.log` | `27997707d2df8dea2806b95af8d781f11e896bc43abee4454cb42030b21f6a09` |
| `macos-arm64.log` | `342c6043042c3e2b78a3f218104649c6f4deb5d0034d831ce1e118f80d6331e7` |
