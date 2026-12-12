# `quic_assign_ids` linked development evidence

The implementation grants locally initiated bidirectional stream IDs in oldest
pending order up to the peer's MAX_STREAMS limit. The two pointer arguments
are the state base and the address of the little-endian connection offset.
The function returns status zero. The [requirements](../reference/streams.md#function-quic_assign_ids)
and [Lean reference](../../lean/Reference/QuicAssignIDs.lean) define the order,
the client and server ID sequences, and the preservation of existing assignments.
The [reference theorem](../../lean/Proofs/QuicAssignIDsReference.lean) gives
the exact indexed assignments and their range.

The linked audit found two immediate callers on all seven profiles,
`quic_frames` and `quic_on_open_stream`. The [Expected source](../../lean/Expected/QuicAssignIDsBaseline.lean)
records the linked entry and both call sites on each profile. The function is
a leaf. The x86-64 entry has an eight-byte return address on the stack.
ARM64 and RV64GC return through their link registers.

| ISA and profiles | Image size | SHA-256 |
|---|---:|---|
| ARM64 Linux, macOS and Windows | 116 B | `d3949e26f4a0774b9c9c714b263db6628b84987f347158829c413d60e6eb32bb` |
| x86-64 Linux, macOS and Windows | 107 B | `08ff0739ec4a2c8a14c2cc48c9dd83207acab7b48e438b26150fcfd8415d7096` |
| RV64GC Linux | 88 B | `a62be9340ed74f6989ba29c173776fb9b2d61fbb856fdddb24ac7b0ee89a3517` |
| RV64GC Linux fetch extent | 90 B | `d43c13a440ab9e3b8766a0e0df8a821bdb414d05298515d17399052d11d90468` |

The Lean model bytes matched all seven linked images. The RV64GC model
includes the two bytes after the symbol needed for aligned fetch. An
independent fixture passed 20,441 cases each on Linux x86-64, Linux ARM64,
Linux RV64GC and macOS ARM64. Cases covered both roles, mixed slot order,
repeated assignments, guard bytes and the full u62 ID boundary. The same
grid passed with state generated using the public `quic_layout` minimum
64 KiB heap.

## Fetched-execution equality

The [theorem module](../../lean/Proofs/QuicAssignIDsARM64Equal.lean) proves
the [registered full baseline](../../lean/Expected/QuicAssignIDsARM64Baseline.lean)
and the [x86-64 theorem module](../../lean/Proofs/QuicAssignIDsX86_64Equal.lean) proves
the [x86-64 baseline](../../lean/Expected/QuicAssignIDsX86_64Baseline.lean).
Both cover Linux, macOS and Windows. The
[RV64GC theorem module](../../lean/Proofs/QuicAssignIDsRISCV64Equal.lean) proves the
[Linux RV64GC baseline](../../lean/Expected/QuicAssignIDsRISCV64Baseline.lean).
Each proof fetches instructions from live memory, follows each link in the
caller's finite list, and establishes the
assignment order, count, memory frame, ABI, access bounds and public trace.
On RV64GC, read grants apply to the current machine state. The proof uses
the virtual-to-physical mapping to show that subsequent scans read newly
assigned IDs and that stores leave other stream and connection words intact.
The public trace includes slot addresses and whether the IDs are pending.
Previously assigned IDs and unrelated state fields are outside the public
observations. Modeled cost is a function of the observed instruction and
access trace.

The [replay script](../../tests/verification/replay_assign_ids_scoped.sh) rebuilt
the candidate with Lean 4.29.1 against the independent Expected source
seal and ETHLIB source seal. `CheckScoped` confirmed the seven exact
statements and found only `propext`, `Quot.sound` and `Classical.choice`.
`leanchecker --fresh` checked each proof module and its imports. The replay
takes `arm64`, `x86_64` or `riscv64` as its fourth argument.

## Evidence inputs

| Artifact | Version or SHA-256 |
|---|---|
| Reference commit | `f7ee0b827ad33d7d7e4b965ea459268fc2fe860a` |
| Assembly and caller commit | `693505edca5e0d7e22d41aa56c494a8d9faa128d` |
| Candidate-free Expected source for all seven profiles | `9b729851f4e0fd9d7e5245af9c11b7225a30cb10200aa4ebb2ad3fc743d209f7` |
| Reference source seal | `38cf4d2b462b073d9c9d19b910a066102fbe4987e59736f699d9f1929ee5049e` |
| ETHLIB source seal at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` | `e6f0224156e6f9f189655b6baca9b71db58e4f9bd7d97e93ffa27c9a83252629` |
| Seven-runner manifest | `6f8f8d7f045710c74920b487cb3bfd9b9360d97f94df017327b4b434264702a3` |
| Linked audit | `8fe9f2e3a9d8e9aeb35ea1a1fb4c49d9271dc6c1f7e638fcf5a700e2a0bf87d7` |
| Direct fixture | `09a2d2c9aa92a54a6a9a50706fafb4a2b6718a9b2e62652b669061cf553ee07b` |
| Minimum-heap fixture | `49225e52c6912d649242796e4a81b3ee3f66fbd5acc17d97043307c59d9ce2f9` |
| ARM64 scoped and kernel replay log | `534da5a46bc355f110b18c4989b44a7b56a56b24f6a01a1d50ac98fed64b2606` |
| x86-64 scoped and kernel replay log | `bab92e032d5ed8fa7c7402a1def583c4cadc36b7f03104fe57dd7cbb2a7be970` |
| RV64GC scoped and kernel replay log | `8f75a4ff79b3dc52b1a18bc96b8372daf7e29dd7711e5c8818ad17ad0b9b6233` |

The ETHLIB seal carries a proof-only compatibility change in `Base/Bytes.lean`
for Lean 4.29.1. The QUIC Frame definitions and validity rules are from
the pinned ETHLIB revision.
