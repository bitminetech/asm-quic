# quic_recv_pn formal verification

The receiver records an authenticated packet number in the retained ACK ranges. It accepts three aligned pointers, returns status in the ISA return register, and writes a 64-bit duplicate flag on success. The receiver retains up to twelve ranges, preserves unrelated and inactive storage, and rolls back the state and output for an oversized count. The independent packet-range reference and byte contract were frozen at `b2f8e3a01246d3926bb7a9c1faace5f3205e5f5b`. [Requirements](../reference/recovery.md#function-quic_recv_pn) · [Reference](../../lean/Reference/QuicRecvPN.lean) · [Byte contract](../../lean/Expected/QuicRecvPNContract.lean)

## Verified profiles

Linux, macOS and Windows ARM64 each have a complete `Baseline.Equal` proof. The proof executes fetched ARM64 instructions for the wrapper and both linked helpers. It covers byte refinement, failure rollback, the restored ABI state, memory and ownership bounds, callee preconditions, return and execution bounds, and the modeled trace and timing. The public inputs relevant to the trace are buffer and control addresses, the range count, the authenticated packet number, and the active range endpoints. The output discloses the retained ACK representation and duplicate flag. [ARM64 theorem roots](../../lean/Proofs/QuicRecvPNARM64Baseline.lean)

The [x86-64 proof root](../../lean/Proofs/QuicRecvPNX86_64Baseline.lean) establishes all 29 baseline requirements for Linux, macOS and Windows against the independent profile statements. It follows every fetched wrapper path and composes the two possible nested calls with the exact linked helper bodies and return addresses. It checks the full memory and access-trace results, including the active range reads, commit footprint, rollback, ABI and arbitrary cost over the public trace.

Linux RV64 has linked image and focused runtime evidence. Its baseline equality proof is pending.

## Evidence

- The candidate-free expected closure is `trusted/recv-pn-expected-ad4f3fd/source.tar` at `ad4f3fd6`, with SHA-256 `d03ff31f1f790db3cf2f4b2af99f2a82090bfb35ea94a3fbc1c6a0f18542fe40`.
- Lean 4.29.1 rebuilt the ARM64 candidate and independent expected sources in a fresh directory. `CheckScoped` matched each declaration with its independently sealed profile and found only `propext`, `Quot.sound` and `Classical.choice`. Fresh kernel replay and exact wrapper, helper and incoming-edge byte comparisons passed. The verification VM log is `quic-recv-pn-agent/audit-59403902/arm64.log`, with SHA-256 `bb5aff37ce17ea0d6770ddb8d4c857766a04c822341050ac4347e49d365ca749`. [Scoped replay](../../tests/verification/replay_recv_pn_scoped.py)
- The fresh x86-64 rebuild at `43a358055f3331edd71bf4fb1bcac2a51c0ba4cb` passed the same exact statement, axiom, kernel and byte checks for all three profiles. The verification VM log is `quic-recv-pn-agent/audit-43a35805/x86_64.log`, with SHA-256 `8cabd48216c123931018dbedd1a5760cf8583585fda8ae2adede5b9ff0edc1e6`.
- The linked runner and function images were produced at `7e5a72886c0c746904052ef5143443ecc22c2668`. The receiver manifest is `integration/quic-recv-pn-linked-7e5a728.json`, with SHA-256 `9f94c6c7c15c0ce0e7b4fe356df44db98515f87b13c8dee6198ecaa25b0f2605`. The isolated seven-profile runtime log reports 199,110 packet-set oracle cases per profile with the nested callees at their linked displacements. The log is `integration/focused-images-7e5a728/quic_recv_pn.log`, with SHA-256 `2a0344772da1b5e564388944e78c0c4a775b1ba660eefb985508e4aa3666a05c`.
