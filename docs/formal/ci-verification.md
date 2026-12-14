# Verification in CI

The [workflow](../../.github/workflows/ci.yml) keeps runtime vectors, development replays and proof checks separate. The [heatmap](../../README.md) uses only proof cells from the generated tables. Its headline counts functions with at least one verified ISA.

## Registered targets

Each leaf below has three x86-64 and three ARM64 profiles for Linux, Windows and macOS, plus the Linux RV64GC profile. No external callee guarantee is assumed.

| Function | Claims and expected statements | Linked artifact check |
|---|---|---|
| [`quic_elicit`](../reference/packets.md#function-quic_elicit) | [Registration](quic-elicit.md) | [Checker](../../tests/verification/check_elicit_baseline_linked.py) |
| [`quic_stream_reset_acked`](../reference/streams.md#function-quic_stream_reset_acked) | [Registration](quic-stream-reset-acked.md) | [Checker](../../tests/verification/check_stream_reset_acked_baseline_linked.py) |
| [`quic_put16`](../reference/node.md#function-quic_put16) | [Registration](quic-put16.md) | [Checker](../../tests/verification/check_put16_linked.py) |
| [`quic_put24`](../reference/node.md#function-quic_put24) | [Registration](quic-put24.md) | [Checker](../../tests/verification/check_put24_linked.py) |
| [`quic_get24`](../reference/node.md#function-quic_get24) | [Registration](quic-get24.md) | [Checker](../../tests/verification/check_put24_linked.py) |
| [`quic_rd8`](../reference/tls.md#function-quic_rd8) | [Registration](quic-rd8.md) | [Checker](../../tests/verification/check_rd8_linked.py) |
| [`quic_rd16`](../reference/tls.md#function-quic_rd16) | [Registration](quic-rd16.md) | [Checker](../../tests/verification/check_rd16_linked.py) |
| [`quic_rd24`](../reference/tls.md#function-quic_rd24) | [Registration](quic-rd24.md) | [Checker](../../tests/verification/check_rd24_baseline_linked.py) |
| [`quic_vlen`](../reference/node.md#function-quic_vlen) | [Registration](quic-vlen.md) | [Checker](../../tests/verification/check_vlen_baseline_linked.py) |
| [`quic_vput2`](../reference/node.md#function-quic_vput2) | [Registration](quic-vput2.md) | [Checker](../../tests/verification/check_vput2_linked.py) |
| [`quic_ring_free`](../reference/recovery.md#function-quic_ring_free) | [Registration](quic-ring-free.md) | [Checker](../../tests/verification/check_ring_free_baseline_linked.py) |

The [RV64 model audit](../models/isa.md#rv64-source-audit-on-14-december-2026) explains the Linux platform interpretation and the rejection of historical cached results. Each checked target must use the same reviewed baseline and applicable layout, requirements, reference, model, proof and build as its registration.

## Trust boundary

The repository variable `ASM_QUIC_EQUAL_REVIEW` identifies a full Git commit independently of the proposed change. The workflow checks out that revision in a separate directory with no persisted credentials. It supplies the verifier, registration, expected statements, shared baseline, model imports, reference, requirements and approved proofs. A changed input in the proposed checkout fails comparison and needs a new reviewed pin. The workflow never advances the pin. Generated Results tables lie outside the compared function entries.

The [module builder](../../tests/verification/ci_modules.py) starts from an empty directory and compiles each expected graph before its implementation proof. It checks the model revisions, Lean 4.29.1 and tool digests. The [verifier](../../tests/verification/ci_replay.py) checks the registered reference vector suites, runs [CheckScoped](../../tests/runner/lean/CheckScoped.lean) on each registered pair and invokes `leanchecker --fresh` once per ISA on a module importing every registered proof. This replays all proof dependencies together and avoids repeatedly checking the same ISA model. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

The trusted components include the runner and artifact service, reviewed source and verifier, Lean kernel, Git, Python, LLVM 23.1.5 reader and disassembler, the reviewed x86 decoding maps and the ELF, PE and Mach-O parsers. Each linked artifact check compares the encoded entry and direct calls with the linked runner, verifies file mappings, and excludes overlapping loader fixups. The macOS jobs supply the executables after native linking. Runtime mapping, loader and platform assumptions are recorded in each registration.

For the x86-64 readers and varint length helper the binding checks the short branch opcode, signed displacement, symbol-relative offset, destination instruction boundary and the address printed by LLVM for this linked executable. The expected bytes and mnemonic remain fixed across relinks.

## Publication

The proof job emits the commit, run, attempt, review revision, tool and module digests, exact theorem, expected declaration, executable digest, platform boundary, linked entry, callers and bytes per target. The [evidence reader](../../tests/verification/ci_evidence.py) checks these against the current run and rehashes the binaries. The [regression tests](../../tests/verification/test_ci_evidence.py) check rejection of stale, incomplete and inconsistent records. A failed proof job supplies no proof cells. Each ISA requires every supported OS. No step reads historical development counts to decide a proof cell.

OS cells require a function-specific PASS from a successful target suite. A call edge alone does not establish vector coverage. Unsupported targets stay blank.
