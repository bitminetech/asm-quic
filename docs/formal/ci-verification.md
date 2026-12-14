# Verification in CI

The [workflow](../../.github/workflows/ci.yml) keeps runtime vectors, development replays and proof checks separate. The [heatmap](../../README.md) uses only proof cells from the generated tables. Its headline counts functions with at least one verified ISA.

## Registered targets

| Function | Claims and expected statements | Proof targets |
|---|---|---|
| [`quic_put16`](../reference/node.md#function-quic_put16) | [Registration](quic-put16.md#quic_put16-baseline-registration) | x86-64 and ARM64 on Linux, Windows and macOS |
| [`quic_put24`](../reference/node.md#function-quic_put24) | [Registration](quic-put24.md) | x86-64 and ARM64 on Linux, Windows and macOS |

Both are leaf functions. No external callee guarantee is assumed. All other functions remain outside this CI proof registration. The [RV64 audit](../models/isa.md#rv64-source-audit-on-14-december-2026) explains why cached RV64 results cannot supply ticks.

## Trust boundary

The repository variable `ASM_QUIC_EQUAL_REVIEW` identifies a full Git commit independently of the proposed change. The workflow checks out that revision in a separate directory with no persisted credentials. It supplies the verifier, registration, expected statements, shared baseline, model imports, reference, requirements and approved proofs. A changed input in the proposed checkout fails comparison and needs a new reviewed pin. The workflow never advances the pin. Generated Results tables lie outside the compared function entries.

The [module builder](../../tests/verification/ci_modules.py) starts from an empty directory and compiles the expected graph before any implementation proof. It checks the model revisions, Lean 4.29.1 and tool digests. The [verifier](../../tests/verification/ci_replay.py) checks the pinned ETHLIB reference vectors, runs [CheckScoped](../../tests/runner/lean/CheckScoped.lean) on each registered pair and invokes `leanchecker --fresh`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

The trusted components include the runner and artifact service, reviewed source and verifier, Lean kernel, Git, Python, LLVM 23.1.5 reader and disassembler, the reviewed x86 decoding maps and the ELF, PE and Mach-O parsers. Each [Put16](../../tests/verification/check_put16_linked.py) and [Put24](../../tests/verification/check_put24_linked.py) check compares the encoded entry and direct calls with the linked runner, verifies file mappings, and excludes overlapping loader fixups. The macOS jobs supply the executables after native linking. Runtime mapping, loader and platform assumptions are recorded in each registration.

## Publication

The proof job emits the commit, run, attempt, review revision, tool and module digests, exact theorem, expected declaration, executable digest, platform boundary, linked entry, callers and bytes per target. The [evidence reader](../../tests/verification/ci_evidence.py) checks these against the current run and rehashes the binaries. The [regression tests](../../tests/verification/test_ci_evidence.py) check rejection of stale, incomplete and inconsistent records. A failed proof job supplies no proof cells. Each ISA requires every supported OS. No step reads historical development counts to decide a proof cell.

OS cells require a function-specific PASS from a successful target suite. A call edge alone does not establish vector coverage. Unsupported targets stay blank.
