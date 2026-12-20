# Verification in CI

The [workflow](../../.github/workflows/ci.yml) keeps runtime vectors, development replays and proof checks separate. The [heatmap](../../README.md) uses only proof cells from the generated tables. Its headline counts functions with at least one verified ISA.

## Registered targets

Each function below has three x86-64 and three ARM64 profiles for Linux, Windows and macOS, plus the Linux RV64GC profile. No external callee guarantee is assumed.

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
| [`quic_record_at`](../reference/recovery.md#function-quic_record_at) | [Registration](quic-record-at.md) | [Checker](../../tests/verification/check_record_at_baseline_linked.py) |
| [`quic_nonce`](../reference/packet-protection.md#function-quic_nonce) | [Registration](quic-nonce.md) | [Checker](../../tests/verification/check_nonce_baseline_linked.py) |
| [`quic_pn_decode`](../reference/packet-protection.md#function-quic_pn_decode) | [Registration](quic-pn-decode.md) | [Checker](../../tests/verification/check_pn_decode_baseline_linked.py) |
| [`quic_mask_header`](../reference/packet-protection.md#function-quic_mask_header) | [Registration](quic-mask-header.md) | [Checker](../../tests/verification/check_mask_header_baseline_linked.py) |
| [`quic_vget`](../reference/node.md#function-quic_vget) | [Registration](quic-vget.md) | [Checker](../../tests/verification/check_vget_baseline_linked.py) |
| [`quic_vput`](../reference/packets.md#function-quic_vput) | [Registration](quic-vput.md) | [Checker](../../tests/verification/check_vput_baseline_linked.py) |
| [`quic_pto_period`](../reference/connections.md#function-quic_pto_period) | [Registration](quic-pto-period.md) | [Checker](../../tests/verification/check_pto_period_baseline_linked.py) |
| [`quic_cc_lost`](../reference/recovery.md#function-quic_cc_lost) | [Registration](../models/quic-cc-lost.md) | [Checker](../../tests/verification/check_cc_lost_baseline_linked.py) |
| [`quic_rtt_sample`](../reference/recovery.md#function-quic_rtt_sample) | [Registration](quic-rtt-sample.md) | [Checker](../../tests/verification/check_rtt_sample_baseline_linked.py) |
| [`quic_copy`](../reference/node.md#function-quic_copy) | [Registration](quic-copy.md) | [Checker](../../tests/verification/check_copy_linked.py) |
| [`quic_zero`](../reference/node.md#function-quic_zero) | [Registration](quic-zero.md) | [Checker](../../tests/verification/check_zero_linked.py) |
| [`quic_equal`](../reference/node.md#function-quic_equal) | [Registration](quic-equal.md) | [Checker](../../tests/verification/check_equal_linked.py) |
| [`quic_cid_is`](../reference/tls.md#function-quic_cid_is) | [Registration](quic-cid-is.md) | [Checker](../../tests/verification/check_comparison_wrappers.py) |
| [`quic_bytes_is`](../reference/certificates.md#function-quic_bytes_is) | [Registration](quic-bytes-is.md) | [Checker](../../tests/verification/check_comparison_wrappers.py) |
| [`quic_may_elicit`](../reference/packets.md#function-quic_may_elicit) | [Registration](quic-may-elicit.md) | [Checker](../../tests/verification/check_may_elicit_baseline.py) |
| [`quic_space`](../reference/connections.md#function-quic_space) | [Registration](quic-space.md) | [Checker](../../tests/verification/check_space_linked.py) |
| [`quic_alpn_libp2p`](../reference/tls.md#function-quic_alpn_libp2p) | [Registration](quic-alpn-libp2p.md) | [Checker](../../tests/verification/check_alpn_baseline.py) |
| [`quic_cc_acked`](../reference/recovery.md#function-quic_cc_acked) | [Registration](../models/quic-cc-acked-rfc.md) | [Checker](../../tests/verification/check_cc_acked_baseline_linked.py) |

The [RV64 model audit](../models/isa.md#rv64-source-audit-on-14-december-2026) explains the Linux platform interpretation and the rejection of historical cached results. Each checked target must use the same reviewed baseline and applicable layout, requirements, reference, model, proof and build as its registration.

The [site checks](../../tests/verification/ci_registered.py) use the linked entry in the artifact as the file address parameter. A common slide preserves the displacement to the entry. For helpers with a fixed caller list, the checker compares the full list of offsets, call encodings and continuation bytes exported by Lean. The copy and zero checks compare call counts and caller multisets with the reviewed assembly and validate branch targets, instruction starts and final RV64 fetch padding. The nonce check expands the RV64 loop into its complete fetch schedule.

For `quic_equal`, the checker compares three direct call encodings, the two instructions after each call and two tail jumps per target. The two comparison wrappers have separate baseline proofs. Both the replay job and the evidence reader require the same target, runner digest, tail address and instruction bytes in the wrapper and callee records. The `quic_cc_acked` registration selects the four-argument, underuse-aware implementation. Its linked image includes both the guard and the growth path.

## Trust boundary

The repository variable `ASM_QUIC_EQUAL_REVIEW` identifies a full Git commit independently of the proposed change. The workflow checks out that revision in a separate directory with no persisted credentials. It supplies the verifier, registration, expected statements, shared baseline, model imports, reference, requirements and approved proofs. A changed input in the proposed checkout fails comparison and needs a new reviewed pin. The workflow never advances the pin. Generated Results tables lie outside the compared function entries.

The [module builder](../../tests/verification/ci_modules.py) starts from an empty directory and compiles each expected graph before its implementation proof. It checks the model revisions, Lean 4.29.1 and tool digests. The [verifier](../../tests/verification/ci_replay.py) checks the registered reference vector suites, runs [CheckScoped](../../tests/runner/lean/CheckScoped.lean) on each registered pair and invokes `leanchecker --fresh` once per ISA on a module importing every registered proof. This replays all proof dependencies together and avoids repeatedly checking the same ISA model. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

The trusted components include the runner and artifact service, reviewed source and verifier, Lean kernel, Git, Python, LLVM 23.1.5 reader and disassembler, the reviewed x86 decoding maps and the ELF, PE and Mach-O parsers. Each linked artifact check compares the encoded entry and direct calls with the linked runner, verifies file mappings, and excludes overlapping loader fixups. The macOS jobs supply the executables after native linking. Runtime mapping, loader and platform assumptions are recorded in each registration.

The [macOS runner link](../../platform/macos/link-runner.sh) reserves space before the core archive for the host-compiled test harness. A first link measures the harness. The final link inserts padding between the C harness and `abi_call` to preserve the dispatch instruction address for `quic_state_size`. With that padding, the first core symbol, `quic_copy`, starts at `0x100009640` on x86-64 or `0x100008d50` on ARM64. An oversized harness or a misplaced core fails the build. The verifier checks the resulting executable, including the registered addresses, call targets and instruction bytes. The shell loop has a separate link.

For the x86-64 readers and varint length helper the binding checks the short branch opcode, signed displacement, symbol-relative offset, destination instruction boundary and the address printed by LLVM for this linked executable. The expected bytes and mnemonic remain fixed across relinks.

## Publication

The proof job emits the commit, run, attempt, review revision, tool and module digests, exact theorem, expected declaration, executable digest, platform boundary, linked entry, callers and bytes per target. The [evidence reader](../../tests/verification/ci_evidence.py) checks these against the current run and rehashes the binaries. The [regression tests](../../tests/verification/test_ci_evidence.py) check rejection of stale, incomplete and inconsistent records. A failed proof job supplies no proof cells. Each ISA requires every supported OS. No step reads historical development counts to decide a proof cell.

OS cells require a function-specific PASS from a successful target suite. A call edge alone does not establish vector coverage. Unsupported targets stay blank.
