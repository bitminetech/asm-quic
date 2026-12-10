# ARM64 instruction model

The imported Lean model describes ARM64 instruction semantics.

## Source

- Model: [code-verification at b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b](https://github.com/google-deepmind/code-verification/tree/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64/Trusted/ISA).
- Used by: developing ARM64 proofs.

## Assumptions

- Model correspondence to the target hardware: trusted until separately established.
- Loading and executable-image correspondence: requires a separate artifact check for each claimed build.
- The scoped Linux ELF image checker in `tests/runner/check_put16_arm64_image.py` trusts its ELF extraction and the caller-supplied image digest. Run a reviewed copy from the independently pinned snapshot; it does not establish loader binding, theorem identity or caller paths.

## `quic_put16` entry storage

The pinned model's `canRead` requires readable, non-lazy-free bytes, and `canWrite` requires writable, non-executable bytes. The internal `quic_put16` caller contract requires initialized live ordinary storage that cannot be asynchronously reclaimed or discarded during the call, and a non-executable output. The platform and shell establish this storage property; the TLS staging macros put the input and output in disjoint aligned frame slots and initialize the input before the call. Their complete caller proofs and the shell/platform correspondence remain separate obligations. Every 64-bit input value and every initial output byte value remain permitted. This contract does not cover arbitrary `MADV_FREE` mappings, including a mapping which happens not to be reclaimed during a particular call.

The model does not record architectural memory or instruction-fetch events. The observation projection is proved to follow the seven decoded instruction forms, effective-address expressions and access widths. The pinned step relation itself carries no access-event labels, so correspondence of this projection to physical access behavior remains an explicit instruction-model trust assumption. Timing requires a stated target timing model; the instruction semantics alone does not prove cycle independence.

## `quic_put16` ARM64 equal target profile

The scoped checkpoint below precedes the [seven-profile `quic_put16`
baseline registration](../formal/quic-put16.md).

`lean/Requirements/QuicPut16ARM64Equal.lean` instantiates the shared baseline with the concrete machine propositions for this leaf. The expected theorem is `Quic.Put16.ARM64.EqualExpected`; this definition is a candidate for independent review and freezing, not a checked claim. The modeled code has seven instructions, uses no stack, makes no calls, always returns zero, and its only data accesses are a four-byte and a one-byte input read and two one-byte output writes. The complete machine-state equation, reference output, access permissions, memory frame, fixed control/address projection and seven-step bound are separate propositions in the target requirements.

The section-8 clauses about failure rollback and capacity are witnessed by the proved unconditional zero status. Clauses about pending operations, ownership transfers, cancellation, queued actions, external calls, synchronization and effect propagation are inapplicable to this pure leaf; their machine witness is the exact final state and unchanged modeled external-effect trace. No external resource, event or action is passed to this helper. Caller lifetime and race freedom remain environment obligations: the caller supplies live, non-reclaimable ordinary buffers and excludes concurrent conflicting access for the entire call. These obligations are not proved by the helper, and the TLS callers and platform stack setup have their own verification obligations. The projected address trace and memory frame establish the leaf's permitted accesses under that isolation assumption; they do not establish arbitrary concurrent interference behavior.

The public values for the architectural comparison are code base, input/output addresses and return address; input bytes are potentially secret. The two output bytes are the permitted disclosure. The external caller must not use preparation, invocation timing or outputs to disclose more than its own policy permits. The comparison includes instruction fetches, data-access addresses and return target. The pinned instruction semantics has no address-event labels: the projection uses its decoded forms, effective-address calculation and widths, and its correspondence to physical instruction observations is part of the trusted ISA-model boundary.

For the target timing claim, assume an architectural timing model in which the executed `ldr`, `ubfm`, `str`, `movz`, and `ret` forms do not take operand-value-dependent time when their public instruction and data addresses are fixed. The proof checks that the complete instruction list belongs to the covered forms and that its addresses and control flow are public. This is a named target-model assumption, not a claim about every processor, cache, speculation mechanism or other physical side channel. The caller/platform is responsible for selecting a target satisfying the timing model when using this claim.

The loader must map the independently checked linked helper bytes at the modeled base with executable permissions and preserve their binding during the call. The shell/platform supplies Armv8.0-A execution, the ABI return address, committed stack, and the input/output storage conditions above. For Linux, the linked ELF extractor and its exact artifact identity require a separate trusted check; macOS and Windows need their own format-specific checks. The ISA model, loader, extractor, Lean kernel and hardware correspondence remain trust boundaries. No per-target proof mark is justified until an independently pinned expected-statement closure, fresh kernel replay, axiom audit, exact artifact binding and all other registration checks pass.

## Isolated proof runner

The trusted CI coordinator, outside the candidate checkout, must freeze and review the complete definitions/source and semantic dependency closure and run a reviewed copy of `tests/runner/run_put16_arm64_isolated.sh`. Supply a read-only trusted directory containing `verifier/tests/runner/`, `oleans/`, the expected image, and a target JSON configuration. Supply the SHA-256 of the exact JSON independently, together with a verifier-container image pinned by digest. The image supplies Python and the pinned Lean installation at `/opt/lean`; the trusted caller also pins the image and Lean standard library, not just the executable. The runner mounts candidate proofs and the exact CI-produced runner read-only, disables networking, drops capabilities, and uses an unprivileged user and disposable writable `/tmp`. The verifier checks the external configuration, full olean-tree and helper-image hashes, freshly replays candidate proof modules with Lean `-t 0`, checks the expected theorem type and axiom allowlist, and compares the pinned Lean image with the exact ELF helper and relocation table.

The JSON keys are `trusted_oleans_sha256`, `checker_sha256`, `image_checker_sha256`, `elf_checker_sha256`, `lean_sha256`, `image_sha256`, `artifact_sha256`, and `build_identity`. The trusted coordinator sets them from independently frozen inputs and a known CI build, and supplies the JSON digest outside candidate control. It must also pin the trusted runner and verifier scripts, record the proof target and full build identity, establish artifact provenance and loader assumptions, and perform the remaining section-8 registration checks. The proof-evidence job has read-only repository permissions and must not create commits or push changes; any repository updates are made separately by the authorized human identity. A candidate-controlled workflow or JSON file does not provide these guarantees. A developer replay without container isolation does not count as official proof evidence.
