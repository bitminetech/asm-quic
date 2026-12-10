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

`lean/Requirements/QuicPut16ARM64Equal.lean` instantiates the shared baseline with the concrete machine propositions for this leaf. The expected theorem is `Quic.Put16.ARM64.EqualExpected`; this definition is a candidate for independent review and freezing, not a checked claim. The modeled code has seven instructions, uses no stack, makes no calls, always returns zero, and its only data accesses are a four-byte and a one-byte input read and two one-byte output writes. The complete machine-state equation, reference output, access permissions, memory frame, fixed control/address projection and seven-step bound are separate propositions in the target requirements.

The section-8 clauses about failure rollback and capacity are witnessed by the proved unconditional zero status. Clauses about pending operations, ownership transfers, cancellation, queued actions, external calls, synchronization and effect propagation are inapplicable to this pure leaf; their machine witness is the exact final state and unchanged modeled external-effect trace. No external resource, event or action is passed to this helper. Caller lifetime and race freedom remain environment obligations: the caller supplies live, non-reclaimable ordinary buffers and excludes concurrent conflicting access for the entire call. These obligations are not proved by the helper, and the TLS callers and platform stack setup have their own verification obligations. The projected address trace and memory frame establish the leaf's permitted accesses under that isolation assumption; they do not establish arbitrary concurrent interference behavior.

The public values for the architectural comparison are code base, input/output addresses and return address; input bytes are potentially secret. The two output bytes are the permitted disclosure. The external caller must not use preparation, invocation timing or outputs to disclose more than its own policy permits. The comparison includes instruction fetches, data-access addresses and return target. The pinned instruction semantics has no address-event labels: the projection uses its decoded forms, effective-address calculation and widths, and its correspondence to physical instruction observations is part of the trusted ISA-model boundary.

For the target timing claim, assume an architectural timing model in which the executed `ldr`, `ubfm`, `str`, `movz`, and `ret` forms do not take operand-value-dependent time when their public instruction and data addresses are fixed. The proof checks that the complete instruction list belongs to the covered forms and that its addresses and control flow are public. This is a named target-model assumption, not a claim about every processor, cache, speculation mechanism or other physical side channel. The caller/platform is responsible for selecting a target satisfying the timing model when using this claim.

The loader must map the independently checked linked helper bytes at the modeled base with executable permissions and preserve their binding during the call. The shell/platform supplies Armv8.0-A execution, the ABI return address, committed stack, and the input/output storage conditions above. For Linux, the linked ELF extractor and its exact artifact identity require a separate trusted check; macOS and Windows need their own format-specific checks. The ISA model, loader, extractor, Lean kernel and hardware correspondence remain trust boundaries. No per-target proof mark is justified until an independently pinned expected-statement closure, fresh kernel replay, axiom audit, exact artifact binding and all other registration checks pass.
