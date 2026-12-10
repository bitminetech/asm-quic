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

The model does not record architectural memory or instruction-fetch events. The separately defined observation projection is manually tied to the seven decoded instruction forms and their evaluator clauses; a proved instrumentation correspondence or an explicit reviewed trust assumption is needed before it supports a complete trace claim. Timing requires a stated target timing model; the instruction semantics alone does not prove cycle independence.
