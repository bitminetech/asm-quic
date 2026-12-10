# ARM64 instruction model

The imported Lean model describes ARM64 instruction semantics.

## Source

- Model: [code-verification at b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b](https://github.com/google-deepmind/code-verification/tree/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64/Trusted/ISA).
- Used by: developing ARM64 proofs.

## Assumptions

- Model correspondence to the target hardware: trusted until separately established.
- Loading and executable-image correspondence: requires a separate artifact check for each claimed build.
