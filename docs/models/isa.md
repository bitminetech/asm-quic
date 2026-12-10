# x86-64 and RISC-V instruction models

These imported Lean models describe x86-64 and RISC-V instruction semantics.

## Source

- x86-64: [x86lean at 2a32a6ec0b5ddfe625f3720ac647082830390917](https://github.com/jyh/x86lean/tree/2a32a6ec0b5ddfe625f3720ac647082830390917).
- RISC-V: [sail-riscv-lean at 51c635c460125ac87955d061fcd902ce03b8011f](https://github.com/opencompl/sail-riscv-lean/tree/51c635c460125ac87955d061fcd902ce03b8011f), with [lean-sail at 079463134b9c50450b8393e1566a09fc492a34d9](https://github.com/rems-project/lean-sail/tree/079463134b9c50450b8393e1566a09fc492a34d9).
- Used by: developing ISA proofs.

## Assumptions

- Model correspondence to target hardware: trusted until separately established.
- Loading and executable-image correspondence: requires a separate artifact check for each claimed build.
