# x86-64 and RISC-V instruction models

These imported Lean models describe x86-64 and RISC-V instruction semantics.

## Source

- x86-64: [x86lean at 2a32a6ec0b5ddfe625f3720ac647082830390917](https://github.com/jyh/x86lean/tree/2a32a6ec0b5ddfe625f3720ac647082830390917).
- RISC-V: [sail-riscv-lean at 51c635c460125ac87955d061fcd902ce03b8011f](https://github.com/opencompl/sail-riscv-lean/tree/51c635c460125ac87955d061fcd902ce03b8011f), with [lean-sail at 079463134b9c50450b8393e1566a09fc492a34d9](https://github.com/rems-project/lean-sail/tree/079463134b9c50450b8393e1566a09fc492a34d9).
- Used by: developing ISA proofs.

## Assumptions

- Model correspondence to target hardware: trusted until separately established.
- Loading and executable-image correspondence: requires a separate artifact check for each claimed build.

## RV64 source audit on 14 December 2026

The upstream [Sail platform hooks](https://github.com/opencompl/sail-riscv-lean/blob/51c635c460125ac87955d061fcd902ce03b8011f/LeanRV64D/RiscvExtras.lean)
declare four axioms that reached the original `quic_put16` and `quic_put24` Linux RV64
theorems. They are `sys_enable_experimental_extensions`, `plat_term_write`,
`load_reservation` and `match_reservation`. Recompiling the pinned sources
with Lean 4.29.1 and running the [statement and axiom checker](../../tests/runner/lean/CheckScoped.lean)
rejects both original theorems. The development cache used concrete definitions
for these names. That cache cannot establish correspondence with the
unmodified source revision. This finding qualifies the historical results
below and all other replays using the same cached model.

The [CI verifier](../../tests/verification/ci_replay.py) uses fresh builds from
the pinned sources. The [local Linux platform adapter](../../lean/Models/RISCV64Platform.lean)
imports those sources unchanged. It interprets four abstract Sail operations
for the registered user-mode RV64GC profile. Experimental extensions are
disabled, terminal writes and reservation loads exit without retirement, and
no address has a matching reservation. No verified leaf relies on completing
an I/O or atomic operation. The caller must provide stable, ordinary RAM and
the mapping, permission, privilege and extension grants in each registered
entry. This interpretation does not cover arbitrary devices, atomics or other
platform configurations.

The adapter derives separate `Quic.RVPlatform` declarations from the pinned
kernel terms. It checks the hook types and reverses the name mapping on every
derived type and body, rejecting differences from the imported expressions.
Unchanged definitions are reused directly. The adapted functions are exported
inside `Quic` for the shared RAM model. The original `LeanRV64D.Functions`
declarations retain their upstream meanings. The adapter and the correspondence
check are reviewed model inputs. The correspondence check is structural and
does not prove that a particular hardware platform supplies these conditions.

CI applies the same exact statement, transitive axiom, fresh kernel and linked
artifact checks to each new Linux RV64 proof. No prior replay is carried over.

## `quic_put16` development checkpoint

The scoped checkpoint below precedes the [seven-profile `quic_put16`
baseline registration](../formal/quic-put16.md).

The AArch64 entry and model assumptions are documented in [arm64.md](arm64.md).
The kernel-checked candidates `Quic.Put16.ARM64.equal`,
`Quic.Put16.X86_64.equal`, and `Quic.Put16.RISCV64.equal` are scoped to their
respective expected statements. The x86 and RISC-V candidates were replayed
from independently frozen expected-source archives in fresh development output
trees; the ARM64 candidate was replayed with the external-pin development
verifier. Their axiom audits report only `propext`, `Classical.choice`, and
`Quot.sound`. The x86 and RISC-V observation refinements derive the listed
program counters and data addresses from fetched or retired prefix states;
these are architectural projections, not measured hardware timing or an
instrumented complete memory-event trace.

| Target | Static linked leaf check | Runtime boundary |
| --- | --- | --- |
| Linux x86-64 | Passed | ELF loader and internal RDI/RSI calling convention |
| Linux AArch64 | Passed | ELF loader and AArch64 calling convention |
| Linux RISC-V 64 | Passed | ELF loader, RISC-V caller and stable RAM contract |
| Windows x86-64 | Passed | PE loader and adaptation to internal RDI/RSI convention |
| Windows AArch64 | Passed | PE loader and AArch64 calling convention |
| macOS x86-64 | Passed | Mach-O/dyld loader and internal RDI/RSI convention |
| macOS AArch64 | Passed | Mach-O/dyld loader and AArch64 calling convention |

These checks use linked development runners from commit
`c7c38a95fe89c74a9a39ce4f8ec481048871719f`, LLVM 23.1.5 and development
linking dependencies, with the external runner manifest SHA-256
`435893edbda732d29ca00cef26ec7f054fd9b768be20b0a078f8c123c08f8607`.
They compare the pinned symbol image and supported relocation/mapping ranges;
they are not OS execution tests or runtime loader proofs. PE and Mach-O use
the externally pinned image length; Mach-O dyld decoding uses pinned LLVM.
The caller and loader still must establish the actual executable image, mapping
permissions, relocation and instruction-cache visibility, valid aligned and
disjoint live buffers, initialized input, stable return state, and absence of
concurrent conflicting access. Windows x86-64 callers must preserve the
OS-required nonvolatile registers when adapting to the internal convention.

The frozen expected source/archive and image SHA-256 pairs are:

- AArch64 source `b8189dde6e23db5d0855e5ad895789c68b9e0ebbb9784f5730ccb452d3d76c7d`, image `61e7b0b25f15afd6d73a2e97a379c8e13aa09d3fcd777430eb62a1d12a7ebed4` (definitions commit `1bc3495`).
- x86-64 source `8963bb17b34d428db7e06a86fee24771a95a6ae95b1e5ff39c0c101d6ab044f7`, image `3700439e0c80395cd1d57c2048913b3517581b669adb7c9390d3516d2d47238a` (definitions commit `47ad07c`).
- RISC-V source `eaee41b8524c4763e83ac756e38e0e9e0dc20c7e9ac38cf417fac9c7434d1a62`, image `6302316e935278b6a15684b1ff9f7a56b6c43d2138d30fd34622001f546150f5` (definitions commit `a97197b`).

The x86 restricted byte decoder and the RISC-V fail-closed scalar dispatcher
are explicit correspondence boundaries: the latter invokes Sail's selected
handlers after fetch/decode, but equivalence to the full dispatcher has not
been independently established. The RISC-V platform must provide stable ordinary
RAM, fetch/read/write and translation grants, protected page-table and code
footprints, and physical separation of each output byte from input, code and
protected memory. The mapping transport contract is a named platform
assumption, not a proof for arbitrary page tables or reclaimable mappings.
The fixed address/control projections do not establish microarchitectural or
physical timing behavior; that requires the target timing assumptions and
caller confidentiality obligations.

Development replays reused cached imported oleans; the RISC-V replay also
reused shared RAM proof oleans. Their fresh pinned provenance and a complete
independently pinned proof-dependency closure remain open. So do runtime
loader/caller correspondence, the model boundaries above, and isolated
production CI replay and exact-artifact registration. These development checks
do not mark any target verified under section 8.
