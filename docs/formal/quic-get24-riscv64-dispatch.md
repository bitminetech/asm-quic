# quic_get24 RISC-V dispatch boundary

The proof uses the pinned Sail decoder and the fail-closed `executeSite`
dispatcher in `Models.QuicGet24RISCV64`. For the following decoded sites it
calls the corresponding pinned Sail handler. Compressed instructions are
expanded once using the Sail `execute_C_*` equations. All other instructions
return `Illegal_Instruction`.

| Offset | Decoded instruction | Sail handler or expansion |
| --- | --- | --- |
| 0 | `LOAD (0, x10, x5, unsigned, 1)` | `execute_LOAD 0 x10 x5 true 1` |
| 4 | `LOAD (1, x10, x6, unsigned, 1)` | `execute_LOAD 1 x10 x6 true 1` |
| 8 | `LOAD (2, x10, x7, unsigned, 1)` | `execute_LOAD 2 x10 x7 true 1` |
| 12 | `C_SLLI (16, x5)` | `execute_C_SLLI` expands to `execute_SHIFTIOP 16 x5 x5 SLLI` |
| 14 | `C_SLLI (8, x6)` | `execute_C_SLLI` expands to `execute_SHIFTIOP 8 x6 x6 SLLI` |
| 16 | `RTYPE (x6, x5, x5, OR)` | `execute_RTYPE x6 x5 x5 OR` |
| 20 | `RTYPE (x7, x5, x5, OR)` | `execute_RTYPE x7 x5 x5 OR` |
| 24 | `STORE (0, x5, x11, 8)` | `execute_STORE 0 x5 x11 8` |
| 28 | `C_LI (0, x10)` | `execute_C_LI` expands to `execute_ITYPE 0 x0 x10 ADDI` |
| 30 | `C_JR x1` | `execute_C_JR` expands to `execute_JALR 0 x1 x0` |

The restricted dispatcher must be independently pinned and reviewed against
these exact Sail equations and the pinned model's full dispatcher. This
correspondence is a named ISA model trust boundary: it is not established by
the candidate `equal` proof. A theorem mentioning the pinned model's entire
Sail dispatcher was experimentally found to depend on unrelated floating
point and random axioms and therefore is not used in the proof. The proof must
still establish that fetched bytes decode to the whitelisted sites, and its
platform mapping, loaded image and artifact binding remain separate checks.

## Development evidence checkpoint

The following evidence is for the pinned development build at
`c7c38a95fe89c74a9a39ce4f8ec481048871719f`, not an official CI result or a
completed final `equal` registration.

- **Linux RISC-V 64:** The ten-instruction entry-to-return candidate uses the
  pinned Sail decoder, the restricted handler dispatcher above, ordinary-RAM
  leases and the ETHLIB byte-order reference. The expected definitions and
  image are frozen under `trusted/get24-riscv64-734d73f`; the image SHA-256 is
  `f66c471a33b257e11fdbb5ef4464789f2df7dc4d6d3237d9c81933295f1b12c5`.
  A fresh proof replay against the independently frozen expected olean tree
  (tree digest `6c7570b722e05a2e5ee5a6a5b72e0633ef3adfbf0fd6f6166843be034dd9b1ff`)
  checked `EqualExpected`, plus the projected PCs and operand addresses read
  from reached retirement-prefix states. All three audited theorems use only
  `propext`, `Classical.choice` and `Quot.sound`. The trace replay log SHA-256
  is `632da024a8488db21086898b711f4907b5858d304fccc75ed3cda9eacac76310`.
- **ARM64, Linux/macOS/Windows cores:** The nine-instruction candidate was
  freshly replayed against `trusted/get24-arm64-17eed52/oleans`, independently
  frozen with tree digest
  `f19b69eb27172c7d8550f57ab70945da2118d87e0d2751339f249c0148dba415`.
  Its equal candidate uses the same three permitted axioms; the replay log
  SHA-256 is `e6150ade3c99c01123a1751bed71aeea7854d1734e890286a811243f0c08e3d0`.
- **x86-64, Linux/macOS/Windows cores:** The fetched-instruction candidate was
  independently replayed against `trusted/get24-x86-d56ba28/oleans`, tree
  digest `f7c9017bf7941ed0da356b6c1ad67a6b582f0a98b515eaac833d278fbc7dba40`.
  Its equal candidate uses the same permitted axioms. The separate Linux x86-64
  linked-image and LLVM-decoder mapping check is recorded by the frozen
  `linux-x86-development.json` manifest.
- **All seven development targets:** The independently pinned linked-leaf
  checker matched the helper image in Linux x86-64, ARM64 and RISC-V 64;
  Windows x86-64 and ARM64; and macOS x86-64 and ARM64 runners. It checked
  executable placement and relocation nonoverlap for ELF, PE and Mach-O. The
  seven-result log SHA-256 is
  `94f6af2bea7d6717421807035301f2a6f6a991c30cc1707e4ff199db2fc63ca0`.

These are conditional development proofs and static artifact checks. The
RISC-V observation theorems project the architectural PCs and addresses of
successful restricted-dispatch prefixes; they do not instrument the full
Sail dispatcher or establish hardware timing. The restricted/full dispatcher
correspondence, independent import and tool provenance, platform RAM and
physical non-alias contracts, runtime loader state, instruction-cache behavior,
caller obligations and official CI remain separate review and verification
obligations. The static linked check does not establish those obligations.
