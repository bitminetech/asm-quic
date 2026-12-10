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
