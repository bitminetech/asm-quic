# AES header protection mask

[`quic_hp_mask`](../reference/packet-protection.md#function-quic_hp_mask)
encrypts the 16-byte sample with the header protection key. It writes
the entire block and returns zero. The [reference](../../lean/Reference/QuicHpMask.lean)
relates the first five bytes to the pinned QUIC mask definition.

The wrapper copies the sample to the stack and stages a 16-byte zero
payload with a 24-byte header. The 40-byte output capacity suffices,
so the size error branch is unreachable under the entry conditions.
[The block proof](../../lean/Proofs/QuicHpMaskCTR.lean) identifies the
first counter block with the reference. The two stores after the AES
call write all 16 bytes. The [postcondition](../../lean/Expected/QuicHpCoreOutcome.lean)
preserves every byte outside the stack and mask.

## Execution and disclosure

The caller provides 8-byte aligned, nonwrapping buffers separate from
the stack. The two inputs can overlap each other. The mask must be
separate from both. The contract assumes a valid machine entry, loaded
code and literals, memory permissions and exclusive access during the
call. The caller protects the mask and stack residue. The trusted loader
must preserve the checked bytes and relative addresses at runtime. The
caller establishes the platform, alignment, ownership and access grants
for both the wrapper and AES. There are no callbacks or OS calls.

The [paired statement](../../lean/Expected/QuicHpCoreRegistered.lean)
fixes the code placement, three pointers, stack pointer and return
address. RISC-V also fixes the address mapping. Key and sample bytes
may vary independently subject to the input layout. Both runs have
the same architectural observations through the prologue, nested AES
execution and return. The timing claim covers costs computed from
these observations. It excludes physical timing effects outside the
ISA models.

| ISA | Stack including AES in bytes | Wrapper instructions | Total event bound | Proof |
|---|---:|---:|---:|---|
| x86-64 | 1624 | 23 + 14 | 4000037 | [ELF, Mach-O, PE](../../lean/Proofs/QuicHpCoreX86_64Registered.lean) |
| ARM64 | 1616 | 28 + 11 | 4000039 | [ELF, Mach-O, PE](../../lean/Proofs/QuicHpCoreARM64Registered.lean) |
| RISC-V | 1696 | 33 + 20 | 4000053 | [Linux ELF](../../lean/Proofs/QuicHpCoreRISCV64Registered.lean) |

The x86-64 stack count includes the incoming return address.
The [witnesses](../../lean/Proofs/QuicHpCoreRegistered.lean) exercise
input separations of 0, 8, 16 and 24 bytes. They establish buffer
geometry. The machine and permission premises remain caller obligations.

## Linked checks

The [checker](../../tests/verification/check_hp_core_linked.py)
matches the wrapper image and the call windows in `quic_seal` and
`quic_unprotect`. It checks the direct call to `crypto_aes128_ctr`,
the [seven AES routines and literal pool](../models/aes-ctr-dependency.md)
and the extra RISC-V fetch halfwords in the same artifact.

The [vector generator](../../tests/verification/QuicHpMaskReferenceVectors.lean)
supplies 131 inputs. The [harness](../../tests/verification/quic_hp_mask_vectors.c)
compares status and all 256 bytes of the arena in 16 layouts.
The [linked test](../../tests/verification/check_hp_mask_linked_vectors.py)
executes the seven portable core images on Linux with QEMU for ARM64
and RISC-V. Native Windows and macOS loaders are outside this test.
