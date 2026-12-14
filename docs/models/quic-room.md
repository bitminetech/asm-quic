# quic_room fetched models

Compute the remaining byte-list capacity after reserving space for wakeups.

## Source

The local ByteList layout defines the subtraction of its 24-byte header, the bytes already published, and the step's wakeup reserve. The Lean reference uses natural-number subtraction, which gives zero when the reserve exceeds the available room. [Requirements](../reference/node.md#function-quic_room) · [Lean reference](../../lean/Reference/QuicRoom.lean)

The three models cover 9 x86-64 instructions, 10 ARM64 instructions, and 12 RV64GC instructions. Each model fetches the instructions from the declared executable image. The x86-64 decoder covers the nine reached encodings. ARM64 uses the pinned decoder and Step relation. The RV64GC model uses the Sail fetch and decode path and dispatches the reached base instructions to Sail's instruction handlers.

- x86-64 uses X86Lean 2a32a6ec0b5ddfe625f3720ac647082830390917. [Model](../../lean/Models/QuicRoomX86_64.lean)
- ARM64 uses the trusted ISA semantics at b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b. [Model](../../lean/Models/QuicRoomARM64.lean)
- RV64GC uses the Sail import at 51c635c460125ac87955d061fcd902ce03b8011f and Lean Sail 079463134b9c50450b8393e1566a09fc492a34d9. [Model](../../lean/Models/QuicRoomRISCV64.lean)

## Assumptions

- The loader supplies the linked code and continuation at the declared addresses. A profile supplies the declared slide and core ABI return state.
- The caller prevents input mutation during the call and grants exclusive access to the result. It keeps the result disjoint from the inputs, code, constants and the callee's stack.
- RV64GC uses stable Linux user mappings over ordinary RAM and excludes the writable output from the physical footprint of code, inputs and translation structures, including address synonyms.
- Timing is modeled by fixed public retirement and access costs. The trace exposes instruction sites and argument addresses, and on x86-64 the stack return address. The address sequence is independent of the input values and previous result bytes.

## Registration

Each expected statement instantiates the common Equal baseline with fetched execution, the same reference word, exact output bytes, ABI preservation and bounds. The function has a single successful status and publishes no actions. [Shared contract](../../lean/Expected/QuicRoomContract.lean)

| ISA | Targets | Expected | Proof |
|---|---|---|---|
| x86-64 | Linux, macOS, Windows | [Statements](../../lean/Requirements/QuicRoomX86_64Equal.lean) | [Theorems](../../lean/Proofs/QuicRoomX86_64.lean) |
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Requirements/QuicRoomARM64Equal.lean) | [Theorems](../../lean/Proofs/QuicRoomARM64.lean) |
| RV64GC | Linux | [Statement](../../lean/Requirements/QuicRoomRISCV64Equal.lean) | [Theorem](../../lean/Proofs/QuicRoomRISCV64.lean) |

## Linked evidence

- The independent expected-source seal at 8420c224 has SHA-256 ef1ef0382f56cf35f1c4b77879230ae9a8238a48d20203ecc5a32022438ce40a.
- The seven development runners were built from assembly commit 849c855c. Their manifest SHA-256 is 0e93d4007002bc0eab537f8b32a1d0f071fb42e0a1278439cd7eef7ca692c131. The linked call and image audit SHA-256 is 3309f27417f6a8745c2a6dc033e6bb21979d840c30f7f398be12c1daafa0b610.
- The linked audit found 10 direct calls to the leaf on each profile. The modeled symbol extents are 26 x86-64 bytes, 40 ARM64 bytes and 48 RV64GC bytes. The audited tools accept ELF, Mach-O and PE inputs. The development evidence assumes their correspondence to the artifact formats and the loader behavior above. [Lean image comparison](../../tests/runner/lean/CheckRoomImages.lean)
- Nine boundary vectors passed the Lean reference and the Linux x86-64, ARM64 and RV64GC executables. The same vectors passed natively against the audited macOS ARM64 core object. Linux x86-64 ran natively and Linux ARM64 and RV64GC ran with QEMU. [Lean vectors](../../tests/lean/QuicRoomVectors.lean) · [Linux vector runner](../../tests/verification/check_room_linux.sh)


| ISA | Symbol image SHA-256 |
|---|---|
| x86-64 | 2191b315ee0c74f19d4827b018f316a71a38248c0716b2b25766249b121575a0 |
| ARM64 | 9b583eeb08fdb1373b1e4976b952bfd1dfc6ed858f2e504e95207295690f558b |
| RV64GC | f6be5f6e8242521b6cff1d93857202bb7640391f06b4bf4049f9e235ae445afa |
