# TLS transcript hash

[The caller contract](../reference/tls.md#function-quic_tls_hash) covers the
local L0 helper. The core ABI carries one pointer to an initialized TLS block.
The owner establishes an aligned, accessible allocation through byte 8167,
the ByteList header and count, exclusive digest and stack storage, and a stable
mapping of both executable images. The loader supplies the target ISA and
ordinary memory profile. The per-ISA entry definitions specify the register,
address and protection details.

## What the proof checks

Every admissible invocation reaches the return instruction through the
wrapper prefix, the fetched implementation of `crypto_sha256` and the wrapper
suffix. The linked proofs derive the SHA postcondition from instructions.
The older parameterized `ShaContract` theorems remain development lemmas.
The result is status zero and the 32 bytes of EthLib `Sha256.hash32` of the
original payload, with the original return address, preserved nonvolatile
registers and a frame outside the private stack and digest. The
[reference bridge](../../lean/Proofs/QuicTlsHashReference.lean) relates
the two EthLib versions for arbitrary bytes. See the
[dependency record](../models/sha256-dependency.md) for revisions.

| ISA | Wrapper bytes | SHA image bytes | Wrapper steps | Private stack with SHA |
|---|---:|---:|---:|---:|
| [x86-64](../../lean/Proofs/QuicTlsHashX86_64Registered.lean) | 48 | 1200 | 18 | 600 |
| [ARM64](../../lean/Proofs/QuicTlsHashARM64Registered.lean) | 68 | 896 | 17 | 512 |
| [RV64](../../lean/Proofs/QuicTlsHashRISCV64Registered.lean) | 70 plus 10 alignment bytes | 1344 | 32 | 592 |

The upper bound is 610,000 instructions for every count through 7,440.
The x86-64 model also reads the caller's eight-byte return slot. ARM64
compares the observed data and instruction accesses to a restricted
permission view with the same bytes. RISC-V retires in Linux user mode.
The Sail platform supplies ordinary aligned RAM transactions, instruction
fetch, address translation and a stable, nonaliasing mapping for written
bytes. The caller and child use the same Sail machine. These are conditional
claims about the pinned ISA models and loader mappings.

## Ownership and observations

The digest and private stack may initially contain arbitrary data. The
owner keeps both writable regions exclusive, including with respect to
other threads, devices and signal handlers. Shared code and transcript
bytes stay immutable during the call. These conditions permit independent
concurrent calls. There is no synchronization, ownership transfer,
allocation, release, OS operation or pending access. Every call succeeds
under these conditions. Failure rollback and cancellation paths are
unreachable. The result does not promise erasure of private stack bytes.

The two-run statement fixes the placement, public pointers, return location
and transcript count. It permits different transcript contents, prior
digests, saved registers and scratch. The two executions have the same
control and memory-address observations and the same cost for any price
function on those observations. The claim covers the specified architectural
trace. Physical cycles, speculation, caches and application-level timing
remain outside this model. The owner controls transcript preparation,
invocation timing and use of the digest.

## Evidence

The [registration](../../lean/Expected/QuicTlsHashRegistered.lean)
includes placement and payload witnesses. Every admitted length fits, and
two different payloads exist for each positive length. These are data and
address witnesses. They do not construct an entire OS machine state.
The [link checker](../../tests/verification/check_tls_hash_linked.py)
checks all five direct callers, the relocated SHA branch and continuation,
and the RX bytes including the constants, padding and initial hash state.
The shared slide preserves the branch destination. There are three Linux
placements, two macOS placements and two Windows placements.

The [vector generator](../../tests/verification/QuicTlsHashReferenceVectors.lean)
emits 426 EthLib digest records including empty, padding boundaries and
full-capacity inputs. The [harness](../../tests/verification/check_tls_hash_linked_vectors.py)
executes each twice with distinct initial memory and alignment, comparing
status and all 8,240 bytes of the test allocation. It stages only the two
checked slices at their original relative distance. These Linux native
and QEMU tests cover core text from each runner. Native OS loader behavior
is outside the harness.
