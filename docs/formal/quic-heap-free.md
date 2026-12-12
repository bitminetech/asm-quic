# quic_heap_free

The leaf accepts a state pointer and a pointer to a readable, little-endian
64-bit state-relative payload offset. It returns status zero. Offset zero
leaves the input word and state bytes unchanged. For a valid allocated
offset, the leaf subtracts the original block size from the used counter,
removes each equal-order free buddy, and inserts the merged block into its
order's free list.

The [independent reference](../../lean/Reference/QuicHeapFree.lean) uses the
shared buddy partition and free-list models and the ETHLIB byte-order interface.
The entry contract binds the heap geometry to a separately supplied accessible
state extent. It keeps the offset buffer, linked code and state disjoint, and
accounts for the x86-64 return slot. The public observation key includes the
offset, pointer information and allocator topology. Heap payload bytes and the
used counter are private. The RV64 contract ties data grants to guest virtual
leases and to the current Sail memory, including after stores.

## Linked proofs

| Target | Linked symbol bytes | Lean module | Checked theorems |
|---|---:|---|---|
| ARM64 Linux, macOS, Windows | 240 | [Proofs.QuicHeapFreeARM64](../../lean/Proofs/QuicHeapFreeARM64.lean) | `Quic.HeapFree.ARM64.{linux,macos,windows}_equal` |
| x86-64 Linux, macOS, Windows | 208 | [Proofs.QuicHeapFreeX86](../../lean/Proofs/QuicHeapFreeX86.lean) | `Quic.HeapFree.X86_64.{linux,macos,windows}_equal` |
| RV64 Linux | 194 | [Proofs.QuicHeapFreeRISCV64](../../lean/Proofs/QuicHeapFreeRISCV64.lean) | `Quic.HeapFree.RISCV64.linux_equal` |

All seven statements are `Baseline.Equal` over the registered, fetched ISA
execution. They prove the byte result, allowed accesses, ABI and protected
regions, existence and bounded termination, and equal observations for equal
public keys. Linux RV64 fetches use the 194-byte symbol and the two following
linked bytes `01 00`, which complete the last aligned fetch granule.

The linked binaries use assembly commit
`c8a3318cc5c785c70fd5c51251f730f079ecc754`. Across each of the seven profiles,
the audit compared all 16 call instructions and following instructions with
the [registered edge table](../../lean/Expected/QuicHeapFreeLinked.lean),
decoded each direct call target, and counted nine distinct callers and zero
outgoing calls. The linked audit manifest is
`integration/quic-heap-free-linked-c8a3318.json` with SHA-256
`4623bdacb63e412287cebff59e930f0305b92ca156ad21b4d9fbc56b9058c26b`.

## Verification evidence

Lean 4.29.1 rebuilt the project closure and ETHLIB ByteOrder from source with
the pinned ISA dependencies. `CheckScoped` compared each final theorem with the
sealed expected statement and checked its axiom closure
`[propext, Quot.sound, Classical.choice]`. `leanchecker --fresh` checked each
architecture's proof closure. The replay also compared the model image with
the linked images byte for byte.

- Reference commit `8535dff433b1932519e5ac0c464ee118a98959a0`.
  Candidate-free seal SHA-256
  `ed9fa8e2b5fc4c0c5e0de1cf04d8b123a10a2fcb4748908f74af6ae856009ebf`.
- Expected commit `b257286bb916795e776ef5ae532ca4db27c2edf6`.
  Candidate-free seal SHA-256
  `65514e5160e1fa4e07db82c54af4a6cc968564277fbad7f79e8a7bce20c3df37`.
- Architecture contract commit `0db3e07f58a9ba89c5b6a46925b179de265ee7e8`.
  ETHLIB commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

| ISA | Symbol SHA-256 |
|---|---|
| ARM64 | `2b7ae0bbe6c94d07a608ea02c91b8e61aee56123656e8a73729e4a8688613934` |
| x86-64 | `cdc2c1d5f9f35385ceea7fa35601bf1a314d4ff431f41bab73af968d3e3257f5` |
| RV64 | `c1cf4af72c0682438c2b8f5569a5e965007d4f1267e4c181c87795bb2f35fde4` |
| RV64 including fetch padding | `af04aec9df06a9c69a18cd3f2b0d6e8449be26283a84502b8a30e12ada1b9ba9` |

Replay logs are relative to the VM directory `quic-heap-free-agent`.

| Evidence log | SHA-256 |
|---|---|
| `replay-arm-6e3fdc3/replay.log` | `b509f63833445e22316ff973e31868c8404ad514d682dae893a4ea093d1a22e8` |
| `replay-x86-d22da3f/replay.log` | `3a526855861ad3d530b65d1a4c3d8602221816abb3b845dec286c18c8e74b20d` |
| `replay-rv-6e3fdc3/replay.log` | `5d0c865d8165ad2b0bc6bd04a9f9f95153124adced7b28774735ff2a2f95b49f` |
| `evidence-6e3fdc3/heap-free-verify-linked.log` | `0e5d7f61e96fd34157a257974ab75f2c8f75ffbeeebd468bbf21a96fb73bdd68` |
| `evidence-6e3fdc3/reference-vectors.log` | `455c067dc1629fb681c4e9e59a5e79a5265eed95fc1345d0ad5fd8353ea1c542` |

The [Lean reference vectors](../../tests/runner/lean/QuicHeapFreeVectors.lean)
check the ordered metadata writes and 2,024 bytes for each of four invocations,
including zero, removal at the head, middle and tail of a free list, an
order-mismatch stop, and a cascading merge. Run the vectors with
`lean --run tests/runner/lean/QuicHeapFreeVectors.lean` using the project Lean
search path.

Independent runtime vectors checked 16,785 direct calls per runnable profile,
including zero, shuffled releases, mixed-size and cascading merges, full state
and guards. The fixture is `focused-c8a3318/vectors.c` with SHA-256
`cd3ee7f309229b45c277a162c70bd41f5a1e449969cb3bd631d63fc143ae309c`. Linux ARM64, Linux x86-64, Linux RV64 and macOS ARM64 passed. The
macOS x86-64 and both Windows profiles were linked and statically verified.

The [isolated harness](../../tests/verification/check_core_image_vectors.sh)
ran the [same vectors](../../tests/runner/heap_free_image_vectors.c) on the
seven sealed function bodies for build `c8a3318`. It compares each body
with the bytes in the test executable before running the vectors on Linux,
using native x86-64 or QEMU for ARM64 and RV64. This check covers the local
core ABI. It does not exercise the Windows or macOS loader or system APIs.
The SHA-256 of `integration/focused-images-1cf7c52/quic_heap_free.log` is
`0fc604f6016c8d73014bcdd2b4d0a5fd9c0cae7fe518bf768361c58f64793dc3`.
