# Function `quic_add_ref`

The [callable requirements](../reference/packets.md#function-quic_add_ref) specify a 16-byte frame-reference append to an exclusively borrowed 160-byte packet record. The caller supplies a used count below six. The [Lean reference](../../lean/Reference/QuicAddRef.lean) follows the internal packet layout at asm-quic `32bb65744bf20f135a0dfeaef89d4cd7278254d6`. The pinned ETHLIB QUIC revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` provides the external QUIC reference where applicable. The internal packet-construction layout comes from asm-quic.

## Checked statements

| Profiles | Expected statement | Checked proof |
|---|---|---|
| Linux, Windows and macOS x86-64 | [Expected.QuicAddRefX86_64](../../lean/Expected/QuicAddRefX86_64.lean) | [Quic.AddRef.X86_64](../../lean/Proofs/QuicAddRefX86_64Equal.lean) |
| Linux, Windows and macOS ARM64 | [Expected.QuicAddRefARM64](../../lean/Expected/QuicAddRefARM64.lean) | [Quic.AddRef.ARM64](../../lean/Proofs/QuicAddRefARM64Equal.lean) |
| Linux RV64GC | [LinuxExpected and CountMutation](../../lean/Expected/QuicAddRefRISCV64.lean) | [`linux_equal`](../../lean/Proofs/QuicAddRefRISCV64Equal.lean#L210) and [`count_mutation`](../../lean/Proofs/QuicAddRefRISCV64Equal.lean#L195) |

The RV64 `Baseline.Equal` proof retires 12 fetched instructions and returns zero. It puts the two entry reference words into the selected slot, increments the entry count, and preserves the ABI and memory outside those three words. The checked trace covers fetch granules and data access addresses and widths. Trace equality uses the same public code base, packet address, reference address, and entry count. Timing compares equal traces under the same event-cost function.

## RV64 ordinary RAM premises

- The execution uses pinned Sail fetch, decoding, and the reached instruction handlers. The Sail RV64GC import is `51c635c460125ac87955d061fcd902ce03b8011f` and Lean Sail is `079463134b9c50450b8393e1566a09fc492a34d9`.
- The caller supplies aligned, non-wrapping extents and an exclusive contiguous physical packet backing. The platform supplies the linked executable mapping, user-mode controls, and ordinary RAM permissions for the invocation.
- Fetch and store grants apply while the entry translation controls and protected footprint agree. The footprint covers the storage those grants rely on. The three physical write spans are disjoint from it, including through virtual aliases.
- Each load grant identifies its physical backing and ties the little-endian word to the entry snapshot. The proof preserves all eight bytes through the actual load at offset 0, 12, or 14. The count can then change on the store at offset 22.
- The count-mutation theorem witnesses the change in the physical count word on the fetched return path. The increment changes byte zero for every permitted entry count from zero through five.

## Replay and linked evidence

Lean 4.29.1 checked the seven equality statements against independently sealed Expected sources. It also checked the RV64 count-mutation statement against the revised RV64 seal. Each `CheckScoped` audit reported only `propext`, `Quot.sound`, and `Classical.choice`. Each proof module passed `leanchecker --fresh`.

| ISA | Sealed Expected archive under `trusted/` | Archive SHA-256 | Replay log under `quic-add-ref-agent/` |
|---|---|---|---|
| x86-64 | `add-ref-expected-x86-78ebee4/source.tar` | `07acbc3d9d5884d7b87a04016ba168d0dc6c1efa7451202371a8366e56441fa7` | `fresh-x86-replay-273f8cb.log` |
| ARM64 | `add-ref-arm-expected-41b67a6/source.tar` | `e2fb961cdcb1ccc70b90484aee89481be864ed70689395f505c20b1c8e04cd33` | `fresh-arm-replay-44c0a29.log` |
| RV64GC | `add-ref-expected-rv-69b5441/source.tar` | `4d5f733b45af3657bb5a9287736dac646fa15e963a80a41a1ce5d0c07d9db0cb` | `rv-candidate-69b5441/second-replay.log` |

The retained development reports `integration/quic-add-ref-linked-0e45b83.json` and `integration/quic-add-ref-linked-184a63c.json` record the linked images and incoming control transfers. Their SHA-256 digests are `984831d2f10bb864510177e8d7718764e0efb1efc17352be314f420dd72f27a6` and `6b0b28a2b65593a51d6bb5d54fbdd6e2e7e7d48a4618ed9f5b4cdbdfbe7d0f5c`, respectively. The corresponding `trusted/artifacts-*/runners.json` manifests match all seven runner digests for each revision.

The fresh RV64 linked check compares each runner's read-execute mapping with the sealed 28-byte model image and two fetch-padding bytes. It checks the absence of relocations in the fetch window and the bytes and destination of each of the seven incoming direct calls or tail jumps. The check uses the ELF program headers, `readelf`, and a Python byte comparison. The loader and execution environment supply the modeled mapping at runtime. The transcript is `quic-add-ref-agent/rv-candidate-69b5441/linked.log`.

## Vectors

The focused fixture exercises all six initial counts with five reference patterns. Its expected bytes come from the internal packet layout. It checks status, the exact writes, and preservation of the reference and guard words. Its SHA-256 is `66370daf23ab3ff979b7403028ce6dcfb501a2199a688bc5e9a4a35ebc86ff7c`.

All 30 cases passed on Linux x86-64, ARM64 and RV64GC for both linked revisions. The retained focused macOS ARM64 run passed all 30 cases at `0e45b83`. The RV64 integration runner passed the packet vectors and ABI and stack checks for both revisions. The Lean reference matched the same 30 cases. The fresh focused, integration, and reference logs are under `quic-add-ref-agent/rv-candidate-69b5441/`.
