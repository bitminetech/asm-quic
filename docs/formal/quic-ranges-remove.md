# Stream range deletion development evidence

The [stream range deletion contract](../reference/streams.md#function-quic_ranges_remove)
defines an exclusive list borrow and a separate 16-byte selection containing
the index and capacity. Capacity four covers lost stream and CRYPTO receive
ranges. Capacity six covers acknowledged stream ranges. The count occupies
one byte and the other seven header bytes may contain arbitrary metadata.
The [byte reference](../../lean/Reference/QuicRangesRemove.lean) implements
the internal list layout. It returns status 0 after stable deletion and
status 2 with full rollback for an oversized count or inactive index.

`Quic.RangesRemove.loop_refines_reference` proves agreement of the byte
loop with the reference for every prior byte, count, index and capacity.
The changed-byte set is the count byte and the destinations of the stable
shift. This preserves the vacated slot, inactive slots, header metadata
and surrounding memory.

## Linked executable evidence

The assembly revision was `8b35825611861f2edd4af0caa8844e85d8e3dce9`.
The independent runner manifest `trusted/artifacts-8b35825/runners.json`
has SHA-256 `f65508b13167dd2b09bed9788812c69925ff8ef2511c7c1e20cf4591659e4e65`.
The linked receipt `integration/quic-ranges-remove-linked-8b35825.json`
has SHA-256 `669d64714faf584907170d41255ccc2e0d91ffa3a691026d2877083f76d528fb`.
It records each exact leaf image, internal branch target, caller argument setup,
direct call encoding and continuation for `quic_stream_advance`,
`quic_ranges_add` and `quic_stream_out`.

| Profiles | Expected statement | Proof | Leaf image | Retired-instruction bound |
| --- | --- | --- | ---: | ---: |
| ARM64, Linux, Windows and macOS | [Expected](../../lean/Expected/QuicRangesRemoveARM64Baseline.lean) | [Proof](../../lean/Proofs/QuicRangesRemoveARM64Baseline.lean) | 84 bytes | 54 |
| x86-64, Linux, Windows and macOS | [Expected](../../lean/Expected/QuicRangesRemoveX86Baseline.lean) | [Proof](../../lean/Proofs/QuicRangesRemoveX86Baseline.lean) | 73 bytes | 74 |
| RISC-V, Linux | [Expected](../../lean/Expected/QuicRangesRemoveRISCV64Baseline.lean) | [Proof](../../lean/Proofs/QuicRangesRemoveRISCV64Baseline.lean) | 68 bytes | 62 |

The registered models use fetched instructions, prove the same status and
byte effect as the reference, and establish the return ABI and access
footprint. The trace and timing claims compare calls with equal public
addresses, count, index, capacity and return context. The timing model
charges for retirement and for each architectural event. On x86-64 the
data trace includes the saved continuation read. On RISC-V it includes the
two word loads and two word stores in their actual interleaved order.

## Replay

[Scoped replay](../../tests/verification/replay_ranges_remove_scoped.sh)
rebuilds the independent expected statements and candidate proofs with
Lean 4.29.1, checks the declaration providers and axiom closures, runs
`leanchecker --fresh` and compares the exported images against the
independently extracted runner images.

```sh
for isa in arm64 x86_64 riscv64; do
  bash tests/verification/replay_ranges_remove_scoped.sh "$isa" "$trusted_root" "$lean_bin"
done
```

All seven development profiles passed the scoped replay. The axiom
closure for each profile was `propext`, `Quot.sound` and
`Classical.choice`.

| Server replay log | SHA-256 |
| --- | --- |
| `quic_ranges_remove/scoped-arm64.log` | `0642f3aa5a92c9057e083ae112767731eeff79725a656699565e7adaef33e8eb` |
| `quic_ranges_remove/scoped-x86_64.log` | `ed343ebfef96638950cd10ce97cf729c59d03e1ddcf9816c7124780c343fc410` |
| `quic_ranges_remove/scoped-riscv64.log` | `e3916879c2e564954d0aee05f2ba20c6c7d3ec7483b6c5429bbd480c504f5b30` |

The direct caller supplies the valid, aligned, disjoint list and selection
buffers, stable executable mapping, return context and ordinary RAM
permissions. RISC-V additionally uses stable translation, protected
fetch grants and a contiguous physical projection of the list. The runtime
environment supplies exclusive access and stable mappings until return.

## Focused vectors

Linux ARM64, Linux x86-64, Linux RISC-V and native macOS ARM64 passed
20,480 focused cases each. The cases cover both capacities, all count
bytes, every active index, two additional oversized 64-bit indices and
four metadata patterns. The runtime fixture checks status, the full list
and surrounding words, and the untouched selection and its canaries.
The [runtime fixture](../../tests/runner/ranges_remove.c) has SHA-256
`2670f9d6af2f137cc3f01c596c8674a73d3dcd5fa5abdf967f6a1fec7ba12590`.
[Lean vector comparison](../../tests/runner/lean/QuicRangesRemoveVectors.lean)
checked the same C oracle status and all 120 fixture bytes in every case.
The comparison log has SHA-256
`d056c87618f6bdce8d20c4a99c4da03d41746d0c077ee8fa1174083a049ec356`.
