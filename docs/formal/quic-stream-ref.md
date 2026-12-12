# `quic_stream_ref` linked development proof

The [reference](../../lean/Reference/QuicStreamRef.lean) packs the kind,
stream generation and slot index into an internal frame reference and
appends it to the packet under construction. It uses the frame-reference
layout from [quic_add_ref](../reference/packets.md#function-quic_add_ref)
and the stream-generation layout from [quic_ref_stream](../reference/recovery.md#function-quic_ref_stream).
The production call sites correspond to the RESET_STREAM, STOP_SENDING
and MAX_STREAM_DATA frame types in the pinned
[ETHLIB QUIC Frame module](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Frame.lean).
The internal packet and stream-slot layouts use the pinned asm-quic
revision `32bb65744bf20f135a0dfeaef89d4cd7278254d6`.

| ISA | Profiles | Expected | Proof | Retired instructions |
|---|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicStreamRefX86_64.lean) | [Equality proofs](../../lean/Proofs/QuicStreamRefX86_64Equal.lean) | 17 |
| ARM64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicStreamRefARM64.lean) | [Equality proofs](../../lean/Proofs/QuicStreamRefARM64Equal.lean) | 14 |
| RV64GC | Linux | [Statement](../../lean/Expected/QuicStreamRefRISCV64.lean) | [Equality and count mutation proofs](../../lean/Proofs/QuicStreamRefRISCV64Equal.lean) | 17 |

The helper takes four borrowed pointers to the kind, stream generation,
slot index and writable packet. The caller reserves one of the packet's
six reference slots before encoding its frame. Under this entry
condition, the fetched-execution proofs establish status zero, exact
packet bytes, the external memory frame, register and stack preservation,
and a bounded trace whose instruction and access observations depend on
public addresses and count. x86-64 reads the stack return word.

## RV64GC ordinary RAM premises

- The model uses the Sail RV64GC import at `51c635c460125ac87955d061fcd902ce03b8011f` and Lean Sail at `079463134b9c50450b8393e1566a09fc492a34d9`.
- The caller supplies an exclusive contiguous physical packet backing. Fetch and store grants use the invocation's entry translation controls and protected footprint. The three physical store spans lie outside that footprint, including through virtual aliases.
- Loads at offsets 0, 12, 16 and 20 use 8, 1, 2 and 4 backed entry bytes respectively. The proof establishes memory preservation through each actual load.
- The store at offset 46 writes the incremented count to the same physical word loaded at entry. The checked `Quic.StreamRef.RISCV64.count_mutation` theorem shows that the fetched return changes byte zero of that word for every admissible count.
- The fetch image includes the two executable bytes following the leaf for aligned fetch granules.

## Linked code

All seven runner images place three direct calls in `quic_stream_out`.
The artifact check reads the executable sections and verifies each call
target, argument setup bytes, continuation, leaf body and RV64GC fetch
padding. Execution proofs start at the helper entry. A separate static
audit checks the caller edges and the reference-capacity gate.

## Evidence

| Artifact | SHA-256 |
|---|---|
| Reference at `a281b55b7842127725671f90fcf1cf13c6febf72` | `c00c04ff912168b1ffbd616c7650b0cdb42d22bb2e26b0aff6aa50f1cf953881` |
| Runner manifest for source `8278d27facf4f47523cb9ba3d636ceb05fd608d6` | `9d43273fb770f5c8378e2bf564dba7ad188e22a76263fd22d6f6b76ccf2a0958` |
| Linked binding report | `43e1ad8c8745999a2db7326c4870838cb4fe9ec8d23380f48bcf1262beb56d18` |
| ARM64 candidate-free closure at `c3d578149ac89eebbb2ebf1fda1d7ca4d156c3fc` | `5b9c2513ec4a69ae82c1ada76c64885bc4415ffbc2e8414766c07e2a534602d5` |
| x86-64 candidate-free closure at `5f1eb270dcf8529a4ec5aff331415726e07b488c` | `731b626bd6a334d45e20496264de408f8702fdc8d3eeb7d8b79e3a53a337f915` |
| Prior RV64GC candidate-free closure at `91a26c5c7fd86ddd6787fdf418009bd849f2cdcd` | `3c1ad2bbe11cf9b4494f2e00eb06bf55df405d1f1776bec4d31e0cd469c0fe3c` |
| Candidate source at `3b0462edced932bb014051bdcfcb48e6dc82574c` | `e0118de0cc5d6d5f705d6ca8fe7c03be7f865f5c9fc9391a4fd6a8a9636a224b` |
| Independent executable-byte check log | `8ff92368705391e7bb728ceb34a98207490b60b932710851beef9794d7da6015` |
| Lean reference vector log | `8334b90455949d722a369fcb11d9e50ebcf5d4c6f548ba341c6793c24c24403c` |

The [Lean vector runner](../../tests/lean/QuicStreamRefVectors.lean) and
the [C fixture](../../tests/verification/quic_stream_ref_vectors.c)
compare all packet bytes across 78,000 cases. These cover all six
admissible counts, every kind byte, four additional kind values,
five generation values, five slot values and two prior packet patterns.
The C fixture also checks input and packet guards. The aligned fixture
(SHA-256 `dd16163e1171a23faf961fbe548e759465f928b280235558ecc6d348ceb42f93`)
passed on Linux x86-64, ARM64, RV64GC and native macOS ARM64. The Linux
logs are in `quic-stream-ref-agent/focused-aligned-8278d27/`. The native
macOS log has SHA-256
`286eb91b8a752c10637ae45ab4b08127c7391e9b0441c816d74b33ebaed2cdcf`.
The runner and loop suites passed on the same four profiles.

## Independent replay

Lean 4.29.1 rebuilt each sealed expected closure from source, checked all
seven candidate declarations against the independent expected types by
definitional equality, and audited their transitive axioms. The only
axioms were `propext`, `Quot.sound` and `Classical.choice`.
`leanchecker --fresh` replayed each architecture module. The replay
script and logs are under `quic-stream-ref-agent/` on the development
server.

| Artifact | SHA-256 |
|---|---|
| `replay-3b0462e.sh` | `2da9bfa75212b4afce845ea92af2751b740471424879e1cdef5dc61fee72dbc4` |
| `replay-3b0462e-x86.log` | `f47fe82a7e981c258616cb132c73eb42f4d1121aa73f5b3e8d8fcef7c55a45b5` |
| `replay-3b0462e-rv.log` | `5596f647204acbf06dbac20fb4821e3e479f447497d4f4395d3912122e00b81e` |
| `replay-3b0462e-arm.log` | `94af50bf16a819b5974ca21100b61578e330f57855614289659d85a00184ca29` |

## Revised RV64GC replay

Lean 4.29.1 rebuilt the expected closure from
`trusted/stream-ref-rv-equal-2132921/source.tar`, independently sealed at
`213292123b6a73955c893c6c1b8e5bc6c794a1cc`.
`CheckScoped` matched `Quic.StreamRef.RISCV64.linux_equal` and
`Quic.StreamRef.RISCV64.count_mutation` to the sealed
`LinuxExpected` and `CountMutation` definitions. Both audits reported
`propext`, `Quot.sound` and `Classical.choice`. `leanchecker --fresh`
replayed the RV64GC proof module. This replay supersedes the earlier
RV64GC equality replay.

The linked byte check matched the seven runner digests and instruction
images for artifact revision `8278d27`. The RV64GC ELF check used
program headers, `readelf` and Python to confirm a read-execute mapping
for the 52 leaf bytes and two fetch-padding bytes. It checked the
absence of relocations in that window and the bytes, targets and
continuations of the three incoming calls. The runtime loader supplies
the modeled executable mapping. The rerun matched all 78,000 packet
vectors in Lean and on Linux RV64GC under QEMU.

| Artifact in `quic-stream-ref-agent/ram-2132921/` unless noted | SHA-256 |
|---|---|
| Sealed RV64GC Expected closure | `36ed7e64197865e2f5ad3409eae205ffa9834c3b177fb2067656281837232dd8` |
| `replay.sh` | `67dd3ab86808b096e989ffb2c7c218ed701fef210c1748b2ccbaa28f9e6d1857` |
| `replay.log` | `d7cce612b8c8a994b798229b49d7f443bec379bf7a58081e76ed891d783cfa4e` |
| `rv-mapping.log` | `075c78c034ca4eb1ec6e25ec2a3e13187136733d648c570d4bb8a3d091fb7594` |
| `focused-rv.log` | `337f8eddbda87aa94478e543c14bebe935a1dc7514f6748bf6d9ae03bfabf781` |
