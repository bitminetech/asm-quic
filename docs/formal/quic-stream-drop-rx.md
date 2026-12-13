# quic_stream_drop_rx

The routine accepts an aligned state arena pointer and a pointer to an aligned,
readable little-endian 64-bit state-relative stream offset. For a live stream
slot, it detaches and frees each receive fragment in chain order and returns
zero. The input offset and other stream fields are preserved. An empty chain
preserves the state bytes.

The [independent reference](../../lean/Reference/QuicStreamDropRx.lean)
requires a finite, duplicate-free chain of allocated receive fragments.
Each release reads the next offset from the current fragment, updates the
stream's head, and applies the independent heap-free transition. The proof
carries forward ownership of the remaining fragments as the allocator merges
free buddies. It uses the ETHLIB byte-order interface.

## Linked proofs

| Target | Checked theorem |
|---|---|
| ARM64 Linux | `Quic.StreamDropRx.ARM64.linux_equal` |
| ARM64 macOS | `Quic.StreamDropRx.ARM64.macos_equal` |
| ARM64 Windows | `Quic.StreamDropRx.ARM64.windows_equal` |

The [ARM64 proof](../../lean/Proofs/QuicStreamDropRxARM64.lean) establishes
`Baseline.Equal` over fetched instructions for each listed target. It covers
the result and state bytes, preserved ABI and protected bytes, allowed
instruction and data accesses, entry obligations at every nested call,
termination for all admitted receive chains, and identical observations for
equal public keys. Those keys include public chain and allocator topology.
Receive payload bytes and the allocator's used-byte counter are private.
The nested call composes the independently certified
[quic_heap_free](quic-heap-free.md) execution with its audited relinked
addresses. The x86-64 and RV64 profiles remain open.

## Verification evidence

An independent Lean 4.29.1 replay rebuilt 79 repository modules and pinned
ETHLIB ByteOrder from source at proof commit
`c2463fe29afe14647bff132a0100d4338ccb17aa`. It ran `leanchecker --fresh`
and checked each of the three wrapper theorems and all three linked callee
theorems against their sealed statements. Each theorem's axiom closure was
`[propext, Quot.sound, Classical.choice]`. The replay compared the 76 wrapper
bytes and 240 callee bytes with each ARM64 linked image, and checked three
independent reference vectors of 1,992 bytes each.

The [replay script](../../tests/runner/replay-stream-drop-rx-arm64.sh) accepts
the absolute trusted artifact directory, integration directory, and Lean
4.29.1 binary directory. It stages the committed source in a separate
directory and applies the callee address overlay there.

- Assembly commit `3050f92c8a524b8ba5244cc73a3057f6945367ef`. Each profile
  has two linked incoming sites and one direct outgoing call to `quic_heap_free`.
- Reference commit `ddfab8ddc8c1ee6c0234fae30cd155414843b4cd`. Source seal
  SHA-256 `e54614b662b346d7317b7b096a5fd0ad1631b66075da72f2934ca230c429ee74`.
- Expected commit `4aa4d99dd6fee3280e45cd1236f8378e8813326d`. Source seal
  SHA-256 `cefe7ab663d567d192222b8cfcb2d5a8a94ec3b7248f8c879c714dc67edf8926`.
- Callee edge overlay SHA-256
  `3a1cb1b4b24dc8034ed2fe2929d391399106093ebf290a0f1aa2b4d0575d25da`.
  It binds the sealed heap-free statement to the audited linked edge table.
- Architecture contract commit `0db3e07f58a9ba89c5b6a46925b179de265ee7e8`.
  ETHLIB commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
- The focused linked runner replay records 2,736 cases per linked pair.
  Its log is `integration/focused-images-3050f92/quic_stream_drop_rx.log`,
  SHA-256 `26c2e50eaadeb7702311782c8dd2b8dde4e01bb4507a3aa1f5b517ea1e400048`.
