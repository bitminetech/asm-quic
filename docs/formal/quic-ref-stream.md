# `quic_ref_stream` linked proof

The [reference](../../lean/Reference/QuicRefStream.lean) was frozen at asm-quic
`73fd5fd639c0783fdc70596f1c990c7dcd29f8e2` in
`trusted/ref-stream-reference-closure-73fd5fd/source.tar`
(SHA-256 `f19f0098db04d8728de87d9752899e5540663f6f12e3ab7cfaf8293cdae1f238`).
The [callable contract](../reference/recovery.md#function-quic_ref_stream)
uses the explicit state buffer, a borrowed u64 reference offset and an
exclusive u64 result word. Status is zero. The result is a state-relative
slot offset when the unsigned index is in range, the slot is live and the
low 16 generation bits match. All other paths write a zero word. The ABI
follows asm-standard `0db3e07f58a9ba89c5b6a46925b179de265ee7e8`.

| Profile | Scoped equal theorem |
|---|---|
| Linux x86-64 | [`linux_equal`](../../lean/Proofs/QuicRefStreamX86.lean#L677) |
| Windows x86-64 | [`windows_equal`](../../lean/Proofs/QuicRefStreamX86.lean#L678) |
| macOS x86-64 | [`macos_equal`](../../lean/Proofs/QuicRefStreamX86.lean#L679) |
| Linux ARM64 | [`linux_equal`](../../lean/Proofs/QuicRefStreamARM64.lean#L737) |
| Windows ARM64 | [`windows_equal`](../../lean/Proofs/QuicRefStreamARM64.lean#L738) |
| macOS ARM64 | [`macos_equal`](../../lean/Proofs/QuicRefStreamARM64.lean#L739) |
| Linux RV64GC | [`linux_equal`](../../lean/Proofs/QuicRefStreamRV.lean#L1047) |

## Bounds and premises

The proof assumes a non-wrapping state extent with a valid 16-byte reference
record and the stream-table layout. It reads the table offset at state byte
928 and the count at byte 936. Slot placement uses the 352-byte stride and
the index bound before dereferencing. Borrowed arguments and code are
preserved. The result word is exclusive and disjoint from the readable state,
reference-offset word and executable footprint. The platform supplies the
linked entry and ABI return state. RV64GC additionally uses the pinned
user-mode Sail configuration and stable ordinary RAM translation with a
physically separate output word.

The shared contract bounds execution by 21 retirements. It covers fetch
granules, data addresses and widths, and preservation of memory outside the
eight output bytes. The public trace key includes the lookup addresses,
relative reference and slot offsets, stack, continuation and the selected
path. Timing equality compares identical public keys under the same timing
environment.

## Linked and native evidence

The current [image registration](../../lean/Expected/QuicRefStreamImages.lean)
covers two incoming calls per target. Acknowledged STREAM and RESET_STREAM
share one lookup. The other lookup handles lost STREAM, MAX_STREAM_DATA,
RESET_STREAM and STOP_SENDING references.

The earlier seven exact runners were linked from assembly revision
`7d2d98f360a52aa60b4c5eedaca642aa0e9fc3c1`.
The sealed runner manifest `trusted/artifacts-7d2d98f/runners.json` has
SHA-256 `a2cc7e18903bc18c2af9e9e8479e838549890aa28e47b775c8f92f66814e2ee3`.
The linked report `integration/quic-ref-stream-linked-7d2d98f.json` binds the
terminal-inclusive leaf images and four incoming call setups and continuations
per profile. Its SHA-256 is
`e41cdcad5a60fdbc8707766fc253c05f6d39a38c159abd88b6bba8f69ac8d234`.

The focused vectors passed on Linux x86-64, ARM64 and RV64GC, and on native
macOS ARM64 after byte-preserving symbol globalization. They cover both slots,
out-of-range indices, inactive slots, matching and mismatching low generations
with nonzero high bits, exact writes and input preservation. The fixture
SHA-256 is `dd31faa1ecaf2501128fff76813e8eb45723ecf9eac982a29646a3a23ecd3305`.
The native macOS ARM64 log SHA-256 is
`9fa5ba3180cb0fe04c6d16c87e347e2d7d5bdcbfffe021ca3eab157a776d748b`.

## Fresh Lean replay

Lean 4.29.1 checked all seven statements against the independently sealed
Expected sources. Each scope audit reported only `propext`, `Quot.sound`
and `Classical.choice`. Fresh kernel replay passed for all three modules.

| ISA | Sealed Expected archive | Checked proof revision | Fresh replay log SHA-256 |
|---|---|---|---|
| ARM64 | `trusted/ref-stream-arm-expected-b77ef2c/source.tar` · `3c5b6fdc30e4da5f4d4d76fb08a9253d8367d4d4680350c7343d3e8693b434a4` | `b91f611b` | `05659f792474c3593eac79569775ceb862af9538c10fa5a906b7ea3f91f4a4a0` |
| x86-64 | `trusted/ref-stream-x86-expected-4e54295/source.tar` · `493b2a7d1a1db0a1903541ee3dbc2a2ad50388128eb7a1df01b5a6be145761f9` | `879521f7` | `107a4744012735cb5c4cd668c5602fa08abc9714aa4414509bdb41931f5407be` |
| RV64GC | `trusted/ref-stream-rv-expected-a08f03a/source.tar` · `0732ea177ade11a0ccf7fa2e2989fb82c04e6a41b75f0510e252b26fddcf0f27` | `1a95e361` | `ce88a4e3bbf627b8a6d00745c91db92b4210dcc8d16bca3ca1bf5a86db92dbc3` |

The replay logs are `fresh-arm-kernel.log`, `fresh-x86-kernel.log`
and `fresh-rv-kernel.log` under `quic-ref-stream-agent/`. The receipt commit
removes only a trailing blank line in the shared Expected Lean source.
The checked theorem statements are unchanged.
