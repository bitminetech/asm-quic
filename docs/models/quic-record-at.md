# `quic_record_at` scoped model evidence

The [registered Section 8 baseline](../formal/quic-record-at.md) uses the
integrated development build. This page records the earlier scoped replay.

## Sent-record indexing

The operation maps a logical index relative to the oldest slot to a byte offset
in the state allocation. The [Lean reference](../../lean/Reference/QuicRecordAt.lean)
uses modulo for the ring and the layout uses a 128-byte stride. The assembly
adds the head and index, selects the sum or the sum minus capacity, and adds the
scaled slot to `C_SENT`. The RISC-V reference output uses ETHLIB
`Base.ByteOrder.toLE` for its eight bytes. The local reference derives the indexing
rule from the [function requirements](../reference/recovery.md#function-quic_record_at).
[RFC 9002 Appendix A.1](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.1)
describes tracking sent packets for recovery.

`quic_conn_new` allocates `QUIC_CFG_SENT * SR_SIZE` bytes from the buddy heap.
The configuration accepts up to 65536 requested records. At that limit,
the 16-byte block header causes the allocation to round up to (2^{24}) bytes,
and the recorded capacity can be ((2^{24} - 16) / 128) rounded down, or
131071 records. The head and every accepted index are below that actual
capacity. Zero initialization sets the head and count to zero. Ring tidy
decrements count and advances the head modulo capacity. The discard,
acknowledgment, loss and crypto scans check the index against count. A
record append uses count as its index after the send path establishes
`count < capacity` through `quic_may_elicit` and `quic_ring_free`.
The callers add the returned offset to their state base. They reserve two
aligned stack words for the borrowed index and output buffers, including in
the acknowledgment caller, which also keeps its existing locals.

## Sealed replay

Lean 4.29.1 with `--trust=0` replayed each theorem against the independent
candidate-free source at `d30d1d1ef0b675b18d4cd671e3a7d669963791d0`.
The expected source archive SHA-256 is
`eb46a29dee0633dda7dd128838c65227184fc6b8e4e653db9bc48d13a2369909`.
The expected-only OLean archive SHA-256 is
`7d1651695119d51a2b7b2728c82a6c09f31da8f286f98d5104c2f621b9d06cee`.
All three audits reported only `propext`, `Classical.choice` and `Quot.sound`.

| ISA | Developer candidate | Instructions | Image bytes | Image SHA-256 |
| --- | --- | ---: | ---: | --- |
| ARM64 | `Quic.RecordAt.ARM64.equal` | 12 | 48 | `d204aa340d3aac47b64045b04ecfb2e57370c5bd4d565825eb5ae19119965882` |
| x86-64 | `Quic.RecordAt.X86_64.equal` | 10 | 41 | `9367e228b26230e0ec4c99f134ac31630815bcdde2be2d6eeb347cb8e049890a` |
| RISC-V | `Quic.RecordAt.RISCV64.equal` | 15 | 42 | `7d0d629c8d34f50ab613593af130a192878f56b8a5d800c96ac6e25f87265019` |

The three [linked-image models](../../tests/runner/lean/CheckRecordAtImages.lean)
matched the independently extracted images. The
[linked-call checker](../../tests/runner/check_record_at_linked.py) verified
both the runner manifest hashes and every direct caller's encoded target
in the seven runners from assembly commit
`d1061c64af1961312cca14a72caa77aa8647968f`. The runner manifest SHA-256
is `0b694b8551d5a892924edfca209a9574d71de9d680def7a76e1cfc6af694351b`
and the check log SHA-256 is
`3371fe529e1bf81c5eadb910212adb9912bd579ffcda0d775eef29a7aa26d5a9`.

| Profile | Leaf entry | Direct calls checked | Focused vectors | Standard runner and loop |
| --- | ---: | ---: | --- | --- |
| Linux x86-64 | `0x23efc0` | 6 | Pass | Pass |
| Linux ARM64 | `0x24ed10` | 6 | Pass via QEMU | Pass via QEMU |
| Linux RISC-V | `0x53bb0` | 6 | Pass via QEMU | Pass via QEMU |
| macOS x86-64 | `0x100010650` | 6 | Linux only | Rosetta unavailable |
| macOS ARM64 | `0x10000f9f0` | 6 | Linux only | Pass |
| Windows x86-64 | `0x14001a940` | 6 | Linux only | Runtime unavailable |
| Windows ARM64 | `0x1400188e0` | 6 | Linux only | Runtime unavailable |

The focused Linux vectors include wrap at the capacity boundary, adjacent
unwrapped positions, a reserved append position, and the largest configured
allocation capacity. They check status, offset and adjacent storage.

## Proof boundaries

Each theorem starts from a running ISA state with the linked bytes at the
entry, independently established aligned argument extents, pairwise separation
of the writable output from the inputs and code, and a valid ABI return path.
The proofs cover the exact output write, register and memory preservation,
and the fixed sequence of instruction sites and data addresses. x86-64 also
reads its canonical return address from the caller stack and advances the
stack pointer. The timing claim is restricted to the architectural trace
and instruction count. Hardware timing, speculative execution and cache
effects remain open.

The RISC-V proof uses Sail fetch, decoding and the reached handlers under
stable Linux user-mode ordinary RAM assumptions. Its physical protection
covers code, input and translation structures, including aliases of those
mappings. Compressed instruction fetches can use an aligned four-byte
granule. Full-dispatch correspondence remains open. The x86-64 and ARM64
proofs use the same pinned ISA models as `quic_ring_free`.

Linked checks establish file bytes and local direct targets. Runtime loader
correspondence, composition with the callers, and official CI artifact and
kernel registration remain open. The official checked status is unchanged.
