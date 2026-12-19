# Connection ID store development evidence

[`quic_cid_put`](../reference/packets.md#function-quic_cid_put) reads a validated
length through a pointer and writes the complete 32-byte connection ID record.
The [Lean reference](../../lean/Reference/QuicCidPut.lean) models the 20-byte bound
from ETHLIB's QUIC packet reader and `Header.Valid` and uses
`EthLib.Base.ByteOrder.toLE` from ETHLIB
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The record layout is the local
asm-quic layout. [Reference bridge](../../lean/Proofs/QuicCidPutReference.lean) ·
[Common contract](../../lean/Expected/QuicCidPutContract.lean)

## Entry and disclosure

| Owner | Requirement |
| --- | --- |
| Core caller | Passes a readable, initialized, eight-byte-aligned little-endian u64 count of at most 20 and an eight-byte-aligned source with an independently established readable, initialized extent of at least that length. Empty input requires no source reads. The caller grants exclusive writes to a nonwrapping eight-byte-aligned destination of 32 bytes, separate from the source, count, ABI stack and return storage, and code. |
| Core caller and runtime | Keep the input stable and the destination loan exclusive through return, with no interference or asynchronous access to the borrowed regions. The caller controls when the result is published. |
| Core caller and target ABI | x86-64 uses the core RDI, RSI, RDX register order on all three OS profiles, with DF clear and a readable return word at RSP, which is 8 modulo 16. ARM64 uses X0, X1, X2 and X30. RV64GC uses A0, A1, A2 and RA. Link-register targets use the profile's aligned stack pointer. |
| Loader and memory manager | Provide the audited executable body, call and first continuation instruction under the profile's common slide. The destination must also be separate from those caller instruction bytes. RV64GC supplies stable ordinary RAM mappings and fetch grants, includes two extra fetch bytes after the 40-byte body, and keeps the destination physically separate from addresses outside the loan. |
| Caller and deployment | Length, input and output addresses, stack and continuation, and timing-relevant initial machine history are public in the model. The output discloses the length and source bytes to the destination owner. Timing equality concerns charges on public architectural events. Hardware timing correspondence remains a deployment obligation. |

The ISA proofs establish the bounds `10 + n` architectural events on x86-64,
`9 + 5*n` on ARM64, and `9 + 7*n` on RV64GC. x86-64 includes REP byte transfers.
The linked proof binds the audited call images and preserves the continuation
instruction on return. Its entry predicate requires the caller to establish the
buffer alignment, extents, and access permissions.

The datagram, accept, Retry, and NEW_CONNECTION_ID paths stage CID bytes from a
wire cursor at any alignment into an aligned caller stack slot. The copy reads
exactly the length already validated by the enclosing parser. A zero length
skips the wire read. The loop count and addresses depend only on the public
length and addresses. Each caller preserves the count and output argument
pointers across staging and clears the 24-byte slot after return. The remaining
eight bytes in the 32-byte frame addition preserve the caller's stack alignment.

## Registered linked images

The [call roster](../../lean/Expected/QuicCidPutRoster.lean) binds the entry,
seven call sites, continuation instructions and fetch suffix for each target.
The registered `equal` statements use the linked requirements for
[x86-64](../../lean/Expected/QuicCidPutX86_64Linked.lean),
[ARM64](../../lean/Expected/QuicCidPutARM64Linked.lean) and
[RV64](../../lean/Expected/QuicCidPutRISCV64Linked.lean).
Each proof preserves the first instruction at the caller's return address.
The verifier compares the roster against the linked images and checks the
entire instruction sequence and all direct incoming branches.

## Historical development replay

All seven rows use the linked image from assembly revision
`6daaf54c17b85e38bd4da67dc7ed0808ce12dfdf`. The [Expected module](../../lean/Expected/QuicCidPutLinked.lean)
records the terminal body, eight incoming calls and their continuations per
target. The [candidate module](../../lean/Proofs/QuicCidPutLinked.lean) proves
the call displacement roster, matches the ISA images, and instantiates each
`equal` theorem. Names below are in the `Quic.CidPut.Linked` namespace.

| Target | Expected | Candidate | Statement and axiom receipt SHA-256 |
| --- | --- | --- | --- |
| Linux x86-64 ELF core | `LinuxX86Expected` | `linux_x86_equal` | `ef754a214c6cea242a8e46e6bd05506454ef68b75c1ae8050a087deef1a18dca` |
| Windows x86-64 PE core | `WindowsX86Expected` | `windows_x86_equal` | `560b7fb25cb16d17ce510615cef8a57c5f2ae96ccdfef520190310c6fb43df32` |
| macOS x86-64 Mach-O core | `MacosX86Expected` | `macos_x86_equal` | `224827d27949d4657277cb562cfcaf80014cb943a080661cf38d8c5d9d32ba44` |
| Linux ARM64 ELF core | `LinuxArmExpected` | `linux_arm_equal` | `3ad60a92f251c407f7afe2a72711b2c492a606a4bbaef7c82e4e2de2d4600215` |
| Windows ARM64 PE core | `WindowsArmExpected` | `windows_arm_equal` | `0d31b1b313602bac5919617c304d34b5796528710cb6fffe8d8bd0bf33e24b44` |
| macOS ARM64 Mach-O core | `MacosArmExpected` | `macos_arm_equal` | `5f21e8c5d8b6727ac0b4087fb6e7dae5bd26cedf2e45ab0ac556674c3a6c232f` |
| Linux RV64GC ELF core | `LinuxRVExpected` | `linux_rv_equal` | `ae6bd9b7abd2fd44688913fc9a12021f168d8c9c1ba848324c91953b614523a4` |

Artifacts below are relative to the remote replay workspace
`~/asm-quic-fv-01a25fb2` on the development verifier.

| Artifact | SHA-256 |
| --- | --- |
| Frozen reference `trusted/cid-put-reference-3fc060b/source.tar` | `6b1cf92e3a8899af1c8d4de66473fb18e4ae6c9a56debe34962ab10521853425` |
| Frozen linked Expected closure `trusted/cid-put-aligned-418e77d/source.tar` | `dcdc66650afe66c134d15da6b6c6f7c2dea180cf2ba56df075466fc3155f671f` |
| Runner manifest `trusted/artifacts-6daaf54/runners.json` | `8eb4b73f71e22530e98cb5ad2c0d5cb9dbafaee82fffa0334cbaed9f02e009aa` |
| Linked call audit `integration/quic-cid-put-linked-6daaf54.json` | `1bd200ec44ca2b4da6ed32c6afd1d5c88511e2672d726bd4064be2bb84c1c12b` |
| Caller staging audit `integration/quic-cid-put-staging-linked-6daaf54.json` | `1655ef2c0f0f11bf8ff67fe3ff30742759df6edfded9e379d1436126b7fd6465` |
| Candidate archive `quic-cid-put-aligned-agent/candidate-418e77d.tar` | `41aff3f072775eb296e479e15a8e065e7c771b4c37cb4c19fc604eed76a5762e` |
| [Replay driver](../../tests/verification/replay_cid_put_aligned.sh) `quic-cid-put-aligned-agent/replay-418e77d.sh` | `e683f39c691bdb4d9ff5c4258e9c5149753e3a66a52295c1875f4af87451763d` |
| Replay log `quic-cid-put-aligned-agent/replay-418e77d.log` | `dda7c2dba961313c89a13cf39aae31f1e5a6cfc72b8f02b91c7ccb4d7f75fc0c` |
| Mapped-byte check log `quic-cid-put-aligned-agent/linked-check.log` | `be4b6890bc536d2a2ac5f63e5e3286e2e3d65f2fe4e14e4ebd86806f8a2b10f5` |

Lean 4.29.1 rebuilt the sealed Expected definitions and the candidate separately
at trust zero. [CheckScoped](../../tests/runner/lean/CheckScoped.lean) verified
each closed theorem's provider and definitional equality with its frozen type.
Every theorem used only `propext`, `Classical.choice`, and `Quot.sound`.
The replay passed `leanchecker --fresh Proofs.QuicCidPutLinked`. Reused Quic.Copy
dependencies use the sealed Lean 4.29-compatible ETHLIB Bytes interface. CID
encoding uses the pinned ETHLIB ByteOrder module. The statement receipts are in
`quic-cid-put-aligned-agent/replay-418e77d.dRNEId/`.

The [linked checker](../../tests/verification/check_cid_put_aligned_linked.py)
matches the sealed receipts against the independent caller audit. It confirms
the helper body, RV64GC terminal fetch bytes, 32 predecessor instructions for
each incoming call, call instruction, and first continuation instruction in
read-execute mappings with no overlapping relocations or writable mappings on
the covered text pages.
These are development checks for the named artifacts. The loader must preserve
the audited bytes and target bindings at runtime.

## Runtime vectors

The seven exact linked helper images each passed 2,688 cases in the Linux ELF
image runners. The [fixture](../../tests/runner/cid_put_image_vectors.c) exercises
lengths 0 through 20, eight aligned source positions, and 16 data patterns. It
checks status, count, bytes, zero padding, record canaries, and input
preservation. The same fixture passed on Linux x86-64, Linux ARM64, Linux
RV64GC, and native macOS ARM64. The native macOS ARM64 run also passed 21
read-only guard-page cases, including a zero-length source in the inaccessible
page. All four full runtime suites passed on the recorded assembly revision.

The [Lean vector runner](../../tests/runner/lean/QuicCidPutVectors.lean) compares
the frozen reference with the fixture's expected record for each of the 2,688
aligned cases and 21 guard-page patterns.

| Artifact | SHA-256 |
| --- | --- |
| C fixture | `d582bf66aad93e69e8fef0026db3c41a6772ef6ba437e860c4a1b678d0a72d97` |
| Exact image vectors log `integration/focused-images-6daaf54/quic_cid_put.log` | `14cfa4042fb62c609023495f24fc391ac9cdfd110341a158f24a0830f81ea534` |
| Frozen reference vector log `quic-cid-put-aligned-agent/replay-418e77d.dRNEId/FocusedVectors.log` | `30880f1bfbd111fdb7f1831e274508bf35a9d9b92dad9fb790acd2a88e15e9d8` |
