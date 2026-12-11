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
| Core caller | Passes a readable, initialized, eight-byte-aligned little-endian u64 count of at most 20 and an unaligned or aligned readable source extent of that length. Empty input requires no source reads. The caller grants exclusive writes to a nonwrapping eight-byte-aligned destination of 32 bytes, separate from the source, count, ABI stack and return storage, and code. |
| Core caller and runtime | Keep the input stable and the destination loan exclusive through return, with no interference or asynchronous access to the borrowed regions. The caller controls when the result is published. |
| Core caller and target ABI | x86-64 uses the core RDI, RSI, RDX register order on all three OS profiles, with DF clear and a readable return word at RSP, which is 8 modulo 16. ARM64 uses X0, X1, X2 and X30. RV64GC uses A0, A1, A2 and RA. Link-register targets use the profile's aligned stack pointer. |
| Loader and memory manager | Provide the audited executable body, call and first continuation instruction under the profile's common slide. The destination must also be separate from those caller instruction bytes. RV64GC supplies stable ordinary RAM mappings and fetch grants, includes two extra fetch bytes after the 40-byte body, and keeps the destination physically separate from addresses outside the loan. |
| Caller and deployment | Length, input and output addresses, stack and continuation, and timing-relevant initial machine history are public in the model. The output discloses the length and source bytes to the destination owner. Timing equality concerns charges on public architectural events. Hardware timing correspondence remains a deployment obligation. |

The ISA proofs establish the bounds `10 + n` architectural events on x86-64,
`9 + 5*n` on ARM64, and `9 + 7*n` on RV64GC. x86-64 includes REP byte transfers.
The linked proof binds the audited call images and preserves the continuation
instruction on return. Establishing the entry conditions during each enclosing
caller execution remains the caller's obligation.

## Linked registration and replay

All seven rows use the linked image from combined assembly revision
`b4d795d8d3ae7f69ce9517b4b60cda56e39898e9`. The [Expected module](../../lean/Expected/QuicCidPutLinked.lean)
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
| Frozen linked Expected closure `trusted/cid-put-linked-8554e5c/source.tar` | `1fc4676cb1940baf50335a2a977e6d4d273c0c780b2707dc9cd6f7d18110f47b` |
| Combined runner manifest `trusted/artifacts-b4d795d/runners.json` | `2fe5866cac494b21d8dfdc09642dbb81cc080915d865813af398a330d8340d53` |
| Linked call audit `integration/quic-cid-put-linked-b4d795d.json` | `e726463194c2940a2979f59db7c977186a4db05f180a0944e24bcdc3d8435db6` |
| Candidate archive `quic-cid-put-agent/candidate-8554e5c.tar` | `b641ab82bc14c9a69368705068cb077ee3d66b2558c23c9af3c9c99f087f8ff4` |
| Replay driver `quic-cid-put-agent/replay-8554e5c.sh` | `be9f01a99f00214deb31ca60b381927d162e131be1144e0201888950072eedfa` |
| Replay log `quic-cid-put-agent/replay-8554e5c.log` | `ad63793c1154403dabc635a64ed47a2f68a6a46b027c06379e6b737656b06461` |

Lean 4.29.1 rebuilt the sealed Expected definitions and candidate separately
at trust zero. [CheckScoped](../../tests/runner/lean/CheckScoped.lean) verified
each closed theorem's provider and definitional equality with its frozen type.
Every theorem used only `propext`, `Classical.choice`, and `Quot.sound`.
The replay passed `leanchecker --fresh Proofs.QuicCidPutLinked`. It used the
previously pinned Quic.Copy ETHLIB Bytes API and its Lean 4.29 compatibility
patch for reused helpers. CID encoding uses the frozen ByteOrder module.
The individual statement receipts are in
`quic-cid-put-agent/replay-8554e5c.JCGLmZ/`. These are development replay results.

## Runtime vectors

Linux x86-64, Linux ARM64, Linux RV64GC, and native macOS ARM64 each passed
2,688 focused cases on assembly revision `293bedf69bf7f13e764220f12332cb551942b1ef`.
The cases cover all lengths 0 through 20, eight source alignments, and 16
data patterns. They check status, count, payload and zero fill, record
canaries, and preservation of the source and count. The macOS ARM64 run
also passed 21 read-only guard-page cases, including zero accessible source
bytes. All four full runners passed on the combined revision, whose
linked CID body and RV64GC fetch bytes match the focused build.

| Artifact under `quic-cid-put-agent/focused-293bedf/` | SHA-256 |
| --- | --- |
| `vectors.c` | `b02fb4f1c5b86c373c17161e1261c93bcd332d42bb59202045109ba57070dd85` |
| `linux-x86_64.log` | `54f33f25958abead22c155cc416b0b8bd3175e0aa45f992a4a164bda7116d33a` |
| `linux-arm64.log` | `8371802f7b07fb55294ad9a77d0456c737e77afe3ff2e95ff310209452d134e6` |
| `linux-riscv64.log` | `7a16ce65f63573851f5ccbfb302d791dbb795014937b140ec6f5783af6a288db` |
| `macos-arm64.log` | `71f21f978468b5f54271b9853335af7a8d5c525093988432c8563059e8a65488` |

The remote Lean comparison evaluated the frozen reference for all 2,688
focused vectors and all 21 guard-page byte patterns against the runtime
expectations. Under `quic-cid-put-agent/replay-8554e5c.JCGLmZ/`,
`FocusedVectors.lean` has SHA-256
`f796e8dc41c39e25a20361aac98be4810e81a319cc01ebc4f115266eb4657d75`
and `FocusedVectors.log` has SHA-256
`4f4209126e0cc224b1214daed0584bb0018bea231743408ae8120498e582551a`.
