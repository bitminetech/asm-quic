# `quic_vget` verification scope

The [registered development baseline](../formal/quic-vget.md) binds the
scoped proofs below to seven exact linked builds.

The leaf takes aligned wire, count and output pointers. A separately supplied
u64 count bounds every wire access. Empty input and incomplete widths return
status 2 without writing the output. Success writes the consumed width and
the decoded value as separate u64 fields. The reference uses the pinned
EthLib `Varint.decodeList` and preserves the unread suffix. Its checked
arithmetic bridge covers non-minimal encodings and all four wire widths.
The reference source and ETHLIB lock seal SHA-256 is
`63a1e7e32607c4d6bf7a814a97ddc5c6359d55ca294a9e9ec9fbeeed7d14059c`.

## Confidentiality

The leaf trace treats the argument addresses, return continuation, supplied
count and width selector as public at its scoped entry. The other bits of
the first byte and the tail bytes are payload. The trace covers retired
instruction addresses and modeled read and write addresses and sizes.
Observable status and consumed width depend on the public fields. Callers
control disclosure of the decoded value and any staging bytes left in stack
storage or caller-clobbered registers. The leaf performs no I/O or publication.

The wire adapters copy at most eight accessible bytes, independently of the
selector. The subsequent decoder branches and parser cursor advance depend
on that selector. Confidentiality of the enclosing parsers requires a separate
caller argument. In particular, the aggregate ciphertext length gives no
public classification to the width of a particular encrypted frame or TLS
field. The timing profile assumes baseline scalar instruction latency is independent
of the payload values. Timing evidence is limited to architectural traces.
Speculation, caches, related hardware state and physical side channels
require separate evidence.

## Kernel replay

| ISA | Theorem | Independently sealed statement | Maximum retired instructions |
| --- | --- | --- | ---: |
| x86-64 | `Quic.Vget.X86_64.equal` | [Expected](../../lean/Requirements/QuicVgetX86_64.lean) | 67 |
| ARM64 | `Quic.Vget.ARM64.equal` | [Expected](../../lean/Requirements/QuicVgetARM64.lean) | 58 |
| RISC-V | `Quic.Vget.RISCV64.equal` | [Expected](../../lean/Requirements/QuicVgetRISCV64.lean) | 62 |

Each theorem replayed with Lean 4.29.1 and `--trust=0` against the independently
sealed expected OLeans. The proof was applied to the sealed requirement type
in a fresh Lean process. Each axiom audit reported only `propext`,
`Classical.choice` and `Quot.sound`. The candidate-free source archive for
`8172b8e` has SHA-256
`3a5c540075e116237f6e55c52549767b5a89038c60f6fec6fe9b2653b1144ba1`.
The independently sealed OLean archive has SHA-256
`36533c7e59be3176b6411fbb7a67ff539f8c03cc0cbb0f373fb2e54d480552ec`.
The RISC-V bound accounts for nine entry and setup steps, seven steps for
each of seven tail bytes, and four final steps.

The proofs establish the fetched instruction path, the returned status, the
exact final memory and register frame, and the public control and data-access
trace. The pinned x86lean scalar semantics use a scoped byte decoder with a
checked instruction table, cross-checked against LLVM disassembly. ARM64
uses the pinned decoder and execution model at ARM import
`b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`. RISC-V uses Sail fetch and
retirement, all 21 checked decode sites, and scoped execution of the scalar
handlers selected by the generated compressed expansions.

The RISC-V scoped dispatcher was compared with the pinned
`LeanRV64D/InstsEnd.lean` from
`sail-riscv-lean@51c635c460125ac87955d061fcd902ce03b8011f`, SHA-256
`7439452a71529a2eccbcec9d0496d01e9fee309785d7893201a0421bc38186f6`.
The upstream dispatcher selects the same scalar handlers and compressed
expansion functions for these sites. This comparison is an external audit
boundary.

## Artifact and development runtime checks

The seven development runners use assembly from `be69fb3`. The externally
frozen runner manifest SHA-256 is
`212a2e6e67124e69ae2a9adabf9c2de06b549821c062e795382faf08f22876f3`.
Fresh Lean exports of the three sealed models matched these exact images.
The linked-leaf checker validated the images, executable mappings and loader
relocations for all seven profiles. [Linked checker](../../tests/verification/check_linked_leaf.py)

| ISA | Leaf bytes | Frozen image SHA-256 |
| --- | ---: | --- |
| x86-64 | 77 | `73c5113b5e13d5832e91bcd25c5b7c4aa352d0e231b42d17e539c7d8fc5faebb` |
| ARM64 | 88 | `74bf87cd4180ba65869f42538451661eea83a93fa5e02ad3b3220d9ab439fce8` |
| RISC-V | 60 | `23e639e512b337141731c7eefcee836e4241b7add679a4339d82a7feedee647d` |

The development check decoded all 21 direct links to the exact verified
symbol address in each build. The counts were `quic_on_datagram` (2), `quic_frames` (6), `quic_v2` (2),
`quic_v3` (1), `quic_frame_ack` (1), `quic_frame_close` (3),
`quic_frame_stream` (3) and `quic_tp_read` (3). Relative
call encodings were checked from the LLVM 23.1.5 disassembly against the
mapped entry. ELF, PE and Mach-O parsing, binary extraction, disassembly and
Mach-O dyld metadata interpretation are part of the external trust inventory.
Static linking evidence covers these targets under the stated load mapping.
The dynamic loader and environment must install the checked bytes and preserve
their executable mapping and call targets. The leaf has no instruction-set
dispatch or indirect callees.

The Linux x86-64 runner passed natively. Linux ARM64 and RISC-V passed
under QEMU. Native macOS ARM64 also passed. Each ran the full standard
runner and a focused set covering handshake, loss, key update, garbage,
errors and limits. The macOS x86-64 runner required Rosetta on the available
Apple Silicon host. Both Windows runtimes were unavailable.

A development ABI harness called the frozen leaf images directly on the
four available runtime profiles. Each passed 36,865 checks covering all
widths, every truncated extent through eight bytes, non-minimal encodings,
zero and maximum values, trailing bytes and output sentinels. An empty
extent used an inaccessible input page.

## Entry and environmental obligations

Entry assumptions include aligned nonwrapping regions, a valid core ABI
stack and return state, readable wire and count extents, writable isolated
output, and reliable executable code mapping. The x86-64 model uses total
memory and relies on the loader and caller for physical access permissions.
ARM64 checks modeled memory permissions. RISC-V additionally requires
stable ordinary RAM, physical separation, and fetch grants including the
trailing halfword that may be fetched with the final compressed return.
Callers, the loader and the host establish these inputs and protect borrowed
regions from conflicting concurrent access throughout the call.

The call borrows the three provided regions, performs only ordinary memory
operations, and completes synchronously. Official isolated checker execution,
production dependency provenance and whole-program caller obligations
remain open.
