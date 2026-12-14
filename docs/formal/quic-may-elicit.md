# QUIC admission verification

[`quic_may_elicit`](../reference/packets.md#function-quic_may_elicit)
requires a free sent-packet record, a free frame reference when the frame needs
one, and congestion admission. An existing ack-eliciting packet and a pending
probe bypass only the congestion test. A new packet ordinarily requires space
for a full 1200-byte datagram. The ABI borrows four aligned input buffers and
writes an eight-byte Boolean with success status. The <code>SP_FLAGS</code>
word may be contained within the connection input. The output and callee stack
require exclusive writable storage and must be disjoint from every input and
executable image.

## Registered Section 8 baseline

The proof ID is `equal`. Every theorem has the namespace prefix
`Quic.MayElicit.` and every statement applies `Quic.Baseline.Equal` to
the [admission contract](../../lean/Expected/QuicMayElicitContract.lean).

| Core target | Theorem | Expected statement |
|---|---|---|
| Linux x86-64 | `X86Frame.linux_equal` | [X86Frame.LinuxExpected](../../lean/Expected/QuicMayElicitX86Baseline.lean) |
| Windows x86-64 | `X86Frame.windows_equal` | [X86Frame.WindowsExpected](../../lean/Expected/QuicMayElicitX86Baseline.lean) |
| macOS x86-64 | `X86Frame.macos_equal` | [X86Frame.MacosExpected](../../lean/Expected/QuicMayElicitX86Baseline.lean) |
| Linux ARM64 | `ARM64Frame.linux_equal` | [ARM64Frame.LinuxExpected](../../lean/Expected/QuicMayElicitARM64Baseline.lean) |
| Windows ARM64 | `ARM64Frame.windows_equal` | [ARM64Frame.WindowsExpected](../../lean/Expected/QuicMayElicitARM64Baseline.lean) |
| macOS ARM64 | `ARM64Frame.macos_equal` | [ARM64Frame.MacosExpected](../../lean/Expected/QuicMayElicitARM64Baseline.lean) |
| Linux RV64GC | `RVImage.linux_equal` | [RVImage.LinuxExpected](../../lean/Expected/QuicMayElicitRVBaseline.lean) |

The trusted external caller establishes the core ABI, stack, aligned
extents, live immutable inputs and exclusive frame and output. The platform
supplies ordinary RAM, stable translation without conflicting aliases,
instruction availability and a fixed public timing environment for these
instructions. The scheduler protects the leases against concurrent writes,
including callbacks and DMA. The loader preserves the reviewed entry, direct
transfer and return coordinates under one permitted slide. The gate itself
establishes the nested ring entry. It performs no external operation,
publishes no work and retains no borrowed buffer. The caller protects
scratch values and controls preparation, invocation and use of the disclosed
Boolean. The timing model covers architectural events under fixed public
history. It makes no physical side-channel or cycle-count claim.

The [CI verifier](../../tests/verification/check_may_elicit_baseline.py)
compares each complete gate image and instruction partition with the
reviewed Lean machine, checks the eleven incoming adapters and verifies the
call displacement, continuation, relocations and padding. Both proof replay
and the results reader join the nested call to the checked `quic_ring_free`
entry for the same artifact, OS, ISA and source revision.

## Checked scope

The [reference](../../lean/Reference/QuicMayElicit.lean) compares the
mathematical sum of the bytes in flight and 1200 to the unsigned congestion
window. The [dataflow proof](../../lean/Proofs/QuicMayElicit.lean) proves the
gate expression for every assignment of its words. x86-64 and ARM64 combine
the absence of addition carry with unsigned bounds on the wrapped sum.
RV64GC derives the absence of carry from an unsigned comparison of the
wrapped sum with the first operand and combines it with the window test.
The proof also establishes the equivalence of RV64GC's combined flags test
and the two separate flag comparisons used on ARM64 and x86-64.

The [resource schedule](../../lean/Expected/QuicMayElicitResources.lean)
specifies the fetch and data spans of the gate and its nested call. Its
[bounds proof](../../lean/Proofs/QuicMayElicitResources.lean) checks every
byte against the caller's grants, excludes writes to the incoming return
slot, and shows that the sole access to the output is a full eight-byte
store. The counts are 44 instructions on x86-64, 45 on ARM64 and 50 on
RV64GC. This result concerns the schedule. Connecting each event to the
machine state at that step is a separate obligation.

The [linked composition statement](../../lean/Expected/QuicMayElicitLinked.lean)
starts at an admitted entry to the real fetched `quic_ring_free`. It relates
the nested call's stack and private result slot to the gate's entry stack
pointer, pins the linked call and destination, and applies the established
[ring-free theorem](quic-ring-free.md) to the current runner's binding. Under
the existing leaf entry and loader premises, the proved composition has a
seven-instruction fetched ring execution, normal return to the continuation,
and the exact ring output write. It supplies the entire resulting word to the
gate expression and proves that expression equals the reference decision.
The dataflow theorem takes the non-ring words from its input record.

| ISA | Profiles | Proof module |
|---|---|---|
| ARM64 | Linux, Windows, macOS | [QuicMayElicitARM64](../../lean/Proofs/QuicMayElicitARM64.lean) |
| x86-64 | Linux, Windows, macOS | [QuicMayElicitX86_64](../../lean/Proofs/QuicMayElicitX86_64.lean) |
| RV64GC | Linux | [QuicMayElicitRISCV64](../../lean/Proofs/QuicMayElicitRISCV64.lean) |

The [ARM64 prefix proof](../../lean/Proofs/QuicMayElicitARM64Prefix.lean)
establishes actual execution of the first seven fetched instructions under
the [entry requirements](../../lean/Expected/QuicMayElicitARM64Frame.lean).
These instructions spill the frame record and all five argument pointers,
derive the nested output pointer, preserve the original connection pointer,
and call the ring helper with the checked continuation in the link register.
This proof also establishes preservation of the prefix instruction bytes
across the stack writes, under the static frame and code separation premise.

The [x86-64 prefix proof](../../lean/Proofs/QuicMayElicitX86Prefix.lean)
executes the eight fetched instructions from the shared x86-64 prefix under
its [entry requirements](../../lean/Expected/QuicMayElicitX86Frame.lean).
It preserves the connection pointer, places the nested output pointer in
the second argument register, and checks the complete frame writes,
including the continuation pushed by the direct call.

The [ARM64 epilogue proof](../../lean/Proofs/QuicMayElicitARM64Epilogue.lean)
establishes that the final six fetched instructions combine the ring word
with the accumulated admission word, write the full result, return status
zero, restore SP, FP and LR, and transfer control to the saved return
address. It proves preservation of the saved frame and executable image
under the [output separation requirements](../../lean/Expected/QuicMayElicitARM64Exit.lean).

The [x86-64 epilogue proof](../../lean/Proofs/QuicMayElicitX86Epilogue.lean)
checks the last five fetched instructions under its
[entry requirements](../../lean/Expected/QuicMayElicitX86Exit.lean). It
establishes the full output store, zero status, stack restoration, and
return to the saved continuation while preserving the return slot and code.

The [RV64GC call and composition proofs](../../lean/Proofs/QuicMayElicitRVCall.lean)
start at the aligned JAL at `0x5b980`. The [expected statements](../../lean/Expected/QuicMayElicitRVCall.lean)
require the user-mode RV64GC configuration, an executable ordinary RAM grant
and the four linked bytes. The first theorem proves fetch, decode and retirement,
including the jump to `0x56b20`, link register `0x5b984` and unchanged memory.
The second applies the checked Linux ring theorem to the exact state produced
by JAL. Given the ring entry grants, it proves seven more retirements, return
to the continuation, zero status and the eight bytes of the reference result.

The [ARM64 middle and suffix proofs](../../lean/Proofs/QuicMayElicitARM64Middle.lean)
use the [ring return state](../../lean/Expected/QuicMayElicitARM64Middle.lean).
They fetch and retire all 25 instructions at offsets 28 through 124, recover the
five saved arguments and evaluate the admission tests from memory. Given the
ring result in the private slot, the suffix proof composes those steps with
the six-instruction epilogue. It establishes the exact store of the reference
decision, zero status and restoration of SP, FP, LR and the return PC.
Both statements passed fresh kernel replay and the three-axiom audit.

The [ARM64 execution proof](../../lean/Proofs/QuicMayElicitARM64Execution.lean)
derives the callee's entry grants and input values from the
[gate entry state](../../lean/Expected/QuicMayElicitARM64Execution.lean).
It composes seven prefix steps, the seven steps of the corresponding OS's
checked ring theorem, and 31 suffix steps. All three OS statements passed
the axiom audit and fresh kernel replay.

The [x86-64 middle and suffix proofs](../../lean/Proofs/QuicMayElicitX86Middle.lean)
fetch the 24 instructions starting at offset 38 and then the five epilogue
instructions. The [statements](../../lean/Expected/QuicMayElicitX86Middle.lean)
cover the recovered arguments, byte writes to partially preserved registers,
carry and comparison conditions, reference decision, store and return.
Both passed fresh kernel replay and the three-axiom audit.

The [x86-64 execution proof](../../lean/Proofs/QuicMayElicitX86Execution.lean)
starts with the [gate entry grants](../../lean/Expected/QuicMayElicitX86Execution.lean).
It proves the callee preconditions after eight steps, applies the corresponding
OS's seven-step ring theorem and recovers the input record from the actual
stack and input buffers. After 29 further steps the full decision is stored,
the status is zero and the machine has returned to the original caller.
All three statements passed the axiom audit and fresh kernel replay.

The [RV64GC fetch proof](../../lean/Proofs/QuicMayElicitRVFetch.lean)
checks the [43 instruction sites](../../lean/Expected/QuicMayElicitRVFetch.lean)
partition the 136-byte gate. It proves fetch and Sail decode at each site,
including the 16-bit stack instructions and the 32-bit call. The three
statements passed fresh kernel replay and the axiom audit. The
[RV64GC prefix theorem](../../lean/Proofs/QuicMayElicitRVPrefix.lean)
derives all six word spills and both ring arguments from the [entry
registers and Linux grants](../../lean/Expected/QuicMayElicitRVPrefix.lean).
The eight compressed instructions and the JAL passed fresh kernel replay and
the axiom audit. The [RV64GC ring composition](../../lean/Proofs/QuicMayElicitRVRing.lean)
constructs the complete callee entry from those results and the [Linux
mapping and extent grants](../../lean/Expected/QuicMayElicitRVRing.lean).
It proves all seven callee steps with the checked Linux theorem and
establishes the exact physical memory, all eight slot bytes, stack pointer
and continuation. It also passed the axiom audit and fresh replay.
The [RV64GC middle proof](../../lean/Proofs/QuicMayElicitRVMiddle.lean)
uses the [post-call mapping](../../lean/Expected/QuicMayElicitRVMiddle.lean).
It checks 29 retirements at offsets 20 through 120, recovers the saved
arguments, and establishes the output pointer and decision word. It passed
the axiom audit and fresh replay. The [suffix proof](../../lean/Proofs/QuicMayElicitRVSuffix.lean)
uses the [output and return grants](../../lean/Expected/QuicMayElicitRVSuffix.lean)
to retire five more steps. It proves the output store, status, restored
stack, saved return address and return PC, and passed fresh replay and the
axiom audit.

The [RV64GC execution theorem](../../lean/Proofs/QuicMayElicitRVExecution.lean)
joins the prefix, direct call, checked callee and suffix for 50 retirements.
The [entry statement](../../lean/Expected/QuicMayElicitRVExecution.lean)
requires stable input mappings, physically disjoint slots and a live view of
the current stack bytes. The proof reconstructs the seven words from the
physical stores, establishes the ring cutpoint and proves the exact memory,
status, link, stack pointer and return PC. It passed fresh replay and the
axiom audit.

The execution theorems also establish preservation of the core ABI
registers. On x86-64 this includes the direction flag, segment bases and
modeled vector state. ARM64 preserves x18 through x28 and ambient state
including all vector registers, and restores the frame and link registers.
The RV64GC proof preserves every register outside the listed scratch set,
with the stack and link registers checked separately. All seven strengthened
statements passed fresh kernel replay and the axiom audit.

The [x86-64 observation theorem](../../lean/Proofs/QuicMayElicitX86Execution.lean)
matches all 44 retirements to the resource schedule. At each gate step the
[observer](../../lean/Expected/QuicMayElicitX86Trace.lean) refetches the
instruction and evaluates its memory operands on the actual pre-step CPU.
The nested segment uses the checked ring trace. All three x86-64
[statements](../../lean/Expected/QuicMayElicitX86Observed.lean) passed the
axiom audit and fresh replay.

The [common contract](../../lean/Expected/QuicMayElicitContract.lean)
quantifies over every admitted execution, checks the callee entry, and
relates observed timing and memory permissions to the actual trace.
The [x86-64 baseline](../../lean/Expected/QuicMayElicitX86Baseline.lean)
and its [proof](../../lean/Proofs/QuicMayElicitX86Baseline.lean) passed
the three target statement checks, axiom audit and fresh replay in the
development environment.

The [ARM64 observer](../../lean/Expected/QuicMayElicitARM64Trace.lean)
records the instruction fetched by each step. Paired operations record
both addresses, including the pre-index frame allocation and post-index
restore. The [baseline](../../lean/Expected/QuicMayElicitARM64Baseline.lean)
and [proof](../../lean/Proofs/QuicMayElicitARM64Baseline.lean) passed
the three development statement checks, axiom audit and fresh replay.

The [RV64GC observer](../../lean/Expected/QuicMayElicitRVTrace.lean)
uses the fetched prefix and suffix states, including x31 for the two
connection loads, and separates the two halfword reads at unaligned
32-bit instructions. The [baseline](../../lean/Expected/QuicMayElicitRVBaseline.lean)
and [proof](../../lean/Proofs/QuicMayElicitRVBaseline.lean) passed the
development statement check, axiom audit and fresh kernel replay.

The linked checks cover the assembly bytes and direct transfers.
They rely on the loader supplying the checked image with its permitted
common slide. Runtime evidence covers the listed development runners.
CI publishes proof cells only for the current checked build.

## Current development binding

The [fragment checker](../../tests/verification/check_may_elicit_fragments.py)
binds the refreshed fragments to the seven runners from
`e854886a71aec46ffaa57647002ddd622e8b82cf`. It compares the coordinates extracted
from Lean with the linked symbols and the complete caller and ring image hashes.
It also checks the ARM64 words, complete x86-64 and RV64GC gates, RV64 JAL and all
eleven incoming calls per target. The [ISA model audit](../models/isa.md#rv64-source-audit-on-14-december-2026)
applies to the Linux RV64 run. The caller checks are development evidence only.

| ISA | Gate to ring entry displacement | Offset of call in gate | Ring return offset in gate |
|---|---:|---:|---:|
| x86-64 | `-0x5dc0` | 33 | 38 |
| ARM64 | `-0x5c70` | 24 | 28 |
| RV64GC | `-0x4e50` | 16 | 20 |

## Earlier linked development runners

Assembly revision `f3862f3819d8560c271b80f29018b490581d7037` is bound to
seven development runners. The sealed manifest SHA-256 is
`77dccf153c15f9fc0d15538bf32c3edbc73a387dc8edf5c30c6396f7bac2d16a`.
The [linked checker](../../tests/verification/check_may_elicit_linked.py)
checks each image, the ring callee body, the RV64GC final fetch padding,
the nested direct call and continuation, and all eleven incoming direct
calls with their buffer preparation and Boolean reload. Checked regions
are file-backed and free of overlapping relocation writes. The linked
report SHA-256 is
`53d9442cc598613edeff17aa1320b9491318c969605f29d386367bdf8f3c51ac`.

| Profile | Gate entry | Ring entry | Nested call | Continuation |
|---|---|---|---|---|
| Linux x86-64 | `0x2435f0` | `0x23f0f0` | `0x243611` | `0x243616` |
| Linux ARM64 | `0x253340` | `0x24ee10` | `0x253358` | `0x25335c` |
| Linux RV64GC | `0x577d0` | `0x53c90` | `0x577e0` | `0x577e4` |
| Windows x86-64 | `0x14001efb0` | `0x14001aab0` | `0x14001efd1` | `0x14001efd6` |
| Windows ARM64 | `0x14001cf50` | `0x140018a20` | `0x14001cf68` | `0x14001cf6c` |
| macOS x86-64 | `0x100014cc0` | `0x1000107c0` | `0x100014ce1` | `0x100014ce6` |
| macOS ARM64 | `0x100014060` | `0x10000fb30` | `0x100014078` | `0x10001407c` |

The gate's sole conditional disclosure is its output Boolean. Assembly
review and static binding show straight-line control through the gate and
the ring helper, with ordinary loads and stores at fixed offsets from the
declared addresses and stack. Machine scratch registers, flags and
released stack words can contain private data. Callers own the timing of
invocation and use of the result. Modeled duration requires the
[platform timing assumptions](../../lean/Expected/QuicPut24Contract.lean)
and full traced gate execution.

## Boundary vectors and replays

The [standalone gate vectors](../../tests/runner/may_elicit_linux.c)
passed all 16 cases on Linux x86-64, ARM64 and RV64GC. Linux x86-64 ran
natively. ARM64 and RV64GC ran under QEMU. These cases exercise a zero
capacity and full ring, mandatory and optional references, both congestion
bypasses, high-bit unsigned comparisons, and addition at and above the
maximum word. They check status, output canaries and unchanged input
buffers. The four integrated vector bundles, twelve scenarios, ABI checks
and stack checks passed on each Linux target and on native macOS ARM64.

The independent Expected source archives come from `4656eac` for the
dataflow and `fe41de4` for the linked statement. Their SHA-256 values are
`81e685c9ce02f525a00e62d9f414de292a6a45ddda769c5f0e9311188c4abcb2`
and `b2c66017c03545a161aef6e7fa520f050428b67549e84ce48b2fcc719d9f33e2`.
The [driver](../../tests/verification/replay_may_elicit.sh) uses the
candidate-free linked source archive and the independently sealed ring-free
Expected archives. Lean 4.29.1 produced identical Expected hashes on each
of the three ISA roots. All seven composition theorems and the arithmetic
theorems replayed with `leanchecker --fresh`. Their axiom audits reported
`propext`, `Classical.choice` and `Quot.sound`.

| Expected module | SHA-256 |
|---|---|
| `QuicMayElicit.olean` | `0491204b8bed2056396f15013f58ef1330ae9594a73e19322a102115a5b03bea` |
| `QuicMayElicitLinked.olean` | `e880ecc306cd3491ba1cb9d82fa42a2e6576ea10f37d4d74132c0fa16b24aabe` |

The ARM64 prefix separately passed fresh replay from the independently
sealed source at `c935379`. Its source archive SHA-256 is
`e451cf28b540d2d1016d43875f1631e9066ecd934522bcaef7a453c1de5f68be`, and
`QuicMayElicitARM64Frame.olean` has SHA-256
`df8126e2145ef7b07c0ec31749193fb01583abbcba1a42f1790588892fd76798`.

The x86-64 prefix separately passed fresh replay from the independently
sealed source at `7284f0b`. Its source archive SHA-256 is
`b75442a39f42f08c24732a722c5f8507d00154bd1cf31035837035fc85852c24`, and
`QuicMayElicitX86Frame.olean` has SHA-256
`63ee02c2ba1798e7540173f01f463bef892b4b74d646cf63c388b3a175f8a480`.

The ARM64 epilogue passed fresh replay from the independently sealed
source at `2a41358`. Its source archive SHA-256 is
`20ae99644dc86ca6f7c44d2b13f63e5af451b2388108f72eca3495da7112f976`, and
`QuicMayElicitARM64Exit.olean` has SHA-256
`76e9c979b249bf5b90b4587093c9f77bbd3eab3d3caed004e7024416a3c06453`.

The x86-64 epilogue passed fresh replay from the independently sealed
source at `5819a7d`. Its source archive SHA-256 is
`dc775b6f37fa96097bb7e497f8c7fc39e192891262ec7ab6ee8e3ee4f34fe99d`, and
`QuicMayElicitX86Exit.olean` has SHA-256
`2cf33794095458f8948c12f7088a27e3871cb87477a600e255a78fb92daf209b`.
