# quic_set_loss_timer verification

The [requirements](../reference/recovery.md#function-quic_set_loss_timer)
specify the connection and clock buffers. The
[Lean reference](../../lean/Reference/QuicSetLossTimerRFC9002.lean) implements
[RFC 9002 Appendix A.8](https://www.rfc-editor.org/rfc/rfc9002#appendix-A.8)
with the local 1200-byte admission rule. The pinned ETHLIB transport scope
does not define loss recovery. [The layout](../../lean/Requirements/QuicSetLossTimerRFC9002.lean)
projects the three spaces, clock, peer validation state and byte counters
from little-endian words. Arithmetic uses uncapped backoff and saturates
armed timestamps below the reserved unset value.

## Registered equal statements

The [shared statement](../../lean/Expected/QuicSetLossTimerRFCBaseline.lean)
specializes the repository baseline for each target. The ISA modules declare
`LinuxBaseline`, and on ARM64 and x86-64 also `MacosBaseline` and
`WindowsBaseline`. The corresponding theorems have names of the form
`Quic.SetLossTimer.RFC9002.ARM64.linux_baseline_equal`.

| Target | Expected | Proof | Maximum retired instructions | Stack bytes below entry |
| --- | --- | --- | ---: | ---: |
| ARM64 Linux, macOS, Windows | [Statement](../../lean/Expected/QuicSetLossTimerRFCARM64Baseline.lean) | [Proof](../../lean/Proofs/QuicSetLossTimerRFCARM64Baseline.lean) | 365 | 80 |
| x86-64 Linux, macOS, Windows | [Statement](../../lean/Expected/QuicSetLossTimerRFCX86_64Baseline.lean) | [Proof](../../lean/Proofs/QuicSetLossTimerRFCX86_64Baseline.lean) | 370 | 64 |
| RV64GC Linux | [Statement](../../lean/Expected/QuicSetLossTimerRFCRISCV64Baseline.lean) | [Proof](../../lean/Proofs/QuicSetLossTimerRFCRISCV64Baseline.lean) | 390 | 64 |

The bounds include nested calls. On x86-64 the caller also supplies the
eight-byte return slot at entry RSP. The deepest nested call uses the word
at RSP minus 64. The [first-return rule](../../lean/Expected/QuicSetLossTimerRFCPath.lean)
takes a native transition function and a continuation test. Each target
constructs a fetched path to that continuation and excludes an earlier
visit. All three timer bodies fit in 464 bytes. The RV64 return after
loss processing is at offset 472, within the 512-byte decoder dispatch
range. The proof bounds every fetched timer PC below offset 464 and
checks the nested callees separately.

Determinism gives the same final state for every such execution,
without a supplied trace length or result. The frame covers every byte
outside private stack and timer storage. The final status is zero, so
there is no nonzero path after the commit.

## Trust and ownership

The trusted external caller supplies aligned accessible extents, stable
input fields, a private ABI stack, exclusive ownership of the timer word
and a valid incoming return link. The isolated claim does not certify the
surrounding callers. The runtime loader supplies the checked executable
mappings, the platform feature state and a common nonwrapping page slide,
zero on fixed ELF images. It keeps code immutable. Linux RV64GC assumes
ordinary user RAM translation, stable PMA and permissions, no page-table
side effects and coherent virtual projections at the reached accesses.
The proof connects the scratch reads to bytes of the stores made by the
caller and by the two leaves. The ISA models assume uninterrupted execution
with no concurrent mutation of the borrowed regions. All stores have
exclusive leases. No callback, OS operation, queue, cancellation, ownership
transfer or pending access occurs. Independent calls must use disjoint
writable regions. The platform and caller keep all leases valid until return.

Only the public recovery fields, timestamp, addresses and invocation
geometry may influence the schedule. The caller keeps these data and
invocation timing independent of secrets. The proofs compare control flow,
accesses and costs under any fixed per-event charge and instruction cost.
They make no cycle or wall-clock guarantee. Initial stack scratch, the old
timer and other unrelated bytes are unrestricted.

## Linked builds and vectors

The [artifact declarations](../../lean/Expected/QuicSetLossTimerRFCArtifact.lean)
and [call proof](../../lean/Proofs/QuicSetLossTimerRFCArtifact.lean) cover all
eight incoming calls and four nested calls under relocation. The
[checker](../../tests/verification/check_nested_calls.py) extracts the
execution images and instruction boundaries, checks the two argument setup
instructions at each incoming site, compares all branches and continuations,
and joins both calls to each of `quic_space` and `quic_pto_period` with
that callee's checked evidence for the same runner. RV64GC includes the
two trailing fetch bytes. The trust boundary includes the pinned LLVM
disassembler, executable mapping and relocation readers, ISA models,
Lean kernel and the pinned review closure. CI checks the target statements,
audits the axiom closure and replays dependencies in a fresh kernel.

The [Linux vectors](../../tests/runner/set_loss_timer_linux.c) exercise
32,768 cases per ISA against the assembled object, including the exact
amplification threshold, large counters, Handshake ACKs, application
eligibility, uncapped shifts, saturation and preservation of other storage.
