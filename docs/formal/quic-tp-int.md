# Integer transport parameter verification

The [function requirements](../reference/tls.md#function-quic_tp_int) specify
three aligned read-only u64 inputs and an independently accessible 32-byte
result. The [reference](../../lean/Reference/QuicTPInt.lean) uses pinned
ETHLIB varints for the ID, byte length and value as specified by RFC 9000
sections 16 and 18. The proof establishes that the length field occupies
one byte and the wire prefix occupies 3 to 17 bytes.

## Registered equal statements

The [shared requirements](../../lean/Expected/QuicTPIntBaseline.lean)
instantiate the repository baseline. Each namespace below has the form
`Quic.TPInt.<ISA>.RegisteredTarget`. The Linux claim pairs `LinuxBaseline`
with `linux_baseline_equal`. The other pairs are `MacosBaseline` with
`macos_baseline_equal` and `WindowsBaseline` with `windows_baseline_equal`.

| ISA | OS | Expected | Proof | Instruction bound | Stack bytes |
| --- | --- | --- | --- | ---: | ---: |
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicTPIntARM64Baseline.lean) | [Proofs](../../lean/Proofs/QuicTPIntARM64Baseline.lean) | 768 | 176 |
| X86_64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicTPIntX86_64Baseline.lean) | [Proofs](../../lean/Proofs/QuicTPIntX86_64Baseline.lean) | 320 | 168 |
| RISCV64 | Linux | [Statement](../../lean/Expected/QuicTPIntRISCV64Baseline.lean) | [Proof](../../lean/Proofs/QuicTPIntRISCV64Baseline.lean) | 640 | 192 |

## Execution and ownership

The external caller establishes the argument ranges and alignments, the
two integer bounds below 2^62, the core ABI, clear x86 direction flag and
exclusive stack and result leases. The x86 bound includes the eight-byte
incoming return slot. The loader establishes the linked executable bytes,
permitted slide, calling site, disjoint immutable code and valid continuation.
The platform supplies the pinned ISA features and stable ordinary RAM
permissions for the duration of the call. On RV64 these include user mode,
compressed fetch, no landing-pad enforcement, virtual to physical address
coherence and the explicit Sail fetch and memory grants at instruction sites.
The copy grants require the corresponding source data. The proof derives
writer input slots, writer results and the concatenated stack bytes before
it invokes those grants. Unused stack and result contents are arbitrary.

The [link map](../../lean/Expected/QuicTPIntLinked.lean) covers six calls
from `quic_tp_write`, one call to `quic_vlen` and three to `quic_vput`.
The [binding check](../../tests/verification/check_nested_calls.py) checks
the setup instructions, nested calls and continuations, plus the callee
images and their checked records in the same executable. The parent runs
the native child semantics. Determinism identifies every first return with
the bounded execution. Success writes the little-endian count and exactly
the reported wire prefix. Capacity failure preserves all 32 bytes. Both
paths preserve memory outside the permitted frame and result writes.

Concurrent invocations may share immutable inputs. The caller prevents
conflicting accesses throughout each lease. No OS operation, callback,
resource transfer, pending work or queue publication occurs. The call
needs no progress assumption beyond execution of its own instructions.

## Disclosure and checks

The caller treats addresses, return site, integer widths and capacity as
public during preparation, scheduling and consumption. Equal public inputs
give equal architectural control and access traces and hence equal cost
under any fixed public trace cost function. The caller may expose status
and the successful wire prefix to authorized readers. It must keep the
stack private and exclude unused result space from transmission. This
model makes no claim about physical side channels or elapsed cycles.

The [Linux vector runner](../../tests/runner/tp-int-linux.sh) compares
2,880 boundary cases per ISA with the independent [RFC generator](../../tests/generator/tp_int.py).
The verifier checks target-specific statements, axiom closure, linked code
and fresh kernel replay on each supported build.
