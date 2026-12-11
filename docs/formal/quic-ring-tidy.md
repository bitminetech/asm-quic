# QUIC sent-ring tidy development evidence

The [recovery requirements](../reference/recovery.md#function-quic_ring_tidy)
specify a leaf that returns zero after dropping the oldest contiguous prefix
of retired sent records. It accepts a 24-byte metadata slice and a separate
ring pointer. The leaf reads one info word per inspected slot and writes the
final head and count. Ring addressing uses the current physical head and
wraps that head at capacity. The leaf performs no nested calls.

The [pure Lean reference](../../lean/Reference/QuicRingTidy.lean) computes the
length of the prefix in logical ring order and derives the final head by
modular arithmetic. The storage layout and retirement policy are local QUIC
requirements. [RFC 9002 Appendix A.1](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.1)
specifies sent-packet tracking.

| Obligation | Expected statements | Replay scope |
|---|---|---|
| The logical scan agrees with prefix retirement, remains within the ring and reads at most the entry count | [ScanExpected](../../lean/Expected/QuicRingTidyContract.lean) | Target-independent |
| Exact little-endian byte updates and record/state preservation in the pure memory contract | [ByteEffectsExpected](../../lean/Expected/QuicRingTidyContract.lean) | Pinned ETHLIB ByteOrder, target-independent |
| Encoded direct branch targets and displacement preservation by the admitted load map | [TargetsExpected and LoadedTargetExpected](../../lean/Expected/QuicRingTidyLinked.lean) | All seven linked profiles |
| Actual instruction fetch, state transitions, termination, word effects, caller stack and register preservation, continuation and ordered data accesses | [LinkedExecutionExpected](../../lean/Expected/QuicRingTidyARM64.lean) | Linux, macOS and Windows ARM64 |
| Actual x86 interpreter steps from the linked entry to return, word effects, core ABI, ordered data accesses and a bounded scan | [LinkedExecutionExpected](../../lean/Expected/QuicRingTidyX86.lean) | Linux, macOS and Windows x86-64 |
| Two executions with equal public data have equal fetched PC and data-access sequences and equal continuations | [ARM64](../../lean/Expected/QuicRingTidyARM64Trace.lean) [x86-64](../../lean/Expected/QuicRingTidyX86Trace.lean) and [RV64GC](../../lean/Expected/QuicRingTidyRVTrace.lean) | All seven linked profiles |
| Pinned Sail fetch and decode at all 19 instruction boundaries under ordinary-RAM fetch grants | [FetchExpected and DecodeExpected](../../lean/Expected/QuicRingTidyRV.lean) | Linux RV64GC |
| Three fetched metadata loads with register and PC effects | [PrefixExecutionExpected](../../lean/Expected/QuicRingTidyRVPrefix.lean) | Linux RV64GC, entry through offset 6 |
| Fetched head and count stores, zero status and return to x1 | [SuffixExecutionExpected](../../lean/Expected/QuicRingTidyRVSuffix.lean) | Linux RV64GC, offset 34 through return |
| Fetched scan and linked entry-to-return execution, reference head/count, bounded steps and frame | [ScanExecutionExpected and LinkedFullExecutionExpected](../../lean/Expected/QuicRingTidyRVFull.lean) | Linux RV64GC |
| Every architectural data access fits the independently supplied extent, with writes limited to head and count | [ARM64](../../lean/Expected/QuicRingTidyARM64Lease.lean), [x86-64](../../lean/Expected/QuicRingTidyX86Lease.lean) and [RV64GC](../../lean/Expected/QuicRingTidyRVLease.lean) | All seven linked profiles |

The ARM64 proof covers a fetched execution ending at the caller's intact
continuation. The return status is zero. It preserves SP, x6–x30, modeled
vector registers and the syscall trace. Its instruction count is at most
`11 * entry count + 13`. It proves memory equality to the two modeled
little-endian word stores and gives the ordered read and write footprints.
The pure byte proof independently uses ETHLIB's pinned
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` encoding to establish preservation
outside the write footprint.

The x86-64 proof uses the restricted byte decoder for the actual linked
instruction boundaries and the pinned interpreter constructors. It checks
word effects, status zero, preservation of the six core nonvolatile integer
registers and consumption of the caller's eight-byte return slot. The
scoped x86-64 execution bound is `13 * entry count + 15`.

The ARM64 entry premises require loaded executable bytes, aligned SP, readable
metadata and slot info words, writable and code-separated head/count words,
and the linked continuation in x30. The caller and loader establish the
layout, memory leases and binding premises. The function requirements identify
the ring live bits and coordinates as public. The standalone development baseline supplies `equal` at each linked entry
through its actual caller continuation. Official CI status remains open on
all profiles.

## Linked builds and tests

The current assembly revision is `4dbfa1c56fd94b7a206ba08b7ee6a6e4c1c59436`.
The independent development runner manifest has SHA-256
`6bd8ef1bd99463bec28baec6461de668104e90dac98a822077be195940d3f1e0`.
The [linked checker](../../tests/verification/check_ring_tidy_linked.py)
checks the pinned bodies and local branch encodings, the three incoming
direct calls and first continuation instruction for each runner, executable
file-backed ranges and relocation separation. Incoming callers are
`quic_drop_space_records`, `quic_on_ack` and `quic_on_loss_timer`.
The independently extracted RV64GC leaf is 42 bytes. Its proof footprint
reserves the extra fetch halfword `13 00` after the compressed return.

| Profile | Linked entry | Runtime |
|---|---:|---|
| Linux x86-64 | `0x23f330` | Focused and integrated pass |
| Linux ARM64 | `0x24f030` | Focused and integrated pass via QEMU |
| Linux RV64GC | `0x53ea0` | Focused and integrated pass via QEMU |
| macOS x86-64 | `0x100010a40` | Static linked checks |
| macOS ARM64 | `0x10000fd90` | Integrated vectors and shell loop pass |
| Windows x86-64 | `0x14001ad30` | Static linked checks |
| Windows ARM64 | `0x140018c80` | Static linked checks |

The seven [focused test cases](../../tests/runner/ring_tidy_linux.c) cover
empty, first-live, capacity one, wrapped stopping, full retirement and the
maximum supported capacity. They check the two result words, zero status,
adjacent canaries and every record byte.

## Scoped replay

The candidate-free source commit is
`0fc9137f3bf69cb376d5ec2cb497e9215242e7c2`. Its independent expected source
archive has SHA-256
`2c32c7ed8e34b3addbbda5d03c31282269c94af6513beee5356a84f5f4c1fdc9`.
The [replay driver](../../tests/verification/check_ring_tidy_scoped.sh)
uses the pinned ARM64 ISA objects, expected-only archive and ETHLIB source
on Lean 4.29.1. All seven scoped theorem type checks passed and their axiom
audits found only `propext`, `Classical.choice` and `Quot.sound`. Fresh
kernel replay passed for all three proof provider modules. The replay log
has SHA-256 `ac952a06d5ee202e769ebd0c8126f32b98c4fe744e50bfb6acf4ac77a1841d32`.

The x86-64 candidate-free addition is
`42bd5fa541927c8124b97596f6c0b4931e27c162` and its independently sealed
archive has SHA-256
`6ee77a024c70cf154f74bce0824f4acd6a5329b5c2c1172cda2b3d2bff6571f2`.
The [x86 replay driver](../../tests/verification/check_ring_tidy_x86_scoped.sh)
compares the exact three expected linked-execution statements, runs their
axiom audits and fresh kernel replay, and checks the Lean byte image against
the independent linked extraction. The replay log has SHA-256
`d922b7f75ece8b58c45a55e6fdbdb1f7c39c6e24a972a7e823b9f639b2c764e5`.


The strengthened x86-64 bound uses the candidate-free overlay at
`52cfc11e827d3aca4efc68b00cb150c0330936e4`, independently sealed with SHA-256
`9867b2a1bf23fa5189ba912dc55ab6feac3792e42d7230cab2e6393e4a385e6c`.
The loop proof accounts for the first wrap and excludes a second wrap when
the entry count is within capacity. The strengthened replay checked all
three linked profiles and their original statements, with log SHA-256
`b714decf66085026f463fda88b5451999e9e34c0d741f83e4d1b852a62c265cf`.


The RV64GC candidate-free addition is
`19a2ed7020bfffaefe5ed0b1fc1f264c87ee0f7a` and its independently sealed
archive has SHA-256
`7a6dc6572c16b6f5a1dd2a869fec25d5823c6c011a846d7e14aacb1cfaf44a96`.
The [RV64GC replay driver](../../tests/verification/check_ring_tidy_rv_scoped.sh)
checks the sealed site offsets, pinned Sail decoding and ordinary-RAM fetch
theorem types, audits their axioms, and rechecks the proof in a fresh kernel.
The emitted 42-byte Lean image matches the independent linked symbol
extraction. The fetch theorem requires both the appropriate mapped fetch
grant and the compressed extension. The decode theorem additionally requires
Zicfilp disabled. The replay log has SHA-256
`d2be0ef56ab409149f6a680a98f1b7cec2f1f2d00735fc78137f9f3f6c4031bf`.


The RV64GC prefix addition is `f1ed44094b5e18475359a78963ce7405dffcef54`.
Its independently sealed archive has SHA-256
`1645679b7611a92fc1913e697495cd75318839914eb3af604b9f811eadbfa7c4`.
The replay now checks the actual retirement of the first three instructions
from the linked entry. It uses the pinned Sail compressed load expansion
and the ordinary-RAM word read theorem. Under the mapped fetch and load
grants, it loads capacity, head and count into x12, x13 and x14, respectively,
and advances the PC six bytes. The combined replay log has SHA-256
`edb29f23def5de1c9ada6ffe9aa891b54814b03cb54b3bc759d9b087dcabf52f`.

The RV64GC suffix addition is `71656a49e287ce1e0a4255c851252c20810de74a`.
Its independently sealed archive has SHA-256
`1c99359a880ea4683f5c781dcf38d2085e548a62f429017873f2c2e2839d138b`.
Under the code, store and return grants at the suffix entry, the proof
checks the pinned Sail retirement of both little-endian word stores, zero
status and return to x1. The suffix replay log has SHA-256
`1a8b80fa7753464c068a1cba5d4400410122ea6f0278ec111bebfccc3b4123e5`.

The RV64GC scan and linked execution addition is
`7ae39dd2a76cf444fb72dbb6fb54deb1be724c82`. Its independently sealed
archive has SHA-256
`6ab4802e776a5841d9fd159043452458dcf9b5ce7d2dbcc0d3ca94df48d4d3a2`.
The scan proves the actual linked instruction effects for all exit and wrap
paths. The loop preserves memory and its protected register frame and
returns the reference head and count to the suffix. The composed execution
performs the two physical word stores, returns zero to the linked caller's
continuation, preserves registers outside the scratch set and stays within
`13 * entry count + 15` retired steps. The ordinary-RAM grants cover the
loaded code and fixed metadata words, record info reads limited to
in-range slots, and the word stores under the platform mapping. The combined
replay checked all eight scoped theorem statements, axiom audits, byte image
and all five kernels, with log SHA-256
`bd94a3c8725add9375495de411db4d87ff2262570594724cb473913071098f4c`.

The ARM64 and x86-64 trace addition is `7fa67b4121cb52966fd1f14625c1399b032fc172`.
Its independently sealed archive has SHA-256
`838ce63aebbfcb390929732f8f96ebc3c49b824d687b03e8d3906d5f70fa689b`.
The trace proofs compare two complete fetched executions with equal public
pointers, metadata, in-range live flags and continuation. They leave the other
record bits unconstrained. Architectural fetch PCs, data addresses and widths
match. The ARM64 replay log has SHA-256
`a172a5648459788be3b8e31c36876cb249b416b455a2c4d29e683bca9ccc9be5`.
The x86-64 replay log has SHA-256
`2aaa1979595adb92ad7a0ea8e16b10e033bbdb0a45da2781ceb06720b63ce277`.

The portable byte projection addition is
`db4b3f09c250f6123421a4210733526bc77d6814`. Its independently sealed
archive has SHA-256
`50bfd3556afbed47a5b803507f2fc9a2ee5974c0087dd7326fb14a884a9c733d`.
For each interpreter, the proof connects the two actual stores and the
projected input memory to the portable little-endian memory result. The
ARM64 and x86-64 theorems cover all representable byte addresses. The
RV64GC theorem covers all mapped virtual bytes under the explicit
translation and nonaliasing grants. The ARM64, x86-64 and RV64GC replay
logs have SHA-256
`8a69ae41e9b10c9a7fca6a4e099334e1d1638195d8581321a7522fb39180edc2`,
`d1877386d28325a8efbb52a68c4f56e008172eec5e17b3fc0d7b837b5cf9574d`,
and `7d4172c5dcf606f02b72b3d9519e45a330589167779f12003c18784ea8a70bdf`,
respectively.


The RV64GC trace addition is `32923532997d98eeb8c4a2ed1e78425f5192fe8a`.
Its independently sealed archive has SHA-256
`9914514f6683d78e5fc568005694303dc762f65b80ad4b99b3853dd0bccc41df`.
The theorem pairs the architectural fetch address and instruction width
with the virtual data access at each actual Sail retirement. With equal
public pointers, metadata, in-range live flags and continuation, the prefix,
scan and return traces agree across two permitted executions. The replay
checked 12 theorem statements, axiom audits, the independent linked byte
image and eight fresh kernels. The log has SHA-256
`db5008faccf7be45ae84f0ee1ab438a6255548f897963eefcfc8a3e6d34a5e02`.


The observed data lease addition is `a09b50362b767865ab797a759677efd00faf0ccf`.
Its independently sealed archive has SHA-256
`6544d0b3d35c7e2987560ac93dc89c1d62f22a6e92184765b472982c6bfd4da1`.
The proof connects each fetched data access to the independently supplied
metadata or record extent, or the x86-64 return slot. It proves both writes
remain inside the metadata extent, at offsets 8 and 16. Stability,
ownership, permissions and alias separation remain explicit caller and
platform entry conditions. The code fetch and RV64GC fetch-grant obligations
are covered by the respective interpreter execution scopes above.
All three sealed replays passed exact statement checks, axiom audits and fresh
kernel checks. Each replay also compared the Lean byte image with the
independently extracted linked symbol body. The ARM64, x86-64 and RV64GC
replay logs have SHA-256
`b75be5aa41d1a938740c620ce0c94990a7ba6be774c32f57f3da4edad653cce9`,
`f3f1586d4c995f2d880fca255fd9f7fa2777f1611455639b086e9dc7652c21b8`,
and `bd745984b72b40414b9b796951c6b4a782a7c0e23c55db1010ff9c9567d9698f`,
respectively.


The corrected ARM64 model and scratch contract are sealed at
`e174802459fe4e49b82a359821376bf1069be5a4`. The archive SHA-256 is
`f6652a00b78fed0f06c68577e0b7a257bdcc0f023c18131019db7534e9686585`.
The ARM64 scan now masks x5 to the public live bit before branching. The
same-size instruction preserves the previous flags and all linked
addresses. The full fetched theorem preserves the caller's x5 when the
entry count is zero and otherwise bounds the returned x5 to zero or the
live mask. The x86-64 and RV64GC bodies are byte-identical to the first
revision. The corrected ARM64 replay checked 12 theorem statements and
seven fresh kernels against body SHA-256
`b289c75b6b1071a33cbe22b0cc732cee6b9a318004f69506668bca873e40b471`.
Its replay log SHA-256 is
`ec0548d95d5211e38f81fc6e9da2c65af5576844903b147ba630ea9fd75965ea`.
All seven linked artifact checks passed. The linked results JSON has
SHA-256 `485e211612078a05732f99116158a9c058749283e0251f64df80783590d481eb`.
The three Linux focused and integrated runtime runs passed on the corrected
revision, and macOS ARM64 integrated and shell loop runs passed natively.

## Standalone development baseline

The seven independently checked
[expected statements](../../lean/Expected/QuicRingTidyRegistered.lean)
instantiate the shared `Quic.Baseline.Equal` type. The
[proof provider](../../lean/Proofs/QuicRingTidyRegistered.lean) registers
the following theorem names under `Quic.RingTidy.Registered`.

| ISA | Linux | macOS | Windows |
|---|---|---|---|
| x86-64 | `linuxX86_equal` | `macosX86_equal` | `windowsX86_equal` |
| ARM64 | `linuxArm64_equal` | `macosArm64_equal` | `windowsArm64_equal` |
| RV64GC | `linuxRV64_equal` | | |

The ordinary instruction roster contains no nested call, OS interaction,
queue publication, event consumption or resource operation. Every
modeled return is successful and ends the leaf's borrow. The enclosing
operation owns the metadata and controls publication of the updated
words. They are provisional at the leaf return under the pinned
architecture's commit and action-delivery rule. The proof stops at the
linked continuation. Establishing entry grants, keeping the borrow stable
and exclusive throughout re-entry, and restoring provisional state on
an enclosing failure are responsibilities of the caller or operation
boundary.

Caller and platform establish stable mapped ordinary RAM, executable
code, valid ABI return control, and separation from writes including
mapped aliases. The x86-64 return word is read from the caller's stack
and consumed by `ret`. ARM64 and RV64GC use the link register. The
platform establishes the required executable mapping, alignment,
permissions and ISA feature settings for each admitted entry. Concurrent
calls use disjoint writable leases and preserve this call's code, stable
inputs and return state.

Timing equality is under a fixed per-retirement and per-architectural-event
charge. Equal public entries have matching complete fetch and data-access
sequences, so every such cost function yields equal total charge. Platform
conformance to that timing model is an external premise. The scope is
architectural. Application preparation, invocation timing and result
use remain caller responsibilities. There are no event-loop, durability
or cancellation claims in the registered scope.

The [aggregate replay](../../tests/verification/check_ring_tidy_equal.sh)
uses fresh outputs from the three sealed scoped replays. To retain
those outputs, give each scoped driver a separate fresh absolute
`RING_TIDY_REPLAY_OLEANS` directory. The aggregate driver checks all
seven expected types and axiom lists and replays the combined provider
in a fresh pinned kernel. The candidate-free statement revision is
`89dc0cb87f4a1f24560384f748b5b970ad72d500` and the sealed source
archive SHA-256 is
`8f5fcb3284da3a460281d50e1a97095087ac1771e9407e9a779e3dcbec24c70e`.
All seven type and axiom checks passed, and the fresh kernel accepted the
registered proof provider. The aggregate replay log SHA-256 is
`ad8b7a5cf04412c67a007784a9b2a4bbb5c3cf44f3e4cd8f4fcc6174121bbd93`.
Official Section 8 CI and production deployment signoff remain separate.
