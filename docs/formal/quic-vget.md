# quic_vget development baseline

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds.

The registered `equal` claim covers the private core ABI from the first
instruction of `quic_vget` through its return to the registered caller
continuation. It instantiates the shared Section 8 baseline at asm-standard
commit `0db3e07f58a9ba89c5b6a46925b179de265ee7e8`. The function contract
specifies the arguments, caller obligations and guarantees. [Function entry](../reference/node.md#function-quic_vget)

The [reference](../../lean/Reference/QuicVget.lean) uses the pinned ETHLIB
`Varint.decodeList`. For all four widths it accepts non-minimal encodings
and produces the exact consumed width and value, leaving the suffix unread.
An empty extent or fewer accessible bytes than the selected width returns
status 2 and preserves all memory. At nonzero extents the first byte
selects the width. The leaf reads the remaining bytes only after the width
fits the supplied extent. Sufficient input returns status 0 and changes
only the two output words. The output values are independent of
prior output contents. The leaf runs synchronously and has no allocation,
retained ownership, callouts, callbacks, or external or pending effects.
[Scoped model and proof boundaries](../models/quic-vget.md)

## Registered profiles

The runner manifest is `trusted/artifacts-47b5969/runners.json`, SHA-256
`5666039649970fc9264d1d66b3b736940f4b3e7a62e7ad4c46490fe38a2e7150`,
for development source commit `47b596923ef6bf136e0a09ae2b6845a770a0a670`.
For each row, the theorem is `Quic.Vget.<Lean ISA>.<os>_equal`. The closed
statement is `Quic.Vget.<Lean ISA>.<OS>Expected` in the linked Expected module.

| ISA and Expected module | OS and boundary | Linked entry | Runner SHA-256 |
|---|---|---|---|
| [X86_64](../../lean/Expected/QuicVgetX86_64Baseline.lean) | Linux ELF/core | `0x237ff0` | `5dfb01f547f16570d84786d7e756f1879c49ee0735e83f4a4e6ef7142c0967e0` |
| [X86_64](../../lean/Expected/QuicVgetX86_64Baseline.lean) | Windows PE/core | `0x140013970` | `a7be20ae13af7eb38da18df92781b9b879acec02dbe57221b5dd70fceb5afac4` |
| [X86_64](../../lean/Expected/QuicVgetX86_64Baseline.lean) | macOS Mach-O/core | `0x100009680` | `91f1a362f7fbf3f8da7c30328a344de3eba72d7670c60e97cd6cbc8ff3813251` |
| [ARM64](../../lean/Expected/QuicVgetARM64Baseline.lean) | Linux ELF/core | `0x248160` | `9a3514912e10db626606801b45d7c410c9ed3bebe10c7f09a101238d5f1d7bfc` |
| [ARM64](../../lean/Expected/QuicVgetARM64Baseline.lean) | Windows PE/core | `0x140011d70` | `57eca2c417257a65cbc9ee98d4f6604bb5a6f4d1464e9bd2bc0b24403f8180a2` |
| [ARM64](../../lean/Expected/QuicVgetARM64Baseline.lean) | macOS Mach-O/core | `0x100008e80` | `99f4f5720bc39c8dd202bd6c443a8f7d81024351b2b36a363d3d484d123e08a6` |
| [RISCV64](../../lean/Expected/QuicVgetRISCV64Baseline.lean) | Linux ELF/core | `0x4e1e0` | `9eeeb17cf2d38ee440b17014a8099bf5955dc95e93b792d4a954034de3287d71` |

| ISA | Retire bound | Leaf-owned stack | Body bytes | Body SHA-256 |
|---|---:|---:|---:|---|
| x86-64 | 67 | 8 including return slot | 77 | `73c5113b5e13d5832e91bcd25c5b7c4aa352d0e231b42d17e539c7d8fc5faebb` |
| ARM64 | 58 | 0 | 88 | `74bf87cd4180ba65869f42538451661eea83a93fa5e02ad3b3220d9ab439fce8` |
| RV64GC | 62 | 0 | 60 | `23e639e512b337141731c7eefcee836e4241b7add679a4339d82a7feedee647d` |

Each runner contains 21 direct incoming calls. The checker compares the
exact call and following instruction, decodes the branch target, matches
it to the registered symbol, checks executable mapping and excludes
loader relocations over the protected bytes. The leaf has no internal
callee or dispatch. Calls come from `quic_on_datagram` (2), `quic_frames`
(6), `quic_v2` (2), `quic_v3` (1), `quic_frame_ack` (1),
`quic_frame_close` (3), `quic_frame_stream` (3) and `quic_tp_read` (3).
[Registered call bytes](../../lean/Expected/QuicVgetContract.lean)

The RV64GC entry is four-byte aligned and has 21 instruction starts. Its
final compressed return starts 58 bytes from the entry and fetches two
bytes. The highest reached fetch ends at byte 60. The matching scoped Sail
premises also grant the upper halfword at byte 60. Its actual bytes are
`13 00`, from the following four-byte NOP. The checker protects these two
bytes with the 60-byte body. [Linked artifact checker](../../tests/verification/check_vget_baseline_linked.py)

## Entry and runtime premises

The caller supplies aligned, nonwrapping arguments, establishes the wire
extent independently of any embedded length, and supplies the readable
count word and exclusive writable output. During the call it keeps the
borrowed regions valid and protects them from conflicting accesses. The
core ABI supplies the return slot on x86-64 or link register on ARM64 and
RV64GC, stack alignment, and valid CPU state. The reached instruction
paths have no synchronization operations. Concurrent invocations rely on
the caller and environment to exclude conflicting access to their data and
the link and code regions.

The loader supplies the exact executable mapping, fixed Linux addresses
or a common page-aligned image slide under the registered profile. The
entry assumptions specify the image permissions, preservation and address
mapping. x86-64 relies on the host to establish physical permissions
under its total-memory model. ARM64 execution checks modeled permissions.
RV64GC relies on stable ordinary RAM, physical separation of writable
output from protected ranges and translation state, and the scoped
Sail fetch and data grants. These premises apply through return. The
static check includes the exact incoming edges and continuations. Caller
execution, including construction of these preconditions and propagation
of enclosing effects, requires separate proof.

Public observations include code and argument locations, the return
continuation, the count and, for nonempty input, the width selector. The
architectural trace records instruction addresses and modeled data access
addresses and sizes. Therefore processing paths expose the public width
and extent through recorded observations, including observable status
and consumed width. The low six bits of the first byte and the tail
bytes belong to the payload. The proof uses a fixed public timing
environment where each retired instruction and observed event have
payload-independent costs. The caller controls timing of preparation
and invocation, use of decoded values and exposure of staged bytes and
caller-clobbered registers. Individual encrypted field widths require
their own classification even when the aggregate ciphertext length is
public. Deployment timing, speculation, cache effects and other physical
side channels require separate evidence.

## Development replay

The independently sealed candidate-free commit is
`700b1f7c36da62254aa982153fd154ace8e57460`. The archive
`trusted/vget-baseline-expected-700b1f7/source.tar` has SHA-256
`d00310619f878cbacd0d8b2a65f12c0c4720ab1ea582108baa05098ee3343da0`.
The source roster includes the original pinned ETHLIB
`ByteOrder.lean` and `Varint.lean`. [Expected source roster](../../tests/verification/vget-expected-sources.txt)

The replay configuration is
`trusted/vget-baseline-expected-700b1f7/replay-edb6440.json`, SHA-256
`edb6440778a87bb8f12292b4d0b8b5eb008c712406e99e34964e0aba6185912c`.

| ISA | Expected OLean archive SHA-256 | Pinned ISA files under `trusted` |
|---|---|---|
| ARM64 | `ffdcc384e063273c5d7b638bcfb6633a81600db5b1e797f997329a13cdc1786a` | `put24-arm64-f237434/oleans/Arm64` |
| x86-64 | `68ad42eb2f28a2fd37b69d5867d3aebc6ea26e64ea58d218408c549f6d9f0e42` | `put24-x86-3a1ce9d/oleans/X86` |
| RV64GC | `162727f85b3e889ac8752153f25f09c2d18529f53427e8f66f48148182a81260` | `put24-riscv64-4d891dd/oleans/{LeanRV64D,Sail,Sail.olean}` |

The Expected archives are named `<isa>-expected.tar.gz` and stored beside
the replay configuration. Combine each archive, including its ETHLIB companion files,
with the specified ISA OLeans under `<expected-root>/<isa>`. Keep the
archive-provided ETHLIB at the root of each tree and omit the `X86/EthLib`
symlink from the shared x86-64 cache. In an externally isolated offline worker with read-only reviewed tools and
pins, run the reviewed replay driver. [Replay driver](../../tests/verification/check_vget_baseline.py)

```sh
python3 -B -I "$reviewed/tests/verification/check_vget_baseline.py" \
  --seal "$seal" --seal-sha256 "$seal_sha256" --expected-source "$expected_source" \
  --trusted "$expected_root" --candidate "$candidate" --runners "$runners" \
  --artifact-root "$artifact_root" --lean-bin "$lean" --objdump "$objdump"
```

All seven theorem declaration providers, exact expected types and axiom
audits passed. Every closure uses only `propext`, `Classical.choice` and
`Quot.sound`. Lean 4.29.1 compiled the candidate proofs at trust level 0
and `leanchecker --fresh` replayed the three ISA closures. Seven runner
records passed image, relocation and link checks. Tools in the trust
boundary include Lean and compiled ISA imports, the assembler and linkers,
the Python file and relocation readers, LLVM 23.1.5 disassembly and Mach-O
loader metadata interpretation. The replay log SHA-256 is
`d61f2da20598b877f13e8c95606b4eff3450072de7d7366612609f9c221568c7`.
The path under the development root is `quic_vget_baseline/replay-edb6440.log`.

## Runtime vectors

Linux x86-64 and macOS ARM64 ran natively. Linux ARM64 and RV64GC ran
under QEMU user mode. Each exact integrated runner passed 1,843 vectors
and 12 scenarios. Each standalone image harness passed 36,865 cases,
covering all four widths, non-minimal encodings, maximum values, trailing
bytes, truncated extents from zero through eight bytes, and output
sentinels. The zero-extent check uses an inaccessible page as the input.
The RV64GC harness includes bytes `13 00` after the body. [Focused harness](../../tests/runner/vget_image_vectors.c)

| Log under `quic_vget_baseline/runtime` | SHA-256 |
|---|---|
| `linux-x86_64.log` | `2cec1c85146d43461eb7f3bf0f55168ffd487658ad7de0a563f3dcbf7d8c1de5` |
| `linux-arm64.log` | `96b0650803c0f2086418274ddcb5f480daa9adc5b9acf17987bd11e58d941039` |
| `linux-riscv64.log` | `17e41f06c0b91dbf86058710bf563fd59bf6fb494e189581a07de8c9d8e46e2f` |
| `macos-arm64.log` | `eb31de6045aa32f645e60c56b54e0a4b7b48ab7283aa533d121b4b599c022dac` |

Runtime vectors for the two Windows targets and macOS x86-64 remain open.
Whole-program caller obligations, live production loader assurance,
physical timing, upstream OLean provenance and official isolated CI
remain open. Verification ticks remain empty.
