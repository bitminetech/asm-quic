# quic_vput development baseline

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds.

The L0 boundary begins at the linked core entry and ends at the original
caller continuation. The [function contract](../reference/packets.md#function-quic_vput)
registers the `equal` claim against the [section 8 baseline](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#8-proofs).

| Profile | Boundary | Theorem suffix | Linked entry | Maximum instructions | Stack bytes |
|---|---|---|---:|---:|---:|
| Linux x86-64 | ELF core | `X86_64.linux_equal` | `0x237f60` | 59 | 8 |
| Windows x86-64 | PE core | `X86_64.windows_equal` | `0x1400138e0` | 59 | 8 |
| macOS x86-64 | Mach-O core | `X86_64.macos_equal` | `0x1000095f0` | 59 | 8 |
| Linux ARM64 | ELF core | `ARM64.linux_equal` | `0x2480c0` | 62 | 0 |
| Windows ARM64 | PE core | `ARM64.windows_equal` | `0x140011cd0` | 62 | 0 |
| macOS ARM64 | Mach-O core | `ARM64.macos_equal` | `0x100008de0` | 62 | 0 |
| Linux RV64GC | ELF core | `RISCV64.linux_equal` | `0x4e160` | 62 | 0 |

The theorem prefix is `Quic.Vput`. The independent
[x86-64](../../lean/Expected/QuicVputX86_64Baseline.lean),
[ARM64](../../lean/Expected/QuicVputARM64Baseline.lean) and
[RV64GC](../../lean/Expected/QuicVputRISCV64Baseline.lean) statements apply
`Quic.Baseline.Equal` to the registered profile requirements.

The [reference](../../lean/Reference/QuicVput.lean) uses ETHLIB QUIC
`Varint.encodeList` at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
For every admitted call, the baseline proves zero status exactly when the
declared wire capacity covers the shortest encoding. On success, the result
contains the little-endian width and exactly the reference wire bytes. The
output accepts arbitrary prior contents, and the unused suffix is preserved.
Insufficient capacity returns status 1 with all memory preserved.
Alignment, extents, separation and a value below 2^62 are caller
preconditions.

The observation proof confines instruction fetches to the image sites.
Data reads are the two 8-byte inputs and the saved return word on x86-64.
On success, the stores write the 8-byte width and one byte per wire
position. The error path has no stores. The linked leaf performs only
local instructions through return. It needs no allocation, callback,
external access, pending work or OS operation. The caller owns the output
lease and any enclosing commit and publication.

## Entry and runtime premises

| Premise | Owner |
|---|---|
| The aligned input words have eight readable bytes each, and the aligned output supplies 16 writable bytes regardless of the wire capacity value. The output is exclusive through return and disjoint from both inputs, code, return storage and other live accesses, including physical aliases. | The caller supplies the value, grants, extents, separation and lifetime. |
| Plain RAM and stable views exclude conflicting writes, DMA, asynchronous unwind, cancellation and reclamation during the invocation. Invocations can share immutable inputs with disjoint outputs. | The caller and platform supply these conditions. The caller synchronizes publication and reuse, including on weakly ordered systems. |
| x86-64 uses RDI, RSI and RDX, canonical addresses, DF clear and an eight-byte readable return slot with RSP equal to 8 modulo 16 at entry. The slot contains the registered continuation. | The caller and platform supply the core ABI, permissions external to the total-memory model and model-compatible RET, including any active return protection. The Windows native-ABI adaptation precedes the core boundary. |
| ARM64 uses X0, X1 and X2, with SP aligned to 16 bytes and X30 holding the registered continuation. The 32 instruction words and caller span are executable. | The caller and platform supply little-endian Armv8-A execution and model-compatible RET with any active return protection. |
| RV64GC uses A0, A1 and A2, with aligned SP and RA holding the registered continuation. The fetch grants protect 84 bytes from the word-aligned entry, including the adjacent compressed NOP. | The caller and platform supply little-endian user execution and the [stable ordinary RAM](../../lean/Models/RISCV64StableRAM.lean) premises for translation, physical separation and the protected footprint. |
| The live instruction view matches the checked leaf, call and continuation ranges with stable permissions and binding. | The platform and loader supply executable mappings, the common slide and instruction coherence. |
| Instruction, observation and architectural state semantics correspond to the deployment CPU. | Model and platform owners establish the [ARM64](../models/arm64.md), [x86-64 and Sail](../models/isa.md) and [scoped varint](../models/quic-vput.md) assumptions. The scoped x86 decoder mapping to LLVM and the RV64 dispatcher correspondence to pinned Sail were audited externally. |

The modeled ABI checks return PC and the specified integer register
frames. They include the x86-64 return pop and ARM64 SP preservation.
The x86-64 scoped ABI proposition explicitly checks the integer register
record and execution status. Compatibility of additional architectural
state and return protection with the selected core profile remains a
model and deployment premise.

## Confidentiality and timing

The entry and continuation, addresses, wire capacity and width class are
public. Width exposes the corresponding value range. The other value bits
are confidential until disclosure through the permitted wire bytes. Only
the initialized width and returned wire prefix are published on success.
The caller owns original output contents, unused bytes and any snapshots
of working registers. It must keep staging, invocation timing and result
handling consistent with the policy. In particular, encrypted aggregate
length can leave an individual field width confidential, so a packet or
TLS caller needs its own justification for exposing that width.

Equal public inputs yield equal fetch, read, write and return observations
and identical modeled retirement counts. The timing proof charges public
costs for those events and retirement under fixed environment history.
Hardware attestation must establish value-independent costs for the reached
loads, stores, shifts, arithmetic, branches and return forms, including
return protection and the x86-64 return load. An ARM64 DIT-based attestation
must establish instruction coverage and keep DIT enabled throughout the
call. The model covers architectural observations. Platform timing,
speculation, caches and contention need separate evidence.

## Linked artifacts

The sealed [runner build](https://github.com/bitminetech/asm-quic/tree/47b596923ef6bf136e0a09ae2b6845a770a0a670)
uses asm-crypto `6df4597fa0c3584d5eef4f89cbc647797316853d` and the
manifest `trusted/artifacts-47b5969/runners.json`, SHA-256
`5666039649970fc9264d1d66b3b736940f4b3e7a62e7ad4c46490fe38a2e7150`.
It records tool hashes and the exact artifact hash and size for each profile.

Each image has 25 direct calls. The registration covers three sites in
`quic_tp_int`, one in `quic_packet_build`, three in `quic_frames_out`, six
in `quic_ack_frame`, three in `quic_app_frames`, seven in `quic_stream_out`
and two in `quic_stream_frame`. Leaf and continuation bytes agree with the
earlier `fd795d2` runners. The registered relative calls use the
consolidated runner's linker coordinates and encoded displacements. This
pins each call and its first resumed instruction even where their linked
locations changed. The proof returns to that instruction. Caller
preparation and continuation behavior remain separate obligations.

The checker compares the sealed image and retire sites, decodes every
incoming direct call target, and checks the call and continuation bytes
against the registered sites. It verifies file-backed RX mappings and
checks the parser-supported ELF relocation, PE base relocation and IAT,
and Mach-O dyld rebase and bind records for writes to the protected ranges.
The checked direct paths have no intervening veneers or stubs. The
82-byte RV64GC instruction image has an aligned compressed error return at
offset 80. Its four-byte fetch includes the adjacent `01 00` halfword.

ELF ET_EXEC fixes slide zero. PE uses preferred image base plus RVA, and
Mach-O uses linked VM addresses. The common page-aligned slide preserves
the relative target with no address wrap. The required alignment is
16 KiB on macOS ARM64 and 4 KiB on the other profiles. The continuation
address is the slid call address plus five on x86-64 and plus four on the
other profiles. Live binding and permission premises remain with the
loader and platform.

## Development replay

The independent source seal is commit
`e6551f50e8c249d5fefd8d28bfa28ae6addb2879` in
`trusted/vput-baseline-expected-e6551f5/source.tar`, SHA-256
`a2889ae2c7c57fc17db24ccbd167c591e12f8f0407185d5dc27ec838b85a93c1`.
The same directory contains `replay-f8655dc.json`, SHA-256
`f8655dc208777cb1043c9a955bcd023710c9d6bc3bcd404175ef0685af816df0`.

| ISA | Compiled archive SHA-256 | Pinned ISA source for OLean files under `trusted` |
|---|---|---|
| ARM64 | `1b571757bec94eb6952ba88ad9da8309ee6c993ba52424933514f82af268f1d5` | `put24-arm64-f237434/oleans/Arm64` |
| x86-64 | `734e2be9f7f9c931886519f4c0aa5a53115da52396facd797ef42e043fa3f5be` | `put24-x86-3a1ce9d/oleans/X86` |
| RV64GC | `0acbf7fe4ca117af9380428974414f8336d445034137f1bf3f8c90c79e7cffc7` | `put24-riscv64-4d891dd/oleans/{LeanRV64D,Sail,Sail.olean}` |

Each `<expected-root>/<isa>` combines that ISA's sealed
`<isa>-expected.tar.gz` and the corresponding pinned ISA files.
The sealed archives contain the independently rebuilt statement modules,
local semantic dependencies and ETHLIB modules. Use the reviewed
[checker](../../tests/verification/check_vput_baseline.py) with read-only
pins in an externally isolated offline worker.

```sh
python3 -B -I "$reviewed/tests/verification/check_vput_baseline.py" \
  --seal "$seal" --seal-sha256 "$seal_sha256" --expected-source "$expected_source" \
  --trusted "$expected_root" --candidate "$candidate" --runners "$runners" \
  --artifact-root "$artifact_root" --lean-bin "$lean" --objdump "$objdump"
```

The driver checks the semantic source and OLean digests and extracts the
sealed image and call registration. It binds the seven exact runners,
compiles the candidate proof closures, checks the declaration providers
and types against the seals, audits axioms and runs `leanchecker --fresh`
for each ISA. The deterministic file checks trust Python, the file and
relocation parsers, LLVM 23.1.5, the recorded assemblers and linkers, and
Lean 4.29.1 with its pinned library and model OLeans.

The sealed run produced seven passing provider, type, axiom and linked
artifact records and three fresh kernel replays. All seven theorem
closures use only `propext`, `Classical.choice` and `Quot.sound`.
The log `quic_vput_baseline/replay-f8655dc.log` has SHA-256
`daf046f7c8bb6d8ff89f9d2aa1e2a82766b832d829aee902617c410ba83f7f12`.

## Runtime vectors

The exact Linux x86-64 and macOS ARM64 runners ran natively. Linux ARM64
and RV64GC used QEMU user mode. All four passed 1,843 vector cases, 12
integration scenarios and the two-round shell loop. The
[focused matrix](../../tests/runner/vput_linux.c) from the development
objects also passed on all three Linux ISAs. It covers 132 cases with
independent RFC 9000 expected bytes, including threshold values, capacities
0–9 and the maximum unsigned capacity, immutable inputs, unused output
bytes and canaries. The sealed ETHLIB reference passed the same 132
expected status and wire-encoding cases.

| Log under `quic_vput_baseline` | SHA-256 |
|---|---|
| `runtime-final-linux-x86_64.log` | `d183469fd052fecbacee0e2a6c0a1676f1cbcf11be6c400423434c53fd391109` |
| `runtime-final-linux-arm64.log` | `af1ab136757bbbc02c09a0a72b9722e0aa86375c562dd66a1f3ecba63c949caa` |
| `runtime-final-linux-riscv64.log` | `66d174fbfa505f931540533860149e9c48402d87b9bd990bd6b05bc8faf8adbf` |
| `runtime-final-macos-arm64.log` | `860b6f6d0b275542cbfcf7cb6ca0f7d9d8e44c8cefc358dd6f7cc653ea9b50ee` |
| `reference-vectors.log` | `0c25dfdf2221e1aa1a3c99e6b48fed04b1559ef795a03e8797e18edcc6de0fcf` |

Windows x86-64, Windows ARM64 and macOS x86-64 runtime vectors remain
open. The development checks leave caller assurance, deployment timing
and live loader assurance, fresh upstream OLean provenance and official
isolated CI open. Verification ticks remain empty.
