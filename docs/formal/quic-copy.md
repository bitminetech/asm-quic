# Copy development evidence

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds. The current registration requires 102 direct calls on x86-64, 98 on ARM64 and 108 on RV64GC.

[`quic_copy`](../reference/node.md#function-quic_copy) consumes three
eight-byte-aligned pointers. The count word is public and little-endian.
The function returns status zero and writes exactly the requested entry
snapshot, leaving all other bytes unchanged. The caller owns cursor advancement
and performs overlapping or unaligned moves locally.

## Reference and proofs

The Lean reference snapshots bounded memory and invokes
`EthLib.Base.readBytes` and `EthLib.Base.packBytes` from ETHLIB commit
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The proof
`Quic.Copy.referenceBytes` connects the byte result of each registered
baseline to that reference for every admitted extent and length. The Lean
4.29.1 compatibility patch renames two proof lemmas in ETHLIB's
`xorByteArray_size` and preserves both reference definitions verbatim.
[Reference](../../lean/Reference/QuicCopy.lean)
[Bridge](../../lean/Proofs/QuicCopyReference.lean)

The development proof uses the actual fetched instruction semantics on each
ISA. x86-64 models each REP byte transfer and the saved-return-word read.
ARM64 models the eight-byte and byte loops, including exact accesses and
register preservation. Linux RV64GC models compressed and base instruction
fetch, ordinary RAM translations, the word and byte loops, the physical
store footprint, and preserved registers. The bounds are `n + 4`
architectural events for x86-64, `5*n + 6` for ARM64, and `7*n + 9` for
RV64GC. The x86-64 bound includes REP transfer events. Each trace's read and
write spans are proved to stay within the declared regions.

| ISA | Linux expected statement | Windows expected statement | macOS expected statement |
| --- | --- | --- | --- |
| x86-64 | `Quic.Copy.X86_64.LinuxExpected` | `Quic.Copy.X86_64.WindowsExpected` | `Quic.Copy.X86_64.MacosExpected` |
| ARM64 | `Quic.Copy.ARM64.LinuxExpected` | `Quic.Copy.ARM64.WindowsExpected` | `Quic.Copy.ARM64.MacosExpected` |
| RV64GC | `Quic.Copy.RISCV64.LinuxExpected` | | |

[Expected x86-64](../../lean/Expected/QuicCopyX86Baseline.lean)
[Expected ARM64](../../lean/Expected/QuicCopyARM64Baseline.lean)
[Expected RV64GC](../../lean/Expected/QuicCopyRISCV64Baseline.lean)

## Linked artifacts and replay

The development runner manifest for assembly revision
`2dfe5f7e66e50b551fc616572f9c8e57bafe4be6` has SHA-256
`a264e89898f0ad51850c8f641efa9b0796d08069c4bcd0ce5a914008c677faaa`.
The independent linked report has SHA-256
`745d90e451a510b4606cae351d69c4beb79d650ca67ff1a6a275bf05468f6d20`.

| Runner | Linked entry | Direct incoming call sites |
| --- | --- | ---: |
| Linux x86-64 | `0x2378a0` | 111 |
| macOS x86-64 | `0x100008fb0` | 111 |
| Windows x86-64 | `0x1400132a0` | 111 |
| Linux ARM64 | `0x2478b0` | 107 |
| macOS ARM64 | `0x100008610` | 107 |
| Windows ARM64 | `0x140011500` | 107 |
| Linux RV64GC | `0x4dab0` | 117 |

The linked verifier checks exact instruction bytes, internal branch
targets, every direct incoming call and its continuation, and the RV64GC
fetch pad. It checks the executable mapping and relocation exclusion of
the protected ranges. It uses the LLVM disassembler pinned in the
runner manifest. [Linked verifier](../../tests/verification/check_copy_linked.py)

The Linux proof replay builds from independently sealed Expected and
semantic sources. It audits each theorem's exact type, declaration
provider and axioms, rechecks the proof closure with `leanchecker --fresh`,
and compares each exported symbolic image and linked entry to the
independent evidence. The replay writes seven registration records and
keeps intermediate files in its output directory.
[Replay driver](../../tests/verification/replay_copy_registration.sh)

```sh
bash tests/verification/replay_copy_registration.sh \
  "$workspace" "$lean_bin" "$linked_report" "$output"
```

## Entry and runtime premises

| Assumption | Owner |
| --- | --- |
| The caller establishes initialized count storage and independently accessible source and destination extents. The three base pointers are eight-byte aligned and the extents do not wrap. The destination loan is exclusive and disjoint from read buffers, code, stack, and return storage. | The trusted core caller supplies the dimensions and ownership. |
| Code, direct call, and continuation bytes match the sealed image. The loader applies the profile's common slide without wraparound and keeps executable bytes stable. | The loader and platform supply the load and binding identities. |
| The x86-64 caller passes arguments in RDI, RSI, and RDX, clears DF, and supplies an accessible return word at RSP with RSP equal to 8 modulo 16. ARM64 supplies X0, X1, X2, and the continuation in X30. RV64GC supplies A0, A1, A2, and the continuation in RA. The link-register targets use aligned SP. | The core caller and target runtime supply the entry registers, stack and continuation. |
| The source remains stable and readable, and the destination remains writable. Linux RV64GC supplies the modeled ordinary RAM and fetch grants, stable translations, and physical separation for the destination write loan. | The caller, memory manager and platform supply these mappings and preserve them through return. |
| Invocations execute without interference, unwinding, cancellation or asynchronous accesses to their borrowed regions. No external action occurs in the leaf. | The caller and runtime synchronize access and publication. |
| Count, addresses, continuation and any initial machine history relevant to the timing model are public. The modeled timing charge depends only on public architectural events. | The caller protects source data and controls preparation and result use. The deployer establishes target timing correspondence. |

The development proofs cover entry through return. Caller precondition
establishment, live-loader identity, hardware timing correspondence and
official pinned CI remain deployment obligations.
