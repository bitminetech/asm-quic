# `quic_cc_lost` development evidence

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds.

The [Lean reference](../../lean/Reference/QuicCCLost.lean) implements the
[recovery transition](../reference/recovery.md#function-quic_cc_lost).
The unsigned recovery-epoch comparison determines whether the state changes.
For a new epoch, the threshold is half the old window, rounded down, and the
new window is floored at two 1200-byte datagrams.
[RFC 9002 §7.3.2 and Appendix B.6](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.3.2)

The scoped statements cover the exact fetched instruction and data-address
trace, reference memory updates, and the ABI frame, status and return.
The trace may depend on the recovery-epoch test and the minimum-window test.
There are no data accesses for `now` when the sent timestamp is at or before
the start of the current epoch.

The calling environment supplies executable leaf bytes, running ISA state, a
valid return path and aligned accessible extents with the separation in the
recovery requirements. The Linux RISC-V model assumes stable user mappings
in ordinary RAM and excludes physical aliases between the modified fields
and the protected code, data and translation footprints. Sail may fetch two
arbitrary trailing bytes along with the final compressed return. The model
uses the pinned Sail fetch and decoders and the restricted instruction handlers,
including the base-instruction expansions for the compressed encodings.
Correspondence with the full dispatcher remains a separate gate.

## Original core replay

These logs record the original core statements. The revised RISC-V
statement and its replay are in the development baseline below.

| ISA | Theorem | Replay log SHA-256 |
| --- | --- | --- |
| ARM64 | `Quic.CCLost.ARM64.quic_cc_lost.equal` | `f196af564c6aa24186a8893c5a1dc0f7eae7bfc42cfae68f59e4b784f352a3df` |
| x86-64 | `Quic.CCLost.X86_64.quic_cc_lost.equal` | `ef2e79ec0594e691c05c5f836d0c1c3a5cffbd5e98d497e3a2750efe230a2786` |
| RISC-V | `Quic.CCLost.RISCV64.quic_cc_lost.equal` | `5baf7c16bd649afc87e332c78aea439eaa18d0da150655bf65f886951fb70de8` |

The ISA inputs are the Arm64 model at
`b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, X86Lean at
`2a32a6ec0b5ddfe625f3720ac647082830390917` and the RV64GC Sail import at
`51c635c460125ac87955d061fcd902ce03b8011f` with Lean Sail at
`079463134b9c50450b8393e1566a09fc492a34d9`.

| Targets | Expected-only olean archive SHA-256 |
| --- | --- |
| ARM64 and x86-64 | `ac020051a0f43b3197fb4515a4c89e62e3020a38150425a9d7e3de43e34c60e7` |
| RISC-V | `a80d1b658670cf4b34a052be0da3a2dc56dc04bc85750649684f58a108444457` |

## Built images

The seven scoped linked-symbol checks passed for builds of
`31357f25b67497c373bf9dfb08435b72a4699b7f`. The frozen model images match the
independently extracted Linux symbol images byte for byte. The linked checker
uses ELF, PE and Mach-O symbol and relocation metadata. For Mach-O it also
uses the pinned symbol length and LLVM dyld-table decoding.

| ISA | Linked runner profiles | Bytes | Image SHA-256 |
| --- | --- | ---: | --- |
| x86-64 | Linux, macOS, Windows | 62 | `3e8681add333ee83a488cbb38107539b8e218da2f7b084a8f14223459b27d263` |
| ARM64 | Linux, macOS, Windows | 64 | `cec947a3d7060a975a0844278149f4cbb489cb9e0e43fb9659ba9407c43a532a` |
| RISC-V | Linux | 50 | `e357ee61b7321f302e2a996f19b269e142627d4d21eee1730180a152bd323d1a` |

The artifact manifest SHA-256 is
`87d80d08e0e52510bf3f55fbb3866b85c6d10ce05d5d03e095036a782474ded3`.
The seven-check log SHA-256 is
`fc11e7a6b7daceef3a32a7a9390dfb68cf723bbbeee04c0ada5dedea75d10804`.

The integrated vectors and scenarios passed on all three Linux architectures.
The focused ABI harness checked no-op boundaries, unsigned high-bit timestamps,
odd and maximum windows, the 2400-byte floor, input preservation and guards
around the state buffer. Linux x86-64 ran natively. Linux ARM64 and RISC-V
ran under QEMU.

Section 8 checked status requires official CI statement, kernel and artifact
checks, runtime loader and binding evidence and checked dispatcher and caller
paths.

## Registered Section 8 development baseline

The registration follows section 8 of `asm-standard` at
`0db3e07f58a9ba89c5b6a46925b179de265ee7e8` and applies the shared
[baseline](../../lean/Proofs/Baseline.lean) to the loss transition for the
seven linked development runners built from
`f3862f3819d8560c271b80f29018b490581d7037`. The runner manifest SHA-256 is
`77dccf153c15f9fc0d15538bf32c3edbc73a387dc8edf5c30c6396f7bac2d16a`.
The functional reference follows the function requirements and RFC 9002
§7.3.2 and Appendix B.6. The ETHLIB snapshot at `c8ebfeda` excludes recovery
congestion operations.

| ISA, OS and boundary | Linked entry | Theorem | Expected |
| --- | ---: | --- | --- |
| x86-64 Linux ELF/core | `0x23fb80` | `Quic.CCLost.X86_64.linux_equal` | [LinuxExpected](../../lean/Expected/QuicCCLostX86_64Baseline.lean) |
| x86-64 macOS Mach-O/core | `0x100011250` | `Quic.CCLost.X86_64.macos_equal` | [MacosExpected](../../lean/Expected/QuicCCLostX86_64Baseline.lean) |
| x86-64 Windows PE/core | `0x14001b540` | `Quic.CCLost.X86_64.windows_equal` | [WindowsExpected](../../lean/Expected/QuicCCLostX86_64Baseline.lean) |
| ARM64 Linux ELF/core | `0x24f8b0` | `Quic.CCLost.ARM64.linux_equal` | [LinuxExpected](../../lean/Expected/QuicCCLostARM64Baseline.lean) |
| ARM64 macOS Mach-O/core | `0x1000105d0` | `Quic.CCLost.ARM64.macos_equal` | [MacosExpected](../../lean/Expected/QuicCCLostARM64Baseline.lean) |
| ARM64 Windows PE/core | `0x1400194c0` | `Quic.CCLost.ARM64.windows_equal` | [WindowsExpected](../../lean/Expected/QuicCCLostARM64Baseline.lean) |
| RV64GC Linux ELF/core | `0x54650` | `Quic.CCLost.RISCV64.linux_equal` | [LinuxExpected](../../lean/Expected/QuicCCLostRISCV64Baseline.lean) |

### Entry and runtime premises

The checked runners each have one direct incoming call in
`quic_detect_loss`. The [linked registration](../../lean/Expected/QuicCCLostContract.lean)
includes the call bytes and the complete first instruction after the call.
The entry witness binds that continuation to the x86-64 return slot or the
architecture's link register. The model returns to this address with the
required nonvolatile registers preserved. The Windows profiles use the
library's core ABI.

The external caller supplies independent accessible extents for the
2,520-byte connection and both 8-byte inputs. The writable connection is
exclusive and disjoint from the code, call site, continuation, return storage
and borrowed inputs. The inputs may alias one another. The caller provides
alignment, valid return state and the platform-specific ISA entry state.
The caller and scheduler preserve buffer lifetime and permissions through
return and exclude conflicting accesses, including physical aliases. The
leaf has no calls, callbacks, synchronization, allocations, retained work or
OS operations.

The external loader supplies immutable executable bytes with a common
slide, fixed at zero for Linux ELF, aligned to 16 KiB on macOS ARM64 and
4 KiB for the other moving profiles. The RISC-V caller and platform provide
fetch, load and store grants relative to the invocation. The protected frame
covers machine controls and the physical footprint needed for code and
translation. Writes to recovery, threshold and window preserve this frame
and use distinct physical words. Each load additionally requires its own
eight backing bytes to agree with entry. The proof establishes this after
register-only steps for the sent timestamp, recovery and clock, and uses
physical disjointness from the preceding recovery store for the window.
The terminal aligned granule covers the two-byte compressed return at offset
48 and the real following bytes `01 00` at offset 50. The checker verifies
the 52-byte fetch extent and the distinct 50-byte symbol extent.

### Results and observations

Every admitted call returns status 0. The no-op path returns the complete
memory unchanged and the trace records no read of `now`. A congestion event
writes the three declared connection words with the reference values. The
window is halved in unsigned integer bytes and the 2400-byte floor applies
to the new window. The threshold records the unfloored half. The execution
and rewritten words are independent of the old threshold and arbitrary
scratch and unrelated bytes. The traces are bounded by 14 retirements on
x86-64 and 16 on ARM64 and RISC-V. The x86-64 return reads the 8-byte stack
slot. ARM64 and RISC-V use no stack. The RISC-V [mutation statement](../../lean/Requirements/QuicCCLostRISCV64.lean)
also checks that a new epoch retires to the caller with changed recovery
bytes whenever the corresponding byte of `now` differs at entry.

The public observations include the code and buffer addresses, the return
location, the epoch decision and, in a new epoch, the below-floor decision.
The remaining operand bits do not influence the branch and address trace
when the public observations agree. The status and designated connection
updates are the reference disclosures. The caller must preserve the policy
when preparing and scheduling calls and handling results. The timing
theorem uses a fixed public environment, a fixed retire charge and an
architectural event cost. Operand-dependent hardware timing, speculative
effects and deployment timing require separate evidence.

### Development replay

The candidate-free [17-file source roster](../../tests/verification/cc-lost-expected-sources.txt)
was independently sealed at `c814810268b05a418706221e93d6af94a29dc268`.
The archive in `trusted/cc-lost-baseline-expected-c814810/source.tar`
has SHA-256
`5f0473df64e83d0b1475b66da1cd4e579b18db9a336bab9269367d199860f1a5`.
The compact Expected OLeans were independently compiled from that archive
with the pinned ISA dependencies and sealed in `trusted/cc-lost-replay-c814810`.

| Compact Expected archive | SHA-256 |
| --- | --- |
| `arm64-expected.tar.gz` | `3b7175fbe392b42e6c48d948ad8964af65d12edac81032a142ea16c651b03666` |
| `x86_64-expected.tar.gz` | `22c44eb865633ed8f96c47b8fc791a8999297fbdf952709aeefaee36e853f4b4` |
| `riscv64-expected.tar.gz` | `1585d2baefdfe78b1e434bb2a2b0d6068004ad80c5e2bb4261f58d28d855aa32` |

The original baseline source and replay are archived in
`trusted/cc-lost-baseline-expected-75f9b0c`.

The placement manifest SHA-256 is
`61cab40c0cea99cb3571be579e452e2d1086371a01bb4e2dd3de3c29d59af15f`.
The static checker compares the decoded instruction sites, leaf bytes, direct
edges and complete continuation bytes with the sealed registration. It requires
unique RX backing and excludes relocations over checked text. Trusted inputs
include LLVM 23.1.5, the file-format mapping and relocation parsers, the pinned
ISA semantics and fetch models, and the Lean 4.29.1 toolchain. The RISC-V proof
uses restricted dispatch with the explicit compressed instruction expansions
described above. Full-dispatcher correspondence remains open.

The replay seal `replay-9b5a687.json` has SHA-256
`9b5a68707fa53abeb6b094df6ff861e49b6d310cd270e72ba70c24c0f348679a`.
For replay, unpack each compact archive into its ISA directory in
`$expected`. Supply the pinned `Arm64` tree from `put24-arm64-f237434`,
the `X86` tree from `put24-x86-3a1ce9d` without the optional
`X86/EthLib` symlink, and `LeanRV64D`, `Sail`, and `Sail.olean` from
`put24-riscv64-4d891dd`.

```sh
python3 -B -I tests/verification/check_cc_lost_baseline.py \
  --seal "$sealed/replay-9b5a687.json" \
  --seal-sha256 9b5a68707fa53abeb6b094df6ff861e49b6d310cd270e72ba70c24c0f348679a \
  --expected-source "$trusted/cc-lost-baseline-expected-c814810/source.tar" --trusted "$expected" --candidate . \
  --runners "$trusted/artifacts-f3862f3/runners.json" --artifact-root "$artifacts" \
  --lean-bin "$lean_bin/lean" --objdump "$llvm_bin/llvm-objdump"
```

The seven linked registrations, RISC-V core baseline and RISC-V mutation
lemma passed theorem and Expected provider checks and definitional type
equality. Their transitive axioms are `propext`,
`Quot.sound`, and `Classical.choice`. Each ISA passed a fresh
`leanchecker` replay of its proof module and imports. The sealed replay
log `quic_cc_lost_baseline/repaired/replay-9b5a687.log` has SHA-256
`2eebfd6edb0da83c77f59e8d68cb2eba4278eb48a1f2f967ee12506981048e4b`.

### Runtime vectors

The exact integrated development runners passed 1,843 vectors and 12
protocol scenarios on native Linux x86-64, native macOS ARM64, and Linux
ARM64 and RV64GC under QEMU. The focused harness passed eight vectors on
each of those profiles. Linux focused execution linked the artifact
`quic.o`. The macOS focused harness called the same checked 64 ARM64 bytes
from a native text section.

| Profile | Runtime log SHA-256 |
| --- | --- |
| Linux x86-64 | `eb990e642a53d3fd75c5c01f12df318125e0108c80152bc34f06dd132c671476` |
| Linux ARM64 | `2c6559581d05fd5a6e40365ad9e78fccef56ffcb214bf8463b25a4e21499cfcc` |
| Linux RV64GC | `e80cc0779bdfc43c59dc174c4c1be312eb30c81c57f9fdd18cda360dfb762b3f` |
| macOS ARM64 | `2663790370d667c904b97e45bae7f91dfff173c9fd364edc6f5983ad2c6da3f7` |

These are development checks for the recorded build. Windows and macOS
x86-64 have static binding evidence. Open work includes deployment loader
binding, caller proofs for the entry premises and enclosing commit paths,
hardware timing evidence, and official CI.
