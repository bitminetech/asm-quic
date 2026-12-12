# `quic_cc_acked` development evidence

The [Lean reference](../../lean/Reference/QuicCCAcked.lean) takes a 24-byte
congestion-control view, a sent timestamp and an acknowledged packet size.
It suppresses growth through the start of recovery, adds acknowledged bytes
during slow start and applies the integer-byte congestion-avoidance increment
`floor(1200 * size / cwnd)` otherwise. It returns status 2 for a zero
avoidance divisor or unrepresentable arithmetic and preserves memory in
both cases. [RFC 9002 §7.3.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.3.1),
[§7.3.3](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.3.3) and
[Appendix B.5](https://www.rfc-editor.org/rfc/rfc9002.html#name-on-packets-acknowledged)

## Scope

Each candidate proves the exact instruction and data-address trace, whole
reference memory, return status, ABI frame and an instruction-count bound
under its frozen entry premises. The only write is the eight-byte congestion
window on an arithmetic success. Both inputs may overlap one another. The
whole state view is disjoint from them and the code, and from the return slot
on x86-64. Entry premises cover installed leaf bytes, accessible ordinary
memory, alignment, return state and ISA control settings. RISC-V also requires
stable Linux user mappings and physical separation of the window from the
protected code, input and translation footprint.

The 64 division iterations have data-dependent subtract branches. The model
uses only the public fields, timestamp and packet size to determine those
branches, the earlier arithmetic branches and the memory addresses. The
bounds of 800 x86-64 and 640 ARM64 or RISC-V modeled instructions apply to
a complete leaf call. The timing scope is retired instruction and address
traces. Physical instruction latency, speculation, cache behavior and
scheduling require separate evidence.

The synchronous leaf uses borrowed buffers for the duration of the call.
Its exact traces contain arithmetic, direct branches, loads, a conditional
store and a return, with no outbound calls, resource transfers, pending work,
cancellation points or shared-memory ordering operations. The caller provides
serialization and buffer lifetimes. The direct ACK caller supplies a
zero-extended 16-bit packet size, which bounds the numerator. In valid
initialized connections the congestion window is positive. An arithmetic
failure preserves the old window and the caller continues ACK processing
after its earlier commits. See [the ACK transition requirements](../reference/recovery.md#function-quic_cc_acked).

## Frozen Lean replay

The candidates passed fresh statement-equivalence, declaration-origin and
axiom checks against the independently frozen expected modules under
Lean 4.29.1. Each `equal` depends on `propext`, `Classical.choice` and
`Quot.sound`. The source replay used the candidate checkout at `2424644`.

| ISA | Theorem | Replay log SHA-256 |
| --- | --- | --- |
| ARM64 | `Quic.CCAcked.ARM64.quic_cc_acked.equal` | `c4323ca31f0aecb5a8d784f3e7cd2b3afb4eaf57c4cda4ded9f39466d37b1e65` |
| x86-64 | `Quic.CCAcked.X86_64.quic_cc_acked.equal` | `e7fe5e7cce5bf0a4ca66ca467501be26dc50a7fa135eea75d41b49bbcfc791b0` |
| RISC-V | `Quic.CCAcked.RISCV64.quic_cc_acked.equal` | `6d783b0ab65b1ca10a2fb9be6b4e87c21cd635a8dfea9652e35c91c4d44817df` |

The 12-module expected source archive at commit
`5784c483e9a26bceed0508d4dc3247650e9e72d2` has SHA-256
`622287dfc081b982fbb9060d6776a5f627ff94ce32dc8e8e9bea11e6ab2589b9`.
Its candidate-free olean archive has SHA-256
`ed0513caf0e82bf02ce140a074aa708fe1417d4f1407dc3a553e0bdb089d2b3c`.
The ISA imports are the ARM64 model at
`b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, X86Lean at
`2a32a6ec0b5ddfe625f3720ac647082830390917`, RV64GC Sail at
`51c635c460125ac87955d061fcd902ce03b8011f` and Lean Sail at
`079463134b9c50450b8393e1566a09fc492a34d9`.

The RISC-V candidate proves that the pinned Sail decoder returns the
specified instruction at each of the 30 instruction offsets. The
fail-closed dispatcher invokes the original generated handler for each
reached constructor. In the same candidate module, `executeAt_agrees`
proves that restricted dispatch and the full Sail dispatcher are
definitionally equal on each of those decoded instructions. This separate
statement splits on the 30 offsets and closes each case with kernel
reflexivity. The full dispatcher in its statement brings in
`get_16_random_bits` and the generated `riscv_*` floating-point axioms,
along with `propext`, `Classical.choice` and `Quot.sound`. Its audit log
has SHA-256
`4dbc10b55a234a47a128d528d8dd41ac6e00f6d674b74abb0bc3971ea10c65f9`.
The scoped `equal` relies on the original handlers directly and has only
the three allowed axioms. Full-dispatch evidence under the accepted axiom
policy remains a separate gate.

## Linked development images

The three image exports came directly from the sealed requirements oleans
and matched independently extracted Linux symbols byte for byte. The
linked-symbol and relocation checks passed across seven runners at assembly
commit `0bae93279b181617029b1ee1506a3f497049a07c`. Linux uses ELF,
Windows uses PE and macOS uses Mach-O. The Mach-O check uses the pinned
extent and LLVM dyld-table decoding.

| ISA | Checked runner targets | Bytes | Image SHA-256 |
| --- | --- | ---: | --- |
| x86-64 | Linux, Windows, macOS | 97 | `2351011b4744709d5235c19aeceacc49a69d6bfe8f32db4e21fb8bfd38062a1d` |
| ARM64 | Linux, Windows, macOS | 132 | `028a816bd91726a20072c1e0bff6cd44b285a57a6ac09f83fceba9832a8112ab` |
| RISC-V | Linux | 120 | `9f2da36cff0cd48af568b39a69c0627bd0c94811d8c1ba476c696236ac713de5` |

The development artifact manifest has SHA-256
`38875da7be6a64bcfd8e10ffa3bdaa10b52909a0ec561af1f66f6da89a5f82f6`
and the seven-target checker log has SHA-256
`0ec156a28d62b7c3c3a554cecd5715e44040aaf8c65d3a63cddf7ee23a1bd8e5`.
The focused Linux differential check exercised 18 boundary cases with
distinct and aliased read-only inputs and 30,000 deterministic random
vectors per ISA. Linux x86-64 ran natively. Linux ARM64 and RISC-V ran
under QEMU. The integrated vectors and scenarios passed on the three Linux
runners and on native macOS ARM64. The integrated log SHA-256 values are
`adf99e0232f1759433978c5a5481080ac0f3556e805f7f944ef785d0499a0ad2`
for Linux and
`2160686f04d2eb57110733445292d3ba01730fa729976323f9028d6ee59360a4`
for macOS ARM64. Windows and macOS x86-64 have linked-artifact evidence
in this development run.

Section 8 checked status still requires official CI statement, kernel and
artifact checks, runtime loader and executable mapping evidence, and the
caller-path and integration checks. The development contract fields share
the scoped leaf theorem. Any additional platform, concurrency and timing
claims need evidence at the corresponding boundary.

## Registered Section 8 development baseline

The registration applies the [shared baseline](../../lean/Proofs/Baseline.lean)
from section 8 of the pinned architecture standard at
`0db3e07f58a9ba89c5b6a46925b179de265ee7e8` to the seven runners built
from `f3862f3819d8560c271b80f29018b490581d7037`. The runner manifest
SHA-256 is `77dccf153c15f9fc0d15538bf32c3edbc73a387dc8edf5c30c6396f7bac2d16a`.
The local recovery requirements and RFC 9002 define the reference
transition. ETHLIB at `c8ebfeda` has no equivalent recovery operation.

| ISA, OS and boundary | Linked entry | Theorem | Expected |
| --- | ---: | --- | --- |
| x86-64 Linux ELF/core | `0x23fb10` | `Quic.CCAcked.X86_64.linux_equal` | [LinuxExpected](../../lean/Expected/QuicCCAckedX86_64Baseline.lean) |
| x86-64 macOS Mach-O/core | `0x1000111e0` | `Quic.CCAcked.X86_64.macos_equal` | [MacosExpected](../../lean/Expected/QuicCCAckedX86_64Baseline.lean) |
| x86-64 Windows PE/core | `0x14001b4d0` | `Quic.CCAcked.X86_64.windows_equal` | [WindowsExpected](../../lean/Expected/QuicCCAckedX86_64Baseline.lean) |
| ARM64 Linux ELF/core | `0x24f820` | `Quic.CCAcked.ARM64.linux_equal` | [LinuxExpected](../../lean/Expected/QuicCCAckedARM64Baseline.lean) |
| ARM64 macOS Mach-O/core | `0x100010540` | `Quic.CCAcked.ARM64.macos_equal` | [MacosExpected](../../lean/Expected/QuicCCAckedARM64Baseline.lean) |
| ARM64 Windows PE/core | `0x140019430` | `Quic.CCAcked.ARM64.windows_equal` | [WindowsExpected](../../lean/Expected/QuicCCAckedARM64Baseline.lean) |
| RV64GC Linux ELF/core | `0x545d0` | `Quic.CCAcked.RISCV64.linux_equal` | [LinuxExpected](../../lean/Expected/QuicCCAckedRISCV64Baseline.lean) |

### Entry and runtime premises

Each runner has one direct incoming call in `quic_on_ack`. The
[linked registration](../../lean/Expected/QuicCCAckedContract.lean)
records the call and the complete first continuation instruction, an
unconditional branch to the caller's ACK loop. The registered entry ties
this continuation to the x86-64 return slot or the link register. The
proof establishes return to that address under the entry premises. All
profiles use the core ABI.

| ISA | Call address relative to entry | Call bytes | First continuation bytes |
| --- | ---: | --- | --- |
| x86-64 | −780 | `e8 07 03 00 00` | `e9 f5 fe ff ff` |
| ARM64 | −708 | `b1 00 00 94` | `ca ff ff 17` |
| RV64GC | −628 | `ef 00 40 27` | `91 b7` |

The caller supplies the aligned and accessible 24-byte state view and
two eight-byte read-only inputs, an ABI-aligned stack and a valid return
state. The state is exclusive and separated from the inputs, leaf code,
call and continuation, and the x86-64 return slot. The inputs may alias.
The caller and scheduler keep the grants valid through return and
exclude conflicting accesses, including physical aliases. The RISC-V
premises require stable user mappings, ordinary RAM and physical
separation from the protected translation and read footprint.

The loader supplies immutable executable bytes at a common slide. The
Linux slide is zero and the moving profiles use 16 KiB alignment on
macOS ARM64 and 4 KiB elsewhere. Both RISC-V returns are four-byte
instructions at offsets 108 and 116. Their fetch granules fit within the
120-byte image. Linker alignment NOPs begin at offset 120 and lie outside
the modeled fetch and symbol extents.

### Results and observations

The leaf reproduces the reference status and entire reference memory and
preserves the ABI frame. Recovery suppression and arithmetic failure
leave memory unchanged. A successful update writes only the window.
The leaf needs no separate output, scratch, allocations or external
work. It makes no calls, sends no actions and publishes no pending
accesses. The x86-64 return reads its eight-byte stack slot. ARM64 and
RISC-V use no stack.

The public agreement covers code and buffer addresses, the x86-64 return
slot address, the congestion-control snapshot, sent timestamp and
acknowledged size. The quotient's 64 conditional subtract decisions
can depend on those public operands. The replay checks equality of
retired instruction and data-address traces when the public inputs agree.
The timing statement fixes the public environment, per-instruction
charge and cost of each observed event. The caller must preserve the
classification when preparing the inputs, invoking the leaf and
handling the designated window and status disclosures.

### Development replay

The [RV64 RAM-grant recheck](quic-cc-acked-rfc.md#rechecked-rv64-ram-grants)
covers this historical three-argument body and the RFC-gated leaf.

The independently sealed [17-file source roster](../../tests/verification/cc-acked-expected-sources.txt)
at `fbac2c4b81f531c2304961458b9fa5633c5aee6c` has archive SHA-256
`62d027d6cc42c82520ce6a4ee6dcdb95c2706105902744ebe5cb1bc9cafdc9a0`.
The compact Expected OLeans were compiled independently of the candidate
with the pinned ISA dependencies.

| Compact Expected archive | SHA-256 |
| --- | --- |
| `arm64-expected.tar.gz` | `0415cb0c87b239f12c35c88ed569b3440d24dea4f4c725c008c4f006346a936c` |
| `x86_64-expected.tar.gz` | `ac92ee773453e324cc1ddc9997f98d4e8260c9f964556efa59109d832302bdd2` |
| `riscv64-expected.tar.gz` | `58c2b945d209bc05de13d4e1825021e79f8ace868589bcc2aaea9f3db4c0c21e` |

The [linked checker](../../tests/verification/check_cc_acked_baseline_linked.py)
checks the whole leaf image, decoded instruction sites and internal
branches, every direct incoming edge and the complete first continuation.
It requires unique RX backing and excludes relocations over the checked
text. The placement manifest SHA-256 is
`e1435c9634a73f5aba27bd023ebd3f7346cb455e8c70fe61cb717afe137820c8`.
The trust inventory includes LLVM 23.1.5, the file-format mapping and
relocation parsers, pinned ISA semantics and fetch models, and Lean 4.29.1.
The RISC-V theorem uses the restricted Sail dispatcher described above.

The replay seal `replay-cbd2e67.json` has SHA-256
`cbd2e6777f324ad69599a34130867ec8d167d8015c4de80cc32eaba8bc449b1b`.
Unpack each compact archive into its ISA directory in `$expected`. Supply
the pinned `Arm64` tree from `put24-arm64-f237434`, the `X86` tree from
`put24-x86-3a1ce9d` without the optional `X86/EthLib` symlink and
`LeanRV64D`, `Sail` and `Sail.olean` from `put24-riscv64-4d891dd`.

```sh
python3 -B -I tests/verification/check_cc_acked_baseline.py \
  --seal "$sealed/replay-cbd2e67.json" \
  --seal-sha256 cbd2e6777f324ad69599a34130867ec8d167d8015c4de80cc32eaba8bc449b1b \
  --expected-source "$sealed/source.tar" --trusted "$expected" --candidate . \
  --runners "$trusted/artifacts-f3862f3/runners.json" --artifact-root "$artifacts" \
  --lean-bin "$lean_bin/lean" --objdump "$llvm_bin/llvm-objdump"
```

All seven registrations passed theorem and Expected provider checks and
definitional type equality. Their transitive axioms are `propext`,
`Quot.sound` and `Classical.choice`. Each ISA passed fresh
`leanchecker` replay of its proof module and imports. The sealed replay log
`quic_cc_acked_baseline/replay-cbd2e67.log` has SHA-256
`bbbc8bffec5de2f3c87d96c3c73ca1c16108ed298c83da2e13eab15cb3862eb1`.

### Runtime vectors

The exact integrated development runners passed 1,843 vectors and 12
scenarios on Linux x86-64 and macOS ARM64 natively and on Linux ARM64 and
RV64GC under QEMU. The independent ACK harness passed 18 boundary cases,
each with distinct and aliased inputs, and 30,000 deterministic random
vectors on each of those profiles. Linux focused execution used the
runner build's `quic.o`. The macOS focused harness called the same
checked 132 ARM64 bytes from a native text section.

| Profile | Runtime log SHA-256 |
| --- | --- |
| Linux x86-64 | `c1729fc82230b7753660d5181c6438c465c26e67c54a862545bbf93ed52ad157` |
| Linux ARM64 | `14099ccf1f1398a992539fdafd0cbbb53158ee1d8b20108100dd0a6772468c00` |
| Linux RV64GC | `26b3cfc89132720b4a1a3b7b8a516cafdd217336c81532b94eae38f8e426b788` |
| macOS ARM64 | `35d9eae300313ee9252339f2238c0450a74c972503ef3f5790b75c67842884b0` |

Windows and macOS x86-64 have static development binding evidence.
Open work includes runtime loader and executable mapping evidence,
proof that the caller establishes the entry conditions and propagates
commits through the enclosing ACK path, hardware timing and other
physical side channels, and official CI.
