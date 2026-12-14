# quic_pto_period verification

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds.

[The function contract](../reference/connections.md#function-quic_pto_period)
uses integer microseconds and the full consecutive PTO count from
[RFC 9002 §6.2.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.1).
Recovery PTO is outside the QUIC functions imported from EthLib at
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The
[local Lean reference](../../lean/Reference/QuicPTOPeriodUncapped.lean) computes the
duration with unbounded arithmetic. The minimum base period is 1,000
microseconds, so any count of 64 or greater exceeds the unsigned 64-bit
duration range.

The theorem `Quic.PTOPeriodUncapped.arithmetic_equal` proves
[the expected arithmetic statement](../../lean/Expected/QuicPTOPeriodUncappedReference.lean)
for all 64-bit input words. It connects the exact formula to the checks for
space validity, variance scaling overflow, addition overflow, count range,
and overflow during backoff scaling. Success writes the exact duration as
an eight-byte little-endian word. Status 2 preserves every byte.

The uncapped reference and proofs use the `QuicPTOPeriodUncapped` modules
and the `Quic.PTOPeriodUncapped` namespace. The original `QuicPTOPeriod`
modules preserve the capped semantics for historical caller proofs.

## Registered development baseline

The proof ID is `equal`. The development runner source is
`a3a2ce1e5357dd892f072f7cb5f49ba41f030b33` with dependency
`6df4597fa0c3584d5eef4f89cbc647797316853d`. The seven-runner manifest
`trusted/artifacts-a3a2ce1/runners.json` has SHA-256
`6abaec2867d23512d7d51179e771cbb59906560b073f0922990bec353e0580f8`.
The [common Expected declaration](../../lean/Expected/QuicPTOPeriodUncappedBaseline.lean)
instantiates `Quic.Baseline.Equal`.

| Profile | Entry | Theorem | Expected |
| --- | ---: | --- | --- |
| Linux x86-64 ELF | `0x23ff50` | `Quic.PTOPeriodUncapped.X86_64.linux_baseline_equal` | [LinuxBaseline](../../lean/Expected/QuicPTOPeriodUncappedX86_64Baseline.lean) |
| macOS x86-64 Mach-O | `0x1000116a0` | `Quic.PTOPeriodUncapped.X86_64.macos_baseline_equal` | [MacosBaseline](../../lean/Expected/QuicPTOPeriodUncappedX86_64Baseline.lean) |
| Windows x86-64 PE | `0x14001b990` | `Quic.PTOPeriodUncapped.X86_64.windows_baseline_equal` | [WindowsBaseline](../../lean/Expected/QuicPTOPeriodUncappedX86_64Baseline.lean) |
| Linux ARM64 ELF | `0x250450` | `Quic.PTOPeriodUncapped.ARM64.linux_baseline_equal` | [LinuxBaseline](../../lean/Expected/QuicPTOPeriodUncappedARM64Baseline.lean) |
| macOS ARM64 Mach-O | `0x100011230` | `Quic.PTOPeriodUncapped.ARM64.macos_baseline_equal` | [MacosBaseline](../../lean/Expected/QuicPTOPeriodUncappedARM64Baseline.lean) |
| Windows ARM64 PE | `0x14001a120` | `Quic.PTOPeriodUncapped.ARM64.windows_baseline_equal` | [WindowsBaseline](../../lean/Expected/QuicPTOPeriodUncappedARM64Baseline.lean) |
| Linux RV64GC ELF | `0x54f70` | `Quic.PTOPeriodUncapped.RISCV64.linux_baseline_equal` | [LinuxBaseline](../../lean/Expected/QuicPTOPeriodUncappedRISCV64Baseline.lean) |

| ISA | Leaf bytes | SHA-256 |
| --- | ---: | --- |
| x86-64 | 108 | `c25c10c967346ce1dd472dde4449b08cca2821d90b8483b90ee2cc93bd149384` |
| ARM64 | 124 | `3951c80aa6510cd7e01f2c360d3d01fc6956726d7ebe4a3858365dc09ff48a98` |
| RV64GC | 100 | `4630f698043106b36f27959225d8be81c816f7c799b79e694285d494e53ecd39` |

### Entry and runtime premises

The loader establishes immutable executable code, direct calls and
continuations at the registered file addresses. Linux ELF uses the fixed
file addresses. Mach-O and PE use a common slide aligned to 16 KiB on
macOS ARM64 and 4 KiB on the other moving profiles. The six incoming calls
belong to `quic_close_timer`, `quic_idle_reset`, `quic_set_loss_timer`
(two), `quic_on_loss_timer`, and `quic_phase_start`. The proof begins at
leaf entry with the continuation in the x86-64 return slot or the target
link register. Caller argument construction and result handling belong
to each caller's proof obligations. Windows uses the library's internal ABI.

Callers establish accessible aligned extents of 2,520 bytes for the
connection and eight bytes for each of the space and output words. They
preserve separation of code, input and output, and the return slot where
applicable. For overlapping invocations the caller and scheduler preserve
the immutable borrowed input and code and exclusive output ownership,
including physical aliases. The runtime keeps mappings and permissions
stable through return. Linux RV64GC also requires the ordinary RAM map,
translation footprint, fetch granules, and the stable probe bytes
`13 00` at offset 100.

### Results and observations

The fetched execution proofs establish reference status and output, exact
return, ABI preservation, and the permitted memory update. They bound the
trace by 29 instructions on ARM64 and 30 on x86-64 and RV64GC. Only x86-64
uses an eight-byte return slot. The leaf performs no nested calls, allocation,
external effects, or queued work.

Branch choices and addresses depend on the five public input words
(space, smoothed RTT, variance, ACK delay and PTO count) and the public
addresses and invocation coordinates. The public trace is independent of the
previous output and unrelated entry-state contents. The permitted accesses
cover the five input words, the output word on success and the x86-64 return
slot. Status and the output word are the declared disclosures. Callers use
the same disclosure policy for argument preparation, scheduling and result
handling. The timing model charges for retired instructions and architectural
events in a fixed public environment. Hardware operand timing, caches and
deployment-wide timing remain outside that model.

### Development replay

A candidate-free source archive at `fa4c1d415bce461647730ad4587c1c143c015b45`
uses the [29-file source roster](../../tests/verification/pto-period-expected-sources.txt).
Its SHA-256 is `786ab3b07dcd9829a5196ad5072fc4b8a5f3a952444ef5ca939169ba20437ae0`.
The replay manifest in `quic_pto_uncapped/seal-fa4c1d4/replay-proposed.json`
has SHA-256 `38d8d912ae0956501f2841d9fdeecc2c59ad58603fe5abe5596d8c3926fbdbec`.
Its artifact placements match the independent measurement
`integration/pto-period-linked-a3a2ce1.json` with SHA-256
`b426a7a43a2b54aa690165e85d74c5d6be480dc9e0eca78e24b15b3f1f9e052d`.

| Expected-only archive | SHA-256 |
| --- | --- |
| `arm64-expected.tar.gz` | `e005f8bdd541da454101d1b5eb2ad70ece40503cea8396d208492fe0a3946f20` |
| `x86_64-expected.tar.gz` | `6c0c28948d4da2bd29d0f8cee273d8cc9e2a6ea841df9bb0c089cd3b4ff8cb8c` |
| `riscv64-expected.tar.gz` | `64a2689b3bd5baf96e9a54a1eef0932b4f40d554f739295cba4d5d665cc4c184` |

To replay with independently mounted inputs, unpack the corresponding
archive into each ISA directory in `$expected`. Supply the pinned `Arm64`
tree from `put24-arm64-f237434`, `X86` tree from `put24-x86-3a1ce9d`
(omit the optional `X86/EthLib` link), and `LeanRV64D`, `Sail`, and
`Sail.olean` from `put24-riscv64-4d891dd`.

```sh
python3 -B -I tests/verification/check_pto_period_baseline.py \
  --seal "$sealed/replay-proposed.json" \
  --seal-sha256 38d8d912ae0956501f2841d9fdeecc2c59ad58603fe5abe5596d8c3926fbdbec \
  --expected-source "$sealed/source.tar" --trusted "$expected" --candidate . \
  --runners "$trusted/artifacts-a3a2ce1/runners.json" --artifact-root "$artifacts" \
  --lean-bin "$lean_bin/lean" --objdump "$llvm_bin/llvm-objdump"
```

The checker verifies the executable mapping, symbol bytes, decoded
instruction roster, direct leaf branches, incoming calls and complete
continuation instructions, and absence of overlapping relocations. It
uses LLVM 23.1.5 and file-format parsers. The pinned ISA semantics,
assembler/linker correspondence, Lean kernel, loader, operating systems
and hardware are in the trust boundary.

Lean 4.29.1 validated all seven theorem providers and their definitional
type equality against the sealed Expected declarations. Each theorem depends
only on `propext`, `Quot.sound`, and `Classical.choice`. All three fresh
`leanchecker` replays passed. The sealed replay log at
`quic_pto_uncapped/seal-fa4c1d4/replay.log` has SHA-256
`9d706cb649e69ff20236476392ecd84f22cfd1fb81023a155017560221a61a59`.

### Runtime vectors

The [focused PTO harness](../../tests/runner/pto_period_linux.c) covers 21
boundary cases and 4,096 deterministic random cases. It checks the full
input and output extents with guard words, including counts 16 and 17, the
last count that fits at the minimum base period, counts of at least 64,
and overflow at each arithmetic step. The arithmetic reference also
passed the focused count and unsigned overflow examples using Lean 4.29.1.

The focused harness passed using the exact development core objects on Linux
x86-64 natively and Linux ARM64 and RV64GC under QEMU. It passed on native
macOS ARM64 using the checked 124-byte leaf image. macOS x86-64 and both
Windows profiles had static artifact checks.
