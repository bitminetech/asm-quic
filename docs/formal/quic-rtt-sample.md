# quic_rtt_sample verification

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds.

The private helper accepts an aligned connection record and pointers to three
eight-byte inputs. It stores the raw sample, initializes the estimator when the
sentinel is present, and otherwise updates the minimum before applying the
ACK-delay gate. The caller supplies zero ACK delay outside Application Data.
Variance uses the old smoothed RTT. The means preserve their single final
integer rounding across the full unsigned 64-bit range.

The [independent Lean transition](../../lean/Reference/QuicRTTSample.lean)
uses unbounded arithmetic and follows [RFC 9002 §§5.2–5.3](https://www.rfc-editor.org/rfc/rfc9002.html#section-5.2),
[Appendix A.7](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.7), and
[verified erratum 7539](https://www.rfc-editor.org/errata/eid7539).

## Lean replay

The three proofs establish the expected fetched trace, reference memory,
return status, architecture-specific register preservation, and termination
bound under their entry premises. They cover initialization and repeated
samples, including both sides of the ACK-delay eligibility gate.

| ISA | Theorem | Image bytes | SHA-256 of independently sealed image |
| --- | --- | ---: | --- |
| x86-64 | `Quic.RTTSample.X86_64.equal` | 239 | `af68ae75a92d40bb363207101a48d5c05b115d30e3178c527592541120ced44b` |
| ARM64 | `Quic.RTTSample.ARM64.equal` | 188 | `6ca1204cf5f3ae6098fd9268af53547bd724112b0fee21e3e4d1b041385cd388` |
| RISC-V | `Quic.RTTSample.RISCV64.equal` | 182 | `729dc77f1c292242559e8dd49e86873bd00f751c6a1b41fb48829c3eacd6ec12` |

Lean 4.29.1 checked each theorem in a fresh replay with externally sealed,
candidate-free expected modules. All three reported only `propext`,
`Classical.choice`, and `Quot.sound`. The candidate-free source archive for
`8dca875` has SHA-256
`24dc470eac35881b7906663704a312f33e3fc5997096f8eb4c023ce9e6ccf84e`.
Its expected-only OLean archive has SHA-256
`3e972288dbcf2e934ff4cfd47f5fb75473461455834fae4bfafa83df9e1c9c2c`.

RISC-V replay uses the pinned Sail decoder and base instruction handlers.
The proof checks decoding at every instruction start and uses the standard
base expansions for compressed instructions. Execution assumes the ordinary
RAM and mapping conditions in the requirements. The scope excludes full
upstream dispatcher correspondence, runtime loader and instruction-cache
state, external wrappers, full `quic_on_ack` execution, and microarchitectural timing.

## Seven linked development runners

The runners were sealed from source `5581d84187a6105ebd5916f4dd79839de115dd85`
with dependency `6df4597fa0c3584d5eef4f89cbc647797316853d`.
The runner manifest SHA-256 is
`257845f773af51d4fb4306a0e18a3f5fcb2098ace10520f665af6a1d7e268a23`.
The [linked checker](../../tests/verification/check_linked_leaf.py) verified
manifest and artifact identity, the sealed bytes in the file-backed executable
mapping, and absence of a relocation overlapping the helper. With
`--caller quic_on_ack` it decoded the displacement from the linked call
instruction itself and checked that the computed target is the helper entry
and the sole direct call site found by the manifest-pinned disassembler.

| Linked profile | Helper entry | Call instruction in `quic_on_ack` |
| --- | --- | --- |
| Linux x86-64 | `0x23e670` | `0x23e62a` |
| Linux ARM64 | `0x24e710` | `0x24e6bc` |
| Linux RISC-V | `0x53a10` | `0x539be` |
| macOS x86-64 | `0x10000fd00` | `0x10000fcba` |
| macOS ARM64 | `0x10000f430` | `0x10000f3dc` |
| Windows x86-64 | `0x140019ff0` | `0x140019faa` |
| Windows ARM64 | `0x140018320` | `0x1400182cc` |

The static checks use linked file addresses. Mach-O relocation inspection
uses the manifest-pinned LLVM objdump dyld tables. Linux x86-64 ran natively
and Linux ARM64 and RISC-V ran under QEMU. Each passed the complete runner
and the direct RTT suite of 13 boundary cases and 4,096 deterministic random
cases. The macOS and Windows results cover static development artifacts.

## Registered Section 8 development baseline

Proof ID `equal` applies to the core ABI in each profile below under
`asm-standard` revision `0db3e07f58a9ba89c5b6a46925b179de265ee7e8`.
The exact development runner source is `89114c88f285a350a1e554b809cc218777e3b0c0`
with dependency `6df4597fa0c3584d5eef4f89cbc647797316853d`.
The seven-runner manifest has SHA-256
`ab8fa0c1aea5f31b2303177eeaef1b0acfcffccc5a41130ac5173e551651720b`.
The reference combines the repository's unsigned integer estimator
requirements with RFC 9002 §§5.2–5.3 and Appendix A.7, including the
variance update order corrected by verified erratum 7539. ETHLIB has no
recovery RTT estimator for this leaf. [RFC 9002](https://www.rfc-editor.org/rfc/rfc9002.html#section-5.2) · [Erratum 7539](https://www.rfc-editor.org/errata/eid7539)

| Profile | Leaf entry | Call in `quic_on_ack` | Return PC | Theorem | Expected |
| --- | ---: | ---: | ---: | --- | --- |
| Linux x86-64 ELF | `0x23f8a0` | `0x23f859` | `0x23f85e` | `Quic.RTTSample.X86_64.linux_equal` | [LinuxExpected](../../lean/Expected/QuicRTTSampleX86_64Baseline.lean) |
| macOS x86-64 Mach-O | `0x100010f70` | `0x100010f29` | `0x100010f2e` | `Quic.RTTSample.X86_64.macos_equal` | [MacosExpected](../../lean/Expected/QuicRTTSampleX86_64Baseline.lean) |
| Windows x86-64 PE | `0x14001b260` | `0x14001b219` | `0x14001b21e` | `Quic.RTTSample.X86_64.windows_equal` | [WindowsExpected](../../lean/Expected/QuicRTTSampleX86_64Baseline.lean) |
| Linux ARM64 ELF | `0x24f5f0` | `0x24f5a4` | `0x24f5a8` | `Quic.RTTSample.ARM64.linux_equal` | [LinuxExpected](../../lean/Expected/QuicRTTSampleARM64Baseline.lean) |
| macOS ARM64 Mach-O | `0x100010310` | `0x1000102c4` | `0x1000102c8` | `Quic.RTTSample.ARM64.macos_equal` | [MacosExpected](../../lean/Expected/QuicRTTSampleARM64Baseline.lean) |
| Windows ARM64 PE | `0x140019200` | `0x1400191b4` | `0x1400191b8` | `Quic.RTTSample.ARM64.windows_equal` | [WindowsExpected](../../lean/Expected/QuicRTTSampleARM64Baseline.lean) |
| Linux RV64GC ELF | `0x543e0` | `0x54392` | `0x54396` | `Quic.RTTSample.RISCV64.linux_equal` | [LinuxExpected](../../lean/Expected/QuicRTTSampleRISCV64Baseline.lean) |

### Entry and runtime premises

The linked invocation premise identifies the actual direct call in
`quic_on_ack` and binds the complete first instruction at the continuation.
The caller supplies that address in the x86-64 return slot or in the
architecture's link register. The proof runs from the leaf entry through
return to that address. The caller is responsible for argument construction,
ACK eligibility and packet-space delay selection, pre-call ACK bookkeeping,
and everything after the leaf returns. [Linked invocation model](../../lean/Expected/QuicRTTSampleContract.lean)

| ISA | Direct call bytes | Full continuation bytes |
| --- | --- | --- |
| x86-64 | `e8 42 00 00 00` | `48 83 7b 10 00` |
| ARM64 | `13 00 00 94` | `69 0a 40 f9` |
| RV64GC | `ef 00 e0 04` | `83 b2 04 01` |

The caller supplies a 2,520-byte writable connection and three 8-byte
read-only words with independent accessible extents and 8-byte alignment.
Read-only inputs may alias. The connection grant excludes the input,
code, call, continuation, and return-slot ranges. The caller provides an
ABI-aligned stack and valid return state. On x86-64 this includes canonical
addresses and a clear direction flag. The caller and scheduler keep these
grants valid and exclude conflicting concurrent accesses until return.

The loader supplies stable executable bytes and permissions with a common
slide. Linux uses the linked virtual addresses. The moving profiles use
16 KiB alignment on macOS ARM64 and 4 KiB alignment on macOS x86-64 and
Windows. On RISC-V, the platform establishes the pinned user-mode feature
and CSR premises. The invocation's fetch, load, and store grants retain
their physical mappings across the protected translation footprint.
The read-only inputs, flags, and delay cap are also protected by this
footprint. The mutable estimator words use their own backing bytes. For
each load of the first timestamp, minimum, smoothed RTT, or variance,
the proof shows that preceding stores preserve all eight bytes of that
word. Stores can change their granted words, including the raw latest RTT.
Sail fetches
four bytes at the final aligned instruction start, offset 180. The last
retired instruction is the two-byte compressed return `82 80`. The
following `13 00` bytes are the upper half of that fetch granule. The linked
check protects all four bytes, with a 182-byte function symbol and a
184-byte protected fetch span.

### Results and observations

The fetched leaf returns status 0 with the exact reference memory and its
ABI frame preserved. It initializes or updates the estimator across all
unsigned 64-bit inputs under the entry premises. Minimum RTT uses the raw
sample. The ACK-delay gate uses the updated minimum, and the variance
uses the old smoothed RTT. Both weighted means round down once. Writes
touch only the five RTT fields, and the first-sample timestamp is written
only when the sentinel is present. The committed update always completes
with status 0. There is no allocation, scratch, callback, outgoing call,
OS operation or pending work. The instruction bounds are 56 on x86-64,
47 on ARM64, and 55 on RISC-V. The x86-64 return slot uses eight stack bytes.
ARM64 and RISC-V use the link register.

The architectural observation records retired PCs and data access addresses
and widths. Public agreement fixes the entry and buffer addresses,
the estimator snapshot, latest sample, supplied delay, handshake confirmation,
and delay cap. It also fixes the x86-64 return slot address. The value at the
timestamp input does not affect the trace. The timing model assigns a fixed
retire charge and a cost per architectural event in a fixed public
environment. This model proves equal costs under public agreement. Physical
instruction timing and microarchitectural effects need separate evidence.
The caller must preserve the public classification when preparing the call,
choosing when to invoke it, and handling the updated RTT fields and status.

### Invocation-anchored development replay

The independent [17-file source roster](../../tests/verification/rtt-sample-expected-sources.txt)
was sealed from `d447df5dfb11180dd73a8f6ed099e93f651c6642` with SHA-256
`7baef17ede9aefc45c0af5afe33f4bcf3b378d5b261867b94a93b19bed3a7a2d`.
The RV64 expected statement uses the invocation-anchored RAM grants.
It covers the complete fetched path to the linked continuation.
The supporting theorem `Quic.RTTSample.RISCV64.mutates_latest` proves
that if a supplied raw sample byte differs from the entry latest RTT byte,
the fetched invocation returns with a changed latest RTT word on either
path. [RV64 requirements](../../lean/Requirements/QuicRTTSampleRISCV64.lean)

| Expected-only archive | SHA-256 |
| --- | --- |
| `arm64-expected.tar.gz` | `15b6c187641a2e396ef601f2f535556b85163d3d41a31a9b4550635551aa0894` |
| `x86_64-expected.tar.gz` | `cbbd847e6e2082ab982c9023b9cf56f0d5b5e3f8eb14992addc03cbf25db7054` |
| `riscv64-expected.tar.gz` | `cb480fe3a509ef255e5b32509a9e0161bb418baaa9ac017437401ee67b42db8e` |

Unpack the archives from `trusted/rtt-sample-replay-d447df5` into the
corresponding ISA subdirectories of `$expected`. Add the pinned ISA
dependencies listed in the earlier replay below, with their contents
checked by the replay manifest. Use the independently mounted checker
and artifacts.

```sh
python3 -B -I tests/verification/check_rtt_sample_baseline.py \
  --seal "$seal/replay-062d234.json" \
  --seal-sha256 062d234add18c0fff0e22cc4b6b38642093a0af1b608c19c5c1f9813e5ca14ad \
  --expected-source "$source/source.tar" --trusted "$expected" --candidate . \
  --runners "$trusted/artifacts-89114c8/runners.json" --artifact-root "$artifacts" \
  --lean-bin "$lean_bin/lean" --objdump "$llvm_bin/llvm-objdump"
```

Here `$seal` points to `trusted/rtt-sample-replay-d447df5` and `$source`
points to `trusted/rtt-sample-baseline-expected-d447df5`.

All seven linked baseline types and the latest RTT mutation type matched
their sealed Expected providers. The only transitive axioms were
`propext`, `Quot.sound`, and `Classical.choice`. All three fresh
`leanchecker` runs and seven linked artifact checks passed. The replay log
`quic_rtt_sample_baseline/grants-replay/sealed-final.dgqkLZ/replay.log`
has SHA-256 `1b476dbdd64fe9ca212edd2bdca85c8e127a5fd16d4f3ee2577a8b1e735b487a`.

### Earlier development replay

The candidate-free [17-file source roster](../../tests/verification/rtt-sample-expected-sources.txt)
was independently sealed from `b24c319290320a0682edefaff824c09fe03d531b` with archive
SHA-256 `9b3f22b6c986c6d4707ab3123ca5c43610af124f2072490e54a1d61ae9ab2634`.
The compact imports include the previously sealed core semantics and
`QuicPut24Contract` for the common profile and slide definitions. The corresponding
semantic sources were compared byte for byte with their prior seals.
The independent replay manifest `replay-dbb0ef0.json` has SHA-256
`dbb0ef00ff88f7b63a71d7eba3008cc2abceacba9f737a00cefaf6ac4b62e83e`.

| Expected-only archive | SHA-256 |
| --- | --- |
| `arm64-expected.tar.gz` | `d0c018ca7df50cafe1a3634c75973d6ae25b1eb0c60192777e28651ecc3d7652` |
| `x86_64-expected.tar.gz` | `71f4907202667357e272b096e98a531e839829d788cff40060d206c07e1f6fa1` |
| `riscv64-expected.tar.gz` | `f70cefd8e5b3ecd7eda192efb16a48b43d5bf29790bf8ec965cf5af9dd56a1c2` |

The seal is in `trusted/rtt-sample-baseline-expected-b24c319` on the
verification server. Unpack the Expected-only archives in the corresponding
ISA subdirectories under `$expected`. Add the pinned `Arm64` tree from
`put24-arm64-f237434`, `X86` tree from `put24-x86-3a1ce9d` (omit the optional
`X86/EthLib` link), and `LeanRV64D`, `Sail`, and `Sail.olean` from
`put24-riscv64-4d891dd`. Use the independently mounted checker and artifacts from the earlier
development record at `cc8f9f3528187e32ef9d26904c963023d5abb98b`.

```sh
python3 -B -I tests/verification/check_rtt_sample_baseline.py \
  --seal "$seal/replay-dbb0ef0.json" \
  --seal-sha256 dbb0ef00ff88f7b63a71d7eba3008cc2abceacba9f737a00cefaf6ac4b62e83e \
  --expected-source "$seal/source.tar" --trusted "$expected" --candidate . \
  --runners "$trusted/artifacts-89114c8/runners.json" --artifact-root "$artifacts" \
  --lean-bin "$lean_bin/lean" --objdump "$llvm_bin/llvm-objdump"
```

The checker binds each runner digest and modeled image to the executable
mapping and verifies the instruction boundaries, internal direct edges,
sole incoming call, continuation bytes and absence of overlapping relocations.
LLVM 23.1.5, the file-format parsers, the pinned ISA semantics, Lean 4.29.1,
and the platform and hardware assumptions are trusted. Runtime loader binding
and the full caller execution remain premises or separate proof obligations.
Official CI and deployment checks are outside this development record.

All seven theorem and Expected providers, exact types, artifact bindings, and
transitive axiom audits passed. The only axiom dependencies are `propext`,
`Quot.sound`, and `Classical.choice`. All three fresh `leanchecker` replays
passed. The sealed replay log
`quic_rtt_sample_baseline/sealed-final.PsGU0P/replay.log`
has SHA-256 `d01c2604d8f838b482dfdc97809dc45cb0e56ba1e16117e0fc6146f2d6719428`.

### Runtime vectors

The exact integrated runners passed 1,843 vectors and 12 protocol scenarios on
native Linux x86-64 and macOS ARM64 and on Linux ARM64 and RV64GC under QEMU
user mode. The direct RTT suite passed 13 boundary and 4,096 deterministic
random cases on the same profiles. Linux used each build's core object via
the test script. macOS ARM64 linked the exact 188-byte symbol image into the
same C harness for a native run. Runtime coverage for macOS x86-64 and
Windows remains open. [C harness](../../tests/runner/rtt_sample_linux.c) · [Linux test script](../../tests/runner/rtt-sample-linux.sh)

| Runtime log | SHA-256 |
| --- | --- |
| Linux x86-64 | `d32e860b008c0e175d839c5f004e3c784e96ef78e03db4a3aed3d16304536869` |
| Linux ARM64 | `f6981f6374132dd5de90da5c4e359042c575307133d74c94392711b688acc488` |
| Linux RV64GC | `375ebb053008cf7f5725e5def54872737173920e783cd7b1781aa296a5162fd4` |
| macOS ARM64 | `85d9e65cb0ab5c3a10e979e6e15e8cade64c21c5985b72a2278fbef92f6184b1` |

The same integrated and direct vectors passed again on those four runtime
profiles with the invocation-anchored proof revision. The rerun logs are in
`quic_rtt_sample_baseline/grants-replay/runtime`.

| Rerun log | SHA-256 |
| --- | --- |
| `rerun-linux-x86_64.log` | `7e16a8f9c6515340cbba5697860f643c6647936457a8eb8734904dc61e44fd0d` |
| `rerun-linux-arm64.log` | `2f2065d778ed8d7a4fc526d97236a1b98091df105aa53ecbc8f811f67b5cf3b9` |
| `rerun-linux-riscv64.log` | `98b2ae0e1c5c56bd9fe252455139d12e01521bc4df5193e33ea708d720264669` |
| `macos-arm64.log` | `bc6998ceb835a080fff1f5e0d9c70157a86a32d425d1cf67ce1bb3ab30c3fe3d` |
