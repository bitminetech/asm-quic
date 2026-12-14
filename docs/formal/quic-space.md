# `quic_space` verification

## Contract

The [connection contract](../reference/connections.md#function-quic_space)
uses two pointers to eight-byte little-endian words. The input selects
Initial (0), Handshake (1) or Application Data (2). The leaf returns zero
and writes a connection-relative offset of 344, 840 or 1336 respectively.
The caller adds that offset to the base of its live connection slot.
[RFC 9002 §4.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-4.1)
defines the recovery spaces. The repository layout fixes the base and stride
in [state.inc](../../include/state.inc). The pinned ETHLIB QUIC source
covers packet number handling within a space. The
[Lean recovery reference](../../lean/Reference/QuicSpace.lean) combines the
RFC categories with the repository's connection layout.

| ISA | Core profiles | Expected statement | Proof |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [QuicSpaceX86](../../lean/Expected/QuicSpaceX86.lean) | [QuicSpaceX86](../../lean/Proofs/QuicSpaceX86.lean) |
| ARM64 | Linux, Windows, macOS | [QuicSpaceARM64](../../lean/Expected/QuicSpaceARM64.lean) | [QuicSpaceARM64](../../lean/Proofs/QuicSpaceARM64.lean) |
| RV64GC | Linux | [QuicSpaceRV](../../lean/Expected/QuicSpaceRV.lean) | [QuicSpaceRV](../../lean/Proofs/QuicSpaceRV.lean) |

The [shared expected statement](../../lean/Expected/QuicSpaceContract.lean)
covers exact output and status, input and frame preservation, defined
retirement, return location, ABI preservation, memory access bounds and
the architectural trace. The leaf performs one eight-byte input load and
one eight-byte output store. The x86-64 return also reads the eight-byte
return slot and advances RSP by eight. There are no allocations, pending
operations, callbacks or OS calls. The rollback implication is vacuous on
the admitted domain because every admitted execution returns zero.

## Entry and platform premises

- The caller supplies the two aligned, disjoint, independently valid
  eight-byte regions with read and write permissions and keeps the index
  live and immutable. It exclusively lends the output for the leaf's
  duration. For RV64GC the ordinary RAM and stable translation contracts
  cover physical aliases, including disjointness from protected input,
  executable bytes and translation structures.
- The caller uses the repository's core register convention on all three
  object formats. On x86-64, DF starts clear, RSP is 8 modulo 16 and the
  readable stack word holds the canonical continuation. On ARM64 and
  RV64GC the stack is 16-byte aligned and the continuation is held in LR
  or ra.
- ELF uses the linked addresses. PE and Mach-O admit a common page-aligned
  slide without wrap. The leaf and the selected complete direct call and
  first continuation instruction are correctly mapped and executable.
  The output is disjoint from the leaf, call, continuation and any
  stack return slot used by the leaf.
- The scope uses ARM64 fetch and decode, an independent LLVM disassembly
  matched to the scoped x86-64 decoder and ISA model, and RV64GC fetch and
  decode with a restricted Sail instruction dispatcher. The compressed
  RV64GC forms dispatch to the corresponding Sail load, store, immediate
  and link-return operations. Its multiply uses Sail's integer multiply
  semantics. The RV64GC premise includes user privilege, the pinned ISA
  configuration and ordinary RAM with stable translation.
- The result covers one invocation of the leaf up to return. The loader
  establishes the executable runtime mapping, and the enclosing caller
  establishes the entry premises and consumes the output within its
  connection slot.

## Architectural trace and timing

The x86-64 leaf retires six instructions. The ARM64 and RV64GC leaves
retire seven each. The RV64GC leaf occupies 20 bytes. Its aligned fetch
granules and halfword fetches all fit within that extent, including the
fetch at offset 16 for the final compressed return sequence.

The profile, linked invocation coordinates, argument addresses, stack
and continuation are public in the trace model. The result word and
status are permitted disclosures. The retired PCs, fetched and accessed
addresses, access widths and instruction counts depend only on the
public coordinates, including when different valid indices produce
different offsets. The cost equation is conditional on the modeled
public-event costs. Hardware latency, speculation and cache behavior
remain outside this result.

## Registered Section 8 baseline

The `equal` proof uses namespaces `Quic.Space.X86_64`,
`Quic.Space.ARM64` and `Quic.Space.RISCV64` in the linked modules above.
Within each namespace `linux_equal` has statement `LinuxExpected`.
The x86-64 and ARM64 namespaces additionally bind `windows_equal` to
`WindowsExpected` and `macos_equal` to `MacosExpected`.

The [current image definitions](../../lean/Expected/QuicSpaceImages.lean)
record 23 direct calls per target, including both paths from `quic_on_ack`.
The [linked checker](../../tests/verification/check_space_linked.py)
reconstructs the offsets, encoded calls and complete first continuation
instructions from the current artifact. CI checks their equality with the
Lean definitions and the leaf address and bytes on each target. This binding
also checks executable mappings, relocations and the x86-64 decoding map.
The time and address claims use the platform and caller premises above.

## Historical linked builds and runtime evidence

The [linked checker](../../tests/verification/check_space_linked.py)
used development assembly commit `47b596923ef6bf136e0a09ae2b6845a770a0a670`
and runner manifest SHA-256
`5666039649970fc9264d1d66b3b736940f4b3e7a62e7ad4c46490fe38a2e7150`.
It checked the file-backed executable bytes and relocation separation
for the leaf, all 23 direct calls and their complete first continuation
instructions in each linked runner. The generated Lean comparisons
matched all three fields of every linked call record, all seven entry
addresses and all seven leaf byte arrays in
[QuicSpaceImages](../../lean/Expected/QuicSpaceImages.lean).

| Profile | Linked entry | Direct calls | Integrated runner |
|---|---:|---:|---|
| Linux x86-64 | `0x23ea60` | 23 | Pass, native |
| Linux ARM64 | `0x24e6a0` | 23 | Pass, QEMU |
| Linux RV64GC | `0x53650` | 23 | Pass, QEMU |
| Windows x86-64 | `0x14001a3e0` | 23 | Runtime unavailable |
| Windows ARM64 | `0x1400182b0` | 23 | Runtime unavailable |
| macOS x86-64 | `0x1000100f0` | 23 | Runtime unavailable |
| macOS ARM64 | `0x10000f3c0` | 23 | Pass, native |

Every runnable profile passed 32 reported checks from the existing
vector, scenario and ABI runs. The runtime evidence is integrated test
coverage. The static call roster covers all 23 sites without a claim
that each site executed in those runs. The
[x86-64 LLVM binding](../../tests/verification/space-x86_64-llvm23.json)
records the six disassembled instructions and the reviewed Lean
constructor correspondence.

## Historical replay inputs

The independently frozen candidate-free source closure at
`352057c7c6a29a42ec3b2519ea9d229baa25196b` has SHA-256
`c3aa68fe99d08ff832ae7868ef83952e50dfde631c6267a0a3fb33700fb3a665`.
Lean 4.29.1 compiled the Expected modules against the pinned Put24 ISA
model roots and exact ETHLIB ByteOrder source where imported.

| ISA | Sealed Expected-only archive SHA-256 |
|---|---|
| ARM64 | `1967a0c3a589a60a0131cd19007e66a62999f455917022ff864fa4f4aa8640e1` |
| x86-64 | `c1f958e7857f3951529a2f97fa2023af04b744e722a69aecb3d10c941030d118` |
| RV64GC | `3387044b3f8912b5e7fa6ab55a61e2c1321490cf33457f0cc0e3a090f5f57ccb` |

The [development replay driver](../../tests/verification/check_space_baseline.py)
uses the compact archives from `trusted/space-final-expected-352057c`,
the sealed assembly images, the exact development runners and the
read-only model imports from the [Put24 ISA roots](quic-put24.md).
Use a reviewed checkout separate from the candidate on the offline
verification host. Repeat for `arm64`, `x86_64` and `riscv64`.

```sh
python3 -B "$reviewed/tests/verification/check_space_baseline.py" \
  --isa "$isa" --root "$artifact_root" --candidate "$candidate" \
  --lean-bin "$lean_bin" --objdump "$objdump"
```

All seven theorem statements matched the sealed Expected definitions.
Each axiom audit reported only `propext`, `Quot.sound` and
`Classical.choice`. Fresh kernel replay passed on all three ISA modules.
The placement report SHA-256 is
`124b36b7afa084fee9d1130f0fa8131c9345cbe226d38cfa27697dbe637bffc3`.

The historical runs supply no proof cells. CI uses the registered statements and the current linked build.
