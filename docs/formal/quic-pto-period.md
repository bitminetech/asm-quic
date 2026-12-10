# quic_pto_period verification

The leaf computes the probe timeout in integer microseconds from
[RFC 9002 §6.2.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.1).
It uses the repository's existing cap of 16 backoff doublings. The exact
duration is representable when its unbounded value fits an unsigned 64-bit
word. The function returns status 2 for an unrecognized packet-number space or
an unrepresentable period, preserving the connection, space word and output.
Callers use the last finite timestamp for a PTO deadline that exceeds their
timestamp range.

## Scoped arithmetic proof

The local [Lean reference](../../lean/Reference/QuicPTOPeriod.lean) computes the
duration with unbounded arithmetic. Recovery PTO is outside the QUIC functions
imported from EthLib at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

The theorem `Quic.PTOPeriod.arithmetic_equal` proves the
[expected arithmetic statement](../../lean/Expected/QuicPTOPeriodReference.lean)
for every set of unsigned 64-bit timing words. Its checked calculation covers
the packet-number space test, variance shift overflow, both checked sums, and
backoff shift overflow. The result is the reference status and optional word.

Lean 4.29.1 checked the theorem against externally sealed, candidate-free Lean
definitions from `4cd574ec90bb2696cc132b6d772a9b9a6d590845`. The SHA-256 of the
candidate-free source archive is
`621dfdfc3cc2bb1db5971c301c9ca693796d32d58bf82a3499d181f328962427`.
The expected-only OLean archive has SHA-256
`455b91d71ab1026bc83d1e39d0623764c514d01dd5ad17124bec5d9749da2df9`.
The fresh replay reported only `propext`, `Classical.choice`, and `Quot.sound`.
## Fetched execution for an unknown packet-number space

Each core theorem proves the five-instruction rejection trace for every
packet-number space word greater than 2. The leaf reads that word, returns
status 2, preserves memory and the required registers, and returns to the
caller's address. The x86-64 trace includes the return-address stack read.
The branch reads no connection data or output bytes.

| ISA | Theorem | Candidate-free source archive SHA-256 | Expected-only OLean archive SHA-256 |
| --- | --- | --- | --- |
| x86-64 | [`Quic.PTOPeriod.X86_64.invalid_space_equal`](../../lean/Expected/QuicPTOPeriodX86_64Invalid.lean) | `8d391e1b8835a7d30d79aedd3d9a80c574fb0d5dbd21371ed0bccabf4029436d` | `954b912b5581bdfc4b0644d7c8ccf71d3008314224e7f0195f8854befbe3b8de` |
| ARM64 | [`Quic.PTOPeriod.ARM64.invalid_space_equal`](../../lean/Expected/QuicPTOPeriodARM64Invalid.lean) | `840ffdb3ab54d40b1c98ae7f1f6d26a5f4b8e29c12ecec4357017519586b84ee` | `a02add27358796458752d9a3f549578d6d637c03e429c2dae527e57b46ae7a7e` |
| RISC-V | [`Quic.PTOPeriod.RISCV64.invalid_space_equal`](../../lean/Expected/QuicPTOPeriodRISCV64Invalid.lean) | `caf5d1f4d0026eb3ab5714e740c8051123e15ffbfc9e11cfb73c7070fe52ffa2` | `eaa551b76197e1d3b7345073290c6c04119eccafe4acc08ea76f3949e3bc6e27` |

The sealed models' image literals matched the three independently extracted
images. The ARM64 theorem uses the pinned decoder. The x86-64 theorem uses a
decoder for the five encodings on the rejection path and the pinned x86-64
execution model. The RISC-V theorem uses the pinned Sail decoder and base
handlers, with standard compressed instruction expansions and the ordinary RAM
and mapping premises in the model. The replays each type-checked against the
independently sealed expected modules and reported only `propext`,
`Classical.choice`, and `Quot.sound`.

## Fetched ARM64 success

[The expected success statement](../../lean/Expected/QuicPTOPeriodARM64Success.lean)
covers every call with a representable reference outcome, including both ACK
delay routes. The theorem `Quic.PTOPeriod.ARM64.success_equal` proves that the
fetched instructions read the required public values, write the reference
period to the output word, preserve other memory and the required registers,
and complete with status 0. The trace is fixed by the public packet-number
space and buffer addresses, with at most 29 instructions.

The expected sources were sealed from `f69c259091e9431879fc1571374669fb52a0af25`
with SHA-256 `90dcfe4a2042904ecf58463fcc1ae36ad639531fac5f832b2bc0608b38f16f22`.
The expected-only OLean archive SHA-256 is
`49bf3b9533ee750d7f31bc4f3b72c92d2d2550e3a1cf709f6ff5556ad0a7772e`.
Fresh Lean 4.29.1 replay checked the candidate against these imports and
reported only `propext`, `Classical.choice` and `Quot.sound`.

## Fetched ARM64 overflow rejection

[The expected overflow statement](../../lean/Expected/QuicPTOPeriodARM64Overflow.lean)
covers every valid packet space for which the reference returns status 2.
`Quic.PTOPeriod.ARM64.overflow_equal` proves the exact public trace through
the first overflowing operation, covering the variance shift, smoothed RTT
addition, Application Data ACK delay addition, and final backoff shift.
Every rejection preserves all memory and the required registers, returns
normally with status 2, and executes at most 29 instructions.

The expected sources were sealed from `25504bf55c47c10285804ddf5b2eddad6a6f034c`
with SHA-256 `91cef1fe521926d5b4a40ffe84df83a66d1d46775e8387e98208e8b4f6ccb08a`.
The expected-only OLean archive SHA-256 is
`934636f11dafb6704681ebd7c78b150bdb540c11d184544d78b3c45f5080dc40`.
Fresh Lean 4.29.1 replay checked both ARM64 arithmetic execution statements
against these imports and reported only `propext`, `Classical.choice` and
`Quot.sound`.

## Fetched x86-64 variance overflow

[The expected variance statement](../../lean/Expected/QuicPTOPeriodX86_64Variance.lean)
covers every valid packet-number space with a variance word whose
multiplication by four overflows. The nine fetched instructions read the
space word and connection variance and return normally with status 2,
preserving memory and the required registers. The return-address stack read
is included in the public trace.

The expected sources were sealed from `c137b50a3bba9a76a1dba89b09ea986dd03b827c`
with SHA-256 `820a08e10ebd8d0219db0acb064d73d7ff12e5f59428d72e7eeec02a5df9d4c0`.
The expected-only OLean archive SHA-256 is
`26aa8a6ce61b700ec20ec555bf04ade747e307352201b717c6aec5c07012b012`.
Fresh Lean 4.29.1 replay checked `Quic.PTOPeriod.X86_64.variance_overflow_equal`
against these imports and reported only `propext`, `Classical.choice` and
`Quot.sound`.

## Fetched x86-64 execution after the variance check

[The remaining x86-64 statement](../../lean/Expected/QuicPTOPeriodX86_64Remaining.lean)
covers every valid packet-number space where variance scaling fits.
`Quic.PTOPeriod.X86_64.remaining_equal` proves success or rejection by
the smoothed RTT addition, Application Data ACK delay addition, or final
backoff shift. It proves reference memory, reference status, the normal
return, preservation of required registers, and the exact public trace
with a 30-instruction bound. The output write on success preserves the
return-address slot and the executable bytes.

The expected sources were sealed from `4bdb4b0b3dd8b0c1362162a4deec37ae80a9bb5a`
with SHA-256 `6af05a91da656b0638ba92890cb0e2d8d469c2f62c6a02a9b37675a93367a883`.
The expected-only OLean archive SHA-256 is
`f5bcdcac9b179182c40d5a305987cffc362a39044d929237e8f33365bffa0db8`.
Fresh Lean 4.29.1 replay checked both x86-64 arithmetic execution statements
against these imports and reported only `propext`, `Classical.choice` and
`Quot.sound`.

## Fetched RISC-V variance overflow

[The RISC-V variance statement](../../lean/Expected/QuicPTOPeriodRISCV64Variance.lean)
covers every valid space whose variance multiplication by four overflows.
`Quic.PTOPeriod.RISCV64.variance_overflow_equal` proves the nine pinned
Sail-fetched instructions, including the actual variance read and
compressed branch. The failure returns status 2, leaves memory intact,
and preserves the required registers.

The expected sources were sealed from `1bb9666b10fbc88f48aaa7c116ee06bf6485af3b`
with SHA-256 `21f93b330280b66ff868f3b5878f5a0108fe50af09148a0eef0bde593ade8f08`.
The expected-only OLean archive SHA-256 is
`0726a231d1f71cf6f4e6778ae1cad2223c6be90ce268fad5e6b1c21eb8b765fb`.
Fresh Lean 4.29.1 replay type-checked the theorem against these imports and
reported only `propext`, `Classical.choice` and `Quot.sound`.

## Fetched RISC-V execution after the variance check

[The remaining RISC-V statement](../../lean/Expected/QuicPTOPeriodRISCV64Remaining.lean)
covers every valid packet-number space whose variance scaling fits.
`Quic.PTOPeriod.RISCV64.remaining_equal` proves the exact public trace
through each success or rejection route, with a 30-instruction bound.
The proof specifies the output patch and normal return, and proves
preservation of the required registers. The ordinary RAM platform
premises identify the physical output word and separate it from the
physical footprint of the translation state and scoped code/input reads.

The expected sources were sealed from `7615ba12bd81ee4f1b7a1e23ce654984030c8dc6`
with SHA-256 `aced11baf472ec38a0ddf12b3bdab909a7ac6c1e57a2daeebbdb434644376796`.
The expected-only OLean archive SHA-256 is
`98459250c4185e44fb124e47a7369f040acfd70b692390e0c79fa4a92b1ab44a`.
Fresh Lean 4.29.1 replay rebuilt the RAM proofs, checked both RISC-V
arithmetic execution statements against these imports, and reported only
`propext`, `Classical.choice` and `Quot.sound`.

## Whole-leaf and linked-call equality

The [ARM64](../../lean/Expected/QuicPTOPeriodARM64Equal.lean),
[x86-64](../../lean/Expected/QuicPTOPeriodX86_64Equal.lean), and
[RISC-V](../../lean/Expected/QuicPTOPeriodRISCV64Equal.lean) `equal`
theorems each use one fetched execution relation and cover every packet-number
space and arithmetic outcome under their entry assumptions. They prove
reference status and output, exact return to the caller, ABI preservation,
the permitted memory update, and the bounded architectural trace.
The public-trace theorems fix the input words and public addresses and
show that other entry-state contents cannot change the architectural
trace. The access theorems bound its data accesses to the space word,
the four permitted connection words, the output word on success, and the
x86-64 return slot.

The seven profile theorems use the
[linked invocation model](../../lean/Expected/QuicPTOPeriodLinked.lean).
It pins each leaf entry, direct call address, and continuation to the
artifact coordinates below. The exact leaf bytes, call decoding, and
relocation check come from the linked checker. The Lean invocation theorem
uses a loader premise preserving that binding and models the leaf from
entry through return.

The candidate-free sources were independently sealed from
`91774a0806354b037efde9211f10d663681ead3f` with SHA-256
`26ec7105439e50d4cd676e1361324bfe02c4406bfb4f4901080c452615f2d7d0`.
The independently sealed Expected OLean archive has SHA-256
`9419e380652dfa5eedd82246acd762f286484dc83a97d943ef52e11b777c3181`.

A fresh Lean 4.29.1 replay at trust level 0 rebuilt the proof modules
against those imports and type-checked the three leaf theorems and all
seven profile theorems. The 17 audited declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

Section 8 baseline registration, whole-caller execution, runtime loader
verification, and microarchitectural timing remain open.

## Seven linked development runners

The runners were sealed from source `8f19aa203b1d8e37b680c42f8eeb3cbe7133fc8a`
with dependency `6df4597fa0c3584d5eef4f89cbc647797316853d`. The runner manifest
SHA-256 is `566b686e18571391fff5876297143ff251bd96d4c905c5e27cf3fd98344c3631`.

The [linked checker](../../tests/verification/check_linked_leaf.py) verified
manifest and artifact identity, the separately captured image in the
file-backed executable mapping, and absence of an overlapping relocation.
It decoded the linked displacement at each of six direct call sites. Every
decoded displacement targets the leaf entry, and the manifest-pinned
disassembler found exactly the six declared call sites.

| Profile | Leaf entry | Close | Idle | Key phase | Set loss timer | On loss timer |
| --- | --- | --- | --- | --- | --- | --- |
| Linux x86-64 | `0x23eb70` | `0x23ecd0` | `0x23eebd` | `0x2450a3` | `0x23fbeb`, `0x23fc55` | `0x23fd41` |
| Linux ARM64 | `0x24e820` | `0x24e9d4` | `0x24ebc0` | `0x2550c8` | `0x24f950`, `0x24f9c0` | `0x24fac8` |
| Linux RISC-V | `0x53780` | `0x538fe` | `0x53ac2` | `0x58f0e` | `0x5470a`, `0x5475a` | `0x54826` |
| macOS x86-64 | `0x1000101c0` | `0x100010320` | `0x10001050d` | `0x1000166f3` | `0x10001123b`, `0x1000112a5` | `0x100011391` |
| macOS ARM64 | `0x10000f500` | `0x10000f6b4` | `0x10000f8a0` | `0x100015da8` | `0x100010630`, `0x1000106a0` | `0x1000107a8` |
| Windows x86-64 | `0x14001a4b0` | `0x14001a610` | `0x14001a7fd` | `0x1400209e3` | `0x14001b52b`, `0x14001b595` | `0x14001b681` |
| Windows ARM64 | `0x1400183f0` | `0x1400185a4` | `0x140018790` | `0x14001ec98` | `0x140019520`, `0x140019590` | `0x140019698` |

| Image | Bytes | SHA-256 |
| --- | ---: | --- |
| x86-64 | 115 | `f4799d576993be3f8b17e844e0950c1af1776fa4d8e7441c6c07361418561e66` |
| ARM64 | 124 | `49fe0c17af9004dadedbf9a8412b190cab1838333a3b0be1e66dd4f4045e07c2` |
| RISC-V | 100 | `bcbffa69d3eb2edc76747f79ea4b6dcfd15010f34babfacc898966d808e9daad` |

The linked checks use file addresses and assume a loader preserving the
checked bytes and binding. Linux x86-64 passed the full runner natively.
Linux ARM64 and RISC-V passed the full runner under QEMU. Each Linux profile
also passed [16 boundary cases and 4,096 deterministic random cases](../../tests/runner/pto_period_linux.c)
against its build's core object. macOS and Windows were checked statically.
