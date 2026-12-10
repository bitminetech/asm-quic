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
The theorem's scope is word arithmetic. Fetched execution, memory footprint,
return and register preservation, and trace and instruction bounds remain
unproved. The assembly's baseline `equal` remains open.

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
