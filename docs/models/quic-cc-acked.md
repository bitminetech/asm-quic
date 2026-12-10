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
