# quic_close_timer verification

The timer takes a connection and a pointer to an aligned, readable 64-bit
clock snapshot in microseconds. It resets the PTO backoff count and calls
`quic_pto_period` in the Application Data packet-number space. The close
deadline is the snapshot plus three PTO periods, saturated to
`2^64 - 2`. An unrepresentable PTO yields that same deadline. The timer
cancels the loss and ping timers with the reserved value `2^64 - 1` and
returns status 0. The [local reference](../../lean/Reference/QuicCloseTimer.lean)
uses [RFC 9000 §10.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-10.2)
and [RFC 9002 §6.2.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.1).
The recovery timer uses the same reference exception as
[`quic_pto_period`](quic-pto-period.md) for the QUIC functions imported from
EthLib at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

## Machine proof

The [x86-64](../../lean/Proofs/QuicCloseTimerX86_64Equal.lean),
[ARM64](../../lean/Proofs/QuicCloseTimerARM64Equal.lean), and
[RISC-V](../../lean/Proofs/QuicCloseTimerRISCV64Equal.lean) providers prove
execution from the first fetched timer instruction to the caller's return
address. They prove the nested call's actual entry state and compose the
checked PTO leaf at the linked target and continuation. Each proof gives
the reference memory result, the return status and stack pointer, the
preserved ABI registers, and the architectural instruction and data-access
trace as a function of the public inputs and addresses. The traces cover
PTO overflow, deadline overflow and the finite result. They include the
routine's stack reads and writes and use at most 59 instructions on
x86-64 and ARM64 and 66 on RISC-V, including the nested call.

The x86-64 and ARM64 statements prove modeled ambient state preservation.
The RISC-V statement proves an architectural register and physical-memory
frame under its ordinary RAM grants. Its frame does not separately state
preservation of auxiliary Sail simulator fields.

The Expected sources and OLeans were independently sealed for each ISA.
The provider modules were replayed against the sealed Expected OLeans and
the pinned ISA models with Lean 4.29.1 at trust level 0. The seven linked
declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
The consolidated audit SHA-256 is
`332eb5f0e9f1c2be3772c51378d19bc3802c851ccdca78f2485a44c38b3abaf3`.

## Linked development runners

The runner source commit was `91d291590efc135e56ef9a0c67edd1b15a5487a8`.
The runner manifest SHA-256 is
`e4d8c8011db5eb57efbe1c9f08259e11b907a07dc4b90d0a962f7a37ab45b85e`.
The [linked checker](../../tests/verification/check_linked_leaf.py) checked
the timer and PTO executable images, direct calls, continuations, and
relocations. The [linked statement](../../lean/Expected/QuicCloseTimerLinked.lean)
uses these addresses with a common load slide.

| Profile | Timer entry | PTO call | Continuation | PTO entry |
| --- | --- | --- | --- | --- |
| Linux x86-64 | `0x23ecc0` | `0x23eceb` | `0x23ecf0` | `0x23eb80` |
| Linux ARM64 | `0x24e990` | `0x24e9b0` | `0x24e9b4` | `0x24e810` |
| Linux RISC-V | `0x538e0` | `0x538f8` | `0x538fc` | `0x53790` |
| macOS x86-64 | `0x100010350` | `0x10001037b` | `0x100010380` | `0x100010210` |
| macOS ARM64 | `0x10000f6b0` | `0x10000f6d0` | `0x10000f6d4` | `0x10000f530` |
| Windows x86-64 | `0x14001a640` | `0x14001a66b` | `0x14001a670` | `0x14001a500` |
| Windows ARM64 | `0x1400185a0` | `0x1400185c0` | `0x1400185c4` | `0x140018420` |

| Timer image | Bytes | SHA-256 |
| --- | ---: | --- |
| x86-64 | 134 | `72904f3e4ae1c3d39347da80461143555df593c4c2a1ec7abf61e8b4da6e41b1` |
| ARM64 | 120 | `9a38fef55b0fa38ba2a0a58b830a7c2cb7e8641d28596629d68bad2b67edb505` |
| RISC-V | 100 | `5c83a20183043167e4713865a3258b6246553391cc56a8795f785978907ee1a4` |

The full Linux runners and [16 focused vectors plus 4,096 deterministic
differential cases](../../tests/runner/close_timer_linux.c) passed on all
three ISAs. The Linux x86-64 runs were native. ARM64 and RISC-V ran under
QEMU. macOS and Windows checks covered the linked images and bindings.

The development proofs assume a loader that preserves the checked images
and relative call binding. Section 8 baseline registration, official-runner
receipt, runtime loader verification, and microarchitectural timing remain
open.
