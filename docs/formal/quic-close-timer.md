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
frame under its ordinary RAM grants. Auxiliary Sail simulator fields remain
outside that frame.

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
The [linked checker](../../tests/verification/check_close_timer_baseline_linked.py) checked
both executable images, both incoming calls and continuations, the exact
nested PTO target and continuation, and relocation exclusion. The [linked statement](../../lean/Expected/QuicCloseTimerLinked.lean)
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


## Section 8 development baseline

The [registration](../../lean/Expected/QuicCloseTimerBaseline.lean) supplies
the shared `Quic.Baseline.Equal` fields for the three ISA models. It proves
trace equality for entry states with equal public observations. These
observations include the code and return addresses, the connection, clock
and stack addresses, the clock value and the RTT inputs. It bounds the
recorded accesses by the timer's allowed read and write locations, proves
each access is inside the corresponding byte permissions, and proves the
actual nested entry meets the checked PTO preconditions. The timer's status
is always zero under its entry premises. PTO arithmetic overflow follows the
checked leaf's failure path and the timer still clears the backoff and both
timers, using the last finite deadline.

### Entry and runtime premises

The exact runners contain two immediate callers, `quic_conn_close` and
`quic_conn_drain`. Each registered entry starts after the caller has supplied
the internal ABI frame, clock pointer, and return address. The file-backed
loader premise preserves both code images, the registered incoming call and
continuation bytes, and their relative placement under a common page-aligned
slide. The Linux ELF profiles use fixed placement.

The caller supplies a stable, readable, 8-byte-aligned clock word, initialized
connection timing words, and an aligned scratch frame. The ordinary-RAM
premises provide executable code and disjoint mutable extents with exclusive
access to the affected connection words and temporary frame. The external
connection memory changes are confined to the PTO count and three timer
words. The stack may retain scratch values after return. The RISC-V proof
uses the checked ordinary-RAM mappings and proves the architectural register
and physical-memory frame.

The checked model covers synchronous scalar retirement and the in-process
PTO call. Whole-caller execution, runtime loader verification, hardware
operand timing and cache effects remain outside the development claim.
The model's timing result applies to equal public traces charged by fixed
per-event costs.

### Development replay

The [40-file Expected roster](../../tests/verification/close-timer-expected-sources.txt)
was independently sealed at `52ce61f06b096b6c6c5b70a96ab4054b72754ea2`.
The source archive SHA-256 is
`c418f5fe30826a934e9da2203c361aa58e63432685f6b2021fb37fd01ab9d950`.
The replay manifest `replay-56a59a5.json` has SHA-256
`a8d540695991d6b6ada3143aa19ab04d3a13545d80040b649e7bdd8fe76aa31f`.

| Expected-only archive | SHA-256 |
| --- | --- |
| `arm64-expected.tar.gz` | `291a6c01cfba8d37af2f9bf2f181be218b08ea790f56293f0ac06d0745473b12` |
| `riscv64-expected.tar.gz` | `cf892048b29e7489ba8ba7db7955e122e901ae8add3a257764185cd61ca73911` |
| `x86_64-expected.tar.gz` | `056a144d37537e1b6deb37380e7ae5542b213baff92b527e6b6770f49d8812e2` |

Unpack one archive per ISA into the corresponding directory under
`$expected`. Supply the pinned `Arm64` and `EthLib` modules from
`put24-arm64-f237434`, `X86` and `EthLib` from `put24-x86-3a1ce9d`
with the `X86/EthLib` link materialized, and `LeanRV64D`, `Sail`,
`Sail.olean`, and `EthLib` from `put24-riscv64-4d891dd`. Use independently
mounted inputs and the reviewed checker bundle in an offline sandbox.

```sh
python3 -B -I tests/verification/check_close_timer_baseline.py \
  --seal "$sealed/replay-56a59a5.json" \
  --seal-sha256 a8d540695991d6b6ada3143aa19ab04d3a13545d80040b649e7bdd8fe76aa31f \
  --expected-source "$sealed/source.tar" --expected "$expected" --isa "$isa" --candidate . \
  --runners "$trusted/artifacts-91d2915/runners.json" --artifact-root "$artifacts" \
  --lean-bin "$lean_bin/lean" --objdump "$llvm_bin/llvm-objdump"
```

All seven provider, statement, and axiom checks passed with Lean 4.29.1.
Each theorem depends only on `propext`, `Quot.sound`, and `Classical.choice`.
All three fresh `leanchecker` replays passed. The sealed replay log
`quic_close_timer/registered-inputs.NCcAue/sealed-replay-v2.log` has SHA-256
`d92503d7a43e368d76b8b47d1ae3efb9fe86cd270caa71323a7ab5e5f4d5c55c`.
The receipt covers the sealed development runners. Official CI and deployment
binding remain open.

### Runtime vectors

The full runners passed natively on Linux x86-64 and macOS ARM64. Linux
ARM64 and RISC-V passed under QEMU user mode. All four profiles passed
[16 boundary cases and 4,096 deterministic differential cases](../../tests/runner/close_timer_linux.c).
The Linux tests use the original core objects. The macOS ARM64 focused
test calls the same C harness from a native executable linking the exact
timer and PTO symbol images at their checked relative displacement. The
macOS x86-64 and Windows profiles have static linked checks. Their runtime
tests remain open.

| Profile | Full runner log SHA-256 | Focused vector log SHA-256 |
| --- | --- | --- |
| Linux x86-64 | `6f9bd29fa3c3121779d55124bae9c6d5846ac6e0927ffc8106fd593fda675a15` | `274fcea9a352385e9162b415d199b9d85ba08a131ead7fc0fc7385e24d3ffc54` |
| Linux ARM64 | `fa7e6dbbf4461d4f3343e8f79b755d973175540ad7f63e2743ca56de228f64fa` | `4352a7a5d2f6c11692e0fde95e180ee3d462082cc16cd05ac1f0ac06dd0ec13e` |
| Linux RISC-V | `680623028401965702d4df4288b0fdb0d216017eb2db60809fa073ab8b5b0d50` | `b5a3b144b254f83550cb7b4fa5523c76cf4aded905894b994c413d33c8058552` |
| macOS ARM64 | `fa7e6dbbf4461d4f3343e8f79b755d973175540ad7f63e2743ca56de228f64fa` | `aaf5ea64f19043d75bcc5c6f76934b3a60305829fddcec0f1b87f2063e8291b3` |
