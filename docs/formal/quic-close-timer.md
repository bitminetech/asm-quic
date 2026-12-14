# quic_close_timer verification

## Current linked proof

The [timer checker](../../tests/verification/check_timer_calls.py) extracts
each registered image and its call sites from the expected Lean module.
The nested PTO call must match the checked callee on the same runner,
including its target, instruction bytes and continuation. The baseline
constructs a bounded execution and proves that repeating the fetched
steps for that instruction count yields the same trace, reference memory
and ABI result.

Both incoming branches are tail transfers. The caller supplies the
inherited return address on the stack or in the link register. Linux
x86-64 uses a short jump from the drain path. Windows and macOS use
a near jump. The [placement definitions](../../lean/Expected/QuicCloseTimerLinked.lean)
give the linked addresses for all seven profiles.

The timer takes a connection and a pointer to an aligned, readable 64-bit
clock snapshot in microseconds. It resets the PTO backoff count and calls
`quic_pto_period` in the Application Data packet-number space. The [arithmetic proof](../../lean/Proofs/QuicCloseTimerArithmetic.lean)
shows the capped and uncapped PTO references agree at count zero. The close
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
checked uncapped PTO leaf at the linked target and continuation. Each proof gives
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


## Historical development runners

The runner source commit was `81f00468a488228a213a9a9c9402c399d1350b00`.
The runner manifest SHA-256 is
`bd7a94b641a31cec1ae3f30073bbcaa065c2d04ea1e7f3cabc81967938597249`.
The [linked checker](../../tests/verification/check_close_timer_baseline_linked.py) checked
both executable images, both incoming calls and continuations, the exact
nested PTO target and continuation, and relocation exclusion. The [linked statement](../../lean/Expected/QuicCloseTimerLinked.lean)
uses these addresses with a common load slide.

| Profile | Timer entry | PTO call | Continuation | PTO entry |
| --- | --- | --- | --- | --- |
| Linux x86-64 | `0x2410c0` | `0x2410eb` | `0x2410f0` | `0x240f90` |
| Linux ARM64 | `0x251700` | `0x251720` | `0x251724` | `0x251580` |
| Linux RISC-V | `0x562f0` | `0x56308` | `0x5630c` | `0x561a0` |
| macOS x86-64 | `0x100012240` | `0x10001226b` | `0x100012270` | `0x100012110` |
| macOS ARM64 | `0x100011e70` | `0x100011e90` | `0x100011e94` | `0x100011cf0` |
| Windows x86-64 | `0x14001c710` | `0x14001c73b` | `0x14001c740` | `0x14001c5e0` |
| Windows ARM64 | `0x14001b120` | `0x14001b140` | `0x14001b144` | `0x14001afa0` |

| Timer image | Bytes | SHA-256 |
| --- | ---: | --- |
| x86-64 | 134 | `88a754a02ef41fb6a9fccf9ae1e413cec6f1f9288a9b7841cef4fa75fdbdd62e` |
| ARM64 | 120 | `9a38fef55b0fa38ba2a0a58b830a7c2cb7e8641d28596629d68bad2b67edb505` |
| RISC-V | 100 | `5c83a20183043167e4713865a3258b6246553391cc56a8795f785978907ee1a4` |
The nested PTO image hashes are
`c25c10c967346ce1dd472dde4449b08cca2821d90b8483b90ee2cc93bd149384` on x86-64,
`3951c80aa6510cd7e01f2c360d3d01fc6956726d7ebe4a3858365dc09ff48a98` on ARM64,
and `4630f698043106b36f27959225d8be81c816f7c799b79e694285d494e53ecd39` on RISC-V.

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
loader premise preserves both code images, the registered incoming branch and
nested call and continuation bytes, and their relative placement under a common page-aligned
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

The [61-file Expected roster](../../tests/verification/close-timer-expected-sources.txt)
was independently sealed at `930eadd4c03b57f395c0f103ac40b56be42069c9`.
The source archive SHA-256 is
`65288c8c616c32119156f4644a92b030782f0b3d76c5206aa3fc11294445338a`.
The replay manifest `proposal.json` has SHA-256
`f4c59daf3c32d683dc9d94feb0d64b1a36c3d5190ebe3544d129b68a639e1b64`.

| Expected-only archive | SHA-256 |
| --- | --- |
| `arm64-expected.tar.gz` | `bf8ae4f4da6e42902c5b0e9505761ca8bafb308326685ddcd6c8b9403d9d0a76` |
| `riscv64-expected.tar.gz` | `dc1d1b63c5221131cdafd0e561d86cf49b2083e444051c1e326f4fe9ae91886d` |
| `x86_64-expected.tar.gz` | `15ebb1f84cd333bcd3c268e908f4b69a154808e2b8941630fedd175fa568bd97` |

Unpack one archive per ISA into the corresponding directory under
`$expected`. Supply the pinned `Arm64` and `EthLib` modules from
`put24-arm64-f237434`, `X86` and `EthLib` from `put24-x86-3a1ce9d`
with the `X86/EthLib` link materialized, and `LeanRV64D`, `Sail`,
`Sail.olean`, and `EthLib` from `put24-riscv64-4d891dd`. Use independently
mounted inputs and the reviewed checker bundle in an offline sandbox.

```sh
python3 -B -I tests/verification/check_close_timer_baseline.py \
  --seal "$sealed/proposal.json" \
  --seal-sha256 f4c59daf3c32d683dc9d94feb0d64b1a36c3d5190ebe3544d129b68a639e1b64 \
  --expected-source "$sealed/source.tar" --expected "$expected" --isa "$isa" --candidate . \
  --runners "$trusted/artifacts-81f0046/runners.json" --artifact-root "$artifacts" \
  --lean-bin "$lean_bin/lean" --objdump "$llvm_bin/llvm-objdump"
```

All seven provider, statement, and axiom checks passed with Lean 4.29.1.
Each theorem depends only on `propext`, `Quot.sound`, and `Classical.choice`.
All three fresh `leanchecker` replays passed. The sealed replay log
`quic_close_timer/uncapped-bound/replay.log` has SHA-256
`636c47f42aba8615c09f6ebfa1d42b75a951fe4bfde92d73553c9d8c74ffd1f8`.
The receipt covers the sealed development runners. Official CI and deployment
binding remain open.

### Runtime vectors

All seven artifact profiles passed
[16 boundary cases and 4,096 deterministic differential cases](../../tests/runner/close_timer_linux.c).
The focused harness used the exact timer and PTO symbol images extracted
from each artifact and kept their relative displacement. It ran natively
on Linux x86-64 and under QEMU on Linux ARM64 and RISC-V. The macOS and
Windows images ran in the same Linux harnesses for their ISAs. The macOS
ARM64 images also passed in a native Mach-O harness. The focused harness
tests the routines under their internal ABI. The native macOS ARM64
focused log SHA-256 is
`df583e997b98960c580cdec6ce49c96667246f39752ae5e4a8d464a5da6e089b`.

| Profile | Focused vector log SHA-256 |
| --- | --- |
| Linux x86-64 | `d6b510981e9a4867639aec5362a89fa54aad709e05eaac8134b227666a72a7a6` |
| Linux ARM64 | `31b9c663034d0671a9a49dbf755ce287a2cc5991df6c86988cb45c111111efbe` |
| Linux RISC-V | `9d1b0a50397b8de4898d1bce6e8795cf2826d842a86535139960151111bd6623` |
| macOS x86-64 | `6b97f83f15155ea8a06148193d2c29fbd5b4aef99a581acc1b7163ae2dd4966d` |
| macOS ARM64 | `2f4959bc7615ab085f9165c61952e6c6b1404771ec83d9821c2ac5a21a58f047` |
| Windows x86-64 | `523c9f1a3c7d405b0500a2537d2ef41d49a4b9e0e9f1876a6e5d3c9650e8998b` |
| Windows ARM64 | `faca72f828ac1bb5c19242976f90d629bf7459e7128de1bff16a949f96eafb79` |

The full runners on all three Linux profiles and native macOS ARM64
returned failure. The `loss` and `key_update_loss` scenario digests differed
from the runner's embedded expectations on all four. The observed digests
were `56344289f48ce1d3` and `5d750587c42ceced` respectively.

| Full runner profile | Log SHA-256 |
| --- | --- |
| Linux x86-64 | `c59354e898de15e75ccba26aa468c95702ab70d11f6860cad9a7963a650121a1` |
| Linux ARM64 and macOS ARM64 | `13edf87468e3a94a4c7d6c6dc6b2a597eeeed0b47270744ea0d3b327762f6c6e` |
| Linux RISC-V | `61e6d6d276a0e7b149ae102f0bc063728324143a2a8e5f5e5bc2047dc69c4ba9` |
