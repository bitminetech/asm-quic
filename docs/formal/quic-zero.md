# Zeroing development proofs

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds. The current registration requires eight direct calls on each ISA.

[`quic_zero`](../reference/node.md#function-quic_zero) reads an aligned
little-endian count word, zeroes exactly that many bytes at the aligned
destination and returns status zero. Every other byte is preserved. The
callers reserve the count word in their frames. Potentially unaligned slices
in DER integer extraction and packet padding are cleared within the caller.

The reference uses `EthLib.Base.packBytes` at ETHLIB commit
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The Lean 4.29.1 compatibility
patch renames two proof lemmas in `xorByteArray_size`. The zeroed-span
postcondition implies the reference byte result for every admitted count.
[Reference](../../lean/Reference/QuicZero.lean)
[Byte proof](../../lean/Proofs/QuicZeroReference.lean)

The x86-64 proof follows the count load, the status instruction, each REP STOSB
write and the saved-return-word read. The ARM64 and RV64GC proofs follow the
eight-byte store loop and the byte tail. The RV64GC proof uses Sail's fetched
compressed and base instruction semantics and checks the physical RAM write
footprint. Execution bounds are `n + 4` x86-64 events, `4*n + 6` ARM64
instructions and `5*n + 6` RV64GC instructions. x86-64 counts REP byte transfers
as separate events. The expected types cover memory, the ABI and architectural
observations through return. Their public traces include the instruction
addresses, the count read, the destination writes and the x86-64 return read.

| ISA | Expected type module | Profiles |
| --- | --- | --- |
| x86-64 | [`Expected.QuicZeroX86Baseline`](../../lean/Expected/QuicZeroX86Baseline.lean) | Linux, Windows, macOS |
| ARM64 | [`Expected.QuicZeroARM64Baseline`](../../lean/Expected/QuicZeroARM64Baseline.lean) | Linux, Windows, macOS |
| RV64GC | [`Expected.QuicZeroRISCV64Baseline`](../../lean/Expected/QuicZeroRISCV64Baseline.lean) | Linux |

## Linked artifacts

The development runners use assembly revision
`e3c5e4346e29d8062236cc3d2e505cfe1c03a5d9`. The independent runner manifest
has SHA-256 `f49131023ebc42b2fc50f9270672aae9bc32adf01f1c41023594aee098a4993b`.
The linked report has SHA-256
`86f1fd02e33b2283755f42036d11eafa52fe9978e8feed9e2c2f33cdaebe8c02`.

| Runner | Linked entry | Incoming direct calls |
| --- | --- | ---: |
| Linux x86-64 | `0x237870` | 12 |
| Windows x86-64 | `0x1400132b0` | 12 |
| macOS x86-64 | `0x100008fc0` | 12 |
| Linux ARM64 | `0x2478b0` | 12 |
| Windows ARM64 | `0x140011540` | 12 |
| macOS ARM64 | `0x100008650` | 12 |
| Linux RV64GC | `0x4da80` | 12 |

The linked verifier checks the exact function bytes, the local branch targets,
the source call roster, every direct incoming call and its continuation,
and the RV64GC fetch padding. It also checks executable mappings and
relocation exclusion for the protected ranges. [Verifier](../../tests/verification/check_zero_linked.py)

The replay builds from independently sealed Expected and model sources,
checks theorem types, declaration providers and axiom closure, rechecks
the proof closure with `leanchecker --fresh`, and matches the symbolic
images, entries and call counts to the linked evidence. It writes seven
development registrations. [Replay driver](../../tests/verification/replay_zero_registration.sh)

```sh
trusted="$workspace/trusted"
python3 tests/verification/check_zero_linked.py \
  "$trusted/artifacts-e3c5e43/runners.json" "$workspace" \
  "$trusted/zero-images-e3c5e43" "$workspace/tools/llvm/bin/llvm-objdump" > "$linked_report"
bash tests/verification/replay_zero_registration.sh \
  "$workspace" "$lean_bin" "$linked_report" "$output"
```

Focused Linux vectors cover the empty range, lengths spanning the word-loop
and tail boundaries, exact zeroed bytes, the surrounding destination bytes,
and preserved count storage. The driver runs against the corresponding
development runner's core object. Pass a QEMU user-mode binary for cross-ISA
replay. The integrated Linux runners use the shared QUIC vector directory.
[Focused vectors](../../tests/runner/zero_linux.c)
[Vector driver](../../tests/runner/zero-linux.sh)

```sh
tests/runner/zero-linux.sh "$isa" \
  "$workspace/artifacts/e3c5e43/linux-$isa/quic.o" "$llvm_bin" "$llvm_objcopy" "${qemu:-}"
```

## Entry and runtime premises

| Assumption | Owner |
| --- | --- |
| The count pointer and destination are eight-byte aligned. The count word is initialized and readable. The destination extent is independently accessible, writable and free of address wraparound. Its exclusive write loan is disjoint from the count word, code, constants and callee stack. | Core caller. |
| Code, call and continuation bytes match the sealed image. The executable base, call site and continuation use the same slide, executable bytes stay stable and address arithmetic does not wrap. | Loader and target runtime. |
| The x86-64 caller passes RDI and RSI, clears DF, and provides its accessible return word with RSP equal to 8 modulo 16. The ARM64 caller passes X0 and X1 with continuation in X30. The RV64GC caller passes A0 and A1 with continuation in RA. Link-register stacks are 16-byte aligned. | Core caller and platform. |
| RV64GC supplies stable executable fetches and translated ordinary RAM accesses, grants covering the count and destination, and physical placement and separation for the destination loan. | Runtime and memory manager. |
| The caller synchronizes access to borrowed regions. Count, addresses, continuation and machine history relevant to the timing model are public. The timing charge is a function of those public architectural events. | Caller and deployer. |

The replay establishes development-level linked equality. Caller precondition
establishment, live-loader identity, hardware timing correspondence and official
pinned CI remain deployment obligations.
