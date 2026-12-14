# quic_append_in verification

The [incoming append contract](../reference/tls.md#function-quic_append_in)
takes an aligned transcript pointer, an eight-byte-aligned source-window base
and an aligned 16-byte input descriptor. The descriptor contains the
header-inclusive byte count followed by the offset to the wire header.
The readable source extent is supplied by the caller independently of the
count and must contain the complete offset message.

The six calls in `quic_tls_message` marshal these arguments and translate
status 1 to `TLS_ERR + ALERT_INTERNAL`. The dispatcher validates framing
and ordering and prepares the synthetic `message_hash` prefix for retries.
The proof starts with the resulting arguments and ends on the first return
to the instruction after the original call.

## Registered statements

| ISA | Profiles | Expected statements | Proofs |
|---|---|---|---|
| ARM64 | Linux, macOS, Windows | [LinuxExpected, MacosExpected, WindowsExpected](../../lean/Expected/QuicAppendInARM64.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicAppendInARM64.lean) |
| x86-64 | Linux, macOS, Windows | [LinuxExpected, MacosExpected, WindowsExpected](../../lean/Expected/QuicAppendInX86_64.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicAppendInX86_64.lean) |
| RV64 | Linux | [LinuxExpected](../../lean/Expected/QuicAppendInRISCV64.lean) | [linux_equal](../../lean/Proofs/QuicAppendInRISCV64.lean) |

The [shared requirements](../../lean/Expected/QuicAppendInBaseline.lean)
instantiate [Baseline.Equal](../../lean/Proofs/Baseline.lean). The ISA
models fetch and execute the wrapper's direct tail branch. It preserves the
arguments, stack and original continuation and establishes entry to the
[linked aligned callee](quic-tls-append.md) on the same profile. The
first-return trace includes the wrapper branch, the callee's descriptor read,
the body and the return.

The proofs cover the result and capacity status, rollback, register and memory
frames, stack use, termination, safe instruction and data addresses, borrowing
and public observations. The instruction bounds are 17 plus four per message
byte on ARM64, 16 plus six per byte on x86-64, and 17 plus six per byte on RV64.
The x86-64 stack footprint is the original eight-byte return address.

The [reference](../../lean/Reference/QuicAppendIn.lean) splits the wire
message into its four-byte header and body and preserves both in the
transcript. The [ETHLIB agreement](../../lean/Proofs/QuicAppendInReference.lean)
uses the bounded TLS append agreement at ETHLIB commit
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` for ordinary and retry paths
prepared by the dispatcher.

The caller supplies readable stable input and executable bytes, an exclusive
transcript borrow, and a mapped executable continuation under the common
core ABI. The transcript is disjoint from the input window, descriptor, code
and return stack. RV64 fetches and reads use the live guest RAM view. The
callee's scoped grants are anchored to the entry guest and require agreement
on the protected physical footprint and on controls other than PC, nextPC
and scratch registers x5–x7 and x10–x17. The environment supplies mapping
permissions and excludes output aliases.

The public controls include the linked code and continuation addresses,
argument and stack addresses, source extent and offset, and both counts.
Payload bytes are secret. Observations record instruction and access
addresses and widths. The permitted disclosure is the status and the
transfer into the owned transcript. The timing result uses the ordinary
instruction cost model. The caller controls preparation, invocation and use
of the result.

## Linked code and inherited returns

The [linked coordinates](../../lean/Expected/QuicAppendInLinked.lean) bind
each direct call from `quic_tls_message`, the wrapper jump and the aligned
`quic_tls_append` entry. The [binding check](../../tests/verification/check_buffer_leaves.py)
matches all six inherited return sites against the leaf evidence from the
same linked runner. It also checks the separate call from `quic_crypto_out`.
The leaf proof includes the descriptor offset prefix.

## Historical development evidence

The following records describe the earlier build at
`990577e03d11a868abdfbbe385223a014e98e429`.

| Artifact | SHA-256 |
|---|---|
| Independent reference `trusted/append-in-reference-554884c/source.tar` | `caed7627a2352bff92df2b7ed6f895690b66c77f14dae52c011426e1f661e2d4` |
| Independent wrapper expectations `trusted/append-in-aligned-638c6f6/source.tar` | `6cc035ed94c87b5ba5ef37f4e1af68a449e656872cc06fb93a98d9f255353533` |
| Independent callee expectations `trusted/tls-append-aligned-9235c57/source.tar` | `6f01bfb03a470ceb5f9ff93c6c0787f45e4051ef199b661831c3f2f1d9ff8384` |
| Compatible ETHLIB source closure `trusted/tls-append-ethlib-c8ebfed/source.tar` | `14c8a5523ebaff0dbb5701c357611ede83e1b2ce20cfc119075d35c2664c4aff` |
| Runner manifest `trusted/artifacts-990577e/runners.json` | `41f6cd20ffcbbd8b55d339b35eb5aa1a71aee6944c080b66e44f51fe89db8fe2` |
| Linked audit `integration/quic-append-in-linked-990577e.json` | `71d11381830d3803f406f6e73c8990fcc5fb30fd2958b851c433a7c9f0dcae3e` |
| Runtime log `integration/append-in-focused-990577e/quic_append_in.log` | `d9d2198ea58aeeec575f355d90825ecf8af32588faa843728181910bdd9b9c4e` |

| ISA | Tail branch bytes | SHA-256 |
|---|---:|---|
| ARM64 | 4 | `38ca5119806363cfb6c0cc88bf7d3e8cdb222e546dc82bd667670a16b1bfb461` |
| x86-64 | 5 | `a4575bb541a9ec9e028c49c3323cdb537c002da6539b5e22cbadaa14bb935a7f` |
| RV64 | 4 | `cfc3e56014e456277eaa964b38ac2135f991193d4bbbe026d45a74447d83f1e9` |

The compatible ETHLIB closure uses the proof-only substitutions documented
in the [TLS append replay](quic-tls-append.md#sealed-inputs-and-replay).
Run the [scoped replay](../../tests/verification/replay_append_in_scoped.sh)
with Lean 4.29.1, the independent evidence root and a fresh output path.

```sh
tests/verification/replay_append_in_scoped.sh "$evidence" "$lean_bin" "$output"
```

The replay builds the sealed reference and Expected modules from source
before compiling the candidate proofs. It checks exact wrapper and callee
theorem types and axioms with `CheckScoped` and replays the transitive proof
dependencies with `leanchecker --fresh`. The [linked checker](../../tests/verification/check_append_in_linked.py)
checks both complete images, all six caller setup sequences and continuations,
the direct callee call, the tail target and mapped or relocated ranges.
The load contract relies on the standard OS loader. The pinned LLVM
objdump and executable-format parsers are trusted for extraction and mapping.

The fresh replay at
`48d25efd9cf5c2836dec4230fb481a2b97ab21d6` passed on all seven profiles,
including their aligned callee theorems and the ETHLIB agreement. The kernel
audit found only `propext`, `Quot.sound` and `Classical.choice`.
The replay log `quic-append-in-aligned-agent/fresh-seven.log` has SHA-256
`cbcc4a0970b8997e44bb991f035787a068a6c5a5affbdbc179f5d8177bf81078`.

The [Lean reference vectors](../../tests/verification/QuicAppendInVectors.lean)
cover the ordinary and retry messages, header preservation, offset selection
and capacity rollback. The [runtime fixture](../../tests/runner/append_in_image_vectors.c)
has SHA-256 `c948c200785eae8074a22f84ee7952591dca2ed866c4dd2244e6e4376e869042`.
Its 29,828 cases cover aligned bases and descriptors, varied message offsets,
read-only canaries, exact room, overflow and the caller-prepared retry prefix.
Four integrated suites passed on Linux ARM64, x86-64 and RV64 and macOS ARM64.
The isolated harness also passed on all seven exact linked wrapper and callee
pairs at their original relative displacements using the common core ABI.
