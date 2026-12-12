# quic_append_in verification

The [incoming append contract](../reference/tls.md#function-quic_append_in)
takes an aligned transcript pointer, a pointer to the first wire-header
byte and a pointer to an aligned header-inclusive count word. It returns
status 0 or 1 through the core integer return register. The six immediate
calls in `quic_tls_message` marshal these pointers and translate status 1
to `TLS_ERR + ALERT_INTERNAL`. The caller validates the handshake framing
and ordering and prepares the synthetic `message_hash` prefix where required.

The wrapper executes one direct tail branch to the linked `quic_tls_append`.
The first-return run includes the branch, the complete callee path and the
return to the wrapper caller. The tail branch preserves the original
continuation, argument registers and stack. The callee publishes the updated
count after copying the four-byte header and body. Rejection preserves the
count and every byte of memory.

## Registered statements

| ISA | Profiles | Expected statements | Proofs |
|---|---|---|---|
| ARM64 | Linux, macOS, Windows | [LinuxExpected, MacosExpected, WindowsExpected](../../lean/Expected/QuicAppendInARM64.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicAppendInARM64.lean) |
| x86-64 | Linux, macOS, Windows | [LinuxExpected, MacosExpected, WindowsExpected](../../lean/Expected/QuicAppendInX86_64.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicAppendInX86_64.lean) |
| RV64 | Linux | [LinuxExpected](../../lean/Expected/QuicAppendInRISCV64.lean) | [linux_equal](../../lean/Proofs/QuicAppendInRISCV64.lean) |

The [shared requirements](../../lean/Expected/QuicAppendInBaseline.lean)
instantiate [Baseline.Equal](../../lean/Proofs/Baseline.lean). They cover
functional results, rollback, register and memory frames, stack use,
termination, safe instruction and data addresses, borrowing and public
observations. The proof combines the fetched branch with the corresponding
callee baseline, giving a bound of 15 instructions plus four per message
byte on ARM64 or six per byte on x86-64 and RV64. The only stack footprint
is the original eight-byte x86-64 return address.

The [reference](../../lean/Reference/QuicAppendIn.lean) splits the complete
wire buffer into its four-byte header and body. The
[ETHLIB agreement](../../lean/Proofs/QuicAppendInReference.lean) imports
the bounded append agreement at ETHLIB commit
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. Both ordinary and retry paths
assume the dispatcher validated the message. The retry path also assumes
the dispatcher checked retry ordering and installed the synthetic prefix.
The proof scope starts after these dispatcher actions and ends before it
maps the return status to a TLS alert.

The proofs assume the common core ABI, accessible and stable input
extents, an exclusive transcript borrow, a mapped executable continuation,
and loader agreement between the linked addresses and executable bytes.
Code and the callee stack are disjoint from the transcript. RV64 instruction
fetches and data reads use the live guest RAM view. RV64 scoped read and
write grants depend on agreement on the protected physical footprint
and on all controls other than PC, nextPC and the ordinary scratch
registers x5–x7 and x10–x17. The environment supplies mapping permissions
and excludes output aliases.

The public controls are the code addresses, original continuation,
argument and stack addresses, accessible message extent, old count and
incoming count. Payload bytes are secret. The observed trace contains
only instruction and access addresses and widths. The call discloses status
and the transferred bytes to the owned transcript. The timing result uses
the baseline ordinary instruction cost model. The caller controls
preparation, invocation and use of the result.

## Build and evidence

The development runners were linked from
`a594c906f1954fc249d73c1a519a6f508c26b8ad`. That build incorporates the
wrapper assembly at `c4bdac9bf46a8192a48a81928ff30d5513f5419c` and the
concurrent DER signature encoder edits. The callee body on each profile
matches the [previously verified TLS append image](quic-tls-append.md).
The [specialization generator](../../tests/verification/specialize_append_in_leaf.py)
reuses the callee statements and proof scripts under a separate namespace
and substitutes the new linked entry and continuation coordinates. It
registers the direct `quic_crypto_out` call and six inherited wrapper calls.
The checked tail branch itself never writes a new continuation. Generated
modules are checked in for ordinary Lean imports and compared with fresh
generation during replay.

| Artifact | SHA-256 |
|---|---|
| Independent reference `trusted/append-in-reference-554884c/source.tar` | `caed7627a2352bff92df2b7ed6f895690b66c77f14dae52c011426e1f661e2d4` |
| Candidate-free expectations `trusted/append-in-expected-9607499/source.tar` | `18304e1b26a242f9a4ecfe748558ff82b528c08eed11836777f56d6466dc11a0` |
| Compatible ETHLIB source closure `trusted/tls-append-ethlib-c8ebfed/source.tar` | `14c8a5523ebaff0dbb5701c357611ede83e1b2ce20cfc119075d35c2664c4aff` |
| Runner manifest `trusted/artifacts-a594c90/runners.json` | `82e97be17a1adfd76c2d379ebb57f184d8ab1425984123b8819d13343c3fa933` |
| Linked audit `integration/quic-append-in-linked-a594c90.json` | `548a507b257aecf0178b35805c558ee06420c0584bc7e2d227b0625a0ed74b99` |
| Runtime log `integration/focused-images-a594c90/quic_append_in.log` | `64c8f2048989bc40739151831e9435c1ea8aae93d52bf6277517a47f8e54a16b` |

| ISA | Wrapper bytes | SHA-256 |
|---|---:|---|
| ARM64 | 4 | `ac3ea0d535fd698bf050f2f59a225f8a183aad1d819129188e7ccb85e82a62c0` |
| x86-64 | 5 | `a25612b22ce75e3e6de642c6cf7a0e4a6f817a8b0ad6f0bbede2b5dec48c8857` |
| RV64 | 4 | `4371ecc5d8965199b40cb2dcc8c67daf0e59dd093c84f5c86690d5f7214c2719` |

The compatible ETHLIB closure uses the same proof-only substitutions
documented in the [TLS append replay](quic-tls-append.md#sealed-inputs-and-replay).
Use the [scoped replay](../../tests/verification/replay_append_in_scoped.sh)
with Lean 4.29.1, the independent evidence root and a fresh output path.

```sh
tests/verification/replay_append_in_scoped.sh "$evidence" "$lean_bin" "$output"
```

The replay rebuilds the protected reference and Expected modules, checks
the exact wrapper and callee theorem types and axioms with `CheckScoped`,
runs `leanchecker --fresh` and checks the linked runner bytes. The
[linked checker](../../tests/verification/check_append_in_linked.py)
checks both complete bodies, all six caller continuations, the other
callee call, the direct tail target and the load or relocation ranges.
The load contract relies on the standard OS loader. The pinned LLVM
objdump and the executable-format parsers are trusted for extraction and
mapping checks.

The fresh replay at `0bf798a86500c84428d23faeaba447817dfae6dc` passed for all
seven profiles, the seven rebound callee theorems and the ETHLIB agreement.
The only axiom dependencies were `propext`, `Quot.sound` and
`Classical.choice`. The log
`quic-append-in-agent/replay-a594c90-1.log` has SHA-256
`7435c2419f9aaaf25f527e13a92bf153a9a3d8fe0f5ef2e856022bafb8e82a66`.

The [Lean reference vectors](../../tests/verification/QuicAppendInVectors.lean)
exercise the ordinary and retry paths, header preservation and capacity
rollback. An isolated Linux harness ran 29,796 vectors on each of the seven
exact linked body pairs with their original relative displacement. It
uses native x86-64 or QEMU on Linux for ARM64 and RV64. It covers alignment,
canaries, exact room, overflow and a caller-prepared retry prefix. The
focused capacity cases supply synthetic messages. The focused fixture at
`quic-append-in-agent/focused-a594c90/vectors.c` has SHA-256
`58c6eda3614baa4091887115e517320e3bbc80d863a8e6ede07bb802dc950aa1`. Four integrated suites
and two loop rounds ran on Linux ARM64, x86-64 and RV64 and macOS ARM64.
The Windows and macOS x86-64 isolated vectors exercise core instructions
and the common core ABI through the Linux harness.
