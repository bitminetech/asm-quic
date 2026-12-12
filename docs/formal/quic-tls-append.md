# quic_tls_append verification

The [TLS append contract](../reference/tls.md#function-quic_tls_append)
describes the bounded transcript operation used by `quic_append_in` and
`quic_crypto_out`. The helper takes the transcript, message and address of
its little-endian length word in the core ABI argument registers and returns
status 0 or 1. It checks the old count against 7,440 and the requested count
against the difference before computing the new count. It copies the
requested bytes and then publishes the length. Rejection preserves the
transcript and every other memory byte.

The [reference](../../lean/Reference/QuicTlsAppend.lean) and
[bridge](../../lean/Proofs/QuicTlsAppendReference.lean) cover ordinary
`EthLib.Transcript.append` and appending after a caller-installed
HelloRetryRequest `message_hash` prefix. The caller validates handshake
framing, ordering and retry before invoking the helper. The caller
supplies the accessible span, separation, alignment and stable ownership.
The isolated function proof assumes the caller provides these conditions.
Both direct callers inspect status and map shortage to the TLS internal
alert. Neither caller's complete handshake state machine is part of the
`equal` claim.

## Statements and assumptions

- [ARM64](../../lean/Proofs/QuicTlsAppendARM64Equal.lean) and
  [x86-64](../../lean/Proofs/QuicTlsAppendX86_64Equal.lean) each provide
  `linux_equal`, `macos_equal` and `windows_equal`.
  [RV64](../../lean/Proofs/QuicTlsAppendRISCV64Equal.lean) provides
  `linux_equal`. Each proves the [shared baseline](../../lean/Proofs/Baseline.lean)
  with the independently sealed target model.
- Each theorem covers first-return execution from live instruction bytes,
  the exact updated transcript, the rollback and register frame, memory
  bounds, admitted concurrent borrows, the public trace and the absence of
  external effects. The leaf has no callees. The bound is 14 instructions
  plus four per byte on ARM64 or six per byte on x86-64 and RV64.
- The stack footprint consists of the 8-byte x86-64 return address.
  The proof assumes the common core calling convention and a mapped,
  executable return address. RV64 fetches and reads use the current
  guest RAM. The invocation's ordinary RAM grants require agreement on
  protected physical memory and every nonscratch register. The environment
  supplies the virtual-to-physical mapping, mapped permissions and
  exclusion of output aliases.
- Public controls are the entry and return addresses, argument addresses,
  stack address, usable extent and the two count words. Payload bytes are
  secret and the architectural access trace contains only instruction and
  access addresses and widths. The permitted disclosure is the copied
  payload to the owned transcript and the success or shortage result. The
  caller controls preparation, invocation and use of the result. The
  timing claim uses the baseline's ordinary instruction model.

## Sealed inputs and replay

| Artifact | SHA-256 |
|---|---|
| Independent reference `trusted/tls-append-reference-72fa4b7/source.tar` | `c78791a8f9d72dc4fa1747776057271ec63b39ccc69ea0f0efa74d5c0a572293` |
| Candidate-free expectations `trusted/tls-append-expected-507f0f3/source.tar` | `a9ff29250dd30edee96b5936e7bbe86bdfff63b912d895f57cd44f45e1ddb7d6` |
| EthLib overlay `trusted/tls-append-ethlib-c8ebfed/source.tar` | `14c8a5523ebaff0dbb5701c357611ede83e1b2ce20cfc119075d35c2664c4aff` |
| Runner manifest `trusted/artifacts-e18de0f/runners.json` | `6884a660b4d7b345308b021491c70b5c4eeef57ea9dfe4c15b3ed813f3732879` |
| Linked audit `integration/quic-tls-append-linked-e18de0f.json` | `f4b98c1bbfde1932e6db52ab6b2f0caf9f7b6b9ebcdd617314747a9dae583a7c` |

The development runners were linked from
`e18de0f84c38d34ffd7a0448a90c454b10dcb55d`. The assembly on this branch,
`a4912a826f3bde958eaaab8099c9669f091cb760`, has identical assembly,
includes, platform sources and tests at those two revisions. The loader
contract fixes the relation between linked and live code and continuation
addresses. Extraction and mapping checks rely on the pinned LLVM objdump
and the linked format parsers.

| ISA | Bytes | Function SHA-256 |
|---|---:|---|
| ARM64 | 80 | `9037e5248d8537826f4cdc6149cac9f367dfc29abca7502a90caf4044d364172` |
| x86-64 | 68 | `e0d8437b5d44b4f95d66bc9c3b798620fe527c639fedd258a4713f5d0cb02e9d` |
| RV64 | 88 | `8f641c06c6103bf2a89c66505882d002151cfbfd0b6e81c5b9bf3a2893936f2f` |

The sealed ten-module overlay builds the
[EthLib transcript](https://github.com/bitminetech/ethlib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Tls/Transcript.lean)
at commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The proof of
`xorByteArray_size` in its copied `EthLib/Base/Bytes.lean` uses
`dif_pos` and `dif_neg` in place of `dite_eq_left` and `dite_eq_right`
for Lean 4.29.1. These substitutions preserve the theorem statement and
all executable definitions. The compatible file SHA-256 is
`56f4cb6b2cd7f5901af393bc15ea7ac13bb59a668ca7802beb9307522174a5ef`.

Run the [scoped replay](../../tests/verification/replay_tls_append_scoped.sh)
with an independent evidence root and an empty destination path.

```sh
tests/verification/replay_tls_append_scoped.sh "$evidence" "$lean_bin" "$output"
```

The replay builds the reference and Expected closure before the candidates,
checks the exact theorem types and permitted axioms with `CheckScoped`,
rechecks proof dependencies with `leanchecker --fresh`, and binds the
instruction and incoming call bytes to the sealed linked runners.
The [reference vectors](../../tests/verification/QuicTlsAppendReferenceVectors.lean)
cover the ordinary and retry transcript paths and capacity boundaries.

The replay at `dec7bf6d` passed on Lean 4.29.1 for all seven profiles.
The `quic-tls-append-agent/replay-seven.log` SHA-256 is
`ab68f7a048083b5493c06beab143cb354b91506c91d36e86c0198ac670a2e43b`.
The seven baseline theorems and both bridge theorems use only
`propext`, `Quot.sound` and `Classical.choice`.

## Runtime coverage

The focused native or exact-byte harness fixture at
`quic-tls-append-agent/focused-e18de0f/vectors.c` has SHA-256
`83f6b780588a3e016780e587bbf7de08cf3475fe435d8477d0d2dad30e0156d2`.
It passed 29,829 in-contract cases and one synthetic out-of-contract
`UINT64_MAX` incoming-length rejection on each of the seven profiles.
The linked integration suites and two loop rounds ran on Linux ARM64,
x86-64 and RV64 and on macOS ARM64.

The [isolated harness](../../tests/verification/check_core_image_vectors.sh)
ran the [same vectors](../../tests/runner/tls_append_image_vectors.c) on the
seven sealed function bodies for build `e18de0f`. It compares each body
with the bytes in the test executable before running the vectors on Linux,
using native x86-64 or QEMU for ARM64 and RV64. This check covers the local
core ABI. It does not exercise the Windows or macOS loader or system APIs.
The SHA-256 of `integration/focused-images-1cf7c52/quic_tls_append.log` is
`3b12a6c99b1765176143a9cb90a3fa244e4c37d875a9daae6d16348e93a027af`.
