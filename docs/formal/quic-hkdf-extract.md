# HKDF-Extract for QUIC handshake keys

The [reference](../../lean/Reference/QuicHkdfExtract.lean) treats each absent
argument as 32 zero bytes. The [memory contract](../../lean/Expected/QuicHkdfExtractMemory.lean)
specifies the result using the two input slices at entry. The
[baseline](../../lean/Expected/QuicHkdfExtractRegistered.lean) requires
termination and the same observable trace for any two admitted calls with
the same public values.

| Expected statement | Proofs | Wrapper bytes | Stack including calls | Modeled steps before, inside and after Extract |
| --- | --- | ---: | ---: | --- |
| [x86-64](../../lean/Expected/QuicHkdfExtractX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicHkdfExtractX86_64Registered.lean) | 371 | 1,232 | 224 + 21,027 + 8 |
| [ARM64](../../lean/Expected/QuicHkdfExtractARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicHkdfExtractARM64Registered.lean) | 420 | 1,200 | 185 + 21,746 + 8 |
| [RISC-V](../../lean/Expected/QuicHkdfExtractRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicHkdfExtractRISCV64Registered.lean) | 300 | 1,312 | 585 + 21,551 + 15 |

## Entry and ownership

The external caller establishes the entry predicates for
[x86-64](../../lean/Expected/QuicHkdfExtractX86Entry.lean),
[ARM64](../../lean/Expected/QuicHkdfExtractARM64Entry.lean) and
[RISC-V](../../lean/Expected/QuicHkdfExtractRISCV64Entry.lean). These
include the core ABI, available stack, independent input and output
extents, alignment, memory permissions and separation. The x86-64 caller
clears the direction flag, provides canonical addresses and reserves the
incoming eight-byte return word in addition to 1,224 bytes below entry SP.
The RISC-V environment provides ordinary RAM, stable translation, the
compressed instruction extension and the stated fetch and access grants.
The caller provides exclusive use of the stack and output. Concurrent
invocations can share stable read-only inputs. There are no callbacks,
pending accesses, external operations or ownership transfers.

The wrapper builds two 56-byte ByteLists. Each has a 24-byte header and
32 bytes of data. It zeroes the data and copies each present input before
the first output store. This permits unaligned inputs and overlap, including
the master secret call that reuses the salt as the destination. A separate
160-byte HMAC scratch region suffices for every admitted call. The return
status is zero. Only the 32 output bytes and the private stack can change
in memory. The owner must protect temporary key material remaining on the
stack after return.

## Observations and assumptions

Addresses, the two null tests, the return location and the initial stack
pointer are public. The RISC-V pair shares an address mapping. The input
values, prior output, private stack and derived key are secret. The
two-run theorem equates the execution traces including fetches, branch
paths, calls and data access addresses. Under the target assumption that
instruction cost depends only on these observations, any timing function
of the trace agrees between the two calls. The claim excludes speculation,
power and other physical leakage. The TLS owner controls invocation timing,
preparation and use of the secret output.

The registration supplies concrete stack and buffer geometry, including
all four presence combinations and a destination alias. It distinguishes
two different private payloads for every present argument. Machine execution
is conditional on the platform grants and loaded entry predicates. The
handshake caller must establish these conditions at both sites.

## Binding and validation

The [linked checker](../../tests/verification/check_hkdf_extract_linked.py)
checks both incoming windows in `quic_handshake_keys`, both zero sites, both
copy sites, the Extract branch and all six [crypto images](../models/hkdf-dependency.md).
It requires the copy and zero records for this source and runner. RISC-V
uses two extra fetch bytes. The Windows x86-64 and ARM64 wrappers have
distinct call displacements. Lean proves the target equations under a
common slide. The trusted runtime loader preserves the verified images,
offsets and permissions. The artifact reader, LLVM tools and CI scripts
are trusted for the correspondence between the runner and the model.

The [vector generator](../../tests/verification/QuicHkdfExtractReferenceVectors.lean)
supplies 1,280 Lean records. The [harness](../../tests/verification/quic_hkdf_extract_vectors.c)
checks zero status and every byte in a 192-byte arena across 64 input
alignment pairs and 16 overlap placements per record. Linux tests run
linked core code natively or under QEMU. The macOS and Windows tests run
the corresponding portable linked code slices on Linux. Native OS loader
behaviour is outside those tests.
