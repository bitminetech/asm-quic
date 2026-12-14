# DER INTEGER writer

The [function requirements](../reference/certificates.md#function-quic_der_int_put)
define a 32-byte big-endian magnitude and separate storage for up to 35 DER bytes
and the eight-byte written count. The [reference](../../lean/Reference/QuicDerIntPut.lean)
uses ETHLIB’s `ecdsaInteger` for the unsigned value, including zero and values
requiring a leading sign octet.

## Registered statements

The expected modules cover [x86-64](../../lean/Expected/QuicDerIntPutX86_64Baseline.lean)
and [ARM64](../../lean/Expected/QuicDerIntPutARM64Baseline.lean) on Linux, macOS
and Windows, and [RV64](../../lean/Expected/QuicDerIntPutRISCV64Baseline.lean)
on Linux. The leaf starts at the actual entry and returns to one of two
direct call sites in `quic_der_sig_put`. The caller supplies the aligned,
separate regions and ABI return state. The loader establishes executable
code at the registered slide and an executable continuation.

The [binding check](../../tests/verification/check_certificate_leaves.py)
compares the instruction boundaries, both callers’ setup and return bytes,
and the fetch extent with the linked image. On RV64 the 82-byte body
ends with a compressed return whose fetch includes two bytes of padding.
The [vectors](../../tests/runner/der_int_put_image_vectors.c) test output
bytes, length and preservation of adjacent memory.
