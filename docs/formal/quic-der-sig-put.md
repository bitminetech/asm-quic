# DER signature encoding

The [reference](../../lean/Reference/QuicDerSigPut.lean) uses the ETHLIB DER
encoding of two unsigned scalars. The caller supplies 64 readable bytes,
72 writable bytes and a separate length word. Both linked calls to
`quic_der_int_put` must preserve the caller's frame and return to the
[registered continuation](../../lean/Expected/QuicDerSigPutLinked.lean).
The first length determines where the second scalar is written.

The `equal` statements cover Linux, Windows and macOS on
[ARM64](../../lean/Expected/QuicDerSigPutARM64Baseline.lean) and
[x86-64](../../lean/Expected/QuicDerSigPutX86_64Baseline.lean), and Linux on
[RV64](../../lean/Expected/QuicDerSigPutRISCV64Baseline.lean).
The [binding check](../../tests/verification/check_nested_calls.py)
requires the callee proof from the same runner and checks every call,
destination and first instruction on return. The
[requirements](../reference/certificates.md#function-quic_der_sig_put) specify the remaining
memory, timing and ownership assumptions.
