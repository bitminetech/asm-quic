# CertificateVerify input verification

The [function requirements](../reference/tls.md#function-quic_cv_put) and
[Lean reference](../../lean/Reference/QuicCvPut.lean) use ETHLIB's
`certificateVerifyInput` for the 130 bytes covered by RFC 8446 section 4.4.3.
The enclosing ByteList uses a caller-supplied capacity and independent
accessible extent. The reference gives the status and all bytes of that extent.

## Registered equal statements

Each [baseline instance](../../lean/Expected/QuicCvPutBaseline.lean) is in
`Quic.CvPut.<ISA>`. Linux pairs `LinuxExpected` with `linux_equal`.
The macOS and Windows pairs are `MacosExpected` with `macos_equal` and
`WindowsExpected` with `windows_equal`.

| ISA | OS | Expected | Proof | Instruction bound | Stack bytes |
| --- | --- | --- | --- | ---: | ---: |
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicCvPutARM64.lean) | [Proofs](../../lean/Proofs/QuicCvPutARM64.lean) | 192 | 0 |
| X86_64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicCvPutX86_64.lean) | [Proofs](../../lean/Proofs/QuicCvPutX86_64.lean) | 208 | 8 |
| RISCV64 | Linux | [Statement](../../lean/Expected/QuicCvPutRISCV64.lean) | [Proof](../../lean/Proofs/QuicCvPutRISCV64.lean) | 288 | 0 |

## Execution and ownership

The caller provides the three aligned buffers, grants access to the role,
digest and capacity, and owns the writable output exclusively. The executable
and stack regions are separate from the output. On RV64 the ordinary RAM
grants cover live fetches, data reads and writes. The protected physical
footprint includes all read inputs and the instruction image. Only successful
calls require writable bytes in the output interval from offset 8 through 153.

The machine proofs execute through the first return to the caller. A capacity
below 154 yields status 1 and leaves all output unchanged. Otherwise the
stores write the two metadata words, the role-specific context, its zero
separator and exactly 32 digest bytes. The [copy invariant](../../lean/Proofs/QuicCvPutCopy.lean)
relates each newly read byte to its entry value. The size word, unused tail
and memory outside the output stay unchanged. The leaf has no callees.

## Disclosure and checks

The trace fixes instruction and memory addresses from public locations,
extent, capacity and the zero/nonzero role. The signed bytes disclose the
digest on success. The caller is responsible for how it prepares the input,
times the call and uses or releases the result.

[CI binding](../../tests/verification/check_buffer_leaves.py) checks the image,
instruction boundaries, relocations and both direct callers, `quic_cv_message`
and `quic_on_cv`. Each registered window includes eight setup instructions,
the call and the first continuation instruction under the same loader slide.
The [image vectors](../../tests/runner/cv_put_image_vectors.c) exercise both
roles, capacity boundaries, varied digest bytes and surrounding sentinels.
