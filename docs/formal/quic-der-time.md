# quic_der_time

The [certificate requirements](../reference/certificates.md#function-quic_der_time)
specify a bounded DER slice and a two-word result. Status is always zero.
The [reference](../../lean/Reference/QuicDerTime.lean) applies the pinned
ETHLIB [readTime](../../lean/Imports/ethlib/EthLib/Networking/Libp2p/TlsTime.lean)
to the tag and content. A parse error clears both words. A successful
parse sets validity to one and encodes signed Unix seconds in 64 bits.
This preserves the last second of 1969.

## Linked code and execution

The [link map](../../lean/Expected/QuicDerTimeLinked.lean) covers both
validity checks in `quic_cert_check`, their argument setup and continuations,
and the loop's call to [quic_der_digits](quic-der-digits.md). The loop
stages a two- or four-byte year and five two-byte fields in aligned stack
storage. The [calendar proof](../../lean/Proofs/QuicDerTimeCalendar.lean)
relates Gregorian day arithmetic to ETHLIB. The
[machine statements](../../lean/Expected/QuicDerTimeMachine.lean) cover
all permitted executions through the first return.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicDerTimeARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicDerTimeARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicDerTimeX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicDerTimeX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicDerTimeRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicDerTimeRISCV64Complete.lean) |

## Resources and disclosure

The [buffer contract](../../lean/Expected/QuicDerTimeContract.lean)
separates writes from the input regions and both code images. Including
the nested call, the stack bounds are 160 bytes on ARM64, 136 bytes on
x86-64 and 176 bytes on RV64. The instruction bound is 640.
Buffer geometry, the tag and the certificate time bytes are public.
Identical public inputs yield identical traces and timing charges.
Unrelated storage and initial register contents cannot change the result.

The [direct vectors](../../tests/verification/quic_der_time_vectors.c)
exercise 241,520 cases per target, including Gregorian month boundaries,
invalid dates and times, cursor alignments and pre-epoch timestamps.
