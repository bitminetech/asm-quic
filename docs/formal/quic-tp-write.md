# quic_tp_write

The [caller contract](../reference/tls.md#function-quic_tp_write) grants
read access to a 192-byte configuration and a 264-byte connection prefix
and exclusive access to a 96-byte output record. The
[input relation](../../lean/Expected/QuicTPWriteData.lean) constrains
only the four selected configuration words, role and transmitted IDs.
The client path ignores the original destination ID and its length.

## Encoding and bounds

The [reference](../../lean/Reference/QuicTPWrite.lean) uses the ETHLIB
varint encoding for the parameter numbers, lengths and integer values.
The writer calls [quic_tp_int](../reference/tls.md#function-quic_tp_int)
six times. It appends the empty migration flag and the eight-byte source
ID. A server also appends the original destination ID, including its
field header when its length is zero.

The [capacity proof](../../lean/Proofs/QuicTPWriteBounds.lean) bounds the
wire prefix by 66 bytes for a client and 88 for a server. The writer
stores its length as a little-endian word before the prefix and returns
zero. The remaining output bytes and both borrowed inputs are unchanged.

## Execution

The [linked map](../../lean/Expected/QuicTPWriteLinked.lean) identifies
calls from `quic_client_hello` and `quic_server_flight` and the six
integer writer sites. The [examples](../../lean/Proofs/QuicTPWriteWitness.lean)
instantiate the input, buffer geometry and linked addresses for both
roles and both incoming sites on each profile. The caller and loader
supply the target's entry registers, executable images, memory permissions
and return convention.

The [machine contract](../../lean/Expected/QuicTPWriteMachine.lean)
requires a unique first return, restored ABI state, and a checked trace
including the child executions. Stack space includes the deepest nested
call and any stack return addresses.

| ISA | Stack bytes | Instruction bound |
| --- | ---: | ---: |
| x86-64 | 312 | 2,155 |
| ARM64 | 336 | 5,059 |
| RV64GC | 368 | 4,474 |

## Disclosure

Two admitted calls with equal public layouts and transmitted inputs have
equal architectural traces. These include instruction and data addresses
and the nested calls. Unused record bytes, prior output and initial
scratch contents may differ. The timing result covers costs computed
from those traces. The caller controls invocation timing and disclosure
of the encoded fields. Physical timing outside the model is excluded.

The target proofs are [x86-64](../../lean/Proofs/QuicTPWriteX86Equal.lean),
[ARM64](../../lean/Proofs/QuicTPWriteARM64Equal.lean) and
[RV64GC](../../lean/Proofs/QuicTPWriteRISCV64Equal.lean).

## Linked vector tests

Generate the [440 expected records](../../tests/verification/QuicTPWriteReferenceVectors.lean)
in a Lean environment containing the reference. For each trusted runner,
pass the OS and ISA, runner file, LLVM bin directory and generated header
to the [linked vector test](../../tests/verification/check_tp_write_linked_vectors.py).
An example for an ARM64 Mach-O runner on an x86-64 Linux host follows.

```sh
lean --run tests/verification/QuicTPWriteReferenceVectors.lean > tp-write.h
python3 -I tests/verification/check_tp_write_linked_vectors.py macos-arm64 \
    build/macos-arm64/runner "$LLVM_BIN" tp-write.h --qemu qemu-aarch64
```

The Linux harness executes the linked core bytes with their original
relative displacements. It compares all 96 bytes, checks the guards and
confirms both inputs are intact. Native OS execution and the separate
registration checks for the incoming calls and load addresses remain
necessary.
