# `quic_conn_find_odcid` linked equality proof

[The callable requirements](../reference/connections.md#function-quic_conn_find_odcid)
and [Lean reference](../../lean/Reference/QuicConnFindODCID.lean) define a scan
of the node’s connection slots in increasing order. The result is the first
live server handshake slot with the matching original ID, socket and address,
or zero. A query extent below 32 bytes returns status 1 and leaves the output
word intact.

The datagram path stages the validated wire ID in 32 aligned bytes and
supplies its accessible extent separately. The leaf writes a node-relative
offset. The caller reconstructs a native address only for a nonzero offset.
Each linked profile has one call from `quic_on_datagram`. The leaf has no
outbound calls and uses only the eight-byte return-address slot on x86-64.
ARM64 and RV64GC return through the link register.

| ISA | Linked profiles | Expected equality statements |
|---|---|---|
| x86-64 | Linux, macOS, Windows | [x86-64 statements](../../lean/Expected/QuicConnFindODCIDX86.lean) |
| ARM64 | Linux, macOS, Windows | [ARM64 statements](../../lean/Expected/QuicConnFindODCIDARM64.lean) |
| RV64GC | Linux | [RV64GC statement](../../lean/Expected/QuicConnFindODCIDRV.lean) |

The [linked image registration](../../lean/Expected/QuicConnFindODCIDImages.lean)
records the entry address and instruction bytes, the inbound call,
and the caller setup and return windows. The trace admits the address and
width of each access, the short or malformed classification, and the first
failed comparison per visited slot. It accesses no cryptographic key or
secret slot fields. The platform timing contract is value-independent for
the reached instruction and ordinary RAM access classes.

The [scan induction](../../lean/Proofs/QuicConnFindODCIDScan.lean) relates the
first failing comparison at each visited slot to the complete fetch and data
trace. The [word comparison proof](../../lean/Proofs/QuicConnFindODCIDWords.lean)
connects the little-endian loads to bytewise ID and address equality.
The [x86-64](../../lean/Proofs/QuicConnFindODCIDX86.lean),
[ARM64](../../lean/Proofs/QuicConnFindODCIDARM64.lean) and
[RV64GC](../../lean/Proofs/QuicConnFindODCIDRV.lean) proofs construct execution
through the first return and prove uniqueness for each admitted entry state.

The [reference vectors](../../tests/runner/lean/QuicConnFindODCIDVectors.lean)
cover malformed IDs, insufficient capacity, rejected slots and duplicate
matches. The [machine vectors](../../tests/runner/conn_find_odcid_image_vectors.c)
exercise the linked implementation. The verifier checks each platform's
image, ten instructions before the call, the direct call and six instructions
at the continuation against the [registered bytes](../../lean/Expected/QuicConnFindODCIDImages.lean).
The caller remains a separate proof obligation.
