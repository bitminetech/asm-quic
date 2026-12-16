# Client handshake confirmation

The [caller](../reference/connections.md#function-quic_confirm) provides
exclusive access to the node and an aligned eight-byte connection offset.
The [reference](../../lean/Reference/QuicConfirm.lean) sets the confirmation
flag, discards the Handshake space, releases the TLS allocation and clears
its offset. This implements the client transition in RFC 9001 §§4.1 and 4.9.

## Ownership and return

The [entry conditions](../../lean/Expected/QuicConfirmInput.lean) allow
a zero TLS offset or a separate live TLS allocation. The proof follows the
actual stack request into [space discard](quic-discard-space.md). On first
discard it tracks the send and receive releases in order, including any
coalescing. Repeated discard preserves the heap topology. In both cases the
TLS field survives until the wrapper reads it for the allocator call.

The [contract](../../lean/Expected/QuicConfirmModel.lean) requires a unique
first return with status zero, a cleared TLS field, preservation of the
request and ABI, and protection of memory outside the node and private stack.
It specifies exactly which allocations remain owned after both calls.

## Execution and observations

The bound is 8,000 instructions plus 128 per record in the initial Handshake
ring. It includes both callees. The public inputs are buffer geometry, the
connection and TLS offsets, allocator topology and the prior discard decision.
First discard also exposes the two CRYPTO offsets and the recovery inputs
used for record retirement and timer selection. Under value-independent
instruction timing, equal public inputs yield matching instruction and
data-access histories and matching costs computed from those histories.

## Linked code and registered statements

The [artifact checker](../../tests/verification/check_nested_calls.py)
checks the [link maps](../../lean/Expected/QuicConfirmImages.lean) against
the call from quic_frames, its setup and continuation, and both child calls.
It checks the RV64 fetch padding for space discard. The confirmation wrapper
ends with a compressed return whose fetch fits within the symbol.

| ISA | OS | Expected | Proof |
|---|---|---|---|
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicConfirmARM64.lean) | [Theorems](../../lean/Proofs/QuicConfirmARM64.lean) |
| x86-64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicConfirmX86.lean) | [Theorems](../../lean/Proofs/QuicConfirmX86.lean) |
| RV64 | Linux | [Statement](../../lean/Expected/QuicConfirmRISCV64.lean) | [Theorem](../../lean/Proofs/QuicConfirmRISCV64.lean) |

The [Linux harness](../../tests/runner/discard-space-linux.sh) compares the
whole node with the expected result for live and absent TLS allocations.
