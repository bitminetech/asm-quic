# quic_state_size

The [reference](../../lean/Reference/QuicStateSize.lean) projects the size
from [the validated layout](../../lean/Reference/QuicLayout.lean). A valid
configuration returns zero and writes one little-endian 64-bit word. An
invalid configuration returns 6 and leaves the output unchanged.

## Entry and effects

The external caller supplies an aligned, readable 192-byte configuration
prefix independently of the size word in the configuration. It grants an
aligned, exclusive eight-byte output and separate stack space. The
[contract](../../lean/Expected/QuicStateSizeContract.lean) specifies the
separation, loading and trace conditions. The dispatcher supplies the
selected function address and the ABI return continuation. The proof
starts at function entry.

The wrapper creates two extent words and a 32-byte result on the stack.
The [shared proof](../../lean/Proofs/QuicStateSizeContract.lean) checks the
entry assumptions of `quic_layout` at the call and uses its checked
execution through return. The wrapper reads the first result word only
on success. All writes stay within stack scratch and the successful output.
The stack below the incoming pointer is bounded by 144 bytes on ARM64 and
x86-64, including the nested return slot on x86-64, and 160 bytes on RV64.
The x86-64 caller also supplies its own return slot. The complete trace
has at most 160 events. Control and access patterns depend on public
configuration fields and placement, independent of prior scratch and output.

## Linked targets

[ARM64](../../lean/Proofs/QuicStateSizeARM64Equal.lean) and
[x86-64](../../lean/Proofs/QuicStateSizeX86Equal.lean) cover Linux, macOS
and Windows. [RV64](../../lean/Proofs/QuicStateSizeRVEqual.lean) covers
Linux. The [binding checks](../../tests/verification/check_nested_calls.py)
compare the runner's indirect call setup, instruction and continuation,
the function image, and the call to `quic_layout` against each linked
artifact. The callee must have matching evidence on that same artifact.
The RV64 image includes the trailing fetch bytes.

The [Linux vectors](../../tests/runner/state_size_image_vectors.c) vary
all 24 configuration words across 24 boundary values in each of 64 base
configurations. They check status, size, input preservation, guard words
and the untouched output on rejection.
