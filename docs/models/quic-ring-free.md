# `quic_ring_free` development evidence

The reference in `lean/Reference/QuicRingFree.lean` defines the repository's
unsigned ring capacity rule. `Quic.RingFree.available_spec` proves that the
reference returns one exactly when count is less than capacity, and zero
otherwise. The reference theorem replayed with Lean 4.29.1 and depends on
`propext`. This theorem is not an ISA implementation proof. No `equal`
theorem is registered for this helper.

Seven boundary vectors, including equal, over-capacity and unsigned high-bit
cases, passed both the Lean reference and the Linux helper in the development
objects at `0539cb48e0267a73e81fc5f12db619e280edf036`: x86-64 ran natively,
and ARM64 and RISC-V ran under QEMU. These finite vectors do not establish
universal correctness or caller correctness.

The pinned development linked-leaf checker compared all seven linked runners
from that commit with the images below and found matching symbols and
acceptable relocation ranges. The artifact manifest SHA-256 is
`08ccc451ab60a236ed5ecd57c8f9011652330b66d60e61bf65ebc113f6e8c816`;
the seven-check log SHA-256 is
`7b5071c777cf0ad7dcbcef9dc9adab4fa3185bbe185edd478be5870db559db23`.
The images were independently extracted from the pinned Linux executables and
frozen. They must be compared to any future theorem's exact image.

| ISA | Bytes | Image SHA-256 |
| --- | ---: | --- |
| x86-64 | 26 | `6fb1e16b0d8c20978d17fbfa17d88e132434168117f1592f0ded1ca0aa07bea9` |
| ARM64 | 28 | `6e5c3527ad5c302a05fb18205ecd873769f00329cc8bd4a02195b85d0ca097ee` |
| RISC-V | 22 | `2c95801a2e7026894d78ddb7ef3a19dee9e0e5fd96c2a55388dea678deb67b53` |

The linked checks are static development evidence, not runtime loader or
caller proofs. The Mach-O check uses the externally supplied image length and
pinned LLVM dyld-table decoding. Future verification must establish the actual
ISA execution, instruction/image correspondence, frame, status, output,
observations and target-specific loader and caller obligations. RISC-V also
requires the ordinary RAM and dispatch correspondence boundaries. Official
CI registration, replay and target checks remain open.
