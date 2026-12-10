# `quic_hp_mask` conditional verification

The wrapper compares all 16 bytes with the AES branch of EthLib QUIC header
protection at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. That branch uses
`Aes.ciph .aes128 key sample` and takes its first five bytes for the protocol
mask. Lean 4.29.1 imports the unchanged AES block module and the unchanged
`xorBytes` definition extracted from the pinned bytes module. The reference
proves that the one-block CTR result with a zero payload equals the AES block.
[Reference](../../lean/Reference/QuicHpMask.lean)
[Source digests](../../lean/Imports/ethlib.lock.json)

## Linked wrapper equality

The per-ISA `equal` providers and `linked_equal` register Linux, macOS and
Windows on x86-64 and ARM64 and Linux on RISC-V. For permitted calls they
compose fetched wrapper instructions around the actual linked CTR return.
They conclude the full AES block, zero status, and the ABI return stack
pointer. RISC-V also concludes the original public return PC and proves the
two little-endian physical word stores byte by byte.
[Providers](../../lean/Proofs/QuicHpMaskLinkedProfiles.lean)
[x86-64 statement](../../lean/Expected/QuicHpMaskX86_64Wrapper.lean)
[ARM64 statement](../../lean/Expected/QuicHpMaskARM64Wrapper.lean)
[RISC-V statement](../../lean/Expected/QuicHpMaskRISCV64Wrapper.lean)

The linked `crypto_aes128_ctr` implementation is the asm-crypto symbol at
`6df4597fa0c3584d5eef4f89cbc647797316853d`. The trusted contract assumes
a fixed 40-byte input ByteList with offset 24 and size 16, a separate
40-byte output ByteList, an aligned 16-byte key and staged counter, and a
disjoint, aligned callee stack. It requires completion within the modeled
bound, zero status, the correct one-block result, return to the saved
continuation with ABI nonvolatiles and stack preserved as specified, and a
memory frame. It also requires bounded accesses and equal PC, successor-PC
and access-region observations across permitted executions at equal public
placements. The platform must establish that the execution projections
describe the measured implementation reached by the direct call.
[CTR contract](../../lean/Expected/QuicHpMaskCallee.lean)

The platform supplies live execute mappings, admitted relocations,
instruction-cache visibility, stable mappings and physical non-aliasing,
and ordinary RAM permissions. It also supplies initialized inputs, exclusive
writable output and valid live stack and return context. x86-64 and ARM64
derive the call registers from setup and assume byte correspondence at the
handoff, the callee return projection and continuation readiness. Outer spill
and return correspondence and a whole-wrapper memory frame remain open.
RISC-V additionally assumes staged argument and buffer correspondence,
ordinary virtual-memory grants at each accessed site, preservation of
published RAM during the spill reloads, and the spill and return
correspondence through the epilogue.

The static checker validates the wrapper bytes, relocation rules, both direct
inbound call sites, the platform-specific CTR target and the fixed direct AES
subroutine graph in all seven development runners from
`c60628d764aa798e63a7bf1d0c1243107d2638a5`. The runner manifest SHA-256 is
`2bb0a44ca6c57b88126126ae5bff82b8709dbb4a2fabb5fef99c8850f3219b0a`.
Fresh Lean replay checked all seven independently extracted wrapper images
against their model bytes, checked the linked CTR coordinates under a
uniform slide, and instantiated all seven profile branches. The provider and
dependency axiom audits reported only `propext`, `Classical.choice` and
`Quot.sound`. Full Linux vector suites passed on native x86-64 and on QEMU
ARM64 and RISC-V.
[Static checker](../../tests/verification/check_hp_mask_linked.py)

## Secret inputs and timing

The key and sample contents are secret. Buffer locations, fixed extents,
stack and return context, and status are public. The authorized disclosure is
the 16-byte mask to its designated caller output. The wrapper moves the
sample from fixed input offsets to fixed stack offsets and passes the key
pointer to CTR. The CTR status controls the post-call branch. On success,
the wrapper copies the result from fixed stack offsets to the designated
output. On failure, it skips the copy and propagates the status. The fixed
one-block contract ensures zero status for permitted executions.
[x86-64 body](../../asm/core/x86_64/keys.s#L223)
[ARM64 body](../../asm/core/arm64/keys.s#L213)
[RISC-V body](../../asm/core/riscv64/keys.s#L231)

A two-execution proof of the complete wrapper observation trace remains
open. The CTR trace requirement is a named assumption on the linked
implementation. Timing claims additionally depend on qualified
operand-independent latency and the platform's treatment of caches,
speculation, scheduling and other physical side channels, including the ARM64
DIT configuration where the timing claim relies on it. The two packet
callers stage the sample at an aligned address before the wrapper call and
each preserves its publication boundary on returned failure. Broader
caller dataflow, disclosure and timing obligations remain at their own
boundaries.
