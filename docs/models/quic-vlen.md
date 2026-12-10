# `quic_vlen` developer evidence and boundaries

The `quic_vlen` interface uses separate aligned eight-byte input and output
buffers, returns status zero, and is specified for input values below 2^62.
Its independent reference imports `minWidth` and `tailLength` unchanged from
ETHLIB commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The local adapter
returns `1 + tailLength (minWidth v)`. `Quic.Vlen.width_cases` proves the four
width ranges under Lean 4.29.1; its only reported axiom is `propext`.

The implementation branches on the width range. Retired instruction addresses
and instruction counts can therefore disclose the result width. The x86 scoped
observation proposition permits this disclosure; it does not claim physical
constant-time behavior or model speculation.

## Scoped checks

For developer source commit `24ad02096508a582824c6adaa5b5039de768913a`, the
seven linked runner profiles passed `check_linked_leaf.py` against the exact
local symbol and the pinned developer manifest. The corresponding x86-64,
ARM64 and RISC-V images have SHA-256 respectively:

- `5e34c3d38e2e56ad8420e1f9f0e3979615d63c7c4506ad8b30d5fa708fec9dec` (53 bytes).
- `2a91f02f9f749499465b6199feff1a5d51400386a4d88b2ac32bb1dd0f61087d` (76 bytes).
- `d6502ee0914348f7ed16e4b34f2f7c800057742e35d448ab03f7796c7690615a` (48 bytes).

All three Linux ISA objects passed boundary, status and input-preservation
checks using eight cases from zero through 2^62−1. ARM64 and RISC-V ran under
QEMU. The staged Linux runners passed 1,843 supplied vector cases and all 12
integrated scenarios, with matching scenario digests and packet counts across
the three ISAs. The staged shell loops also passed both echo/close rounds.
These checks exercise caller integration but do not prove all inputs or all
caller states.

The x86 Lean development checks the candidate byte table, instruction offsets,
all individual instruction effects, and a conditional program-indexed replay
lemma. The latter assumes the selected instruction is reached at each step; it
does not establish that premise from the entry conditions. All completed Lean
lemmas report only `propext`, `Classical.choice`, and/or `Quot.sound`.

## Open verification work

No `equal` theorem has been established for this function on any ISA. In
particular, x86 reachability, final-state and observation guarantees remain to
be proved, and ARM64 and RISC-V expected statements and semantic proofs remain
to be developed. The linked-image checks are developer checks, not bindings to
a proved instruction execution theorem. Official CI replay, complete dependency
and statement review, actual runtime loader and permission correspondence,
caller proofs, and physical timing/speculation correspondence remain open.
