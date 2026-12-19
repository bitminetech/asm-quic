# RV64 RAM grants at call entry

The caller identifies the live Sail machine at each call. The platform supplies
the translation and ordinary RAM permissions for that machine. In
`StableOrdinaryRAM` and `StableWordRAM`, the source of a transported grant is
this particular machine. A machine with unrelated page tables can have
different physical aliases and permissions.

The caller must establish that the protected physical bytes and translation
controls survive each step that reuses a grant. The proof supplies those
equalities, the original read or store permission and, for a read, membership
in the declared access scope. The platform promises the corresponding
permission at the destination. The proof must also establish the separation
of writable storage from the protected bytes. Virtual address separation
alone cannot establish physical separation.

At a nested call the proof derives the child frame from the caller's execution.
This includes the jump into a tail callee and any preceding stack writes.
A child therefore gets grants for its live registers and current RAM.
The `quic_vlen` and `quic_vput` scopes cover the instruction sites and
two- or four-byte fetch granules, including a possible upper halfword.
The registered `quic_vput` caller also covers its incoming linked call.
