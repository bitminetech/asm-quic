import Expected.QuicDiscardSpaceInput

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc

/-- Public allocator metadata. Block order in the witness list, heap usage
    and all payload contents are deliberately absent. -/
structure Topology where
  start : Nat
  top : Nat
  member : Block → Prop
  lists : Nat → List Nat

def topology {m : Bytes} {n : Nat} (h : Heap m n) : Topology :=
  ⟨h.start,h.top,(· ∈ h.blocks),h.freeList⟩

end Quic.DiscardSpace.Registered
