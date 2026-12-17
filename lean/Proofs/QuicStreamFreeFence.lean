import Proofs.QuicStreamFreeNested
import Proofs.QuicStreamFreeSite

namespace Quic.StreamFree.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)

variable {prof : Profile} {p : Buffers} {v : Address}

def mutableAt (prof : Profile) (p : Buffers) (v : Address) :=
  p.stateRegion.Contains v ∨ (p.stackWrite prof).Contains v

theorem stack_covered (h : (p.stackWrite prof).Contains v) :
    (p.stackRead prof).Contains v := by
  exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (by
    simp only [Buffers.stackWrite, Buffers.stackRead]; omega)⟩

theorem Geometry.immutable (g : Geometry prof p) {r : Region} (code : r ∈ p.images prof)
    (hv : r.Contains v) : ¬ mutableAt prof p v := by
  rintro (state|stack)
  · exact g.stateApart r (List.mem_cons_of_mem _ code) v state hv
  · exact g.stackApart r code v (stack_covered stack) hv

theorem Geometry.text (g : Geometry prof p) (part : Part) {n : Nat}
    (lt : n < (part.region prof p).size) :
    ¬ mutableAt prof p ((part.region prof p).base + BitVec.ofNat 64 n) :=
  g.immutable (part.member prof p) (g.site part lt)

end Quic.StreamFree.Registered
