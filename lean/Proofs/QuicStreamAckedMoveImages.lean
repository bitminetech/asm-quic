import Proofs.QuicStreamAckedMoveBinding

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers} {b : Bool}
variable {v : Address} {n : Nat}

namespace Engines
variable (eng : Engines d p) (bound : Bound d p)
include eng bound

theorem body (b : Bool) : protectedCode p pr
    ⟨(d.load (moveSite b)).actualEntry,(StreamAdvance.Registered.fetchImage pr).length⟩ := by
  rw [bound.dest]
  exact (eng.images b).1

theorem heapImage : protectedCode p pr ⟨eng.heap.actualEntry,StreamAdvance.Registered.heapText pr⟩ := by
  rw [eng.heapEntry bound false]
  exact (eng.images false).2.1

theorem removeImage :
    protectedCode p pr ⟨eng.remove.actualEntry,StreamAdvance.Registered.removeText pr⟩ := by
  rw [eng.removeEntry bound false]
  exact (eng.images false).2.2.1

end Engines

theorem text_protected {r : Region} (code : protectedCode p pr r)
    (hit : r.Contains v) : ¬ mutable pr p v := by
  rintro (st|sp)
  · exact code.2.1 v st hit
  · exact code.2.2.1 v (stack_in sp) hit

theorem text_at {r : Region} (code : protectedCode p pr r) (i : Nat)
    (fit : i < r.size) : ¬ mutable pr p (r.base + BitVec.ofNat 64 i) :=
  text_protected code (offset_in code.1
    (show inside r r.base r.size from ⟨Nat.le_refl _,Nat.le_refl _⟩) fit)

end Quic.StreamAcked.Registered
