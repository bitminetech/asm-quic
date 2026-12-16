import Proofs.QuicRefAckedFacts
import Proofs.QuicRefAckedIsolation
import Proofs.QuicRefAckedEdges

namespace Quic.RefAcked.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
variable {p : Buffers} {pr : Profile} {l : Load pr} {d : Children l}

def resetWindow (pr : Profile) := pr.callLength + resetWidth pr

theorem Bound.reset_window (h : Bound d p) :
    inside (p.code pr) (d.load .reset).actualCall (resetWindow pr) := by
  rw [h.call]
  apply inside_offset h.valid
  · change Site.reset.offset pr + resetWindow pr ≤ (image pr).length
    cases pr <;> decide +kernel
  · cases pr <;> decide

theorem Bound.reset_extent (h : Bound d p) :
    (Region.mk (d.load .reset).actualCall (resetWindow pr)).Valid :=
  Nat.le_trans h.reset_window.2 h.valid

def flagsPtr (p : Buffers) (q : Address) := p.state + q + 48
def flagsRegion (p : Buffers) (q : Address) : Region := ⟨flagsPtr p q,8⟩

theorem flags_pos (p : Buffers) (q : Address) :
    flagsPtr p q = p.state + BitVec.ofNat 64 (StreamAdvance.flagsField q.toNat) := by
  change p.state + q + 48#64 = p.state + BitVec.ofNat 64 (q.toNat + 48)
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]

structure FlagSlot (p : Buffers) (q : Address) : Prop where
  fit : StreamAdvance.flagsField q.toNat + 8 ≤ p.extent
  aligned : (flagsPtr p q).toNat % 8 = 0
  area : inside p.ram (flagsPtr p q) 8

theorem Geometry.flags (g : Geometry pr p) {q : Address} (room : q.toNat+352 ≤ p.extent)
    (alignment : q.toNat % 8 = 0) : FlagSlot p q := by
  have fit : q.toNat + 48 + 8 ≤ p.extent := by omega
  refine ⟨fit,?_,?_⟩
  · rw [flags_pos]
    have eq : (p.state + BitVec.ofNat 64 (StreamAdvance.flagsField q.toNat)).toNat =
        p.state.toNat + (q.toNat+48) := offset_nat g.stateValid fit (by decide : 0 < 8)
    rw [eq]
    have base := g.aligned.1
    omega
  · rw [flags_pos]
    exact inside_offset g.stateValid fit (by decide)

variable {q : Address}

theorem FlagSlot.valid (f : FlagSlot p q) (g : Geometry pr p) :
    (flagsRegion p q).Valid := Nat.le_trans f.area.2 g.stateValid

theorem FlagSlot.contains (f : FlagSlot p q) {v : Address}
    (hit : (flagsRegion p q).Contains v) : p.ram.Contains v :=
  ⟨Nat.le_trans f.area.1 hit.1,Nat.lt_of_lt_of_le hit.2 f.area.2⟩

theorem FlagSlot.protected (f : FlagSlot p q) (g : Geometry pr p) (h : Bound d p) :
    (flagsRegion p q).Disjoint ⟨(d.load .reset).actualCall,resetWindow pr⟩ := by
  intro v data code
  exact g.codeApart _ (by simp : p.ram ∈ _) v (f.contains data)
    ⟨Nat.le_trans h.reset_window.1 code.1,Nat.lt_of_lt_of_le code.2 h.reset_window.2⟩

end Quic.RefAcked.Registered
