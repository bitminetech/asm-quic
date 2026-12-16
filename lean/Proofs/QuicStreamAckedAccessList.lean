import Proofs.QuicStreamAckedInvoke

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.RangesAdd (Interval)

variable {pr : Profile} {s : Nat} {m u : Bytes} {xs : List Interval}
variable {p : Buffers} {r : Interval} {i w : Nat}

theorem Geometry.argument (g : Geometry pr p) (fit : i+w ≤ 24) :
    ((p.arg pr) + BitVec.ofNat 64 i).toNat = (p.arg pr).toNat + i ∧
      inside (p.stackRead pr) (p.arg pr + BitVec.ofNat 64 i) w := by
  have room := g.stack_read g.arg_area
  have size : (p.arg pr).toNat + 32 ≤ 2^64 := Nat.le_trans room.2 g.stackValid
  have eq : (p.arg pr + BitVec.ofNat 64 i).toNat = (p.arg pr).toNat + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have lo := room.1
  have hi := room.2
  exact ⟨eq,by unfold inside; omega⟩

theorem Handoff.listArea (h : Handoff pr p s u m r xs) (fit : i+w ≤ 104) :
    (p.listPtr s + BitVec.ofNat 64 i).toNat = (p.listPtr s).toNat + i ∧
      inside p.ram (p.listPtr s + BitVec.ofNat 64 i) w := by
  have size : p.state.toNat + p.extent ≤ 2^64 := h.geometry.stateValid
  have base : (p.listPtr s).toNat = p.state.toNat + (s+200) := h.listBase
  have bound := h.fit
  have eq : (p.listPtr s + BitVec.ofNat 64 i).toNat = (p.listPtr s).toNat + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ⟨eq,by unfold inside; simp only [Buffers.ram]; omega⟩

theorem Handoff.alignedList (h : Handoff pr p s u m r xs) :
    (p.listPtr s).toNat % 8 = 0 := by
  have a := h.aligned
  have b := h.geometry.aligned.1
  rw [h.listBase,StreamAdvance.ranges]
  omega

end Quic.StreamAcked.Registered
