import Proofs.QuicStreamOutRemovePost
import Expected.QuicStreamOutRemoveCall

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subinside submem subvalid)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)

variable {p : Profile} {b : Buffers} {v : Address} {i : Nat}

def lossSlots (b : Buffers) : Region := ⟨b.stream+136,64⟩

theorem Geometry.lossBounds (g : Geometry p b) :
    inside b.state (b.stream+136) 64 :=
  subinside g.streamRange (inside_offset g.slot (d := 136) (by change 136+64 ≤ 352;decide) (by decide))

theorem Geometry.lossSlotsValid (g : Geometry p b) : (lossSlots b).Valid :=
  subvalid g.state g.lossBounds

theorem Geometry.countInside (g : Geometry p b) : inside b.state (listBase b) 1 :=
  subinside g.streamRange (inside_offset g.slot (d := 128) (by change 128+1 ≤ 352;decide) (by decide))

theorem Geometry.countWrite (p : Profile) (b : Buffers) : writes p b (listBase b) 1 :=
  .inl ⟨⟨b.stream+128,1⟩,by simp [Buffers.changed],includes (by decide)⟩

theorem Geometry.lossEndpoint (g : Geometry p b) (slot : Nat) (half : Address)
    (fit : slot < 4) (part : half = 0 ∨ half = 8) :
    let v := listBase b + 8 + BitVec.ofNat 64 (16*slot) + half
    inside (lossSlots b) v 8 ∧ v.toNat % 8 = 0 := by
  have bound (n : Nat) (h : n+8 ≤ 64) (al : n%8 = 0) :
      inside (lossSlots b) (b.stream+136+BitVec.ofNat 64 n) 8 ∧
      (b.stream+136+BitVec.ofNat 64 n).toNat % 8 = 0 := by
    refine ⟨inside_offset g.lossSlotsValid h (by decide),?_⟩
    change (b.stream+BitVec.ofNat 64 136+BitVec.ofNat 64 n).toNat % 8 = 0
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact g.streamAligned (by omega) (by omega)
  have eq : listBase b+8 = b.stream+136 := by unfold listBase;rw [BitVec.add_assoc];rfl
  dsimp only
  rw [eq]
  rcases part with rfl | rfl
  · rw [show (0 : Address) = 0#64 by rfl, BitVec.add_zero];exact bound _ (by omega) (by omega)
  · change inside _ (_ + _ + BitVec.ofNat 64 8) _ ∧ (_ + _ + BitVec.ofNat 64 8).toNat % 8 = 0
    rw [BitVec.add_assoc (b.stream+136),← BitVec.ofNat_add]
    exact bound _ (by omega) (by omega)

theorem lossWrite (p : Profile) (h : inside (lossSlots b) v 8) : writes p b v 8 :=
  .inl ⟨lossSlots b,by simp [Buffers.changed,lossSlots],h⟩

theorem RemoveText.away (z : RemoveText p b) (here : (removeCode p b).Contains v) :
    v ≠ listBase b ∧ ¬ (lossSlots b).Contains v := by
  have clean := (z.protectedData _ here).1
  refine ⟨?_,clean (lossSlots b) (by simp [Buffers.changed,lossSlots])⟩
  intro eq
  apply clean ⟨b.stream+128,1⟩ (by simp [Buffers.changed])
  rw [eq]
  simp [Region.Contains,listBase]

end Quic.StreamOut.Registered
