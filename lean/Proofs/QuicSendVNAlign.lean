import Proofs.QuicSendVNSpan
namespace Quic.SendVN
open Quic.Baseline
open Quic.Action.Registered (addressNat)

def alignedPair (x y : Address) := x.toNat%8 = 0 ∧ y.toNat%8 = 0

instance (x y : Address) : Decidable (alignedPair x y) := inferInstanceAs (Decidable (x.toNat%8 = 0 ∧ y.toNat%8 = 0))

theorem lowZero (v : Address) : v &&& 7 = 0 ↔ v.toNat % 8 = 0 := by
  rw [lowMask]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · intro h
    rw [h];rfl

theorem pairZero (x y : Address) : (x ||| y) &&& 7 = 0 ↔ alignedPair x y := by
  have dist : (x ||| y) &&& 7 = (x &&& 7) ||| (y &&& 7) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases (7 : Address).getLsbD i <;> rfl
  rw [dist,alignedPair,← lowZero,← lowZero]
  constructor
  · intro h
    constructor
    · have := congrArg (fun a => (x &&& 7) ||| a) h
      dsimp only at this
      rw [← BitVec.or_assoc,BitVec.or_self,h] at this
      exact BitVec.or_zero.symm.trans this.symm
    · have := congrArg (fun a => a ||| (y &&& 7)) h
      dsimp only at this
      rw [BitVec.or_assoc,BitVec.or_self,h] at this
      exact BitVec.zero_or.symm.trans this.symm
  · rintro ⟨hx,hy⟩
    rw [hx,hy];rfl

variable {l : Layout} {p : Pointers} {sf valid : Address → Prop} {rd : Words}

theorem Slot.routeAligned (h : Slot l p sf valid) (g : Geometry rd p l sf valid) :
    alignedPair (offset l.slot 24) (p.event+24) := by
  have ev : (p.event+24).toNat = p.event.toNat+24 :=
    addressNat (base:=p.event) (i:=24) (by have := g.event.bound;omega)
  have := h.low
  have := h.aligned
  have := g.eventAlign
  rw [alignedPair,h.atNat (by omega),ev];omega

theorem Slot.sourceUnaligned (h : Slot l p sf valid) :
    ¬ alignedPair (offset l.slot 70) l.scid := by
  have := h.low
  have := h.aligned
  rw [alignedPair,h.atNat (by omega)];omega

end Quic.SendVN
