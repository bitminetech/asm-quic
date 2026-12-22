import Proofs.QuicSendVNRoute
namespace Quic.SendVN
open Quic.Baseline
open Quic.Action.Registered (addressNat inBounds)

variable {l : Layout} {p : Pointers} {sf valid : Address → Prop}
variable {rd : Words} {a : Address}

theorem Geometry.keyNat (g : Geometry rd p l sf valid) :
    (p.node+224).toNat = p.node.toNat+224 :=
  addressNat (base:=p.node) (i:=224) (by have := g.node.bound;omega)

theorem Geometry.ctrNat (g : Geometry rd p l sf valid) :
    (p.node+256).toNat = p.node.toNat+256 :=
  addressNat (base:=p.node) (i:=256) (by have := g.node.bound;omega)

theorem Geometry.keySlice (g : Geometry rd p l sf valid) :
    Slice (fun a => sf a ∧ Outside a l.actions l.extent ∧ valid a) (p.node+224) 40 := by
  have := g.keyNat
  have := g.node.bound
  exact ⟨by omega,fun a ha => g.node.allowedAt _ (by omega)⟩

theorem Geometry.keyFree (g : Geometry rd p l sf valid) {i : Nat} (hi : i < 32) :
    Clear p l sf (offset (p.node+224) i) := by
  have := g.keySlice.get i (by omega)
  refine ⟨this.1,?_,this.2.1⟩
  unfold Outside
  rw [g.ctrNat]
  left
  change (Quic.Action.Registered.address (p.node+224) i).toNat < _
  rw [addressNat (by have := g.keySlice.bound;omega),g.keyNat];omega

theorem Slot.dstNat (h : Slot l p sf valid) : (l.slot+64).toNat = l.slot.toNat+64 :=
  h.atNat (i:=64) (by have := h.low;omega)

theorem Slot.dstEnd (h : Slot l p sf valid) : (l.slot+64).toNat+1 ≤ 2^64 := by
  have := h.low
  have := h.bytes.bound
  rw [h.dstNat];omega

theorem Slot.dstFree (h : Slot l p sf valid) (sep : Outside a l.actions l.extent) :
    Outside a (l.slot+64) 1 := by
  have room : l.used + l.size ≤ l.extent := h.fit
  have := h.low
  have := h.start
  unfold Outside at *
  rw [h.dstNat]
  omega

theorem Slot.dstSlice (h : Slot l p sf valid) :
    Slice (fun a => sf a ∧ Outside a (p.node+256) 8 ∧ valid a) (l.slot+64) 1 := by
  refine ⟨h.dstEnd,fun a ha => h.bytes.allowedAt _ ?_⟩
  rw [h.dstNat] at ha
  have := h.low;omega

end Quic.SendVN
