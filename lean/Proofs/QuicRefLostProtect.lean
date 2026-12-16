import Proofs.QuicRefLostLossData

namespace Quic.RefLost.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamLost.Linked (entry childPC sites Incoming text)
open Quic.StreamLoss.Registered (Loan calleeSize Holds frameSize stackLimit)

set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {z : LossLink d} {orig m : Bytes} {off : Address} {w : Loan}
variable {q : StreamLost.Request} {a : Input orig p}


def lossWrites (pr : Profile) (p : Buffers) (v : Address) : Prop :=
  p.ram.Contains v ∨ (p.stackWrite pr).Contains v ∧ v.toNat < (p.frameBase pr).toNat

theorem loss_mutable {v : Address} (h : lossWrites pr p v) : mutable pr p v :=
  h.imp_right And.left

theorem Geometry.slot_clear (g : Geometry pr p) {i j : Nat}
    (fit : inside (p.stackRead pr) (p.frameBase pr + BitVec.ofNat 64 i) 8)
    (bound : i+8 ≤ ownSize pr + pr.stack) (lt : j < 8) :
    ¬ lossWrites pr p (p.frameBase pr + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
  rintro (data|⟨_,hi⟩)
  · exact g.stateApart _ data (offset_in g.stackValid fit lt)
  · rw [BitVec.add_assoc,← BitVec.ofNat_add] at hi
    have ok : (Region.mk (p.frameBase pr) (ownSize pr + pr.stack)).Valid := by
      change (p.frameBase pr).toNat + (ownSize pr + pr.stack) ≤ 2^64
      rw [g.frame_nat]
      have h := g.stack_hi
      have r := g.space
      unfold totalSize at r
      omega
    have pos : (p.frameBase pr + BitVec.ofNat 64 (i+j)).toNat =
        (p.frameBase pr).toNat + (i+j) :=
      offset_nat ok (by change i+j+1 ≤ ownSize pr + pr.stack; omega) (by decide : 0 < 1)
    omega

theorem Handoff.lift (h : Handoff z a q m off w) {v : Address}
    (hit : (streamBuffers z p off).ram.Contains v ∨ ((streamBuffers z p off).stack pr).Contains v) :
    lossWrites pr p v := by
  rcases hit with st|stack
  · exact .inl (h.transfer.slot_contains h.geo st)
  have hi : v.toNat < ((streamBuffers z p off).stack pr).base.toNat + stackLimit pr := stack.2
  rw [h.geo.child_top] at hi
  exact .inr ⟨h.geo.child_stack stack,hi⟩

theorem Handoff.outputView (h : Handoff z a q m off w) {pr' : Profile}
    {c : StreamLoss.Registered.Data pr'} {result : Bytes}
    (profile : pr' = pr) (eq : c.b = streamBuffers z p off) (same : c.output = h.data.output)
    (written : ∀ i, c.outside i → result i = c.output i) :
    View p (stateBytes result p) (update (stateBytes orig p) (request orig p)) := by
  refine View.trans ?_ h.effect
  intro i hi
  unfold stateBytes
  rw [← same]
  apply written
  unfold StreamLoss.Registered.Data.outside
  subst pr'
  rw [eq]
  let v := p.state + BitVec.ofNat 64 i
  have fit : i + 1 ≤ p.ram.size := hi
  have nat : v.toNat = p.state.toNat+i := offset_nat h.geo.stateValid fit (by decide : 0 < 1)
  have here : p.ram.Contains v := by
    rw [Region.Contains,nat]; exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩
  by_cases lt : p.state.toNat + i < ((streamBuffers z p off).stack pr).base.toNat
  · exact .inl lt
  right
  apply Classical.byContradiction
  intro bad
  apply h.geo.stateApart _ here
  apply stack_in
  apply h.geo.child_stack (z := z) (off := off)
  have top := h.geo.child_top z off
  have sp := h.geo.child_nat
  change ¬ (p.childSP pr).toNat ≤ _ at bad
  change ((streamBuffers z p off).stack pr).base.toNat ≤ v.toNat ∧
    v.toNat < ((streamBuffers z p off).stack pr).base.toNat + stackLimit pr
  omega

end Quic.RefLost.Registered
