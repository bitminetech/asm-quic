import Proofs.QuicStreamAckedHandoff

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.StreamAdvance
open Quic.RangesAdd (active Interval wellFormed)
open Quic.RangesAdd.Registered (Loans listLoan)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.HeapFree.Registered (inside)

variable {m u : Bytes} {p : Buffers} {s : Nat} {r : Interval} {xs : List Interval}
variable {pr : Profile} {l : Load pr}

theorem Geometry.arg_nat (g : Geometry pr p) :
    (p.arg pr).toNat = (p.frameBase pr).toNat + localStart pr :=
  offset_nat g.frame_valid (by change localStart pr + 32 ≤ ownSize pr; cases pr <;> decide)
    (by decide : 0 < 32)

theorem Geometry.child_nat (g : Geometry pr p) :
    (p.childSP pr).toNat + pr.stack = (p.frameBase pr).toNat := by
  have n := g.space
  have eq := g.frame_nat
  unfold Buffers.childSP
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
  have step : pr.stack ≤ StreamLoss.Registered.stackLimit pr := by cases pr <;> decide
  have hi := (p.frameBase pr).isLt
  unfold totalSize at n
  omega

theorem Geometry.child_area (g : Geometry pr p) :
    inside (p.stackWrite pr) (p.childSP pr) pr.stack := by
  have n := g.space
  have eq := g.frame_nat
  have base := g.child_nat
  have step : pr.stack ≤ StreamLoss.Registered.stackLimit pr := by cases pr <;> decide
  unfold inside
  rw [g.stack_nat]
  change _ ∧ _ ≤ _ + totalSize pr
  unfold totalSize at *
  omega

theorem Geometry.arg_area (g : Geometry pr p) :
    inside (p.stackWrite pr) (p.arg pr) 32 :=
  g.in_frame (by cases pr <;> decide) (by decide)

theorem Geometry.child_align (g : Geometry pr p) (align : p.sp.toNat % 16 = pr.stack) :
    (p.childSP pr).toNat % 16 = pr.stack := by
  have hi := g.frame_align align
  have base := g.child_nat
  have step : pr.stack = 0 ∨ pr.stack = 8 := by cases pr <;> decide
  omega

theorem Geometry.arg_align (g : Geometry pr p) (align : p.sp.toNat % 16 = pr.stack) :
    (p.arg pr).toNat % 8 = 0 := by
  have hi := g.frame_align align
  rw [g.arg_nat]
  have step : localStart pr % 8 = 0 := by cases pr <;> decide
  omega

namespace Handoff
variable (h : Handoff pr p s u m r xs)
include h

theorem listInside (l : Load pr) :
    ∀ a, (listLoan u (addLayout p s l)).Contains a → p.ram.Contains a := by
  have fit := h.fit
  intro a ha
  simp only [Region.Contains,listLoan,h.listSize] at ha
  simp only [addLayout,h.listBase,ranges] at ha
  change p.state.toNat ≤ a.toNat ∧ a.toNat < p.state.toNat+p.extent
  omega

theorem loans (l : Load pr) (text : List UInt8) (align : p.sp.toNat % 16 = pr.stack)
    (code : (Region.mk l.actualEntry text.length).Valid)
    (apart : p.ram.Disjoint ⟨l.actualEntry,text.length⟩)
    (resume : ¬ (Region.mk l.actualEntry text.length).Contains (continuation l)) :
    Loans pr text u (addLayout p s l) := by
  have g := h.geometry
  have stack := g.stackValid
  have arg := g.stack_read g.arg_area
  have child := g.stack_read g.child_area
  have ram : p.state.toNat+p.extent ≤ 2^64 := g.stateValid
  have fit := h.fit
  have size := h.listSize l
  constructor
  · simp only [Region.Valid,listLoan,size]
    simp only [addLayout,h.listBase,ranges]
    omega
  · change (p.arg pr).toNat+24 ≤ 2^64
    exact Nat.le_trans (by omega) (Nat.le_trans arg.2 stack)
  · exact code
  · exact Nat.le_trans child.2 stack
  · change (p.listPtr s).toNat % 8 = 0
    rw [h.listBase,ranges]
    have := h.aligned
    have := g.aligned.1
    omega
  · exact g.arg_align align
  · exact g.child_align align
  · intro a ha hb
    apply g.stateApart a (h.listInside l a ha)
    change (p.arg pr).toNat ≤ a.toNat ∧ a.toNat < (p.arg pr).toNat+24 at hb
    exact ⟨Nat.le_trans arg.1 hb.1,Nat.lt_of_lt_of_le (by omega) arg.2⟩
  · exact fun a ha => apart a (h.listInside l a ha)
  · intro a ha hb
    apply g.stateApart a (h.listInside l a ha)
    change (p.childSP pr).toNat ≤ a.toNat ∧ a.toNat < (p.childSP pr).toNat+pr.stack at hb
    exact ⟨Nat.le_trans child.1 hb.1,Nat.lt_of_lt_of_le hb.2 child.2⟩
  · exact resume
  · dsimp only
    intro _ _
    change wellFormed (active u (p.listPtr s).toNat)
    rw [h.intervals]
    exact h.order

end Handoff
end Quic.StreamAcked.Registered
