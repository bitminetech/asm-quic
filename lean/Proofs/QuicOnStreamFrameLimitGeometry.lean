import Proofs.QuicOnStreamFrameCredit

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subvalid)

variable {p : Profile} {b : Buffers} {m : Bytes} (r : Resources b m)

theorem limitGeometry (g : Geometry p b) (nz : (resolved r).offset ≠ 0) :
    RxLimits.Geometry p (limitKey r p) := by
  have slot := slotIn r g nz
  have owner := connIn r g nz
  have receive := (receiveArea g).1
  have out := g.answerWords.1
  have stack := Geometry.inStack g.nested
  have resume := limitReturnIn g
  have body : b.code p ∈ b.images p := List.mem_cons_self
  have code : b.limitsCode p ∈ b.images p := by simp [Buffers.images]
  have included : RxLimits.codeRegion p (limitKey r p) ∈ b.images p := code
  have separate : (b.code p).Disjoint (b.limitsCode p) :=
    (List.pairwise_cons.mp g.images_apart).1 _ (by simp)
  refine ⟨g.executable code, subvalid g.state slot, subvalid g.state owner, subvalid g.stack receive,
    subvalid g.answer out, subvalid g.stack stack, ?_, ?_, ?_, g.outputAlign, ?_⟩
  · change (pointer r).toNat % 8 = 0
    rw [pointerNat r g nz]
    have := (selected_bounds r nz).2
    have := g.stateAlign
    omega
  · change (connection r).toNat % 8 = 0
    rw [connectionNat r g nz]
    have := (connectionBounds r nz).2
    have := g.stateAlign
    omega
  · exact (receiveArea g).2.2
  · simp [List.pairwise_cons, List.forall_mem_cons]
    refine ⟨⟨slotsDisjoint r g nz,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_⟩,
      ⟨?_,?_,?_⟩, ⟨?_,?_⟩, ?_⟩
    · exact fun z hx hy => g.stateApart (by simp) z (submem slot hx) (submem receive hy)
    · exact fun z hx hy => g.stateApart (by simp) z (submem slot hx) (submem out hy)
    · exact fun z hx hy => g.stateApart (by simp [included]) z (submem slot hx) hy
    · exact fun z hx hy => g.stateApart (by simp) z (submem slot hx) (submem stack hy)
    · exact fun z hx hy => g.stateApart (by simp [body]) z (submem slot hx) (submem resume hy)
    · exact fun z hx hy => g.stateApart (by simp) z (submem owner hx) (submem receive hy)
    · exact fun z hx hy => g.stateApart (by simp) z (submem owner hx) (submem out hy)
    · exact fun z hx hy => g.stateApart (by simp [included]) z (submem owner hx) hy
    · exact fun z hx hy => g.stateApart (by simp) z (submem owner hx) (submem stack hy)
    · exact fun z hx hy => g.stateApart (by simp [body]) z (submem owner hx) (submem resume hy)
    · exact fun z hx hy => g.answerApart (by simp) z (submem out hy) (submem receive hx)
    · exact fun z hx hy => g.stackApart included z (submem receive hx) hy
    · exact by
        intro z hx hy
        have lo : (b.limitArgs p).toNat ≤ z.toNat := hx.1
        have hi : z.toNat < (b.childSP p).toNat + p.stack := hy.2
        have := (receiveArea g).2.1
        have room := g.below
        unfold writable at room
        have := g.fp_nat
        have := g.child_nat
        omega
    · exact fun z hx hy => g.stackApart body z (submem receive hx) (submem resume hy)
    · exact fun z hx hy => g.answerApart (by simp [included]) z (submem out hx) hy
    · exact fun z hx hy => g.answerApart (by simp) z (submem out hx) (submem stack hy)
    · exact fun z hx hy => g.answerApart (by simp [body]) z (submem out hx) (submem resume hy)
    · exact fun z hx hy => g.stackApart (by simp [included]) z (submem stack hy) hx
    · exact fun z hx hy => separate z (submem resume hy) hx
    · exact fun z hx hy => g.stackApart (by simp [body]) z (submem stack hx) (submem resume hy)

end Quic.OnStreamFrame.Registered
