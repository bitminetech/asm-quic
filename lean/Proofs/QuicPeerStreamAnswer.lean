import Proofs.QuicPeerStreamSaving

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {v x : Address}

theorem Geometry.answerWords (g : Geometry p b) :
    inside b.answer b.output 8 ∧ inside b.answer (b.output+8) 8 ∧
    (b.output+8).toNat = b.output.toNat+8 ∧ (b.output+8).toNat % 8 = 0 := by
  have pos : (b.output+8).toNat = b.output.toNat+8 :=
    offset_nat (d := 8) (w := 8) g.answer (by change 8+8 ≤ 16; decide) (by decide)
  have := g.outputAlign
  refine ⟨⟨Nat.le_refl _,?_⟩,⟨?_,?_⟩,pos,?_⟩ <;> simp only [Buffers.answer,pos] <;> omega

theorem View.answer (h : View b mem m) (g : Geometry p b) (ok : inside b.answer v 8)
    (w : Address) : View b (written mem v w) m := by
  intro z hz
  rw [← h z hz]
  unfold written Write.apply
  dsimp only
  rw [if_neg]
  intro overlap
  have hit := submem ok (x := z) overlap
  rcases hz with a|a
  · exact g.eventApart (by simp) z a hit
  · exact g.stateApart (by simp) z a hit

theorem answer_preserves (g : Geometry p b) (ok : inside b.answer v 8)
    (stack : inside (b.stack p) x 8) (mem : Bytes) (w : Address) :
    wordAt (written mem v w) x = wordAt mem x := by
  apply wordPreserved
  have apart := g.answerApart (r := b.stack p) (by simp)
  by_cases lower : v.toNat ≤ x.toNat
  · left
    apply Nat.le_of_not_lt
    intro overlap
    exact apart x (submem ok (x := x) ⟨lower,overlap⟩)
      (submem stack (x := x) ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 8; decide)⟩)
  · right
    apply Nat.le_of_not_lt
    intro overlap
    exact apart v (submem ok (x := v) ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 8; decide)⟩)
      (submem stack (x := v) ⟨by change x.toNat ≤ v.toNat; omega,overlap⟩)

end Quic.PeerStream.Registered
