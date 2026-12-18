import Proofs.QuicDerTimeWorkspace

namespace Quic.DerTime.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written Spill submem subvalid wordPreserved wordWritten)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {v x base : Address} {saved : List Address}

def delivered (b : Buffers) (m : Bytes) (r : Result) :=
  written (written m b.output r.valid) (b.output+8) r.seconds

theorem Geometry.outputCells (g : Geometry p b) :
    inside b.answer b.output 8 ∧ inside b.answer (b.output+8) 8 ∧
      (b.output+8).toNat = b.output.toNat+8 := by
  have fit : 8+8 ≤ b.answer.size := by change _ ≤ 16;decide
  have first : inside b.answer (b.output+0#64) 8 :=
    inside_offset g.answer (d := 0) (by change 0+8 ≤ 16;decide) (by decide)
  rw [BitVec.add_zero] at first
  exact ⟨first,inside_offset g.answer fit (by decide),offset_nat g.answer fit (by decide)⟩

theorem View.answer (h : View b m orig) (g : Geometry p b)
    (ok : inside b.answer v 8) (w : Address) :
    View b (written m v w) orig := by
  intro x hx
  rw [←h x hx]
  unfold written Write.apply
  dsimp only
  rw [if_neg]
  intro overlap
  have hit := submem ok (x := x) overlap
  rcases hx with a|a
  · exact g.separate _ (by simp [Buffers.writes]) _ (by simp [Buffers.inputs]) x hit a
  · exact g.separate _ (by simp [Buffers.writes]) _ (by simp [Buffers.inputs]) x hit a

theorem answer_preserves {r : Region} (ok : inside b.answer v 8)
    (apart : b.answer.Disjoint r) (slot : inside r x 8) (mem : Bytes) (w : Address) :
    wordAt (written mem v w) x = wordAt mem x := by
  apply wordPreserved
  by_cases lower : v.toNat ≤ x.toNat
  · left
    apply Nat.le_of_not_lt
    intro overlap
    exact apart x (submem ok (x := x) ⟨lower,overlap⟩)
      (submem slot (x := x) ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 8; decide)⟩)
  · right
    apply Nat.le_of_not_lt
    intro overlap
    exact apart v (submem ok (x := v) ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 8; decide)⟩)
      (submem slot (x := v) ⟨by change x.toNat ≤ v.toNat; omega,overlap⟩)

theorem deliveredSaved (g : Geometry p b) (h : Retained p b base saved orig m) (r : Result)
    (slots : ∀ i, i < saved.length → inside (b.stack p) (base + BitVec.ofNat 64 (8*i)) 8) :
    View b (delivered b m r) orig ∧ Spill base saved (delivered b m r) := by
  have apart : b.answer.Disjoint (b.stack p) :=
    (List.pairwise_cons.mp g.apart).1 _ (by simp [Buffers.writes])
  obtain ⟨a,c,_⟩ := g.outputCells
  refine ⟨(h.view.answer g a _).answer g c _,?_⟩
  intro i hi
  unfold delivered
  rw [answer_preserves c apart (slots i hi),answer_preserves a apart (slots i hi),h.spill i hi]

theorem deliveredWords (g : Geometry p b) (m : Bytes) (r : Result) :
    BitVec.ofNat 64 (readLE (delivered b m r) (b.output.toNat + 0) 8) = r.valid ∧
    BitVec.ofNat 64 (readLE (delivered b m r) (b.output.toNat + 8) 8) = r.seconds := by
  have eq := g.outputCells.2.2
  rw [←eq]
  unfold delivered
  exact ⟨(wordPreserved _ _ _ _ (.inr (Nat.le_of_eq eq.symm))).trans (wordWritten _ _ _),wordWritten _ _ _⟩

end Quic.DerTime.Registered
