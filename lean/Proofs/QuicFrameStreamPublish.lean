import Proofs.QuicFrameStreamAfter

namespace Quic.FrameStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (Spill written wordAt wordWritten wordPreserved submem)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {r : Resources b m}

structure Published (o : Owned r) (t : Bytes) : Prop where
  arena : Outcome o (view t b.state)
  code : wordAt t b.output = BitVec.ofNat 64 (expected o).error
  next : wordAt t (b.output+8) = BitVec.ofNat 64 (expected o).next

open Quic.HeapAlloc.Registered (offset_nat offset_in)

theorem Geometry.answerWords (g : Geometry p b) :
    inside b.answer b.output 8 ∧ inside b.answer (b.output+8) 8 ∧
    (b.output+8).toNat = b.output.toNat+8 ∧ (b.output+8).toNat % 8 = 0 := by
  have pos : (b.output+8).toNat = b.output.toNat+8 :=
    offset_nat (d := 8) (w := 8) g.answer (by change 8+8 ≤ 16; decide) (by decide)
  have := g.outputAlign
  refine ⟨⟨Nat.le_refl _,?_⟩,⟨?_,?_⟩,pos,?_⟩ <;> simp only [Buffers.answer,pos] <;> omega

variable {v x : Address}

theorem apartWords {a c : Region} (dis : a.Disjoint c) (l : inside a v 8) (r : inside c x 8) :
    v.toNat + 8 ≤ x.toNat ∨ x.toNat + 8 ≤ v.toNat := by
  by_cases h : x.toNat ≤ v.toNat
  · right
    apply Nat.le_of_not_lt
    intro hit
    exact dis v (submem l ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < (8 : Nat); decide)⟩) (submem r ⟨h,hit⟩)
  · left
    apply Nat.le_of_not_lt
    intro hit
    exact dis x (submem l ⟨Nat.le_of_not_ge h,hit⟩)
      (submem r ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < (8 : Nat); decide)⟩)

def publish (b : Buffers) (h : Header) (mem : Bytes) :=
  written mem (b.output+8) (BitVec.ofNat 64 h.next)

theorem publishWords {o : Owned r} {h : Header} (g : Geometry p b)
    (ok : decoded r = some h) (d : Answer o mem) :
    Published o (publish b h mem) := by
  constructor
  · intro i hi
    apply Eq.trans _ (d.arena i hi)
    have hit := offset_in g.state (a := b.state) (w := b.extent) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
    have away := g.stateApart List.mem_cons_self _ hit
    have index : (b.state + BitVec.ofNat 64 i).toNat = b.state.toNat + i :=
      offset_nat (d := i) (w := 1) g.state hi (by decide)
    unfold view publish written Write.apply
    dsimp only
    rw [if_neg]
    intro bad
    apply away
    apply submem g.answerWords.2.1
    change (b.output+8).toNat ≤ (b.state + BitVec.ofNat 64 i).toNat ∧
      (b.state + BitVec.ofNat 64 i).toNat < (b.output+8).toNat + 8
    rwa [index]
  · have next := g.answerWords.2.2.1
    rw [publish,wordPreserved _ _ _ _ (.inr (by omega)),d.error]
  · unfold decoded at ok
    rw [publish,wordWritten,expected,reference,ok]
    rfl

theorem publishSaved {base : Address} {saved : List Address} (g : Geometry p b)
    (cell : ∀ i < saved.length, inside (b.stack p) (base + BitVec.ofNat 64 (8*i)) 8)
    (spill : Spill base saved mem) (h : Header) : Spill base saved (publish b h mem) := by
  intro i hi
  have dis := g.answerApart (r := b.stack p) (by simp)
  rw [publish,wordPreserved _ _ _ _ (apartWords dis g.answerWords.2.1 (cell i hi)),spill i hi]

end Quic.FrameStream.Registered
