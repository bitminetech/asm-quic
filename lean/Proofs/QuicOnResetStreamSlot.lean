import Proofs.QuicOnResetStreamAfter

namespace Quic.OnResetStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordPreserved submem subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.PeerStream.Registered (Agree resolvedSlot)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {v x : Address}

theorem Geometry.answerWords (g : Geometry p b) :
    inside b.answer b.output 8 ∧ inside b.answer (b.output+8) 8 ∧
    (b.output+8).toNat = b.output.toNat+8 ∧ (b.output+8).toNat % 8 = 0 := by
  have pos : (b.output+8).toNat = b.output.toNat+8 :=
    offset_nat (d := 8) (w := 8) g.answer (by change 8+8 ≤ 16; decide) (by decide)
  have := g.outputAlign
  refine ⟨⟨Nat.le_refl _,?_⟩,⟨?_,?_⟩,pos,?_⟩ <;> simp only [Buffers.answer,pos] <;> omega

theorem arena_preserves {r : Region} (ok : inside b.arena v 8)
    (apart : b.arena.Disjoint r) (slot : inside r x 8) (mem : Bytes) (w : Address) :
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

def selected (r : Resources b m) := BitVec.ofNat 64 (resolved r).offset
def pointer (r : Resources b m) := b.state + selected r

variable (r : Resources b m)

theorem errorCode_lt : r.errorCode.val < 2^64 := by have := r.errorCode.isLt; omega

theorem selected_bounds (nz : (resolved r).offset ≠ 0) :
    (resolved r).offset + 352 ≤ b.extent ∧ (resolved r).offset % 8 = 0 := by
  obtain ⟨i,ok,hit,_⟩ := resolvedSlot r.peer nz
  unfold resolved
  rw [hit]
  exact (r.peer.input.bounds.slot_fit ok).2

theorem selected_zero (g : Geometry p b) : selected r = 0 ↔ (resolved r).offset = 0 := by
  by_cases h : (resolved r).offset = 0
  · simp [selected,h]
  have valid : b.state.toNat + b.extent ≤ 2^64 := g.state
  have := selected_bounds r h
  have lt : (resolved r).offset < 2^64 := by omega
  simp only [selected,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  rfl

end Quic.OnResetStream.Registered
