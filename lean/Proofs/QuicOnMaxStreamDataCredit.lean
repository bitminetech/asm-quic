import Proofs.QuicOnMaxStreamDataAfter

namespace Quic.OnMaxStreamData.Registered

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

def resolved (r : Resources b m) := PeerStream.Registered.expected r.peer
def selected (r : Resources b m) := BitVec.ofNat 64 (resolved r).offset
def location (r : Resources b m) := b.state + selected r + 120
def previous (r : Resources b m) := readLE (resolved r).arena ((resolved r).offset + 120) 8
def chosen (r : Resources b m) := BitVec.ofNat 64 (credit (resolved r) r.maximum)

variable (r : Resources b m)

theorem previous_lt : previous r < 2^64 := Quic.StreamDropRx.readLE_bound _ _ 8
theorem maximum_lt : r.maximum.val < 2^64 := by have := r.maximum.isLt; omega

theorem chosen_value : (chosen r).toNat = credit (resolved r) r.maximum := by
  unfold chosen
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  change max (previous r) r.maximum.val < 2^64
  have := previous_lt r
  have := maximum_lt r
  omega

theorem select_credit :
    (if BitVec.ofNat 64 (previous r) < BitVec.ofNat 64 r.maximum.val then
      BitVec.ofNat 64 r.maximum.val else BitVec.ofNat 64 (previous r)) = chosen r := by
  change (if (BitVec.ofNat 64 (previous r)).toNat < (BitVec.ofNat 64 r.maximum.val).toNat then
    _ else _) = BitVec.ofNat 64 (max (previous r) r.maximum.val)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (previous_lt r),
    Nat.mod_eq_of_lt (maximum_lt r)]
  split
  · next h => rw [Nat.max_eq_right (Nat.le_of_lt h)]
  · next h => rw [Nat.max_eq_left (Nat.le_of_not_gt h)]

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

structure Field : Prop where
  pos : (location r).toNat = b.state.toNat + ((resolved r).offset + 120)
  scope : inside b.arena (location r) 8
  fit : (location r).toNat + 8 ≤ 2^64
  aligned : (location r).toNat % 8 = 0

theorem field (g : Geometry p b) (nz : (resolved r).offset ≠ 0) : Field r := by
  have valid : b.state.toNat + b.extent ≤ 2^64 := g.state
  have bounds := selected_bounds r nz
  have := g.stateAlign
  have eq : (location r).toNat = b.state.toNat + ((resolved r).offset + 120) := by
    unfold location selected
    rw [BitVec.add_assoc,show BitVec.ofNat 64 (resolved r).offset + 120 =
        BitVec.ofNat 64 ((resolved r).offset + 120) by rw [BitVec.ofNat_add]; rfl]
    exact offset_nat (r := b.arena) (d := (resolved r).offset + 120) (w := 8) g.state
      (by change _ ≤ b.extent; omega) (by decide)
  refine ⟨eq,?_,?_,?_⟩ <;> simp only [inside,Buffers.arena,eq] <;> omega

theorem before (f : Field r) (same : Agree b.extent (view mem b.state) (resolved r).arena) :
    wordAt mem (location r) = BitVec.ofNat 64 (previous r) := by
  have valid := f.scope
  simp only [inside,Buffers.arena,f.pos] at valid
  unfold wordAt previous
  rw [f.pos,← same.read (k := (resolved r).offset + 120) (w := 8) (by omega)]
  apply congrArg (BitVec.ofNat 64)
  unfold readLE view
  simp only [Nat.add_assoc]

theorem after (f : Field r) (nz : (resolved r).offset ≠ 0)
    (same : Agree b.extent (view mem b.state) (resolved r).arena) :
    Agree b.extent (view (written mem (location r) (chosen r)) b.state) (expected r).arena := by
  change Agree _ _ (increase (resolved r) r.maximum).arena
  rw [increase,if_neg nz]
  apply PeerStream.Registered.Agree.trans _ (same.write _)
  intro i _
  simp only [written,view,Write.apply,f.pos,chosen_value,Nat.add_assoc,
    Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left,Nat.add_sub_add_left]

end Quic.OnMaxStreamData.Registered
