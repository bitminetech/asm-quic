import Proofs.QuicSegmentAddWords

namespace Quic.SegmentAdd.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordPreserved submem Spill)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {v x : Address} {mem m : Bytes}

theorem outputInside (b : Buffers) : inside b.result b.outcome 8 :=
  ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem resultPreserves {r : Region} (ok : inside b.result v 8)
    (apart : b.result.Disjoint r) (slot : inside r x 8) (mem : Bytes) (w : Address) :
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


theorem resultBank (g : Geometry p b) {base : Address} {saved : List Address}
    (h : Spill base saved mem) (w : Address)
    (slots : ∀ i, i < saved.length → inside (b.stack p) (base + BitVec.ofNat 64 (8*i)) 8) :
    Spill base saved (written mem b.outcome w) := by
  intro i hi
  exact (resultPreserves (outputInside b) (g.resultApart (by simp)) (slots i hi) mem w).trans (h i hi)

theorem resultState (g : Geometry p b) (h : Mirror b.extent (view mem b.state) m)
    (w : Address) : Mirror b.extent (view (written mem b.outcome w) b.state) m := by
  intro i hi
  rw [← h i hi]
  unfold view written Write.apply
  dsimp only
  rw [if_neg]
  intro bad
  have pos := offset_nat g.state (d := i) (w := 1) hi (by decide)
  change (b.state + BitVec.ofNat 64 i).toNat = b.state.toNat + i at pos
  apply g.stateApart (r := b.result) (by simp) (b.state + BitVec.ofNat 64 i)
  · change b.state.toNat ≤ _ ∧ _ < b.state.toNat + b.extent
    omega
  · change _ ≤ (b.state + BitVec.ofNat 64 i).toNat ∧ (b.state + BitVec.ofNat 64 i).toNat < _
    rw [pos]
    exact bad

theorem resultBytes (b : Buffers) (mem : Bytes) {error : Nat} (ok : error < 2^64) :
    ∀ i < 8, view (written mem b.outcome (BitVec.ofNat 64 error)) b.outcome i =
      (EthLib.Base.ByteOrder.toLE 8 error).getD i 0 := by
  intro i hi
  simp only [view,written,Write.apply,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

end Quic.SegmentAdd.Registered
