import Proofs.QuicStreamAckedOverflow
import Proofs.QuicStreamAdvanceQueue

namespace Quic.StreamAcked

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.RangesAdd
open Quic.StreamDropRx (readLE_agree read_write_eq)

variable {m u : Bytes} {s : Nat} {xs : List Interval} {r : Interval}

/-- The queue head and base, the data limit and the lost-range list lie
    outside the ACK fields. -/
def Changes (s : Nat) (m u : Bytes) : Prop :=
  ∀ i, (i < s+48 ∨ s+56 ≤ i) → (i < s+112 ∨ s+120 ≤ i) →
    (i < s+200 ∨ s+304 ≤ i) → u i = m i

theorem Changes.trans {v : Bytes} (a : Changes s m u) (b : Changes s u v) :
    Changes s m v :=
  fun i f pos ack => (b i f pos ack).trans (a i f pos ack)

theorem Changes.edit (c : Changes s m u) : Edit s m u := by
  intro i hi
  unfold streamBytes at hi
  exact c i (by omega) (by omega) (by omega)

theorem Changes.queue {n : Nat} {h : Heap m n} {q : List Nat} (c : Changes s m u)
    (a : Queue h s q) : Queue (c.edit.heap h a.slot) s q := by
  have same (i : Nat) (lo : s+56 ≤ i) (hi : i+8 ≤ s+112) :
      readLE u i 8 = readLE m i 8 := readLE_agree fun j hj =>
    c _ (by omega) (by omega) (by omega)
  refine ⟨c.edit.slot a.slot,c.edit.chain a.slot a.chain ?_,?_⟩
  · rw [same _ (by unfold headField;omega) (by unfold headField;omega)]
    exact a.chain.head
  · have sizes : q.map (chunkSize u) = q.map (chunkSize m) :=
      List.map_congr_left fun off om =>
        c.edit.payload a.slot (a.chain.allocated off om) 8
    rw [sizes,same _ (by unfold baseField;omega) (by unfold baseField;omega)]
    exact a.bounded

theorem read_same (a : Nat) (eq : ∀ i, a ≤ i → i < a+8 → u i = m i) :
    readWord u a = readWord m a := by
  rw [wordLE,wordLE,readLE_agree (m := u) (m' := m) (other := a) (by intro i hi;exact eq _ (by omega) (by omega))]

theorem entry_same {a : Nat} (eq : ∀ j, a ≤ j → j < a+16 → u j = m j) :
    entryAt u a = entryAt m a := by
  have left := read_same (m := m) (u := u) a (fun j lo hi => eq _ lo (by omega))
  have right := read_same (m := m) (u := u) (a+8) (fun j lo hi => eq _ (by omega) (by omega))
  unfold entryAt
  rw [left,right]

theorem pending_same (len : RangesRemove.count m (ranges s) ≤ 6)
    (cnt : RangesRemove.count u (ranges s) = RangesRemove.count m (ranges s))
    (eq : ∀ i, s+208 ≤ i → i < s+304 → u i = m i) :
    pending s u = pending s m := by
  unfold pending active
  rw [cnt]
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  apply entry_same
  unfold RangesRemove.slotAddress ranges
  intro j lo bound
  apply eq <;> omega

theorem bump_facts (m : Bytes) (s : Nat) (v : BitVec 64)
    (len : RangesRemove.count m (ranges s) ≤ 6) :
    Changes s m ((bump s v).apply m) ∧
    frontier s ((bump s v).apply m) = v ∧ pending s ((bump s v).apply m) = pending s m := by
  refine ⟨?_,?_,pending_same len (count_bump s m v) ?_⟩
  · intro i _ outside _
    simp only [bump,HeapAlloc.Write.apply,frontierField,if_neg (by omega : ¬ (s+112 ≤ i ∧ i < s+112+8))]
  · unfold frontier bump
    rw [wordLE,read_write_eq,Nat.mod_eq_of_lt (show v.toNat < 256^8 from v.isLt)]
    simp
  · intro i lo _
    exact bump_above s m v (by unfold ranges;omega)

end Quic.StreamAcked
