import Proofs.QuicStreamAdvanceTotal

namespace Quic.StreamAdvance
open Quic.HeapAlloc Quic.HeapFree Quic.RangesAdd
open Quic.StreamDropRx (readLE_agree heapAfterRelease release_preserves_stream release_preserves_other_block)

variable {m u : Bytes} {n s p : Nat} {h : Heap m n} {q : List Nat}

private theorem readLE_succ (mem : Bytes) (a n : Nat) :
    readLE mem a (n+1) = (mem a).toNat + 256 * readLE mem (a+1) n := by
  simp only [readLE, EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList, Vector.ofFn,
    Array.toList_ofFn, List.ofFn_succ, List.foldr_cons, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  have h : (fun (j : Fin n) => mem (a + (j.val+1))) = (fun j => mem (a+1+j.val)) := by
    funext j
    congr 1
    omega
  rw [h]

theorem finBit (m : Bytes) (s : Nat) :
    finSeen s m = true ↔ 2^55 ≤ readLE m (ranges s + 1) 7 := by
  have step := BitVec.msb_eq_true_iff_two_mul_ge (x := readWord m (ranges s))
  rw [BitVec.msb_eq_getLsbD_last,wordNat,readLE_succ m _ 7] at step
  have small := (m (ranges s)).toNat_lt
  change (readWord m (ranges s)).getLsbD (64-1) = true ↔ _
  rw [step]
  omega

theorem popFin (s : Nat) (m : Bytes) (v : BitVec 64) :
    finSeen s (pop s m v) = finSeen s m := by
  apply Bool.eq_iff_iff.mpr
  rw [finBit,finBit]
  have same : readLE (pop s m v) (ranges s + 1) 7 = readLE m (ranges s + 1) 7 := by
    apply readLE_agree
    intro i hi
    simp only [pop,RangesRemove.byteAfter,RangesRemove.slotAddress,ranges,bump,frontierField,Write.apply]
    repeat' first | rw [if_neg (by omega)] | rfl | split
  rw [same]

theorem consumeVisible (rs : List Interval) (a : Queue h s q)
    (shape : pending s m = rs) (hi : rs.length ≤ 6) :
    let out := consume s m (frontier s m) rs
    finSeen s out = finSeen s m ∧
    readLE out (writtenField s) 8 = readLE m (writtenField s) 8 ∧
    readLE out (baseField s) 8 = readLE m (baseField s) 8 ∧
    q.map (chunkSize out) = q.map (chunkSize m) := by
  induction rs generalizing m with
  | nil => simp [consume]
  | cons r rs ih =>
    by_cases hit : r.start ≤ frontier s m
    · rw [consume,if_pos hit]
      let v := if frontier s m ≤ r.stop then r.stop else frontier s m
      have limit : RangesRemove.count m (ranges s) ≤ 6 := by rw [← size_pending,shape];exact hi
      have after := ih (a.pop v limit) (pop_pending v shape limit) (by simp at hi;omega)
      rw [pop_frontier] at after
      have same (d : Nat) (fit : d+8 ≤ s+112) : readLE (pop s m v) d 8 = readLE m d 8 :=
        readLE_agree fun j hj => pop_outside s m v _ (Or.inl (by omega)) limit
      refine ⟨after.1.trans (popFin s m v),after.2.1.trans (same _ (by unfold writtenField;omega)),
        after.2.2.1.trans (same _ (by unfold baseField;omega)),after.2.2.2.trans ?_⟩
      exact List.map_congr_left fun off mem =>
        (pop_edit v limit).payload a.slot (a.chain.allocated off mem) 8
    · simp [consume,hit]

end Quic.StreamAdvance
