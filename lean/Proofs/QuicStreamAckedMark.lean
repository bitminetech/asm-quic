import Proofs.QuicStreamAckedByte

namespace Quic.StreamAcked

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.RangesAdd
open Quic.StreamDropRx (readLE_agree read_write_eq)

variable {m u : Bytes} {s : Nat} {xs : List Interval} {r : Interval}

theorem lowByte (m : Bytes) (a : Nat) :
    (readWord m a).toNat % 256 = (m a).toNat := by
  rw [wordNat,Quic.StreamDropRx.readLE_succ m a 7]
  have := UInt8.toNat_lt (m a)
  omega

theorem flag_low (v : BitVec 64) :
    (v ||| (1 <<< 63)).toNat % 256 = v.toNat % 256 := by
  have same : (v ||| (1 <<< 63)).extractLsb' 0 8 = v.extractLsb' 0 8 := by
    ext i hi
    simp only [BitVec.getElem_extractLsb',Nat.zero_add,BitVec.getLsbD_or]
    have z : ((1 : BitVec 64) <<< 63).getLsbD i = false := by
      rw [BitVec.getLsbD_shiftLeft]
      simp [show ¬ 63 ≤ i by omega]
    change (9223372036854775808#64).getLsbD i = false at z
    simp [z]
  simpa using congrArg BitVec.toNat same

theorem marked_word (m : Bytes) (a : Nat) (v : BitVec 64) :
    readWord ((HeapAlloc.Write.mk a 8 v.toNat).apply m) a = v := by
  rw [wordLE,read_write_eq,Nat.mod_eq_of_lt (show v.toNat < 256^8 from v.isLt)]
  simp

theorem mark_facts (q : Request) (m : Bytes)
    (size : RangesRemove.count m (ranges q.stream) ≤ 6) :
    Changes q.stream m (mark m q) ∧ frontier q.stream (mark m q) = frontier q.stream m ∧
    pending q.stream (mark m q) = pending q.stream m := by
  unfold mark
  split
  · exact ⟨fun _ _ _ _ => rfl,rfl,rfl⟩
  dsimp only
  have away (i : Nat) (f : i < q.stream+48 ∨ q.stream+56 ≤ i)
      (ack : i < q.stream+200 ∨ q.stream+208 ≤ i) :
      (HeapAlloc.Write.mk (ranges q.stream) 8
        (readWord m (ranges q.stream) ||| (1 <<< 63)).toNat).apply
        ((HeapAlloc.Write.mk (flagsField q.stream) 8
          (readWord m (flagsField q.stream) ||| 32).toNat).apply m) i = m i := by
    simp only [HeapAlloc.Write.apply,flagsField,ranges]
    rw [if_neg (by omega),if_neg (by omega)]
  refine ⟨fun i f _ ack => away i f (by omega),?_,pending_same size ?_ ?_⟩
  · unfold frontier
    apply read_same
    unfold frontierField
    intro i lo hi
    exact away i (by omega) (by omega)
  · unfold RangesRemove.count
    rw [← lowByte,marked_word,flag_low,lowByte]
  · intro i lo hi
    exact away i (by omega) (by omega)

theorem truncate_facts (m : Bytes) (s : Nat) (pre : List Interval) (last : Interval)
    (eq : pending s m = pre ++ [last]) (n : pre.length = 5) :
    lastSlot m s = last ∧ Changes s m (truncate m s) ∧
    frontier s (truncate m s) = frontier s m ∧ pending s (truncate m s) = pre := by
  have away (i : Nat) (hi : i ≠ s+200) : truncate m s i = m i := by
    simp only [truncate,HeapAlloc.Write.apply,ranges,if_neg (by omega : ¬ (s+200 ≤ i ∧ i < s+200+1))]
  have count : RangesRemove.count (truncate m s) (ranges s) = 5 := by
    simp [RangesRemove.count,truncate,HeapAlloc.Write.apply]
    decide +kernel
  refine ⟨?_,fun i _ _ ack => away i (by omega),?_,?_⟩
  · have atLast := at_pending s m 5 (by simp [eq,n])
    unfold lastSlot
    rw [← atLast]
    simp [eq,List.getElem_append_right,n]
  · unfold frontier
    apply read_same
    unfold frontierField
    intro i lo hi
    exact away i (by omega)
  · apply List.ext_getElem
    · rw [size_pending,count,n]
    intro i hi hj
    rw [at_pending]
    have orig := at_pending s m i (by simp [eq,n];omega)
    simp only [eq,List.getElem_append_left hj] at orig
    rw [orig]
    apply entry_same
    unfold RangesRemove.slotAddress ranges
    intro j lo _
    apply away
    omega

end Quic.StreamAcked
