import Proofs.QuicStreamAckedCarry
import Proofs.QuicStreamAdvanceVisible

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap view_read viewSlot viewAfter)
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}

open Quic.RangesAdd (plan wellFormed exactSplice)
open Quic.Baseline (Address)
open Quic.StreamDropRx (readLE_agree)

variable {q : Request} {r : Interval} {xs : List Interval}

theorem set_marker (m : Bytes) (q : Request) :
    finSeen q.stream (mark m q) = (if q.fin = 0 then finSeen q.stream m else true) := by
  unfold mark
  split
  · rfl
  · dsimp only
    unfold finSeen
    rw [marked_word,BitVec.getLsbD_or]
    exact Bool.or_true _

theorem added_marker (m : Bytes) (s : Nat) (r : Interval) :
    finSeen s (add m s r) = finSeen s m := by
  unfold add
  split
  · rfl
  next op =>
    apply Bool.eq_iff_iff.mpr
    rw [finBit,finBit]
    apply iff_of_eq
    apply congrArg (fun n : Nat => 2^55 ≤ n)
    apply readLE_agree
    intro j hj
    simp only [RangesAdd.Splice.byteAfter,RangesRemove.slotAddress]
    rw [if_neg (by omega),if_pos (by omega)]

theorem prepared_marker (m : Bytes) (s : Nat) (r : Interval) :
    finSeen s (prepare m s r).1 = finSeen s m := by
  have bumpFin (x : Address) : finSeen s ((bump s x).apply m) = finSeen s m := by
    unfold finSeen
    rw [read_same (m := m) (u := (bump s x).apply m) (ranges s)
      (fun j hj _ => bump_above s m x hj)]
  have cutFin : finSeen s (truncate m s) = finSeen s m := by
    apply Bool.eq_iff_iff.mpr
    rw [finBit,finBit]
    apply iff_of_eq
    apply congrArg (fun n : Nat => 2^55 ≤ n)
    apply readLE_agree
    intro j hj
    simp only [truncate,HeapAlloc.Write.apply]
    rw [if_neg (by omega)]
  unfold prepare
  split
  · dsimp only
    split
    · exact bumpFin _
    · split
      · exact (added_marker _ _ _).trans cutFin
      · rfl
  · exact added_marker _ _ _

def beforeDrain (f : Address) (xs : List Interval) (r : Interval) : Address × List Interval :=
  if (plan xs ⟨r,6⟩).1 = 1 then
    if r.start ≤ f then (if f ≤ r.stop then r.stop else f,xs)
    else if r.start < (sixth xs).start then
      (f,(exactSplice (xs.take 5) r).apply (xs.take 5))
    else (f,xs)
  else (f,(exactSplice xs r).apply xs)

private theorem pair_eq {a b : Address} {c d : List Interval}
    (e : a = b) (f : c = d) : (a,c) = (b,d) := by rw [e,f]

set_option maxHeartbeats 950000 in
theorem public_stage {f : Address} (atF : frontier s m = f)
    (eq : pending s m = xs) (wf : wellFormed xs) (size : xs.length ≤ 6)
    (valid : r.start ≤ r.stop) :
    let u := (prepare m s r).1
    (frontier s u,pending s u) = beforeDrain f xs r := by
  unfold prepare beforeDrain
  rw [eq]
  by_cases full : (plan xs ⟨r,6⟩).1 = 1
  · simp only [if_pos full,atF]
    split
    · obtain ⟨_,front,list⟩ := bump_facts m s (if f ≤ r.stop then r.stop else f)
        (by rw [← size_pending,eq];exact size)
      exact pair_eq front (list.trans eq)
    · obtain ⟨slot,active,order,_⟩ := six_facts eq wf size valid full
      obtain ⟨_,_,_,n,_⟩ := full_decomposition wf valid size full
      have cnt : (xs.take 5).length = 5 := by simp [n]
      have cutFront : frontier s (truncate m s) = f := by
        rw [← atF]
        apply read_same
        intro i _ hi
        unfold frontierField at hi
        simp only [truncate,ranges,HeapAlloc.Write.apply]
        rw [if_neg (by omega)]
      rw [slot]
      split
      · obtain ⟨_,_,front,list⟩ := second_fits active order valid cnt
        exact pair_eq (front.trans cutFront) list
      · exact pair_eq atF eq
  · simp only [if_neg full]
    obtain ⟨_,front,list⟩ := add_facts eq wf valid size full
    exact pair_eq (front.trans atF) list

end Quic.StreamAcked.Registered
