import Proofs.QuicStreamAckedMark

namespace Quic.StreamAcked

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.RangesAdd
open Quic.StreamDropRx (readLE_agree read_write_eq)

variable {m u : Bytes} {s : Nat} {xs : List Interval} {r : Interval}

theorem add_facts (eq : pending s m = xs) (wf : wellFormed xs) (valid : r.start ≤ r.stop)
    (size : xs.length ≤ 6) (ok : (plan xs ⟨r,6⟩).1 ≠ 1) :
    Changes s m (add m s r) ∧ frontier s (add m s r) = frontier s m ∧
    pending s (add m s r) = (exactSplice xs r).apply xs := by
  let op := exactSplice xs r
  obtain ⟨approved,small,_⟩ := accepted wf valid size ok
  have ord := exactSplice_bounds xs r
  have len := splice_count _ _ ord.1 ord.2
  have count : RangesRemove.count m (ranges s) = xs.length := by rw [← size_pending,eq]
  have first : op.first < 6 := by unfold op;omega
  have cap : RangesRemove.count m (ranges s) + op.first + 1 - op.past ≤ 6 := by unfold op;omega
  have out (i : Nat) (hi : i < s+200 ∨ s+304 ≤ i) :
      op.byteAfter m (ranges s) (RangesRemove.count m (ranges s)) i = m i :=
    splice_preserves_outside op m _ _ 6 i (by omega) cap first
      (by unfold ranges RangesRemove.listSize;omega)
  have replace : add m s r = op.byteAfter m (ranges s) (RangesRemove.count m (ranges s)) := by
    unfold add
    rw [eq,approved]
  rw [replace]
  refine ⟨fun i _ _ ack => out i ack,?_,?_⟩
  · unfold frontier
    apply read_same
    unfold frontierField
    exact fun i _ hi => out i (by omega)
  · unfold pending
    rw [active_splice _ _ op ord.1 (by rw [count];exact ord.2) (by omega)]
    exact congrArg op.apply eq

theorem second_fits (eq : pending s m = xs) (wf : wellFormed xs)
    (valid : r.start ≤ r.stop) (size : xs.length = 5) :
    (plan xs ⟨r,6⟩).1 ≠ 1 ∧ Changes s m (add m s r) ∧
    frontier s (add m s r) = frontier s m ∧
    pending s (add m s r) = (exactSplice xs r).apply xs := by
  have ok : (plan xs ⟨r,6⟩).1 ≠ 1 := by
    intro bad
    obtain ⟨_,_,_,len,_⟩ := full_decomposition wf valid (by omega) bad
    omega
  exact ⟨ok,add_facts eq wf valid (by omega) ok⟩

end Quic.StreamAcked
