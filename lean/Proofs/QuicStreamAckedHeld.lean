import Proofs.QuicStreamAckedMoveResult

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap view_read viewSlot viewAfter)
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}

open Quic.HeapAlloc (Write)
open Quic.StreamDropRx (readLE_agree heapAfterRelease releasedSlot release_preserves_stream)
open Quic.RangesAdd (Splice)

theorem mark_reset (q : Request) (m : Bytes) : reset (mark m q) q.stream = reset m q.stream := by
  unfold mark
  split
  · rfl
  · let s := q.stream
    let f := readWord m (flagsField s) ||| 32
    let u := (Write.mk (flagsField s) 8 f.toNat).apply m
    let w : Write := ⟨ranges s,8,(readWord m (ranges s) ||| (1 <<< 63)).toNat⟩
    have eq : readWord (w.apply u) (flagsField s) = readWord u (flagsField s) := by
      apply read_same
      intro i _ hi
      unfold flagsField at hi
      simp only [w,Write.apply,ranges,if_neg (by omega : ¬ (s+200 ≤ i ∧ i < s+200+8))]
    change (readWord (w.apply u) (flagsField s)).getLsbD 11 = _
    rw [eq,marked_word]
    unfold f
    rw [BitVec.getLsbD_or]
    exact Bool.or_false _

theorem bump_lower (m : Bytes) (v : BitVec 64) (i : Nat) (lo : i < s+112 ∨ s+120 ≤ i) :
    (bump s v).apply m i = m i := by
  simp only [bump,Write.apply,frontierField,if_neg (by omega : ¬ (s+112 ≤ i ∧ i < s+112+8))]

theorem pop_lower (m : Bytes) (v : BitVec 64) (i : Nat) (hi : i < s+200)
    (lo : i < s+112 ∨ s+120 ≤ i) : pop s m v i = m i := by
  have keep (u : Bytes) : RangesRemove.byteAfter u (ranges s) 0 6 i = u i := by
    simp only [RangesRemove.byteAfter]
    split
    · rw [if_neg (by unfold ranges;omega),if_neg (by unfold RangesRemove.slotAddress ranges;omega)]
    · rfl
  exact (keep _).trans (bump_lower m v i lo)

theorem prepare_lower (m : Bytes) (s : Nat) (r : Interval) (i : Nat) (hi : i < s+112) :
    (prepare m s r).1 i = m i := by
  have keep (u : Bytes) : add u s r i = u i := by
    unfold add
    cases (RangesAdd.plan (pending s u) ⟨r,6⟩).2 with
    | none => rfl
    | some op =>
      simp only [Splice.byteAfter,ranges,RangesRemove.slotAddress]
      rw [if_neg (by omega),if_pos (by omega)]
  unfold prepare
  split
  · dsimp only
    split
    · exact bump_lower m _ i (Or.inl hi)
    · split
      · dsimp only
        rw [keep]
        simp only [truncate,Write.apply,ranges,if_neg (by omega : ¬ (s+200 ≤ i ∧ i < s+200+1))]
      · rfl
  · exact keep m

theorem stage_reset (q : Request) (m : Bytes) :
    reset (prepare (mark m q) q.stream q.incoming).1 q.stream = reset m q.stream := by
  rw [← mark_reset q m]
  unfold reset
  apply congrArg (fun x : BitVec 64 => x.getLsbD 11)
  apply read_same
  intro i _ hi
  exact prepare_lower _ _ _ _ (by unfold flagsField at hi;omega)

set_option maxHeartbeats 900000 in
theorem drain_lower {xs : List Interval} (shape : pending s m = xs) (cap : xs.length ≤ 6)
    (i : Nat) (hi : i < s+200) (lo : i < s+112 ∨ s+120 ≤ i) :
    consume s m (frontier s m) xs i = m i := by
  induction xs generalizing m with
  | nil => rfl
  | cons r xs ih =>
    rw [consume]
    split
    · let v := if frontier s m ≤ r.stop then r.stop else frontier s m
      have size : count m (ranges s) ≤ 6 := by rw [← size_pending,shape];exact cap
      have step := ih (pop_pending v shape size) (by simp at cap;omega)
      rw [pop_frontier] at step
      refine step.trans ?_
      exact pop_lower m v i hi lo
    · rfl

theorem retire_reset {n : Nat} {g : Heap m n} (ret : Retire n s m ps rs u)
    (a : StreamSlot g s) : reset u s = reset m s := by
  induction ret with
  | empty | partialChunk => rfl
  | @release m p rest retired final _ k owned _ ih =>
    obtain ⟨b,pick⟩ := owned
    have slot : StreamSlot k s := slot_transfer ((unlink_edit s p m rest).slot a)
    rw [ih (releasedSlot k slot pick)]
    have eq := release_preserves_stream (pos := flagsField s) (width := 8) k slot pick
      (by unfold flagsField streamBytes;omega)
    unfold reset
    rw [wordLE,eq,wordLE]
    have same : readWord (unlink s m p rest) (flagsField s) = readWord m (flagsField s) := by
      apply read_same
      unfold flagsField
      intro i lo hi
      unfold unlink
      split <;> simp only [clearTail,tailField,detach,headField,advanceBase,baseField,Write.apply] <;>
        repeat' first | rw [if_neg (by omega)] | rfl
    exact congrArg (fun x : BitVec 64 => x.getLsbD 11) same

theorem finish_reset (s : Nat) (m : Bytes) : reset (finish s m) s = reset m s := by
  unfold finish
  split
  · unfold reset markFin
    rw [marked_word,BitVec.getLsbD_or]
    exact Bool.or_false _
  · rfl

theorem advance_reset {n : Nat} {g : Heap m n} (a : Queue g s ps)
    (cap : (pending s m).length ≤ 6) (res : StreamAdvance.Result n s m ps rs u) :
    reset u s = reset m s := by
  obtain ⟨t,path,rfl⟩ := res
  obtain ⟨_,queue,_⟩ := drain_queue _ a rfl cap
  rw [finish_reset,retire_reset path queue.slot]
  unfold reset
  apply congrArg (fun x : BitVec 64 => x.getLsbD 11)
  apply read_same
  unfold flagsField
  exact fun i _ hi => drain_lower rfl cap i (by omega) (by omega)

end Quic.StreamAcked.Registered
