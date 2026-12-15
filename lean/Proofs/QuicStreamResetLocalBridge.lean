import Proofs.QuicStreamResetLocalReference
import Expected.QuicStreamResetLocalOutcome

namespace Quic.StreamResetLocal
open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDrop (viewHeap viewSlot viewChain view_read heapAfterField clear_view receive_view
  apply_view viewWrites viewAfter receiveDone)

variable {m actual child : Bytes} {n stream code : Nat} {tx rx : List Nat} {h : Heap m n}

theorem send_view {m actual out : Bytes} {n stream : Nat}
    {rx : List Nat} {ws : List Write} (view : ∀ i < n, actual i = m i)
    (cert : StreamDrop.Releases n stream actual rx ws out) :
    ∃ final, StreamDrop.Releases n stream m rx ws final ∧
      ∀ i < n, out i = final i := by
  induction cert generalizing m with
  | empty => exact ⟨m,.empty m,view⟩
  | @cons actual off rest remaining out heap owned tail ih =>
    have dv := apply_view (original := actual) (actual := m)
      (fun i hi => (view i hi).symm) (StreamDrop.detach stream rest)
    let d := viewHeap heap dv
    have same : writes d off = writes heap off := viewWrites heap dv off
    have next : ∀ i < n, after heap off i = after d off i :=
      fun i hi => (viewAfter heap dv off i hi).symm
    obtain ⟨final, path, agree⟩ := ih next
    refine ⟨final,?_,agree⟩
    rw [← same]
    exact .cons d owned path
theorem repeatReset (q : Queues h stream tx rx) (repeatBit : already m stream = true)
    (view : ∀ i < n, actual i = (recordCode stream code).apply m i) :
    Outcome h stream code tx rx actual := by
  refine ⟨⟨_,?_,view⟩,⟨viewHeap (heapAfterField h q.slot (code_field stream code)) view,rfl,rfl,?_⟩⟩
  · simp [Result,repeatBit]
  · intro off
    simp [retired,repeatBit]
    <;> rfl

theorem done_view (slot : StreamDrop.StreamSlot h stream)
    (view : ∀ i < n, child i = updated m stream code i) :
    receiveDone child stream = true := by
  have bounds : stream + 352 ≤ n := Nat.le_trans slot.beforeHeap
    (Nat.le_trans (Nat.le_add_right _ _) h.containsHeap.2)
  unfold receiveDone
  rw [view_read view (at_ := StreamDrop.flagsField stream) (width := 8)
    (by unfold StreamDrop.flagsField; omega)]
  exact completed _ _ _

theorem firstReset (q : Queues h stream tx rx) (repeatBit : already m stream = false)
    (view : ∀ i < n, child i = updated m stream code i)
    (out : StreamDrop.Outcome (viewHeap (newHeap q code) view) stream tx rx actual) :
    Outcome h stream code tx rx actual := by
  have done := done_view q.slot view
  constructor
  · obtain ⟨last,⟨ws,mid,path,fit,tail⟩,agree⟩ := out.reference
    rw [if_pos done] at tail
    obtain ⟨rs,second,limits⟩ := tail
    obtain ⟨middle,send,matchSend⟩ := send_view view path
    obtain ⟨final,recv,matchRecv⟩ := receive_view (clear_view matchSend stream) second
    refine ⟨final,?_,fun i hi => (agree i hi).trans (matchRecv i hi)⟩
    unfold Result
    rw [if_neg (by simp [repeatBit])]
    refine ⟨ws,middle,send,fit,?_⟩
    rw [if_pos (completed _ _ _)]
    exact ⟨rs,recv,limits⟩
  · obtain ⟨final,start,top,held⟩ := out.ownership
    refine ⟨final,start,top,?_⟩
    simp only [StreamDrop.retired,if_pos done] at held
    simp only [retired,repeatBit,Bool.false_eq_true,if_false]
    exact held

def dropInput {mem : Bytes} {p : StreamDrop.Registered.Buffers}
    (size : p.extent = n) (q : Queues h stream tx rx) (sep : (tx ++ rx).Nodup)
    (view : ∀ i < n, StreamDrop.Registered.stateBytes mem p i = updated m stream code i)
    (word : StreamDrop.Registered.offsetWord mem p = stream) :
    StreamDrop.Registered.Input mem p := by
  subst n
  have fresh := q.reset code
  refine ⟨viewHeap (newHeap q code) view,tx,?_,?_,rx,?_,sep⟩
  · rw [word]; exact viewSlot view fresh.slot
  · rw [word]; exact viewChain view fresh.slot fresh.send
  · rw [word]; exact StreamDropRx.viewChain view fresh.slot fresh.pending

end Quic.StreamResetLocal
