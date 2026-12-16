import Proofs.QuicStreamAckedCopy

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap view_read viewSlot viewAfter)
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}

namespace View

theorem endPos (v : View p u m) (fit : s+352 ≤ p.extent) {i : Nat}
    (room : i+16 ≤ p.extent) : boundary s u i = boundary s m i := by
  unfold boundary chunkSize
  rw [v.le (by unfold baseField;omega : baseField s+8 ≤ p.extent),
    v.le (by omega : i+8+8 ≤ p.extent)]

theorem cutHead (v : View p u m) (fit : s+352 ≤ p.extent) {i : Nat}
    (room : i+16 ≤ p.extent) (rest : List Nat) :
    View p (unlink s u i rest) (unlink s m i rest) := by
  unfold unlink
  rw [v.endPos fit room]
  split
  · exact ((v.write _).write _).write _
  · exact (v.write _).write _

set_option maxHeartbeats 900000 in
theorem retire (v : View p u m) (fit : s+352 ≤ p.extent) (room : ChunksFit p ps)
    (path : Retire p.extent s m ps rs t) :
    ∃ target, Retire p.extent s u ps rs target ∧ View p target t := by
  induction path generalizing u with
  | empty => exact ⟨u,.empty u,v⟩
  | @partialChunk m i rest keep =>
    refine ⟨u,.partialChunk ?_,v⟩
    rw [v.front fit,v.endPos fit (room i (by simp))]
    exact keep
  | @release m i rest released final done heap owned _ ih =>
    have within := room i (by simp)
    have post := v.cutHead fit within rest
    have after : View p (HeapFree.after (viewHeap heap post) i) (HeapFree.after heap i) :=
      viewAfter heap post i
    obtain ⟨target,run,out⟩ := ih after (fun j hj => room j (List.mem_cons_of_mem _ hj))
    refine ⟨target,.release ?_ (viewHeap heap post) ?_ run,out⟩
    · rw [v.front fit,v.endPos fit within]
      exact done
    · obtain ⟨b,pick⟩ := owned
      exact ⟨b,(StreamDropRx.view_allocated heap post).trans pick⟩

theorem completed (v : View p u m) (fit : s+352 ≤ p.extent) :
    View p (finish s u) (finish s m) := by
  have fin : finSeen s u = finSeen s m := by
    unfold finSeen
    rw [v.word (by unfold ranges;omega : ranges s+8 ≤ p.extent)]
  unfold finish
  rw [fin,v.front fit,v.le (by unfold writtenField;omega : writtenField s+8 ≤ p.extent)]
  split
  · unfold markFin
    rw [v.word (by unfold flagsField;omega : flagsField s+8 ≤ p.extent)]
    exact v.write _
  · exact v

theorem advance (v : View p u m) (fit : s+352 ≤ p.extent) (room : ChunksFit p ps)
    (cap : (pending s u).length ≤ 6)
    (result : StreamAdvance.Result p.extent s m ps rs t) :
    ∃ target, StreamAdvance.Result p.extent s u ps rs target ∧ View p t target := by
  obtain ⟨mid,path,rfl⟩ := result
  obtain ⟨t,run,view⟩ := (v.symm.drain fit cap).symm.retire fit room path
  exact ⟨_,⟨t,run,rfl⟩,(view.completed fit).symm⟩

end View
end Quic.StreamAcked.Registered
