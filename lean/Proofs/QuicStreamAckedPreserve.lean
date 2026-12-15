import Proofs.QuicStreamAdvanceTotal
import Proofs.QuicStreamAckedPrepare

namespace Quic.StreamAcked

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.RangesAdd
open Quic.StreamDropRx (readLE_agree read_write_eq)

variable {m u : Bytes} {s : Nat} {xs : List Interval} {r : Interval}

open Quic.StreamDropRx (heapAfterRelease releasedSlot release_preserves_stream)
variable {n : Nat} {h : Heap m n} {ps retired : List Nat}

theorem slot_transfer {g : Heap m n} (a : StreamSlot h s) : StreamSlot g s := by
  have eq := h.startWord.symm.trans g.startWord
  exact ⟨a.index,a.outsideFixed,eq ▸ a.beforeHeap,a.aligned,a.live⟩

def Band (s : Nat) (m u : Bytes) : Prop :=
  ∀ i, s+112 ≤ i → i < s+304 → u i = m i

theorem band_retire (ret : Retire n s m ps retired u) (a : StreamSlot h s) :
    Band s m u := by
  induction ret with
  | empty => exact fun _ _ _ => rfl
  | partialChunk => exact fun _ _ _ => rfl
  | @release m p rest retired final _ g owned _ ih =>
    obtain ⟨b,pick⟩ := owned
    have slot : StreamSlot g s := slot_transfer ((unlink_edit s p m rest).slot a)
    intro i lo hi
    rw [ih (releasedSlot g slot pick) i lo hi]
    have eq := release_preserves_stream (pos := i) (width := 1) g slot pick
      (by unfold streamBytes;omega)
    have atByte : ∀ f : Bytes, readLE f i 1 = (f i).toNat := by
      intro f
      rw [Quic.StreamDropRx.readLE_succ]
      simp [readLE,EthLib.Base.ByteOrder.ofLE]
    rw [atByte,atByte] at eq
    rw [UInt8.toNat_inj.mp eq]
    unfold unlink
    split <;> simp only [clearTail,tailField,detach,headField,advanceBase,baseField,HeapAlloc.Write.apply] <;>
      repeat' first | rw [if_neg (by omega)] | rfl

theorem band_advance (a : Queue h s ps)
    (cap : (pending s m).length ≤ 6)
    (res : StreamAdvance.Result n s m ps retired u) :
    Band s (drained s m) u := by
  obtain ⟨t,path,rfl⟩ := res
  obtain ⟨_,queue,_⟩ := drain_queue _ a rfl cap
  intro i lo hi
  rw [← band_retire path queue.slot i lo hi]
  unfold finish
  split
  · simp only [markFin,flagsField,HeapAlloc.Write.apply]
    rw [if_neg (by omega)]
  · rfl

theorem band_data (a : Band s m u) (cap : (pending s m).length ≤ 6) :
    frontier s u = frontier s m ∧ pending s u = pending s m := by
  refine ⟨?_,pending_same (by rw [← size_pending];exact cap) ?_ ?_⟩
  · apply read_same
    unfold frontierField
    exact fun i lo hi => a i lo (by omega)
  · unfold RangesRemove.count
    rw [a _ (by unfold ranges;omega) (by unfold ranges;omega)]
  · exact fun i lo hi => a i (by omega) hi

end Quic.StreamAcked
