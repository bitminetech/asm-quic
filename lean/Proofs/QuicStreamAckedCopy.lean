import Proofs.QuicStreamAckedSix
import Proofs.QuicStreamDropRxView

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap view_read viewSlot viewAfter)
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}

def ChunksFit (p : Buffers) (ps : List Nat) := ∀ i ∈ ps, i+16 ≤ p.extent

theorem chunks_fit (a : Queue h s ps) : ChunksFit p ps := by
  intro i mem
  obtain ⟨b,hb⟩ := a.chain.allocated i mem
  obtain ⟨member,_,eq⟩ := HeapFree.allocatedBlock_spec hb
  have := HeapAlloc.block_min (h.headers b member).1
  have := (h.headers b member).2.2.2.1
  have := h.containsHeap.2
  unfold HeapFree.payloadOffset HeapAlloc.headerBytes at eq
  omega

namespace View

theorem symm (v : View p u m) : View p m u := fun i hi => (v i hi).symm

theorem le (v : View p u m) {d : Nat} (fit : d+8 ≤ p.extent) :
    readLE u d 8 = readLE m d 8 := view_read v fit

theorem sizes (v : View p u m) (fit : ChunksFit p ps) :
    ps.map (chunkSize u) = ps.map (chunkSize m) :=
  List.map_congr_left fun i hi => v.le (by have := fit i hi;omega : i+8+8 ≤ p.extent)

theorem queue (v : View p u m) (a : Queue h s ps) (fit : s+352 ≤ p.extent) :
    Queue (viewHeap h v) s ps := by
  have room := chunks_fit (p := p) a
  refine ⟨viewSlot v a.slot,⟨a.chain.distinct,?_,?_,a.chain.allocated⟩,?_⟩
  · rw [v.le (by unfold headField; omega : headField s+8 ≤ p.extent)]
    exact a.chain.head
  · intro i off found
    have bound := room off (List.mem_of_getElem? found)
    rw [v.le (by unfold nextOffset;omega : off+nextOffset+8 ≤ p.extent)]
    exact a.chain.links i off found
  · rw [v.sizes room,v.le (by unfold baseField;omega : baseField s+8 ≤ p.extent)]
    exact a.bounded

theorem front (v : View p u m) (fit : s+352 ≤ p.extent) :
    frontier s u = frontier s m :=
  v.word (by unfold frontierField;omega)

theorem popBytes (v : View p u m) (fit : s+352 ≤ p.extent)
    (cap : count m (ranges s) ≤ 6) (x : BitVec 64) :
    View p (pop s u x) (pop s m x) := by
  have size : count u (ranges s) = count m (ranges s) := by
    unfold count
    exact congrArg UInt8.toNat (v _ (by unfold ranges;omega))
  intro i hi
  simp only [pop,RangesRemove.byteAfter,count_bump,size]
  have changed := v.write (bump s x)
  split
  · split
    · rfl
    · split
      next hit =>
        apply changed
        unfold RangesRemove.slotAddress ranges at hit
        unfold ranges at cap
        omega
      next => exact changed i hi
  · exact changed i hi

theorem drain (v : View p u m) (fit : s+352 ≤ p.extent)
    (cap : (pending s m).length ≤ 6) :
    View p (drained s u) (drained s m) := by
  have small := cap
  rw [size_pending] at small
  unfold drained
  rw [v.front fit,v.samePending (by omega) small]
  generalize eq : pending s m = xs at cap ⊢
  clear small
  induction xs generalizing u m with
  | nil => exact v
  | cons r xs ih =>
    simp only [consume]
    split
    · let x := if frontier s m ≤ r.stop then r.stop else frontier s m
      have c : count m (ranges s) ≤ 6 := by rw [← size_pending,eq];exact cap
      have path := ih (v.popBytes fit c x) (pop_pending x eq c) (by simp at cap;omega)
      rw [pop_frontier] at path
      exact path
    · exact v

end View
end Quic.StreamAcked.Registered
