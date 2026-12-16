import Expected.QuicDiscardSpaceTopology
import Proofs.QuicStreamDropRxView
import Proofs.QuicDiscardSpaceRetirement

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (heapAfterRelease InBlock release_location)
open Quic.DropSpaceRecords (Request)

inductive Transition : Topology → Nat → Topology → Prop where
  | empty (z) : Transition z 0 z
  | free {m : Bytes} {n p : Nat} {b : Block} (h : Heap m n) (pick : allocatedBlock h p = some b) :
      Transition (topology h) p (topology (heapAfterRelease h pick))

/-- Only bytes of the clock and connection are needed to transport
    timer inputs across allocator operations. -/
def TimerBytes (q : Request) (u v : Bytes) :=
  ∀ i, (208 ≤ i ∧ i < 216) ∨ (q.connection ≤ i ∧ i < q.connection + 2520) → u i = v i

variable {m u v w : Bytes} {n p : Nat} {q : Request}

theorem TimerBytes.trans (a : TimerBytes q u v) (b : TimerBytes q v w) : TimerBytes q u w :=
  fun i hi => (a i hi).trans (b i hi)

theorem TimerBytes.clear (same : TimerBytes q u v) :
    TimerBytes q (DiscardSpace.clear u q) (DiscardSpace.clear v q) := by
  intro i hi
  unfold DiscardSpace.clear DropSpaceRecords.writeWord
  simp only [same i hi]

theorem TimerBytes.of_same (a : Loan m n q) (same : Same n u v) : TimerBytes q u v := by
  have low := a.toNode.range
  have area := a.heap.containsHeap
  have c : 216 ≤ fixedBytes := by decide
  exact fun i hi => same i (by omega)

theorem TimerBytes.release (a : Loan m n q) (h : Heap u n) (start : h.start = a.heap.start)
    (valid : p = 0 ∨ ∃ b, allocatedBlock h p = some b) (effect : Same n v (after h p)) :
    TimerBytes q v u := by
  apply (TimerBytes.of_same a effect).trans
  rcases valid with rfl|⟨b,pick⟩
  · intro i _
    simp [after,writes]
  intro i hi
  apply writes_frame
  intro w hw
  have low := a.toNode.range
  have area := h.containsHeap
  have early : 216 ≤ heapUsedField := by decide
  have before : heapUsedField ≤ fixedBytes := by decide
  rcases release_location h pick hw with small|⟨_,_,_,inside⟩
  · omega
  · unfold InBlock at inside
    omega

end Quic.DiscardSpace.Registered
