import Proofs.QuicSegmentAddBuffered
import Expected.QuicSegmentAddMachine

namespace Quic.SegmentAdd
open Quic.HeapAlloc Quic.HeapAlloc.Carve
set_option maxHeartbeats 800000

variable {x : Input} {m : Bytes} {pos anchor : Nat} {ns : List Nat} {ms : List Move}

theorem Walk.retains (w : Walk x m pos anchor ns ms) (size : x.size ≤ 2^64)
    (c : Cursor x m pos anchor ns) :
    ∃ h : Heap x.output.arena x.size, h.start = c.heap.start ∧
      ∀ b ∈ c.heap.blocks, b.free = false → b ∈ h.blocks := by
  induction w with
  | finish done =>
    rw [c.endResult done]
    exact ⟨c.heap,rfl,fun _ mem _ => mem⟩
  | covered more le done =>
    rw [c.coveredEnd more le done]
    exact ⟨c.heap,rfl,fun _ mem _ => mem⟩
  | skip more le lt _ ih => exact ih (c.advance more le lt)
  | exhausted ready empty =>
    rw [c.exhausted (ready.pending c) empty]
    exact ⟨c.heap,rfl,fun _ mem _ => mem⟩
  | inserted ready success _ ih =>
    obtain ⟨w,o,b,pick⟩ := c.selected success
    obtain ⟨h,s,k⟩ := ih (c.insert (ready.pending c) size pick)
    exact ⟨h,s,fun u mem live => k u (retained c.heap pick mem live) live⟩

theorem retainedHeap (x : Input) (sz : x.size ≤ 2^64) : Registered.Retains x := by
  intro v
  obtain ⟨ms,p⟩ := v.plan sz
  exact Walk.retains p sz (beginCursor v)

end Quic.SegmentAdd
