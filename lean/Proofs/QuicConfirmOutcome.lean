import Expected.QuicConfirmModel
import Proofs.QuicConfirmPhase

namespace Quic.Confirm.Registered
open Quic.HeapAlloc (Bytes Heap)
open Quic.DropSpaceRecords (readWord writeWord WordContains writeWord_outside)
open Quic.DiscardSpace (Same)
open Quic.DiscardSpace.Registered (Metadata metadata_in carry AfterDiscard Partition
  topology Evolution ValidPayload Retained release_heap validPayload)
variable {m raw out dropped released : Bytes} {n c : Nat}

theorem tls_loan (a : Client m n c) (partition : Partition a.toLoan dropped) :
    ∃ h : Heap dropped n, h.start = a.heap.start ∧ h.top = a.heap.top ∧
      Evolution (topology a.heap) m ⟨c,1⟩ (topology h) ∧
      ValidPayload h (readWord m (c+2032)) ∧
      ∀ off, (∃ b, HeapFree.allocatedBlock h off = some b) ↔
        Retained m ⟨c,1⟩ off ∧ (∃ b, HeapFree.allocatedBlock a.heap off = some b) := by
  obtain ⟨h,start,top,steps,keep⟩ := partition
  refine ⟨h,start,top,steps,?_,keep⟩
  rcases validPayload a.tls with zero | grant
  · exact .inl zero
  · by_cases zero : readWord m (c+2032) = 0
    · exact .inl zero
    have diff := a.separate zero
    exact .inr ((keep _).mpr ⟨.inr ⟨diff.1,diff.2.1⟩,grant⟩)

theorem zero_read {pos : Nat} (fit : pos + 8 ≤ n)
    (same : Same n out (writeWord released pos 0)) : readWord out pos = 0 := by
  exact (StreamDropRx.view_read same fit).trans
    (DropSpaceRecords.readWritten _ _ _ (by decide))

theorem client_bounds (a : Client m n c) : HeapAlloc.fixedBytes ≤ c ∧ c+2520 ≤ a.heap.start :=
  a.toLoan.toNode.range

set_option maxHeartbeats 620000

theorem tls_outcome (a : Client m n (readWord raw 0)) {marked arg : Bytes}
    (stage : Same n marked (confirm m (readWord raw 0)))
    (request : Same 16 arg (Confirm.handshake (readWord raw 0)))
    (ref : DiscardSpace.Result n marked arg dropped)
    (h : Heap dropped n) (start : h.start = a.heap.start) (top : h.top = a.heap.top)
    (keep : ∀ off, (∃ b, HeapFree.allocatedBlock h off = some b) ↔
        Retained m ⟨readWord raw 0,1⟩ off ∧ (∃ b, HeapFree.allocatedBlock a.heap off = some b))
    (grant : ValidPayload h (readWord m (readWord raw 0+2032)))
    (freed : Same n released (HeapFree.after h (readWord m (readWord raw 0+2032))))
    (last : Same n out (writeWord released (readWord raw 0+2032) 0)) :
    Outcome a raw out := by
  obtain ⟨next,s,t,_,owned⟩ := release_heap h grant freed
  have bound : readWord raw 0 + 2520 ≤ a.heap.start := (client_bounds a).2
  have room := a.heap.containsHeap.2
  have kept : ∀ i, Metadata next i → out i = released i := by
    intro i hi
    rw [last i (metadata_in _ hi)]
    apply writeWord_outside
    have low : HeapAlloc.fixedBytes ≤ readWord raw 0 := (client_bounds a).1
    unfold WordContains
    rcases hi with hi | ⟨b,_,lo,_⟩ <;> omega
  refine ⟨⟨marked,arg,dropped,released,stage,request,ref,⟨h,grant,freed⟩,last⟩,
    zero_read (by omega) last,carry next kept,s.trans start,t.trans top,fun off => ?_⟩
  change (∃ b, HeapFree.allocatedBlock next off = some b) ↔ _
  rw [owned,keep]

end Quic.Confirm.Registered
