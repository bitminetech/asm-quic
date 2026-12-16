import Expected.QuicHandshakeCompleteModel
import Proofs.QuicHandshakeCompleteReference

namespace Quic.HandshakeComplete.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DropSpaceRecords (readWord)
open Quic.DiscardSpace.Registered (metadata_apart Metadata metadata_in carry AfterDiscard)
variable {m raw out : Bytes} {n : Nat}

theorem client_outcome (a : Handshake m n (readWord raw 0)) (cl : ¬ server m (readWord raw 0))
    (h : DiscardSpace.Same n out (activate m (readWord raw 0))) : Outcome a raw out := by
  let c := readWord raw 0
  have t := tls_after_table a
  have room : c+2520 ≤ n :=
    Nat.le_trans a.toNode.range.2 (Nat.le_trans (Nat.le_add_right _ _) a.heap.containsHeap.2)
  have kept : ∀ i, Metadata a.heap i → out i = m i := by
    intro i hi
    have sep := a.toNode.apart hi
    have unused := metadata_apart a.heap a.tls hi
    exact (h i (metadata_in _ hi)).trans (activate_outside _ _ _ (by omega) (by omega) (by omega))
  refine ⟨?_,?_,carry a.heap kept,rfl,rfl,fun off => ?_⟩
  · simpa only [Result,if_neg cl] using h
  · apply StreamDropRx.readLE_agree
    intro i hi
    exact (h _ (by omega)).trans (activate_outside _ _ _ (by omega) (by omega) (by omega))
  · exact ⟨fun owned => ⟨.inl cl,owned⟩,fun own => own.2⟩

theorem server_outcome (a : Handshake m n (readWord raw 0)) (srv : server m (readWord raw 0))
    {x arg : Bytes} (stage : DiscardSpace.Same n x (activate m (readWord raw 0)))
    (request : DiscardSpace.Same 16 arg (Confirm.handshake (readWord raw 0)))
    (ref : DiscardSpace.Result n x arg out) (back : AfterDiscard (serverLoan a srv) out) :
    Outcome a raw out := by
  obtain ⟨next,start,top,owned⟩ := back.ownership
  refine ⟨?_,back.tls,next,start,top,fun off => ?_⟩
  · simp only [Result,if_pos srv]
    exact ⟨x,arg,stage,request,ref⟩
  · simpa only [srv,not_true,false_or] using owned off

end Quic.HandshakeComplete.Registered
