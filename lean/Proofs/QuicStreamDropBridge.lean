import Proofs.QuicStreamDropTraversal
import Expected.QuicStreamDropContract

namespace Quic.StreamDrop
open Quic.HeapAlloc Quic.HeapFree Registered

theorem clear_view {m actual : Bytes} {n : Nat} (view : ∀ i < n, actual i = m i) (stream : Nat) :
    ∀ i < n, clear stream actual i = clear stream m i :=
  apply_view (apply_view view _) _

theorem readyReceiver {m mid actual : Bytes} {n stream : Nat} {h : Heap m n}
    {k : Heap mid n} {tx rx : List Nat} (steps : Traversal n stream h tx k)
    (slot : StreamSlot h stream) (incoming : StreamDropRx.Chain h stream rx)
    (sep : (tx ++ rx).Nodup)
    (view : ∀ i < n, actual i = clear stream mid i) :
    Receiver (viewHeap (heapAfterClear k
      (steps.receiver (done := receiveDone m stream) ⟨slot,incoming,rfl⟩ sep).slot) view)
      stream rx (receiveDone m stream) := by
  have ready := (steps.receiver (done := receiveDone m stream) ⟨slot,incoming,rfl⟩ sep).clear
  refine ⟨viewSlot view ready.slot,StreamDropRx.viewChain view ready.slot ready.chain,?_⟩
  have high : k.start ≤ n := Nat.le_trans (Nat.le_add_right _ _) k.containsHeap.2
  have bound : stream + 352 ≤ k.start := ready.slot.beforeHeap
  unfold receiveDone
  rw [view_read view (at_ := flagsField stream) (width := 8) (by unfold flagsField;omega)]
  exact ready.flag

/-- Lift the nested result from the ambient address space to the original
    bounded byte view. Only indices in the independently borrowed arena agree. -/
theorem receive_view {m actual out : Bytes} {n stream : Nat}
    {rx : List Nat} {ws : List Write} (view : ∀ i < n, actual i = m i)
    (cert : StreamDropRx.Releases n stream actual rx ws out) :
    ∃ final, StreamDropRx.Releases n stream m rx ws final ∧
      ∀ i < n, out i = final i := by
  induction cert generalizing m with
  | empty => exact ⟨m,.empty m,view⟩
  | @cons actual off rest remaining out heap owned tail ih =>
    have dv := apply_view (original := actual) (actual := m)
      (fun i hi => (view i hi).symm) (StreamDropRx.detach stream rest)
    let d := viewHeap heap dv
    have same : writes d off = writes heap off := viewWrites heap dv off
    have next : ∀ i < n, after heap off i = after d off i :=
      fun i hi => (viewAfter heap dv off i hi).symm
    obtain ⟨final, path, agree⟩ := ih next
    refine ⟨final,?_,agree⟩
    rw [← same]
    exact .cons d owned path

end Quic.StreamDrop
