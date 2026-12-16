import Proofs.QuicDiscardSpaceHandoff
import Expected.QuicDiscardSpaceTopology

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapFree (allocatedBlock)
open Quic.DropSpaceRecords (Request decode ring readWord)
open Quic.StreamDropRx (readLE_agree)

set_option maxHeartbeats 750000
variable {m u v raw out : Bytes} {n c : Nat}

/-- Transfer the handoff to the actual memory at the call. Only the
    independently lent extent has to agree with the staged reference. -/
theorem Handoff.atCall (a : Loan m n ⟨c,1⟩) (h : Handoff a.toNode u)
    (same : Same n v u) : Handoff a.toNode v := by
  have room := Nat.le_trans a.toNode.range.2 (Nat.le_trans (Nat.le_add_right _ _) a.heap.containsHeap.2)
  change c + 2520 ≤ n at room
  constructor
  · intro i hi
    exact (same i (metadata_in _ hi)).trans (h.metadata i hi)
  · intro i hi
    exact (same (c+i) (by omega)).trans (h.generation i hi)
  · intro i lo hi
    change i < c + 2520 at hi
    exact (same _ (by omega)).trans (h.recovery i lo hi)
  · intro live i hi
    have fit := (info_bounds a live i hi).2.1
    refine Eq.trans (readLE_agree ?_) (h.records live i hi)
    intro j hj
    exact same ((ring m ⟨c,1⟩).infoOffset i+j) (by omega)

theorem decode_handshake {c : Nat} (bound : c < 2^64)
    (arg : Same 16 raw (Confirm.handshake c)) : decode raw = ⟨c,1⟩ := by
  refine Eq.trans ?_ (handshake_decode bound)
  have field (i : Nat) (hi : i+8 ≤ 16) :
      readWord raw i = readWord (Confirm.handshake c) i :=
    readLE_agree fun j hj => arg _ (by omega)
  unfold decode
  rw [field 0 (by decide),field 8 (by decide)]

/-- The callee sees the same heap and ring as its caller, even if bytes
    outside the lent node changed while constructing the stack request. -/
theorem prepare_discard (a : Loan m n ⟨c,1⟩) (h : Handoff a.toNode u)
    (same : Same n v u) (arg : Same 16 raw (Confirm.handshake c)) :
    ∃ b : Loan v n (decode raw), topology b.heap = topology a.heap ∧
      ring v (decode raw) = ring m ⟨c,1⟩ ∧
      ∀ out, Partition b out → Partition a out := by
  have eq := h.atCall a same
  have bound : c < 2^64 := by
    have room := Nat.le_trans a.toNode.range.2 (Nat.le_trans (Nat.le_add_right _ _) a.heap.containsHeap.2)
    have width : n < 2^64 := a.heap.sizeWord ▸ DropSpaceRecords.readBound m 0
    change c + 2520 ≤ n at room
    omega
  rw [decode_handshake bound arg]
  refine ⟨Handoff.loan a eq,rfl,eq.geometry,?_⟩
  intro out effect
  obtain ⟨next,start,top,steps,owns⟩ := effect
  refine ⟨next,start,top,?_,fun off => ?_⟩
  · unfold Evolution at steps
    rw [eq.selection,eq.tx,eq.rx] at steps
    exact steps
  rw [owns]
  unfold Retained
  rw [eq.selection,eq.tx,eq.rx]
  rfl

end Quic.DiscardSpace.Registered
