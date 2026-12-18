import Proofs.QuicOnStopSendingFields
import Proofs.QuicStreamResetLocalBridge

namespace Quic.OnStopSending

open Quic.HeapAlloc Quic.HeapFree
open Quic.PeerStream (Layout Directory add decoded countWrite add_eq)
open Quic.StreamDrop (write_other)
open Quic.StreamDropRx (readLE_agree)
open Quic.StreamNew (readFrame root_before)

variable {l : Layout} {m : Bytes} {i n k bit : Nat} {xs : List Nat}

theorem addRead (b : StreamFree.Bounds l.base n) (ok : i < l.count)
    (bit k : Nat) (m : Bytes) (a w : Nat) (sep : a + w ≤ fixedBytes ∨ n ≤ a) :
    readLE (add l m bit k i) a w = readLE m a w := by
  have slot := b.slot_fit (i := i) ok
  have root := root_before b i
  have conn : fixedBytes ≤ l.base.conn := by
    simp only [fixedBytes,StreamFree.Layout.conn,ConnAt.slotOffset,ConnAt.tableOffset]; omega
  have r : l.base.root = l.base.conn + 2184 := rfl
  let buf := (StreamNew.fields l m (PeerStream.child l bit k) i).foldl
    (fun b w => w.apply b) (StreamNew.reserve l m i)
  have apart : WriteApart (countWrite l (k+1)) a w := by
    simp only [WriteApart,countWrite]; omega
  refine (write_other buf _ a w apart).trans ?_
  unfold buf
  refine (read_unchanged _ _ _ _ ?_).trans ?_
  · intro write hw
    have := StreamNew.field_zone hw
    unfold WriteApart
    omega
  · apply readLE_agree
    intro j hj
    unfold StreamNew.reserve StreamAt.stride
    exact if_neg (by omega)

def addedHeap (h : Heap m n) (b : StreamFree.Bounds l.base h.start)
    (ok : i < l.count) (bit k : Nat) :
    Heap (add l m bit k i) n where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (addRead b ok bit k m 0 8 (Or.inl (by decide))).trans h.sizeWord
  startWord := (addRead b ok bit k m heapOffsetField 8 (Or.inl (by decide))).trans h.startWord
  size := (addRead b ok bit k m heapSizeField 8 (Or.inl (by decide))).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers block member := by
    obtain ⟨minOrder, maxOrder, align, within, order, free⟩ := h.headers block member
    rw [addRead b ok bit k m (h.start + block.offset) 4 (Or.inr (by omega)),
      addRead b ok bit k m (h.start + block.offset + 4) 4 (Or.inr (by omega))]
    exact ⟨minOrder, maxOrder, align, within, order, free⟩
  used := (addRead b ok bit k m heapUsedField 8 (Or.inl (by decide))).trans h.used
  listed := h.listed
  heads order bound :=
    (addRead b ok bit k m (Quic.HeapAlloc.headField order) 8
      (Or.inl (Quic.HeapAlloc.head_fits bound))).trans (h.heads order bound)
  links order index off found := by
    rw [addRead b ok bit k m (h.start + off + 8) 8 (Or.inr (by omega)),
      addRead b ok bit k m (h.start + off + 16) 8 (Or.inr (by omega))]
    exact h.links order index off found


set_option maxHeartbeats 800000 in
theorem emptyHead (b : StreamFree.Bounds l.base n) (m : Bytes) (i bit k : Nat)
    (d : Nat) (which : d = 72 ∨ d = 304) :
    readLE (add l m bit k i) (l.base.slot i + d) 8 = 0 := by
  have root := root_before b i
  have r : l.base.root = l.base.conn + 2184 := rfl
  let buf := (StreamNew.fields l m (PeerStream.child l bit k) i).foldl
    (fun b w => w.apply b) (StreamNew.reserve l m i)
  have apart : WriteApart (countWrite l (k+1)) (l.base.slot i + d) 8 := by
    simp only [WriteApart,countWrite]; omega
  refine (write_other buf _ _ _ apart).trans ?_
  unfold buf
  refine (read_unchanged _ _ _ _ ?_).trans ?_
  · intro write hw
    simp only [StreamNew.fields,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [WriteApart] <;> omega
  · refine Eq.trans ?_ PeerStream.zeroTag
    · apply readLE_agree
      intro j hj
      unfold StreamNew.reserve StreamAt.stride
      rw [if_pos (by omega)]
      rw [show l.base.slot i + d + j - l.base.slot i = d + j by omega]
      simp [AllocSlot.liveHeader,Vector.getD,EthLib.Base.ByteOrder.toLE,show ¬ d + j < 4 by omega,
        show d + j ≠ 4 by omega]

end Quic.OnStopSending
