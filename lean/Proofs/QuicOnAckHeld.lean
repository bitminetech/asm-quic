import Proofs.QuicRecordGoneOwnership
import Proofs.QuicStreamAckedPolicy
import Proofs.QuicStreamDropRxReleaseFrame

namespace Quic.OnAck.Registered
open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset after)
open Quic.StreamDropRx (heapAfterRelease released_allocated release_preserves_other_block)

set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

variable {m u : Bytes} {n i s p : Nat} {h : Heap m n} {ps : List Nat}

/-- A byte outside allocator bookkeeping and outside all send chunks that
    this frame may release. In the heap it must belong to a live block. -/
def Held (h : Heap m n) (ps : List Nat) (i : Nat) :=
  i < heapUsedField ∨ (fixedBytes ≤ i ∧ i < h.start) ∨
    ∃ b ∈ h.blocks, b.free = false ∧ payloadOffset h.start b.offset ∉ ps ∧
      h.start+b.offset ≤ i ∧ i+1 ≤ h.start+b.offset+blockBytes b.order

theorem Held.transfer (x : Held h ps i) (k : Heap u n)
    (start : k.start = h.start) (keep : ∀ b ∈ h.blocks, b ∈ k.blocks) : Held k ps i := by
  unfold Held at *
  rw [start]
  rcases x with low|mid|⟨b,member,rest⟩
  · exact .inl low
  · exact .inr (.inl mid)
  exact .inr (.inr ⟨b,keep b member,rest⟩)

theorem Held.rebase (x : Held h ps i) (k : Heap m n) : Held k ps i :=
  x.transfer k (k.startWord.symm.trans h.startWord)
    (fun _ member => RecordGone.Registered.same_partition h k member)

theorem Held.edited (x : Held h ps i) (edit : StreamAdvance.Edit s m u)
    (slot : StreamAdvance.StreamSlot h s) : Held (edit.heap h slot) ps i :=
  x.transfer _ rfl (fun _ member => member)

private theorem byteRead (m : Bytes) (i : Nat) : readLE m i 1 = (m i).toNat := by
  rw [Quic.StreamDropRx.readLE_succ]
  simp [readLE,EthLib.Base.ByteOrder.ofLE]

theorem Held.release (x : Held h (p::ps) i) {a : Block} (pick : allocatedBlock h p = some a) :
    Held (heapAfterRelease h pick) ps i ∧ after h p i = m i := by
  have early (low : i < heapUsedField ∨ fixedBytes ≤ i ∧ i < h.start) : after h p i = m i := by
    apply UInt8.toNat_inj.mp
    rw [← byteRead,← byteRead]
    apply HeapFree.read_unchanged
    intro w hw
    rcases StreamDropRx.release_location h pick hw with small|⟨b,_,_,block⟩
    · unfold HeapFree.WriteApart;omega
    have := h.containsHeap.1
    unfold StreamDropRx.InBlock at block
    unfold HeapFree.WriteApart heapUsedField fixedBytes at *
    omega
  rcases x with lo|mid|⟨b,member,busy,apart,span⟩
  · exact ⟨.inl lo,early (.inl lo)⟩
  · exact ⟨.inr (.inl mid),early (.inr mid)⟩
  have ne : b ≠ a := by
    intro eq
    subst b
    exact apart (List.mem_cons.mpr (.inl (allocatedBlock_spec pick).2.2.symm))
  have keep : b ∈ (heapAfterRelease h pick).blocks :=
    (released_allocated h.uniqueBlock (HeapFree.coalesce h (h.top-a.order) a.offset a.order) a b busy).mpr
      ⟨member,ne⟩
  refine ⟨.inr (.inr ⟨b,keep,busy,fun mem => apart (.tail _ mem),span⟩),?_⟩
  have eq := release_preserves_other_block h pick member busy ne i 1 span
  rw [byteRead,byteRead] at eq
  exact UInt8.toNat_inj.mp eq

end Quic.OnAck.Registered
