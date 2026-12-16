import Proofs.QuicDiscardSpaceTransition
import Proofs.QuicStreamDropRxView

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (InBlock release_location heapAfterRelease released_allocation
  viewHeap view_allocated view_read)
open Quic.DropSpaceRecords (Request readWord decode)

variable {m retired out : Bytes} {n p : Nat} {q : Request}

def ValidPayload (h : Heap m n) (p : Nat) : Prop :=
  p = 0 ∨ ∃ b, allocatedBlock h p = some b

theorem validPayload {h : Heap m n} {size : Nat}
    (owned : p = 0 ∨ Owns h p size) : ValidPayload h p := by
  rcases owned with zero | ⟨b,pick,_⟩
  · exact Or.inl zero
  · exact Or.inr ⟨b,pick⟩

theorem release_read (h : Heap m n) (valid : ValidPayload h p)
    {pos : Nat} (field : pos + 8 ≤ heapUsedField ∨
       (fixedBytes ≤ pos ∧ pos + 8 ≤ h.start)) :
    readWord (after h p) pos = readWord m pos := by
  rcases valid with rfl | ⟨b,pick⟩
  · simp [after,writes]
  · change readLE (after h p) pos 8 = readLE m pos 8
    apply read_unchanged
    intro w hw
    have lo := h.containsHeap.1
    have : heapUsedField ≤ fixedBytes := by decide
    rcases release_location h pick hw with small | ⟨_,_,_,inside⟩
    · unfold WriteApart
      omega
    · right
      unfold InBlock at inside
      omega

/-- Rebuild the partition after the checked byte effect, including a no-op
    release. The successor grant is derived from the original one. -/
theorem release_heap (h : Heap m n) (valid : ValidPayload h p)
    (effect : Same n out (after h p)) :
    ∃ next : Heap out n, next.start = h.start ∧ next.top = h.top ∧
      Transition (topology h) p (topology next) ∧
      ∀ other, (∃ b, allocatedBlock next other = some b) ↔
        other ≠ p ∧ (∃ b, allocatedBlock h other = some b) := by
  rcases valid with rfl | ⟨b,pick⟩
  · have same : ∀ i < n, out i = m i := by simpa [Same,after,writes] using effect
    refine ⟨viewHeap h same,rfl,rfl,.empty _,fun other => ?_⟩
    rw [view_allocated]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨_,_,addr⟩ := allocatedBlock_spec hb
      refine ⟨?_,b,hb⟩
      unfold payloadOffset headerBytes at addr
      omega
    · exact And.right
  · refine ⟨viewHeap (heapAfterRelease h pick) effect,rfl,rfl,.free h pick,fun other => ?_⟩
    rw [view_allocated,released_allocation h pick]

theorem retired_field (a : Loan m n q) (live : discarded m q = false)
    {arg : Bytes} (request : decode arg = q)
    (same : Same n retired (DropSpaceRecords.run (mark m q) arg).1)
    {off : Nat} (field : off = 368 ∨ off = 392) :
    readWord retired (space q + off) = readWord m (space q + off) := by
  have upper := a.heap.containsHeap.2
  have bound := space_end q
  have conn := a.toNode.range
  have low : q.connection ≤ space q := Nat.le_add_right _ _
  change readLE retired (space q + off) 8 = readLE m (space q + off) 8
  apply StreamDropRx.readLE_agree
  intro i hi
  rw [same _ (by omega),DropSpaceRecords.referenceFrame,mark]
  · exact DropSpaceRecords.writeWord_outside _ _ _ _ (by
      unfold DropSpaceRecords.WordContains
      omega)
  · dsimp only
    rw [request,ring_mark]
    rintro (⟨j,hj,_,word⟩ | word | word | word | word)
    · have first := (info_bounds a live j hj).1
      unfold DropSpaceRecords.WordContains at word
      omega
    · unfold DropSpaceRecords.WordContains DropSpaceRecords.flight at word
      omega
    · change space q + 488 ≤ _ ∧ _ < space q + 488 + 8 at word
      omega
    · unfold DropSpaceRecords.WordContains at word
      omega
    · unfold DropSpaceRecords.WordContains at word
      omega

/-- After retiring the sent ring, both CRYPTO offsets still name their
    original allocations. Their backing storage may be adjacent buddies. -/
theorem retired_heap (a : Loan m n q) (live : discarded m q = false)
    {arg : Bytes} (request : decode arg = q)
    (same : Same n retired (DropSpaceRecords.run (mark m q) arg).1) :
    ∃ h : Heap retired n, h.start = a.heap.start ∧ h.top = a.heap.top ∧
      topology h = topology a.heap ∧
      (∀ p, allocatedBlock h p = allocatedBlock a.heap p) ∧
      ValidPayload h (send m q) ∧ ValidPayload h (receive m q) ∧
      send retired q = send m q ∧ receive retired q = receive m q := by
  have keep : ∀ i, Metadata a.heap i → retired i = m i :=
    fun i hi => (same i (metadata_in a.heap hi)).trans (retired_metadata a live request hi)
  refine ⟨carry a.heap keep,rfl,rfl,rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · exact validPayload (a.storage live).tx
  · exact validPayload (a.storage live).rx
  · exact retired_field a live request same (.inl rfl)
  · exact retired_field a live request same (.inr rfl)

theorem second_grant (a : Loan m n q) (live : discarded m q = false)
    (h : Heap retired n) (start : h.start = a.heap.start)
    (tx : ValidPayload h (send m q)) (rx : ValidPayload h (receive m q))
    (input : receive retired q = receive m q)
    (effect : Same n out (after h (send m q))) :
    receive out q = receive m q ∧
    ∃ next : Heap out n, next.start = h.start ∧ next.top = h.top ∧
      Transition (topology h) (send m q) (topology next) ∧
      ValidPayload next (receive m q) ∧
      ∀ other, (∃ b, allocatedBlock next other = some b) ↔
        other ≠ send m q ∧ (∃ b, allocatedBlock h other = some b) := by
  have bound := space_end q
  have conn := a.toNode.range
  have low : q.connection ≤ space q := Nat.le_add_right _ _
  have hi := h.containsHeap.2
  constructor
  · have stable := release_read h tx (pos := space q + 392) (Or.inr (by omega))
    exact (view_read effect (at_ := space q + 392) (width := 8) (by omega)).trans
      (stable.trans input)
  · obtain ⟨next,first,top,step,frame⟩ := release_heap h tx effect
    refine ⟨next,first,top,step,?_,frame⟩
    rcases rx with zero | owned
    · exact Or.inl zero
    · right
      apply (frame _).mpr
      refine ⟨?_,owned⟩
      intro eq
      obtain ⟨b,hb⟩ := owned
      obtain ⟨_,_,addr⟩ := allocatedBlock_spec hb
      unfold payloadOffset headerBytes at addr
      exact (a.storage live).distinct (by omega) eq.symm

end Quic.DiscardSpace.Registered
