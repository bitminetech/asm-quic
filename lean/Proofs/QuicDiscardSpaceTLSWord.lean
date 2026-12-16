import Proofs.QuicDiscardSpaceOutcome

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc (Heap Bytes heapOffsetField heapUsedField fixedBytes)
open Quic.DropSpaceRecords (Request decode readWord ring referenceFrame
  writeWord_outside readWord_writeWord_outside WordContains)
open Quic.StreamDropRx (readLE_agree view_read)
set_option maxHeartbeats 800000

variable {m u v arg out : Bytes} {n c off : Nat} {q : Request}

private theorem read_same (same : Same n u m) (fit : off + 8 ≤ n) :
    readWord u off = readWord m off := view_read same fit

private theorem ring_view (same : Same n u m) (fit : q.connection + 2520 ≤ n) :
    ring u q = ring m q := by
  have field (i : Nat) (hi : i+8 ≤ n) : readWord u i = readWord m i := view_read same hi
  unfold ring
  rw [field _ (by omega),field _ (by omega),field _ (by omega),field _ (by omega)]

private theorem retirement_read (a : Loan m n (decode arg))
    (live : discarded m (decode arg) = false) (marked : Same n u (mark m (decode arg)))
    (retired : Same n v (DropSpaceRecords.run u arg).1)
    (pos : off = heapOffsetField ∨ off = (decode arg).connection + 2032) :
    readWord v off = readWord m off := by
  have room := a.toNode.range
  have fit := a.heap.containsHeap.2
  have bound := space_end (decode arg)
  have lo : (decode arg).connection ≤ space (decode arg) := Nat.le_add_right _ _
  have low : heapOffsetField + 8 ≤ fixedBytes := by decide
  have before : off + 8 ≤ a.heap.start := by omega
  apply readLE_agree
  intro j hj
  rw [retired _ (by omega),referenceFrame]
  · rw [marked _ (by omega)]
    exact writeWord_outside _ _ _ _ (by unfold WordContains; omega)
  · dsimp only
    rw [ring_view marked (by omega),ring_mark]
    rintro (⟨i,hi,_,word⟩ | word | word | word | word)
    · have first := (info_bounds a live i hi).1
      unfold WordContains at word
      omega
    · unfold WordContains DropSpaceRecords.flight at word
      omega
    · change space (decode arg) + 488 ≤ _ ∧ _ < space (decode arg) + 488 + 8 at word
      omega
    · unfold WordContains at word
      omega
    · unfold WordContains at word
      omega

private theorem release_tls (a : Loan m n q) (start : readWord u heapOffsetField = a.heap.start)
    (r : Release n u off v) :
    readWord v heapOffsetField = a.heap.start ∧
    readWord v (q.connection + 2032) = readWord u (q.connection + 2032) := by
  obtain ⟨h,valid,effect⟩ := r
  have base : h.start = a.heap.start := h.startWord.symm.trans start
  have room := a.toNode.range
  have fit := a.heap.containsHeap.2
  have low : heapOffsetField + 8 ≤ fixedBytes := by decide
  constructor
  · exact (view_read effect (by omega : heapOffsetField + 8 ≤ n)).trans
      ((release_read h valid (.inl (by decide))).trans start)
  · exact (view_read effect (by omega : q.connection + 2032 + 8 ≤ n)).trans
      (release_read h valid (.inr ⟨by omega,by omega⟩))

/-- The TLS allocation pointer is outside the space, ring accounting,
    allocator metadata and the final timer word on both discard paths. -/
theorem tls_word (a : Loan m n (decode arg)) (result : Result n m arg out) :
    readWord out ((decode arg).connection + 2032) =
      readWord m ((decode arg).connection + 2032) := by
  have room := a.toNode.range
  have fit := a.heap.containsHeap.2
  have bound := space_end (decode arg)
  have last : (decode arg).connection + 2032 + 8 ≤ n := by omega
  cases result with
  | already _ same => exact view_read same last
  | discard live marked retired tx rx reset timer =>
    have start := (retirement_read a live marked retired (.inl rfl)).trans a.heap.startWord
    obtain ⟨next,send⟩ := release_tls a start tx
    have recv := (release_tls a next rx).2
    refine Eq.trans (read_same timer last) ?_
    unfold rearm
    dsimp only
    rw [readWord_writeWord_outside _ _ _ _ (Or.inl (by omega))]
    refine Eq.trans (read_same reset last) ?_
    unfold clear
    dsimp only
    repeat' rw [readWord_writeWord_outside _ _ _ _ (by omega)]
    exact recv.trans (send.trans (retirement_read a live marked retired (.inr rfl)))

end Quic.DiscardSpace.Registered
