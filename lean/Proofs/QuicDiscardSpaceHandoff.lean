import Proofs.QuicDiscardSpaceOutcome
import Proofs.QuicDropSpaceRecordsWords
import Expected.QuicConfirmInput
import Expected.QuicHandshakeCompleteInput

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc (Heap Bytes readLE fixedBytes blockBytes)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec block_bounds blocks_apart)
open Quic.DropSpaceRecords (Request ring readWord writeWord spaceOffset Accounting
  ringFlight ringEliciting flight spaceOutstanding decode readWritten readWord_writeWord_outside)
open Quic.StreamDropRx (readLE_agree readLE_bound)

variable {m u arg : Bytes} {n c : Nat}

theorem handshake_decode (hc : c < 2^64) : decode (Confirm.handshake c) = ⟨c,1⟩ := by
  unfold decode Confirm.handshake
  rw [readWord_writeWord_outside _ 0 8 _ (Or.inl (by decide)),
      readWritten _ _ _ hc,readWritten _ _ _ (by decide)]

/-- A handshake transition may update the state and flags, and on TLS
    completion the first word of its separately owned block. -/
structure Handoff (a : Node m n c) (u : Bytes) : Prop where
  metadata : ∀ i, Metadata a.heap i → u i = m i
  generation : ∀ i < 8, u (c+i) = m (c+i)
  recovery : ∀ i, c + 80 ≤ i → i < c + 2520 → u i = m i
  records : discarded m ⟨c,1⟩ = false → ∀ i < (ring m ⟨c,1⟩).count,
    readWord u ((ring m ⟨c,1⟩).infoOffset i) = readWord m ((ring m ⟨c,1⟩).infoOffset i)

namespace Handoff
variable {a : Node m n c} (h : Handoff a u)
include h

theorem word (d : Nat) (lo : 80 ≤ d) (hi : d + 8 ≤ 2520) :
    readWord u (c + d) = readWord m (c + d) :=
  readLE_agree fun i bound => h.recovery _ (by omega) (by omega)

theorem geometry : ring u ⟨c,1⟩ = ring m ⟨c,1⟩ := by
  unfold ring
  rw [h.word 2192 (by decide) (by decide),h.word 2200 (by decide) (by decide),
      h.word 2208 (by decide) (by decide),h.word 2216 (by decide) (by decide)]

theorem selection : discarded u ⟨c,1⟩ = discarded m ⟨c,1⟩ := by
  unfold discarded space
  rw [h.word (spaceOffset 1) (by decide) (by decide)]

theorem tx : send u ⟨c,1⟩ = send m ⟨c,1⟩ := by
  unfold send space
  simp only [Nat.add_assoc]
  exact h.word _ (by decide) (by decide)

theorem rx : receive u ⟨c,1⟩ = receive m ⟨c,1⟩ := by
  unfold receive space
  simp only [Nat.add_assoc]
  exact h.word _ (by decide) (by decide)

theorem accounting (live : discarded m ⟨c,1⟩ = false) (old : Accounting m ⟨c,1⟩ (ring m ⟨c,1⟩)) :
    Accounting u ⟨c,1⟩ (ring u ⟨c,1⟩) := by
  rw [h.geometry]
  let r := ring m ⟨c,1⟩
  have amounts (k : Nat) (hk : k ≤ r.count) :
      ringFlight u r k = ringFlight m r k ∧
      ∀ s, ringEliciting u r s k = ringEliciting m r s k := by
    induction k with
    | zero => exact ⟨rfl,fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨f,e⟩ := ih (by omega)
      have entry := h.records live k (Nat.lt_of_succ_le hk)
      refine ⟨?_,fun s => ?_⟩
      · rw [ringFlight,ringFlight,f,entry]
      · rw [ringEliciting,ringEliciting,e,entry]
  obtain ⟨f,e⟩ := amounts _ (Nat.le_refl _)
  constructor
  · exact (h.word 2224 (by decide) (by decide)).trans (old.1.trans f.symm)
  · intro s hs
    refine Eq.trans ?_ ((old.2 s hs).trans (e s).symm)
    change readWord u (c + spaceOffset s + 488) = readWord m (c + spaceOffset s + 488)
    rw [Nat.add_assoc]
    have limit := DropSpaceRecords.offsetWithinConnection s
    exact h.word _ (by omega) limit

omit h in
def node (a : Node m n c) (h : Handoff a u) : Node u n c where
  heap := carry a.heap h.metadata
  table := (readLE_agree (fun _ _ => h.metadata _ (.inl (by unfold fixedBytes; omega)))).trans a.table
  count := by
    have count : readWord u 920 = readWord m 920 :=
      readLE_agree fun _ _ => h.metadata _ (.inl (by unfold fixedBytes; omega))
    rw [count]
    exact a.count
  index := a.index
  occupied := by
    have count : readWord u 920 = readWord m 920 :=
      readLE_agree fun _ _ => h.metadata _ (.inl (by unfold fixedBytes; omega))
    rw [count]
    exact a.occupied
  offset := a.offset
  live := by
    refine Eq.trans (readLE_agree ?_) a.live
    intro i hi
    rw [Nat.add_assoc]
    exact h.generation _ (by omega)
  room := by
    have count : readWord u 920 = readWord m 920 :=
      readLE_agree fun _ _ => h.metadata _ (.inl (by unfold fixedBytes; omega))
    rw [count]
    exact a.room

theorem storage (old : Storage ⟨c,1⟩ a.heap) :
    Storage ⟨c,1⟩ (node a h).heap := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h.tx]
    exact old.tx
  · rw [h.rx]
    exact old.rx
  · rw [h.tx,h.rx]
    exact old.distinct
  · rw [h.geometry]
    exact old.history
  · rw [h.geometry,h.tx,h.rx]
    exact old.separate

omit h in
def loan (l : Loan m n ⟨c,1⟩) (h : Handoff l.toNode u) : Loan u n ⟨c,1⟩ where
  toNode := node l.toNode h
  selection := by change 1 < 3; decide
  storage live := h.storage (l.storage (h.selection.symm.trans live))
  recovery live := by
    have old := l.recovery (h.selection.symm.trans live)
    refine ⟨?_,?_,?_,?_,h.accounting (h.selection.symm.trans live) old.accounting⟩
    · rw [h.geometry]
      exact old.head
    · rw [h.geometry]
      exact old.count
    · rw [h.geometry]
      exact old.bound
    · rw [h.geometry]
      exact old.empty

end Handoff
end Quic.DiscardSpace.Registered
