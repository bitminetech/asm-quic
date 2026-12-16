import Proofs.QuicDiscardSpaceHeap

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc (blockBytes)
open Quic.HeapFree (allocatedBlock_spec)
open Quic.DropSpaceRecords
variable {m : Bytes} {n : Nat} {q : Request}

theorem space_end (q : Request) : space q + 496 ≤ q.connection + 1832 := by
  have fit : spaceOffset q.space + 496 ≤ 1832 := by
    unfold spaceOffset
    split <;> try decide
    split <;> decide
  unfold space
  omega

theorem ring_mark (m : Bytes) (q : Request) : ring (mark m q) q = ring m q := by
  have bound := space_end q
  unfold ring mark
  rw [readWord_writeWord_outside _ _ _ _ (Or.inr (by omega)),
      readWord_writeWord_outside _ _ _ _ (Or.inr (by omega)),
      readWord_writeWord_outside _ _ _ _ (Or.inr (by omega)),
      readWord_writeWord_outside _ _ _ _ (Or.inr (by omega))]

theorem info_bounds (a : Loan m n q) (live : discarded m q = false)
    (j : Nat) (hj : j < (ring m q).count) :
    let r := ring m q
    a.heap.start ≤ r.infoOffset j ∧ r.infoOffset j + 8 ≤ n ∧
    r.records ≤ r.infoOffset j ∧ r.infoOffset j + 8 ≤ r.records + 128 * r.capacity := by
  let r := ring m q
  have count := (a.recovery live).count
  have physical := slotBound r j hj count
  obtain ⟨b,hb,room⟩ := (a.storage live).history (by omega)
  obtain ⟨member,_,addr⟩ := allocatedBlock_spec hb
  have fit := (a.heap.headers _ member).2.2.2.1
  have upper := a.heap.containsHeap.2
  change r.records = a.heap.start + b.offset + 16 at addr
  change 16 + 128*r.capacity ≤ blockBytes b.order at room
  change a.heap.start ≤ r.records + 128 * r.slot j + 16 ∧
    r.records + 128 * r.slot j + 16 + 8 ≤ n ∧
    r.records ≤ r.records + 128 * r.slot j + 16 ∧
    r.records + 128 * r.slot j + 16 + 8 ≤ r.records + 128 * r.capacity
  omega

theorem unchanged_info (a : Loan m n q) (live : discarded m q = false)
    (j : Nat) (hj : j < (ring m q).count) :
    readWord (mark m q) ((ring m q).infoOffset j) =
      readWord m ((ring m q).infoOffset j) := by
  have bound := space_end q
  have endConn := a.toNode.range.2
  have first := (info_bounds a live j hj).1
  apply readWord_writeWord_outside
  exact Or.inr (by omega)

theorem accounting_mark (a : Loan m n q) (live : discarded m q = false) :
    Accounting (mark m q) q (ring m q) := by
  have prior := (a.recovery live).accounting
  have totals (k : Nat) (hk : k ≤ (ring m q).count) :
      ringFlight (mark m q) (ring m q) k = ringFlight m (ring m q) k ∧
      ∀ s, ringEliciting (mark m q) (ring m q) s k = ringEliciting m (ring m q) s k := by
    induction k with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨flightEq,elicitEq⟩ := ih (by omega)
      have eq := unchanged_info a live k (by omega)
      refine ⟨?_,fun s => ?_⟩
      · rw [ringFlight,ringFlight,flightEq,eq]
      · rw [ringEliciting,ringEliciting,elicitEq,eq]
  obtain ⟨flightEq,elicitEq⟩ := totals _ (Nat.le_refl _)
  have bound := space_end q
  constructor
  · rw [flightEq,← prior.1]
    exact readWord_writeWord_outside _ _ _ _ (Or.inr (by unfold flight; omega))
  · intro s hs
    rw [elicitEq,← prior.2 s hs]
    apply readWord_writeWord_outside
    change q.connection + spaceOffset s + 488 + 8 ≤ q.connection + spaceOffset q.space ∨
      q.connection + spaceOffset q.space + 8 ≤ q.connection + spaceOffset s + 488
    have sp := a.selection
    generalize q.space = t at sp ⊢
    have casesS : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    have casesT : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases casesS with rfl | rfl | rfl <;> rcases casesT with rfl | rfl | rfl <;>
      simp [spaceOffset, Space.offset, Space.PacketNumberSpace.index] <;> omega

/-- The retirement sweep changes exactly the permitted recovery words.
    Every ring write is inside an allocated payload, away from all headers
    and the links of every free block. -/
theorem retired_metadata (a : Loan m n q) (live : discarded m q = false)
    {arg : Bytes} (request : decode arg = q) {i : Nat} (hi : Metadata a.heap i) :
    (run (mark m q) arg).1 i = m i := by
  refine Eq.trans (referenceFrame _ _ _ ?_) (mark_metadata a.toNode hi)
  dsimp only
  rw [request,ring_mark]
  have sep := a.toNode.apart hi
  have bound := space_end q
  rintro (⟨j,hj,_,word⟩ | word | word | word | word)
  · obtain ⟨_,_,lo,high⟩ := info_bounds a live j hj
    have cap := (a.recovery live).count
    have apart := metadata_apart a.heap ((a.storage live).history (by omega)) hi
    unfold WordContains at word
    omega
  · unfold WordContains flight at word
    omega
  · change space q + 488 ≤ i ∧ i < space q + 488 + 8 at word
    have low : q.connection ≤ space q := Nat.le_add_right _ _
    omega
  · unfold WordContains at word
    omega
  · unfold WordContains at word
    omega

end Quic.DiscardSpace.Registered
