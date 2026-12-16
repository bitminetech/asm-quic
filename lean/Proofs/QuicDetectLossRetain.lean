import Proofs.QuicDetectLossProtect

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

open Quic.RecordGone.Registered (get_frame)
open Quic.HeapAlloc (readLE heapOffsetField)

set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

def heapBase (m : Bytes) := readLE m heapOffsetField 8

variable {p : Buffers} {mem m arg u : Bytes} {c heap i : Nat}
variable {slot : Expected.Slot} {x : Expected.Input}

theorem account_keep (request : RecordGone.request arg = ⟨c,slot.offset,false⟩)
    (keep : Retained c heap (timerOffset c x) i)
    (apart : i < slot.offset+16 ∨ slot.offset+24 ≤ i) :
    RecordGone.account m (RecordGone.request arg) i = m i := by
  rw [request]
  apply RecordGone.account_preserves
  · exact apart
  · change i < c+2224 ∨ c+2224+8 ≤ i
    have limits := timer_bounds c x
    unfold Retained at keep
    omega
  · exact keep.apart _ _ (.inr rfl)

theorem same_heap (head : 928 ≤ c) (room : c+2520 ≤ p.extent)
    (later : c+2520 ≤ slot.offset)
    (eq : ∀ j < p.extent, Retained c heap (timerOffset c x) j →
      (j < slot.offset+16 ∨ slot.offset+24 ≤ j) → u j = m j) :
    heapBase u = heapBase m := by
  apply StreamDropRx.readLE_agree
  intro k hk
  unfold heapOffsetField
  exact eq _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))

/-- Induct over every frame action, including those that update a stream.
    In particular the heap boundary remains the original header word. -/
theorem Handler.preserve (a : Handler p c slot m)
    (head : 928 ≤ c) (room : c+2520 ≤ p.extent) (fits : c < 2^64)
    (later : c+2520 ≤ slot.offset) (base : heapBase m = heap)
    (req : RecordGone.request arg = ⟨c,slot.offset,false⟩)
    {k freed} (prev : RecordGone.Progress p.extent m arg k freed u) :
    ∀ j < p.extent, Retained c heap (timerOffset c x) j →
      (j < slot.offset+16 ∨ slot.offset+24 ≤ j) → u j = m j := by
  induction prev with
  | start ok =>
    intro j hj keep apart
    exact (ok j hj).trans (account_keep req keep apart)
  | @advance k old before f released out prev atIndex step ih =>
    have atSlot : (RecordGone.frameCalls m ⟨c,slot.offset,false⟩)[k]? = some f := by
      rw [req] at atIndex;exact atIndex
    have facts := get_frame _ _ atSlot
    let b : RecordGone.Registered.Buffers := ⟨0,p.state,0,0,0,p.extent⟩
    let d := a.frame req prev atSlot b rfl rfl
    have start : d.layout.heapOffset = heap :=
      d.boundary.trans (d.heap.startWord.symm.trans ((same_heap (p := p) (slot := slot) (x := x) head room later ih).trans base))
    intro j hj keep apart
    cases step with
    | loss _ effect =>
      exact (effect j hj).trans ((callback_keep d facts.1 fits start keep).trans (ih j hj keep apart))
    | ack kind =>
      exact False.elim (Bool.noConfusion (kind.symm.trans facts.2.2.2))

theorem Handler.retained (a : Handler p c slot m)
    (head : 928 ≤ c) (room : c+2520 ≤ p.extent) (fits : c < 2^64)
    (later : c+2520 ≤ slot.offset) (base : heapBase m = heap)
    (req : RecordGone.request arg = ⟨c,slot.offset,false⟩)
    (effect : RecordGone.Result p.extent m arg u)
    (hi : i < p.extent) (keep : Retained c heap (timerOffset c x) i)
    (apart : i < slot.offset+16 ∨ slot.offset+24 ≤ i) :
    u i = m i := by
  obtain ⟨_,prev,_⟩ := effect
  exact a.preserve head room fits later base req prev i hi keep apart

theorem Input.fits (a : Input mem p) : a.c < 2^64 := by
  rw [← a.conn_nat]
  exact BitVec.isLt _

theorem slot_later (r : Ring) (after : c+2520 ≤ r.base) (pos : slot.offset = r.slot i) :
    c+2520 ≤ slot.offset := by
  rw [pos]
  exact Nat.le_trans after (Nat.le_add_right _ _)

theorem Input.later (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some slot) : a.c+2520 ≤ slot.offset := by
  have ne : a.x.occupied ≠ [] := by intro empty;rw [empty] at atSlot;simp at atSlot
  have ring := (a.data valid).nonempty ne
  exact slot_later a.ring ring.afterTable (ring.slots atSlot).1

end Quic.DetectLoss.Registered
