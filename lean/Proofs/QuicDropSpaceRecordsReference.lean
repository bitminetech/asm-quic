import Expected.QuicDropSpaceRecordsContract

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 4000000

theorem writeWord_outside (state : Bytes) (offset word addr : Nat)
    (outside : ¬ WordContains offset addr) :
    writeWord state offset word addr = state addr := by
  unfold writeWord
  exact dif_neg (show ¬ (offset ≤ addr ∧ addr < offset + 8) from outside)

theorem readWord_writeWord_outside (state : Bytes) (src dst word : Nat)
    (apart : src + 8 ≤ dst ∨ dst + 8 ≤ src) :
    readWord (writeWord state dst word) src = readWord state src := by
  unfold readWord
  congr 1
  ext i
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
  apply writeWord_outside
  simp only [WordContains]
  omega

theorem offsetWithinConnection (space : Nat) :
    spaceOffset space + 488 + 8 ≤ connectionStride := by
  unfold spaceOffset
  split <;> try decide
  split <;> decide

theorem connectionRoom {l : Layout req r} (valid : ValidLayout req r l) :
    req.connection + connectionStride ≤ l.tableEnd := by
  rw [valid.connectionOffset, Layout.tableEnd]
  have ind := valid.connectionIndex
  simp only [connectionStride, Quic.ConnAt.stride]
  omega

theorem slotBound (r : Ring) (i : Nat) (count : i < r.count)
    (occupied : r.count ≤ r.capacity) : r.slot i < r.capacity :=
  Nat.mod_lt _ (by omega)

theorem infoRoom {l : Layout req r} (valid : ValidLayout req r l)
    (i : Nat) (occupied : i < r.count) :
    r.records ≤ r.infoOffset i ∧ r.infoOffset i + 8 ≤ r.records + l.recordsExtent := by
  have physical := slotBound r i occupied valid.ringOccupied
  have room := valid.recordsRoom
  simp only [Ring.infoOffset, RingTidy.recordSize, RingTidy.infoOffset] at room ⊢
  omega

private theorem slotWrap (r : Ring) (head : r.head < r.capacity)
    (i : Nat) (inside : i < r.capacity) :
    r.slot i = if r.head + i < r.capacity then r.head + i else r.head + i - r.capacity := by
  unfold Ring.slot RingTidy.slot
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have eq : r.head + i = r.head + i - r.capacity + r.capacity := by omega
    conv => lhs; rw [eq, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem slotInjective (r : Ring) (head : r.head < r.capacity) {i j : Nat}
    (ihi : i < r.capacity) (jhi : j < r.capacity) (equal : r.slot i = r.slot j) :
    i = j := by
  rw [slotWrap r head i ihi, slotWrap r head j jhi] at equal
  split at equal <;> split at equal <;> omega

theorem slotInfoApart (r : Ring) (head : r.head < r.capacity) {i j : Nat}
    (ihi : i < r.capacity) (jhi : j < r.capacity) (distinct : i ≠ j) :
    r.infoOffset i + 8 ≤ r.infoOffset j ∨ r.infoOffset j + 8 ≤ r.infoOffset i := by
  have unequal : r.slot i ≠ r.slot j := fun equal => distinct (slotInjective r head ihi jhi equal)
  simp only [Ring.infoOffset, RingTidy.recordSize, RingTidy.infoOffset]
  omega

theorem sweepFrame (state : Bytes) (req : Request) (r : Ring) (addr : Nat) (count : Nat)
    (outside : ∀ i < count, selected req.space (readWord state (r.infoOffset i)) = true →
      ¬ WordContains (r.infoOffset i) addr) :
    (sweep state req r count).1 addr = state addr := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have past := ih (fun i hi => outside i (by omega))
    simp only [sweep]
    split
    · rename_i yes
      rw [writeWord_outside _ _ _ _ (outside n (by omega) yes)]
      exact past
    · exact past

theorem referenceFrame : ReferenceFrame := by
  intro state request addr req r outside
  have selectedOutside (i : Nat) (hi : i < r.count)
      (yes : selected req.space (readWord state (r.infoOffset i)) = true) :
      ¬ WordContains (r.infoOffset i) addr := fun inside =>
    outside (.inl ⟨i, hi, yes, inside⟩)
  have flightOutside : ¬ WordContains (flight req) addr :=
    fun inside => outside (.inr (.inl inside))
  have elicitingOutside : ¬ WordContains (spaceOutstanding req) addr :=
    fun inside => outside (.inr (.inr (.inl inside)))
  have headOutside : ¬ WordContains (req.connection + 2208) addr :=
    fun inside => outside (.inr (.inr (.inr (.inl inside))))
  have countOutside : ¬ WordContains (req.connection + 2216) addr :=
    fun inside => outside (.inr (.inr (.inr (.inr inside))))
  have sweepEq := sweepFrame state req r addr r.count selectedOutside
  have tidyEq (s : Bytes) : tidy s req r addr = s addr := by
    unfold tidy
    split
    · rfl
    · rw [writeWord_outside _ _ _ _ countOutside, writeWord_outside _ _ _ _ headOutside]
  cases hs : sweep state req r r.count with
  | mk retired total =>
    rw [hs] at sweepEq
    have accounted (n : Nat) :
        (if n = 0 then retired else
          writeWord retired (flight req) (readWord state (flight req) - n)) addr = state addr := by
      split
      · exact sweepEq
      · exact (writeWord_outside _ _ _ _ flightOutside).trans sweepEq
    have hs' : sweep state (decode request) (ring state (decode request))
        (ring state (decode request)).count = (retired, total) := hs
    simp only [run, hs']
    exact (tidyEq _).trans ((writeWord_outside _ _ _ _ elicitingOutside).trans (accounted total))

theorem retiredFlight_le (space info : Nat) : retiredFlight space info ≤ recordFlight info := by
  cases hl : live info <;> cases hs : packetSpace info == space <;> cases hf : inFlight info <;>
    simp [retiredFlight, recordFlight, selected, hl, hs, hf]

theorem sweepFlightBound (state : Bytes) (req : Request) (r : Ring) (n : Nat) :
    (sweep state req r n).2 ≤ ringFlight state r n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add ih (retiredFlight_le req.space (readWord state (r.infoOffset n)))

/-- The per-record saturated accounting used by the machine under the caller's
accounting invariant agrees with subtraction of the total retired volume. -/
theorem subtractRetired (before retired previous : Nat) :
    before - previous - retired = before - (previous + retired) := by omega

end Quic.DropSpaceRecords
