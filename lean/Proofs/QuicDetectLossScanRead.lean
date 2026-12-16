import Proofs.QuicDetectLossStable
import Proofs.QuicDetectLossBounds

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

variable {p : Buffers} {mem m : Bytes} {a : Input mem p}
variable {n i k : Nat} {slot : Expected.Slot} {r : Ring}
variable {size c : Nat} {x : Expected.Input}

theorem Occupied.slot_inside (ring : Occupied size c r m x) (i : Nat) :
    RecordGone.Inside size (r.slot i) 128 ∧ r.base ≤ r.slot i ∧ r.slot i+128 ≤ r.trailer := by
  have valid := Nat.mod_lt (r.head+i) (by have := ring.first;omega : 0 < r.capacity)
  have ⟨al,room⟩ := ring.fits
  unfold Ring.slot Ring.trailer RecordGone.Inside
  refine ⟨⟨?_,by omega⟩,by omega,by omega⟩
  omega

theorem Occupied.distinct (ring : Occupied size c r m x) (lt : k < i)
    (upper : i < x.occupied.length) :
    r.slot k + 128 ≤ r.slot i ∨ r.slot i + 128 ≤ r.slot k := by
  have count := ring.count
  have diff : (r.head+k) % r.capacity ≠ (r.head+i) % r.capacity :=
    fun eq => (Nat.ne_of_lt lt) (ringIndexInjective _ _ k i ring.first (by omega) (by omega) eq)
  unfold Ring.slot
  omega

theorem Input.occupied (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some slot) :
    Occupied p.extent a.c a.ring (stateBytes mem p) a.x := by
  apply (a.data valid).nonempty
  intro empty
  rw [empty] at atSlot
  simp at atSlot

theorem Stable.before (h : Stable a n m) (valid : a.x.space ≤ 2)
    (i : Nat) (fixed : i < a.c+72 ∨ (a.c+2192 ≤ i ∧ i < a.c+2224) ∨
      (a.c+2256 ≤ i ∧ i < a.c+2296)) : m i = stateBytes mem p i := by
  have limits := timer_bounds a.c a.x
  have bound := a.full.2
  refine h i (by omega) ⟨?_,by omega⟩ (early_bytes a valid _ (by omega))
  rcases fixed with lo|mid|hi
  · exact .inl lo
  · exact .inr (.inl mid)
  · exact .inr (.inr (.inl hi))

theorem Stable.field (h : Stable a n m) (valid : a.x.space ≤ 2)
    (i : Nat) (fixed : i+8 ≤ a.c+72 ∨ (a.c+2192 ≤ i ∧ i+8 ≤ a.c+2224) ∨
      (a.c+2256 ≤ i ∧ i+8 ≤ a.c+2296)) : readWord m i = readWord (stateBytes mem p) i := by
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
  exact StreamDropRx.readLE_agree fun j hj => h.before valid _ (by omega)

theorem Stable.count (h : Stable a n m) (valid : a.x.space ≤ 2) :
    (readWord m (a.c+2216)).toNat = a.x.occupied.length := by
  rw [h.field valid _ (by omega)]
  exact (a.data valid).count

theorem Stable.slot_byte (h : Stable a n m) (valid : a.x.space ≤ 2) (store : Storage a)
    (atSlot : a.x.occupied[n]? = some slot) (j : Nat) (fit : j < 128) :
    m (slot.offset+j) = stateBytes mem p (slot.offset+j) := by
  have ring := a.occupied valid atSlot
  have pos := (ring.slots atSlot).1
  have lt := (List.getElem?_eq_some_iff.mp atSlot).1
  have stored : heapBase (stateBytes mem p) ≤ a.ring.base :=
    (store (by intro eq;rw [eq] at lt;simp at lt)).1
  obtain ⟨inside,lo,_⟩ := ring.slot_inside n
  have bound := inside.2
  have after := ring.afterTable
  have limits := timer_bounds a.c a.x
  refine h _ (by omega) ⟨.inr (.inr (.inr (.inr ⟨by omega,by omega⟩))),.inr (by omega)⟩ ?_
  intro k hk other atOther
  have sep := ring.distinct hk lt
  have old := (ring.slots atOther).1
  omega

theorem Stable.slot_word (h : Stable a n m) (valid : a.x.space ≤ 2) (store : Storage a)
    (atSlot : a.x.occupied[n]? = some slot) (j : Nat) (fit : j+8 ≤ 128) :
    readWord m (slot.offset+j) = readWord (stateBytes mem p) (slot.offset+j) := by
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
  apply StreamDropRx.readLE_agree
  intro k hk
  rw [Nat.add_assoc]
  exact h.slot_byte valid store atSlot _ (by omega)

theorem Stable.packet (h : Stable a n m) (valid : a.x.space ≤ 2) (store : Storage a)
    (atSlot : a.x.occupied[n]? = some slot) : slotData m slot := by
  have info := ((a.occupied valid atSlot).slots atSlot).2
  unfold slotData
  have at0 : readWord m slot.offset = readWord (stateBytes mem p) slot.offset :=
    h.slot_word valid store atSlot 0 (by decide)
  simp only [h.slot_word valid store atSlot 16 (by decide),h.slot_word valid store atSlot 8 (by decide),at0]
  exact info

theorem Stable.history (h : Stable a n m) (valid : a.x.space ≤ 2) (store : Storage a)
    (nonempty : a.x.occupied ≠ []) (j : Nat) (fit : j < 24*a.ring.historyCapacity) :
    m (a.ring.historyBase+j) = stateBytes mem p (a.ring.historyBase+j) := by
  have ring := (a.data valid).nonempty nonempty
  have pos : 0 < a.ring.historyCapacity := by omega
  obtain ⟨after,sep⟩ := ring.separate pos
  have stored : heapBase (stateBytes mem p) ≤ a.ring.historyBase := (store nonempty).2 pos
  have room := ring.trailer.storage.2
  have limits := timer_bounds a.c a.x
  refine h _ (by omega) ⟨.inr (.inr (.inr (.inr ⟨by omega,by omega⟩))),.inr (by omega)⟩ ?_
  intro k _ old atOld
  have index := (ring.slots atOld).1
  obtain ⟨_,lo,hi⟩ := ring.slot_inside k
  omega

theorem empty_test (a : Input mem p) (valid : a.x.space ≤ 2) :
    readWord (cleared (stateBytes mem p) a.c a.x) (a.c+2216) = 0 ↔ a.x.occupied = [] := by
  have limits := timer_bounds a.c a.x
  rw [cleared_away _ _ _ _ (by omega)]
  change readWord (stateBytes mem p) (a.c+2216) = 0 ↔ _
  have eq (v : Address) : v = 0 ↔ v.toNat = 0 := ⟨fun h => h ▸ rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  rw [eq,(a.data valid).count,List.length_eq_zero_iff]

end Quic.DetectLoss.Registered
