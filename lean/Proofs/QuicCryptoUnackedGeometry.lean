import Expected.QuicCryptoUnackedContract

namespace Quic.CryptoUnacked
open Quic.Baseline

@[simp] theorem address_zero (a : Address) : address a 0 = a := by simp [address]

theorem address_add (a : Address) (i j : Nat) :
    address (address a i) j = address a (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem address_toNat (base : Address) (off : Nat) (less : base.toNat + off < 2^64) :
    (address base off).toNat = base.toNat + off := by
  unfold address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt less]

theorem address_fits (r : Region) (valid : r.Valid) (off width : Nat)
    (widthPositive : 0 < width) (bounded : off + width ≤ r.size) :
    fits r (address r.base off) width := by
  unfold Region.Valid at valid
  unfold fits
  rw [address_toNat r.base off (by omega)]
  constructor <;> omega

theorem Fits.contains {r : Region} {a : Address} {width : Nat} (h : fits r a width)
    (w : 0 < width) : r.Contains a := by
  obtain ⟨lower, upper⟩ := h
  exact ⟨lower, by omega⟩

theorem fit_request {l : Layout} {slots : Nat → Record} (h : WellFormed l slots)
    {off width : Nat} (pos : 0 < width) (length : off + width ≤ 16) :
    fits l.requestRegion (address l.request off) width :=
  address_fits _ h.requestValid off width pos length

theorem fit_conn {l : Layout} {slots : Nat → Record} (h : WellFormed l slots)
    {off width : Nat} (pos : 0 < width) (withinConn : off + width ≤ connectionSize) :
    fits l.stateRegion (address l.conn off) width := by
  rw [Layout.conn, address_add]
  exact address_fits _ h.stateValid _ _ pos (by change _ ≤ l.extent; have := h.connectionFits; omega)

theorem fit_result {l : Layout} {slots : Nat → Record} (h : WellFormed l slots) :
    fits l.resultRegion l.result 8 := by
  simpa using address_fits _ h.resultValid 0 8 (by decide) (by change 8 ≤ 8; decide)

theorem fit_sent {l : Layout} {slots : Nat → Record} (h : WellFormed l slots) :
    fits l.stateRegion l.sent 8 := by
  apply fit_conn h (by decide)
  have := h.spaceInRange
  simp [sentOffset, connectionSize]
  omega

theorem fit_slot {l : Layout} {slots : Nat → Record} (h : WellFormed l slots)
    {j off width : Nat} (hj : j < l.count) (pos : 0 < width)
    (withinSlot : off + width ≤ recordSize) :
    fits l.stateRegion (address (l.slot j) off) width := by
  rw [Layout.slot, Layout.ring, address_add, address_add]
  have cap : 0 < l.capacity := by have := h.countInRange; omega
  have slot : (l.head + j) % l.capacity < l.capacity := Nat.mod_lt _ cap
  have span := h.ringFits (by omega)
  simp only [recordSize] at *
  exact address_fits _ h.stateValid _ _ pos (by change _ ≤ l.extent; omega)

theorem slot_zero {l : Layout} {slots : Nat → Record} (h : WellFormed l slots)
    (someRecords : 0 < l.count) :
    l.slot 0 = address l.ring (recordSize * l.head) := by
  simp [Layout.slot, Nat.mod_eq_of_lt (h.headInRange someRecords)]

theorem slot_successor {l : Layout} {slots : Nat → Record} (h : WellFormed l slots)
    {j : Nat} (hj : j < l.count) :
    let next := address (l.slot j) recordSize
    let ringEnd := address l.ring (recordSize * l.capacity)
    (if next = ringEnd then l.ring else next) = l.slot (j + 1) := by
  have cap : 0 < l.capacity := by have := h.countInRange; omega
  let k := (l.head + j) % l.capacity
  have kl : k < l.capacity := Nat.mod_lt _ cap
  have bound := h.capacityLimit
  have natStep : (l.head + (j + 1)) % l.capacity = (k + 1) % l.capacity := by
    rw [← Nat.add_assoc, Nat.add_mod]
    simp [k, Nat.add_mod_mod]
  have addr_cancel (i j : Nat) (hi : i < 2^64) (hj : j < 2^64) :
      address l.ring i = address l.ring j ↔ i = j := by
    constructor
    · intro eq
      unfold address at eq
      have bits : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
      simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg BitVec.toNat bits
    · rintro rfl
      rfl
  change (if address (address l.ring (recordSize * k)) recordSize =
      address l.ring (recordSize * l.capacity) then l.ring
      else address (address l.ring (recordSize * k)) recordSize) = l.slot (j + 1)
  rw [address_add, ← Nat.mul_succ, Layout.slot, natStep]
  have check := addr_cancel (recordSize * (k + 1)) (recordSize * l.capacity)
    (by simp [recordSize]; omega) (by simp [recordSize]; omega)
  simp only [check]
  by_cases wrap : k + 1 = l.capacity
  · simp [wrap]
  · have below : k + 1 < l.capacity := by omega
    have unequal : recordSize * (k + 1) ≠ recordSize * l.capacity := by unfold recordSize; omega
    simp [unequal, Nat.mod_eq_of_lt below]

end Quic.CryptoUnacked
