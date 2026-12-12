import Proofs.QuicAllocSlotARM64Run

namespace Quic.AllocSlot.ARM64
open Arm64 Quic.Baseline Registered

private theorem zero_byte (k : Nat) : UInt8.ofBitVec ((0#64).extractLsb' k 8) = 0 := by
  apply UInt8.toNat_inj.mp
  simp

private theorem zero_slot_bytes (m : Memory) (slot n q : Nat)
    (fit : slot + 8*(n+1) ≤ 2^64) :
    bytes (zeroWords (BitVec.ofNat 64 slot) n m) q =
      if slot+8 ≤ q ∧ q < slot+8*(n+1) then 0 else bytes m q := by
  induction n generalizing m with
  | zero => simp [zeroWords, show ¬ (slot+8 ≤ q ∧ q < slot+8) by omega]
  | succ n ih =>
    have ok : slot + 8*(n+1) + 8 ≤ 2^64 := by omega
    unfold zeroWords
    rw [← BitVec.ofNat_add]
    rw [ih _ (by omega)]
    rw [write64_bytes _ _ _ ok]
    by_cases inside : slot+8 ≤ q ∧ q < slot+8*(n+1)
    · simp [inside, show slot+8 ≤ q ∧ q < slot+8*(n+1+1) by omega]
    · rw [if_neg inside]
      by_cases last : slot+8*(n+1) ≤ q ∧ q < slot+8*(n+1)+8
      · simp [last, show slot+8 ≤ q ∧ q < slot+8*(n+1+1) by omega]
      · simp [last, show ¬ (slot+8 ≤ q ∧ q < slot+8*(n+1+1)) by omega]

private theorem toLE_extract {width : Nat} (v : BitVec (8 * width)) (j : Nat) (h : j < width) :
    (EthLib.Base.ByteOrder.toLE width v.toNat).getD j 0 =
      UInt8.ofBitVec (v.extractLsb' (8*j) 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]

private theorem header_bytes (m : Memory) (slot q : Nat) (fit : slot + 8 ≤ 2^64) :
    bytes ((m.write32 (BitVec.ofNat 64 slot) (m.read32 (BitVec.ofNat 64 slot) + 1)).write32
      (BitVec.ofNat 64 (slot+4)) 1) q =
    if slot ≤ q ∧ q < slot+8 then liveHeader (readLE (bytes m) slot 4) (q-slot)
    else bytes m q := by
  let g := m.read32 (BitVec.ofNat 64 slot)
  have s : slot < 2^64 := by omega
  have ng : readLE (bytes m) slot 4 = g.toNat := by
    have eq := le32 m (BitVec.ofNat 64 slot) (by simp [Nat.mod_eq_of_lt s]; omega)
    simpa [g, Nat.mod_eq_of_lt s] using eq
  change bytes ((m.write32 (BitVec.ofNat 64 slot) (g + 1)).write32
    (BitVec.ofNat 64 (slot+4)) 1) q = _
  rw [write32_bytes _ _ _ (by omega), write32_bytes _ _ _ (by omega)]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have gen : (g + 1).toNat = (g.toNat + 1) % 4294967296 := by
    simp [BitVec.toNat_add]
  by_cases hi : slot+4 ≤ q ∧ q < slot+8
  · rw [if_pos hi, if_pos (show slot ≤ q ∧ q < slot + 8 by omega)]
    have d : ¬ q-slot < 4 := by omega
    by_cases e : q = slot + 4
    · subst q
      simp [liveHeader, Vector.getD, EthLib.Base.ByteOrder.toLE]
    · have zero : UInt8.ofBitVec ((1#32).extractLsb' (8 * (q - (slot + 4))) 8) = 0 := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat, BitVec.extractLsb'_toNat]
        have positive : 1 ≤ 8 * (q - (slot + 4)) := by omega
        have large : 2 ≤ 2 ^ (8 * (q - (slot + 4))) := Nat.pow_le_pow_right (by decide : 0 < 2) positive
        simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show 1 < 2 ^ (8 * (q - (slot + 4))) by omega)]
      rw [show (1 : BitVec 32) = 1#32 from rfl, zero]
      simp [liveHeader, Vector.getD, EthLib.Base.ByteOrder.toLE, d, show q - slot ≠ 4 by omega]
  · rw [if_neg hi]
    by_cases lo : slot ≤ q ∧ q < slot+4
    · rw [if_pos lo, if_pos (show slot ≤ q ∧ q < slot+8 by omega)]
      unfold liveHeader
      rw [ng, ← gen, toLE_extract (g+1) (q-slot) (by omega)]
      simp [show q-slot ≠ 4 by omega]
    · simp [lo, show ¬ (slot ≤ q ∧ q < slot+8) by omega]

theorem finalMemory_bytes (p : Public) (m : Memory)
    (leases : Leases p image.length 0)
    (sel : p.selected = select (tableBytes (bytes m) p.table.toNat) p.count p.stride) :
    bytes (finalMemory p m) = referenceBytes (bytes m) p := by
  cases selection : p.selected with
  | none => funext q; simp [finalMemory, referenceBytes, selection]
  | some offset =>
    obtain ⟨i, loc, bound, endFit⟩ := selectedExtent (bytes m) sel selection
    let slot := p.table.toNat + offset
    let out := p.output.toNat
    have tableValid := leases.valid p.tableRegion (by simp)
    have room : slot + p.stride ≤ 2^64 := by
      unfold Region.Valid at tableValid
      change p.table.toNat + p.tableRegion.size ≤ 2^64 at tableValid
      dsimp [slot]
      omega
    have outFit : out + 8 ≤ 2^64 := leases.valid p.outputRegion (by simp)
    have strides := supportedStride_words leases.stride
    have span : 8 * (p.stride / 8 - 1 + 1) = p.stride := by omega
    have offsetFit : offset < 2^64 := by dsimp [slot] at room; omega
    have slotEq : p.table + BitVec.ofNat 64 offset = BitVec.ofNat 64 slot := by
      unfold slot
      rw [BitVec.ofNat_add]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    have eq4 : BitVec.ofNat 64 slot + 4 = BitVec.ofNat 64 (slot+4) := (BitVec.ofNat_add _ _).symm
    funext q
    simp only [finalMemory, selection, successMemory]
    have outEq : p.output = BitVec.ofNat 64 out := by
      apply BitVec.eq_of_toNat_eq
      simp [out]
    rw [slotEq, eq4, outEq, write64_bytes _ _ _ outFit]
    unfold referenceBytes
    rw [selection]
    dsimp only

    by_cases outputHit : out ≤ q ∧ q < out + 8
    · have h : p.output.toNat ≤ q ∧ q < p.output.toNat + 8 := outputHit
      rw [if_pos outputHit, if_pos h]
      have byte := toLE_extract (BitVec.ofNat 64 offset) (q-out) (show q-out < 8 by omega)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFit] at byte
      exact byte.symm
    · have h : ¬ (p.output.toNat ≤ q ∧ q < p.output.toNat + 8) := outputHit
      rw [if_neg outputHit, if_neg h]
      have zeroEq := zero_slot_bytes
        ((m.write32 (BitVec.ofNat 64 slot) (m.read32 (BitVec.ofNat 64 slot) + 1)).write32
          (BitVec.ofNat 64 (slot+4)) 1) slot (p.stride / 8 - 1) q (by rw [span]; exact room)
      rw [zeroEq, span, header_bytes _ _ _ (by omega)]
      have ng : readLE (tableBytes (bytes m) p.table.toNat) offset 4 = readLE (bytes m) slot 4 := by
        simp only [readLE, tableBytes, slot, Nat.add_assoc]
      have address : q - slot = q - p.table.toNat - offset := by dsimp [slot]; omega
      by_cases state : p.table.toNat ≤ q ∧ q < p.table.toNat + p.tableRegion.size
      · rw [if_pos state]
        unfold byteAfter
        dsimp only

        by_cases selHit : offset ≤ q - p.table.toNat ∧ q - p.table.toNat < offset + p.stride
        · rw [if_pos selHit, ng, ← address]
          by_cases body : slot+8 ≤ q
          · rw [if_pos ⟨body, by dsimp [slot]; omega⟩]
            have d : ¬ q-slot < 4 := by omega
            simp [liveHeader, EthLib.Base.ByteOrder.toLE, Vector.getD, d, show q-slot ≠ 4 by omega]
          · rw [if_neg (by omega), if_pos (by dsimp [slot] at *; omega)]
        · rw [if_neg selHit]
          simp [show ¬ (slot + 8 ≤ q ∧ q < slot + p.stride) by dsimp [slot] at *; omega,
            show ¬ (slot ≤ q ∧ q < slot + 8) by dsimp [slot] at *; omega,
            tableBytes, Nat.add_sub_of_le state.1]
      · simp [state, show ¬ (slot + 8 ≤ q ∧ q < slot + p.stride) by dsimp [slot] at *; omega,
          show ¬ (slot ≤ q ∧ q < slot + 8) by dsimp [slot] at *; omega]

end Quic.AllocSlot.ARM64
