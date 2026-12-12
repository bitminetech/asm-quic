import Proofs.QuicHeapAllocARM64Memory
import Proofs.QuicHeapAllocOutput

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline

private theorem toLE_extract {width : Nat} (v : BitVec (8 * width)) (j : Nat) (h : j < width) :
    (EthLib.Base.ByteOrder.toLE width v.toNat).getD j 0 =
      UInt8.ofBitVec (v.extractLsb' (8*j) 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]

theorem write32_reference (m : Memory) (addr : Word) (v : BitVec 32)
    (fit : addr.toNat + 4 ≤ 2^64) :
    bytes (m.write32 addr v) = (⟨addr.toNat, 4, v.toNat⟩ : Write).apply (bytes m) := by
  have machine := write32_bytes m addr.toNat v fit
  have repr : BitVec.ofNat 64 addr.toNat = addr := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt addr)])
  rw [repr] at machine
  rw [machine]
  funext q
  dsimp only [Write.apply]
  split
  · rename_i loc
    exact (toLE_extract (width := 4) v (q - addr.toNat) (by omega)).symm
  · rfl

theorem write64_reference (m : Memory) (addr v : Word)
    (fit : addr.toNat + 8 ≤ 2^64) :
    bytes (m.write64 addr v) = (⟨addr.toNat, 8, v.toNat⟩ : Write).apply (bytes m) := by
  have machine := write64_bytes m addr.toNat v fit
  have repr : BitVec.ofNat 64 addr.toNat = addr := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt addr)])
  rw [repr] at machine
  rw [machine]
  funext q
  dsimp only [Write.apply]
  split
  · rename_i loc
    exact (toLE_extract (width := 8) v (q - addr.toNat) (by omega)).symm
  · rfl

theorem state_write64 {p : Buffers} (m : Memory) (w : Write) (valid : p.stateRegion.Valid)
    (wide : w.width = 8) (fit : w.offset + 8 ≤ p.extent) (value : w.value < 2^64) :
    bytes (m.write64 (p.state + BitVec.ofNat 64 w.offset) (BitVec.ofNat 64 w.value)) =
      (relocate p w).apply (bytes m) := by
  obtain ⟨offset, width, word⟩ := w
  change width = 8 at wide
  subst width
  change word < 2^64 at value
  change offset + 8 ≤ p.extent at fit
  have ptr : (p.state + BitVec.ofNat 64 offset).toNat = p.state.toNat + offset := offset_nat valid (d := offset) (w := 8) (by exact fit) (by decide)
  have fits : (p.state + BitVec.ofNat 64 offset).toNat + 8 ≤ 2^64 := by
    rw [ptr]
    change p.state.toNat + p.extent ≤ 2^64 at valid
    change offset + 8 ≤ p.extent at fit
    omega
  rw [write64_reference _ _ _ fits, ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt value]
  rfl

theorem state_write32 {p : Buffers} (m : Memory) (w : Write) (valid : p.stateRegion.Valid)
    (wide : w.width = 4) (fit : w.offset + 4 ≤ p.extent) (value : w.value < 2^32) :
    bytes (m.write32 (p.state + BitVec.ofNat 64 w.offset) (BitVec.ofNat 32 w.value)) =
      (relocate p w).apply (bytes m) := by
  obtain ⟨offset, width, word⟩ := w
  change width = 4 at wide
  subst width
  change word < 2^32 at value
  change offset + 4 ≤ p.extent at fit
  have ptr : (p.state + BitVec.ofNat 64 offset).toNat = p.state.toNat + offset := offset_nat valid (d := offset) (w := 4) (by exact fit) (by decide)
  have fits : (p.state + BitVec.ofNat 64 offset).toNat + 4 ≤ 2^64 := by
    rw [ptr]
    change p.state.toNat + p.extent ≤ 2^64 at valid
    change offset + 4 ≤ p.extent at fit
    omega
  rw [write32_reference _ _ _ fits, ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt value]
  rfl

theorem state_write64_word {p : Buffers} (m : Memory) (offset word : Nat) (valid : p.stateRegion.Valid)
    (fit : offset + 8 ≤ p.extent) (value : word < 2^64) :
    bytes (m.write64 (p.state + BitVec.ofNat 64 offset) (BitVec.ofNat 64 word)) =
      (relocate p ⟨offset, 8, word⟩).apply (bytes m) :=
  @state_write64 p m ⟨offset, 8, word⟩ valid rfl fit value

theorem state_write32_word {p : Buffers} (m : Memory) (offset word : Nat) (valid : p.stateRegion.Valid)
    (fit : offset + 4 ≤ p.extent) (value : word < 2^32) :
    bytes (m.write32 (p.state + BitVec.ofNat 64 offset) (BitVec.ofNat 32 word)) =
      (relocate p ⟨offset, 4, word⟩).apply (bytes m) :=
  @state_write32 p m ⟨offset, 4, word⟩ valid rfl fit value

theorem write64_nat (m : Memory) (addr : Word) (word : Nat)
    (fit : addr.toNat + 8 ≤ 2^64) :
    bytes (m.write64 addr (BitVec.ofNat 64 word)) = (⟨addr.toNat, 8, word⟩ : Write).apply (bytes m) := by
  rw [write64_reference _ _ _ fit]
  funext q
  dsimp only [Write.apply]
  split
  · rename_i loc
    let j := q - addr.toNat
    have jbound : j < 8 := by dsimp [j]; omega
    have power : 2^(8*j) * 2^(64-8*j) = 2^64 := by rw [← Nat.pow_add]; congr 1; omega
    have divides : 256 ∣ 2^(64 - 8*j) := by
      refine ⟨2^(56-8*j), ?_⟩
      change 2^(64-8*j) = 2^8 * 2^(56-8*j)
      rw [← Nat.pow_add]
      congr 1
      omega
    apply UInt8.toNat_inj.mp
    have same : (word % 2^64 / 2^(8*j)) % 256 = (word / 2^(8*j)) % 256 := by
      rw [← power, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ divides]
    simpa [EthLib.Base.ByteOrder.toLE, Vector.getD, jbound, j, Nat.shiftRight_eq_div_pow] using same
  · rfl

end Quic.HeapAlloc.ARM64
