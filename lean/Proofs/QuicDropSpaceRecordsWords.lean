import Proofs.QuicDropSpaceRecordsReference

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

theorem readExpanded (s : Bytes) (a : Nat) :
    readWord s a =
      (s (a+0)).toNat + 256 * ((s (a+1)).toNat + 256 * ((s (a+2)).toNat +
      256 * ((s (a+3)).toNat + 256 * ((s (a+4)).toNat + 256 * ((s (a+5)).toNat +
      256 * ((s (a+6)).toNat + 256 * (s (a+7)).toNat)))))) := rfl

theorem readBound (s : Bytes) (a : Nat) : readWord s a < 2^64 := by
  rw [readExpanded]
  have h0 := (s (a+0)).toNat_lt
  have h1 := (s (a+1)).toNat_lt
  have h2 := (s (a+2)).toNat_lt
  have h3 := (s (a+3)).toNat_lt
  have h4 := (s (a+4)).toNat_lt
  have h5 := (s (a+5)).toNat_lt
  have h6 := (s (a+6)).toNat_lt
  have h7 := (s (a+7)).toNat_lt
  omega

theorem writeAt (s : Bytes) (a v i : Nat) (hi : i < 8) :
    (writeWord s a v (a+i)).toNat = v / 2^(8*i) % 256 := by
  unfold writeWord
  rw [dif_pos (show a ≤ a+i ∧ a+i < a+8 by omega)]
  simp [EthLib.Base.ByteOrder.toLE,Nat.shiftRight_eq_div_pow]

theorem readWritten (s : Bytes) (a v : Nat) (hv : v < 2^64) : readWord (writeWord s a v) a = v := by
  rw [readExpanded]
  simp (disch := decide) only [writeAt]
  simp only [Nat.reduceMul,Nat.reducePow]
  omega

theorem writeRead (s : Bytes) (a : Nat) : writeWord s a (readWord s a) = s := by
  funext i
  by_cases hi : WordContains a i
  · obtain ⟨lo,up⟩ := hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    have hj : j < 8 := by omega
    apply UInt8.toNat_inj.mp
    rw [writeAt _ _ _ _ hj,readExpanded]
    have h0 := (s (a+0)).toNat_lt
    have h1 := (s (a+1)).toNat_lt
    have h2 := (s (a+2)).toNat_lt
    have h3 := (s (a+3)).toNat_lt
    have h4 := (s (a+4)).toNat_lt
    have h5 := (s (a+5)).toNat_lt
    have h6 := (s (a+6)).toNat_lt
    have h7 := (s (a+7)).toNat_lt
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Nat.reduceMul,Nat.reducePow] <;> omega
  · exact writeWord_outside _ _ _ _ hi

theorem overwrite (s : Bytes) (a x y : Nat) :
    writeWord (writeWord s a x) a y = writeWord s a y := by
  funext i
  unfold writeWord
  split <;> rfl

theorem commute (s : Bytes) {a b : Nat} (x y : Nat) (apart : a+8 ≤ b ∨ b+8 ≤ a) :
    writeWord (writeWord s a x) b y = writeWord (writeWord s b y) a x := by
  funext i
  unfold writeWord
  split <;> split <;> first | rfl | omega

theorem wordBit (s : Bytes) (a : Nat) :
    (s (a+3)).toNat.testBit 0 = live (readWord s a) := by
  have inv := writeAt s a (readWord s a) 3 (by decide)
  rw [writeRead] at inv
  rw [inv,live,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
  simp only [Nat.reduceMul,Nat.reducePow]
  simp [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 256)]

theorem liveRetired {w : Nat} (h : live w = true) : live (retire w) = false := by
  unfold live at *
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,decide_eq_false_iff_not,retire] at *
  omega

end Quic.DropSpaceRecords
