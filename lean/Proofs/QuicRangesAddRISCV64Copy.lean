import Proofs.QuicRangesAddRISCV64Finish
import Proofs.QuicRangesAddByteOrder

noncomputable section

namespace Quic.RangesAdd.RISCV64

open Quic.RISCV64.LinuxRAM

set_option maxHeartbeats 2000000 in
theorem read_word_byte (m : ByteMemory) (src k : Nat) (hk : k < 8) :
    (EthLib.Base.ByteOrder.toLE 8 (readWord m src).toNat).getD k 0 = m (src + k) := by
  rw [littleEndian_byte _ _ hk]
  let get := fun i : Fin 8 => (m (src + i.val)).toBitVec
  have word : readWord m src = get 7 ++ get 6 ++ get 5 ++ get 4 ++ get 3 ++ get 2 ++ get 1 ++ get 0 := by
    have h := littleEndian64 get
    simp only [get, UInt8.ofBitVec_toBitVec] at h
    exact h
  rw [word]
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i small
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    repeat' (first | rfl | omega | split)
  all_goals
    simp [get, show (i < 8) = True by simp [small]] <;> congr 2 <;>
      (first | rfl | change _ = i; omega)


def copySlotBytes (memory : ByteMemory) (dst src : Nat) : ByteMemory :=
  fun q => if dst ≤ q ∧ q < dst + 16 then memory (src + (q - dst)) else memory q

theorem readWord_congr (m n : ByteMemory) (address : Nat)
    (preserved : ∀ i < 8, m (address + i) = n (address + i)) :
    readWord m address = readWord n address := by
  unfold readWord
  congr 2
  ext i hi
  simpa using preserved i hi

theorem readWord_after_disjoint_write (m : ByteMemory) (dst src : Nat) (value : Address)
    (apart : dst + 8 ≤ src ∨ src + 8 ≤ dst) :
    readWord (writeWord m dst value) src = readWord m src := by
  apply readWord_congr
  intro i hi
  exact if_neg (by omega)

theorem copySlot_of_word_stores (m : ByteMemory) (dst src : Nat) :
    writeWord (writeWord m dst (readWord m src)) (dst + 8) (readWord m (src + 8)) =
      copySlotBytes m dst src := by
  funext q
  unfold writeWord copySlotBytes
  split
  · rename_i high
    rw [if_pos (by omega : dst ≤ q ∧ q < dst + 16)]
    rw [read_word_byte _ _ _ (by omega)]
    congr 1
    omega
  · rename_i notHigh
    split
    · rename_i low
      rw [if_pos (by omega : dst ≤ q ∧ q < dst + 16)]
      exact read_word_byte _ _ _ (by omega)
    · rename_i notLow
      rw [if_neg (by omega : ¬(dst ≤ q ∧ q < dst + 16))]

end Quic.RangesAdd.RISCV64
