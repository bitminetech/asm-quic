import Proofs.QuicRecvPNARM64Bytes
import Proofs.QuicRecvPNMemoryReference
import Proofs.QuicRangeInsertARM64Bytes
import Proofs.QuicRangeRemoveARM64Bytes

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

theorem spaceLimit {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s) :
    s.layout.space.base.toNat + spaceSize ≤ 2^64 :=
  Nat.le_trans (Nat.add_le_add_left loaded.geom.extent.1 _) (loaded.geom.valid _ (by simp))

theorem seenLimit {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s) :
    s.layout.seen.base.toNat + 8 ≤ 2^64 :=
  Nat.le_trans (Nat.add_le_add_left loaded.geom.extent.2.2 _) (loaded.geom.valid _ (by simp))

theorem spaceOutside {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {a : Address} (inside : s.layout.space.Contains a) :
    ¬ (localStack os.profile s.machine.sp).Contains a := by
  intro stack
  have apart := (List.pairwise_cons.mp loaded.geom.separate).1 _ (by
    show stackRegion os.profile s.machine.sp ∈ _
    simp)
  apply apart a inside
  exact ⟨stack.1, Nat.lt_of_lt_of_le stack.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem natSpaceOutside {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {a : Nat}
    (bounds : s.layout.space.base.toNat ≤ a ∧ a < s.layout.space.base.toNat + spaceSize) :
    ¬ (localStack os.profile s.machine.sp).Contains (BitVec.ofNat 64 a) := by
  apply spaceOutside loaded
  have extent := loaded.geom.extent.1
  have lim := spaceLimit loaded
  have val : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [val]; omega, by rw [val]; omega⟩

private theorem extract_read64 (m : Memory) (p : Word) (k : Nat) (lt : k < 8) :
    (m.read64 p).extractLsb' (8*k) 8 = m.read8 (p + BitVec.ofNat 64 k) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst k <;>
    simp only [Memory.read64, BitVec.add_zero]
  all_goals
    generalize m.read8 p = b0
    generalize m.read8 (p + 1#64) = b1
    generalize m.read8 (p + 2#64) = b2
    generalize m.read8 (p + 3#64) = b3
    generalize m.read8 (p + 4#64) = b4
    generalize m.read8 (p + 5#64) = b5
    generalize m.read8 (p + 6#64) = b6
    generalize m.read8 (p + 7#64) = b7
    bv_decide

theorem readWordByte (m : Memory) (a k : Nat) (hk : k < 8) :
    memoryBytes m (a+k) = byteOf (m.read64 (BitVec.ofNat 64 a)).toNat k := by
  apply UInt8.eq_of_toBitVec_eq
  rw [memoryBytes, UInt8.toBitVec_ofBitVec, BitVec.ofNat_add, ← extract_read64 _ _ _ hk]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', byteOf, UInt8.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show 256^k = 2^(8*k) from by rw [show 256 = 2^8 by decide, Nat.pow_mul]]

theorem machineEncoding (s : Guest) : Encodes (entryBytes s) s.layout.space.base.toNat (machineRanges s) := by
  apply Eq.symm
  apply encodingExt
  · intro a inCount
    have offset : a = s.layout.space.base.toNat + 72 + (a - (s.layout.space.base.toNat + 72)) := by
      simp [countAt] at inCount
      omega
    have h : a - (s.layout.space.base.toNat + 72) < 8 := by
      simp [countAt] at inCount
      omega
    have word := readWordByte s.machine.mem (s.layout.space.base.toNat + 72)
      (a - (s.layout.space.base.toNat + 72)) h
    rw [← offset, BitVec.ofNat_add, BitVec.ofNat_toNat] at word
    rw [rangeLength]
    exact word
  · intro i k hi hk
    have decoded : (machineRanges s)[i] = decodeRange (entryBytes s) s.layout.space.base.toNat i := by
      simp [machineRanges, decode]
    rw [decoded]
    unfold rangeByte decodeRange
    dsimp only
    rw [show entryBytes s = memoryBytes s.machine.mem from rfl]
    by_cases half : k < 8
    · rw [if_pos half]
      rw [← read64Bytes]
      exact readWordByte _ _ _ half
    · rw [if_neg half, ← read64Bytes]
      rw [show slotAddress s.layout.space.base.toNat i + k =
        (slotAddress s.layout.space.base.toNat i + 8) + (k-8) by omega]
      exact readWordByte _ _ _ (by omega)
  · simp

theorem memoryBytesWrite (m : Memory) (p : Address) (v : Word) (a : Nat)
    (fits : p.toNat + 8 ≤ 2^64) (limit : a < 2^64) :
    memoryBytes (m.write64 p v) a =
      wordStore (memoryBytes m) p.toNat v.toNat a := by
  apply UInt8.eq_of_toBitVec_eq
  rw [memoryBytes, UInt8.toBitVec_ofBitVec, writeWordByte _ _ _ _ fits,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
  unfold wordStore
  split <;> simp [*, memoryBytes]

theorem planLast (packet : Word) (i : Nat) (pairs : List (Word × Word))
    (last : (walkPlan packet i pairs).2 = .last) :
    (walkPlan packet i pairs).1 = i + pairs.length := by
  induction pairs generalizing i with
  | nil => simp [walkPlan]
  | cons p rest ih =>
    rcases p with ⟨lo, hi⟩
    simp only [walkPlan] at last ⊢
    split at last
    · rename_i adv
      rw [if_pos adv, ih _ last]
      simp only [List.length_cons]
      omega
    · unfold walkAction at last
      split at last <;> split at last <;> try contradiction
      split at last <;> contradiction

theorem originalCountAt {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) :
    (frameSavedMemory s.machine).read64 (s.layout.space.base + 72) = machineCount s :=
  frameSavedReadOutside _ _ (fun i hi j hj =>
    spaceApartFrame loaded _ (helperWriteFits loaded.geom (Or.inl rfl)) i hi j (by omega))

theorem rangeAddrValue {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (i k : Nat) (idx : i < 12) (off : k ≤ 8) :
    (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i + BitVec.ofNat 64 k).toNat =
      slotAddress s.layout.space.base.toNat i + k := by
  rw [rangeAddrNat, ← BitVec.ofNat_add]
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have limit := spaceLimit loaded
  simp [slotAddress, rangesOffset, spaceSize] at *
  omega

theorem activeRangeWords {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {i : Nat} (inside : i < (machineRanges s).length) :
    (s.machine.mem.read64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i)).toNat =
        (machineRanges s)[i].lo ∧
      (s.machine.mem.read64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i + 8#64)).toNat =
        (machineRanges s)[i].hi := by
  have canon := loaded.valid.2
  have res := rangeWordsAt s i inside
  have lo := congrArg (fun p : Word × Word => p.1.toNat) res
  have hi := congrArg (fun p : Word × Word => p.2.toNat) res
  have decoded : (machineRanges s)[i] = decodeRange (entryBytes s) s.layout.space.base.toNat i := by
    simp [machineRanges, decode]
  have lt (a : Nat) : readWord (entryBytes s) a < 2^64 := by
    rw [show entryBytes s = memoryBytes s.machine.mem from rfl, ← read64Bytes]
    exact BitVec.isLt _
  simp only [rangeWords, BitVec.toNat_ofNat] at lo hi
  exact ⟨(Nat.mod_eq_of_lt (by rw [decoded]; exact lt _)).symm.trans lo |>.symm,
    (Nat.mod_eq_of_lt (by rw [decoded]; exact lt _)).symm.trans hi |>.symm⟩

end Quic.RecvPN.ARM64
