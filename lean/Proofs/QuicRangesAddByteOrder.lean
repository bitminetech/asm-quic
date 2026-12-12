import Reference.QuicRangesAdd

namespace Quic.RangesAdd

private theorem appendNat {n k : Nat} (high : BitVec n) (low : BitVec k) :
    (high ++ low).toNat = high.toNat * 2^k + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]

set_option maxHeartbeats 2000000 in
theorem littleEndian64 (get : Fin 8 → BitVec 8) :
    BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i => UInt8.ofBitVec (get i))) =
      get 7 ++ get 6 ++ get 5 ++ get 4 ++ get 3 ++ get 2 ++ get 1 ++ get 0 := by
  unfold EthLib.Base.ByteOrder.ofLE
  rw [← Array.foldr_toList]
  change BitVec.ofNat 64 ((Vector.ofFn (fun i => UInt8.ofBitVec (get i))).toList.foldr
    (fun b acc => b.toNat + 256 * acc) 0) = _
  simp only [Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Nat.mul_zero, Nat.add_zero, UInt8.toNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have same : (get 0).toNat + 256 *
    ((get 1).toNat + 256 *
    ((get 2).toNat + 256 *
    ((get 3).toNat + 256 *
    ((get 4).toNat + 256 *
    ((get 5).toNat + 256 *
    ((get 6).toNat + 256 * (get 7).toNat)))))) =
    (get 7 ++ get 6 ++ get 5 ++ get 4 ++ get 3 ++ get 2 ++ get 1 ++ get 0).toNat := by
    simp only [appendNat]
    omega
  exact (congrArg (· % (2 ^ 64)) same).trans (Nat.mod_eq_of_lt (BitVec.isLt _))

theorem littleEndian_byte (v : BitVec 64) (i : Nat) (bound : i < 8) :
    (EthLib.Base.ByteOrder.toLE 8 v.toNat).getD i 0 =
      UInt8.ofBitVec (v.extractLsb' (8 * i) 8) := by
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, bound]
  rfl

/-- Reading the eight bytes written by the reference recovers the original word. -/
theorem readWord_written (mem : ByteMemory) (atByte : Nat) (word : BitVec 64)
    (bytes : ∀ i < 8, mem (atByte + i) =
      (EthLib.Base.ByteOrder.toLE 8 word.toNat).getD i 0) :
    readWord mem atByte = word := by
  unfold readWord
  have words : (Vector.ofFn fun i : Fin 8 => mem (atByte + i.val)) =
      Vector.ofFn (fun i : Fin 8 => UInt8.ofBitVec (word.extractLsb' (8 * i.val) 8)) := by
    ext i hi
    simpa using (bytes i hi).trans (littleEndian_byte word i hi)
  rw [words, littleEndian64]
  change word.extractLsb' 56 8 ++ word.extractLsb' 48 8 ++ word.extractLsb' 40 8 ++
    word.extractLsb' 32 8 ++ word.extractLsb' 24 8 ++ word.extractLsb' 16 8 ++
    word.extractLsb' 8 8 ++ word.extractLsb' 0 8 = word
  bv_decide

end Quic.RangesAdd
