import Expected.QuicEqualReference

namespace Quic.Equal

theorem reduction : ReductionExpected := by
  intro acc a b
  unfold reduce
  change (acc ||| (a ^^^ b).zeroExtend 64) = 0#64 ↔ acc = 0#64 ∧ a = b
  rw [BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨zero, bits⟩
    refine ⟨zero, BitVec.xor_eq_zero_iff.mp ?_⟩
    simpa using congrArg (BitVec.setWidth 8) bits
  · rintro ⟨zero, rfl⟩
    exact ⟨zero, by simp⟩

theorem spanRead (memory : ByteMemory) (base : Address) (count i : Nat)
    (inside : i < count) :
    (span memory base count)[i] = UInt8.ofBitVec (memory (address base i)) := by
  simp [span, EthLib.Base.packBytes, EthLib.Base.readBytes,
    ByteArray.instGetElemNatUInt8LtSize, ByteArray.get]

theorem spanEquality (memory : ByteMemory) (a b : Address) (count : Nat) :
    span memory a count = span memory b count ↔ matched memory a b count := by
  constructor
  · intro same i inside
    have bytes := congrArg (fun v : Vector UInt8 count => v[i]) same
    change (span memory a count)[i] = (span memory b count)[i] at bytes
    rw [spanRead, spanRead] at bytes
    exact congrArg UInt8.toBitVec bytes
  · intro same
    apply Vector.ext
    intro i inside
    rw [spanRead, spanRead, same i inside]

theorem referenceCorrect : ReferenceExpected := by
  intro memory a b count
  by_cases h : span memory a count = span memory b count
  · simp [reference, h, (spanEquality memory a b count).mp h]
  · have differs : ¬ matched memory a b count := fun eq => h ((spanEquality memory a b count).mpr eq)
    simp [reference, h, differs]

theorem addressNext (base : Address) (i : Nat) :
    address (address base 1) i = address base (1 + i) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem matchedNext (memory : ByteMemory) (a b : Address) (count : Nat) :
    matched memory a b (count + 1) ↔
      memory a = memory b ∧ matched memory (address a 1) (address b 1) count := by
  constructor
  · intro eq
    refine ⟨?_, ?_⟩
    · simpa [address] using eq 0 (by omega)
    · intro i bound
      simpa [addressNext] using eq (1 + i) (by omega)
  · rintro ⟨head, tail⟩ i inside
    cases i with
    | zero => simpa [address] using head
    | succ i => simpa [addressNext, Nat.add_comm] using tail i (by omega)

end Quic.Equal
