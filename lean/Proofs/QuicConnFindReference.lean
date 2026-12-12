import Expected.QuicConnFindContract

namespace Quic.ConnFind.Registered

open Quic.Baseline Quic.Put24.Contract

set_option maxRecDepth 1048576
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem index_eq (word : Word) : ConnFind.index (cidBytes word) = (word.setWidth 16).toNat := by
  change ((word >>> 0).setWidth 8).toNat +
    256 * (((word >>> 8).setWidth 8).toNat + 256 * 0) = _
  simp
  omega

theorem cidBytes_injective : Function.Injective cidBytes := by
  intro x y eq
  have byte (i : Fin 8) : ((x >>> (8 * i.val)).setWidth 8) =
      ((y >>> (8 * i.val)).setWidth 8) := by
    have h := congrArg (fun b : ConnectionId => (b[i.val]'i.isLt).toBitVec) eq
    simpa [cidBytes] using h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let byteIndex : Fin 8 := ⟨i / 8, by omega⟩
  have bitIndex : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have atBit := congrArg (fun w : BitVec 8 => w.getLsbD (i % 8)) (byte byteIndex)
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, bitIndex, decide_true,
    Bool.true_and] at atBit
  have position : 8 * byteIndex.val + i % 8 = i := by dsimp [byteIndex]; omega
  simpa only [position] using atBit

theorem answer_eq (input : Inputs) :
    input.answer = if input.length = 8 ∧ input.index < input.count.toNat ∧
        input.slot.used ≠ 0 ∧ input.slot.id = cidBytes input.cid ∧ input.slot.state ≠ doneState
      then input.offset else 0 := by
  change BitVec.ofNat 64 ((if input.length != 8#64 then none else
    if input.index ≥ input.count.toNat then none else
    if input.slot.used = 0#32 ∨ input.slot.id ≠ cidBytes input.cid ∨ input.slot.state = doneState
    then none else some (ConnAt.slotOffset input.table.toNat input.index)).getD 0) = _
  by_cases hn : input.length = 8#64
  · by_cases hi : input.index < input.count.toNat
    · have hi' : ¬ input.index ≥ input.count.toNat := by omega
      by_cases hu : input.slot.used = 0#32 <;> by_cases he : input.slot.id = cidBytes input.cid <;>
        by_cases hd : input.slot.state = doneState <;>
        simp [Inputs.offset, hn, hi, hi', hu, he, hd]
    · have hi' : input.index ≥ input.count.toNat := by omega
      simp [hn, hi, hi']
  · simp [hn]

theorem offset_eq (input : Inputs) :
    input.offset = (input.cid.setWidth 16).zeroExtend 64 * 2520 + input.table := by
  rw [Inputs.offset, Inputs.index, index_eq]
  have h : BitVec.ofNat 64 (input.cid.setWidth 16).toNat = (input.cid.setWidth 16).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  simp only [ConnAt.slotOffset, ConnAt.stride, BitVec.ofNat_add, BitVec.ofNat_mul, h]
  rw [BitVec.ofNat_toNat, BitVec.add_comm]
  rfl

end Quic.ConnFind.Registered
