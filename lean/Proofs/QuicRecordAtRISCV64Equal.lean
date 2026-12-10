import Proofs.QuicRecordAtRISCV64
import Proofs.QuicRecordAtReference

noncomputable section
namespace Quic.RecordAt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM


private theorem value_reference (c : Context) : value c.p = referenceWord c := by
  unfold referenceWord
  rw [← c.ringBase, ← c.head, ← c.capacity, ← c.index]
  exact offset_maskWrap _ _ _ _ c.fields

private theorem exactEffect : ExactEffect := by
  intro c
  change (patchWord (put (call12 c.p) .nextPC (c.p.pc + 38)) _ _).mem = _
  rw [value_reference c]
  rfl

private theorem outputValue (c : Context) (i : Nat) (hi : i < 8) :
    outputByte c i = some ((referenceWord c >>> (8 * i)).setWidth 8) := by
  unfold outputByte
  rw [exactEffect c]
  exact patchWord_byte c.p.entry c.p.physical (referenceWord c) i hi

private theorem referenceGuarantee : ReferenceGuarantee := by
  intro c i hi
  rw [outputValue c i hi]
  apply congrArg some
  simp only [offsetBytes, EthLib.Base.ByteOrder.toLE, Vector.getElem_ofFn]
  change ((referenceWord c >>> (8 * i)).setWidth 8) =
    BitVec.ofNat 8 ((referenceWord c).toNat >>> (8 * i))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]

private theorem priorIndependent : PriorIndependent := by
  intro a b same i hi
  rw [outputValue a i hi, outputValue b i hi, same]

private theorem frameGuarantee : FrameGuarantee := by
  intro c index outside
  change (call15 c.p).mem[index]? = _
  rw [exactEffect c]
  exact patchWord_outside c.p.entry c.p.physical (referenceWord c) index outside


private theorem callGuarantee : CallGuarantee := by
  intro c
  refine ⟨?_, ?_, ?_⟩
  · simp [call15, call14, advance, put, Std.ExtDHashMap.get?_insert]
  · simp [call15, put]
  · intro reg pc next status tmp0 tmp1 tmp2 tmp3
    simp [call15, call14, call13, call12, call11, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, patchWord, patchRAM, put,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide, Std.ExtDHashMap.get?_insert,
      Ne.symm pc, Ne.symm next, Ne.symm status, Ne.symm tmp0, Ne.symm tmp1, Ne.symm tmp2, Ne.symm tmp3]

private theorem execution : Execution := by
  intro c
  exact (retirement_prefixes c).2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem observations : Observations := by
  intro c
  have ps := retirement_prefixes c
  have start : (retireSteps 0).run c.p.entry = .ok true c.p.entry := rfl
  constructor
  · change [observedPC 0 c.p.entry, observedPC 1 c.p.entry, observedPC 2 c.p.entry, observedPC 3 c.p.entry, observedPC 4 c.p.entry, observedPC 5 c.p.entry, observedPC 6 c.p.entry, observedPC 7 c.p.entry, observedPC 8 c.p.entry, observedPC 9 c.p.entry, observedPC 10 c.p.entry, observedPC 11 c.p.entry, observedPC 12 c.p.entry, observedPC 13 c.p.entry, observedPC 14 c.p.entry] = _
    simp only [observedPC, start, ps.1, ps.2.1, ps.2.2.1, ps.2.2.2.1, ps.2.2.2.2.1, ps.2.2.2.2.2.1, ps.2.2.2.2.2.2.1, ps.2.2.2.2.2.2.2.1, ps.2.2.2.2.2.2.2.2.1, ps.2.2.2.2.2.2.2.2.2.1, ps.2.2.2.2.2.2.2.2.2.2.1, ps.2.2.2.2.2.2.2.2.2.2.2.1, ps.2.2.2.2.2.2.2.2.2.2.2.2.1, ps.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [offsets, c.pc, call14, call13, call12, call11, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put]
  · simp only [observedAddresses, observedReg, ps.1, ps.2.1, ps.2.2.2.1, ps.2.2.2.2.2.2.2.2.2.1, ps.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [call12, call11, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert,
      c.indexReg, c.outputReg, BitVec.add_assoc]

private theorem publicTrace : PublicTrace := by
  intro a b pc input index output
  constructor
  · rw [(observations a).1, (observations b).1, pc]
  · rw [(observations a).2, (observations b).2, input, index, output]

private theorem coverage : Coverage := ⟨by decide, by decide, observations⟩

theorem equal : EqualExpected := by
  exact ⟨callGuarantee, callGuarantee, referenceGuarantee, priorIndependent,
    exactEffect, exactEffect, ⟨frameGuarantee, observations⟩, exactEffect, exactEffect,
    exactEffect, exactEffect, exactEffect, exactEffect, callGuarantee, callGuarantee,
    frameGuarantee, exactEffect, execution, execution, publicTrace, publicTrace, publicTrace,
    coverage, referenceGuarantee, coverage, exactEffect, exactEffect, exactEffect, exactEffect⟩

end Quic.RecordAt.RISCV64
