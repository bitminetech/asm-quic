import Proofs.QuicRingFreeRISCV64

noncomputable section
namespace Quic.RingFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem value_reference (c : Context) : value c.p = referenceWord c := by
  simp only [value, referenceWord, Quic.RingFree.available, c.count, c.capacity,
    UInt64.toNat]
  split <;> rfl

private theorem exactEffect : ExactEffect := by
  intro c
  change (patchWord (put (call4 c.p) .nextPC (c.p.pc + 18)) _ _).mem = _
  rw [value_reference c]
  rfl

private theorem referenceGuarantee : ReferenceGuarantee := by
  intro c i hi
  unfold outputByte
  rw [exactEffect c]
  exact patchWord_byte c.p.entry c.p.physical (referenceWord c) i hi

private theorem priorIndependent : PriorIndependent := by
  intro a b same i hi
  rw [referenceGuarantee a i hi, referenceGuarantee b i hi, same]

private theorem frameGuarantee : FrameGuarantee := by
  intro c index outside
  change (call7 c.p).mem[index]? = _
  rw [exactEffect c]
  exact patchWord_outside c.p.entry c.p.physical (referenceWord c) index outside

private theorem callGuarantee : CallGuarantee := by
  intro c
  refine ⟨?_, ?_, ?_⟩
  · simp [call7, call6, advance, put, Std.ExtDHashMap.get?_insert]
  · simp [call7, put]
  · intro reg pc next status tmp0 tmp1 tmp2
    simp [call7, call6, call5, call4, call3, call2, call1, advance, patchWord, patchRAM, put,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide, Std.ExtDHashMap.get?_insert,
      Ne.symm pc, Ne.symm next, Ne.symm status, Ne.symm tmp0, Ne.symm tmp1, Ne.symm tmp2]

private theorem execution : Execution := by
  intro c
  exact (retirement_prefixes c).2.2.2.2.2.2

private theorem observations : Observations := by
  intro c
  have ps := retirement_prefixes c
  have start : (retireSteps 0).run c.p.entry = .ok true c.p.entry := rfl
  constructor
  · change [observedPC 0 c.p.entry, observedPC 1 c.p.entry, observedPC 2 c.p.entry,
      observedPC 3 c.p.entry, observedPC 4 c.p.entry, observedPC 5 c.p.entry,
      observedPC 6 c.p.entry] = _
    simp only [observedPC, start, ps.1, ps.2.1, ps.2.2.1, ps.2.2.2.1, ps.2.2.2.2.1,
      ps.2.2.2.2.2.1]
    simp [offsets, c.pc, call1, call2, call3, call4, call5, call6, advance, put]
  · simp only [observedAddresses, observedReg, ps.1, ps.2.1, ps.2.2.2.1]
    simp [call1, call2, call3, call4, advance, put, Std.ExtDHashMap.get?_insert,
      c.outputReg, BitVec.add_assoc]

private theorem publicTrace : PublicTrace := by
  intro a b pc input output
  constructor
  · rw [(observations a).1, (observations b).1, pc]
  · rw [(observations a).2, (observations b).2, input, output]

private theorem coverage : Coverage := ⟨by decide, by decide, observations⟩

theorem equal : EqualExpected := by
  exact ⟨callGuarantee, callGuarantee, referenceGuarantee, priorIndependent,
    exactEffect, exactEffect, ⟨frameGuarantee, observations⟩, exactEffect, exactEffect,
    exactEffect, exactEffect, exactEffect, exactEffect, callGuarantee, callGuarantee,
    frameGuarantee, exactEffect, execution, execution, publicTrace, publicTrace, publicTrace,
    coverage, referenceGuarantee, coverage, exactEffect, exactEffect, exactEffect, exactEffect⟩

end Quic.RingFree.RISCV64
