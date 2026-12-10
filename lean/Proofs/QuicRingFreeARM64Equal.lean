import Proofs.QuicRingFreeARM64

namespace Quic.RingFree.ARM64

open Arm64

private theorem read8_write8_ne (m : Memory) (pointer address : BitVec 64) (value : BitVec 8)
    (outside : address ≠ pointer) : (m.write8 pointer value).read8 address = m.read8 address := by
  simp [Memory.read8, Memory.write8, outside]

/-- Writing a 64-bit output does not alter any byte outside its eight-byte span. -/
theorem write64_frame (m : Memory) (pointer address value : BitVec 64)
    (outside : ∀ i, i < 8 → address ≠ pointer + BitVec.ofNat 64 i) :
    (m.write64 pointer value).read8 address = m.read8 address := by
  simp only [Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ _ _ (by simpa using outside 7 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 6 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 5 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 4 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 3 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 2 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 1 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 0 (by decide))]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem read64_write64 (m : Memory) (p v : BitVec 64) : (m.write64 p v).read64 p = v := by
  simp only [Memory.read64, Memory.write64, Memory.read8, Memory.write8]
  simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getElem_append, BitVec.getElem_extractLsb']
  all_goals repeat (rw [BitVec.getElem_append]; simp)
  all_goals simp [BitVec.getElem_extractLsb']


set_option maxHeartbeats 3000000 in
theorem decoded_register_frame (base : BitVec 64) (s : State) (e : EqualEntry base s)
    (i : BitVec 5) (i0 : i ≠ 0) (i2 : i ≠ 2) (i3 : i ≠ 3) :
    (executeDecoded base s).regs.read i = s.regs.read i := by
  have same : executeDecoded base s = executePrefix base s 7 := rfl
  rw [same, prefix_seven, prefix_six, prefix_five base s e.readCount e.readCapacity e.writable]
  change i ≠ 0#5 at i0
  change i ≠ 2#5 at i2
  change i ≠ 3#5 at i3
  simp [afterSelect, afterCompare, afterLoads, State.setPC, State.advancePC, State.setMem,
    State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, i0, i2, i3]

set_option maxHeartbeats 3000000 in
theorem decoded_ambient (base : BitVec 64) (s : State) (e : EqualEntry base s) :
    ambient (executeDecoded base s) = ambient s := by
  have same : executeDecoded base s = executePrefix base s 7 := rfl
  rw [same, prefix_seven, prefix_six, prefix_five base s e.readCount e.readCapacity e.writable]
  simp [ambient, afterSelect, afterCompare, afterLoads, State.setPC, State.advancePC,
    State.setMem, State.setPState, State.writeReg64]

theorem modeledTrace_fixed (base : BitVec 64) (s : State) (e : EqualEntry base s) :
    modeledTrace base s = expectedTrace base (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 1)) := by
  have ready := ready_from_entry base s e
  have pc0 : (executePrefix base s 0).pc = base := by simpa using (ready ⟨0, by decide⟩).2.2
  have pc1 : (executePrefix base s 1).pc = base + 4 := by simpa using (ready ⟨1, by decide⟩).2.2
  have pc2 : (executePrefix base s 2).pc = base + 8 := by simpa using (ready ⟨2, by decide⟩).2.2
  have pc3 : (executePrefix base s 3).pc = base + 12 := by simpa using (ready ⟨3, by decide⟩).2.2
  have pc4 : (executePrefix base s 4).pc = base + 16 := by simpa using (ready ⟨4, by decide⟩).2.2
  have pc5 : (executePrefix base s 5).pc = base + 20 := by simpa using (ready ⟨5, by decide⟩).2.2
  have pc6 : (executePrefix base s 6).pc = base + 24 := by simpa using (ready ⟨6, by decide⟩).2.2
  have a1 : (executePrefix base s 1).readReg64 (.gpr 0) = s.readReg64 (.gpr 0) := by
    rw [prefix_one base s e.readCount]
    simp [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have out4 : (executePrefix base s 4).readReg64 (.gpr 1) = s.readReg64 (.gpr 1) := by
    rw [prefix_four base s e.readCount e.readCapacity]
    exact (selected_frame s).2.1
  have a0 : (executePrefix base s 0).readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := rfl
  change (executePrefix base s 1).readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) at a1
  change (executePrefix base s 4).readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) at out4
  change [observe (executePrefix base s 0) instructions[0]!,
    observe (executePrefix base s 1) instructions[1]!,
    observe (executePrefix base s 2) instructions[2]!,
    observe (executePrefix base s 3) instructions[3]!,
    observe (executePrefix base s 4) instructions[4]!,
    observe (executePrefix base s 5) instructions[5]!,
    observe (executePrefix base s 6) instructions[6]!] = _
  simp [expectedTrace, observe, instructions, pc0, pc1, pc2, pc3, pc4, pc5, pc6, a0, a1, out4]

theorem statusGuarantee : StatusGuarantee := by
  intro base s e
  have h := fetched_effect base s e
  exact ⟨h.2.2.1, h.2.2.2.2.2⟩

theorem referenceGuarantee : ReferenceGuarantee := by
  intro base s e
  rw [(fetched_effect base s e).2.1, read64_write64]

theorem priorIndependent : PriorIndependent := by
  intro b c s t hs ht same
  rw [referenceGuarantee b s hs, referenceGuarantee c t ht, same]

theorem exactEffect : ExactEffect := by
  intro base s e
  exact ⟨(fetched_effect base s e).2.1, decoded_ambient base s e⟩

theorem accessAndFrame : AccessAndFrame := by
  intro base s e
  refine ⟨modeledTrace_fixed base s e, ?_⟩
  intro address outside
  rw [(fetched_effect base s e).2.1]
  exact write64_frame s.mem (s.readReg64 (.gpr 1)) address _ outside

theorem callGuarantee : CallGuarantee := by
  intro base s e
  have h := fetched_effect base s e
  refine ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ?_, decoded_ambient base s e⟩
  intro i i0 i2 i3
  exact decoded_register_frame base s e i i0 i2 i3

theorem sevenFetchedSteps : SevenFetchedSteps := by
  intro base s e
  exact (fetched_effect base s e).1

theorem publicTrace : PublicTrace := by
  intro base s t hs ht hp ho
  constructor
  · rw [modeledTrace_fixed base s hs, modeledTrace_fixed base t ht, hp, ho]
  · simp [modeledTrace]

theorem traceCoverage : TraceCoverage := by
  intro base s e
  exact ⟨modeledTrace_fixed base s e, by simp [modeledTrace]⟩

theorem equal_candidate : EqualExpected := by
  exact ⟨statusGuarantee, statusGuarantee, referenceGuarantee, priorIndependent,
    exactEffect, exactEffect, accessAndFrame, exactEffect, exactEffect, exactEffect,
    exactEffect, exactEffect, exactEffect, exactEffect, callGuarantee,
    accessAndFrame, exactEffect, sevenFetchedSteps, sevenFetchedSteps, publicTrace,
    publicTrace, publicTrace, traceCoverage, referenceGuarantee, traceCoverage,
    exactEffect, exactEffect, exactEffect, exactEffect⟩

end Quic.RingFree.ARM64
