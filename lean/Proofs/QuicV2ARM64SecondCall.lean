import Requirements.QuicV2ARM64SecondCall

namespace Quic.V2.ARM64
open Arm64

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem fetchedAt {base : Word} {s q t : State} {event : Quic.Vget.TraceEvent}
    {tail : List Quic.Vget.TraceEvent} (entry : SecondCallEntry base s)
    (i : Fin words.length) {instruction : Instr} (decoded : decode words[i.val] = some instruction)
    (image : q.mem = s.mem) (run : q.status = .Running)
    (pc : q.pc = base + BitVec.ofNat 64 (4 * i.val))
    (seen : Quic.Vget.ARM64.observeStep q instruction = event)
    (rest : Quic.Vget.ARM64.Fetched (program base)
      ((program base).evalInst instruction q) tail t) :
    Quic.Vget.ARM64.Fetched (program base) q (event :: tail) t := by
  rw [← seen]
  apply Quic.Vget.ARM64.Fetched.next run ?_ rest
  obtain ⟨alignment, permission, stored⟩ := entry.image i
  rw [image, pc]
  simp only [program, Program.fetchMem, alignment, permission, stored, decoded, Bool.not_true]
  rfl

private theorem addCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem second_call_fetched : SecondCallExpected := by
  intro base s e
  let src := stagedPointer s
  let s1 := (s.writeReg64 (.gpr 0) src).advancePC
  let s2 := (s1.writeReg64 (.gpr 1) (src + 8)).advancePC
  let s3 := (s2.writeReg64 (.gpr 2) (src + 16)).advancePC
  let done := (s3.writeReg64 .lr (base + 144)).setPC (base - 57008)
  have move : (program base).evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 4) .LSL 0) s = s1 := by
    simp [program, s1, src, stagedPointer, Program.evalInst, execInstWithSvc, shiftVal, shift64,
      evalLogical, State.readReg64, State.readReg, State.writeReg, State.writeReg64]
  have count : (program base).evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 4) 8 false) s1 = s2 := by
    simp [program, s1, s2, src, stagedPointer, Program.evalInst, execInstWithSvc, execAddSubImm,
      evalAddSub, addCarry, State.readReg64, State.readReg, State.writeReg, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write]
  have output : (program base).evalInst (.addSubImm .W64 .ADD (.gpr 2) (.gpr 4) 16 false) s2 = s3 := by
    simp [program, s1, s2, s3, src, stagedPointer, Program.evalInst, execInstWithSvc, execAddSubImm,
      evalAddSub, addCarry, State.readReg64, State.readReg, State.writeReg, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write]
  have call : (program base).evalInst (.bl (-57148)) s3 = done := by
    simp [program, s1, s2, s3, done, Program.evalInst, execInstWithSvc,
      State.writeReg64, State.advancePC, State.setPC, e.pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  refine ⟨done, rfl, ?_, ?_⟩
  · unfold secondCallTrace
    refine fetchedAt e ⟨32, by decide⟩ (instruction := .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 4) .LSL 0)
      (by decide +kernel) rfl e.running e.pc ?_ ?_
    · simp [Quic.Vget.ARM64.observeStep, e.pc]
    rw [move]
    refine fetchedAt e ⟨33, by decide⟩ (instruction := .addSubImm .W64 .ADD (.gpr 1) (.gpr 4) 8 false)
      (by decide +kernel) rfl e.running ?_ ?_ ?_
    · simp [s1, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    · simp [Quic.Vget.ARM64.observeStep, s1, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    rw [count]
    refine fetchedAt e ⟨34, by decide⟩ (instruction := .addSubImm .W64 .ADD (.gpr 2) (.gpr 4) 16 false)
      (by decide +kernel) rfl e.running ?_ ?_ ?_
    · simp [s1, s2, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    · simp [Quic.Vget.ARM64.observeStep, s1, s2, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    rw [output]
    refine fetchedAt e ⟨35, by decide⟩ (instruction := .bl (-57148))
      (by decide +kernel) rfl e.running ?_ ?_ ?_
    · simp [s1, s2, s3, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    · simp [Quic.Vget.ARM64.observeStep, s1, s2, s3, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    rw [call]
    exact .done done
  · refine ⟨rfl, e.running, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro r h0 h1 h2 h30
    change r ≠ 0#5 at h0
    change r ≠ 1#5 at h1
    change r ≠ 2#5 at h2
    change r ≠ 30#5 at h30
    simp [done, s1, s2, s3, State.setPC, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write, h0, h1, h2, h30]

#print axioms second_call_fetched

end Quic.V2.ARM64
