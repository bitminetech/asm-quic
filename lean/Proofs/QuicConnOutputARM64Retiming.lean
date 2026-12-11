import Expected.QuicConnOutputARM64Retiming

namespace Quic.ConnOutput.ARM64

open Arm64

private theorem fetch (base : Word) (words : List (BitVec 32)) (s : State) (word : BitVec 32) (i : Instr)
    (aligned : s.pc.toNat % 4 = 0) (exec : s.mem.canExec s.pc 4 = true)
    (read : s.mem.read32 s.pc = word) (decodeWord : decode word = some i) :
    (Program.ofWords base words).fetchMem s.mem s.pc = some i := by
  simp [Program.fetchMem, Program.ofWords, Program.externAt?, Program.hookAtOff?,
    aligned, exec, read, decodeWord]

/-- Linux, Windows, and macOS link this call with the same three words. -/
theorem retiming_call :
    RetimingExpected 0xaa1303e0 0x91034361 0x97ffef91 (-16828) := by
  intro base s running initial loaded p
  let i0 : Instr := .logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0
  let i1 : Instr := .addSubImm .W64 .ADD .x1 (.gpr 27) 208 false
  let i2 : Instr := .bl (-16828)
  let a := (s.writeReg64 .x0 (reg s 19)).setPC (base + 4)
  let b := (a.writeReg64 .x1 (reg s 27 + 208)).setPC (base + 8)
  let t := (b.writeReg64 .lr (base + 12)).setPC (base + 8 + (-16828))
  have ha : p.evalInst i0 s = a := by
    change (s.writeReg64 .x0 (0 ||| shift64 (reg s 19) .LSL 0)).advancePC = _
    simp [shift64, a, State.advancePC, State.setPC, State.writeReg64, initial]
  have hb : p.evalInst i1 a = b := by
    change (a.writeReg64 .x1 (AddWithCarry64 (reg a 27) 208 false).1).advancePC = _
    have sum : (AddWithCarry64 (reg a 27) 208 false).1 = reg a 27 + 208 := by
      change (0#65 + (208#65 + (reg a 27).setWidth 65)).setWidth 64 = _
      bv_omega
    rw [sum]
    simp [a, b, State.advancePC, State.setPC, State.writeReg64, reg,
      State.readReg64, RegFile.read, RegFile.write]
    bv_omega
  have ht : p.evalInst i2 b = t := by
    change (b.writeReg64 .lr (b.pc + 4)).setPC (b.pc + (-16828)) = _
    have link : base + 8 + 4 = base + 12 := by bv_omega
    change (b.writeReg64 .lr (base + 8 + 4)).setPC (base + 8 + (-16828)) = t
    rw [link]
  have f0 := loaded ⟨0, by decide⟩
  have f1 := loaded ⟨1, by decide⟩
  have f2 := loaded ⟨2, by decide⟩
  refine ⟨i0, i1, i2, a, b, t, ?_, ha.symm, running, rfl, ?_, hb.symm, running,
    rfl, ?_, ht.symm, running, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · have h : base = s.pc := initial.symm
    simp [h] at f0
    exact fetch _ _ _ _ _ f0.1 f0.2.1 f0.2.2 (by decide +kernel)
  · exact fetch _ _ _ _ _ f1.1 f1.2.1 f1.2.2 (by decide +kernel)
  · exact fetch _ _ _ _ _ f2.1 f2.2.1 f2.2.2 (by decide +kernel)
  all_goals
    simp [t, b, a, reg, State.setPC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write]

#print axioms retiming_call

end Quic.ConnOutput.ARM64
