import Expected.QuicHpMaskX86_64Call

namespace Quic.HpMask.X86_64
open X86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem setup_registers : SetupRegistersExpected := by
  intro s live
  rw [← show {s with ms := none} = s by rw [← live]]
  dsimp [setup, sites, step, Cpu.stopped, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Cpu.readMem, Cpu.writeMem, Cpu.push, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Flags.subResult, Value.trunc]
  have unmask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have word16 : 16#64 &&& Size.d.mask &&& Size.d.mask = 16#64 := rfl
  simp [word16, setupMem, spillMem, BitVec.sub_sub, BitVec.add_assoc, show Size.q.mask = BitVec.allOnes 64 from rfl, unmask]

set_option maxRecDepth 100000 in
theorem call_step : CallStepExpected := by
  intro profile s live target
  change (if s.stopped then s else if canonical (s.rip + 5#64 + callDisplacement profile) then _ else _) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, target, if_pos]

set_option maxRecDepth 100000 in
theorem status_branch : StatusBranchExpected := by
  intro s live branchTarget
  have unmask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  rw [← show {s with ms := none} = s by rw [← live]] at *
  change canonical (s.rip + 23#64) = true at branchTarget
  by_cases h : s.regs.rax = 0#64
  all_goals
    dsimp [checkedStatus, step, Cpu.stopped, Op.lockIllegal, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setRip, Cpu.setFlags, Value.trunc,
      Cc.eval, Flags.logic, Flags.fromResult, Cpu.undefBit, Value.trunc]
    simp [h, Value.isZero, Value.trunc, Cpu.setRipChecked, BitVec.add_assoc, unmask,
      show Size.q.mask = BitVec.allOnes 64 from rfl, branchTarget]

set_option maxRecDepth 100000 in
theorem copy_block : CopyBlockExpected := by
  intro s live
  rw [← show {s with ms := none} = s by rw [← live]]
  dsimp [copyBlock, sites, step, Cpu.stopped, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Value.writeView, Value.trunc]
  have unmask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [BitVec.add_assoc, show Size.q.mask = BitVec.allOnes 64 from rfl, unmask]

theorem commit_mask : CommitMaskExpected := by
  intro s live branchTarget
  obtain ⟨pc, mem, regs, active⟩ := status_branch s live branchTarget
  by_cases ok : s.regs.rax = 0#64
  · obtain ⟨nextPC, nextActive, status, sp, written⟩ := copy_block (checkedStatus s) active
    rw [if_pos ok] at pc
    simp only [commitMask, if_pos ok]
    rw [nextPC, pc, sp, status, nextActive, written, mem, regs, BitVec.add_assoc]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_neg ok] at pc
    simp only [commitMask, if_neg ok]
    exact ⟨pc, congrArg Regs.rsp regs, congrArg Regs.rax regs, active, mem⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem restore_effect : RestoreExpected := by
  intro s live target
  rw [← show {s with ms := none} = s by rw [← live]]
  dsimp [restore, sites, step, Cpu.stopped, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Cpu.popValue, Flags.addResult, Value.writeView,
    Value.trunc]
  have unmask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [BitVec.add_assoc, show Size.q.mask = BitVec.allOnes 64 from rfl, unmask, target]

end Quic.HpMask.X86_64
