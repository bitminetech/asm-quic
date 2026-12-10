import Expected.QuicHpMaskARM64Call

namespace Quic.HpMask.ARM64
open Arm64

theorem commit_mask : CommitMaskExpected := by
  intro s ready
  by_cases ok : s.readReg64 .x0 = 0#64
  · obtain ⟨aligned, readLo, readHi, writeLo, writeHi⟩ := ready ok
    change s.regs.regs 0#5 = 0#64 at ok
    change s.mem.canWrite (s.regs.regs 20#5) 8 = true at writeLo
    change s.mem.canWrite (s.regs.regs 20#5 + 8#64) 8 = true at writeHi
    change s.mem.canRead (s.sp + 64#64) 8 = true at readLo
    change s.mem.canRead (s.sp + 72#64) 8 = true at readHi
    simp only [State.spAligned] at aligned
    simp [commitMask, checkedStatus, copyBlock, execInstWithSvc, copyMemory,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem,
      State.advancePC, evalAddrMode, checkAddrSPAligned, MemWidth.bytes,
      RegFile.read, RegFile.write, checkRegSPAligned, AddrMode.baseReg, State.spAligned, aligned,
      ok, readLo, readHi, writeLo, writeHi, BitVec.add_assoc]
  · simp [commitMask, checkedStatus, execInstWithSvc, State.readReg, State.setPC, ok]
    rfl

theorem maskTailDecoded : MaskTailDecodeExpected := by
  intro profile h
  rcases h with rfl | rfl | rfl <;> decide

private theorem fetchByWord (profile : Profile) (base : Address) (m : Memory) (pc : Address)
    (a : pc.toNat % 4 = 0) (x : m.canExec pc 4 = true) :
    (program profile base).fetchMem m pc = Arm64.decode (m.read32 pc) := by
  simp [program, Program.fetchMem, Program.ofWords, Program.externAt?, Program.hookAtOff?, a, x]

theorem maskTailReplay : MaskTailReplayExpected := by
  intro profile base s running loaded ready
  obtain ⟨a0, a1, a2, x0, x1, x2, w0, w1, w2⟩ := loaded
  have first : Step (program profile base) s (checkedStatus s) := by
    apply Step.exec (inst := .cbz .W64 true .x0 12) running
    rw [fetchByWord _ _ _ _ a0 x0, w0]
    rfl
  apply Steps.step first
  by_cases ok : s.readReg64 .x0 = 0#64
  · have branch : checkedStatus s = s.advancePC := by
      simp [checkedStatus, execInstWithSvc, State.readReg, ok]
    simp only [commitMask, if_pos ok, branch]
    let ldp := Instr.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 64)
    let t := (program profile base).evalInst ldp s.advancePC
    have load : Step (program profile base) s.advancePC t := by
      apply Step.exec (s := s.advancePC) (inst := ldp) running
      change (program profile base).fetchMem s.mem (s.pc + 4#64) = some ldp
      rw [fetchByWord _ _ _ _ a1 x1, w1]
      rfl
    apply Steps.step load
    obtain ⟨aligned, readLo, readHi, _, _⟩ := ready ok
    change s.mem.canRead (s.sp + 64#64) 8 = true at readLo
    change s.mem.canRead (s.sp + 72#64) 8 = true at readHi
    have fields : t.pc = s.pc + 8#64 ∧ t.mem = s.mem ∧ t.status = s.status := by
      simp only [State.spAligned] at aligned
      simp [t, ldp, Program.evalInst, execInstWithSvc, State.writeReg,
        State.readReg64, State.writeReg64, State.advancePC, evalAddrMode, checkAddrSPAligned,
        MemWidth.bytes, checkRegSPAligned, AddrMode.baseReg, State.spAligned, aligned,
        readLo, readHi, BitVec.add_assoc]
    obtain ⟨pc, mem, status⟩ := fields
    have store : Step (program profile base) t (copyBlock s.advancePC) := by
      apply Step.exec (inst := .stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 20) 0)) (by rw [status]; exact running)
      rw [mem, pc, fetchByWord _ _ _ _ a2 x2, w2]
      rfl
    exact Steps.step store (Steps.refl _)
  · simp only [commitMask, if_neg ok]
    exact Steps.refl _

end Quic.HpMask.ARM64
