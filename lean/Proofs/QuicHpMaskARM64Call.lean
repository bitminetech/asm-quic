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

end Quic.HpMask.ARM64
