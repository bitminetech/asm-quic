import Expected.QuicHpMaskARM64Return
import Proofs.QuicHpMaskARM64Arithmetic

namespace Quic.HpMask.ARM64
open Arm64

private theorem add_with_carry_clear (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem restore_decode (profile : Profile) :
    ((words profile).drop 31).map Arm64.decode = restoreInstructions.map some := by
  cases profile <;> decide

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem restore_effect : RestoreExpected := by
  intro s ready
  obtain ⟨aligned, extent, read⟩ := ready
  simp only [State.spAligned] at aligned
  have addAligned : (s.sp + 96#64) &&& 15#64 = 0#64 :=
    aligned_add s.sp 96#64 (by simpa using aligned) (by decide)
  have r0 : s.mem.canRead (s.sp + 96#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 0 (by decide)
  have r1 : s.mem.canRead (s.sp + 104#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 1 (by decide)
  have r2 : s.mem.canRead (s.sp + 112#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 2 (by decide)
  have r3 : s.mem.canRead (s.sp + 120#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 3 (by decide)
  have r4 : s.mem.canRead (s.sp + 128#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 4 (by decide)
  have r5 : s.mem.canRead (s.sp + 136#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 5 (by decide)
  have r6 : s.mem.canRead (s.sp + 144#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 6 (by decide)
  have r7 : s.mem.canRead (s.sp + 152#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 7 (by decide)
  have r8 : s.mem.canRead (s.sp + 160#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 8 (by decide)
  have r9 : s.mem.canRead (s.sp + 168#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 9 (by decide)
  have r10 : s.mem.canRead (s.sp + 176#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 10 (by decide)
  have r11 : s.mem.canRead (s.sp + 184#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 11 (by decide)
  simp [restore, restoreInstructions, execInstWithSvc, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setPC, evalAddrMode,
    checkAddrSPAligned, MemWidth.bytes, RegFile.read, RegFile.write, checkRegSPAligned,
    AddrMode.baseReg, State.spAligned, evalAddSub, execAddSubImm, Memory.readSized,
    add_with_carry_clear, addAligned, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, BitVec.add_assoc]
  intro i
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by have := i.isLt; omega
  rcases cases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 <;> simp_all

end Quic.HpMask.ARM64
