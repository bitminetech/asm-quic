import Expected.QuicSetLossTimerRFCARM64Origin
import Proofs.QuicSetLossTimerRFCARM64LossStep

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem origin_equal : OriginExpected := by
  intro path base s image running pc savedClock readable
  cases path
  · refine fetchedAt ⟨66, by decide⟩ image running pc
      (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 64)) (by decide +kernel)
      (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc, ProbeCall.resume, ProbeCall.first, originTrace, originAddress, ptr])
      ?_ (.done _)
    have word := Quic.Rd8.ARM64.wordLoad base s 9 22 64 readable
    change (Quic.Rd8.ARM64.program base).evalInst _ _ = _
    rw [word]
    simp [State.advancePC, State.setPC, State.writeReg64, State.writeReg, pc,
      ProbeCall.resume, ProbeCall.first, ProbeCall.addition, originAddress, ptr, addr, BitVec.add_assoc]
  · obtain ⟨aligned, clockSlot⟩ := savedClock
    let a := s.mem.read64 (s.sp + 64)
    let t := (s.writeReg64 (.gpr 9) a).setPC (addr base 100)
    refine fetchedAt ⟨99, by decide⟩ image running pc
      (i := .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 64)) (by decide +kernel)
      (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc, ProbeCall.resume, ProbeCall.first])
      (t := t) ?_ ?_
    · change (if !s.spAligned then _ else _) = _
      rw [aligned]
      change (if !(s.mem.canRead (s.sp+64) 8) then _ else _) = _
      rw [clockSlot]
      change (s.writeReg64 (.gpr 9) a).advancePC = t
      simp [t, State.advancePC, State.setPC, State.writeReg64, State.writeReg, pc,
        ProbeCall.resume, ProbeCall.first, addr, BitVec.add_assoc]
    refine fetchedAt ⟨100, by decide⟩ image running rfl
      (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 0)) (by decide +kernel)
      (by simp [t, a, observe, Quic.PTOPeriod.ARM64.observe, State.setPC, State.writeReg64,
        State.readReg64, State.writeReg, RegFile.read, RegFile.write, originTrace, originAddress]) ?_ (.done _)
    have allowed : t.mem.canRead (t.readReg64 (.gpr 9) + 0) 8 = true := by
      change s.mem.canRead (a + 0) 8 = true
      simpa [a, originAddress] using readable
    have word := Quic.Rd8.ARM64.wordLoad base t 9 9 0 allowed
    change (Quic.Rd8.ARM64.program base).evalInst _ _ = _
    rw [word]
    simp [t, a, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
      State.writeReg, RegFile.read, RegFile.write, ProbeCall.addition, originAddress,
      addr, BitVec.add_assoc]
    funext reg
    by_cases h : reg = 9#5 <;> simp [h]

end Quic.SetLossTimer.RFC9002.ARM64
