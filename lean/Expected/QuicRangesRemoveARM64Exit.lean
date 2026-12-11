import Models.QuicRangesRemoveARM64

namespace Quic.RangesRemove.ARM64
open Arm64

def ExitExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base + 28 →
    (s.readReg64 (.gpr 4)).toNat ≤ (s.readReg64 (.gpr 2) + 1).toNat →
    s.mem.canWrite (s.readReg64 (.gpr 0)) 1 = true →
    (∀ j, j < 84 →
      s.readReg64 (.gpr 0) ≠ base + BitVec.ofNat 64 j) →
    ∃ t, CountedSteps (program base) 7 s t ∧ t.readReg64 (.gpr 0) = 0 ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = s.mem.write8 (s.readReg64 (.gpr 0)) ((s.readReg64 (.gpr 4) - 1).setWidth 8) ∧
      (∀ reg : BitVec 5, reg ≠ 0 → reg ≠ 4 → reg ≠ 6 → t.regs.read reg = s.regs.read reg)

end Quic.RangesRemove.ARM64
