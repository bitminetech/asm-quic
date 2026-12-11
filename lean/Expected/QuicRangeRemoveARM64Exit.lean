import Models.QuicRangeRemoveARM64

namespace Quic.RangeRemove.ARM64
open Arm64

def ExitExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base + 28 →
    (s.readReg64 (.gpr 2)).toNat ≤ (s.readReg64 (.gpr 1) + 1).toNat →
    s.mem.canWrite (s.readReg64 (.gpr 0) + 72) 8 = true →
    (∀ i, i < 8 → ∀ j, j < 92 →
      s.readReg64 (.gpr 0) + 72 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) →
    ∃ t, CountedSteps (program base) 7 s t ∧ t.readReg64 (.gpr 0) = 0 ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = s.mem.write64 (s.readReg64 (.gpr 0) + 72) (s.readReg64 (.gpr 2) - 1) ∧
      (∀ reg : BitVec 5, reg ≠ 0 → reg ≠ 2 → reg ≠ 4 → t.regs.read reg = s.regs.read reg)

end Quic.RangeRemove.ARM64
