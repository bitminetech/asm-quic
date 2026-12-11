import Models.QuicRangeRemoveARM64

namespace Quic.RangeRemove.ARM64
open Arm64

def count (s : State) : Word := s.mem.read64 (s.readReg64 (.gpr 0) + 72)
def index (s : State) : Word := s.mem.read64 (s.readReg64 (.gpr 1))
def accepted (s : State) : Prop := (count s).toNat ≤ 12 ∧ (index s).toNat < (count s).toNat

def EntryExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base →
    s.mem.canRead (s.readReg64 (.gpr 0) + 72) 8 = true →
    s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true →
    ∃ t,
      (if 12 < (count s).toNat then CountedSteps (program base) 6 s t
       else if (count s).toNat ≤ (index s).toNat then CountedSteps (program base) 8 s t
       else CountedSteps (program base) 7 s t) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ reg : BitVec 5, reg ≠ 0 → reg ≠ 1 → reg ≠ 2 → reg ≠ 3 →
        t.regs.read reg = s.regs.read reg) ∧
      (accepted s → t.pc = base + 28 ∧ t.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
        t.readReg64 (.gpr 1) = index s ∧ t.readReg64 (.gpr 2) = count s ∧
        t.readReg64 (.gpr 3) = s.readReg64 (.gpr 0) + 80) ∧
      (¬ accepted s → t.pc = s.readReg64 (.gpr 30) ∧ t.readReg64 (.gpr 0) = 2)

end Quic.RangeRemove.ARM64
