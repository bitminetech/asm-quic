import Models.QuicRangesRemoveARM64

namespace Quic.RangesRemove.ARM64
open Arm64

def count (s : State) : Word := (s.mem.read8 (s.readReg64 (.gpr 0))).zeroExtend 64
def index (s : State) : Word := s.mem.read64 (s.readReg64 (.gpr 1))
def capacity (s : State) : Word := s.mem.read64 (s.readReg64 (.gpr 1) + 8)
def accepted (s : State) : Prop :=
  (count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat

def EntryExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base →
    s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true →
    s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true →
    s.mem.canRead (s.readReg64 (.gpr 1) + 8) 8 = true →
    ∃ t,
      (if (capacity s).toNat < (count s).toNat then CountedSteps (program base) 6 s t
       else if (count s).toNat ≤ (index s).toNat then CountedSteps (program base) 8 s t
       else CountedSteps (program base) 7 s t) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ reg : BitVec 5, reg ≠ 0 → reg ≠ 3 → reg ≠ 2 → reg ≠ 4 → reg ≠ 5 →
        t.regs.read reg = s.regs.read reg) ∧
      (accepted s → t.pc = base + 28 ∧ t.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
        t.readReg64 (.gpr 2) = index s ∧ t.readReg64 (.gpr 4) = count s ∧
        t.readReg64 (.gpr 5) = s.readReg64 (.gpr 0) + 8) ∧
      (¬ accepted s → t.pc = s.readReg64 (.gpr 30) ∧ t.readReg64 (.gpr 0) = 2)

end Quic.RangesRemove.ARM64
