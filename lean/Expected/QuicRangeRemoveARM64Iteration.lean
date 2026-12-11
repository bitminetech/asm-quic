import Models.QuicRangeRemoveARM64

namespace Quic.RangeRemove.ARM64
open Arm64


def rangeSource (s : State) : Word :=
  s.readReg64 (.gpr 3) + ((s.readReg64 (.gpr 1) + 1) <<< (4 : Nat))

def shiftedRAM (s : State) : Memory :=
  let src := rangeSource s
  let m := s.mem
  (m.write64 (src - 16) (m.read64 src)).write64 (src - 8) (m.read64 (src + 8))

def ShiftAvailable (s : State) : Prop :=
  let src := rangeSource s
  s.mem.canRead src 8 = true ∧ s.mem.canRead (src + 8) 8 = true ∧
  s.mem.canWrite (src - 16) 8 = true ∧
  (s.mem.write64 (src - 16) (s.mem.read64 src)).canWrite (src - 8) 8 = true

def DisjointCode (base : Word) (s : State) : Prop :=
  let src := rangeSource s
  ∀ off, off < 8 → ∀ code, code < 92 →
    src - 16 + BitVec.ofNat 64 off ≠ base + BitVec.ofNat 64 code ∧
    src - 8 + BitVec.ofNat 64 off ≠ base + BitVec.ofNat 64 code

def IterationExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base + 28 →
    (s.readReg64 (.gpr 1) + 1).toNat < (s.readReg64 (.gpr 2)).toNat →
    ShiftAvailable s → DisjointCode base s →
    ∃ t, CountedSteps (program base) 10 s t ∧
      t.pc = base + 28 ∧ t.status = .Running ∧ t.mem = shiftedRAM s ∧
      t.sp = s.sp ∧ t.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) + 1 ∧
      (∀ reg : BitVec 5, reg ≠ 1 → reg ≠ 4 → reg ≠ 5 → reg ≠ 6 → reg ≠ 7 →
        t.regs.read reg = s.regs.read reg)

end Quic.RangeRemove.ARM64
