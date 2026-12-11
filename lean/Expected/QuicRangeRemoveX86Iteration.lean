import Models.QuicRangeRemoveX86_64

namespace Quic.RangeRemove.X86_64
open X86

def Apart (base addr : Val) : Prop :=
  ∀ i, i < 8 → ∀ j, j < image.length → addr + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def IterationExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    HasImage base s.mem → s.ms = none → s.rip = addr base 22 →
    canonical (addr base 22) = true →
    (s.regs.rsi + 1).toNat < s.regs.rdx.toNat →
    Apart base (rangeSource s - 16) → Apart base (rangeSource s - 8) →
    ∃ t, CountedSteps base 12 s t ∧ t.rip = addr base 22 ∧ t.ms = none ∧
      t.mem = shiftRAM s ∧ t.regs.rsi = s.regs.rsi + 1 ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .r8 → r ≠ .r9 → r ≠ .rsi → t.regs.get r = s.regs.get r)

end Quic.RangeRemove.X86_64
