import Models.QuicRangesRemoveX86_64

namespace Quic.RangesRemove.X86_64
open X86

def Apart (base addr : Val) : Prop :=
  ∀ i, i < 8 → ∀ j, j < image.length → addr + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def IterationExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    HasImage base s.mem → s.ms = none → s.rip = addr base 21 →
    canonical (addr base 21) = true →
    (s.regs.rdx + 1).toNat < s.regs.rcx.toNat →
    Apart base (rangeSource s - 16) → Apart base (rangeSource s - 8) →
    ∃ t, CountedSteps base 12 s t ∧ t.rip = addr base 21 ∧ t.ms = none ∧
      t.mem = shiftRAM s ∧ t.regs.rdx = s.regs.rdx + 1 ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .r10 → r ≠ .r11 → r ≠ .rdx → t.regs.get r = s.regs.get r)

end Quic.RangesRemove.X86_64
