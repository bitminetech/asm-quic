import Expected.QuicRangeRemoveX86Iteration

namespace Quic.RangeRemove.X86_64
open X86

def returnAddress (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def StackApart (s : Cpu) (p : Val) : Prop :=
  ∀ i, i < 8 → ∀ j, j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j

def ExitExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = addr base 22 →
    canonical (addr base 61) = true → canonical (returnAddress s) = true →
    s.regs.rdx.toNat ≤ (s.regs.rsi+1).toNat → Apart base (s.regs.rdi+72) →
    StackApart s (s.regs.rdi+72) →
    ∃ t, CountedSteps base 7 s t ∧ t.rip = returnAddress s ∧ t.ms = none ∧
      t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp+8 ∧
      t.mem = s.mem.writeSize .q (s.regs.rdi+72) (s.regs.rdx-1) ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .rdx → r ≠ .r8 → t.regs.get r = s.regs.get r)

end Quic.RangeRemove.X86_64
