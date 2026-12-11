import Expected.QuicRangeRemoveX86Exit

namespace Quic.RangeRemove.X86_64
open X86

def count (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 72)
def index (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi
def accepted (s : Cpu) : Prop := (count s).toNat ≤ 12 ∧ (index s).toNat < (count s).toNat

def EntryExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = base →
    canonical (addr base 71) = true → canonical (returnAddress s) = true →
    ∃ t,
      (if 12 < (count s).toNat then CountedSteps base 6 s t
       else if (count s).toNat ≤ (index s).toNat then CountedSteps base 8 s t
       else CountedSteps base 7 s t) ∧
      t.mem = s.mem ∧ t.ms = none ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → t.regs.get r = s.regs.get r) ∧
      (accepted s → t.rip = addr base 22 ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsp = s.regs.rsp ∧
        t.regs.rsi = index s ∧ t.regs.rdx = count s ∧ t.regs.rcx = s.regs.rdi + 80) ∧
      (¬ accepted s → t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.regs.rax = 2)

end Quic.RangeRemove.X86_64
