import Expected.QuicRangesRemoveX86Exit

namespace Quic.RangesRemove.X86_64
open X86

def count (s : Cpu) : Val := (s.mem.read s.regs.rdi).zeroExtend 64
def index (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi
def capacity (s : Cpu) : Val := s.mem.readSize .q (s.regs.rsi + 8)

def accepted (s : Cpu) : Prop := (count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat

def EntryExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = base →
    canonical (addr base 67) = true → canonical (returnAddress s) = true →
    ∃ t,
      (if (capacity s).toNat < (count s).toNat then CountedSteps base 6 s t
       else if (count s).toNat ≤ (index s).toNat then CountedSteps base 8 s t
       else CountedSteps base 7 s t) ∧
      t.mem = s.mem ∧ t.ms = none ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .r9 → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r) ∧
      (accepted s → t.rip = addr base 21 ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsp = s.regs.rsp ∧
        t.regs.rdx = index s ∧ t.regs.rcx = count s ∧ t.regs.r9 = s.regs.rdi + 8) ∧
      (¬ accepted s → t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.regs.rax = 2)

end Quic.RangesRemove.X86_64
