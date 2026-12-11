import Expected.QuicRangesRemoveX86Iteration

namespace Quic.RangesRemove.X86_64
open X86

def returnAddress (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def StackApart (s : Cpu) (p : Val) : Prop :=
  ∀ i, i < 8 → ∀ j, j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j

def ByteApart (base p : Val) : Prop :=
  ∀ j, j < image.length → p ≠ addr base j

def StackByteApart (s : Cpu) (p : Val) : Prop :=
  ∀ i, i < 8 → s.regs.rsp + BitVec.ofNat 64 i ≠ p

def ExitExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = addr base 21 →
    canonical (addr base 60) = true → canonical (returnAddress s) = true →
    s.regs.rcx.toNat ≤ (s.regs.rdx+1).toNat → ByteApart base s.regs.rdi →
    StackByteApart s s.regs.rdi →
    ∃ t, CountedSteps base 7 s t ∧ t.rip = returnAddress s ∧ t.ms = none ∧
      t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp+8 ∧
      t.mem = s.mem.writeSize .b s.regs.rdi (Value.trunc .b (Value.trunc .d (Value.trunc .d s.regs.rcx-1))) ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .rcx → r ≠ .r10 → t.regs.get r = s.regs.get r)

end Quic.RangesRemove.X86_64
