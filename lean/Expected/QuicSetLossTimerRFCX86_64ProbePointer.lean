import Expected.QuicSetLossTimerRFCX86_64ProbeScan

namespace Quic.SetLossTimer.RFC9002.X86_64
open X86
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.X86_64 (address ambient)

def ProbeIterationPointerExpected : Prop :=
  ∀ base s r w x, ProbeIterationEntry base s r w x →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 72 ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 166 else 308) ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp + 1 ∧
      t.regs.r12 = (if probeEligible s then earlier (probeValue s) s.regs.r12 else s.regs.r12) ∧
      t.regs.r13 = probeSpace s ∧ t.mem = probeIterationMemory base s ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

def ProbeScanPointerExpected : Prop :=
  ∀ base s r w x, ProbeScanEntry base s r w x →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 216 ∧
      t.rip = base + 308 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.rbp = 3 ∧ t.regs.r13 = probeSpace (atIndex s 2) ∧ t.regs.r12 = probeMinimum s ∧ ambient t = ambient s ∧
      (∀ a n, apart a n (periodFrame s) 24 →
        ∀ i, i < n → t.mem.read (address a i) = s.mem.read (address a i))

end Quic.SetLossTimer.RFC9002.X86_64
