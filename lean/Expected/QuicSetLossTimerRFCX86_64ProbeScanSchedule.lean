import Expected.QuicSetLossTimerRFCX86_64ProbeSchedule

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (address ambient)

def atMinimum (s : Cpu) (index : Fin 3) (minimum : Val) : Cpu :=
  {atIndex s index with regs := {(atIndex s index).regs with r12 := minimum}}

def probeScanSchedule (base : Val) (s : Cpu) : List Event :=
  let a := probeContribution (atIndex s 0)
  let b := earlier (probeContribution (atIndex s 1)) a
  probeIterationSchedule base (atMinimum s 0 unset) ++
    probeIterationSchedule base (atMinimum s 1 a) ++
    probeIterationSchedule base (atMinimum s 2 b)

def ProbeScanScheduleExpected : Prop :=
  ∀ base s r w x, ProbeScanEntry base s r w x →
    ∃ t, AllFetched base s (probeScanSchedule base s) t ∧ (probeScanSchedule base s).length ≤ 216 ∧
      t.rip = base + 308 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.rbp = 3 ∧ t.regs.r13 = probeSpace (atIndex s 2) ∧ t.regs.r12 = probeMinimum s ∧ ambient t = ambient s ∧
      (∀ a n, apart a n (periodFrame s) 24 →
        ∀ i, i < n → t.mem.read (address a i) = s.mem.read (address a i))

end Quic.SetLossTimer.RFC9002.X86_64
