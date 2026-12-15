import Expected.QuicSetLossTimerRFCX86_64ProbeIteration

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.X86_64 (address ambient)

def atIndex (s : Cpu) (i : Fin 3) : Cpu :=
  {s with regs := {s.regs with rbp := BitVec.ofNat 64 i.val}}

def probeContribution (s : Cpu) : Val := if probeEligible s then probeValue s else unset

def probeMinimum (s : Cpu) : Val :=
  earlier (probeContribution (atIndex s 2))
    (earlier (probeContribution (atIndex s 1)) (probeContribution (atIndex s 0)))

structure ProbeScanEntry (base : Val) (s : Cpu) (r w x : Val → Prop) extends ProbeIterationEntry base s r w x where
  firstIndex : s.regs.rbp = 0
  initialMinimum : s.regs.r12 = unset
  allFlight : ∀ i : Fin 3, apart (probeSpace (atIndex s i) + spaceFlightOffset) 8 (periodFrame s) 24
  allSent : ∀ i : Fin 3, apart (probeSpace (atIndex s i) + spaceSentOffset) 8 (periodFrame s) 24

def ProbeScanExpected : Prop :=
  ∀ base s r w x, ProbeScanEntry base s r w x →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 216 ∧
      t.rip = base + 308 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.rbp = 3 ∧ t.regs.r12 = probeMinimum s ∧ ambient t = ambient s ∧
      (∀ a n, apart a n (periodFrame s) 24 →
        ∀ i, i < n → t.mem.read (address a i) = s.mem.read (address a i))

end Quic.SetLossTimer.RFC9002.X86_64
