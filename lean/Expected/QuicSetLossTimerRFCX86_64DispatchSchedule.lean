import Expected.QuicSetLossTimerRFCX86_64ProbeScanSchedule
import Expected.QuicSetLossTimerRFCX86_64Dispatch
import Expected.QuicSetLossTimerRFCX86_64Amplification

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (address ambient)

def antiSchedule (base : Val) (s : Cpu) : List Event :=
  let ptr := periodOriginAddress true s
  antiEvents base s ++
    if canProbe s then
      publicPeriodSchedule base true s.regs.rsp s.regs.rbx ptr (s.mem.readSize .q ptr) (periodWords s true) ++
        [(base + 419, none, none)]
    else []

def dispatchSchedule (base : Val) (s : Cpu) : List Event :=
  lossGateTrace base s ++
    if earlyCommit s then [] else amplificationTrace base s ++
    if creditBlocked s then [] else [(base + 164, none, none)] ++ probeScanSchedule base s ++
      antiSchedule base (withMin s (probeMinimum s))

def DispatchScheduleExpected : Prop :=
  ∀ base s r w x, DispatchEntry base s r w x →
    ∃ t, AllFetched base s (dispatchSchedule base s) t ∧ (dispatchSchedule base s).length ≤ 293 ∧
      t.rip = base + 422 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.r12 = postLossDeadline s ∧ ambient t = ambient s ∧
      (∀ a n, apart a n (periodFrame s) 24 → ∀ i, i < n → t.mem.read (address a i) = s.mem.read (address a i))

end Quic.SetLossTimer.RFC9002.X86_64
