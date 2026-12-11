import Expected.QuicSetLossTimerX86_64PeriodDeadline

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (apart)

def antiDeadlineValue (s : Cpu) : Val :=
  if antiEligible s then
    deadline (s.mem.readSize .q (periodOriginAddress true s))
      ((Quic.PTOPeriod.result (periodWords s true)).2.getD unset).toNat
  else s.regs.r12

def AntiFinishExpected : Prop :=
  ∀ base s r w x,
    PeriodEntry base true {s with rip := periodAt base true 0} r w x →
    s.rip = base + 243 → canonical (base + 337) = true →
    canonical (statusAt base true 12) = true → canonical (statusAt base true 19) = true →
    canonical (clampAt base true 8) = true → canonical (clampAt base true 15) = true →
    apart (periodOriginAddress true s) 8 (periodFrame s) 24 →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 53 ∧
      t.rip = base + 337 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.r12 = antiDeadlineValue s ∧
      t.mem = (if antiEligible s then periodResultMemory base true s else s.mem) ∧
      memoryImage base t.mem = image

end Quic.SetLossTimer.X86_64
