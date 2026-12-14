import Expected.QuicSetLossTimerRFCX86_64PeriodDeadline
import Expected.QuicSetLossTimerRFCX86_64AntiGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart)

def antiDeadlineValue (s : Cpu) : Val :=
  if canProbe s then
    deadline (s.mem.readSize .q (periodOriginAddress true s))
      ((Quic.PTOPeriodUncapped.result (periodWords s true)).2.getD unset).toNat
  else s.regs.r12

def AntiFinishExpected : Prop :=
  ∀ base s r w x,
    PeriodEntry base true {s with rip := periodAt base true 0} r w x →
    s.rip = base + 308 → canonical (base + 422) = true →
    canonical (statusAt base true 12) = true → canonical (statusAt base true 19) = true →
    canonical (clampAt base true 8) = true → canonical (clampAt base true 15) = true →
    apart (periodOriginAddress true s) 8 (periodFrame s) 24 →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 57 ∧
      t.rip = base + 422 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.r12 = antiDeadlineValue s ∧
      t.mem = (if canProbe s then periodResultMemory base true s else s.mem) ∧
      memoryImage base t.mem = image

end Quic.SetLossTimer.RFC9002.X86_64
