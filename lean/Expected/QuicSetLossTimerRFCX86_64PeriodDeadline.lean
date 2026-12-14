import Expected.QuicSetLossTimerRFCX86_64PeriodResult

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart)

def savedClockAddress (s : Cpu) : Val := s.regs.rsp + 16

def periodOriginAddress (anti : Bool) (s : Cpu) : Val :=
  if anti then s.mem.readSize .q (savedClockAddress s) else s.regs.r13 + spaceSentOffset

def PeriodDeadlineExpected : Prop :=
  ∀ base anti s r w x, PeriodEntry base anti s r w x →
    canonical (statusAt base anti 12) = true → canonical (statusAt base anti 19) = true →
    canonical (clampAt base anti 8) = true → canonical (clampAt base anti 15) = true →
    apart (periodOriginAddress anti s) 8 (periodFrame s) 24 →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 46 ∧
      t.rip = clampAt base anti 15 ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = deadline (s.mem.readSize .q (periodOriginAddress anti s))
        ((Quic.PTOPeriodUncapped.result (periodWords s anti)).2.getD unset).toNat ∧
      Quic.PTOPeriod.X86_64.nonvolatile t = Quic.PTOPeriod.X86_64.nonvolatile s ∧
      t.mem = periodResultMemory base anti s ∧ memoryImage base t.mem = image

end Quic.SetLossTimer.RFC9002.X86_64
