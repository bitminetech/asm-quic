import Expected.QuicSetLossTimerRFCX86_64PeriodDeadline
import Expected.QuicSetLossTimerRFCX86_64Clock

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

def callSchedule (base : Val) (anti : Bool) (sp : Val) : List Event :=
  [(periodAt base anti 0, none, none), (periodAt base anti 3, none, none),
   (periodAt base anti (periodStore anti), none, some (sp, 8)),
   (periodAt base anti (periodStore anti + 4), none, none),
   (periodAt base anti (periodStore anti + 8), none, none),
   (periodAt base anti (periodStore anti + 13), none, some (sp - 8, 8))]

def ptoSchedule (base : Val) (anti : Bool) (s : Cpu) : List Event :=
  Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base)
    {s with
      regs := {s.regs with rsp := periodFrame s, rdi := s.regs.rbx, rsi := s.regs.rsp, rdx := s.regs.rsp + 8}
      mem := preparePeriod base anti s}

def statusSchedule (base : Val) (anti : Bool) (sp status : Val) : List Event :=
  [(statusAt base anti 0, none, none), (statusAt base anti 3, none, none)] ++
    if status = 0 then
      [(statusAt base anti 5, some (sp + 8, 8), none), (statusAt base anti 10, none, none)]
    else [(statusAt base anti 12, none, none)]

def clampSchedule (base : Val) (anti : Bool) (ptr origin period : Val) : List Event :=
  [(base + BitVec.ofNat 64 (addOffset anti), some (ptr, 8), none),
    (clampAt base anti 0, none, none)] ++
  if (origin + period).toNat < period.toNat then [(clampAt base anti 8, none, none)]
  else [(clampAt base anti 2, none, none), (clampAt base anti 6, none, none)] ++
    if origin + period = unset then [(clampAt base anti 8, none, none)] else []

def periodDeadlineSchedule (base : Val) (anti : Bool) (s : Cpu) : List Event :=
  let res := Quic.PTOPeriodUncapped.result (periodWords s anti)
  let ptr := periodOriginAddress anti s
  callSchedule base anti s.regs.rsp ++ ptoSchedule base anti s ++
    statusSchedule base anti s.regs.rsp res.1 ++
    (if anti then [(base + 396, some (savedClockAddress s, 8), none)] else []) ++
    clampSchedule base anti ptr (s.mem.readSize .q ptr) (res.2.getD unset)

def PeriodDeadlineScheduleExpected : Prop :=
  ∀ base anti s r w x, PeriodEntry base anti s r w x →
    canonical (statusAt base anti 12) = true → canonical (statusAt base anti 19) = true →
    canonical (clampAt base anti 8) = true → canonical (clampAt base anti 15) = true →
    Quic.PTOPeriod.apart (periodOriginAddress anti s) 8 (periodFrame s) 24 →
    ∃ t, AllFetched base s (periodDeadlineSchedule base anti s) t ∧
      (periodDeadlineSchedule base anti s).length ≤ 46 ∧
      t.rip = clampAt base anti 15 ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = deadline (s.mem.readSize .q (periodOriginAddress anti s))
        ((Quic.PTOPeriodUncapped.result (periodWords s anti)).2.getD unset).toNat ∧
      Quic.PTOPeriod.X86_64.nonvolatile t = Quic.PTOPeriod.X86_64.nonvolatile s ∧
      t.mem = periodResultMemory base anti s ∧ memoryImage base t.mem = image ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

end Quic.SetLossTimer.RFC9002.X86_64
