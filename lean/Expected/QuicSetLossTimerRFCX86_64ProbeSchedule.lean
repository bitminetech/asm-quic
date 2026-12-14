import Expected.QuicSetLossTimerRFCX86_64ProbePointer
import Expected.QuicSetLossTimerRFCX86_64PeriodSchedule
import Expected.QuicSetLossTimerRFCX86_64LossSchedule
import Expected.QuicSetLossTimerRFCX86_64LoopControl

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.PTOPeriodUncapped (PublicWords basePeriod backoff)
open Quic.PTOPeriodUncapped.X86_64
  (frontTrace smoothTrace failureTail delayPrefix delayedRoute countTrace backoffTrace successTail invalidTrace varianceTrace)

def publicPtoSchedule (base : Val) (s : Cpu) (w : PublicWords) : List Event :=
  let smooth := basePeriod w.variance + w.smooth
  let delayed := smooth + if w.space = 2 then w.delay else 0
  let count := backoff w.count
  if 2 < w.space.toNat then invalidTrace base s
  else if w.variance >>> (62 : Nat) ≠ 0 then varianceTrace base s
  else frontTrace base s ++ smoothTrace base s ++
    if smooth.toNat < (basePeriod w.variance).toNat then
      (base + 49, none, none) :: failureTail base s
    else if delayed.toNat < smooth.toNat then
      delayPrefix base ++ delayedRoute base s ++ (base + 64, none, none) :: failureTail base s
    else (delayPrefix base ++ if w.space = 2 then delayedRoute base s ++ [(base + 64, none, none)] else []) ++ countTrace base s ++
      if 64 ≤ count then (base + 77, none, none) :: failureTail base s
      else backoffTrace base ++
        if (delayed <<< count) >>> count ≠ delayed then (base + 94, none, none) :: failureTail base s
        else successTail base s

def publicPeriodSchedule (base : Val) (anti : Bool) (sp conn ptr origin : Val)
    (w : PublicWords) : List Event :=
  let res := Quic.PTOPeriodUncapped.result w
  callSchedule base anti sp ++
    publicPtoSchedule (ptoBase base) { (default : Cpu) with
      regs := { (default : Regs) with rdi := conn, rsi := sp, rdx := sp + 8, rsp := sp - 8 } } w ++
    statusSchedule base anti sp res.1 ++
    (if anti then [(base + 396, some (sp + 16, 8), none)] else []) ++
    clampSchedule base anti ptr origin (res.2.getD unset)

def probeIterationSchedule (base : Val) (s : Cpu) : List Event :=
  let sp := s.regs.rsp
  let conn := s.regs.rbx
  let selected := probeSpace s
  let ptr := selected + spaceSentOffset
  let w := periodWords s false
  let take := decide (probeEligible s)
  publicLookup base sp true ++ (publicLookupLeaf base sp ++
    publicProbeGate base sp conn selected (s.mem.readSize .q (selected + spaceFlightOffset)) s.regs.rbp) ++
  (if take then publicPeriodSchedule base false sp conn ptr (s.mem.readSize .q ptr) w else []) ++
    publicProbeAdvance base take (probeValue s) s.regs.r12

def ProbeIterationScheduleExpected : Prop :=
  ∀ base s r w x, ProbeIterationEntry base s r w x →
    ∃ t, AllFetched base s (probeIterationSchedule base s) t ∧
      (probeIterationSchedule base s).length ≤ 72 ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 166 else 308) ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp + 1 ∧
      t.regs.r12 = (if probeEligible s then earlier (probeValue s) s.regs.r12 else s.regs.r12) ∧
      t.regs.r13 = probeSpace s ∧ t.mem = probeIterationMemory base s ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

end Quic.SetLossTimer.RFC9002.X86_64
