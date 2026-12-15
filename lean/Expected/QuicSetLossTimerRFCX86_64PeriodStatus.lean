import Expected.QuicSetLossTimerRFCX86_64PeriodReturn

namespace Quic.SetLossTimer.RFC9002.X86_64
open X86
open Quic.PTOPeriod (Event)

def statusOffset (anti : Bool) : Nat := if anti then 377 else 249
def statusAt (base : Val) (anti : Bool) (offset : Nat) : Val :=
  base + BitVec.ofNat 64 (statusOffset anti + offset)

def returnedPeriod (s : Cpu) : Val :=
  if s.regs.rax = 0#64 then s.mem.readSize .q (s.regs.rsp + 8) else unset

def PeriodStatusExpected : Prop :=
  ∀ (base : Val) (anti : Bool) (s : Cpu),
    s.ms = none → s.rip = periodContinuation base anti → memoryImage base s.mem = image →
    canonical (statusAt base anti 12) = true → canonical (statusAt base anti 19) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace.length = (if s.regs.rax = 0#64 then 4 else 3) ∧
      t.rip = statusAt base anti 19 ∧ t.ms = none ∧
      t.regs = {s.regs with rax := returnedPeriod s} ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.X86_64
