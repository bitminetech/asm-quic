import Expected.QuicSetLossTimerRFCX86_64PeriodStatus

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

def addOffset (anti : Bool) : Nat := if anti then 401 else 268
def addWidth (anti : Bool) : Nat := if anti then 3 else 4
def clampAt (base : Val) (anti : Bool) (offset : Nat) : Val :=
  base + BitVec.ofNat 64 (addOffset anti + addWidth anti + offset)
def originAddress (anti : Bool) (s : Cpu) : Val :=
  if anti then s.regs.rcx else s.regs.r13 + spaceSentOffset

def DeadlineExpected : Prop :=
  ∀ (base : Val) (anti : Bool) (s : Cpu),
    s.ms = none → s.rip = base + BitVec.ofNat 64 (addOffset anti) → memoryImage base s.mem = image →
    canonical (clampAt base anti 8) = true → canonical (clampAt base anti 15) = true →
    let origin := s.mem.readSize .q (originAddress anti s)
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 5 ∧
      t.rip = clampAt base anti 15 ∧ t.ms = none ∧
      t.regs = {s.regs with rax := deadline origin s.regs.rax.toNat} ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.X86_64
