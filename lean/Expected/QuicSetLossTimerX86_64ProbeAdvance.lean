import Expected.QuicSetLossTimerX86_64Clock

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (Event)

def ProbeAdvanceExpected : Prop :=
  ∀ (base : Val) (pick : Bool) (s : Cpu),
    s.ms = none → s.rip = base + (if pick then 222 else 230) → memoryImage base s.mem = image →
    canonical (base + 230) = true → canonical (base + 101) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 6 ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 101 else 243) ∧ t.ms = none ∧
      t.regs = {s.regs with
        rbp := s.regs.rbp + 1
        r12 := if pick then earlier s.regs.rax s.regs.r12 else s.regs.r12} ∧ t.mem = s.mem

end Quic.SetLossTimer.X86_64
