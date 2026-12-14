import Expected.QuicSetLossTimerRFCX86_64Clock

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

def ProbeAdvanceExpected : Prop :=
  ∀ (base : Val) (pick : Bool) (s : Cpu),
    s.ms = none → s.rip = base + (if pick then 287 else 295) → memoryImage base s.mem = image →
    canonical (base + 295) = true → canonical (base + 166) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 6 ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 166 else 308) ∧ t.ms = none ∧
      t.regs = {s.regs with
        rbp := s.regs.rbp + 1
        r12 := if pick then earlier s.regs.rax s.regs.r12 else s.regs.r12} ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.X86_64
