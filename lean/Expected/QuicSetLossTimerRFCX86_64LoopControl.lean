import Expected.QuicSetLossTimerRFCX86_64ProbeGate
import Expected.QuicSetLossTimerRFCX86_64ProbeAdvance

namespace Quic.SetLossTimer.RFC9002.X86_64
open X86
open Quic.PTOPeriod (Event)

def publicProbeGate (base sp conn selected flight index : Val) : List Event :=
  [(base + 187, some (sp + 8, 8), none), (base + 192, none, none),
   (base + 196, none, none), (base + 199, some (selected + spaceFlightOffset, 8), none),
   (base + 207, none, none)] ++
    if flight = 0#64 then []
    else [(base + 209, none, none), (base + 213, none, none)] ++
      (if index = 2#64 then [(base + 215, some (conn + flagsOffset, 8), none), (base + 223, none, none)] else [])

def publicProbeAdvance (base : Val) (pick : Bool) (value prior : Val) : List Event :=
  (if pick then [(base + 287, none, none), (base + 290, none, none)] ++
    (if value.toNat < prior.toNat then [(base + 292, none, none)] else []) else []) ++
  [(base + 295, none, none), (base + 298, none, none), (base + 302, none, none)]

def ProbeGateScheduleExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = lookupAt base true 21 → memoryImage base s.mem = image →
    canonical (base + 225) = true → canonical (base + 295) = true →
    let trace := publicProbeGate base s.regs.rsp s.regs.rbx (spaceAddress s) (s.mem.readSize .q (spaceAddress s + spaceFlightOffset)) s.regs.rbp
    ∃ (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 9 ∧
      t.rip = base + (if eligible s then 225 else 295) ∧ t.ms = none ∧
      t.regs = {s.regs with rax := spaceAddress s, r13 := spaceAddress s} ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

def ProbeAdvanceScheduleExpected : Prop :=
  ∀ (base : Val) (pick : Bool) (s : Cpu),
    s.ms = none → s.rip = base + (if pick then 287 else 295) → memoryImage base s.mem = image →
    canonical (base + 295) = true → canonical (base + 166) = true →
    let trace := publicProbeAdvance base pick s.regs.rax s.regs.r12
    ∃ (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 6 ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 166 else 308) ∧ t.ms = none ∧
      t.regs = {s.regs with
        rbp := s.regs.rbp + 1
        r12 := if pick then earlier s.regs.rax s.regs.r12 else s.regs.r12} ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

end Quic.SetLossTimer.RFC9002.X86_64
