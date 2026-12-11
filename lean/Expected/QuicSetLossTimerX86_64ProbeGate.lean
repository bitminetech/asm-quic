import Expected.QuicSetLossTimerX86_64ProbeAdvance

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (Event)

def handshakeBit (word : Val) : Bool := word.getLsbD 3

def eligible (s : Cpu) : Prop :=
  s.mem.readSize .q (spaceAddress s + spaceFlightOffset) ≠ 0#64 ∧
    (s.regs.rbp ≠ 2#64 ∨ handshakeBit (s.mem.readSize .q (s.regs.rbx + flagsOffset)) = true)

instance (s : Cpu) : Decidable (eligible s) := by unfold eligible; infer_instance

def ProbeGateExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = lookupAt base true 21 → memoryImage base s.mem = image →
    canonical (base + 160) = true → canonical (base + 230) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 9 ∧
      t.rip = base + (if eligible s then 160 else 230) ∧ t.ms = none ∧
      t.regs = {s.regs with rax := spaceAddress s, r13 := spaceAddress s} ∧ t.mem = s.mem

end Quic.SetLossTimer.X86_64
