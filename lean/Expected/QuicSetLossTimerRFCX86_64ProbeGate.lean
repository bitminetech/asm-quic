import Expected.QuicSetLossTimerRFCX86_64ProbeAdvance
import Expected.QuicSetLossTimerRFCX86_64LossRead

namespace Quic.SetLossTimer.RFC9002.X86_64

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
    canonical (base + 225) = true → canonical (base + 295) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 9 ∧
      t.rip = base + (if eligible s then 225 else 295) ∧ t.ms = none ∧
      t.regs = {s.regs with rax := spaceAddress s, r13 := spaceAddress s} ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.X86_64
