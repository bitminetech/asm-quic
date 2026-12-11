import Expected.QuicSetLossTimerX86_64ProbeGate

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (Event)

def antiEligible (s : Cpu) : Prop :=
  s.regs.r12 = 0xffffffffffffffff#64 ∧
    s.mem.readSize .q (s.regs.rbx + 16) = 0#64 ∧
    handshakeBit (s.mem.readSize .q (s.regs.rbx + flagsOffset)) = false

instance (s : Cpu) : Decidable (antiEligible s) := by unfold antiEligible; infer_instance

def AntiGateExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base + 243 → memoryImage base s.mem = image →
    canonical (base + 337) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 6 ∧
      t.rip = base + (if antiEligible s then 266 else 337) ∧ t.ms = none ∧
      t.regs = s.regs ∧ t.mem = s.mem

end Quic.SetLossTimer.X86_64
