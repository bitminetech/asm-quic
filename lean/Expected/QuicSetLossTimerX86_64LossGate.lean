import Expected.QuicSetLossTimerX86_64EntryScan

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (Event)

def earlyCommit (s : Cpu) : Prop :=
  s.regs.r12 ≠ unset ∨ 3 ≤ (s.mem.readSize .q (s.regs.rbx + 8)).toNat

instance (s : Cpu) : Decidable (earlyCommit s) := by unfold earlyCommit; infer_instance

def LossGateExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base + 78 → memoryImage base s.mem = image →
    canonical (base + 337) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace.length = (if s.regs.r12 ≠ unset then 2 else if earlyCommit s then 4 else 5) ∧
      t.rip = base + (if earlyCommit s then 337 else 101) ∧ t.ms = none ∧
      t.regs = (if earlyCommit s then s.regs else {s.regs with rbp := 0}) ∧ t.mem = s.mem

end Quic.SetLossTimer.X86_64
