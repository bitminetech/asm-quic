import Expected.QuicSetLossTimerRFCX86_64Amplification

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

def earlyCommit (s : Cpu) : Prop :=
  s.regs.r12 ≠ unset ∨ 3 ≤ (s.mem.readSize .q (s.regs.rbx + 8)).toNat

instance (s : Cpu) : Decidable (earlyCommit s) := by unfold earlyCommit; infer_instance

def lossGateTrace (base : Val) (s : Cpu) : List Event :=
  [(base + 78, none, none), (base + 82, none, none)] ++
    if s.regs.r12 ≠ unset then []
    else [(base + 88, some (s.regs.rbx + 8, 8), none), (base + 93, none, none)]

def LossGateExpected : Prop :=
  ∀ base s, s.ms = none → s.rip = base + 78 → memoryImage base s.mem = image →
    canonical (base + 422) = true →
    ∃ t, Fetched base s (lossGateTrace base s) t ∧
      t.rip = base + (if earlyCommit s then 422 else 99) ∧ t.ms = none ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

end Quic.SetLossTimer.RFC9002.X86_64
