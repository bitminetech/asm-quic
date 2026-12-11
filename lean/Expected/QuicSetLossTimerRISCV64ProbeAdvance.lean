import Expected.QuicSetLossTimerRISCV64LossGate

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def probeAdvanceTrace (base : Word) : List Event :=
  [(atOffset base 162, none, none), (atOffset base 164, none, none), (atOffset base 166, none, none)]

def ProbeAdvanceExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base index : Word) (s : RAMMachine),
    let incremented := registerAt s base 164 .x18 (index + 1)
    let compared := registerAt incremented base 166 .x5 3
    s.regs.get? .PC = some (atOffset base 162) →
    s.regs.get? .x18 = some index →
    SiteGrant mapping base s 162 →
    SiteGrant mapping base incremented 164 →
    BranchGrant mapping base compared 166 72 →
    ∃ t, Fetched base s (probeAdvanceTrace base) t ∧
      t.regs.get? .PC = some (atOffset base (if (index + 1).toNat < 3 then 72 else 170)) ∧
      t.regs.get? .x18 = some (index + 1) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x9 = s.regs.get? .x9 ∧
      t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

def ProbeUpdateExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base candidate previous : Word) (s : RAMMachine),
    let replace := candidate.toNat < previous.toNat
    let compared := branchAt s base 160 162 (decide (previous.toNat ≤ candidate.toNat))
    s.regs.get? .PC = some (atOffset base 156) →
    s.regs.get? .x5 = some candidate → s.regs.get? .x19 = some previous →
    BranchGrant mapping base s 156 162 →
    (replace → SiteGrant mapping base compared 160) →
    ∃ t, Fetched base s ([(atOffset base 156, none, none)] ++
      (if replace then [(atOffset base 160, none, none)] else [])) t ∧
      t.regs.get? .PC = some (atOffset base 162) ∧
      t.regs.get? .x19 = some (earlier candidate previous) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x9 = s.regs.get? .x9 ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RISCV64
