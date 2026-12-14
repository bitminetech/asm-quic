import Expected.QuicSetLossTimerRFCRISCV64LossGate

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def probeAdvanceTrace (base : Word) : List Event :=
  [(atOffset base 228, none, none), (atOffset base 230, none, none), (atOffset base 232, none, none)]

def ProbeAdvanceExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base index : Word) (s : RAMMachine),
    let incremented := registerAt s base 230 .x18 (index + 1)
    let compared := registerAt incremented base 232 .x5 3
    s.regs.get? .PC = some (atOffset base 228) →
    s.regs.get? .x18 = some index →
    SiteGrant mapping base s 228 →
    SiteGrant mapping base incremented 230 →
    BranchGrant mapping base compared 232 138 →
    ∃ t, Fetched base s (probeAdvanceTrace base) t ∧
      t.regs.get? .PC = some (atOffset base (if (index + 1).toNat < 3 then 138 else 236)) ∧
      t.regs.get? .x18 = some (index + 1) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x9 = s.regs.get? .x9 ∧
      t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

def ProbeUpdateExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base candidate previous : Word) (s : RAMMachine),
    let replace := candidate.toNat < previous.toNat
    let compared := branchAt s base 226 228 (decide (previous.toNat ≤ candidate.toNat))
    s.regs.get? .PC = some (atOffset base 222) →
    s.regs.get? .x5 = some candidate → s.regs.get? .x19 = some previous →
    BranchGrant mapping base s 222 228 →
    (replace → SiteGrant mapping base compared 226) →
    ∃ t, Fetched base s ([(atOffset base 222, none, none)] ++
      (if replace then [(atOffset base 226, none, none)] else [])) t ∧
      t.regs.get? .PC = some (atOffset base 228) ∧
      t.regs.get? .x19 = some (earlier candidate previous) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x9 = s.regs.get? .x9 ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
