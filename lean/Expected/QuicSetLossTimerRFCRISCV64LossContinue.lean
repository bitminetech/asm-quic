import Expected.QuicSetLossTimerRFCRISCV64LookupRead

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

structure LossSelectionGrants (mapping : LinuxMapping) (base index candidate previous : Word)
    (loaded : RAMMachine) : Prop where
  compare : BranchGrant mapping base loaded 40 46
  update : candidate.toNat < previous.toNat →
    SiteGrant mapping base (setPC (stageAt loaded base 44) base 44) 44
  increment : SiteGrant mapping base (lossChosen base loaded candidate previous) 46
  limit : SiteGrant mapping base
    (registerAt (lossChosen base loaded candidate previous) base 48 .x18 (index + 1)) 48
  backEdge : BranchGrant mapping base
    (registerAt (registerAt (lossChosen base loaded candidate previous) base 48 .x18 (index + 1))
      base 50 .x5 3) 50 20

def LossContinueExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn index previous : Word) (s : RAMMachine)
    (scratchStatus deadlineStatus : Word) (scratchMode deadlineMode : SATPMode),
    let offset := Quic.Space.Registered.result index
    let readResult := registerAt s base 34 .x10 offset
    let addressed := registerAt readResult base 36 .x10 (offset + conn)
    let address := offset + conn + 56
    let candidate := mappedBytes mapping address 8
    let loaded := registerAt addressed base 40 .x5 candidate
    s.regs.get? .PC = some (atOffset base 32) →
    s.regs.get? .x2 = some sp →
    s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some index →
    s.regs.get? .x19 = some previous →
    mappedBytes mapping (sp + 56) 8 = offset →
    ReadGrant mapping base s 32 34 (sp + 56) scratchStatus scratchMode →
    SiteGrant mapping base readResult 34 →
    ReadGrant mapping base addressed 36 40 address deadlineStatus deadlineMode →
    LossSelectionGrants mapping base index candidate previous loaded →
    ∃ t, Fetched base s ([(atOffset base 32, some (sp + 56, 8), none),
      (atOffset base 34, none, none), (atOffset base 36, some (address, 8), none)] ++
      lossSelectTrace base candidate previous) t ∧
    t.regs.get? .PC = some (atOffset base (if (index + 1).toNat < 3 then 20 else 54)) ∧
    t.regs.get? .x19 = some (earlier candidate previous) ∧ t.regs.get? .x18 = some (index + 1) ∧
    t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
