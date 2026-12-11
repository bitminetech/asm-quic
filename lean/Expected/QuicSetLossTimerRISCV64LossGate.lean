import Expected.QuicSetLossTimerRISCV64LookupRead

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def branchAt (s : RAMMachine) (base : Word) (fallthrough target : Nat) (take : Bool) : RAMMachine :=
  if take then setPC (stageAt (stageAt s base fallthrough) base target) base target
  else setPC (stageAt s base fallthrough) base fallthrough

def lossGateTrace (base conn loss state : Word) : List Event :=
  [(atOffset base 54, none, none), (atOffset base 56, none, none)] ++
    if loss ≠ unset then [] else
      [(atOffset base 60, some (conn + 8, 8), none),
       (atOffset base 64, none, none), (atOffset base 66, none, none)] ++
      if 3 ≤ state.toNat then [] else [(atOffset base 70, none, none)]

def LossGateExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn loss : Word) (s : RAMMachine)
    (status : Word) (mode : SATPMode),
    let state := mappedBytes mapping (conn + 8) 8
    let compared := registerAt s base 56 .x5 unset
    let ranLossGate := branchAt compared base 60 240 (decide (loss ≠ unset))
    let readState := registerAt ranLossGate base 64 .x5 state
    let limit := registerAt readState base 66 .x6 3
    let ranStateGate := branchAt limit base 70 240 (decide (3 ≤ state.toNat))
    s.regs.get? .PC = some (atOffset base 54) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x19 = some loss →
    SiteGrant mapping base s 54 →
    BranchGrant mapping base compared 56 240 →
    (loss = unset → ReadGrant mapping base ranLossGate 60 64 (conn + 8) status mode) →
    (loss = unset → SiteGrant mapping base readState 64) →
    (loss = unset → BranchGrant mapping base limit 66 240) →
    (loss = unset → state.toNat < 3 → SiteGrant mapping base ranStateGate 70) →
    ∃ t, Fetched base s (lossGateTrace base conn loss state) t ∧
      t.regs.get? .PC = some (atOffset base (if loss ≠ unset ∨ 3 ≤ state.toNat then 240 else 72)) ∧
      t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧ t.regs.get? .x19 = some loss ∧
      (loss = unset → state.toNat < 3 → t.regs.get? .x18 = some 0) ∧ t.mem = s.mem

end Quic.SetLossTimer.RISCV64
