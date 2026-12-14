import Expected.QuicSetLossTimerRFCRISCV64CreditSteps
import Expected.QuicSetLossTimerRFCRISCV64CreditComparison
import Expected.QuicSetLossTimerRFCRISCV64ProbeGate

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def creditRunTrace (base conn received sent : Word) : List Event :=
  [(atOffset base 90, none, none), (atOffset base 94, some (conn + 0x930, 8), none),
    (atOffset base 98, none, none), (atOffset base 100, none, none),
    (atOffset base 104, none, none), (atOffset base 108, none, none),
    (atOffset base 112, some (conn + 0x938, 8), none), (atOffset base 116, none, none),
    (atOffset base 120, none, none), (atOffset base 124, none, none)] ++
  if (highProduct received).toNat < (creditCarry sent).toNat then [] else
    [(atOffset base 128, none, none)] ++
    if highProduct received ≠ creditCarry sent then [] else [(atOffset base 132, none, none)]

def CreditRunExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn rxStatus txStatus : Word)
    (rxMode txMode : SATPMode) (s : RAMMachine),
    let rx := mappedBytes mapping (conn + 0x930) 8
    let tx := mappedBytes mapping (conn + 0x938) 8
    let need := tx + 1200
    let hi := highProduct rx
    let lo := lowProduct rx
    let carry := creditCarry tx
    let blocked := 3 * rx.toNat < tx.toNat + datagramSize
    let pointer := conn + 2047
    let rxAddr := registerAt s base 94 .x31 pointer
    let rxRead := registerAt rxAddr base 98 .x5 rx
    let factor := registerAt rxRead base 100 .x6 3
    let lower := registerAt factor base 104 .x7 lo
    let upper := registerAt lower base 108 .x28 hi
    let txAddr := registerAt upper base 112 .x31 pointer
    let txRead := registerAt txAddr base 116 .x5 tx
    let added := registerAt txRead base 120 .x6 need
    let carried := registerAt added base 124 .x29 carry
    let highLt := hi.toNat < carry.toNat
    let highNe := hi ≠ carry
    let lowLt := lo.toNat < need.toNat
    let firstBranch := branchAt carried base 128 324 (decide highLt)
    let secondBranch := branchAt firstBranch base 132 136 (decide highNe)
    let thirdBranch := branchAt secondBranch base 136 324 (decide lowLt)
    let t := if highLt then firstBranch else if highNe then secondBranch else thirdBranch
    s.regs.get? .PC = some (atOffset base 90) →
    s.regs.get? .x9 = some conn →
    MaskGrant mapping base s 90 →
    ReadGrant mapping base rxAddr 94 98 (conn + 0x930) rxStatus rxMode →
    SiteGrant mapping base rxRead 98 →
    MaskGrant mapping base factor 100 →
    (currentlyEnabled .Ext_M).run factor = .ok true factor →
    (currentlyEnabled .Ext_Zmmul).run factor = .ok true factor →
    MaskGrant mapping base lower 104 →
    (currentlyEnabled .Ext_M).run lower = .ok true lower →
    (currentlyEnabled .Ext_Zmmul).run lower = .ok true lower →
    MaskGrant mapping base upper 108 →
    ReadGrant mapping base txAddr 112 116 (conn + 0x938) txStatus txMode →
    MaskGrant mapping base txRead 116 →
    MaskGrant mapping base added 120 →
    BranchGrant mapping base carried 124 324 →
    (¬highLt → BranchGrant mapping base firstBranch 128 136) →
    (¬highLt → ¬highNe → BranchGrant mapping base secondBranch 132 324) →
    Fetched base s (creditRunTrace base conn rx tx) t ∧
      t.regs.get? .PC = some (atOffset base (if blocked then 324 else 136)) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x9 = some conn ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧
      t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
