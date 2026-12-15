import Expected.QuicSetLossTimerRFCRISCV64CreditPrefix
import Expected.QuicSetLossTimerRFCRISCV64CreditRun

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def CreditPrefixGrants (mapping : LinuxMapping) (base conn roleStatus flagsStatus : Word)
    (roleMode flagsMode : SATPMode) (s : RAMMachine) : Prop :=
    let role := mappedBytes mapping (conn + 16) 8
    let flags := mappedBytes mapping (conn + 72) 8
    let roleRead := registerAt s base 74 .x5 role
    let roleGate := branchAt roleRead base 78 136 (decide (role = 0))
    let flagsRead := registerAt roleGate base 82 .x5 flags
    let masked := registerAt flagsRead base 86 .x5 (flags &&& 32)
    ReadGrant mapping base s 70 74 (conn + 16) roleStatus roleMode ∧
    BranchGrant mapping base roleRead 74 136 ∧
    (role ≠ 0 → ReadGrant mapping base roleGate 78 82 (conn + 72) flagsStatus flagsMode) ∧
    (role ≠ 0 → MaskGrant mapping base flagsRead 82) ∧
    (role ≠ 0 → BranchGrant mapping base masked 86 136)

def CreditBodyGrants (mapping : LinuxMapping) (base conn rxStatus txStatus : Word)
    (rxMode txMode : SATPMode) (s : RAMMachine) : Prop :=
    let rx := mappedBytes mapping (conn + 0x930) 8
    let tx := mappedBytes mapping (conn + 0x938) 8
    let need := tx + 1200
    let hi := highProduct rx
    let lo := lowProduct rx
    let carry := creditCarry tx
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
    let firstBranch := branchAt carried base 128 324 (decide highLt)
    let secondBranch := branchAt firstBranch base 132 136 (decide highNe)
    MaskGrant mapping base s 90 ∧
    ReadGrant mapping base rxAddr 94 98 (conn + 0x930) rxStatus rxMode ∧
    SiteGrant mapping base rxRead 98 ∧
    MaskGrant mapping base factor 100 ∧
    (currentlyEnabled .Ext_M).run factor = .ok true factor ∧
    (currentlyEnabled .Ext_Zmmul).run factor = .ok true factor ∧
    MaskGrant mapping base lower 104 ∧
    (currentlyEnabled .Ext_M).run lower = .ok true lower ∧
    (currentlyEnabled .Ext_Zmmul).run lower = .ok true lower ∧
    MaskGrant mapping base upper 108 ∧
    ReadGrant mapping base txAddr 112 116 (conn + 0x938) txStatus txMode ∧
    MaskGrant mapping base txRead 116 ∧
    MaskGrant mapping base added 120 ∧
    BranchGrant mapping base carried 124 324 ∧
    (¬highLt → BranchGrant mapping base firstBranch 128 136) ∧
    (¬highLt → ¬highNe → BranchGrant mapping base secondBranch 132 324)

def creditTrace (base conn : Word) (i : Inputs) : List Event :=
  creditPrefixTrace base conn i.recovery.role ++
    if i.recovery.role = 0 ∨ i.recovery.flags.getLsbD 5 then []
    else creditRunTrace base conn i.received i.transmitted

structure CreditAccess (base conn : Word) (i : Inputs) (s : RAMMachine) where
  mapping : LinuxMapping
  roleStatus : Word
  flagsStatus : Word
  rxStatus : Word
  txStatus : Word
  roleMode : SATPMode
  flagsMode : SATPMode
  rxMode : SATPMode
  txMode : SATPMode
  roleVisible : mappedBytes mapping (conn + 16) 8 = i.recovery.role
  flagsVisible : mappedBytes mapping (conn + 72) 8 = i.recovery.flags
  rxVisible : mappedBytes mapping (conn + 0x930) 8 = i.received
  txVisible : mappedBytes mapping (conn + 0x938) 8 = i.transmitted
  prefixGrant : CreditPrefixGrants mapping base conn roleStatus flagsStatus roleMode flagsMode s
  serverGrant : ∀ t, ¬ (i.recovery.role = 0 ∨ i.recovery.flags.getLsbD 5) →
    Fetched base s (creditPrefixTrace base conn i.recovery.role) t →
    CreditBodyGrants mapping base conn rxStatus txStatus rxMode txMode t

def AmplificationExpected : Prop :=
  ∀ (base conn : Word) (i : Inputs) (s : RAMMachine),
    s.regs.get? .PC = some (atOffset base 70) →
    s.regs.get? .x9 = some conn →
    CreditAccess base conn i s →
    ∃ t, Fetched base s (creditTrace base conn i) t ∧
      t.regs.get? .PC = some (atOffset base (if amplificationBlocked i then 324 else 136)) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x9 = some conn ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧
      t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
