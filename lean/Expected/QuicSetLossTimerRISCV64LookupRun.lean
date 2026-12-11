import Expected.QuicSetLossTimerRISCV64LookupPrepare
import Expected.QuicSetLossTimerRISCV64SpaceCall

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)
open Quic.Space.Registered Quic.Put24.Contract

def lookupCallIndex (probe : Bool) : Fin 4 := if probe then 1 else 0

structure LookupCallGrant (mapping : LinuxMapping) (base : Word) (probe : Bool) (s : RAMMachine) : Prop where
  site : SiteGrant mapping base s (lookupStart probe + 8)
  destination : Sail.BitVec.access (base - 4224) 0 = 0#1
  noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  stageCompressed : (currentlyEnabled .Ext_Zca).run (stageAt s base (lookupStart probe + 12)) =
    .ok true (stageAt s base (lookupStart probe + 12))

def LookupRunExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp physical index : Word) (s : RAMMachine) (probe : Bool)
    (load : Load .linuxRV) (leaf : Quic.Space.RISCV64.State),
    let off := lookupStart probe
    let moved := lookupMoved base probe s index
    let stored := lookupSaved base probe s index physical
    let input := lookupInput base probe s index sp physical
    let prepared := lookupPrepared base probe s index sp physical
    let call := lookupCallIndex probe
    s.regs.get? .PC = some (atOffset base off) →
    s.regs.get? .x2 = some sp →
    s.regs.get? .x18 = some index →
    SiteGrant mapping base s off →
    SiteGrant mapping base moved (off + 2) →
    SiteGrant mapping base stored (off + 4) →
    SiteGrant mapping base input (off + 6) →
    OrdinaryWordWrite (stageAt moved base (off + 4)) (sp + 48) physical →
    (sp + 48).toNat % 8 = 0 →
    LookupCallGrant mapping base probe prepared →
    load.actualEntry = base - 4224 →
    load.actualCall = atOffset base (off + 8) →
    leaf.machine = afterCall base prepared call →
    Quic.Space.RISCV64.Entry load leaf →
    mappedBytes leaf.context.mapping (sp + 48) 8 = index →
    ∃ t, Fetched base s (lookupSetupTrace base sp probe ++ [(atOffset base (off + 8), none, none)])
        leaf.machine ∧
      Quic.Space.RISCV64.registered.fetched load leaf
        (trace .linuxRV ⟨base - 4224, sp + 48, sp + 56, sp, atOffset base (off + 12)⟩) t ∧
      t.machine.regs.get? .PC = some (atOffset base (off + 12)) ∧
      t.machine.regs.get? .x10 = some 0 ∧
      t.machine.regs.get? .x2 = some sp ∧ t.machine.regs.get? .x9 = s.regs.get? .x9 ∧
      t.machine.regs.get? .x18 = some index ∧ t.machine.regs.get? .x19 = s.regs.get? .x19 ∧
      t.machine.mem = (patchWord (patchWord s physical index) leaf.context.p.physical (result index)).mem

end Quic.SetLossTimer.RISCV64
