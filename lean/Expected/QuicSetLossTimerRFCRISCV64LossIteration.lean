import Expected.QuicSetLossTimerRFCRISCV64LookupRun
import Expected.QuicSetLossTimerRFCRISCV64LossContinue

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.Space.Registered Quic.Put24.Contract

def lossIterationLeafTrace (base sp : Word) :=
  trace .linuxRV ⟨base - 5008, sp + 48, sp + 56, sp, atOffset base 32⟩

structure LossContinuationGrants (mapping : LinuxMapping) (base sp conn index previous phys : Word)
    (s : RAMMachine) (scratchStatus deadlineStatus : Word)
    (scratchMode deadlineMode : SATPMode) : Prop where
  scratchMap : Projects mapping s (sp + 56) phys
  scratchRead : ReadGrant mapping base s 32 34 (sp + 56) scratchStatus scratchMode
  addressAdd : SiteGrant mapping base (registerAt s base 34 .x10 (result index)) 34
  deadlineRead : ReadGrant mapping base
    (registerAt (registerAt s base 34 .x10 (result index)) base 36 .x10 (result index + conn))
    36 40 (result index + conn + 56) deadlineStatus deadlineMode
  select :
    let addressed := registerAt (registerAt s base 34 .x10 (result index)) base 36 .x10 (result index + conn)
    let candidate := mappedBytes mapping (result index + conn + 56) 8
    LossSelectionGrants mapping base index candidate previous (registerAt addressed base 40 .x5 candidate)

def LossIterationExpected : Prop :=
  ∀ (mapping followingMapping : LinuxMapping) (base sp scratchPhys conn index previous : Word)
    (s : RAMMachine) (load : Load .linuxRV) (leaf : Quic.Space.RISCV64.State)
    (scratchStatus deadlineStatus : Word) (scratchMode deadlineMode : SATPMode),
    let moved := lookupMoved base false s index
    let stored := lookupSaved base false s index scratchPhys
    let input := lookupInput base false s index sp scratchPhys
    let prepared := lookupPrepared base false s index sp scratchPhys
    let address := result index + conn + 56
    let candidate := mappedBytes followingMapping address 8
    s.regs.get? .PC = some (atOffset base 20) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some index → s.regs.get? .x19 = some previous →
    SiteGrant mapping base s 20 →
    SiteGrant mapping base moved 22 →
    SiteGrant mapping base stored 24 →
    SiteGrant mapping base input 26 →
    OrdinaryWordWrite (stageAt moved base 24) (sp + 48) scratchPhys →
    (sp + 48).toNat % 8 = 0 →
    LookupCallGrant mapping base false prepared →
    load.actualEntry = base - 5008 →
    load.actualCall = atOffset base 28 →
    leaf.machine = afterCall base prepared (lookupCallIndex false) →
    Quic.Space.RISCV64.Entry load leaf →
    mappedBytes leaf.context.mapping (sp + 48) 8 = index →
    (∀ returned, Quic.Space.RISCV64.registered.fetched load leaf (lossIterationLeafTrace base sp) returned →
      LossContinuationGrants followingMapping base sp conn index previous leaf.context.p.physical returned.machine
        scratchStatus deadlineStatus scratchMode deadlineMode) →
    ∃ returned t,
      Fetched base s (lookupSetupTrace base sp false ++ [(atOffset base 28, none, none)]) leaf.machine ∧
      SpaceRun load leaf (lossIterationLeafTrace base sp) returned ∧
      Fetched base returned.machine ([(atOffset base 32, some (sp + 56, 8), none),
        (atOffset base 34, none, none), (atOffset base 36, some (address, 8), none)] ++
        lossSelectTrace base candidate previous) t ∧
      t.regs.get? .PC = some (atOffset base (if (index + 1).toNat < 3 then 20 else 54)) ∧
      t.regs.get? .x19 = some (earlier candidate previous) ∧ t.regs.get? .x18 = some (index + 1) ∧
      t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧
      t.mem = (patchWord (patchWord s scratchPhys index) leaf.context.p.physical (result index)).mem

end Quic.SetLossTimer.RFC9002.RISCV64
