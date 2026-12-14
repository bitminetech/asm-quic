import Expected.QuicSetLossTimerRFCRISCV64LossSelect
import Expected.QuicSetLossTimerRFCRISCV64DataRead
import Expected.QuicSpaceContract

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

structure ReadGrant (mapping : LinuxMapping) (base : Word) (s : RAMMachine)
    (site next : Nat) (address : Word) (status : Word) (mode : SATPMode) : Prop where
  fetch : SiteGrant mapping base s site
  noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  effective : (transform_effective_address (.Virtaddr address) (.Load .Data)).run
    (stageAt s base next) = .ok (.Virtaddr address) (stageAt s base next)
  mstatus : (stageAt s base next).regs.get? .mstatus = some status
  unprivileged : _get_Mstatus_MPRV status = 0#1
  user : (stageAt s base next).regs.get? .cur_privilege = some .User
  translated : (translationMode .User).run (stageAt s base next) =
    .ok mode (stageAt s base next)
  ram : OrdinaryRead mapping (stageAt s base next) address 8 (.Load .Data)
  aligned : address.toNat % 8 = 0

def LookupReadExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn index : Word) (s : RAMMachine)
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
    mappedBytes mapping (sp + 56) 8 = offset →
    ReadGrant mapping base s 32 34 (sp + 56) scratchStatus scratchMode →
    SiteGrant mapping base readResult 34 →
    ReadGrant mapping base addressed 36 40 address deadlineStatus deadlineMode →
    Fetched base s [(atOffset base 32, some (sp + 56, 8), none),
      (atOffset base 34, none, none), (atOffset base 36, some (address, 8), none)] loaded ∧
    loaded.regs.get? .PC = some (atOffset base 40) ∧
    loaded.regs.get? .x5 = some candidate ∧
    loaded.regs.get? .x2 = some sp ∧ loaded.regs.get? .x9 = some conn ∧
    loaded.regs.get? .x18 = s.regs.get? .x18 ∧ loaded.regs.get? .x19 = s.regs.get? .x19 ∧
    loaded.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
