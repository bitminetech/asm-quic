import Expected.QuicSetLossTimerRISCV64LookupRead

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def ProbeReadExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn index : Word) (s : RAMMachine)
    (scratchStatus flightStatus : Word) (scratchMode flightMode : SATPMode),
    let offset := Quic.Space.Registered.result index
    let readResult := registerAt s base 86 .x10 offset
    let space := offset + conn
    let added := registerAt readResult base 88 .x10 space
    let addressed := registerAt added base 90 .x20 space
    let address := space + 488
    let flight := mappedBytes mapping address 8
    let loaded := registerAt addressed base 94 .x5 flight
    s.regs.get? .PC = some (atOffset base 84) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    mappedBytes mapping (sp + 56) 8 = offset →
    ReadGrant mapping base s 84 86 (sp + 56) scratchStatus scratchMode →
    SiteGrant mapping base readResult 86 →
    SiteGrant mapping base added 88 →
    ReadGrant mapping base addressed 90 94 address flightStatus flightMode →
    Fetched base s [(atOffset base 84, some (sp + 56, 8), none),
      (atOffset base 86, none, none), (atOffset base 88, none, none),
      (atOffset base 90, some (address, 8), none)] loaded ∧
    loaded.regs.get? .PC = some (atOffset base 94) ∧
    loaded.regs.get? .x5 = some flight ∧ loaded.regs.get? .x20 = some space ∧
    loaded.regs.get? .x2 = some sp ∧ loaded.regs.get? .x9 = some conn ∧
    loaded.regs.get? .x18 = s.regs.get? .x18 ∧ loaded.regs.get? .x19 = s.regs.get? .x19 ∧
    loaded.mem = s.mem

end Quic.SetLossTimer.RISCV64
