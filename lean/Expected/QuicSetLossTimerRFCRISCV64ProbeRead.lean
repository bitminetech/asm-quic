import Expected.QuicSetLossTimerRFCRISCV64LookupRead

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def ProbeReadExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn index : Word) (s : RAMMachine)
    (scratchStatus flightStatus : Word) (scratchMode flightMode : SATPMode),
    let offset := Quic.Space.Registered.result index
    let readResult := registerAt s base 152 .x10 offset
    let space := offset + conn
    let added := registerAt readResult base 154 .x10 space
    let addressed := registerAt added base 156 .x20 space
    let address := space + 488
    let flight := mappedBytes mapping address 8
    let loaded := registerAt addressed base 160 .x5 flight
    s.regs.get? .PC = some (atOffset base 150) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    mappedBytes mapping (sp + 56) 8 = offset →
    ReadGrant mapping base s 150 152 (sp + 56) scratchStatus scratchMode →
    SiteGrant mapping base readResult 152 →
    SiteGrant mapping base added 154 →
    ReadGrant mapping base addressed 156 160 address flightStatus flightMode →
    Fetched base s [(atOffset base 150, some (sp + 56, 8), none),
      (atOffset base 152, none, none), (atOffset base 154, none, none),
      (atOffset base 156, some (address, 8), none)] loaded ∧
    loaded.regs.get? .PC = some (atOffset base 160) ∧
    loaded.regs.get? .x5 = some flight ∧ loaded.regs.get? .x20 = some space ∧
    loaded.regs.get? .x2 = some sp ∧ loaded.regs.get? .x9 = some conn ∧
    loaded.regs.get? .x18 = s.regs.get? .x18 ∧ loaded.regs.get? .x19 = s.regs.get? .x19 ∧
    loaded.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
