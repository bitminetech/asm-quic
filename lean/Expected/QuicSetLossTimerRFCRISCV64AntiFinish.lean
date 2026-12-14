import Expected.QuicSetLossTimerRFCRISCV64AntiRole

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def AntiFinishExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base candidate : Word) (s : RAMMachine),
    let finished := registerAt s base 324 .x19 candidate
    s.regs.get? .PC = some (atOffset base 322) →
    s.regs.get? .x5 = some candidate →
    SiteGrant mapping base s 322 →
    Fetched base s [(atOffset base 322, none, none)] finished ∧
      finished.regs.get? .PC = some (atOffset base 324) ∧
      finished.regs.get? .x19 = some candidate ∧
      finished.regs.get? .x2 = s.regs.get? .x2 ∧ finished.regs.get? .x9 = s.regs.get? .x9 ∧
      finished.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
