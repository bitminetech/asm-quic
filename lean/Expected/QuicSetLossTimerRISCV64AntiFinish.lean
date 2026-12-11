import Expected.QuicSetLossTimerRISCV64AntiGate

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def AntiFinishExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base candidate : Word) (s : RAMMachine),
    let finished := registerAt s base 240 .x19 candidate
    s.regs.get? .PC = some (atOffset base 238) →
    s.regs.get? .x5 = some candidate →
    SiteGrant mapping base s 238 →
    Fetched base s [(atOffset base 238, none, none)] finished ∧
      finished.regs.get? .PC = some (atOffset base 240) ∧
      finished.regs.get? .x19 = some candidate ∧
      finished.regs.get? .x2 = s.regs.get? .x2 ∧ finished.regs.get? .x9 = s.regs.get? .x9 ∧
      finished.mem = s.mem

end Quic.SetLossTimer.RISCV64
