import Expected.QuicSetLossTimerRFCRISCV64ProbeIteration

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.Space.Registered Quic.Put24.Contract

def ProbePointerExpected : Prop :=
  ∀ (base sp conn clock previous : Word) (s : RAMMachine) (r : Recovery) (kind : Space),
    s.regs.get? .PC = some (atOffset base 138) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some kind.id → s.regs.get? .x19 = some previous →
    ∀ entry : ProbeIterationEntry base sp conn clock previous s r kind,
    ∃ t, ProbeIterationFetched base sp conn clock previous s t r kind entry ∧
      t.regs.get? .x20 = some (result kind.id + conn)

end Quic.SetLossTimer.RFC9002.RISCV64
