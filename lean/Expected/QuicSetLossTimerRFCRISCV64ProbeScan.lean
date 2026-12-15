import Requirements.QuicSetLossTimerRFC9002
import Expected.QuicSetLossTimerRFCRISCV64ProbeIteration

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriod (Word)

def probeMinimum (r : Recovery) : Word :=
  earlier (flightDeadline r .application)
    (earlier (flightDeadline r .handshake) (flightDeadline r .initial))

def ProbeScanExpected : Prop :=
  ∀ (base sp conn clock : Word) (r : Recovery) (s : RAMMachine),
    let first := flightDeadline r .initial
    let minimum := earlier (flightDeadline r .handshake) first
    s.regs.get? .PC = some (atOffset base 138) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some 0 → s.regs.get? .x19 = some unset →
    ∀ start : ProbeIterationEntry base sp conn clock unset s r .initial,
    (∀ u, ProbeIterationFetched base sp conn clock unset s u r .initial start →
      Nonempty (ProbeIterationEntry base sp conn clock first u r .handshake)) →
    (∀ u v (next : ProbeIterationEntry base sp conn clock first u r .handshake),
      ProbeIterationFetched base sp conn clock unset s u r .initial start →
      ProbeIterationFetched base sp conn clock first u v r .handshake next →
      Nonempty (ProbeIterationEntry base sp conn clock minimum v r .application)) →
    ∃ u v t, ∃ next : ProbeIterationEntry base sp conn clock first u r .handshake,
      ∃ last : ProbeIterationEntry base sp conn clock minimum v r .application,
      ProbeIterationFetched base sp conn clock unset s u r .initial start ∧
      ProbeIterationFetched base sp conn clock first u v r .handshake next ∧
      ProbeIterationFetched base sp conn clock minimum v t r .application last ∧
      t.regs.get? .PC = some (atOffset base 236) ∧
      t.regs.get? .x19 = some (probeMinimum r) ∧
      t.regs.get? .x18 = some 3 ∧ t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn

end Quic.SetLossTimer.RFC9002.RISCV64
