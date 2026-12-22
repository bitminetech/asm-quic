import Expected.QuicPhaseStartRISCV64Suffix
import Expected.QuicMaybeKeyUpdateRISCV64Entry

noncomputable section

namespace Quic.PhaseStart.RISCV64
open Quic.CloseTimer (checkedDeadline checkedAdd)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)


def LeafPublic (p : Placement) (c : Call) (ctx : PTOContext) :=
  Quic.PTOPeriodUncapped.RISCV64.inputs ctx.toContext = ptoInputs p c ∧
    ctx.p.base = ptoBase c ∧ ctx.p.conn = c.conn ∧ ctx.p.spacePtr = slot c 3 ∧
    ctx.p.outPtr = slot c 4 ∧ ctx.p.target = continuation c

def Runs (p : Placement) (c : Call) (final : RAMMachine) (log : List Event) :=
  ∃ (ctx : PTOContext) (resumed : RAMMachine), LeafPublic p c ctx ∧
      Fetched c.base c.initial (prefixTrace c) ctx.p.entry ∧
      Quic.PTOPeriodUncapped.RISCV64.FetchedFull (ptoBase c) ctx.p.entry (Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx) resumed ∧
      Fetched c.base resumed (suffixTrace p c) final ∧ Frame p c final ∧
      final.regs.get? .PC = some c.returnPC ∧ final.regs.get? .x1 = some c.returnPC ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0 ∧
      final.mem = (expectedMemory p c).mem ∧
      log = (prefixTrace c ++ Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx ++ suffixTrace p c) ∧ log.length ≤ 66

end Quic.PhaseStart.RISCV64
