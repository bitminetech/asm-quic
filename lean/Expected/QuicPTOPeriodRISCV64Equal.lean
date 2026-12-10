import Expected.QuicPTOPeriodLinked
import Expected.QuicPTOPeriodRISCV64Invalid
import Expected.QuicPTOPeriodRISCV64Variance
import Expected.QuicPTOPeriodRISCV64Remaining

noncomputable section
namespace Quic.PTOPeriod.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fullTrace (c : FullContext) : List Event :=
  if 2 < (inputs c.toContext).space.toNat then expectedTrace c.toContext
  else if (inputs c.toContext).variance >>> (62 : Nat) ≠ 0 then varianceTrace c
  else remainingTrace c

def CoreExpected : Prop :=
  ∀ (c : FullContext) (out : OutputRAM c),
    ∃ t, FetchedFull c.p.base c.p.entry (fullTrace c) t ∧ t.mem = storeReference c out ∧
      FullReturn c t ∧ (fullTrace c).length ≤ 30

def LinuxExpected : Prop :=
  Linked.LoadPreserved .linuxRV ∧
    ∀ (call : Linked.Invocation .linuxRV) (c : FullContext) (out : OutputRAM c),
      c.p.base = call.actualEntry → c.p.target = call.continuation →
      ∃ t, FetchedFull c.p.base c.p.entry (fullTrace c) t ∧ t.mem = storeReference c out ∧
        FullReturn c t ∧ t.regs.get? .PC = some call.continuation ∧ (fullTrace c).length ≤ 30

end Quic.PTOPeriod.RISCV64
