import Expected.QuicPhaseStartRISCV64

noncomputable section

namespace Quic.PhaseStart.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event countOffset smoothOffset varianceOffset delayOffset)

abbrev PTOContext := Quic.PTOPeriodUncapped.RISCV64.FullContext

/-- Ordinary Linux RAM grants for PTO. The protected footprint includes code,
translation structures, and read words, and excludes the result slot. -/
structure LeafRAM (p : Placement) (c : Call) where
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  senvcfg : c.initial.regs.get? .senvcfg = some 0#64
  menvcfg : c.initial.regs.get? .menvcfg = some 0#64
  stableRead : ∀ s, Frame p c s → StableOrdinaryRAM s (view p s) footprint scope
  stableWrite : ∀ s, Frame p c s → StableWordRAM s footprint
  fetchScope : ∀ i ∈ Quic.PTOPeriodUncapped.RISCV64.allOffsets,
    let a := Quic.PTOPeriodUncapped.RISCV64.relativeAddress (ptoBase c) i
    scope a 4 (.InstructionFetch ()) ∧ scope a 2 (.InstructionFetch ()) ∧
    scope (a + 2) 2 (.InstructionFetch ())
  fetch : ∀ s, Frame p c s → ∀ i ∈ Quic.PTOPeriodUncapped.RISCV64.allOffsets,
    InitialFetchGranules (view p s) s (Quic.PTOPeriodUncapped.RISCV64.relativeAddress (ptoBase c) i)
      (Quic.PTOPeriodUncapped.RISCV64.halfword i)
      (Quic.PTOPeriodUncapped.RISCV64.highHalf (view p s) (ptoBase c) i)
  packetSpace : scope (slot c 3) 8 (.Load .Data)
  connection : ∀ off ∈ [varianceOffset, smoothOffset, delayOffset, countOffset],
    scope (c.conn + off) 8 (.Load .Data)
  protect : ∀ i, i < 8 → ¬ footprint (p.physical (slot c 4) + BitVec.ofNat 64 i).toNat

def postPeriod (p : Placement) (c : Call) : Option Word :=
  (Quic.PTOPeriodUncapped.result (ptoInputs p c)).2

def throughCallMemory (p : Placement) (c : Call) : RAMMachine :=
  match postPeriod p c with
  | some period => patchWord (prefixMemory p c) (p.physical (slot c 4)) period
  | none => prefixMemory p c

/-- Exact retirement across the JAL and the nested leaf's return. -/
def ThroughCallExpected : Prop :=
  ∀ p c, Entry p c → LeafRAM p c →
    ∃ (ctx : PTOContext) (resumed : RAMMachine) (trace : List Event),
      Fetched c.base c.initial (prefixTrace c) ctx.p.entry ∧
      Quic.PTOPeriodUncapped.RISCV64.FetchedFull (ptoBase c) ctx.p.entry
        (Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx) resumed ∧
      ctx.p.base = ptoBase c ∧ ctx.p.target = continuation c ∧
      Quic.PTOPeriodUncapped.RISCV64.inputs ctx.toContext = ptoInputs p c ∧
      trace = prefixTrace c ++ Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx ∧ trace.length ≤ 41 ∧
      resumed.regs.get? .PC = some (continuation c) ∧ resumed.regs.get? .x2 = some (frameBase c) ∧
      resumed.regs.get? .x10 = some (Quic.PTOPeriodUncapped.result (ptoInputs p c)).1 ∧
      resumed.mem = (throughCallMemory p c).mem ∧ Frame p c resumed

end Quic.PhaseStart.RISCV64
