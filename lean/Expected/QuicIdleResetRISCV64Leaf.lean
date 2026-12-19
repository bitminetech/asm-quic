import Expected.QuicIdleResetRISCV64Call
import Expected.QuicPTOPeriodUncappedRISCV64Equal

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event apart extent connectionSize smoothOffset varianceOffset delayOffset countOffset)

abbrev PTOContext := Quic.PTOPeriodUncapped.RISCV64.FullContext

def recoveryOffsets : List Word := [varianceOffset,smoothOffset,delayOffset,countOffset]

/-- The caller's space word becomes read-only for the nested invocation. -/
def leafFootprint (c : Invocation) (i : Nat) : Prop :=
  c.footprint i ∨ ∃ j < 8, (address (c.physical (slot c 5)) j).toNat = i

structure LeafRAM (c : Invocation) where
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  senvcfg : c.initial.regs.get? .senvcfg = some 0#64
  menvcfg : c.initial.regs.get? .menvcfg = some 0#64
  connExtent : extent c.conn connectionSize
  connCode : apart c.conn connectionSize (ptoBase c) 100
  connSpace : apart c.conn connectionSize (slot c 5) 8
  connOutput : apart c.conn connectionSize (slot c 6) 8
  outputCode : apart (ptoBase c) 100 (slot c 6) 8
  ptoLow : 736 ≤ c.base.toNat
  stableRead : ∀ s, Frame c s → StableOrdinaryRAM s (liveMap c s) (leafFootprint c) scope
  stableWrite : ∀ s, Frame c s → StableWordRAM s (leafFootprint c)
  fetchScope : ∀ i ∈ Quic.PTOPeriodUncapped.RISCV64.allOffsets,
    let a := address (ptoBase c) i
    scope a 4 (.InstructionFetch ()) ∧ scope a 2 (.InstructionFetch ()) ∧
      scope (a + 2) 2 (.InstructionFetch ())
  fetch : ∀ s, Frame c s → ∀ i ∈ Quic.PTOPeriodUncapped.RISCV64.allOffsets,
    InitialFetchGranules (liveMap c s) s (address (ptoBase c) i)
      (Quic.PTOPeriodUncapped.RISCV64.halfword i)
      (Quic.PTOPeriodUncapped.RISCV64.highHalf (liveMap c s) (ptoBase c) i)
  padding : ∀ s, Frame c s → mappedBytes (liveMap c s) (address (ptoBase c) 100) 2 = 0x0013
  packetSpace : scope (slot c 5) 8 (.Load .Data)
  connection : ∀ off ∈ recoveryOffsets, scope (c.conn + off) 8 (.Load .Data)

def ptoInputs (c : Invocation) : Quic.PTOPeriodUncapped.PublicWords :=
  ⟨2, (inputs c).smoothUs, (inputs c).varianceUs, (inputs c).ackDelayUs, (inputs c).ptoCount⟩

def ptoResult (c : Invocation) : Option Word := (Quic.PTOPeriodUncapped.result (ptoInputs c)).2

def calleeMemory (c : Invocation) (s : RAMMachine) : RAMMachine :=
  match ptoResult c with
  | some p => patchWord s (c.physical (slot c 6)) p
  | none => s

def LeafExpected : Prop :=
  ∀ c, Entry c → LeafRAM c → ∀ s prior, Frame c s → CalleeArgs c s →
    s.mem = (callMemory c prior).mem →
    ∃ ctx : PTOContext, ∃ t,
      ctx.p.entry = s ∧ ctx.p.base = ptoBase c ∧ ctx.p.target = continuation c ∧
      ctx.p.conn = c.conn ∧ ctx.p.spacePtr = slot c 5 ∧ ctx.p.outPtr = slot c 6 ∧
      Quic.PTOPeriodUncapped.RISCV64.inputs ctx.toContext = ptoInputs c ∧
      Quic.PTOPeriodUncapped.RISCV64.FetchedFull (ptoBase c) s
        (Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx) t ∧
      (Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx).length ≤ 30 ∧
      t.regs.get? .PC = some (continuation c) ∧
      t.regs.get? .x2 = some (frameBase c) ∧
      t.regs.get? .x10 = some (Quic.PTOPeriodUncapped.result (ptoInputs c)).1 ∧
      t.mem = (calleeMemory c s).mem ∧ Frame c t

end Quic.IdleReset.RISCV64
