import Expected.QuicCCLostContract
import Requirements.QuicCCLostRISCV64

noncomputable section
namespace Quic.CCLost.RISCV64

open LeanRV64D
open Quic.Put24.Contract Registered
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure LoadedEntry (load : Load .linuxRV) (c : Context) : Prop where
  base : c.p.base = load.actualEntry
  fetchAlignment : c.p.base.toNat % 4 = 0
  paddedCode : (Baseline.Region.mk c.p.base (bytes.length + terminalPadding.length)).Valid
  paddedFrame : Apart c.p.conn connectionSize c.p.base (bytes.length + terminalPadding.length)
  terminalBytes : ∀ i (hi : i < terminalPadding.length),
    mappedBytes c.map (relativeAddress c.p.base (bytes.length + i)) 1 =
      BitVec.ofNat 64 terminalPadding[i].toNat
  linked : LinkedCall .linuxRV load (fun a => (mappedBytes c.map a 1).truncate 8) c.p.conn
  returnAddress : c.p.target = returnPC load

def Executions (P : Load .linuxRV → Context → RAMMachine → Prop) : Prop :=
  ∀ load c t, LoadedEntry load c → Fetched c.p.base c.p.entry (expectedTrace c) t → NormalReturn c t →
    t.mem = referenceMemory c → P load c t

def PublicAgreement (a b : Context) : Prop :=
  a.p.base = b.p.base ∧ a.p.conn = b.p.conn ∧ a.p.sentPtr = b.p.sentPtr ∧ a.p.nowPtr = b.p.nowPtr ∧
  PublicDecisions (before a) (before b) (sentWord a) (sentWord b)

def PublicTrace : Prop := ∀ a b, PublicAgreement a b → expectedTrace a = expectedTrace b

def PublicDuration : Prop := ∀ a b, PublicAgreement a b →
  ∀ retireCost eventCost, duration retireCost eventCost (expectedTrace a) =
    duration retireCost eventCost (expectedTrace b)

def linkedRequirements : Baseline.Requirements :=
  { equalRequirements with
    sufficientCapacity := Executions fun _ _ t => t.regs.get? .x10 = some status
    rollback := Executions fun _ c t => ¬ newEpoch (before c) (sentWord c) → t.mem = c.p.entry.mem
    commitPropagation := Executions fun _ _ t => t.regs.get? .x10 = some status
    publicControlAndAddresses := PublicTrace
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration
    callingConvention := LoadPreserved .linuxRV ∧ Contract ∧
      Executions fun load _ t => t.regs.get? .PC = some (returnPC load) }

def LinuxExpected : Prop := Baseline.Equal linkedRequirements

end Quic.CCLost.RISCV64
