import Expected.QuicCCAckedContract
import Requirements.QuicCCAckedRISCV64

noncomputable section
namespace Quic.CCAcked.RISCV64

open LeanRV64D
open Quic.Put24.Contract Registered
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure LoadedEntry (load : Load .linuxRV) (c : Context) : Prop where
  base : c.p.base = load.actualEntry
  fetchAlignment : c.p.base.toNat % 4 = 0
  linked : LinkedCall .linuxRV load (fun a => (mappedBytes c.map a 1).truncate 8) c.p.cc
  returnAddress : c.p.target = returnPC load

def Executions (P : Load .linuxRV → Context → RAMMachine → Prop) : Prop :=
  ∀ load c t, LoadedEntry load c → Fetched c.p.base c.p.entry (expectedTrace c) t → NormalReturn c t →
    t.mem = referenceMemory c → P load c t

def PublicAgreement (a b : Context) : Prop :=
  a.p.base = b.p.base ∧ a.p.cc = b.p.cc ∧ a.p.sentPtr = b.p.sentPtr ∧ a.p.sizePtr = b.p.sizePtr ∧
  before a = before b ∧ sentWord a = sentWord b ∧ ackedSize a = ackedSize b

def PublicTrace : Prop := ∀ a b, PublicAgreement a b → expectedTrace a = expectedTrace b

def PublicDuration : Prop := ∀ a b, PublicAgreement a b →
  ∀ retireCost eventCost, duration retireCost eventCost (expectedTrace a) =
    duration retireCost eventCost (expectedTrace b)

def LoadedContract : Prop := ∀ load c, LoadedEntry load c →
  ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
    NormalReturn c t ∧ t.regs.get? .PC = some (returnPC load) ∧ (expectedTrace c).length ≤ 640

def linkedRequirements : Baseline.Requirements :=
  { equalRequirements with
    sufficientCapacity := Executions fun _ c t => t.regs.get? .x10 = some (transition (before c) (sentWord c) (ackedSize c)).status
    rollback := Executions fun _ c t => updatesWindow (before c) (sentWord c) (ackedSize c) = false → t.mem = c.p.entry.mem
    commitPropagation := Executions fun _ c t => t.regs.get? .x10 = some (transition (before c) (sentWord c) (ackedSize c)).status
    publicControlAndAddresses := PublicTrace
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration
    callingConvention := LoadPreserved .linuxRV ∧ LoadedContract ∧
      Executions fun load _ t => t.regs.get? .PC = some (returnPC load) }

def LinuxExpected : Prop := Baseline.Equal linkedRequirements

end Quic.CCAcked.RISCV64
