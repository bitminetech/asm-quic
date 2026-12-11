import Expected.QuicCCAckedRFCContract
import Requirements.QuicCCAckedRFCRISCV64

noncomputable section
namespace Quic.CCAckedRFC.RISCV64

open LeanRV64D
open Quic.Put24.Contract Registered Quic.CCAcked
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure LoadedEntry (load : Load .linuxRV) (c : Context) : Prop where
  base : c.base = load.actualEntry
  fetchAlignment : c.base.toNat % 4 = 0
  linked : LinkedCall .linuxRV load (fun a => (mappedBytes c.body.map a 1).truncate 8) c.body.p.cc
  returnAddress : c.body.p.target = returnPC load

def Executions (P : Load .linuxRV → Context → RAMMachine → Prop) : Prop :=
  ∀ load c t, LoadedEntry load c → Fetched c.base c.entry (expectedTrace c) t → NormalReturn c t →
    t.mem = referenceMemory c → P load c t

def PublicAgreement (a b : Context) : Prop :=
  a.base = b.base ∧ a.body.p.base = b.body.p.base ∧
  a.body.p.cc = b.body.p.cc ∧ a.body.p.sentPtr = b.body.p.sentPtr ∧ a.body.p.sizePtr = b.body.p.sizePtr ∧
  CCAcked.RISCV64.before a.body = CCAcked.RISCV64.before b.body ∧
  CCAcked.RISCV64.sentWord a.body = CCAcked.RISCV64.sentWord b.body ∧
  CCAcked.RISCV64.ackedSize a.body = CCAcked.RISCV64.ackedSize b.body ∧
  a.flagPtr = b.flagPtr ∧ underused a = underused b

def PublicTrace : Prop := ∀ a b, PublicAgreement a b → expectedTrace a = expectedTrace b

def PublicDuration : Prop := ∀ a b, PublicAgreement a b →
  ∀ retireCost eventCost, duration retireCost eventCost (expectedTrace a) =
    duration retireCost eventCost (expectedTrace b)

def LoadedContract : Prop := ∀ load c, LoadedEntry load c →
  ∃ t, Fetched c.base c.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
    NormalReturn c t ∧ t.regs.get? .PC = some (returnPC load) ∧ (expectedTrace c).length ≤ 642

def linkedRequirements : Baseline.Requirements :=
  { equalRequirements with
    sufficientCapacity := Executions fun _ c t => t.regs.get? .x10 = some (transition (CCAcked.RISCV64.before c.body) (CCAcked.RISCV64.sentWord c.body) (CCAcked.RISCV64.ackedSize c.body) (underused c)).status
    rollback := Executions fun _ c t => underused c ≠ 0 ∨ updatesWindow (CCAcked.RISCV64.before c.body) (CCAcked.RISCV64.sentWord c.body) (CCAcked.RISCV64.ackedSize c.body) = false → t.mem = c.entry.mem
    commitPropagation := Executions fun _ c t => t.regs.get? .x10 = some (transition (CCAcked.RISCV64.before c.body) (CCAcked.RISCV64.sentWord c.body) (CCAcked.RISCV64.ackedSize c.body) (underused c)).status
    publicControlAndAddresses := PublicTrace
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration
    callingConvention := LoadPreserved .linuxRV ∧ LoadedContract ∧
      Executions fun load _ t => t.regs.get? .PC = some (returnPC load) }

def LinuxExpected : Prop := Baseline.Equal linkedRequirements

end Quic.CCAckedRFC.RISCV64
