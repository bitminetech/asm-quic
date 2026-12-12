import Proofs.QuicLowSRISCV64Subtract

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

noncomputable section
namespace Quic.LowS.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def subSetupEvents (p : Public) : List Access := [event p.entry 132, event p.entry 136]

theorem subSetup {l s t} (h : Loaded l s)
    (f : ProtectedFrame fullRAM s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 132))
    (buf : t.regs.get? .x10 = some s.buffer)
    (table : t.regs.get? .x11 = some (address l.actualEntry orderOffset)) :
    ∃ u, Executes (subSetupEvents (key l s)) t u ∧
      AtSubtract l s u 31 false ∧ u.mem = t.mem := by
  let p1 := address l.actualEntry 136
  let p2 := address l.actualEntry 140
  let t1 := advance t .x12 31 p1
  let t2 := advance t1 .x15 0 p2
  have f1 : ProtectedFrame fullRAM s.machine t1 := writeFrame f .x12 31 _
  have f2 : ProtectedFrame fullRAM s.machine t2 := writeFrame f1 .x15 0 _
  have r1 : Executes [event l.actualEntry 132] t t1 :=
    stepAdd h UsedReg.x12 ⟨f.1, fun p _ => f.2 p trivial⟩
      (by decide) pc rfl 0 (readZero _)
  have r2 : Executes [event l.actualEntry 136] t1 t2 :=
    stepAdd h UsedReg.x15 ⟨f1.1, fun p _ => f1.2 p trivial⟩
      (by decide) (atAdvance _ _ _ _) rfl 0 (readZero _)
  have preserve {q : Register} {v : RegisterType q} (n : q ≠ .nextPC) (p : q ≠ .PC)
      (d12 : q ≠ .x12) (d15 : q ≠ .x15) (r : t.regs.get? q = some v) :
      t2.regs.get? q = some v :=
    (regAdvanceOther (r := .x15) t1 0 p2 n p d15).trans
      ((regAdvanceOther (r := .x12) t 31 p1 n p d12).trans r)
  refine ⟨t2, r1.append r2, ⟨atAdvance _ _ _ _, ?_, ?_, ?_, ?_, ?_, initialUnread s t2 f2⟩, rfl⟩
  · exact preserve (by decide) (by decide) (by decide) (by decide) buf
  · exact preserve (by decide) (by decide) (by decide) (by decide) table
  · exact (regAdvanceOther (r := .x15) (q := .x12) t1 0 p2 (by decide) (by decide) (by decide)).trans
      (regAdvanceSame (r := .x12) t 31 p1 (by decide))
  · exact regAdvanceSame (r := .x15) t1 0 p2 (by decide)
  · exact ⟨f2.1, fun p _ => f2.2 p trivial⟩

def finishSite (ok : Bool) : Nat := if ok then 180 else 188

def finishStatus (ok : Bool) : Address := if ok then 0 else 2

def finishEvents (p : Public) (ok : Bool) : List Access :=
  [event p.entry (finishSite ok), event p.entry (finishSite ok + 4)]

theorem finishRun {l s t} (h : Loaded l s) (ok : Bool)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry (finishSite ok))) :
    ∃ u, Executes (finishEvents (key l s) ok) t u ∧
      u.regs.get? .PC = some (callReturn l) ∧
      u.regs.get? .x10 = some (finishStatus ok) ∧
      u.mem = t.mem ∧ ProtectedFrame s.footprint s.machine u := by
  let a := address l.actualEntry (finishSite ok + 4)
  let d := finishStatus ok
  let t1 := advance t .x10 d a
  let u := setPCs t1 (callReturn l)
  have f1 : ProtectedFrame s.footprint s.machine t1 := writeFrame f UsedReg.x10 _ _
  have add : Executes [event l.actualEntry (finishSite ok)] t t1 :=
    by cases ok <;> exact stepAdd h UsedReg.x10 f (by decide) pc rfl 0 (readZero _)
  have ret : Executes [event l.actualEntry (finishSite ok + 4)] t1 u :=
    stepReturn h (by cases ok <;> decide) f1 (atAdvance _ _ _ _)
  exact ⟨u, add.append ret, atSetPCs _ _,
    (regSetPCs t1 _ .x10 (by decide) (by decide)).trans
      (regAdvanceSame (r := .x10) t d a (by decide)),
    rfl, frame_trans f1 (frameSetPCs _ _ _)⟩

end Quic.LowS.RISCV64
