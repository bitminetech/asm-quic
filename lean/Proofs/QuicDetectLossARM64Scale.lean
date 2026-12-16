import Proofs.QuicDetectLossARM64DelayOps
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

def scaleTrace (p : Buffers) : List Event := [⟨p.entry+120,4,[]⟩,⟨p.entry+124,4,[]⟩]

theorem scale_run (e : Loaded l a) (h : Maximum a s) :
    ∃ t, Steps (buffers a).entry (scaleTrace (buffers a)) s t ∧
      Scaled a t (if (scaledW a.input.x).toNat < (maxW a.input.x).toNat then 128 else 136) := by
  let p := buffers a
  let top := maxW a.input.x
  let flags := (AddWithCarry64 top (top >>> 3) false).2
  let u := ((s.writeReg64 (.gpr 22) (scaledW a.input.x)).setPState flags).advancePC
  have step : scalar s 30 = u := by
    change (program 0).evalInst (.addSubShift .W64 .ADDS (.gpr 22) (.gpr 9) (.gpr 9) .LSR 3) s = _
    unfold u flags top scaledW
    rw [← h.rtt]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,reg,HeapFree.ARM64.reg,
      State.readReg,State.writeReg,noCarryAdd,State.writeReg64,State.advancePC,State.setPC,State.setPState]
  have pc : u.pc = p.entry+124 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have carry : u.pstate.c = decide ((scaledW a.input.x).toNat < top.toNat) := by
    apply Bool.eq_iff_iff.mpr
    rw [show u.pstate.c = _ from additionCarry top (top >>> 3),decide_eq_true_eq,decide_eq_true_eq]
    exact (wrapped top (top >>> 3)).symm
  have path : Steps p.entry (scaleTrace p) s (scalar u 31) := by
    apply scalarStep (s := s) ⟨30,by decide⟩ (h.toControl.image e) h.running h.pc trivial
    change Steps p.entry [observe p.entry 31 (scalar s 30)] (scalar s 30) _
    rw [step]
    exact scalarStep (s := u) ⟨31,by decide⟩ (h.toControl.image e) h.running pc trivial (.stop _)
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 22 _).read j = _
    simp [RegFile.read,RegFile.write,n22]
  change u.pstate.c = decide ((scaledW a.input.x).toNat < (maxW a.input.x).toNat) at carry
  by_cases high : (scaledW a.input.x).toNat < (maxW a.input.x).toNat
  · have eq : scalar u 31 = u.advancePC := by
      change (program 0).evalInst (.bCond .CC 12) u = _
      simp [Program.evalInst,execInstWithSvc,ConditionHolds,carry,high]
    rw [eq] at path
    rw [if_pos high]
    refine ⟨_,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,rfl⟩
    change u.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  · have eq : scalar u 31 = u.setPC (u.pc+12) := by
      change (program 0).evalInst (.bCond .CC 12) u = _
      simp [Program.evalInst,execInstWithSvc,ConditionHolds,carry,high]
    rw [eq] at path
    rw [if_neg high]
    refine ⟨_,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,rfl⟩
    change u.pc+12 = _
    rw [pc,BitVec.add_assoc];rfl

end Quic.DetectLoss.Machine.ARM64
