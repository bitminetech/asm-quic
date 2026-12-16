import Proofs.QuicDetectLossARM64Scale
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

open Quic.RangesRemove.ARM64 (compareFlags)
open Quic.StreamAdvance.ARM64 (hi_flag)

def floorTrace (p : Buffers) : List Event :=
  [⟨p.entry+136,4,[]⟩,⟨p.entry+140,4,[]⟩,⟨p.entry+144,4,[]⟩]

theorem floor_run (e : Loaded l a)
    (ok : ¬ (scaledW a.input.x).toNat < (maxW a.input.x).toNat) (h : Scaled a s 136) :
    ∃ t, Steps (buffers a).entry (floorTrace (buffers a)) s t ∧ DelayReady a t 148 := by
  let p := buffers a
  let u := scalar s 34
  let v := (u.setPState (compareFlags (reg u 22) (reg u 9))).advancePC
  let t : State := {v with regs := v.regs.write 22 (delayW a.input.x), pc := v.pc+4}
  have image := h.toControl.image e
  have cmp : scalar u 35 = v := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 9) .LSL 0) u = _
    simp [v,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have sel : scalar v 36 = t := by
    change (v.writeReg64 (.gpr 22) (if ConditionHolds .HI v.pstate then reg v 22 else reg v 9)).advancePC = _
    have flags : v.pstate = compareFlags (reg u 22) (reg u 9) := rfl
    rw [flags,hi_flag,show reg v 22 = reg u 22 from rfl,show reg v 9 = reg u 9 from rfl,
      show reg u 22 = scaledW a.input.x from h.amount,show reg u 9 = 1000 from rfl]
    have d : delayW a.input.x = wordMaximum (scaledW a.input.x) 1000 := (delay_split_word _).trans (if_neg ok)
    simp only [decide_eq_true_eq,t,d]
    rfl
  have pcu : u.pc = p.entry + 140 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 144 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 148 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have path : Steps p.entry (floorTrace p) s t := by
    have tail : Steps p.entry [observe p.entry 35 u,observe p.entry 36 v] u t := by
      apply scalarStep (s := u) ⟨35,by decide⟩ image h.running pcu trivial
      change Steps p.entry _ (scalar u 35) t
      rw [cmp,← sel]
      exact scalarStep (s := v) ⟨36,by decide⟩ image h.running pcv trivial (.stop _)
    exact scalarStep (s := s) ⟨34,by decide⟩ image h.running h.pc trivial tail
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 9 _).write 22 _).read j = _
    simp [RegFile.read,RegFile.write,n9,n22]
  exact ⟨t,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,rfl⟩

end Quic.DetectLoss.Machine.ARM64
