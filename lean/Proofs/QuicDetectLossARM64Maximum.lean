import Proofs.QuicDetectLossARM64Measure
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesRemove.ARM64 (compareFlags)
open Quic.StreamAdvance.ARM64 (hi_flag)

def maximumTrace (p : Buffers) : List Event :=
  [⟨p.entry+112,4,[]⟩,⟨p.entry+116,4,[]⟩]

theorem maximum_run (e : Loaded l a) (h : Measured a s) :
    ∃ t, Steps (buffers a).entry (maximumTrace (buffers a)) s t ∧ Maximum a t := by
  let p := buffers a
  let u := (s.setPState (compareFlags (reg s 9) (reg s 10))).advancePC
  let t : State := {u with regs := s.regs.write 9 (maxW a.input.x), pc := u.pc+4}
  have image := h.toControl.image e
  have cmp : scalar s 28 = u := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) s = _
    simp [u,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have sel : scalar u 29 = t := by
    change (u.writeReg64 (.gpr 9) (if ConditionHolds .HI u.pstate then reg u 9 else reg u 10)).advancePC = _
    have flags : u.pstate = compareFlags (reg s 9) (reg s 10) := rfl
    rw [flags,hi_flag,show reg u 9 = reg s 9 from rfl,show reg u 10 = reg s 10 from rfl,
      h.recent,h.smooth]
    simp only [decide_eq_true_eq]
    rfl
  have pcu : u.pc = p.entry + 116 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 120 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path : Steps p.entry (maximumTrace p) s t := by
    apply scalarStep (s := s) ⟨28,by decide⟩ image h.running h.pc trivial
    change Steps p.entry [observe p.entry 29 (scalar s 28)] (scalar s 28) _
    rw [cmp,← sel]
    exact scalarStep (s := u) ⟨29,by decide⟩ image h.running pcu trivial (.stop _)
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n9]
  exact ⟨t,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,rfl⟩

end Quic.DetectLoss.Machine.ARM64
