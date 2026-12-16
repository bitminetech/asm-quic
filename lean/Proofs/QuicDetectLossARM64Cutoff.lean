import Proofs.QuicDetectLossARM64Granularity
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
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

def cutoffTrace (p : Buffers) (x : Expected.Input) : List Event :=
  [⟨p.entry+148,4,[(.read,p.state+208,8)]⟩,⟨p.entry+152,4,[]⟩,⟨p.entry+156,4,[]⟩] ++
    if (delayW x).toNat ≤ (clockW x).toNat then [] else [⟨p.entry+160,4,[]⟩]

theorem cutoff_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (h : DelayReady a s 148) :
    ∃ t, Steps (buffers a).entry (cutoffTrace (buffers a) a.input.x) s t ∧ WithCutoff a t := by
  let p := buffers a
  have image := h.toControl.image e
  let u := scalar s 37
  let sum := AddWithCarry64 (clockW a.input.x) (~~~(delayW a.input.x)) true
  let v := ((u.writeReg64 (.gpr 23) sum.1).setPState sum.2).advancePC
  have rd : Grant s 37 := by
    change s.mem.canRead (reg s 27+208) 8 = true
    rw [h.base];exact h.writes.readable _ _ (e.readable _ _ (.inl (a.input.nowField.area e.geometry)))
  have num : reg u 9 = clockW a.input.x := by
    change s.mem.read64 (reg s 27+208) = _
    rw [h.base]
    exact (prior_word h.view e a.input.nowField).trans (a.input.clock valid)
  have delay : reg u 22 = delayW a.input.x := h.delay
  have sub : scalar u 38 = v := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS (.gpr 23) (.gpr 9) (.gpr 22) .LSL 0) u = _
    unfold v sum
    rw [← num,← delay]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,reg,HeapFree.ARM64.reg,
      State.readReg,State.writeReg,State.writeReg64]
  have pcu : u.pc = p.entry + 152 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 156 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have tail : Steps p.entry [observe p.entry 38 u,observe p.entry 39 v] u (scalar v 39) := by
    apply scalarStep (s := u) ⟨38,by decide⟩ image h.running pcu trivial
    change Steps p.entry _ (scalar u 38) _
    rw [sub]
    exact scalarStep (s := v) ⟨39,by decide⟩ image h.running pcv trivial (.stop _)
  have path : Steps p.entry [⟨p.entry+148,4,[(.read,p.state+208,8)]⟩,
      ⟨p.entry+152,4,[]⟩,⟨p.entry+156,4,[]⟩] s (scalar v 39) := by
    have run := scalarStep (s := s) ⟨37,by decide⟩ image h.running h.pc rd tail
    simpa only [observe,h.base] using run
  have flag : v.pstate.c = decide ((delayW a.input.x).toNat ≤ (clockW a.input.x).toNat) := comparisonCarry _ _
  unfold cutoffTrace
  by_cases enough : (delayW a.input.x).toNat ≤ (clockW a.input.x).toNat
  · have branch : scalar v 39 = v.setPC (v.pc+8) := by
      change (program 0).evalInst (.bCond .CS 8) v = _
      simp [Program.evalInst,execInstWithSvc,ConditionHolds,flag,enough]
    rw [branch] at path
    rw [if_pos enough]
    have fixed : Fixed a v := by
      refine ⟨h.fixed.1,?_⟩
      intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
      have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
      rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
      change ((s.regs.write 9 _).write 23 _).read j = _
      simp [RegFile.read,RegFile.write,n9,n23]
    refine ⟨_,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,h.delay,?_⟩
    · change v.pc+8 = _
      rw [pcv,BitVec.add_assoc];rfl
    · rw [cutoffW,wordCutoff,if_pos enough]
      exact subWord _ _
  · have branch : scalar v 39 = v.advancePC := by
      change (program 0).evalInst (.bCond .CS 8) v = _
      simp [Program.evalInst,execInstWithSvc,ConditionHolds,flag,enough]
    rw [branch] at path
    rw [if_neg enough]
    let w := v.advancePC
    let t := scalar w 40
    have pcw : w.pc = p.entry+160 := by change v.pc+4 = _;rw [pcv,BitVec.add_assoc];rfl
    have last := scalarStep (s := w) ⟨40,by decide⟩ image h.running pcw trivial (.stop t)
    have fixed : Fixed a t := by
      refine ⟨h.fixed.1,?_⟩
      intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
      have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
      rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
      change (((s.regs.write 9 _).write 23 _).write 23 _).read j = _
      simp [RegFile.read,RegFile.write,n9,n23]
    refine ⟨t,path.append last,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,h.delay,?_⟩
    · change w.pc+4 = _
      rw [pcw,BitVec.add_assoc];rfl
    · rw [cutoffW,wordCutoff,if_neg enough];rfl

end Quic.DetectLoss.Machine.ARM64
