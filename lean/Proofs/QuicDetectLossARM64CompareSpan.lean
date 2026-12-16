import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SpanDiff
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

open Quic.RangesRemove.ARM64 (compareFlags)
open Quic.StreamAdvance.ARM64 (hi_flag)

def compareSpanTrace (p : Buffers) : List Event :=
  [⟨p.entry+492,4,[(.read,frame p+160,8)]⟩,⟨p.entry+496,4,[]⟩,⟨p.entry+500,4,[]⟩]

theorem compareSpan_run (e : Loaded l a) {st : SpanSweep}
    (h : Tracking a s i item 492 (rows,some st)) (diff : reg s 11 = widthW st) :
    ∃ t, Steps (buffers a).entry (compareSpanTrace (buffers a)) s t ∧
      Tracking a t i item 504 (rows,some st) ∧
      reg t 10 = wordMaximum (widthW st) (bestW (some st)) := by
  let p := buffers a
  let u := scalar s 123
  let v := (u.setPState (compareFlags (reg u 11) (reg u 10))).advancePC
  let t : State := {v with regs := v.regs.write 10 (wordMaximum (widthW st) (bestW (some st))),pc := v.pc+4}
  have image := h.toControl.image e
  have grant : Grant s 123 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [h.sp]
      have al := e.geometry.frame_align (initial_align e)
      rw [frame_base] at al;exact al
    · change s.mem.canRead (s.sp+160) 8 = true
      rw [h.sp]
      exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr
        (e.geometry.stack_read (stack_room e.geometry 160 8 (by decide) (by decide))))))
  have cur : reg u 10 = bestW (some st) := by
    change s.mem.read64 (s.sp+160) = _
    rw [h.sp];exact h.span
  have cmp : scalar u 124 = v := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 10) .LSL 0) u = _
    simp [v,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have sel : scalar v 125 = t := by
    change (v.writeReg64 (.gpr 10) (if ConditionHolds .HI v.pstate then reg v 11 else reg v 10)).advancePC = _
    have flags : v.pstate = compareFlags (reg u 11) (reg u 10) := rfl
    rw [flags,hi_flag,show reg v 11 = reg u 11 from rfl,show reg v 10 = reg u 10 from rfl,
      cur,show reg u 11 = widthW st from diff]
    simp only [decide_eq_true_eq]
    rfl
  have pcu : u.pc = p.entry + 496 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 500 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 504 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have path : Steps p.entry (compareSpanTrace p) s t := by
    have tail : Steps p.entry [observe p.entry 124 u,observe p.entry 125 v] u t := by
      apply scalarStep (s := u) ⟨124,by decide⟩ image h.running pcu trivial
      change Steps p.entry _ (scalar u 124) t
      rw [cmp,← sel]
      exact scalarStep (s := v) ⟨125,by decide⟩ image h.running pcv trivial (.stop _)
    have run := scalarStep (s := s) ⟨123,by decide⟩ image h.running h.pc grant tail
    simpa only [compareSpanTrace,observe,h.sp] using run
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n10 : j ≠ 10#5 := fun hj => (by decide : ¬18 ≤ (10#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 10 _).write 10 _).read j = _
    simp [RegFile.read,RegFile.write,n10]

  exact ⟨t,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩,rfl⟩

end Quic.DetectLoss.Machine.ARM64
