import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64Due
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

open Quic.RangesRemove.ARM64 (compareFlags compareCarry)

def compareDeadlineTrace (p : Buffers) (addr : Address) : List Event :=
  [⟨p.entry+344,4,[(.read,addr+56,8)]⟩,⟨p.entry+348,4,[]⟩,⟨p.entry+352,4,[]⟩]

theorem compareDeadline_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (h : Visiting a s i item 344) (sum : reg s 11 = candidateW a.input item)
    (pending : PendingTimer a.input item i) (finite : ¬(candidateW a.input item).toNat < (packetTimeW a.input item).toNat)
    : ∃ t, Steps (buffers a).entry (compareDeadlineTrace (buffers a) (spacePtr a)) s t ∧
      Visiting a t i item 356 ∧ reg t 12 = deadlineW a.input.x (i+1) := by
  let p := buffers a
  have f := timer_field a
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have val := Progress.deadlineWord (a := a.input) h.progress valid
  let u := scalar s 86
  let v := (u.setPState (compareFlags (reg u 11) (reg u 12))).advancePC
  let t : State := {v with regs := v.regs.write 12 (deadlineW a.input.x (i+1)),pc := v.pc+4}
  have image := h.toControl.image e
  have rd : Grant s 86 := by
    change s.mem.canRead (reg s 21+56) 8 = true
    rw [h.ptr];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have cur : reg u 12 = deadlineW a.input.x i := by
    change s.mem.read64 (reg s 21+56) = _
    rw [h.ptr];exact (prior_word same e f).trans val
  have cmp : scalar u 87 = v := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 12) .LSL 0) u = _
    simp [v,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have sel : scalar v 88 = t := by
    change (v.writeReg64 (.gpr 12) (if ConditionHolds .CC v.pstate then reg v 11 else reg v 12)).advancePC = _
    have flag : ConditionHolds .CC v.pstate = true ↔
        (candidateW a.input item).toNat < (deadlineW a.input.x i).toNat := by
      have flags : v.pstate = compareFlags (reg u 11) (reg u 12) := rfl
      rw [flags,cur,show reg u 11 = candidateW a.input item from sum]
      simp [ConditionHolds,compareCarry]
    have next := pending.next.trans (if_neg finite)
    simp only [flag,show reg v 11 = candidateW a.input item from sum,
      show reg v 12 = deadlineW a.input.x i from cur,t,next]
    rfl
  have pcu : u.pc = p.entry + 348 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 352 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 356 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have path : Steps p.entry (compareDeadlineTrace p (spacePtr a)) s t := by
    have tail : Steps p.entry [observe p.entry 87 u,observe p.entry 88 v] u t := by
      apply scalarStep (s := u) ⟨87,by decide⟩ image h.running pcu trivial
      change Steps p.entry _ (scalar u 87) t
      rw [cmp,← sel]
      exact scalarStep (s := v) ⟨88,by decide⟩ image h.running pcv trivial (.stop _)
    have run := scalarStep (s := s) ⟨86,by decide⟩ image h.running h.pc rd tail
    simpa only [compareDeadlineTrace,observe,h.ptr] using run
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n12 : j ≠ 12#5 := fun hj => (by decide : ¬18 ≤ (12#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 12 _).write 12 _).read j = _
    simp [RegFile.read,RegFile.write,n12]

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
