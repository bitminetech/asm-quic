import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64ElicitingBit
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

open Quic.RangesRemove.ARM64 (compareFlags)
open Quic.StreamAdvance.ARM64 (hi_flag)

def updateLatestTrace (p : Buffers) : List Event :=
  [⟨p.entry+376,4,[]⟩,⟨p.entry+380,4,[]⟩]

theorem updateLatest_run (e : Loaded l a) (h : Visiting a s i item 376)
    (bits : reg s 12 = flagsW a.input item) (time : reg s 11 = packetTimeW a.input item)
    (result : latestLossW a.input.x (i+1) = wordMaximum (packetTimeW a.input item) (latestLossW a.input.x i)) :
    ∃ t, Steps (buffers a).entry (updateLatestTrace (buffers a)) s t ∧
      Tracking a t i item 384 (prefixCursor a.input.x i) ∧
      reg t 12 = flagsW a.input item ∧ reg t 11 = packetTimeW a.input item := by
  let p := buffers a
  let u := (s.setPState (compareFlags (reg s 11) (reg s 26))).advancePC
  let t : State := {u with regs := s.regs.write 26 (latestLossW a.input.x (i+1)),pc := u.pc+4}
  have image := h.toControl.image e
  have cmp : scalar s 94 = u := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0) s = _
    simp [u,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have sel : scalar u 95 = t := by
    change (u.writeReg64 (.gpr 26) (if ConditionHolds .HI u.pstate then reg u 11 else reg u 26)).advancePC = _
    have flags : u.pstate = compareFlags (reg s 11) (reg s 26) := rfl
    rw [flags,hi_flag,show reg u 11 = reg s 11 from rfl,show reg u 26 = reg s 26 from rfl,time,h.latest]
    simp only [decide_eq_true_eq,t,result]
    rfl
  have pcu : u.pc = p.entry + 380 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 384 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path : Steps p.entry (updateLatestTrace p) s t := by
    apply scalarStep (s := s) ⟨94,by decide⟩ image h.running h.pc trivial
    change Steps p.entry _ (scalar s 94) t
    rw [cmp,← sel]
    exact scalarStep (s := u) ⟨95,by decide⟩ image h.running pcu trivial (.stop _)
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 26 _).read j = _
    simp [RegFile.read,RegFile.write,n26]

  exact ⟨t,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    rfl,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩,bits,time⟩

end Quic.DetectLoss.Machine.ARM64
