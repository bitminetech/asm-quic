import Proofs.QuicActionARM64Steps
import Proofs.QuicRefLostARM64ReadRetry
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




def earlierTrace (p : Buffers) (v : Address) : List Event :=
  [⟨p.entry+100,4,[(.read,v+384,8)]⟩,⟨p.entry+104,4,[]⟩,⟨p.entry+108,4,[]⟩]

structure Compared (a : Invocation os) (s : State) : Prop extends Crypto a s where
  pc : AtSite a s 112
  data : reg s 10 = rewind a

private theorem unsigned (x y : Address) :
    ConditionHolds .CC (Quic.Action.ARM64.flags x y) = decide (x < y) := by
  simp only [ConditionHolds,Quic.Action.ARM64.carry,BitVec.lt_def]
  by_cases h : x.toNat < y.toNat
  · simp [h,Nat.not_le.mpr h]
  · simp [h,Nat.le_of_not_gt h]

theorem earlier_run (e : Loaded l a) (h : RetryReady a s) :
    ∃ t, Steps (buffers a).entry (earlierTrace (buffers a) (spacePtr a)) s t ∧ Compared a t := by
  let p := buffers a
  let u := scalar s 25
  let v := scalar u 26
  let t := scalar v 27
  have loc : s.pc = p.entry + 100 := h.pc
  have pu : u.pc = p.entry + 104 := by
    change s.pc + 4 = _
    rw [loc,BitVec.add_assoc];rfl
  have pv : v.pc = p.entry + 108 := by
    change u.pc + 4 = _
    rw [pu,BitVec.add_assoc];rfl
  have grant : Grant s 25 := by
    change s.mem.canRead (reg s 0 + 384) 8 = true
    rw [h.ptr]
    exact h.stack.readable _ _ (e.readable _ _ (.inl ((sent_field a).area e.geometry)))
  have path := scalarStep (s := s) ⟨25,by decide⟩ (h.image e) h.running loc grant
    (scalarStep (s := u) ⟨26,by decide⟩ (h.image e) h.running pu trivial
      (scalarStep (s := v) ⟨27,by decide⟩ (h.image e) h.running pv trivial (.stop t)))
  have first : reg u 9 = retryAt a := h.startValue
  have sent : reg u 10 = sentWord a := by
    change s.mem.read64 (reg s 0 + 384) = _
    rw [h.ptr,h.sent e]
  have cmp : v.pstate = Quic.Action.ARM64.flags (retryAt a) (sentWord a) := by
    have op : v = (u.setPState (Quic.Action.ARM64.flags (reg u 9) (reg u 10))).advancePC := by
      change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) u =
        (u.setPState (Quic.Action.ARM64.flags (u.readReg64 (.gpr 9)) (u.readReg64 (.gpr 10)))).advancePC
      simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, State.writeReg64, Quic.Action.ARM64.flags]
    rw [op,first,sent];rfl
  have val : reg t 10 = rewind a := by
    change (if ConditionHolds .CC v.pstate then reg u 9 else reg u 10) = _
    rw [cmp,unsigned,first,sent]
    simp only [rewind,decide_eq_true_eq]
  refine ⟨t,by simpa only [earlierTrace,observe,h.ptr] using path,
    ⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,h.refPtr,h.stack,h.ptr⟩,?_,val⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n10 : j ≠ 10#5 := by intro hj;subst j;contradiction
    rw [← h.fixed.2 _ hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 10 (s.mem.read64 (reg s 0+384))).write 10
      (if ConditionHolds .CC v.pstate then reg u 9 else reg u 10)).read j = _
    simp [RegFile.read,RegFile.write,n10]
  · change v.pc + 4 = p.entry + 112
    rw [pv,BitVec.add_assoc];rfl

end Quic.RefLost.ARM64
