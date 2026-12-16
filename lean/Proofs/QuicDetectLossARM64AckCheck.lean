import Proofs.QuicDetectLossARM64AckRead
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

def checkTrace (p : Buffers) : List Event := [⟨p.entry+96,4,[]⟩,⟨p.entry+100,4,[]⟩]

theorem minus_one_flag (v : Address) :
    (AddWithCarry64 v 1 false).2.z = true ↔ v = -1 := by
  have h : (AddWithCarry64 v 1 false).2.z = (v + 1#64 == 0#64) := by
    change (((0#65 + (1#65 + v.setWidth 65)).setWidth 64) == 0#64) = _
    simp [BitVec.setWidth_add, BitVec.add_comm]
  rw [h,beq_iff_eq]
  bv_omega

theorem ack_check (e : Loaded l a) (valid : a.input.x.space ≤ 2) (h : AckState a s 96) :
    ∃ t, Steps (buffers a).entry (checkTrace (buffers a)) s t ∧
      AckState a t (if a.input.x.largestAcked = none then 584 else 104) := by
  let p := buffers a
  let u := (s.setPState (AddWithCarry64 (largest a) 1 false).2).advancePC
  have cmp : scalar s 24 = u := by
    change (program 0).evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 25) 1 false) s = _
    unfold u
    rw [← h.number]
    simp [reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      execAddSubImm,State.readReg,State.writeReg,State.writeReg64]
  have pc : u.pc = p.entry + 100 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have test : scalar u 25 = if a.input.x.largestAcked = none then u.setPC (u.pc+484)
      else u.advancePC := by
    change (program 0).evalInst (.bCond .EQ 484) u = _
    have flag : u.pstate.z = true ↔ a.input.x.largestAcked = none :=
      (minus_one_flag (largest a)).trans (a.input.no_ack valid)
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flag]
  have path : Steps p.entry (checkTrace p) s (scalar u 25) := by
    apply scalarStep (s := s) ⟨24,by decide⟩ (h.toControl.image e) h.running h.pc trivial
    change Steps p.entry [observe p.entry 25 (scalar s 24)] (scalar s 24) _
    rw [cmp]
    exact scalarStep (s := u) ⟨25,by decide⟩ (h.toControl.image e) h.running pc trivial (.stop _)
  rw [test] at path
  by_cases absent : a.input.x.largestAcked = none
  · rw [if_pos absent] at path
    rw [if_pos absent]
    exact ⟨_,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
      by change u.pc + 484 = _;rw [pc,BitVec.add_assoc];rfl,
      h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩
  · rw [if_neg absent] at path
    rw [if_neg absent]
    exact ⟨_,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
      by change u.pc + 4 = _;rw [pc,BitVec.add_assoc];rfl,
      h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩

end Quic.DetectLoss.Machine.ARM64
