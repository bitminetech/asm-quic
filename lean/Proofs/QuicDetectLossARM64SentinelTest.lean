import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64GapTest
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

def sentinelTestTrace (p : Buffers) : List Event := [⟨p.entry+320,4,[]⟩,⟨p.entry+324,4,[]⟩]

theorem sentinelTest_run (e : Loaded l a) (h : Visiting a s i item 320)
    (info : reg s 9 = infoW a.input item) (pn : reg s 10 = packetNumberW a.input item) (time : reg s 11 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (sentinelTestTrace (buffers a)) s t ∧
      Visiting a t i item (if cutoffW a.input.x = unset then 336 else 328) ∧
      reg t 9 = infoW a.input item ∧
      reg t 10 = packetNumberW a.input item ∧
      reg t 11 = packetTimeW a.input item := by
  let p := buffers a
  let u := (s.setPState (AddWithCarry64 (reg s 23) 1 false).2).advancePC
  have cmp : scalar s 80 = u := by
    change (program 0).evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 23) 1 false) s = _
    simp [u,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      execAddSubImm,State.readReg,State.writeReg,State.writeReg64]
  have pcu : u.pc = p.entry + 324 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have image := h.toControl.image e
  have path : Steps p.entry (sentinelTestTrace p) s (scalar u 81) := by
    apply scalarStep (s := s) ⟨80,by decide⟩ image h.running h.pc trivial
    change Steps p.entry [observe p.entry 81 (scalar s 80)] (scalar s 80) _
    rw [cmp]
    exact scalarStep (s := u) ⟨81,by decide⟩ image h.running pcu trivial (.stop _)
  have branch : scalar u 81 =
      if cutoffW a.input.x = unset then u.setPC (u.pc+12) else u.advancePC := by
    change (program 0).evalInst (.bCond .EQ 12) u = _
    have flag : u.pstate.z = true ↔ cutoffW a.input.x = unset := by
      change (AddWithCarry64 (reg s 23) 1 false).2.z = true ↔ _
      rw [h.cutoff];exact minus_one_flag _
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flag]
  rw [branch] at path
  by_cases test : cutoffW a.input.x = unset
  · rw [if_pos test] at path ⊢
    have eq : u.setPC (u.pc+12) =
        {s with pstate := u.pstate,pc := p.entry+336} := by
      unfold State.setPC
      rw [pcu,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,h.flags u.pstate _,info,pn,time⟩
  · rw [if_neg test] at path ⊢
    have eq : u.advancePC =
        {s with pstate := u.pstate,pc := p.entry+328} := by
      unfold State.advancePC
      rw [pcu,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,h.flags u.pstate _,info,pn,time⟩

end Quic.DetectLoss.Machine.ARM64
